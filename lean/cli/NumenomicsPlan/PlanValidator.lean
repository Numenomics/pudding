import Lean.Data.Json
import NumenomicsPlan.Core
import NumenomicsPlan.ContractCore
import NumenomicsPlan.DiffRef

/-!
# `NumenomicsPlan.PlanValidator` — Offline CI Validator CLI (`plan_validator`)

Lives under `lean/cli/` so the pure verified proof library under `lean/plan/NumenomicsPlan/`
remains 100% free of `IO` and `Lean.*` metaprogramming tokens (`scan_tokens.py` clean).

Subcommands:
* `plan_validator check-plan <file.json>` (alias: `check <file.json>`)
* `plan_validator check-rewrite <pair.json>` OR `plan_validator check-rewrite <before.json> <after.json>`
* `plan_validator check-trace <file.json>`
* `plan_validator check-contract <file.json>`
* `plan_validator check-walnuts <file.json>`
* `plan_validator check-cert <file.json>`
* `plan_validator check-structural <file.json>`
* `plan_validator check-sampler-gates <file.json>`

All receipts use the unified RFC verdict vocabulary: `status: "ACCEPTED" | "REJECTED"`
(never `"VERIFIED"`), explicitly partitioned into `proved_if_assumptions_hold`, `assumed`,
and `claimed_by_optimizer`.
-/

namespace NumenomicsPlan

open NumenomicsPlan.Contract NumenomicsPlan.DiffRef

/-! ## Strict `Lean.Data.Json` Decoders (`deny_unknown_fields` parity with Rust `serde`) -/

def checkExactKeys (ctx : String) (obj : Std.TreeMap.Raw String Lean.Json compare)
    (allowed : List String) : Except String Unit := do
  for (k, _) in obj do
    if !allowed.contains k then
      throw s!"{ctx}: unknown field '{k}' (strict schema rejects extra keys)"
  for req in allowed do
    if !obj.contains req then
      throw s!"{ctx}: missing required field '{req}'"

def checkAllowedKeys (ctx : String) (obj : Std.TreeMap.Raw String Lean.Json compare)
    (required optional : List String) : Except String Unit := do
  let allowed := required ++ optional
  for (k, _) in obj do
    if !allowed.contains k then
      throw s!"{ctx}: unknown field '{k}' (strict schema rejects extra keys)"
  for req in required do
    if !obj.contains req then
      throw s!"{ctx}: missing required field '{req}'"

def getField (ctx : String) (obj : Std.TreeMap.Raw String Lean.Json compare)
    (key : String) : Except String Lean.Json :=
  match obj.get? key with
  | some v => .ok v
  | none => .error s!"{ctx}: missing required field '{key}'"

def parseExactNat (ctx : String) (j : Lean.Json) : Except String Nat :=
  match j with
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then
      .ok n.mantissa.toNat
    else
      .error s!"{ctx}: expected non-negative integer, got {j.compress}"
  | _ => .error s!"{ctx}: expected non-negative integer, got {j.compress}"

def parseExactInt (ctx : String) (j : Lean.Json) : Except String Int :=
  match j with
  | .num n =>
    if n.exponent == 0 then
      .ok n.mantissa
    else
      .error s!"{ctx}: expected integer, got {j.compress}"
  | _ => .error s!"{ctx}: expected integer, got {j.compress}"

def parseExactString (ctx : String) (j : Lean.Json) : Except String String :=
  match j with
  | .str s => .ok s
  | _ => .error s!"{ctx}: expected string, got {j.compress}"

def parseExactBool (ctx : String) (j : Lean.Json) : Except String Bool :=
  match j with
  | .bool b => .ok b
  | _ => .error s!"{ctx}: expected boolean, got {j.compress}"

def parseStringArray (ctx : String) (j : Lean.Json) : Except String (Array String) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of strings"
  let mut out : Array String := Array.mkEmpty arr.size
  for i in [:arr.size] do
    let s ← parseExactString s!"{ctx}[{i}]" arr[i]!
    out := out.push s
  .ok out

private def parseOptionalNormTag (ctx : String) (obj : Std.TreeMap.Raw String Lean.Json compare) :
    Except String NormTag :=
  match obj.get? "norm" with
  | none => .ok .exactNorm
  | some j => do
    let s ← parseExactString s!"{ctx}.norm" j
    match NormTag.ofWire? s with
    | some nt => .ok nt
    | none => .error s!"{ctx}.norm: unknown norm tag '{s}' (expected ExactNorm or UpToConstant)"

private def parseVarSupports (ctx : String) (j : Lean.Json) : Except String (Array VarSupport) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of support strings (Real, Bounded, or Discrete)"
  let mut out : Array VarSupport := Array.mkEmpty arr.size
  for i in [:arr.size] do
    let s ← parseExactString s!"{ctx}[{i}]" arr[i]!
    let vs ← match VarSupport.ofWire? s with
      | some v => .ok v
      | none => .error s!"{ctx}[{i}]: unknown var support '{s}' (expected Real, Bounded, or Discrete)"
    out := out.push vs
  .ok out

private def parseSupportDeps (ctx : String) (j : Lean.Json) : Except String (Array (Array Nat)) := do
  let outer ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of index arrays"
  let mut rows : Array (Array Nat) := Array.mkEmpty outer.size
  for i in [:outer.size] do
    let inner ← match outer[i]! with
      | .arr a => .ok a
      | _ => .error s!"{ctx}[{i}]: expected JSON array of non-negative integers"
    let mut deps : Array Nat := Array.mkEmpty inner.size
    for k in [:inner.size] do
      let v ← parseExactNat s!"{ctx}[{i}][{k}]" inner[k]!
      deps := deps.push v
    rows := rows.push deps
  .ok rows

/-- Strict decoder for a single `PlanNode` object (`#[serde(tag = "op", deny_unknown_fields)]`). -/
def parsePlanNode (idx : Nat) (j : Lean.Json) : Except String PlanNode := do
  let ctx := s!"nodes[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let op ← parseExactString s!"{ctx}.op" (← getField ctx obj "op")
  match op with
  | "Target" =>
    checkAllowedKeys ctx obj ["op", "name", "dim"] ["norm"]
    let name ← parseExactString s!"{ctx}.name" (← getField ctx obj "name")
    let dim ← parseExactNat s!"{ctx}.dim" (← getField ctx obj "dim")
    let norm ← parseOptionalNormTag ctx obj
    .ok (.target name dim norm)
  | "Eliminate" =>
    checkExactKeys ctx obj ["op", "measure", "kept_dim", "pass", "var_supports", "support_deps"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let keptDim ← parseExactNat s!"{ctx}.kept_dim" (← getField ctx obj "kept_dim")
    let passStr ← parseExactString s!"{ctx}.pass" (← getField ctx obj "pass")
    let pass ← match ElimPass.ofWire? passStr with
      | some p => .ok p
      | none => .error s!"{ctx}.pass: unknown elimination pass '{passStr}' (expected LogQuad, DenseGp, Hmm, or Schur)"
    let varSupports ← parseVarSupports s!"{ctx}.var_supports" (← getField ctx obj "var_supports")
    let supportDeps ← parseSupportDeps s!"{ctx}.support_deps" (← getField ctx obj "support_deps")
    .ok (.eliminate measure keptDim pass varSupports supportDeps)
  | "FitTransport" =>
    checkExactKeys ctx obj ["op", "measure", "family", "frozen"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let famStr ← parseExactString s!"{ctx}.family" (← getField ctx obj "family")
    let family ← match Family.ofWire? famStr with
      | some f => .ok f
      | none => .error s!"{ctx}.family: unknown transport family '{famStr}' (expected GroupWhitening, AffineWhitening, or QuadraticShear)"
    let frozen ← parseExactBool s!"{ctx}.frozen" (← getField ctx obj "frozen")
    .ok (.fitTransport measure family frozen)
  | "Pullback" =>
    checkExactKeys ctx obj ["op", "measure", "transport", "log_det"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let transport ← parseExactNat s!"{ctx}.transport" (← getField ctx obj "transport")
    let logDet ← parseExactBool s!"{ctx}.log_det" (← getField ctx obj "log_det")
    .ok (.pullback measure transport logDet)
  | "Sample" =>
    checkExactKeys ctx obj ["op", "measure", "n_chains", "kernel"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let nChains ← parseExactNat s!"{ctx}.n_chains" (← getField ctx obj "n_chains")
    let kernelStr ← parseExactString s!"{ctx}.kernel" (← getField ctx obj "kernel")
    let kernel ← match SamplerKernel.ofWire? kernelStr with
      | some k => .ok k
      | none => .error s!"{ctx}.kernel: unknown sampler kernel '{kernelStr}' (expected Hmc, AdaptiveWalnuts, or Mams)"
    .ok (.sample measure nChains kernel)
  | "PushForward" =>
    checkExactKeys ctx obj ["op", "draws", "transport"]
    let draws ← parseExactNat s!"{ctx}.draws" (← getField ctx obj "draws")
    let transport ← parseExactNat s!"{ctx}.transport" (← getField ctx obj "transport")
    .ok (.pushForward draws transport)
  | "BridgeLogZ" =>
    checkAllowedKeys ctx obj ["op", "measure", "draws"] ["norm"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let draws ← parseExactNat s!"{ctx}.draws" (← getField ctx obj "draws")
    let norm ← parseOptionalNormTag ctx obj
    .ok (.bridgeLogZ measure draws norm)
  | "BasinEvidence" =>
    checkExactKeys ctx obj ["op", "measure", "draws", "mode", "fit_scheme"]
    let measure ← parseExactNat s!"{ctx}.measure" (← getField ctx obj "measure")
    let draws ← parseExactNat s!"{ctx}.draws" (← getField ctx obj "draws")
    let modeStr ← parseExactString s!"{ctx}.mode" (← getField ctx obj "mode")
    let mode ← match BasinMode.ofWire? modeStr with
      | some m => .ok m
      | none => .error s!"{ctx}.mode: unknown basin mode '{modeStr}' (expected One, IndepChains, GuardedIndepChains, or BulkEss)"
    let fitStr ← parseExactString s!"{ctx}.fit_scheme" (← getField ctx obj "fit_scheme")
    let fitScheme ← match FitScheme.ofWire? fitStr with
      | some s => .ok s
      | none => .error s!"{ctx}.fit_scheme: unknown fit_scheme '{fitStr}' (expected PilotFrozen or SameChainHalfSplit)"
    .ok (.basinEvidence measure draws mode fitScheme)
  | other =>
    .error s!"{ctx}.op: unknown op '{other}'"

/-- Strict decoder for a full `inference-plan/v3` JSON document. -/
def parsePlanJson (j : Lean.Json) : Except String InferencePlan := do
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error "root: expected JSON object"
  checkExactKeys "root" obj ["schema", "nodes", "outputs", "schedule"]
  let schema ← parseExactString "root.schema" (← getField "root" obj "schema")
  let nodesArr ← match (← getField "root" obj "nodes") with
    | .arr a => .ok a
    | _ => .error "root.nodes: expected JSON array"
  let mut nodes : Array PlanNode := Array.mkEmpty nodesArr.size
  for i in [:nodesArr.size] do
    let node ← parsePlanNode i nodesArr[i]!
    nodes := nodes.push node
  let outputsArr ← match (← getField "root" obj "outputs") with
    | .arr a => .ok a
    | _ => .error "root.outputs: expected JSON array"
  let mut outputs : Array Nat := Array.mkEmpty outputsArr.size
  for i in [:outputsArr.size] do
    let o ← parseExactNat s!"root.outputs[{i}]" outputsArr[i]!
    outputs := outputs.push o
  let schedule ← getField "root" obj "schedule"
  match schedule with
  | .obj _ => .ok { schema, nodes, outputs }
  | _ => .error "root.schedule: expected JSON object (opaque to checker)"

/-- Parse raw UTF-8 JSON text into `InferencePlan`. -/
def parsePlanString (text : String) : Except String InferencePlan := do
  let j ← Lean.Json.parse text
  parsePlanJson j

/-- Strict decoder for a single-file rewrite pair `{ "before": <plan>, "after": <plan> }`. -/
def parseRewritePairString (text : String) : Except String (InferencePlan × InferencePlan) := do
  let j ← Lean.Json.parse text
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error "rewrite_pair: expected JSON object with 'before' and 'after'"
  checkExactKeys "rewrite_pair" obj ["before", "after"]
  let before ← parsePlanJson (← getField "rewrite_pair" obj "before")
  let after ← parsePlanJson (← getField "rewrite_pair" obj "after")
  .ok (before, after)

private def parseArenaBuffer (ctx : String) (j : Lean.Json) : Except String ArenaBuffer := do
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  checkExactKeys ctx obj ["name", "offset", "len"]
  let name ← parseExactString s!"{ctx}.name" (← getField ctx obj "name")
  let offset ← parseExactNat s!"{ctx}.offset" (← getField ctx obj "offset")
  let len ← parseExactNat s!"{ctx}.len" (← getField ctx obj "len")
  .ok { name, offset, len }

private def parseArenaBuffers (ctx : String) (j : Lean.Json) : Except String (Array ArenaBuffer) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of ArenaBuffer objects"
  let mut out : Array ArenaBuffer := Array.mkEmpty arr.size
  for i in [:arr.size] do
    let b ← parseArenaBuffer s!"{ctx}[{i}]" arr[i]!
    out := out.push b
  .ok out

/-- Strict decoder for a single `TraceStep` object (`#[serde(tag = "rule", deny_unknown_fields)]`). -/
def parseTraceStep (idx : Nat) (j : Lean.Json) : Except String TraceStep := do
  let ctx := s!"steps[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let rule ← parseExactString s!"{ctx}.rule" (← getField ctx obj "rule")
  match rule with
  | "Eliminate" =>
    checkExactKeys ctx obj ["rule", "after"]
    let after ← parsePlanJson (← getField ctx obj "after")
    .ok (.eliminate after)
  | "ShearCompose" =>
    checkExactKeys ctx obj ["rule", "after"]
    let after ← parsePlanJson (← getField ctx obj "after")
    .ok (.shearCompose after)
  | "BridgeInFrozenCoords" =>
    checkExactKeys ctx obj ["rule", "after"]
    let after ← parsePlanJson (← getField ctx obj "after")
    .ok (.bridgeInFrozenCoords after)
  | "PruneDeadPushForward" =>
    checkExactKeys ctx obj ["rule", "after"]
    let after ← parsePlanJson (← getField ctx obj "after")
    .ok (.pruneDeadPushForward after)
  | "HoistInvariant" =>
    checkExactKeys ctx obj ["rule", "node", "invariant_kind"]
    let node ← parseExactNat s!"{ctx}.node" (← getField ctx obj "node")
    let kStr ← parseExactString s!"{ctx}.invariant_kind" (← getField ctx obj "invariant_kind")
    let kind ← match InvariantKind.ofWire? kStr with
      | some k => .ok k
      | none => .error s!"{ctx}.invariant_kind: unknown invariant kind '{kStr}'"
    .ok (.hoistInvariant node kind)
  | "HoistPosGuard" =>
    checkExactKeys ctx obj ["rule", "node", "family", "data_domain_proved", "param_bijector_pos", "state_dependent"]
    let node ← parseExactNat s!"{ctx}.node" (← getField ctx obj "node")
    let fStr ← parseExactString s!"{ctx}.family" (← getField ctx obj "family")
    let fam ← match DensityFamily.ofWire? fStr with
      | some f => .ok f
      | none => .error s!"{ctx}.family: unknown density family '{fStr}'"
    let dataDom ← parseExactBool s!"{ctx}.data_domain_proved" (← getField ctx obj "data_domain_proved")
    let paramPos ← parseExactBool s!"{ctx}.param_bijector_pos" (← getField ctx obj "param_bijector_pos")
    let stateDep ← parseExactBool s!"{ctx}.state_dependent" (← getField ctx obj "state_dependent")
    .ok (.hoistPosGuard node fam dataDom paramPos stateDep)
  | "PlateBatch" =>
    checkExactKeys ctx obj ["rule", "sample_node", "batch_width", "layout"]
    let sampleNode ← parseExactNat s!"{ctx}.sample_node" (← getField ctx obj "sample_node")
    let batchWidth ← parseExactNat s!"{ctx}.batch_width" (← getField ctx obj "batch_width")
    let lStr ← parseExactString s!"{ctx}.layout" (← getField ctx obj "layout")
    let layout ← match BatchLayout.ofWire? lStr with
      | some l => .ok l
      | none => .error s!"{ctx}.layout: unknown batch layout '{lStr}'"
    .ok (.plateBatch sampleNode batchWidth layout)
  | "ElideInteriorLogProb" =>
    checkExactKeys ctx obj ["rule", "sample_node"]
    let sampleNode ← parseExactNat s!"{ctx}.sample_node" (← getField ctx obj "sample_node")
    .ok (.elideInteriorLogProb sampleNode)
  | "HoistGuard" =>
    checkExactKeys ctx obj ["rule", "sample_node", "state_dependent"]
    let sampleNode ← parseExactNat s!"{ctx}.sample_node" (← getField ctx obj "sample_node")
    let stateDep ← parseExactBool s!"{ctx}.state_dependent" (← getField ctx obj "state_dependent")
    .ok (.hoistGuard sampleNode stateDep)
  | "ArenaReuse" =>
    checkExactKeys ctx obj ["rule", "buffers", "reads", "writes"]
    let buffers ← parseArenaBuffers s!"{ctx}.buffers" (← getField ctx obj "buffers")
    let reads ← parseStringArray s!"{ctx}.reads" (← getField ctx obj "reads")
    let writes ← parseStringArray s!"{ctx}.writes" (← getField ctx obj "writes")
    .ok (.arenaReuse buffers reads writes)
  | "ShareDiag" =>
    checkExactKeys ctx obj ["rule", "draws_node", "consumers"]
    let drawsNode ← parseExactNat s!"{ctx}.draws_node" (← getField ctx obj "draws_node")
    let consumers ← parseStringArray s!"{ctx}.consumers" (← getField ctx obj "consumers")
    .ok (.shareDiag drawsNode consumers)
  | other =>
    .error s!"{ctx}.rule: unknown trace rule '{other}'"

/-- Strict decoder for a full `inference-rewrite-trace/v3` JSON document. -/
def parseTraceJson (j : Lean.Json) : Except String RewriteTrace := do
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error "trace: expected JSON object"
  checkExactKeys "trace" obj ["schema", "initial", "steps", "final"]
  let schema ← parseExactString "trace.schema" (← getField "trace" obj "schema")
  let initial ← parsePlanJson (← getField "trace" obj "initial")
  let stepsArr ← match (← getField "trace" obj "steps") with
    | .arr a => .ok a
    | _ => .error "trace.steps: expected JSON array"
  let mut steps : Array TraceStep := Array.mkEmpty stepsArr.size
  for i in [:stepsArr.size] do
    let st ← parseTraceStep i stepsArr[i]!
    steps := steps.push st
  let final ← parsePlanJson (← getField "trace" obj "final")
  .ok { schema, initial, steps, final }

def parseTraceString (text : String) : Except String RewriteTrace := do
  let j ← Lean.Json.parse text
  parseTraceJson j

/-! ## Canonical JSON Encoders (for receipts) -/

def PlanNode.toJson : PlanNode → Lean.Json
  | .target name dim norm =>
      Lean.Json.mkObj [
        ("op", .str "Target"),
        ("name", .str name),
        ("dim", Lean.toJson dim),
        ("norm", .str norm.toWire)
      ]
  | .eliminate measureIdx keptDim pass varSupports supportDeps =>
      Lean.Json.mkObj [
        ("op", .str "Eliminate"),
        ("measure", Lean.toJson measureIdx),
        ("kept_dim", Lean.toJson keptDim),
        ("pass", .str pass.toWire),
        ("var_supports", .arr (varSupports.map fun s => .str s.toWire)),
        ("support_deps", .arr (supportDeps.map fun row => .arr (row.map Lean.toJson)))
      ]
  | .fitTransport measureIdx family frozen =>
      Lean.Json.mkObj [
        ("op", .str "FitTransport"),
        ("measure", Lean.toJson measureIdx),
        ("family", .str family.toWire),
        ("frozen", .bool frozen)
      ]
  | .pullback measureIdx transportIdx logDet =>
      Lean.Json.mkObj [
        ("op", .str "Pullback"),
        ("measure", Lean.toJson measureIdx),
        ("transport", Lean.toJson transportIdx),
        ("log_det", .bool logDet)
      ]
  | .sample measureIdx nChains kernel =>
      Lean.Json.mkObj [
        ("op", .str "Sample"),
        ("measure", Lean.toJson measureIdx),
        ("n_chains", Lean.toJson nChains),
        ("kernel", .str kernel.toWire)
      ]
  | .pushForward drawsIdx transportIdx =>
      Lean.Json.mkObj [
        ("op", .str "PushForward"),
        ("draws", Lean.toJson drawsIdx),
        ("transport", Lean.toJson transportIdx)
      ]
  | .bridgeLogZ measureIdx drawsIdx norm =>
      Lean.Json.mkObj [
        ("op", .str "BridgeLogZ"),
        ("measure", Lean.toJson measureIdx),
        ("draws", Lean.toJson drawsIdx),
        ("norm", .str norm.toWire)
      ]
  | .basinEvidence measureIdx drawsIdx mode fitScheme =>
      Lean.Json.mkObj [
        ("op", .str "BasinEvidence"),
        ("measure", Lean.toJson measureIdx),
        ("draws", Lean.toJson drawsIdx),
        ("mode", .str mode.toWire),
        ("fit_scheme", .str fitScheme.toWire)
      ]

def InferencePlan.toSemanticJson (p : InferencePlan) : Lean.Json :=
  Lean.Json.mkObj [
    ("schema", .str p.schema),
    ("nodes", .arr (p.nodes.map PlanNode.toJson)),
    ("outputs", .arr (p.outputs.map Lean.toJson))
  ]

def NormalizedOutput.toJson : NormalizedOutput → Lean.Json
  | .baseMeasure rootName rootDim rootNorm =>
      Lean.Json.mkObj [
        ("kind", .str "BaseMeasure"),
        ("root_target", .str rootName),
        ("root_dim", Lean.toJson rootDim),
        ("root_norm", .str rootNorm.toWire)
      ]
  | .baseDraws rootName rootDim nChains rootNorm =>
      Lean.Json.mkObj [
        ("kind", .str "BaseDraws"),
        ("root_target", .str rootName),
        ("root_dim", Lean.toJson rootDim),
        ("n_chains", Lean.toJson nChains),
        ("root_norm", .str rootNorm.toWire)
      ]
  | .bridgeLogZ rootName rootDim nChains rootNorm reqNorm =>
      Lean.Json.mkObj [
        ("kind", .str "BridgeLogZ"),
        ("root_target", .str rootName),
        ("root_dim", Lean.toJson rootDim),
        ("n_chains", Lean.toJson nChains),
        ("root_norm", .str rootNorm.toWire),
        ("norm", .str reqNorm.toWire)
      ]
  | .basinEvidence rootName rootDim nChains mode fitScheme rootNorm =>
      Lean.Json.mkObj [
        ("kind", .str "BasinEvidence"),
        ("root_target", .str rootName),
        ("root_dim", Lean.toJson rootDim),
        ("n_chains", Lean.toJson nChains),
        ("mode", .str mode.toWire),
        ("fit_scheme", .str fitScheme.toWire),
        ("root_norm", .str rootNorm.toWire)
      ]


/-! ## Strict `Lean.Data.Json` Decoder (`contract-program/v3`) -/

private def parseOptionalNormTagC (ctx : String) (obj : Std.TreeMap.Raw String Lean.Json compare) :
    Except String NormTag :=
  match obj.get? "norm" with
  | none => .ok .exactNorm
  | some j => do
    let s ← parseExactString s!"{ctx}.norm" j
    match NormTag.ofWire? s with
    | some nt => .ok nt
    | none => .error s!"{ctx}.norm: unknown norm tag '{s}'"

private def parseVarSupportsC (ctx : String) (j : Lean.Json) : Except String (Array VarSupport) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut out : Array VarSupport := Array.mkEmpty arr.size
  for i in [:arr.size] do
    let s ← parseExactString s!"{ctx}[{i}]" arr[i]!
    let vs ← match VarSupport.ofWire? s with
      | some v => .ok v
      | none => .error s!"{ctx}[{i}]: unknown var support '{s}'"
    out := out.push vs
  .ok out

private def parseSupportDepsC (ctx : String) (j : Lean.Json) : Except String (Array (Array Nat)) := do
  let outer ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut rows : Array (Array Nat) := Array.mkEmpty outer.size
  for i in [:outer.size] do
    let inner ← match outer[i]! with
      | .arr a => .ok a
      | _ => .error s!"{ctx}[{i}]: expected JSON array"
    let mut deps : Array Nat := Array.mkEmpty inner.size
    for k in [:inner.size] do
      deps := deps.push (← parseExactNat s!"{ctx}[{i}][{k}]" inner[k]!)
    rows := rows.push deps
  .ok rows

def parseContractStmt (idx : Nat) (j : Lean.Json) : Except String ContractStmt := do
  let ctx := s!"stmts[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let op ← parseExactString s!"{ctx}.stmt" (← getField ctx obj "stmt")
  match op with
  | "DeclareTarget" =>
    checkAllowedKeys ctx obj ["stmt", "out", "name", "dim"] ["norm"]
    .ok (.declareTarget
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.name" (← getField ctx obj "name"))
      (← parseExactNat s!"{ctx}.dim" (← getField ctx obj "dim"))
      (← parseOptionalNormTagC ctx obj))
  | "RunEliminate" =>
    checkExactKeys ctx obj ["stmt", "out", "measure", "kept_dim", "pass", "var_supports", "support_deps"]
    let passStr ← parseExactString s!"{ctx}.pass" (← getField ctx obj "pass")
    let pass ← match ElimPass.ofWire? passStr with
      | some p => .ok p
      | none => .error s!"{ctx}.pass: unknown pass '{passStr}'"
    .ok (.runEliminate
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      (← parseExactNat s!"{ctx}.kept_dim" (← getField ctx obj "kept_dim"))
      pass
      (← parseVarSupportsC s!"{ctx}.var_supports" (← getField ctx obj "var_supports"))
      (← parseSupportDepsC s!"{ctx}.support_deps" (← getField ctx obj "support_deps")))
  | "FitTransport" =>
    checkExactKeys ctx obj ["stmt", "out", "measure", "family"]
    let famStr ← parseExactString s!"{ctx}.family" (← getField ctx obj "family")
    let fam ← match Family.ofWire? famStr with
      | some f => .ok f
      | none => .error s!"{ctx}.family: unknown family '{famStr}'"
    .ok (.fitTransport
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      fam)
  | "FreezeTransport" =>
    checkExactKeys ctx obj ["stmt", "transport"]
    .ok (.freezeTransport (← parseExactString s!"{ctx}.transport" (← getField ctx obj "transport")))
  | "RunPullback" =>
    checkExactKeys ctx obj ["stmt", "out", "measure", "transport", "log_det"]
    .ok (.runPullback
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      (← parseExactString s!"{ctx}.transport" (← getField ctx obj "transport"))
      (← parseExactBool s!"{ctx}.log_det" (← getField ctx obj "log_det")))
  | "RunSample" =>
    checkExactKeys ctx obj ["stmt", "out", "measure", "n_chains", "kernel", "elide_interior_lp", "state_dependent_guard"]
    let kStr ← parseExactString s!"{ctx}.kernel" (← getField ctx obj "kernel")
    let kernel ← match SamplerKernel.ofWire? kStr with
      | some k => .ok k
      | none => .error s!"{ctx}.kernel: unknown kernel '{kStr}'"
    .ok (.runSample
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      (← parseExactNat s!"{ctx}.n_chains" (← getField ctx obj "n_chains"))
      kernel
      (← parseExactBool s!"{ctx}.elide_interior_lp" (← getField ctx obj "elide_interior_lp"))
      (← parseExactBool s!"{ctx}.state_dependent_guard" (← getField ctx obj "state_dependent_guard")))
  | "RunPushForward" =>
    checkExactKeys ctx obj ["stmt", "out", "draws", "transport"]
    .ok (.runPushForward
      (← parseExactString s!"{ctx}.out" (← getField ctx obj "out"))
      (← parseExactString s!"{ctx}.draws" (← getField ctx obj "draws"))
      (← parseExactString s!"{ctx}.transport" (← getField ctx obj "transport")))
  | "RunBridgeLogZ" =>
    checkAllowedKeys ctx obj ["stmt", "measure", "draws"] ["norm"]
    .ok (.runBridgeLogZ
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      (← parseExactString s!"{ctx}.draws" (← getField ctx obj "draws"))
      (← parseOptionalNormTagC ctx obj))
  | "RunBasinEvidence" =>
    checkExactKeys ctx obj ["stmt", "measure", "draws", "mode", "fit_scheme"]
    let mStr ← parseExactString s!"{ctx}.mode" (← getField ctx obj "mode")
    let mode ← match BasinMode.ofWire? mStr with
      | some m => .ok m
      | none => .error s!"{ctx}.mode: unknown mode '{mStr}'"
    let fStr ← parseExactString s!"{ctx}.fit_scheme" (← getField ctx obj "fit_scheme")
    let fit ← match FitScheme.ofWire? fStr with
      | some s => .ok s
      | none => .error s!"{ctx}.fit_scheme: unknown fit_scheme '{fStr}'"
    .ok (.runBasinEvidence
      (← parseExactString s!"{ctx}.measure" (← getField ctx obj "measure"))
      (← parseExactString s!"{ctx}.draws" (← getField ctx obj "draws"))
      mode fit)
  | "AllocSlice" =>
    checkExactKeys ctx obj ["stmt", "name", "offset", "len"]
    .ok (.allocSlice
      (← parseExactString s!"{ctx}.name" (← getField ctx obj "name"))
      (← parseExactNat s!"{ctx}.offset" (← getField ctx obj "offset"))
      (← parseExactNat s!"{ctx}.len" (← getField ctx obj "len")))
  | "KernelWrite" =>
    checkExactKeys ctx obj ["stmt", "reads", "writes"]
    .ok (.kernelWrite
      (← parseStringArray s!"{ctx}.reads" (← getField ctx obj "reads"))
      (← parseStringArray s!"{ctx}.writes" (← getField ctx obj "writes")))
  | "FreeSlice" =>
    checkExactKeys ctx obj ["stmt", "name"]
    .ok (.freeSlice (← parseExactString s!"{ctx}.name" (← getField ctx obj "name")))
  | other => .error s!"{ctx}.stmt: unknown statement '{other}'"

def parseContractJson (j : Lean.Json) : Except String ContractProgram := do
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error "contract: expected JSON object"
  checkExactKeys "contract" obj ["schema", "arena_size", "stmts"]
  let schema ← parseExactString "contract.schema" (← getField "contract" obj "schema")
  let arenaSize ← parseExactNat "contract.arena_size" (← getField "contract" obj "arena_size")
  let stmtsArr ← match (← getField "contract" obj "stmts") with
    | .arr a => .ok a
    | _ => .error "contract.stmts: expected JSON array"
  let mut stmts : Array ContractStmt := Array.mkEmpty stmtsArr.size
  for i in [:stmtsArr.size] do
    stmts := stmts.push (← parseContractStmt i stmtsArr[i]!)
  .ok { schema, arenaSize, stmts }

def parseContractString (text : String) : Except String ContractProgram := do
  let j ← Lean.Json.parse text
  parseContractJson j


/-! ## Part 3: Strict JSON Decoders & Batch Differential Runners (`check-walnuts` & `check-cert`) -/

def expectedWalnutsSchema : String := "walnuts-diff/v1"
def expectedCertSchema : String := "exact-norm-cert/v1"

/-- One differential test case for `plan_validator check-walnuts`.
Every differential case requires an explicit `expected` value (missing `expected` is
rejected at parse time rather than silently passing). -/
inductive WalnutsDiffCase where
  | capHalvings (maxHalvings : Nat) (expected : Nat)
  | dyadicSteps (k : Nat) (expected : Nat)
  | foldStep (peaks : Nat) (inside belowLow aboveHigh : Bool)
      (expectedInside : Bool) (expectedPeaks : Nat)
  | keepWalnuts (enable alwaysInProd : Bool) (lateWarmupDivergences nWarmup : Nat)
      (expected : Bool)
  | energyGuard (hStart hEnd : Int) (maxDh : Nat) (expected : Bool)
  | deterministicStep (k kMax fwdErr tol : Nat) (revErrors : List (Option Nat))
      (expected : WalnutsStepVerdict)
  deriving DecidableEq, Repr, Inhabited

structure WalnutsDiffBatch where
  schema : String
  cases : Array WalnutsDiffCase
  deriving DecidableEq, Repr, Inhabited

/-- Result of checking one `WalnutsDiffCase`. -/
structure WalnutsCaseResult where
  idx : Nat
  op : String
  matched : Bool
  detail : Lean.Json
  mismatchMsg : Option String
  deriving Inhabited

def evalWalnutsCase (idx : Nat) : WalnutsDiffCase → WalnutsCaseResult
  | .capHalvings m exp =>
    let actual := walnutsCapHalvings m
    let ok := actual == exp
    { idx, op := "cap_halvings", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "cap_halvings"),
        ("max_halvings", Lean.toJson m), ("expected", Lean.toJson exp),
        ("actual", Lean.toJson actual), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else some s!"case {idx} (cap_halvings m={m}): expected {exp}, got {actual}" }
  | .dyadicSteps k exp =>
    let actual := walnutsDyadicSteps k
    let ok := actual == exp
    { idx, op := "dyadic_steps", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "dyadic_steps"),
        ("k", Lean.toJson k), ("expected", Lean.toJson exp),
        ("actual", Lean.toJson actual), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else some s!"case {idx} (dyadic_steps k={k}): expected {exp}, got {actual}" }
  | .foldStep peaks inside belowLow aboveHigh expIn expPk =>
    let actIn := foldInsideStep inside belowLow aboveHigh
    let actPk := foldPeaksStep peaks inside belowLow aboveHigh
    let ok := actIn == expIn && actPk == expPk
    { idx, op := "fold_step", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "fold_step"),
        ("expected_inside", .bool expIn), ("expected_peaks", Lean.toJson expPk),
        ("actual_inside", .bool actIn), ("actual_peaks", Lean.toJson actPk), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} (fold_step): got (inside={actIn}, peaks={actPk}), expected (inside={expIn}, peaks={expPk})" }
  | .keepWalnuts en aip ldiv nw exp =>
    let actual := keepWalnuts en aip ldiv nw
    let ok := actual == exp
    { idx, op := "keep_walnuts", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "keep_walnuts"),
        ("expected", .bool exp), ("actual", .bool actual), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else some s!"case {idx} (keep_walnuts): expected {exp}, got {actual}" }
  | .energyGuard hs he mdh exp =>
    let actual := walnutsEnergyGuard hs he mdh
    let ok := actual == exp
    { idx, op := "energy_guard", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "energy_guard"),
        ("expected", .bool exp), ("actual", .bool actual), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else some s!"case {idx} (energy_guard): expected {exp}, got {actual}" }
  | .deterministicStep k kMax fwdErr tol revErrs exp =>
    let actual := walnutsDeterministicStep k kMax fwdErr tol revErrs
    let ok := actual == exp
    { idx, op := "deterministic_step", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("op", .str "deterministic_step"),
        ("expected", .str exp.toWire), ("actual", .str actual.toWire), ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} (deterministic_step): expected {exp.toWire}, got {actual.toWire}" }

private def parseOptNatList (ctx : String) (j : Lean.Json) : Except String (List (Option Nat)) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut out : Array (Option Nat) := Array.mkEmpty arr.size
  for i in [:arr.size] do
    match arr[i]! with
    | .null => out := out.push none
    | other => out := out.push (some (← parseExactNat s!"{ctx}[{i}]" other))
  .ok out.toList

def parseWalnutsCase (idx : Nat) (j : Lean.Json) : Except String WalnutsDiffCase := do
  let ctx := s!"cases[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let op ← parseExactString s!"{ctx}.op" (← getField ctx obj "op")
  match op with
  | "cap_halvings" =>
    checkExactKeys ctx obj ["op", "max_halvings", "expected"]
    .ok (.capHalvings
      (← parseExactNat s!"{ctx}.max_halvings" (← getField ctx obj "max_halvings"))
      (← parseExactNat s!"{ctx}.expected" (← getField ctx obj "expected")))
  | "dyadic_steps" =>
    checkExactKeys ctx obj ["op", "k", "expected"]
    let k ← parseExactNat s!"{ctx}.k" (← getField ctx obj "k")
    if k >= 32 then
      throw s!"{ctx}.k: shift amount k={k} out of valid Rust u32 shift domain (requires k < 32)"
    .ok (.dyadicSteps k
      (← parseExactNat s!"{ctx}.expected" (← getField ctx obj "expected")))
  | "fold_step" =>
    checkExactKeys ctx obj ["op", "peaks", "inside", "below_low", "above_high", "expected_inside", "expected_peaks"]
    .ok (.foldStep
      (← parseExactNat s!"{ctx}.peaks" (← getField ctx obj "peaks"))
      (← parseExactBool s!"{ctx}.inside" (← getField ctx obj "inside"))
      (← parseExactBool s!"{ctx}.below_low" (← getField ctx obj "below_low"))
      (← parseExactBool s!"{ctx}.above_high" (← getField ctx obj "above_high"))
      (← parseExactBool s!"{ctx}.expected_inside" (← getField ctx obj "expected_inside"))
      (← parseExactNat s!"{ctx}.expected_peaks" (← getField ctx obj "expected_peaks")))
  | "keep_walnuts" =>
    checkExactKeys ctx obj ["op", "enable", "always_in_prod", "late_warmup_divergences", "n_warmup", "expected"]
    .ok (.keepWalnuts
      (← parseExactBool s!"{ctx}.enable" (← getField ctx obj "enable"))
      (← parseExactBool s!"{ctx}.always_in_prod" (← getField ctx obj "always_in_prod"))
      (← parseExactNat s!"{ctx}.late_warmup_divergences" (← getField ctx obj "late_warmup_divergences"))
      (← parseExactNat s!"{ctx}.n_warmup" (← getField ctx obj "n_warmup"))
      (← parseExactBool s!"{ctx}.expected" (← getField ctx obj "expected")))
  | "energy_guard" =>
    checkExactKeys ctx obj ["op", "h_start", "h_end", "max_dh", "expected"]
    .ok (.energyGuard
      (← parseExactInt s!"{ctx}.h_start" (← getField ctx obj "h_start"))
      (← parseExactInt s!"{ctx}.h_end" (← getField ctx obj "h_end"))
      (← parseExactNat s!"{ctx}.max_dh" (← getField ctx obj "max_dh"))
      (← parseExactBool s!"{ctx}.expected" (← getField ctx obj "expected")))
  | "deterministic_step" =>
    checkExactKeys ctx obj ["op", "k", "k_max", "fwd_err", "tol", "rev_errors", "expected"]
    let k ← parseExactNat s!"{ctx}.k" (← getField ctx obj "k")
    let kMax ← parseExactNat s!"{ctx}.k_max" (← getField ctx obj "k_max")
    if k > kMax then
      throw s!"{ctx}.k: dyadic level k={k} exceeds k_max={kMax}"
    let revErrs ← parseOptNatList s!"{ctx}.rev_errors" (← getField ctx obj "rev_errors")
    if revErrs.length != k then
      throw s!"{ctx}.rev_errors: expected length {k} (one reverse trial per coarser level 0..k-1 matching nuts.rs), got {revErrs.length}"
    let expStr ← parseExactString s!"{ctx}.expected" (← getField ctx obj "expected")
    let exp ← match WalnutsStepVerdict.ofWire? expStr with
      | some v => .ok v
      | none => .error s!"{ctx}.expected: unknown verdict '{expStr}'"
    .ok (.deterministicStep k kMax
      (← parseExactNat s!"{ctx}.fwd_err" (← getField ctx obj "fwd_err"))
      (← parseExactNat s!"{ctx}.tol" (← getField ctx obj "tol"))
      revErrs exp)
  | other => .error s!"{ctx}.op: unknown walnuts differential op '{other}'"

def parseWalnutsBatchString (text : String) : Except String WalnutsDiffBatch := do
  let j ← Lean.Json.parse text
  match j with
  | .arr a =>
    if a.isEmpty then
      throw "walnuts_batch: batch cases must be non-empty"
    let mut out : Array WalnutsDiffCase := Array.mkEmpty a.size
    for i in [:a.size] do
      out := out.push (← parseWalnutsCase i a[i]!)
    .ok { schema := expectedWalnutsSchema, cases := out }
  | .obj m =>
    checkExactKeys "walnuts_batch" m ["schema", "cases"]
    let schema ← parseExactString "walnuts_batch.schema" (← getField "walnuts_batch" m "schema")
    if schema != expectedWalnutsSchema then
      throw s!"unsupported walnuts-diff schema '{schema}'; expected '{expectedWalnutsSchema}'"
    let arr ← match (← getField "walnuts_batch" m "cases") with
      | .arr a => .ok a
      | _ => .error "walnuts_batch.cases: expected JSON array"
    if arr.isEmpty then
      throw "walnuts_batch.cases: batch cases must be non-empty"
    let mut out : Array WalnutsDiffCase := Array.mkEmpty arr.size
    for i in [:arr.size] do
      out := out.push (← parseWalnutsCase i arr[i]!)
    .ok { schema, cases := out }
  | _ => .error "walnuts_batch: expected JSON object or array"

/-- One test case for `plan_validator check-cert` (batch or standalone).
`expectedAdmitted` is always required so neither batch nor standalone differential checks
can silently succeed on an unspecified verdict. -/
structure CertCheckCase where
  name : String
  input : ExactNormCheckInput
  expectedAdmitted : Bool
  deriving DecidableEq, Repr, Inhabited

structure CertCheckBatch where
  schema : String
  cases : Array CertCheckCase
  deriving DecidableEq, Repr, Inhabited

private def parseCertSupports (ctx : String) (j : Lean.Json) : Except String (Array CertSupportKind) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut out : Array CertSupportKind := Array.mkEmpty arr.size
  for i in [:arr.size] do
    let s ← parseExactString s!"{ctx}[{i}]" arr[i]!
    match CertSupportKind.ofWire? s with
    | some k => out := out.push k
    | none => throw s!"{ctx}[{i}]: unknown support kind '{s}'"
  .ok out

private def parseNatArray (ctx : String) (j : Lean.Json) : Except String (Array Nat) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut out : Array Nat := Array.mkEmpty arr.size
  for i in [:arr.size] do
    out := out.push (← parseExactNat s!"{ctx}[{i}]" arr[i]!)
  .ok out

private def parseCertFactor (ctx : String) (j : Lean.Json) : Except String CertFactor := do
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let kind ← parseExactString s!"{ctx}.kind" (← getField ctx obj "kind")
  match kind with
  | "RawPotential" =>
    checkExactKeys ctx obj ["kind"]
    .ok .rawPotential
  | "PriorDist" =>
    checkAllowedKeys ctx obj ["kind", "target", "family"]
      ["modifier", "args_in_domain", "parents"]
    let target ← parseExactNat s!"{ctx}.target" (← getField ctx obj "target")
    let famStr ← parseExactString s!"{ctx}.family" (← getField ctx obj "family")
    let fam ← match CertDistFamily.ofWire? famStr with
      | some f => .ok f
      | none => .error s!"{ctx}.family: unknown distribution family '{famStr}'"
    let mod ← match obj.get? "modifier" with
      | none => .ok .none
      | some mj => do
        let ms ← parseExactString s!"{ctx}.modifier" mj
        match CertModifier.ofWire? ms with
        | some m => .ok m
        | none => .error s!"{ctx}.modifier: unknown modifier '{ms}'"
    let argsInDomain ← match obj.get? "args_in_domain" with
      | none => .ok true
      | some aj => parseExactBool s!"{ctx}.args_in_domain" aj
    let parents ← match obj.get? "parents" with
      | none => .ok #[]
      | some pj => parseNatArray s!"{ctx}.parents" pj
    .ok (.priorDist target fam mod argsInDomain parents)
  | other => .error s!"{ctx}.kind: unknown factor kind '{other}'"

private def parseCertFactors (ctx : String) (j : Lean.Json) : Except String (Array CertFactor) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array"
  let mut out : Array CertFactor := Array.mkEmpty arr.size
  for i in [:arr.size] do
    out := out.push (← parseCertFactor s!"{ctx}[{i}]" arr[i]!)
  .ok out

def parseCertCase (idx : Nat) (j : Lean.Json) : Except String CertCheckCase := do
  let ctx := s!"cases[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  checkAllowedKeys ctx obj ["var_supports", "factors", "expected_admitted"] ["name"]
  let name ← match obj.get? "name" with
    | none => .ok s!"case_{idx}"
    | some nj => parseExactString s!"{ctx}.name" nj
  let varSupports ← parseCertSupports s!"{ctx}.var_supports" (← getField ctx obj "var_supports")
  let factors ← parseCertFactors s!"{ctx}.factors" (← getField ctx obj "factors")
  let expectedAdmitted ←
    parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
  .ok { name, input := { varSupports, factors }, expectedAdmitted }

def parseCertBatchString (text : String) : Except String CertCheckBatch := do
  let j ← Lean.Json.parse text
  match j with
  | .arr a =>
    if a.isEmpty then
      throw "cert_batch: batch cases must be non-empty"
    let mut out : Array CertCheckCase := Array.mkEmpty a.size
    for i in [:a.size] do
      out := out.push (← parseCertCase i a[i]!)
    .ok { schema := expectedCertSchema, cases := out }
  | .obj m =>
    if m.contains "cases" then
      checkExactKeys "cert_batch" m ["schema", "cases"]
      let schema ← parseExactString "cert_batch.schema" (← getField "cert_batch" m "schema")
      if schema != expectedCertSchema then
        throw s!"unsupported exact-norm-cert schema '{schema}'; expected '{expectedCertSchema}'"
      let arr ← match (← getField "cert_batch" m "cases") with
        | .arr a => .ok a
        | _ => .error "cert_batch.cases: expected JSON array"
      if arr.isEmpty then
        throw "cert_batch.cases: batch cases must be non-empty"
      let mut out : Array CertCheckCase := Array.mkEmpty arr.size
      for i in [:arr.size] do
        out := out.push (← parseCertCase i arr[i]!)
      .ok { schema, cases := out }
    else
      let single ← parseCertCase 0 j
      .ok { schema := expectedCertSchema, cases := #[single] }
  | _ => .error "cert_batch: expected JSON object or array"


/-! ## Part 4: Strict JSON Decoders & Batch Differential Runners (`check-structural` & `check-sampler-gates`) -/

def expectedStructuralSchema : String := "structural-diff/v1"
def expectedSamplerGatesSchema : String := "sampler-gates-diff/v1"

/-- One differential test case for `plan_validator check-structural`.
Every case strictly requires all `expected_*` verdict fields (missing fields are rejected
at parse time rather than silently passing). -/
inductive StructuralDiffCase where
  | conjugateCollapse (name : String) (input : ConjugateCollapseInput)
      (expectedAdmitted : Bool) (expectedCollapsedDim : Nat)
      (expectedRedraw : Option RedrawFamily)
  | thinQr (name : String) (input : ThinQrInput) (expectedAdmitted : Bool)
  | helmertCollapse (name : String) (input : HelmertCollapseInput)
      (expectedAdmitted : Bool) (expectedReducedDim : Nat)
  | partialCentering (name : String) (input : PartialCenteringInput)
      (expectedAdmitted : Bool)
  | kroneckerGp (name : String) (input : KroneckerGpInput) (expectedAdmitted : Bool)
  deriving DecidableEq, Repr, Inhabited

structure StructuralDiffBatch where
  schema : String
  cases : Array StructuralDiffCase
  deriving DecidableEq, Repr, Inhabited

structure DiffEvalResult where
  idx : Nat
  op : String
  matched : Bool
  detail : Lean.Json
  mismatchMsg : Option String
  deriving Inhabited

private def redrawOptionToJson : Option RedrawFamily → Lean.Json
  | none => .null
  | some f => .str f.toWire

private def redrawOptionToString : Option RedrawFamily → String
  | none => "null"
  | some f => f.toWire

def evalStructuralCase (idx : Nat) : StructuralDiffCase → DiffEvalResult
  | .conjugateCollapse name input expAdm expDim expRedraw =>
    let actual := checkConjugateCollapse input
    let ok :=
      actual.admitted == expAdm &&
      actual.collapsedDim == expDim &&
      actual.redraw == expRedraw
    { idx, op := "conjugate_collapse", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "conjugate_collapse"),
        ("pair", .str input.pair.toWire),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual.admitted),
        ("expected_collapsed_dim", Lean.toJson expDim), ("actual_collapsed_dim", Lean.toJson actual.collapsedDim),
        ("expected_redraw", redrawOptionToJson expRedraw), ("actual_redraw", redrawOptionToJson actual.redraw),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, conjugate_collapse): expected (admitted={expAdm}, collapsed_dim={expDim}, redraw={redrawOptionToString expRedraw}), got (admitted={actual.admitted}, collapsed_dim={actual.collapsedDim}, redraw={redrawOptionToString actual.redraw})" }
  | .thinQr name input expAdm =>
    let actual := checkThinQr input
    let ok := actual == expAdm
    { idx, op := "thin_qr", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "thin_qr"),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, thin_qr): expected admitted={expAdm}, got {actual}" }
  | .helmertCollapse name input expAdm expRedDim =>
    let actual := checkHelmertCollapse input
    let ok := actual.admitted == expAdm && actual.reducedDim == expRedDim
    { idx, op := "helmert_collapse", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "helmert_collapse"),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual.admitted),
        ("expected_reduced_dim", Lean.toJson expRedDim), ("actual_reduced_dim", Lean.toJson actual.reducedDim),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, helmert_collapse): expected (admitted={expAdm}, reduced_dim={expRedDim}), got (admitted={actual.admitted}, reduced_dim={actual.reducedDim})" }
  | .partialCentering name input expAdm =>
    let actual := checkPartialCentering input
    let ok := actual == expAdm
    { idx, op := "partial_centering", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "partial_centering"),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, partial_centering): expected admitted={expAdm}, got {actual}" }
  | .kroneckerGp name input expAdm =>
    let actual := checkKroneckerGp input
    let ok := actual == expAdm
    { idx, op := "kronecker_gp", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "kronecker_gp"),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, kronecker_gp): expected admitted={expAdm}, got {actual}" }

private def parseCaseName (ctx : String) (idx : Nat)
    (obj : Std.TreeMap.Raw String Lean.Json compare) : Except String String :=
  match obj.get? "name" with
  | none => .ok s!"case_{idx}"
  | some nj => parseExactString s!"{ctx}.name" nj

private def parseExpectedRedraw (ctx : String) (j : Lean.Json) :
    Except String (Option RedrawFamily) :=
  match j with
  | .null => .ok none
  | .str s =>
    match RedrawFamily.ofWire? s with
    | some f => .ok (some f)
    | none => .error s!"{ctx}: unknown redraw family '{s}' (expected Beta, Gamma, Dirichlet, or null)"
  | _ => .error s!"{ctx}: expected redraw family string or null, got {j.compress}"

private def parseGpKernelKind (ctx : String) (j : Lean.Json) : Except String GpKernelKind := do
  let s ← parseExactString ctx j
  match GpKernelKind.ofWire? s with
  | some k => .ok k
  | none => .error s!"{ctx}: unknown GP kernel kind '{s}' (expected Rbf, Periodic, Matern12, Matern32, or Matern52)"

def parseStructuralCase (idx : Nat) (j : Lean.Json) : Except String StructuralDiffCase := do
  let ctx := s!"cases[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let op ← parseExactString s!"{ctx}.op" (← getField ctx obj "op")
  match op with
  | "conjugate_collapse" =>
    checkAllowedKeys ctx obj [
      "op", "pair", "group_count", "latent_dim", "has_factor_modifiers",
      "isolated_fiber", "hyperparams_positive", "obs_in_domain",
      "support_bounds_ref_latent", "expected_admitted",
      "expected_collapsed_dim", "expected_redraw"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let pairStr ← parseExactString s!"{ctx}.pair" (← getField ctx obj "pair")
    let pair ← match ConjugatePair.ofWire? pairStr with
      | some p => .ok p
      | none => .error s!"{ctx}.pair: unknown conjugate pair '{pairStr}' (expected BetaBinomial, GammaPoisson, or DirichletMultinomial)"
    let input : ConjugateCollapseInput := {
      pair,
      groupCount := ← parseExactNat s!"{ctx}.group_count" (← getField ctx obj "group_count"),
      latentDim := ← parseExactNat s!"{ctx}.latent_dim" (← getField ctx obj "latent_dim"),
      hasFactorModifiers := ← parseExactBool s!"{ctx}.has_factor_modifiers" (← getField ctx obj "has_factor_modifiers"),
      isolatedFiber := ← parseExactBool s!"{ctx}.isolated_fiber" (← getField ctx obj "isolated_fiber"),
      hyperparamsPositive := ← parseExactBool s!"{ctx}.hyperparams_positive" (← getField ctx obj "hyperparams_positive"),
      obsInDomain := ← parseExactBool s!"{ctx}.obs_in_domain" (← getField ctx obj "obs_in_domain"),
      supportBoundsRefLatent := ← parseExactBool s!"{ctx}.support_bounds_ref_latent" (← getField ctx obj "support_bounds_ref_latent")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    let expDim ← parseExactNat s!"{ctx}.expected_collapsed_dim" (← getField ctx obj "expected_collapsed_dim")
    let expRedraw ← parseExpectedRedraw s!"{ctx}.expected_redraw" (← getField ctx obj "expected_redraw")
    .ok (.conjugateCollapse name input expAdm expDim expRedraw)
  | "thin_qr" =>
    checkAllowedKeys ctx obj [
      "op", "n_obs", "n_pred", "data_only_design", "r_nonsingular",
      "linear_predictor_only", "scaled_stan_qr", "expected_admitted"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : ThinQrInput := {
      nObs := ← parseExactNat s!"{ctx}.n_obs" (← getField ctx obj "n_obs"),
      nPred := ← parseExactNat s!"{ctx}.n_pred" (← getField ctx obj "n_pred"),
      dataOnlyDesign := ← parseExactBool s!"{ctx}.data_only_design" (← getField ctx obj "data_only_design"),
      rNonsingular := ← parseExactBool s!"{ctx}.r_nonsingular" (← getField ctx obj "r_nonsingular"),
      linearPredictorOnly := ← parseExactBool s!"{ctx}.linear_predictor_only" (← getField ctx obj "linear_predictor_only"),
      scaledStanQr := ← parseExactBool s!"{ctx}.scaled_stan_qr" (← getField ctx obj "scaled_stan_qr")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    .ok (.thinQr name input expAdm)
  | "helmert_collapse" =>
    checkAllowedKeys ctx obj [
      "op", "n_groups", "gaussian_intercept_prior", "gaussian_group_prior",
      "additive_with_intercept", "isolated_from_other_factors",
      "support_bounds_ref_group", "expected_admitted", "expected_reduced_dim"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : HelmertCollapseInput := {
      nGroups := ← parseExactNat s!"{ctx}.n_groups" (← getField ctx obj "n_groups"),
      gaussianInterceptPrior := ← parseExactBool s!"{ctx}.gaussian_intercept_prior" (← getField ctx obj "gaussian_intercept_prior"),
      gaussianGroupPrior := ← parseExactBool s!"{ctx}.gaussian_group_prior" (← getField ctx obj "gaussian_group_prior"),
      additiveWithIntercept := ← parseExactBool s!"{ctx}.additive_with_intercept" (← getField ctx obj "additive_with_intercept"),
      isolatedFromOtherFactors := ← parseExactBool s!"{ctx}.isolated_from_other_factors" (← getField ctx obj "isolated_from_other_factors"),
      supportBoundsRefGroup := ← parseExactBool s!"{ctx}.support_bounds_ref_group" (← getField ctx obj "support_bounds_ref_group")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    let expRedDim ← parseExactNat s!"{ctx}.expected_reduced_dim" (← getField ctx obj "expected_reduced_dim")
    .ok (.helmertCollapse name input expAdm expRedDim)
  | "partial_centering" =>
    checkAllowedKeys ctx obj [
      "op", "alpha_num", "alpha_den", "gaussian_parent",
      "scale_positive", "support_bounds_ref_var", "expected_admitted"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : PartialCenteringInput := {
      alphaNum := ← parseExactNat s!"{ctx}.alpha_num" (← getField ctx obj "alpha_num"),
      alphaDen := ← parseExactNat s!"{ctx}.alpha_den" (← getField ctx obj "alpha_den"),
      gaussianParent := ← parseExactBool s!"{ctx}.gaussian_parent" (← getField ctx obj "gaussian_parent"),
      scalePositive := ← parseExactBool s!"{ctx}.scale_positive" (← getField ctx obj "scale_positive"),
      supportBoundsRefVar := ← parseExactBool s!"{ctx}.support_bounds_ref_var" (← getField ctx obj "support_bounds_ref_var")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    .ok (.partialCentering name input expAdm)
  | "kronecker_gp" =>
    checkAllowedKeys ctx obj [
      "op", "n1", "n2", "total_obs", "kernel1", "kernel2",
      "hyperparams_positive", "noise_positive",
      "period_positive1", "period_positive2", "expected_admitted"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : KroneckerGpInput := {
      n1 := ← parseExactNat s!"{ctx}.n1" (← getField ctx obj "n1"),
      n2 := ← parseExactNat s!"{ctx}.n2" (← getField ctx obj "n2"),
      totalObs := ← parseExactNat s!"{ctx}.total_obs" (← getField ctx obj "total_obs"),
      kernel1 := ← parseGpKernelKind s!"{ctx}.kernel1" (← getField ctx obj "kernel1"),
      kernel2 := ← parseGpKernelKind s!"{ctx}.kernel2" (← getField ctx obj "kernel2"),
      hyperparamsPositive := ← parseExactBool s!"{ctx}.hyperparams_positive" (← getField ctx obj "hyperparams_positive"),
      noisePositive := ← parseExactBool s!"{ctx}.noise_positive" (← getField ctx obj "noise_positive"),
      periodPositive1 := ← parseExactBool s!"{ctx}.period_positive1" (← getField ctx obj "period_positive1"),
      periodPositive2 := ← parseExactBool s!"{ctx}.period_positive2" (← getField ctx obj "period_positive2")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    .ok (.kroneckerGp name input expAdm)
  | other => .error s!"{ctx}.op: unknown structural differential op '{other}'"

def parseStructuralBatchString (text : String) : Except String StructuralDiffBatch := do
  let j ← Lean.Json.parse text
  match j with
  | .arr a =>
    if a.isEmpty then
      throw "structural_batch: batch cases must be non-empty"
    let mut out : Array StructuralDiffCase := Array.mkEmpty a.size
    for i in [:a.size] do
      out := out.push (← parseStructuralCase i a[i]!)
    .ok { schema := expectedStructuralSchema, cases := out }
  | .obj m =>
    if m.contains "cases" then
      checkExactKeys "structural_batch" m ["schema", "cases"]
      let schema ← parseExactString "structural_batch.schema" (← getField "structural_batch" m "schema")
      if schema != expectedStructuralSchema then
        throw s!"unsupported structural-diff schema '{schema}'; expected '{expectedStructuralSchema}'"
      let arr ← match (← getField "structural_batch" m "cases") with
        | .arr a => .ok a
        | _ => .error "structural_batch.cases: expected JSON array"
      if arr.isEmpty then
        throw "structural_batch.cases: batch cases must be non-empty"
      let mut out : Array StructuralDiffCase := Array.mkEmpty arr.size
      for i in [:arr.size] do
        out := out.push (← parseStructuralCase i arr[i]!)
      .ok { schema, cases := out }
    else if m.contains "op" then
      let single ← parseStructuralCase 0 j
      .ok { schema := expectedStructuralSchema, cases := #[single] }
    else
      .error "structural_batch: expected batch object with 'schema' and 'cases', or standalone case object with 'op'"
  | _ => .error "structural_batch: expected JSON object or array"

/-- One differential test case for `plan_validator check-sampler-gates`.
Every case strictly requires its `expected_kernel` / `expected_admitted` verdict field. -/
inductive SamplerGateDiffCase where
  | essAsisGate (name : String) (input : EssAsisGateInput) (expectedKernel : SelectedKernel)
  | omelyanMn2Gate (name : String) (input : OmelyanMn2GateInput) (expectedAdmitted : Bool)
  deriving DecidableEq, Repr, Inhabited

structure SamplerGateDiffBatch where
  schema : String
  cases : Array SamplerGateDiffCase
  deriving DecidableEq, Repr, Inhabited

def evalSamplerGateCase (idx : Nat) : SamplerGateDiffCase → DiffEvalResult
  | .essAsisGate name input expKernel =>
    let actual := selectEssAsisOrWalnuts input
    let ok := actual == expKernel
    { idx, op := "ess_asis_gate", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "ess_asis_gate"),
        ("mean_f_lik_evals_x1000", Lean.toJson input.meanFLikEvalsX1000),
        ("threshold_x1000", Lean.toJson essAsisSharpnessThresholdX1000),
        ("expected_kernel", .str expKernel.toWire), ("actual_kernel", .str actual.toWire),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, ess_asis_gate): expected kernel={expKernel.toWire}, got {actual.toWire}" }
  | .omelyanMn2Gate name input expAdm =>
    let actual := checkOmelyanMn2Gate input
    let ok := actual == expAdm
    { idx, op := "omelyan_mn2_gate", matched := ok,
      detail := Lean.Json.mkObj [
        ("case", Lean.toJson idx), ("name", .str name), ("op", .str "omelyan_mn2_gate"),
        ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actual),
        ("matched", .bool ok)
      ],
      mismatchMsg := if ok then none else
        some s!"case {idx} ({name}, omelyan_mn2_gate): expected admitted={expAdm}, got {actual}" }

def parseSamplerGateCase (idx : Nat) (j : Lean.Json) : Except String SamplerGateDiffCase := do
  let ctx := s!"cases[{idx}]"
  let obj ← match j with
    | .obj m => .ok m
    | _ => .error s!"{ctx}: expected JSON object"
  let op ← parseExactString s!"{ctx}.op" (← getField ctx obj "op")
  match op with
  | "ess_asis_gate" =>
    checkAllowedKeys ctx obj [
      "op", "decided_in_warmup", "eligible_gaussian_prior",
      "mean_f_lik_evals_x1000", "asis_enabled", "expected_kernel"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : EssAsisGateInput := {
      decidedInWarmup := ← parseExactBool s!"{ctx}.decided_in_warmup" (← getField ctx obj "decided_in_warmup"),
      eligibleGaussianPrior := ← parseExactBool s!"{ctx}.eligible_gaussian_prior" (← getField ctx obj "eligible_gaussian_prior"),
      meanFLikEvalsX1000 := ← parseExactNat s!"{ctx}.mean_f_lik_evals_x1000" (← getField ctx obj "mean_f_lik_evals_x1000"),
      asisEnabled := ← parseExactBool s!"{ctx}.asis_enabled" (← getField ctx obj "asis_enabled")
    }
    let expStr ← parseExactString s!"{ctx}.expected_kernel" (← getField ctx obj "expected_kernel")
    let expKernel ← match SelectedKernel.ofWire? expStr with
      | some k => .ok k
      | none => .error s!"{ctx}.expected_kernel: unknown kernel '{expStr}' (expected EssAsis or AdaptiveWalnuts)"
    .ok (.essAsisGate name input expKernel)
  | "omelyan_mn2_gate" =>
    checkAllowedKeys ctx obj [
      "op", "frozen_in_production", "symmetric_dh_guard", "max_dh_positive",
      "num_steps", "stage_weights_sum_unity", "smooth_target", "expected_admitted"
    ] ["name"]
    let name ← parseCaseName ctx idx obj
    let input : OmelyanMn2GateInput := {
      frozenInProduction := ← parseExactBool s!"{ctx}.frozen_in_production" (← getField ctx obj "frozen_in_production"),
      symmetricDhGuard := ← parseExactBool s!"{ctx}.symmetric_dh_guard" (← getField ctx obj "symmetric_dh_guard"),
      maxDhPositive := ← parseExactBool s!"{ctx}.max_dh_positive" (← getField ctx obj "max_dh_positive"),
      numSteps := ← parseExactNat s!"{ctx}.num_steps" (← getField ctx obj "num_steps"),
      stageWeightsSumUnity := ← parseExactBool s!"{ctx}.stage_weights_sum_unity" (← getField ctx obj "stage_weights_sum_unity"),
      smoothTarget := ← parseExactBool s!"{ctx}.smooth_target" (← getField ctx obj "smooth_target")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    .ok (.omelyanMn2Gate name input expAdm)
  | other => .error s!"{ctx}.op: unknown sampler gate op '{other}'"

def parseSamplerGatesBatchString (text : String) : Except String SamplerGateDiffBatch := do
  let j ← Lean.Json.parse text
  match j with
  | .arr a =>
    if a.isEmpty then
      throw "sampler_gates_batch: batch cases must be non-empty"
    let mut out : Array SamplerGateDiffCase := Array.mkEmpty a.size
    for i in [:a.size] do
      out := out.push (← parseSamplerGateCase i a[i]!)
    .ok { schema := expectedSamplerGatesSchema, cases := out }
  | .obj m =>
    if m.contains "cases" then
      checkExactKeys "sampler_gates_batch" m ["schema", "cases"]
      let schema ← parseExactString "sampler_gates_batch.schema" (← getField "sampler_gates_batch" m "schema")
      if schema != expectedSamplerGatesSchema then
        throw s!"unsupported sampler-gates-diff schema '{schema}'; expected '{expectedSamplerGatesSchema}'"
      let arr ← match (← getField "sampler_gates_batch" m "cases") with
        | .arr a => .ok a
        | _ => .error "sampler_gates_batch.cases: expected JSON array"
      if arr.isEmpty then
        throw "sampler_gates_batch.cases: batch cases must be non-empty"
      let mut out : Array SamplerGateDiffCase := Array.mkEmpty arr.size
      for i in [:arr.size] do
        out := out.push (← parseSamplerGateCase i arr[i]!)
      .ok { schema, cases := out }
    else if m.contains "op" then
      let single ← parseSamplerGateCase 0 j
      .ok { schema := expectedSamplerGatesSchema, cases := #[single] }
    else
      .error "sampler_gates_batch: expected batch object with 'schema' and 'cases', or standalone case object with 'op'"
  | _ => .error "sampler_gates_batch: expected JSON object or array"


/-! ## Unified RFC Receipt Formatting & CLI Subcommand Runners -/

private def planAssumedList : Array Lean.Json := #[
  .str "Rust emitted the plan snapshot faithfully (matching frozen, log_det, norm, var_supports, support_deps, kernel, mode, fit_scheme)",
  .str "RealizesNode sample-law premise: each Sample node targets the normalized probability law of the corresponding unnormalized Cascade.targetMeasure / pullback / eliminated density (finite positive total mass 0 < Z < ∞; Cascade/Specs/PilotSpec.lean defines targetMeasure as an unnormalized measure)",
  .str "RealizesNode pushforward & bridge-estimand premises: PushForward applies the exact forward map T of its frozen transport, and BridgeLogZ implements an estimator of (env.meas m).totalMass whenever law(draws) = measure",
  .str "Runtime transport parameters satisfy proved family preconditions (GroupWhitening edges / invertible AffineWhitening S with det S ≠ 0 / valid QuadraticShear)",
  .str "Eliminate pass denotes a valid fiberwise SoundRewrite for this target, var_supports truthfully marks Bounded/Discrete coordinates, and support_deps over-approximates cross-variable support references",
  .str "IEEE-754 finiteness, PilotFrozen runtime discipline, and BasinEvidence ratio hypotheses (MarginalSample for One; BiasedIndepChainsSample with stated burn-in budget η ≥ 0 for IndepChains) hold"
]

private def rewriteAssumedList : Array Lean.Json :=
  planAssumedList.push (.str "TargetsAgree: matching Target(name, dim, norm) nodes with identical (name, dim, norm) in before and after denote the exact same base unnormalized density measure")

private def traceAssumedList : Array Lean.Json :=
  rewriteAssumedList.push (.str "Lowering trace flags (HoistInvariant.invariant_kind, HoistPosGuard flags, HoistGuard.state_dependent, and ArenaReuse slice offsets) truthfully reflect the lowered IR and runtime ScratchArena")

private def contractAssumedList : Array Lean.Json := #[
  .str "The imperative executor executes the contract statements in order with matching transport validity, elimination support predicates, and ScratchArena slice bounds",
  .str "BasinEvidence statements satisfy MarginalSample (One) or BiasedIndepChainsSample (IndepChains) given discarded PilotFrozen pilot chains"
]

private def diffRefAssumedList : Array Lean.Json := #[
  .str "Rust caller serialized exact integer/boolean/enum inputs from the production implementation under test"
]

private def structuralDiffAssumedList : Array Lean.Json := #[
  .str "Rust caller serialized exact integer/rational/boolean/enum structural rewrite inputs faithfully from the compiler pass under test",
  .str "Compiler-declared structural preconditions (isolated_fiber, hyperparams_positive, obs_in_domain, r_nonsingular, linear_predictor_only, gaussian_parent, scale_positive, etc.) truthfully hold for the target model IR"
]

private def samplerGatesAssumedList : Array Lean.Json := #[
  .str "Rust caller serialized exact scaled integer (mean_f_lik_evals_x1000), step count, boolean, and kernel enum inputs faithfully from the sampler configuration under test",
  .str "Runtime sampler honors warmup-only freeze discipline and symmetric energy-error guard preconditions as declared"
]

private def planClaimedByOptimizer : Array Lean.Json := #[
  .str "schedule block (uninterpreted by check-plan; lowering invariants are checked by check-trace and check-contract, while SIMD/AVX2/codegen parity is covered by Rust differential tests)",
  .str "Eliminate pass implementation formula (LogQuad/DenseGp/Hmm/Schur tag is unchecked metadata in check-plan)",
  .str "IEEE-754 floating-point rounding, MCMC convergence, mixing quality, and finite-sample Monte Carlo variance"
]

private def traceClaimedByOptimizer : Array Lean.Json := #[
  .str "HoistPosGuard (data_domain_proved, param_bijector_pos, state_dependent): optimizer-declared booleans (runtime f64 AssertPosFinite must remain for IEEE-754 exp underflow/overflow)",
  .str "HoistInvariant (invariant_kind != ThetaDependent): optimizer-declared invariance classification",
  .str "PlateBatch / ElideInteriorLogProb / HoistGuard / ShareDiag / ArenaReuse buffer offsets: optimizer-declared lowering witnesses; Lean checks structural consistency and multi-step clobber/moved-buffer drift, not Rust/LLVM codegen fidelity"
]

private def contractClaimedByOptimizer : Array Lean.Json := #[
  .str "Relational estimand equivalence between distinct programs (single-trace contracts check imperative freeze/arena safety; use check-rewrite / check-trace for relational equivalence)",
  .str "Hardware SIMD/codegen equivalence, IEEE-754 rounding, and MCMC convergence"
]

private def diffRefClaimedByOptimizer : Array Lean.Json := #[
  .str "Floating-point trajectory arithmetic outside the exact discrete/integer/structural predicates checked in DiffRef (covered by Rust numerical tests)"
]

private def structuralDiffClaimedByOptimizer : Array Lean.Json := #[
  .str "Floating-point linear algebra (Thin-QR factorization, Helmert orthogonalization, Kronecker eigendecomposition), posterior redraw numerical accuracy, and Rust IR lowering fidelity outside the exact structural admission predicates checked in DiffRef"
]

private def samplerGatesClaimedByOptimizer : Array Lean.Json := #[
  .str "Floating-point symplectic integration accuracy, ESS/ASIS slice-stepping trajectories, IEEE-754 rounding, and finite-sample MCMC mixing diagnostics outside the exact discrete/integer gate predicates checked in DiffRef"
]

private def describeProvedClaims (infos : Array NodeInfo) (outputs : Array Nat) : Array Lean.Json :=
  (outputs.toList.filterMap fun o =>
    match (infos[o]? : Option NodeInfo) with
    | some (.bridgeLogZ _ _ _ rootName rootDim nChains rootNorm reqNorm) =>
        let kind := match reqNorm with
          | .exactNorm => "AbsoluteEvidence (ExactNorm)"
          | .upToConstant => "RelativeLogZ (UpToConstant)"
        some (.str s!"output[{o}] BridgeLogZ ({kind}, n_chains={nChains}, root_norm={rootNorm.toWire}): structural law-match, NormTag compatibility (ExactNorm demands ExactNorm root), and total-mass invariance mass(measure) = mass({rootName}, dim={rootDim}) across Eliminate + nested Pullback given Realizes (NumenomicsPlan.checkPlan_bridgeLogZ_sound)")
    | some (.basinEvidence _ _ _ rootName rootDim nChains mode fitScheme rootNorm) =>
        match mode with
        | .one =>
            some (.str s!"output[{o}] BasinEvidence(mode=One, fit_scheme={fitScheme.toWire}, n_chains={nChains}, root_norm={rootNorm.toWire}) on mass({rootName}, dim={rootDim}): structural checks pass and averaged multi-tilt upperTest is an EValue on μ_pilot × μ_prod given Realizes + MarginalSample (NumenomicsPlan.checkPlan_basinEvidence_sound)")
        | .indepChains =>
            some (.str s!"output[{o}] BasinEvidence(mode=IndepChains, fit_scheme={fitScheme.toWire}, n_chains={nChains}, root_norm={rootNorm.toWire}) on mass({rootName}, dim={rootDim}): structural checks pass and averaged multi-tilt upperTestIndepChainsBiased is an EValue on μ_pilot × μ_prod given Realizes + BiasedIndepChainsSample with burn-in budget η ≥ 0 (NumenomicsPlan.checkPlan_basinEvidence_sound)")
        | .guardedIndepChains | .bulkEss => none
    | some (.draws _ _ rootName rootDim localDim nChains kernel _ isBase rootNorm) =>
        let space := if isBase then "base" else "transformed/reduced"
        some (.str s!"output[{o}] Draws ({nChains} chains, kernel={kernel.toWire}, root_norm={rootNorm.toWire}): structurally well-typed {space}-space draws (dim={localDim}) preserving total-mass correspondence with {rootName} (root_dim={rootDim}) given Realizes (NumenomicsPlan.checkPlan_sound)")
    | some (.baseMeasure name dim norm) =>
        some (.str s!"output[{o}] Target({name}, dim={dim}, norm={norm.toWire}): structurally valid base unnormalized density measure given Realizes")
    | some (.elimMeasure _ pass _ rootName rootDim localDim norm) =>
        let reqSup := if pass.isDiscrete then "Discrete" else "Real"
        some (.str s!"output[{o}] Eliminate(tag={pass.toWire}, {rootDim}→{localDim}, norm={norm.toWire}): preserves total mass({rootName}) with Lean-checked {reqSup} eliminated supports and support-dependency admission given Realizes")
    | some (.pullbackMeasure _ _ fam _ rootName rootDim localDim _ norm) =>
        some (.str s!"output[{o}] Pullback({fam.toWire}, dim={localDim}, norm={norm.toWire}): preserves total mass({rootName}, root_dim={rootDim}) under frozen diffeomorphism with log_det=true given Realizes")
    | _ => none).toArray

private def renderRejected (mode : String) (code : String) (msg : String)
    (assumed : Array Lean.Json := planAssumedList)
    (claimed : Array Lean.Json := planClaimedByOptimizer)
    (extra : List (String × Lean.Json) := []) : Lean.Json :=
  Lean.Json.mkObj ([
    ("status", .str "REJECTED"),
    ("mode", .str mode),
    ("proved_if_assumptions_hold", .arr #[]),
    ("assumed", .arr assumed),
    ("claimed_by_optimizer", .arr claimed),
    ("errors", .arr #[Lean.Json.mkObj [("code", .str code), ("message", .str msg)]])
  ] ++ extra)

private def renderCheckAccepted (plan : InferencePlan) (infos : Array NodeInfo) : Lean.Json :=
  Lean.Json.mkObj [
    ("status", .str "ACCEPTED"),
    ("mode", .str "check-plan"),
    ("schema", .str plan.schema),
    ("proved_if_assumptions_hold", .arr (describeProvedClaims infos plan.outputs)),
    ("assumed", .arr planAssumedList),
    ("claimed_by_optimizer", .arr planClaimedByOptimizer),
    ("parsed_plan", plan.toSemanticJson),
    ("errors", .arr #[])
  ]

private def renderRewriteAccepted (before after : InferencePlan)
    (norms : Array NormalizedOutput) : Lean.Json :=
  Lean.Json.mkObj [
    ("status", .str "ACCEPTED"),
    ("mode", .str "check-rewrite"),
    ("schema", .str after.schema),
    ("proved_if_assumptions_hold", .arr #[
      .str "Both plans pass NumenomicsPlan.checkPlan and agree on every normalized output via NumenomicsPlan.checkRewrite_sound given Realizes + TargetsAgree (matching root Target(name, dim, norm), n_chains, NormTag, BasinMode, and FitScheme)",
      .str "Non-base Measure/Draws outputs, silent n_chains changes (including on BridgeLogZ, Draws, and BasinEvidence), root or BridgeLogZ NormTag flips, and mode downgrades are rejected"
    ]),
    ("assumed", .arr rewriteAssumedList),
    ("claimed_by_optimizer", .arr planClaimedByOptimizer),
    ("normalized_outputs", .arr (norms.map NormalizedOutput.toJson)),
    ("before_plan", before.toSemanticJson),
    ("after_plan", after.toSemanticJson),
    ("errors", .arr #[])
  ]

private def renderTraceAccepted (trace : RewriteTrace) (norms : Array NormalizedOutput) : Lean.Json :=
  Lean.Json.mkObj [
    ("status", .str "ACCEPTED"),
    ("mode", .str "check-trace"),
    ("schema", .str trace.schema),
    ("step_count", Lean.toJson trace.steps.size),
    ("step_rules", .arr (trace.steps.map fun s => .str s.ruleName)),
    ("proved_if_assumptions_hold", .arr #[
      .str "checkTrace certifies checkRewrite initial final = .ok norms (NumenomicsPlan.RewriteWitness.checkTrace_sound -> checkRewrite_sound)",
      .str "Strict rewrite-before-lowering phase order enforced: every ElideInteriorLogProb and PlateBatch step targets an Hmc Sample node in trace.final with 1 <= batch_width <= n_chains (NumenomicsPlan.RewriteWitness.checkTrace_lowering_matches_final)",
      .str "All ArenaReuse steps satisfy single-step write/read preservation (checkArenaStep_disjoint_sound -> arena_disjoint_write_sound) and pairwise write/write disjointness + commutativity (checkArenaStep_writeWrite_disjoint_sound -> arena_disjoint_writes_comm), plus multi-step moved-buffer and clobbered-read drift checks"
    ]),
    ("assumed", .arr traceAssumedList),
    ("claimed_by_optimizer", .arr traceClaimedByOptimizer),
    ("normalized_outputs", .arr (norms.map NormalizedOutput.toJson)),
    ("errors", .arr #[])
  ]

private def renderContractAccepted (prog : ContractProgram) (summary : ContractSummary) : Lean.Json :=
  Lean.Json.mkObj [
    ("status", .str "ACCEPTED"),
    ("mode", .str "check-contract"),
    ("schema", .str prog.schema),
    ("arena_size", Lean.toJson prog.arenaSize),
    ("stmt_count", Lean.toJson prog.stmts.size),
    ("arena_writes_verified", Lean.toJson summary.arenaWritesVerified),
    ("bridge_targets", .arr (summary.bridgeTargets.toArray.map fun (n, d, nt) =>
      Lean.Json.mkObj [("target", .str n), ("dim", Lean.toJson d), ("norm", .str nt.toWire)])),
    ("basin_checks", .arr (summary.basinChecks.toArray.map fun (n, d, k, m, f) =>
      Lean.Json.mkObj [
        ("target", .str n), ("dim", Lean.toJson d), ("n_chains", Lean.toJson k),
        ("mode", .str m.toWire), ("fit_scheme", .str f.toWire)
      ])),
    ("proved_if_assumptions_hold", .arr #[
      .str "Every imperative statement discharged all requires preconditions over erased GhostEnv (NumenomicsPlan.Contract.checkContract_sound -> SummarySound)",
      .str "Stateful FitTransport -> FreezeTransport lifecycle enforced; SSA binding prevents shadowing; all arena slices strictly in-bounds and live-disjoint; all KernelWrite steps satisfy pairwise disjoint writes and writes ∩ reads = ∅ (NumenomicsPlan.Contract.kernelWrite_disjoint_sound -> arena_disjoint_write_sound)"
    ]),
    ("assumed", .arr contractAssumedList),
    ("claimed_by_optimizer", .arr contractClaimedByOptimizer),
    ("errors", .arr #[])
  ]

def runCheckPlan (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-plan" "IO_ERROR" (toString e)).pretty
    return 1
  match parsePlanString text with
  | .error msg =>
    IO.println (renderRejected "check-plan" "PARSE_ERROR" msg).pretty
    return 1
  | .ok plan =>
    match checkPlan plan with
    | .error err =>
      IO.println (renderRejected "check-plan" err.code err.describe
        planAssumedList planClaimedByOptimizer [("parsed_plan", plan.toSemanticJson)]).pretty
      return 1
    | .ok infos =>
      IO.println (renderCheckAccepted plan infos).pretty
      return 0

private def runCheckRewritePlans (beforePlan afterPlan : InferencePlan) : IO UInt32 :=
  match checkRewrite beforePlan afterPlan with
  | .error err => do
    IO.println (renderRejected "check-rewrite" err.code err.describe rewriteAssumedList planClaimedByOptimizer).pretty
    return 1
  | .ok norms => do
    IO.println (renderRewriteAccepted beforePlan afterPlan norms).pretty
    return 0

def runCheckRewritePairFile (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-rewrite" "IO_ERROR" (toString e) rewriteAssumedList planClaimedByOptimizer).pretty
    return 1
  match parseRewritePairString text with
  | .error msg =>
    IO.println (renderRejected "check-rewrite" "PARSE_ERROR" msg rewriteAssumedList planClaimedByOptimizer).pretty
    return 1
  | .ok (beforePlan, afterPlan) => runCheckRewritePlans beforePlan afterPlan

def runCheckRewriteTwoFiles (beforePath afterPath : String) : IO UInt32 := do
  let beforeText ← try IO.FS.readFile beforePath catch e => do
    IO.println (renderRejected "check-rewrite" "IO_ERROR" s!"before: {e}" rewriteAssumedList planClaimedByOptimizer).pretty
    return 1
  let afterText ← try IO.FS.readFile afterPath catch e => do
    IO.println (renderRejected "check-rewrite" "IO_ERROR" s!"after: {e}" rewriteAssumedList planClaimedByOptimizer).pretty
    return 1
  let beforePlan ← match parsePlanString beforeText with
    | .error msg =>
      IO.println (renderRejected "check-rewrite" "PARSE_ERROR_BEFORE" msg rewriteAssumedList planClaimedByOptimizer).pretty
      return 1
    | .ok p => pure p
  let afterPlan ← match parsePlanString afterText with
    | .error msg =>
      IO.println (renderRejected "check-rewrite" "PARSE_ERROR_AFTER" msg rewriteAssumedList planClaimedByOptimizer).pretty
      return 1
    | .ok p => pure p
  runCheckRewritePlans beforePlan afterPlan

def runCheckTrace (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-trace" "IO_ERROR" (toString e) traceAssumedList traceClaimedByOptimizer).pretty
    return 1
  match parseTraceString text with
  | .error msg =>
    IO.println (renderRejected "check-trace" "PARSE_ERROR" msg traceAssumedList traceClaimedByOptimizer).pretty
    return 1
  | .ok trace =>
    match checkTrace trace with
    | .error err =>
      IO.println (renderRejected "check-trace" err.code err.describe traceAssumedList traceClaimedByOptimizer).pretty
      return 1
    | .ok norms =>
      IO.println (renderTraceAccepted trace norms).pretty
      return 0

def runCheckContract (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-contract" "IO_ERROR" (toString e) contractAssumedList contractClaimedByOptimizer).pretty
    return 1
  match parseContractString text with
  | .error msg =>
    IO.println (renderRejected "check-contract" "PARSE_ERROR" msg contractAssumedList contractClaimedByOptimizer).pretty
    return 1
  | .ok prog =>
    match checkContract prog with
    | .error (.badSchema got) =>
      IO.println (renderRejected "check-contract" "BAD_CONTRACT_SCHEMA"
        s!"unsupported contract schema '{got}'; expected '{expectedContractSchema}'"
        contractAssumedList contractClaimedByOptimizer).pretty
      return 1
    | .error (.requiresFailed line code clause) =>
      IO.println (renderRejected "check-contract" code s!"line {line}: {clause}"
        contractAssumedList contractClaimedByOptimizer).pretty
      return 1
    | .ok summary =>
      IO.println (renderContractAccepted prog summary).pretty
      return 0

def runCheckWalnuts (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-walnuts" "IO_ERROR" (toString e) diffRefAssumedList diffRefClaimedByOptimizer).pretty
    return 1
  match parseWalnutsBatchString text with
  | .error msg =>
    IO.println (renderRejected "check-walnuts" "PARSE_ERROR" msg diffRefAssumedList diffRefClaimedByOptimizer).pretty
    return 1
  | .ok batch =>
    let mut results : Array Lean.Json := Array.mkEmpty batch.cases.size
    let mut errors : Array Lean.Json := #[]
    for i in [:batch.cases.size] do
      let res := evalWalnutsCase i batch.cases[i]!
      results := results.push res.detail
      match res.mismatchMsg with
      | none => pure ()
      | some msg =>
        errors := errors.push (Lean.Json.mkObj [
          ("code", .str "WALNUTS_DIFF_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-walnuts"),
      ("schema", .str batch.schema),
      ("case_count", Lean.toJson batch.cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr (if ok then #[
        .str "Every WALNUTS differential case matches the proved Lean 4 reference functions (walnutsCapHalvings_le_ten, walnutsDyadicSteps_bounds, foldInsideStep_stay_inside, foldPeaksStep_increment_iff, keepWalnuts_spec, walnutsEnergyGuard_symm, walnutsDeterministicStep_accepted_iff)"
      ] else #[])),
      ("assumed", .arr diffRefAssumedList),
      ("claimed_by_optimizer", .arr diffRefClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

def runCheckCert (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-cert" "IO_ERROR" (toString e) diffRefAssumedList diffRefClaimedByOptimizer).pretty
    return 1
  match parseCertBatchString text with
  | .error msg =>
    IO.println (renderRejected "check-cert" "PARSE_ERROR" msg diffRefAssumedList diffRefClaimedByOptimizer).pretty
    return 1
  | .ok batch =>
    let mut results : Array Lean.Json := Array.mkEmpty batch.cases.size
    let mut errors : Array Lean.Json := #[]
    for i in [:batch.cases.size] do
      let c := batch.cases[i]!
      let checkRes := checkExactNormAdmission c.input
      let admitted := checkRes.isOk
      let reasonJson : Lean.Json := match checkRes with
        | .ok () => .null
        | .error r => .str r
      let matched := admitted == c.expectedAdmitted
      results := results.push (Lean.Json.mkObj [
        ("case", Lean.toJson i),
        ("name", .str c.name),
        ("admitted", .bool admitted),
        ("expected_admitted", .bool c.expectedAdmitted),
        ("matched", .bool matched),
        ("reason", reasonJson)
      ])
      if !matched then
        let msg := s!"case {i} ({c.name}): expected admitted={c.expectedAdmitted}, got admitted={admitted} ({match checkRes with | .error r => r | .ok () => "ok"})"
        errors := errors.push (Lean.Json.mkObj [
          ("code", .str "CERT_ADMISSION_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-cert"),
      ("schema", .str batch.schema),
      ("case_count", Lean.toJson batch.cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr (if ok then #[
        .str "Every exact-normalization admission verdict is backed by the iff decision soundness theorem NumenomicsPlan.DiffRef.checkExactNormAdmission_sound (checkExactNormAdmission input = .ok () <-> ExactNormAdmissible input)"
      ] else #[])),
      ("assumed", .arr diffRefAssumedList),
      ("claimed_by_optimizer", .arr diffRefClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

def runCheckStructural (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-structural" "IO_ERROR" (toString e) structuralDiffAssumedList structuralDiffClaimedByOptimizer).pretty
    return 1
  match parseStructuralBatchString text with
  | .error msg =>
    IO.println (renderRejected "check-structural" "PARSE_ERROR" msg structuralDiffAssumedList structuralDiffClaimedByOptimizer).pretty
    return 1
  | .ok batch =>
    let mut results : Array Lean.Json := Array.mkEmpty batch.cases.size
    let mut errors : Array Lean.Json := #[]
    for i in [:batch.cases.size] do
      let res := evalStructuralCase i batch.cases[i]!
      results := results.push res.detail
      match res.mismatchMsg with
      | none => pure ()
      | some msg =>
        errors := errors.push (Lean.Json.mkObj [
          ("code", .str "STRUCTURAL_DIFF_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-structural"),
      ("schema", .str batch.schema),
      ("case_count", Lean.toJson batch.cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr (if ok then #[
        .str "Every structural rewrite admission verdict matches the proved Lean 4 DiffRef decision soundness theorems: NumenomicsPlan.DiffRef.checkConjugateCollapse_admitted_iff & checkConjugateCollapse_redraw_iff, checkThinQr_admitted_iff, checkHelmertCollapse_admitted_iff & checkHelmertCollapse_dim_reduction, checkPartialCentering_admitted_iff, and checkKroneckerGp_admitted_iff"
      ] else #[])),
      ("assumed", .arr structuralDiffAssumedList),
      ("claimed_by_optimizer", .arr structuralDiffClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

def runCheckSamplerGates (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-sampler-gates" "IO_ERROR" (toString e) samplerGatesAssumedList samplerGatesClaimedByOptimizer).pretty
    return 1
  match parseSamplerGatesBatchString text with
  | .error msg =>
    IO.println (renderRejected "check-sampler-gates" "PARSE_ERROR" msg samplerGatesAssumedList samplerGatesClaimedByOptimizer).pretty
    return 1
  | .ok batch =>
    let mut results : Array Lean.Json := Array.mkEmpty batch.cases.size
    let mut errors : Array Lean.Json := #[]
    for i in [:batch.cases.size] do
      let res := evalSamplerGateCase i batch.cases[i]!
      results := results.push res.detail
      match res.mismatchMsg with
      | none => pure ()
      | some msg =>
        errors := errors.push (Lean.Json.mkObj [
          ("code", .str "SAMPLER_GATE_DIFF_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-sampler-gates"),
      ("schema", .str batch.schema),
      ("case_count", Lean.toJson batch.cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr (if ok then #[
        .str "Every sampler gate verdict matches the proved Lean 4 DiffRef decision soundness theorems: NumenomicsPlan.DiffRef.selectEssAsisOrWalnuts_eq_essAsis_iff & selectEssAsisOrWalnuts_fail_closed_production (exact warmup-only threshold 7500/1000 = 7.5), and NumenomicsPlan.DiffRef.checkOmelyanMn2Gate_admitted_iff & checkOmelyanMn2Gate_requires_frozen"
      ] else #[])),
      ("assumed", .arr samplerGatesAssumedList),
      ("claimed_by_optimizer", .arr samplerGatesClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

end NumenomicsPlan

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check-plan", path] => NumenomicsPlan.runCheckPlan path
  | ["check", path] => NumenomicsPlan.runCheckPlan path
  | ["check-rewrite", pairPath] => NumenomicsPlan.runCheckRewritePairFile pairPath
  | ["check-rewrite", beforePath, afterPath] => NumenomicsPlan.runCheckRewriteTwoFiles beforePath afterPath
  | ["check-trace", path] => NumenomicsPlan.runCheckTrace path
  | ["check-contract", path] => NumenomicsPlan.runCheckContract path
  | ["check-walnuts", path] => NumenomicsPlan.runCheckWalnuts path
  | ["check-cert", path] => NumenomicsPlan.runCheckCert path
  | ["check-structural", path] => NumenomicsPlan.runCheckStructural path
  | ["check-sampler-gates", path] => NumenomicsPlan.runCheckSamplerGates path
  | _ => do
    IO.eprintln "Usage:"
    IO.eprintln "  plan_validator check-plan <plan.json>"
    IO.eprintln "  plan_validator check-rewrite <pair.json> | <before.json> <after.json>"
    IO.eprintln "  plan_validator check-trace <trace.json>"
    IO.eprintln "  plan_validator check-contract <contract.json>"
    IO.eprintln "  plan_validator check-walnuts <walnuts_cases.json>"
    IO.eprintln "  plan_validator check-cert <cert_cases.json>"
    IO.eprintln "  plan_validator check-structural <structural_cases.json>"
    IO.eprintln "  plan_validator check-sampler-gates <sampler_gate_cases.json>"
    return 2

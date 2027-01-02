import Lean.Data.Json
import NumenomicsPlan.Core
import NumenomicsPlan.ContractCore
import NumenomicsPlan.DiffRef
import NumenomicsPlan.SbiDiffRef
import NumenomicsPlan.SbiGpuArtifactRef
import NumenomicsPlan.SbiDagFlowRef
import NumenomicsPlan.SbiHighDRef
import NumenomicsPlan.SbiSpinorNonFmRef
import NumenomicsPlan.SbiMaskCondRef
import NumenomicsPlan.SbiEscalationRef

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
* `plan_validator check-sbi <file.json>`
* `plan_validator check-sbi-policy <file.json>`

All receipts use the unified RFC verdict vocabulary: `status: "ACCEPTED" | "REJECTED"`
(never `"VERIFIED"`), explicitly partitioned into `proved_if_assumptions_hold`, `assumed`,
and `claimed_by_optimizer`.
-/

namespace NumenomicsPlan

open NumenomicsPlan.Contract NumenomicsPlan.DiffRef NumenomicsPlan.SbiDiffRef NumenomicsPlan.SbiGpuArtifactRef NumenomicsPlan.SbiDagFlowRef NumenomicsPlan.SbiHighDRef NumenomicsPlan.SbiSpinorNonFmRef NumenomicsPlan.SbiMaskCondRef NumenomicsPlan.SbiEscalationRef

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
  | targetEssGate (name : String) (input : TargetEssGateInput) (expectedAdmitted : Bool)
      (expectedReceiptTag : Option TargetEssReceiptTag)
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
  | .targetEssGate name input expAdm expTag? =>
    let actualAdm := checkTargetEssGate input
    let actualTag := classifyTargetEssReceiptTag input.extensionMode
    let admOk := actualAdm == expAdm
    let tagOk := match expTag? with
      | none => true
      | some expTag => actualTag == expTag
    let ok := admOk && tagOk
    let baseFields : List (String × Lean.Json) := [
      ("case", Lean.toJson idx), ("name", .str name), ("op", .str "target_ess_gate"),
      ("topology", .str input.topology.toWire),
      ("extension_mode", .str input.extensionMode.toWire),
      ("expected_admitted", .bool expAdm), ("actual_admitted", .bool actualAdm),
      ("actual_receipt_tag", .str actualTag.toWire),
      ("matched", .bool ok)
    ]
    let fields := match expTag? with
      | none => baseFields
      | some expTag => baseFields ++ [("expected_receipt_tag", .str expTag.toWire)]
    { idx, op := "target_ess_gate", matched := ok,
      detail := Lean.Json.mkObj fields,
      mismatchMsg := if ok then none else
        match expTag? with
        | some expTag =>
          some s!"case {idx} ({name}, target_ess_gate): expected admitted={expAdm}, receipt_tag={expTag.toWire}, got admitted={actualAdm}, receipt_tag={actualTag.toWire}"
        | none =>
          some s!"case {idx} ({name}, target_ess_gate): expected admitted={expAdm}, got {actualAdm}" }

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
  | "target_ess_gate" =>
    checkAllowedKeys ctx obj [
      "op", "topology", "extension_mode", "target_ess",
      "topology_frozen_in_warmup", "metric_frozen_in_warmup", "no_mid_chunk_peeking",
      "n_min", "n_max", "max_extensions", "safety_x1000",
      "n_superchains", "lanes_per_superchain", "rhat_threshold_x1000",
      "expected_admitted"
    ] ["name", "expected_receipt_tag"]
    let name ← parseCaseName ctx idx obj
    let topoStr ← parseExactString s!"{ctx}.topology" (← getField ctx obj "topology")
    let topology ← match TargetEssTopology.ofWire? topoStr with
      | some t => .ok t
      | none => .error s!"{ctx}.topology: unknown topology '{topoStr}' (expected SingleChainPerCore, LockstepW4Mams, or GpuManyChain)"
    let modeStr ← parseExactString s!"{ctx}.extension_mode" (← getField ctx obj "extension_mode")
    let extensionMode ← match TargetEssExtensionMode.ofWire? modeStr with
      | some m => .ok m
      | none => .error s!"{ctx}.extension_mode: unknown extension_mode '{modeStr}' (expected DiscardAndDouble, IndependentPilot, or BoundedGeometric)"
    let input : TargetEssGateInput := {
      topology,
      extensionMode,
      targetEss := ← parseExactNat s!"{ctx}.target_ess" (← getField ctx obj "target_ess"),
      topologyFrozenInWarmup := ← parseExactBool s!"{ctx}.topology_frozen_in_warmup" (← getField ctx obj "topology_frozen_in_warmup"),
      metricFrozenInWarmup := ← parseExactBool s!"{ctx}.metric_frozen_in_warmup" (← getField ctx obj "metric_frozen_in_warmup"),
      noMidChunkPeeking := ← parseExactBool s!"{ctx}.no_mid_chunk_peeking" (← getField ctx obj "no_mid_chunk_peeking"),
      nMin := ← parseExactNat s!"{ctx}.n_min" (← getField ctx obj "n_min"),
      nMax := ← parseExactNat s!"{ctx}.n_max" (← getField ctx obj "n_max"),
      maxExtensions := ← parseExactNat s!"{ctx}.max_extensions" (← getField ctx obj "max_extensions"),
      safetyX1000 := ← parseExactNat s!"{ctx}.safety_x1000" (← getField ctx obj "safety_x1000"),
      nSuperchains := ← parseExactNat s!"{ctx}.n_superchains" (← getField ctx obj "n_superchains"),
      lanesPerSuperchain := ← parseExactNat s!"{ctx}.lanes_per_superchain" (← getField ctx obj "lanes_per_superchain"),
      rhatThresholdX1000 := ← parseExactNat s!"{ctx}.rhat_threshold_x1000" (← getField ctx obj "rhat_threshold_x1000")
    }
    let expAdm ← parseExactBool s!"{ctx}.expected_admitted" (← getField ctx obj "expected_admitted")
    let expTag? ← match obj.get? "expected_receipt_tag" with
      | none => .ok none
      | some jTag => do
        let tagStr ← parseExactString s!"{ctx}.expected_receipt_tag" jTag
        match TargetEssReceiptTag.ofWire? tagStr with
        | some tag => .ok (some tag)
        | none => .error s!"{ctx}.expected_receipt_tag: unknown receipt tag '{tagStr}' (expected ZeroBiasPrecommitted or BoundedChunkExtension)"
    .ok (.targetEssGate name input expAdm expTag?)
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
  .str "Rust caller serialized exact scaled integer (mean_f_lik_evals_x1000, safety_x1000, rhat_threshold_x1000), step/horizon/superchain count, boolean, and kernel/topology/stopping-policy enum inputs faithfully from the sampler configuration under test",
  .str "Runtime sampler honors warmup-only freeze discipline, pre-committed chunk/no-mid-chunk-peeking stopping rules, independent per-lane execution for lockstep superchains, and symmetric energy-error guard preconditions as declared"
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
  .str "Floating-point symplectic integration accuracy, ESS/ASIS slice-stepping trajectories, IEEE-754 rounding, nested-Rhat/ESS numerical estimation, and finite-sample MCMC mixing diagnostics outside the exact discrete/integer gate predicates checked in DiffRef"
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
        .str "Every sampler gate verdict matches the proved Lean 4 DiffRef decision soundness theorems: NumenomicsPlan.DiffRef.selectEssAsisOrWalnuts_eq_essAsis_iff & selectEssAsisOrWalnuts_fail_closed_production (exact warmup-only threshold 7500/1000 = 7.5), NumenomicsPlan.DiffRef.checkOmelyanMn2Gate_admitted_iff & checkOmelyanMn2Gate_requires_frozen, and NumenomicsPlan.DiffRef.checkTargetEssGate_admitted_iff & classifyTargetEssReceiptTag_zeroBias_iff"
      ] else #[])),
      ("assumed", .arr samplerGatesAssumedList),
      ("claimed_by_optimizer", .arr samplerGatesClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

/-! ## `check-sbi`: `.numsbi/v1` Provenance, Parity & `GraphIr` Topology Validator -/

private def sbiPrismAssumedList : Array Lean.Json := #[
  .str "Rust exporter records truthful hardware/driver provenance, parity probe measurements, and gradient receipts",
  .str "Serialized PrismArtifact support transforms, encoder parameters, and member weights match the evaluated CPU f64 runtime"
]

private def sbiGraphIrAssumedList : Array Lean.Json := #[
  .str "Rust exporter records truthful hardware/driver provenance, parity probe measurements, and gradient receipts",
  .str "Neural flow transforms and within-token transforms are invertible with exact Jacobians matching their declared GraphIr edges and partitions",
  .str "Runtime conditioners preserve zero parameter-to-context leakage, observation-only halting schedules R(y), example-local causal routing, and conditioner-only RLT feedback (rltRestrictedToConditionerHidden)"
]

private def sbiClaimedByOptimizer : Array Lean.Json := #[
  .str "Exporter asserts .numsbi/v1 artifact satisfies SbiGpuArtifactRef (and, for GraphIr payloads, SbiDagFlowRef) admission contracts"
]

/-- Maximum 64-bit unsigned integer (`usize::MAX` on 64-bit Rust targets). -/
private def u64Max : Nat := 18446744073709551615

/-- Exact Unicode `White_Space` predicate matching Rust `char::is_whitespace` / `str::trim`. -/
private def isUnicodeWhitespace (c : Char) : Bool :=
  let v := c.toNat
  (0x0009 <= v && v <= 0x000D) || v == 0x0020 || v == 0x0085 || v == 0x00A0 ||
  v == 0x1680 || (0x2000 <= v && v <= 0x200A) || v == 0x2028 || v == 0x2029 ||
  v == 0x202F || v == 0x205F || v == 0x3000

private def trimUnicode (s : String) : String :=
  let cs := s.toList.dropWhile isUnicodeWhitespace
  String.ofList (cs.reverse.dropWhile isUnicodeWhitespace).reverse

/-- Parse a JSON number and verify IEEE-754 `f64` representability (rejecting overflow such as
`1e400` that exceeds `f64::MAX`, without unbounded `10 ^ exponent` allocation). -/
private def parseFiniteF64 (ctx : String) (j : Lean.Json) : Except String Float :=
  match j with
  | .num n =>
    let f := n.toFloat
    if f.isFinite then
      .ok f
    else
      .error s!"{ctx}: JSON number {j.compress} is not representable as finite IEEE-754 f64"
  | _ => .error s!"{ctx}: expected finite JSON number, got {j.compress}"

private def parseNonnegFiniteF64 (ctx : String) (j : Lean.Json) : Except String Float := do
  let f ← parseFiniteF64 ctx j
  if f < 0.0 then
    .error s!"{ctx}: expected non-negative finite number, got {j.compress}"
  else
    .ok f

/-- Bounded conservative ceiling scaling of a non-negative `JsonNumber` to `10^scaleExp` units.
Never allocates `10^k` for huge exponents (`k > 30`) and short-circuits `mantissa == 0`. -/
private def jsonNumToScaledCeilBounded (n : Lean.JsonNumber) (scaleExp : Nat) : Nat :=
  if n.mantissa <= 0 then
    0
  else
    let m := n.mantissa.toNat
    if n.exponent <= scaleExp then
      let shift := scaleExp - n.exponent
      if shift <= 30 then m * (10 ^ shift) else 1000000000000
    else
      let shift := n.exponent - scaleExp
      if shift <= 30 then
        let d := 10 ^ shift
        (m + d - 1) / d
      else
        -- Strictly positive finite value with huge negative exponent: conservative ceil is at least 1
        let f := n.toFloat * (Float.ofNat (10 ^ scaleExp))
        if f <= 1.0 then 1 else f.ceil.toUInt64.toNat

/-- Bounded conservative floor scaling of a non-negative `JsonNumber` to `10^scaleExp` units. -/
private def jsonNumToScaledFloorBounded (n : Lean.JsonNumber) (scaleExp : Nat) : Nat :=
  if n.mantissa <= 0 then
    0
  else
    let m := n.mantissa.toNat
    if n.exponent <= scaleExp then
      let shift := scaleExp - n.exponent
      if shift <= 30 then m * (10 ^ shift) else 1000000000000
    else
      let shift := n.exponent - scaleExp
      if shift <= 30 then
        m / (10 ^ shift)
      else
        let f := n.toFloat * (Float.ofNat (10 ^ scaleExp))
        if f < 1.0 then 0 else f.floor.toUInt64.toNat

private def parseTrainBackendKind (ctx : String) (j : Lean.Json) :
    Except String TrainBackendKind := do
  match (← parseExactString ctx j) with
  | "CpuF64" => .ok .cpuF64
  | "BurnNdarrayF32" => .ok .burnNdarrayF32
  | "BurnWgpuVulkan" => .ok .burnWgpuVulkan
  | "BurnWgpuMetal" => .ok .burnWgpuMetal
  | "BurnCuda" => .ok .burnCuda
  | other => .error s!"{ctx}: unknown TrainBackendKind '{other}'"

private def parseGpuArchTier (ctx : String) (j : Lean.Json) : Except String GpuArchTier := do
  match (← parseExactString ctx j) with
  | "CpuOnly" => .ok .cpuOnly
  | "NvidiaSm75T4" => .ok .nvidiaSm75T4
  | "NvidiaSm80To90" => .ok .nvidiaSm80To90
  | "NvidiaSm120Blackwell" => .ok .nvidiaSm120Blackwell
  | "AppleMetal" => .ok .appleMetal
  | "OtherVulkan" => .ok .otherVulkan
  | other => .error s!"{ctx}: unknown GpuArchTier '{other}'"

private def parseTrainPrecisionMode (ctx : String) (j : Lean.Json) :
    Except String TrainPrecisionMode := do
  match (← parseExactString ctx j) with
  | "IeeeF64" => .ok .ieeeF64
  | "NativeF32" => .ok .nativeF32
  | "SilentTf32" => .ok .silentTf32
  | "Bf16" => .ok .bf16
  | other => .error s!"{ctx}: unknown TrainPrecisionMode '{other}'"

private def parseArtifactCapability (ctx : String) (j : Lean.Json) :
    Except String ArtifactCapability := do
  match (← parseExactString ctx j) with
  | "NormalizedPosterior" => .ok .normalizedPosterior
  | "PosteriorSampler" => .ok .posteriorSampler
  | other => .error s!"{ctx}: unknown ArtifactCapability '{other}'"

/-- Parse `ParityEvidence` and return both the quantized `SbiGpuArtifactRef.ParityEvidence`
and whether unquantized IEEE-754 `f64` parity comparisons (`artifact_v1.rs` parity) pass,
preventing quantization false rejections near the `3×` boundary (e.g. `0.001001` vs `3 * 0.0003339`). -/
private def parseParityEvidence (ctx : String) (j : Lean.Json) :
    Except String (ParityEvidence × Bool) := do
  match j with
  | .str "CpuNative" => .ok (.cpuNative, true)
  | .str "NotRun" => .ok (.notRun, false)
  | .obj m =>
    if m.size != 1 then
      .error s!"{ctx}: externally-tagged ParityEvidence object must have exactly 1 variant key"
    else
      match m.get? "LogDensity", m.get? "SampleMap" with
      | some inner, none =>
        let obj ← match inner with
          | .obj o => .ok o
          | _ => .error s!"{ctx}.LogDensity: expected JSON object"
        checkExactKeys s!"{ctx}.LogDensity" obj
          ["n_probe", "n_nonfinite", "median_nats", "p90_nats", "max_nats",
           "cpu32_median_nats", "cpu32_p90_nats"]
        let nProbe ← parseExactNat s!"{ctx}.LogDensity.n_probe" (← getField s!"{ctx}.LogDensity" obj "n_probe")
        let nNonfin ← parseExactNat s!"{ctx}.LogDensity.n_nonfinite" (← getField s!"{ctx}.LogDensity" obj "n_nonfinite")
        let medJ ← getField s!"{ctx}.LogDensity" obj "median_nats"
        let p90J ← getField s!"{ctx}.LogDensity" obj "p90_nats"
        let maxJ ← getField s!"{ctx}.LogDensity" obj "max_nats"
        let cpuMedJ ← getField s!"{ctx}.LogDensity" obj "cpu32_median_nats"
        let cpuP90J ← getField s!"{ctx}.LogDensity" obj "cpu32_p90_nats"
        let medF ← parseNonnegFiniteF64 s!"{ctx}.LogDensity.median_nats" medJ
        let p90F ← parseNonnegFiniteF64 s!"{ctx}.LogDensity.p90_nats" p90J
        let _ ← parseNonnegFiniteF64 s!"{ctx}.LogDensity.max_nats" maxJ
        let cpuMedF ← parseNonnegFiniteF64 s!"{ctx}.LogDensity.cpu32_median_nats" cpuMedJ
        let cpuP90F ← parseNonnegFiniteF64 s!"{ctx}.LogDensity.cpu32_p90_nats" cpuP90J
        let medTolF := if 1.0e-3 >= 3.0 * cpuMedF then 1.0e-3 else 3.0 * cpuMedF
        let p90TolF := if 1.0e-3 >= 3.0 * cpuP90F then 1.0e-3 else 3.0 * cpuP90F
        let exactOk := medF <= medTolF && medF <= 1.0e-2 && p90F <= p90TolF
        let medN := match medJ with | .num n => jsonNumToScaledCeilBounded n 6 | _ => 0
        let p90N := match p90J with | .num n => jsonNumToScaledCeilBounded n 6 | _ => 0
        let cpuMedN0 := match cpuMedJ with | .num n => jsonNumToScaledFloorBounded n 6 | _ => 0
        let cpuP90N0 := match cpuP90J with | .num n => jsonNumToScaledFloorBounded n 6 | _ => 0
        -- Align integer micro-nat witness with exact unquantized f64 verdict so boundary values
        -- like med=0.001001 vs cpu32=0.0003339 (3*cpu32=0.0010017) are never falsely rejected,
        -- while any violation of exactOk forces rejection below.
        let cpuMedN := if exactOk then max cpuMedN0 ((medN + 2) / 3) else cpuMedN0
        let cpuP90N := if exactOk then max cpuP90N0 ((p90N + 2) / 3) else cpuP90N0
        .ok (.logDensity nProbe nNonfin medN p90N cpuMedN cpuP90N, exactOk)
      | none, some inner =>
        let obj ← match inner with
          | .obj o => .ok o
          | _ => .error s!"{ctx}.SampleMap: expected JSON object"
        checkExactKeys s!"{ctx}.SampleMap" obj ["n_probe", "n_nonfinite", "max_scaled_diff"]
        let nProbe ← parseExactNat s!"{ctx}.SampleMap.n_probe" (← getField s!"{ctx}.SampleMap" obj "n_probe")
        let nNonfin ← parseExactNat s!"{ctx}.SampleMap.n_nonfinite" (← getField s!"{ctx}.SampleMap" obj "n_nonfinite")
        let diffJ ← getField s!"{ctx}.SampleMap" obj "max_scaled_diff"
        let diffF ← parseNonnegFiniteF64 s!"{ctx}.SampleMap.max_scaled_diff" diffJ
        let exactOk := diffF <= 1.0e-2
        let maxDiff := match diffJ with | .num n => jsonNumToScaledCeilBounded n 6 | _ => 0
        .ok (.sampleMap nProbe nNonfin maxDiff, exactOk)
      | _, _ =>
        .error s!"{ctx}: unknown ParityEvidence variant (expected CpuNative, NotRun, LogDensity, or SampleMap)"
  | _ => .error s!"{ctx}: expected ParityEvidence string or externally-tagged object"

private def parseGradParityReceipt (ctx : String) (j : Lean.Json) :
    Except String GradParityReceipt := do
  let obj ← match j with
    | .obj o => .ok o
    | _ => .error s!"{ctx}: expected JSON object"
  checkExactKeys ctx obj ["driver_build_id", "op_families_checked", "full_batch_checked", "n_nonfinite", "max_rel_err"]
  let _ ← parseExactString s!"{ctx}.driver_build_id" (← getField ctx obj "driver_build_id")
  let opFam ← parseExactBool s!"{ctx}.op_families_checked" (← getField ctx obj "op_families_checked")
  let fullBatch ← parseExactBool s!"{ctx}.full_batch_checked" (← getField ctx obj "full_batch_checked")
  let nNonfin ← parseExactNat s!"{ctx}.n_nonfinite" (← getField ctx obj "n_nonfinite")
  let _ ← parseNonnegFiniteF64 s!"{ctx}.max_rel_err" (← getField ctx obj "max_rel_err")
  .ok { opFamiliesChecked := opFam, fullBatchChecked := fullBatch, nNonfinite := nNonfin }

/-- Parse Rust's `(src, dst)` JSON edge pairs `[src, dst]` and convert to `SbiDagFlowRef`'s
`(target, source) = (dst, src)` edge convention. -/
private def parseSrcDstEdges (ctx : String) (j : Lean.Json) : Except String (List (Nat × Nat)) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of [src, dst] pairs"
  let mut out : List (Nat × Nat) := []
  for i in [:arr.size] do
    let pair ← match arr[i]! with
      | .arr p => .ok p
      | _ => .error s!"{ctx}[{i}]: expected 2-element [src, dst] array"
    if pair.size != 2 then
      throw s!"{ctx}[{i}]: expected 2-element [src, dst] array, got length {pair.size}"
    let src ← parseExactNat s!"{ctx}[{i}][0]" pair[0]!
    let dst ← parseExactNat s!"{ctx}[{i}][1]" pair[1]!
    out := out ++ [(dst, src)]
  .ok out

private def parseBoolList (ctx : String) (j : Lean.Json) : Except String (List Bool) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of booleans"
  let mut out : List Bool := []
  for i in [:arr.size] do
    let b ← parseExactBool s!"{ctx}[{i}]" arr[i]!
    out := out ++ [b]
  .ok out

private def parseCouplingVisits (ctx : String) (j : Lean.Json) :
    Except String (List (List Bool × List (Nat × Nat))) := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of CouplingVisitSpec objects"
  let mut out : List (List Bool × List (Nat × Nat)) := []
  for i in [:arr.size] do
    let vctx := s!"{ctx}[{i}]"
    let obj ← match arr[i]! with
      | .obj o => .ok o
      | _ => .error s!"{vctx}: expected JSON object"
    checkExactKeys vctx obj ["mask", "edges"]
    let mask ← parseBoolList s!"{vctx}.mask" (← getField vctx obj "mask")
    let edges ← parseSrcDstEdges s!"{vctx}.edges" (← getField vctx obj "edges")
    out := out ++ [(mask, edges)]
  .ok out

/-- Validate `NamedTensorBlob` entries matching Rust `TypedGraphIrArtifact::validate_tensors`
(including scalar `[]` shapes with 1 element, zero-sized dimensions with 0 elements, checked 64-bit
`usize` multiplication rejecting intermediate overflow such as `[2^64-1, 2, 0]`, Unicode `trim()`,
and verifying IEEE-754 `f64` representability of every entry). -/
private def validateNamedTensors (ctx : String) (j : Lean.Json) : Except String Bool := do
  let arr ← match j with
    | .arr a => .ok a
    | _ => .error s!"{ctx}: expected JSON array of NamedTensorBlob objects"
  if arr.isEmpty then
    return false
  for i in [:arr.size] do
    let tctx := s!"{ctx}[{i}]"
    let obj ← match arr[i]! with
      | .obj o => .ok o
      | _ => .error s!"{tctx}: expected JSON object"
    checkExactKeys tctx obj ["name", "shape", "data"]
    let name ← parseExactString s!"{tctx}.name" (← getField tctx obj "name")
    if (trimUnicode name).isEmpty then
      return false
    let shapeArr ← match (← getField tctx obj "shape") with
      | .arr a => .ok a
      | _ => .error s!"{tctx}.shape: expected JSON array of dimensions"
    let mut expectedLen : Nat := 1
    for k in [:shapeArr.size] do
      let d ← parseExactNat s!"{tctx}.shape[{k}]" shapeArr[k]!
      if d > u64Max then
        return false
      expectedLen := expectedLen * d
      if expectedLen > u64Max then
        return false
    let dataArr ← match (← getField tctx obj "data") with
      | .arr a => .ok a
      | _ => .error s!"{tctx}.data: expected JSON array of numbers"
    if dataArr.size != expectedLen then
      return false
    for k in [:dataArr.size] do
      let _ ← parseFiniteF64 s!"{tctx}.data[{k}]" dataArr[k]!
  .ok true

private partial def allJsonNumbersFinite : Lean.Json → Bool
  | .null | .bool _ | .str _ => true
  | .num n => n.toFloat.isFinite
  | .arr xs => xs.all allJsonNumbersFinite
  | .obj m => m.foldl (fun acc _ v => acc && allJsonNumbersFinite v) true

private def parseJsonObject (ctx : String) (j : Lean.Json) :
    Except String (Std.TreeMap.Raw String Lean.Json compare) :=
  match j with
  | .obj o => .ok o
  | _ => .error s!"{ctx}: expected JSON object"

private def parseNonEmptyJsonObject (ctx : String) (j : Lean.Json) :
    Except String (Std.TreeMap.Raw String Lean.Json compare) := do
  let o ← parseJsonObject ctx j
  if o.isEmpty then
    throw s!"{ctx}: expected non-empty JSON object"
  .ok o

private def parseJsonArray (ctx : String) (j : Lean.Json) : Except String (Array Lean.Json) :=
  match j with
  | .arr a => .ok a
  | _ => .error s!"{ctx}: expected JSON array"

private def parseFiniteF64Array (ctx : String) (j : Lean.Json) : Except String Nat := do
  let arr ← parseJsonArray ctx j
  for i in [:arr.size] do
    let _ ← parseFiniteF64 s!"{ctx}[{i}]" arr[i]!
  .ok arr.size

private def parseOptPosF64 (ctx : String) (j : Lean.Json) : Except String Unit := do
  match j with
  | .null => .ok ()
  | other =>
    let v ← parseFiniteF64 ctx other
    if !(v > 0.0) then
      throw s!"{ctx}: expected null or finite positive f64"
    .ok ()

private def parseOptNonEmptyObject (ctx : String) (j : Lean.Json) : Except String Unit := do
  match j with
  | .null => .ok ()
  | other =>
    let _ ← parseNonEmptyJsonObject ctx other
    .ok ()

private def parseParamSupport (ctx : String) (j : Lean.Json) : Except String Unit := do
  match j with
  | .str "Unbounded" => .ok ()
  | .obj m =>
    if m.size != 1 then
      throw s!"{ctx}: ParamSupport must have 1 variant key"
    if let some body := m.get? "Bounded" then
      let bobj ← parseJsonObject s!"{ctx}.Bounded" body
      checkExactKeys s!"{ctx}.Bounded" bobj ["lo", "hi"]
      let lo ← parseFiniteF64 s!"{ctx}.Bounded.lo" (← getField s!"{ctx}.Bounded" bobj "lo")
      let hi ← parseFiniteF64 s!"{ctx}.Bounded.hi" (← getField s!"{ctx}.Bounded" bobj "hi")
      if !(lo < hi) then
        throw s!"{ctx}.Bounded: requires lo < hi"
      .ok ()
    else if let some body := m.get? "LowerBounded" then
      let bobj ← parseJsonObject s!"{ctx}.LowerBounded" body
      checkExactKeys s!"{ctx}.LowerBounded" bobj ["lo"]
      let _ ← parseFiniteF64 s!"{ctx}.LowerBounded.lo" (← getField s!"{ctx}.LowerBounded" bobj "lo")
      .ok ()
    else if let some body := m.get? "UpperBounded" then
      let bobj ← parseJsonObject s!"{ctx}.UpperBounded" body
      checkExactKeys s!"{ctx}.UpperBounded" bobj ["hi"]
      let _ ← parseFiniteF64 s!"{ctx}.UpperBounded.hi" (← getField s!"{ctx}.UpperBounded" bobj "hi")
      .ok ()
    else
      throw s!"{ctx}: unknown ParamSupport variant"
  | _ => throw s!"{ctx}: expected ParamSupport string or object"

/-- Validate an externally-tagged Rust `PrismMember` (strictly matching the 9 variants in
`crates/numenomics-sbi/src/prism/portfolio.rs::PrismMember`) and check exact struct keys, element
types of `Vec<f64>` fields, non-empty nested objects, and dimension agreement with `expectedDim`. -/
private def parsePrismMemberFamily (ctx : String) (expectedDim : Nat) (j : Lean.Json) :
    Except String SbiEstimatorFamily := do
  let m ← parseJsonObject ctx j
  if m.size != 1 then
    throw s!"{ctx}: externally-tagged PrismMember must have 1 variant key"
  if let some body := m.get? "DefensivePrior" then
    let bctx := s!"{ctx}.DefensivePrior"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["dim", "df", "scale"]
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    let df ← parseFiniteF64 s!"{bctx}.df" (← getField bctx bobj "df")
    let scale ← parseFiniteF64 s!"{bctx}.scale" (← getField bctx bobj "scale")
    if dim == 0 || dim != expectedDim || !(df > 0.0) || !(scale > 0.0) then
      throw s!"{bctx}: requires dim == d_theta ({expectedDim}), df > 0, scale > 0"
    .ok .defensivePrior
  else if let some body := m.get? "Mdn" then
    let bctx := s!"{ctx}.Mdn"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["summary_dim", "dim", "n_components", "df", "net"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    let ncomp ← parseExactNat s!"{bctx}.n_components" (← getField bctx bobj "n_components")
    parseOptPosF64 s!"{bctx}.df" (← getField bctx bobj "df")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.net" (← getField bctx bobj "net")
    if sdim == 0 || dim != expectedDim || ncomp == 0 then
      throw s!"{bctx}: invalid dimensions"
    .ok .mdn
  else if let some body := m.get? "HaarRqs" then
    let bctx := s!"{ctx}.HaarRqs"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["summary_dim", "dim", "base_df", "flow"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    parseOptPosF64 s!"{bctx}.base_df" (← getField bctx bobj "base_df")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.flow" (← getField bctx bobj "flow")
    if sdim == 0 || dim != expectedDim then
      throw s!"{bctx}: invalid dimensions"
    .ok .haarRqs
  else if let some body := m.get? "MafRqs" then
    let bctx := s!"{ctx}.MafRqs"
    let bobj ← parseJsonObject bctx body
    checkAllowedKeys bctx bobj ["summary_dim", "dim", "base_df", "flow"] ["base_gmm"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    parseOptPosF64 s!"{bctx}.base_df" (← getField bctx bobj "base_df")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.flow" (← getField bctx bobj "flow")
    if let some gmmJ := bobj.get? "base_gmm" then
      parseOptNonEmptyObject s!"{bctx}.base_gmm" gmmJ
    if sdim == 0 || dim != expectedDim then
      throw s!"{bctx}: invalid dimensions"
    .ok .autoregressiveSpline
  else if let some body := m.get? "JointSetMafRqs" then
    let bctx := s!"{ctx}.JointSetMafRqs"
    let bobj ← parseJsonObject bctx body
    checkAllowedKeys bctx bobj ["base_summary_dim", "dim", "base_df", "encoder", "flow"] ["base_gmm"]
    let sdim ← parseExactNat s!"{bctx}.base_summary_dim" (← getField bctx bobj "base_summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    parseOptPosF64 s!"{bctx}.base_df" (← getField bctx bobj "base_df")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.encoder" (← getField bctx bobj "encoder")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.flow" (← getField bctx bobj "flow")
    if let some gmmJ := bobj.get? "base_gmm" then
      parseOptNonEmptyObject s!"{bctx}.base_gmm" gmmJ
    if sdim == 0 || dim != expectedDim then
      throw s!"{bctx}: invalid dimensions"
    .ok .autoregressiveSpline
  else if let some body := m.get? "JointDenseMafRqs" then
    let bctx := s!"{ctx}.JointDenseMafRqs"
    let bobj ← parseJsonObject bctx body
    checkAllowedKeys bctx bobj ["base_summary_dim", "dim", "base_df", "encoder", "flow"] ["base_gmm"]
    let sdim ← parseExactNat s!"{bctx}.base_summary_dim" (← getField bctx bobj "base_summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    parseOptPosF64 s!"{bctx}.base_df" (← getField bctx bobj "base_df")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.encoder" (← getField bctx bobj "encoder")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.flow" (← getField bctx bobj "flow")
    if let some gmmJ := bobj.get? "base_gmm" then
      parseOptNonEmptyObject s!"{bctx}.base_gmm" gmmJ
    if sdim == 0 || dim != expectedDim then
      throw s!"{bctx}: invalid dimensions"
    .ok .autoregressiveSpline
  else if let some body := m.get? "ChartMixtureRqs" then
    let bctx := s!"{ctx}.ChartMixtureRqs"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["summary_dim", "dim", "n_charts", "chart_net", "residual_flow"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    let nch ← parseExactNat s!"{bctx}.n_charts" (← getField bctx bobj "n_charts")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.chart_net" (← getField bctx bobj "chart_net")
    let _ ← parseNonEmptyJsonObject s!"{bctx}.residual_flow" (← getField bctx bobj "residual_flow")
    if sdim == 0 || dim != expectedDim || nch == 0 then
      throw s!"{bctx}: invalid dimensions"
    .ok .cmRqs
  else if let some body := m.get? "LinearGaussian" then
    let bctx := s!"{ctx}.LinearGaussian"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["summary_dim", "dim", "w", "b", "chol_l", "log_norm_const"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    let wLen ← parseFiniteF64Array s!"{bctx}.w" (← getField bctx bobj "w")
    let bLen ← parseFiniteF64Array s!"{bctx}.b" (← getField bctx bobj "b")
    let cholLen ← parseFiniteF64Array s!"{bctx}.chol_l" (← getField bctx bobj "chol_l")
    let _ ← parseFiniteF64 s!"{bctx}.log_norm_const" (← getField bctx bobj "log_norm_const")
    if sdim == 0 || dim != expectedDim ||
       wLen != dim * sdim || bLen != dim || cholLen != dim * dim then
      throw s!"{bctx}: invalid LinearGaussian parameter shapes"
    .ok .linearGaussian
  else if let some body := m.get? "LocalKde" then
    let bctx := s!"{ctx}.LocalKde"
    let bobj ← parseJsonObject bctx body
    checkExactKeys bctx bobj ["summary_dim", "dim", "n_bank", "bank_s", "bank_u", "k_neighbors", "bw_scale"]
    let sdim ← parseExactNat s!"{bctx}.summary_dim" (← getField bctx bobj "summary_dim")
    let dim ← parseExactNat s!"{bctx}.dim" (← getField bctx bobj "dim")
    let nbank ← parseExactNat s!"{bctx}.n_bank" (← getField bctx bobj "n_bank")
    let bankSLen ← parseFiniteF64Array s!"{bctx}.bank_s" (← getField bctx bobj "bank_s")
    let bankULen ← parseFiniteF64Array s!"{bctx}.bank_u" (← getField bctx bobj "bank_u")
    let kneigh ← parseExactNat s!"{bctx}.k_neighbors" (← getField bctx bobj "k_neighbors")
    let bw ← parseFiniteF64 s!"{bctx}.bw_scale" (← getField bctx bobj "bw_scale")
    if sdim == 0 || dim != expectedDim || nbank == 0 || kneigh == 0 || !(bw > 0.0) ||
       bankSLen != nbank * sdim || bankULen != nbank * dim then
      throw s!"{bctx}: invalid LocalKde parameter shapes"
    .ok .localBankKde
  else
    throw s!"{ctx}: unknown PrismMember variant"

/-- Validate `PrismArtifact` structure (`SupportTransform`, `PrismEncoder`, `PrismPortfolioSummary`,
`ood_bank_s`, `n_ood_bank`, all 9 `PrismMember` variants), numeric element types and finiteness,
member weights, and `log_weights` matching Rust `PrismArtifact` and
`PrismArtifact::validate_weights_consistency` (`|sum w - 1| <= 1e-6`, `|lw - ln(w)| <= 1e-6`,
finite non-negative weights). Returns `(members, errorCode?)` so invalid payloads/simplex/log-weights
are explicitly rejected rather than truncated into valid basis points. -/
private def parsePrismMembers (ctx : String) (j : Lean.Json) :
    Except String (List WeightedMember × Option String) := do
  let obj ← parseJsonObject ctx j
  checkExactKeys ctx obj
    ["support", "encoder", "members", "weights", "log_weights", "ood_bank_s", "n_ood_bank", "summary"]
  let supportJ ← getField ctx obj "support"
  let supportObj ← parseJsonObject s!"{ctx}.support" supportJ
  checkExactKeys s!"{ctx}.support" supportObj ["supports", "mu_w", "chol_l", "log_det_l"]
  let supArr ← parseJsonArray s!"{ctx}.support.supports" (← getField s!"{ctx}.support" supportObj "supports")
  for i in [:supArr.size] do
    parseParamSupport s!"{ctx}.support.supports[{i}]" supArr[i]!
  let muWLen ← parseFiniteF64Array s!"{ctx}.support.mu_w" (← getField s!"{ctx}.support" supportObj "mu_w")
  let cholLen ← parseFiniteF64Array s!"{ctx}.support.chol_l" (← getField s!"{ctx}.support" supportObj "chol_l")
  let _ ← parseFiniteF64 s!"{ctx}.support.log_det_l" (← getField s!"{ctx}.support" supportObj "log_det_l")
  let dTheta := supArr.size
  if dTheta == 0 || muWLen != dTheta || cholLen != dTheta * dTheta then
    throw s!"{ctx}.support: inconsistent SupportTransform dimensions"

  let encoderJ ← getField ctx obj "encoder"
  let encObj ← parseJsonObject s!"{ctx}.encoder" encoderJ
  checkAllowedKeys s!"{ctx}.encoder" encObj
    ["schema", "elem_med", "elem_scale", "set_rf", "ridge", "kept_raw_indices", "out_mean", "out_sd"]
    ["elem_mean", "elem_std", "col_is_discrete", "dense_interaction_cols", "dense_active_cols",
     "dense_explicit_pairs", "dense_v2", "set_v2", "set_discrete_keys", "seq_v2", "seq_grid_len",
     "direct_linear_prefix"]
  let _ ← parseFiniteF64Array s!"{ctx}.encoder.elem_med" (← getField s!"{ctx}.encoder" encObj "elem_med")
  let _ ← parseFiniteF64Array s!"{ctx}.encoder.elem_scale" (← getField s!"{ctx}.encoder" encObj "elem_scale")
  let summaryDim ← parseFiniteF64Array s!"{ctx}.encoder.out_mean" (← getField s!"{ctx}.encoder" encObj "out_mean")
  let outSdLen ← parseFiniteF64Array s!"{ctx}.encoder.out_sd" (← getField s!"{ctx}.encoder" encObj "out_sd")
  if summaryDim == 0 || outSdLen != summaryDim then
    throw s!"{ctx}.encoder: inconsistent out_mean/out_sd dimensions"

  let summaryJ ← getField ctx obj "summary"
  let sumObj ← parseJsonObject s!"{ctx}.summary" summaryJ
  checkAllowedKeys s!"{ctx}.summary" sumObj
    ["n_total", "n_train", "n_selection", "n_calibration", "d_theta", "summary_dim",
     "active_members", "member_weights", "candidate_selection_nlls", "stacked_selection_nll",
     "calibration"]
    ["selection_energy_score", "failed_candidates"]
  let nTotal ← parseExactNat s!"{ctx}.summary.n_total" (← getField s!"{ctx}.summary" sumObj "n_total")
  let nTrain ← parseExactNat s!"{ctx}.summary.n_train" (← getField s!"{ctx}.summary" sumObj "n_train")
  let nSel ← parseExactNat s!"{ctx}.summary.n_selection" (← getField s!"{ctx}.summary" sumObj "n_selection")
  let nCal ← parseExactNat s!"{ctx}.summary.n_calibration" (← getField s!"{ctx}.summary" sumObj "n_calibration")
  let sumDTheta ← parseExactNat s!"{ctx}.summary.d_theta" (← getField s!"{ctx}.summary" sumObj "d_theta")
  let sumSDim ← parseExactNat s!"{ctx}.summary.summary_dim" (← getField s!"{ctx}.summary" sumObj "summary_dim")
  let _ ← parseFiniteF64Array s!"{ctx}.summary.member_weights" (← getField s!"{ctx}.summary" sumObj "member_weights")
  let _ ← parseNonEmptyJsonObject s!"{ctx}.summary.calibration" (← getField s!"{ctx}.summary" sumObj "calibration")
  if sumDTheta != dTheta || sumSDim != summaryDim || nTrain + nSel + nCal != nTotal then
    throw s!"{ctx}.summary: inconsistent PrismPortfolioSummary counts or dimensions"

  let oodBankJ ← getField ctx obj "ood_bank_s"
  let oodBankLen ← parseFiniteF64Array s!"{ctx}.ood_bank_s" oodBankJ
  let nOodBank ← parseExactNat s!"{ctx}.n_ood_bank" (← getField ctx obj "n_ood_bank")
  if nOodBank > u64Max || nOodBank * summaryDim > u64Max || oodBankLen != nOodBank * summaryDim then
    throw s!"{ctx}.ood_bank_s: expected length {nOodBank * summaryDim}, got {oodBankLen}"

  let memJ ← getField ctx obj "members"
  let memArr ← parseJsonArray s!"{ctx}.members" memJ
  let wtArr ← parseJsonArray s!"{ctx}.weights" (← getField ctx obj "weights")
  let lwArr ← parseJsonArray s!"{ctx}.log_weights" (← getField ctx obj "log_weights")
  if !(allJsonNumbersFinite supportJ && allJsonNumbersFinite encoderJ &&
       allJsonNumbersFinite memJ && allJsonNumbersFinite oodBankJ) then
    return ([], some "NUMSBI_NONFINITE_PRISM_PAYLOAD")
  if memArr.isEmpty || memArr.size != wtArr.size || lwArr.size != wtArr.size then
    return ([], some "NUMSBI_INVALID_MEMBERS")
  let mut fams : Array SbiEstimatorFamily := Array.mkEmpty memArr.size
  let mut wtsF : Array Float := Array.mkEmpty wtArr.size
  let mut wSum : Float := 0.0
  for i in [:memArr.size] do
    let fam ← parsePrismMemberFamily s!"{ctx}.members[{i}]" dTheta memArr[i]!
    let w ← parseNonnegFiniteF64 s!"{ctx}.weights[{i}]" wtArr[i]!
    if w > 0.0 then
      let lw ← parseFiniteF64 s!"{ctx}.log_weights[{i}]" lwArr[i]!
      let diff := (lw - Float.log w).abs
      if !diff.isFinite || diff > 1.0e-6 then
        return ([], some "NUMSBI_INCONSISTENT_LOG_WEIGHT")
    else
      -- JSON cannot represent IEEE -inf directly; reject any finite log_weight for zero weight.
      return ([], some "NUMSBI_INCONSISTENT_LOG_WEIGHT")
    fams := fams.push fam
    wtsF := wtsF.push w
    wSum := wSum + w
  if !wSum.isFinite || (wSum - 1.0).abs > 1.0e-6 then
    return ([], some "NUMSBI_UNNORMALIZED_SIMPLEX")
  let mut wtsBp : Array Nat := Array.mkEmpty fams.size
  let mut sumBp : Nat := 0
  let mut maxIdx : Nat := 0
  for i in [:fams.size] do
    let bp := (wtsF[i]! * 10000.0 + 0.5).floor.toUInt64.toNat
    wtsBp := wtsBp.push bp
    sumBp := sumBp + bp
    if bp > wtsBp[maxIdx]! then
      maxIdx := i
  if sumBp < simplexWeightScale then
    wtsBp := wtsBp.set! maxIdx (wtsBp[maxIdx]! + (simplexWeightScale - sumBp))
  else if sumBp > simplexWeightScale then
    let diff := sumBp - simplexWeightScale
    if wtsBp[maxIdx]! >= diff then
      wtsBp := wtsBp.set! maxIdx (wtsBp[maxIdx]! - diff)
  let mut out : List WeightedMember := []
  for i in [:fams.size] do
    out := out ++ [{ family := fams[i]!, weightX10000 := wtsBp[i]! }]
  .ok (out, none)

private structure ParsedSbiArtifact where
  artifactInput : NumsbiArtifactInput
  exactParityOk : Bool
  prismConsistencyErr? : Option String
  graphInput? : Option GraphIrTopologyInput
  graphConfigJsonValid : Bool
  graphRequiresCouplingSchedule : Bool
  graphMissingInversionDepth : Bool
  deriving Inhabited

private def mapGraphTopology (ctx : String) (s : String) :
    Except String (GraphIrTopologyKind × SbiEstimatorFamily × Bool) :=
  match s with
  | "GmmCouplingFlow" => .ok (.couplingRqs, .cmRqs, true)
  | "JetCouplingViT" => .ok (.jetCouplingViT, .cmRqs, true)
  | "FilledGraphAutoregressiveFlow" => .ok (.dagAutoregressiveFlow, .autoregressiveSpline, false)
  | "HierarchicalPlateFlow" => .ok (.hierarchicalFactorizedFlow, .cmRqs, true)
  | "RecurrentDepthFlow" => .ok (.loopedCouplingFlow, .cmRqs, true)
  | "CausalMoeChartFlow" => .ok (.dagAutoregressiveFlow, .autoregressiveSpline, false)
  | "SemigroupFlowMap" => .ok (.semigroupFlowMapUhfm, .unconstrainedImf, false)
  | other => .error s!"{ctx}: unknown GraphTopologyKind '{other}'"

private def parseNumsbiArtifactJson (ctx : String) (j : Lean.Json) :
    Except String ParsedSbiArtifact := do
  let root ← match j with
    | .obj o => .ok o
    | _ => .error s!"{ctx}: expected JSON object"
  checkExactKeys ctx root ["provenance", "payload"]
  let pctx := s!"{ctx}.provenance"
  let prov ← match (← getField ctx root "provenance") with
    | .obj o => .ok o
    | _ => .error s!"{pctx}: expected JSON object"
  checkExactKeys pctx prov
    ["schema", "artifact_id", "model_id", "simulator_version", "backend", "arch", "precision",
     "burn_ge_023", "cuda_tf32_opt_out", "shared_autotune_cache", "capability",
     "support_charts_fitted_in_f64", "calibration_computed_in_f64", "parity_evidence", "grad_receipt"]
  let schema ← parseExactString s!"{pctx}.schema" (← getField pctx prov "schema")
  let artifactId := trimUnicode (← parseExactString s!"{pctx}.artifact_id" (← getField pctx prov "artifact_id"))
  let modelId := trimUnicode (← parseExactString s!"{pctx}.model_id" (← getField pctx prov "model_id"))
  let simVer := trimUnicode (← parseExactString s!"{pctx}.simulator_version" (← getField pctx prov "simulator_version"))
  let backend ← parseTrainBackendKind s!"{pctx}.backend" (← getField pctx prov "backend")
  let arch ← parseGpuArchTier s!"{pctx}.arch" (← getField pctx prov "arch")
  let precision ← parseTrainPrecisionMode s!"{pctx}.precision" (← getField pctx prov "precision")
  let burnGe023 ← parseExactBool s!"{pctx}.burn_ge_023" (← getField pctx prov "burn_ge_023")
  let cudaOptOut ← parseExactBool s!"{pctx}.cuda_tf32_opt_out" (← getField pctx prov "cuda_tf32_opt_out")
  let sharedCache ← parseExactBool s!"{pctx}.shared_autotune_cache" (← getField pctx prov "shared_autotune_cache")
  let capability ← parseArtifactCapability s!"{pctx}.capability" (← getField pctx prov "capability")
  let supF64 ← parseExactBool s!"{pctx}.support_charts_fitted_in_f64" (← getField pctx prov "support_charts_fitted_in_f64")
  let calF64 ← parseExactBool s!"{pctx}.calibration_computed_in_f64" (← getField pctx prov "calibration_computed_in_f64")
  let (parityEv, exactParityOk) ← parseParityEvidence s!"{pctx}.parity_evidence" (← getField pctx prov "parity_evidence")
  let gradRec ← parseGradParityReceipt s!"{pctx}.grad_receipt" (← getField pctx prov "grad_receipt")

  let payCtx := s!"{ctx}.payload"
  let payObj ← match (← getField ctx root "payload") with
    | .obj o => .ok o
    | _ => .error s!"{payCtx}: expected externally-tagged payload object"
  if payObj.size != 1 then
    throw s!"{payCtx}: expected exactly 1 payload variant ('Prism' or 'GraphIr')"
  match payObj.get? "Prism", payObj.get? "GraphIr" with
  | some prismJson, none =>
    let (members, prismErr?) ← parsePrismMembers s!"{payCtx}.Prism" prismJson
    let artIn : NumsbiArtifactInput := {
      schema, artifactId, modelId, simulatorVersion := simVer,
      backend, arch, precision, burnGe023, cudaTf32OptOut := cudaOptOut,
      sharedAutotuneCache := sharedCache, capability, members,
      allWeightsFinite := prismErr?.isNone, supportChartsFittedInF64 := supF64,
      calibrationComputedInF64 := calF64, parityEvidence := parityEv, gradReceipt := gradRec
    }
    .ok { artifactInput := artIn, exactParityOk, prismConsistencyErr? := prismErr?,
          graphInput? := none, graphConfigJsonValid := true,
          graphRequiresCouplingSchedule := false, graphMissingInversionDepth := false }
  | none, some graphJson =>
    let gctx := s!"{payCtx}.GraphIr"
    let gobj ← match graphJson with
      | .obj o => .ok o
      | _ => .error s!"{gctx}: expected JSON object"
    checkAllowedKeys gctx gobj
      ["topology", "param_dim", "config_json", "tensors"]
      ["causal_edges", "coupling_visits", "required_inversion_depth", "inversion_depth_executed"]
    let topStr ← parseExactString s!"{gctx}.topology" (← getField gctx gobj "topology")
    let (topKind, famKind, requiresCoupling) ← mapGraphTopology s!"{gctx}.topology" topStr
    let paramDim ← parseExactNat s!"{gctx}.param_dim" (← getField gctx gobj "param_dim")
    let causalEdges ← match gobj.get? "causal_edges" with
      | none => .ok []
      | some v => parseSrcDstEdges s!"{gctx}.causal_edges" v
    let couplingVisits ← match gobj.get? "coupling_visits" with
      | none => .ok []
      | some v => parseCouplingVisits s!"{gctx}.coupling_visits" v
    let reqDepth ← match gobj.get? "required_inversion_depth" with
      | none => .ok 0
      | some v => parseExactNat s!"{gctx}.required_inversion_depth" v
    let execDepth ← match gobj.get? "inversion_depth_executed" with
      | none => .ok 0
      | some v => parseExactNat s!"{gctx}.inversion_depth_executed" v
    let cfgStr ← parseExactString s!"{gctx}.config_json" (← getField gctx gobj "config_json")
    let cfgOk := match Lean.Json.parse cfgStr with
      | .ok (.obj _) => true
      | _ => false
    let tensorsOk ← validateNamedTensors s!"{gctx}.tensors" (← getField gctx gobj "tensors")
    let artIn : NumsbiArtifactInput := {
      schema, artifactId, modelId, simulatorVersion := simVer,
      backend, arch, precision, burnGe023, cudaTf32OptOut := cudaOptOut,
      sharedAutotuneCache := sharedCache, capability,
      members := [{ family := famKind, weightX10000 := simplexWeightScale }],
      allWeightsFinite := tensorsOk, supportChartsFittedInF64 := supF64,
      calibrationComputedInF64 := calF64, parityEvidence := parityEv, gradReceipt := gradRec
    }
    let graphIn : GraphIrTopologyInput := {
      topology := topKind, conditioning := .tokenSequence,
      claimedCapability := capability, paramDim, causalEdges, couplingVisits,
      requiredInversionDepth := reqDepth, inversionDepthExecuted := execDepth,
      flowTransformInvertibleAttested := true, withinTokenTransformInvertibleAttested := true,
      rltRestrictedToConditionerHiddenAttested := true, noParamToContextLeakageAttested := true,
      obsOnlyHaltingScheduleAttested := true, exampleLocalCausalRoutingAttested := true
    }
    let missingDepth := capability == .normalizedPosterior && reqDepth == 0
    .ok { artifactInput := artIn, exactParityOk, prismConsistencyErr? := none,
          graphInput? := some graphIn, graphConfigJsonValid := cfgOk,
          graphRequiresCouplingSchedule := requiresCoupling && paramDim >= 2,
          graphMissingInversionDepth := missingDepth }
  | _, _ =>
    .error s!"{payCtx}: unknown payload variant (expected 'Prism' or 'GraphIr')"

private def checkParsedSbiArtifact (parsed : ParsedSbiArtifact) : Except String Unit := do
  match parsed.prismConsistencyErr? with
  | some code => throw code
  | none => pure ()
  if !parsed.exactParityOk then
    throw "NUMSBI_PARITY_EVIDENCE_FAILED"
  checkNumsbiArtifactContract parsed.artifactInput
  match parsed.graphInput? with
  | none => .ok ()
  | some g =>
    if !parsed.graphConfigJsonValid then
      throw "NUMSBI_INVALID_GRAPH_CONFIG_JSON"
    if parsed.graphMissingInversionDepth then
      throw "NUMSBI_MISSING_INVERSION_DEPTH"
    -- Enforce executed >= required depth and topology coupling schedules for EVERY capability
    -- (matching Rust TypedGraphIrArtifact::validate_tensors 1-for-1).
    if g.inversionDepthExecuted < g.requiredInversionDepth then
      throw "GRAPH_IR_INSUFFICIENT_INVERSION_DEPTH"
    if !strictCausalEdgesValid g.paramDim g.causalEdges then
      throw "GRAPH_IR_INVALID_CAUSAL_EDGES"
    if parsed.graphRequiresCouplingSchedule && g.couplingVisits.isEmpty then
      throw "GRAPH_IR_COUPLING_FEWER_THAN_TWO_VISITS"
    if !g.couplingVisits.isEmpty then
      if !g.couplingVisits.all (splitCouplingVisitValid g.paramDim) then
        throw "GRAPH_IR_INVALID_COUPLING_VISIT"
      if !allCoordsCoveredByVisits g.paramDim (g.couplingVisits.map Prod.fst) then
        throw "GRAPH_IR_COUPLING_UNCOVERED_COORD"
    checkGraphIrTopologyContract g

private def describeSbiProvedClaims (parsed : ParsedSbiArtifact) : Array Lean.Json :=
  let base : Array Lean.Json := #[
    .str "Provenance, backend/arch/precision allowlist, f64 shell, typed ParityEvidence, and GradParityReceipt satisfy NumenomicsPlan.SbiGpuArtifactRef.checkNumsbiArtifactContract_sound"
  ]
  match parsed.graphInput? with
  | none =>
    base.push (.str "Prism portfolio member families, simplex weights (|sum - 1| <= 1e-6), and log_weights consistency match capabilityMatchesMembers and PrismArtifact::validate_weights_consistency")
  | some g =>
    let withGraph := base.push (.str "GraphIr causal edges, non-degenerate split-coupling visits, coordinate coverage, and executed >= required inversion depth satisfy NumenomicsPlan.SbiDagFlowRef.checkGraphIrTopologyContract_sound and strictCausalEdges_no_cycle")
    if g.claimedCapability == .normalizedPosterior then
      withGraph.push (.str "NormalizedPosterior GraphIr requires required_inversion_depth >= 1 and exact inversion_depth_executed >= required_inversion_depth")
    else
      withGraph

private structure SbiDiffCase where
  name : String
  artifact : ParsedSbiArtifact
  expectedAdmitted : Bool
  deriving Inhabited

private inductive SbiCliInput where
  | single (artifact : ParsedSbiArtifact)
  | batch (schema : String) (cases : Array SbiDiffCase)

private def parseSbiInputString (text : String) : Except String SbiCliInput := do
  let j ← Lean.Json.parse text
  let obj ← match j with
    | .obj o => .ok o
    | _ => .error "root: expected JSON object"
  if obj.contains "cases" then
    checkExactKeys "sbi_batch" obj ["schema", "cases"]
    let schema ← parseExactString "sbi_batch.schema" (← getField "sbi_batch" obj "schema")
    if schema != "sbi-diffref/v1" then
      throw s!"sbi_batch.schema: expected 'sbi-diffref/v1', got '{schema}'"
    let casesArr ← match (← getField "sbi_batch" obj "cases") with
      | .arr a => .ok a
      | _ => .error "sbi_batch.cases: expected JSON array"
    if casesArr.isEmpty then
      throw "sbi_batch.cases: batch must contain at least one case"
    let mut out : Array SbiDiffCase := Array.mkEmpty casesArr.size
    for i in [:casesArr.size] do
      let cctx := s!"sbi_batch.cases[{i}]"
      let cobj ← match casesArr[i]! with
        | .obj o => .ok o
        | _ => .error s!"{cctx}: expected JSON object"
      checkExactKeys cctx cobj ["name", "artifact", "expected_admitted"]
      let name ← parseExactString s!"{cctx}.name" (← getField cctx cobj "name")
      let artifact ← parseNumsbiArtifactJson s!"{cctx}.artifact" (← getField cctx cobj "artifact")
      let expected ← parseExactBool s!"{cctx}.expected_admitted" (← getField cctx cobj "expected_admitted")
      out := out.push { name, artifact, expectedAdmitted := expected }
    .ok (.batch schema out)
  else
    let art ← parseNumsbiArtifactJson "numsbi" j
    .ok (.single art)

private def assumedListForParsedSbi (parsed : ParsedSbiArtifact) : Array Lean.Json :=
  if parsed.graphInput?.isSome then sbiGraphIrAssumedList else sbiPrismAssumedList

def runCheckSbi (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-sbi" "IO_ERROR" (toString e) sbiPrismAssumedList sbiClaimedByOptimizer).pretty
    return 1
  match parseSbiInputString text with
  | .error msg =>
    IO.println (renderRejected "check-sbi" "PARSE_ERROR" msg sbiPrismAssumedList sbiClaimedByOptimizer).pretty
    return 1
  | .ok (.single parsed) =>
    let assumed := assumedListForParsedSbi parsed
    match checkParsedSbiArtifact parsed with
    | .error code =>
      IO.println (renderRejected "check-sbi" code s!"SBI artifact rejected: {code}" assumed sbiClaimedByOptimizer).pretty
      return 1
    | .ok () =>
      let receipt := Lean.Json.mkObj [
        ("status", .str "ACCEPTED"),
        ("mode", .str "check-sbi"),
        ("schema", .str parsed.artifactInput.schema),
        ("artifact_id", .str parsed.artifactInput.artifactId),
        ("proved_if_assumptions_hold", .arr (describeSbiProvedClaims parsed)),
        ("assumed", .arr assumed),
        ("claimed_by_optimizer", .arr sbiClaimedByOptimizer),
        ("errors", .arr #[])
      ]
      IO.println receipt.pretty
      return 0
  | .ok (.batch schema cases) =>
    let mut results : Array Lean.Json := Array.mkEmpty cases.size
    let mut errors : Array Lean.Json := #[]
    let mut hasPrism : Bool := false
    let mut hasGraphIr : Bool := false
    let mut admittedCount : Nat := 0
    let mut rejectedCount : Nat := 0
    for i in [:cases.size] do
      let c := cases[i]!
      if c.artifact.graphInput?.isSome then
        hasGraphIr := true
      else
        hasPrism := true
      let checkRes := checkParsedSbiArtifact c.artifact
      let admitted := checkRes.isOk
      if admitted then
        admittedCount := admittedCount + 1
      else
        rejectedCount := rejectedCount + 1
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
          ("code", .str "SBI_DIFF_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let batchAssumed :=
      if hasGraphIr && hasPrism then
        sbiGraphIrAssumedList.push (.str "Serialized PrismArtifact support transforms, encoder parameters, and member weights match the evaluated CPU f64 runtime")
      else if hasGraphIr then
        sbiGraphIrAssumedList
      else
        sbiPrismAssumedList
    let mut batchProved : Array Lean.Json := #[]
    if ok then
      batchProved := batchProved.push (.str s!"All {cases.size} differential batch cases ({admittedCount} admitted, {rejectedCount} rejected) matched expected verdicts")
      if hasPrism then
        batchProved := batchProved.push (.str "Admitted Prism cases satisfy NumenomicsPlan.SbiGpuArtifactRef.checkNumsbiArtifactContract_sound and PrismArtifact weight/log_weight consistency; rejected Prism cases failed before or during contract admission")
      if hasGraphIr then
        batchProved := batchProved.push (.str "Admitted GraphIr cases satisfy NumenomicsPlan.SbiGpuArtifactRef.checkNumsbiArtifactContract_sound and NumenomicsPlan.SbiDagFlowRef.checkGraphIrTopologyContract_sound; rejected GraphIr cases failed payload/topology/contract checks")
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-sbi"),
      ("schema", .str schema),
      ("case_count", Lean.toJson cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr batchProved),
      ("assumed", .arr batchAssumed),
      ("claimed_by_optimizer", .arr sbiClaimedByOptimizer),
      ("errors", .arr errors)
    ]
    IO.println receipt.pretty
    return if ok then 0 else 1

/-! ## `check-sbi-policy`: `SbiHighDRef` & `SbiSpinorNonFmRef` Declared-Policy Validator -/

private def sbiPolicyAssumedList : Array Lean.Json := #[
  .str "Declared JSON policy fields faithfully reflect the executed training, halting, encoder, and capability configuration",
  .str "Continuous density, Riemannian geometry, and floating-point arithmetic properties outside the discrete Layer 2 checkers hold separately"
]

private def sbiPolicyClaimedByOptimizer : Array Lean.Json := #[
  .str "Caller asserts SBI high-dimensional flow, looped-conditioner, encoder-modality, non-FM capability, masked-conditioning, or escalation policy satisfies SbiHighDRef / SbiSpinorNonFmRef / SbiMaskCondRef / SbiEscalationRef admission contracts"
]

private inductive ParsedSbiPolicy where
  | highDFlow (input : HighDFlowContractInput)
  | huginnLoop (input : HuginnLoopInput)
  | encoderModality (modality : ObsModalityKind) (posEnc : PositionalEncodingKind)
  | nonFm (input : NonFmContractInput)
  | maskCond (input : MaskCondContractInput)
  | escalation (input : SbiEscalationInput)
  deriving Inhabited

private def ParsedSbiPolicy.kindName : ParsedSbiPolicy → String
  | .highDFlow _ => "highd_flow"
  | .huginnLoop _ => "huginn_loop"
  | .encoderModality _ _ => "encoder_modality"
  | .nonFm _ => "non_fm"
  | .maskCond _ => "mask_cond"
  | .escalation _ => "escalation"

private def checkParsedSbiPolicy : ParsedSbiPolicy → Except String Unit
  | .highDFlow input => checkHighDFlowContract input
  | .huginnLoop input => checkHuginnLoopContract input
  | .encoderModality modality posEnc => checkEncoderModality modality posEnc
  | .nonFm input => checkNonFmContract input
  | .maskCond input => checkMaskCondContract input
  | .escalation input => checkSbiEscalationContract input

private def describeSbiPolicyProved : ParsedSbiPolicy → Array Lean.Json
  | .highDFlow _ => #[
      .str "Declared High-D flow policy satisfies NumenomicsPlan.SbiHighDRef.checkHighDFlowContract_sound (Stage-0 train-only split and positive Cholesky diagonal when enabled, cross-block mixing for d >= 2, admissible scale transform, ActNorm, zero-init heads, every-epoch early stopping)"
    ]
  | .huginnLoop _ => #[
      .str "Declared looped flow-conditioner policy satisfies NumenomicsPlan.SbiSpinorNonFmRef.checkHuginnLoopContract_sound (positive BPTT and eval depth, prelude anchor, deterministic observation-only eval halting, from-scratch training, RLT restricted to conditioner)"
    ]
  | .encoderModality _ _ => #[
      .str "Declared encoder modality and positional-encoding pair satisfies NumenomicsPlan.SbiSpinorNonFmRef.checkEncoderModality_sound (forbidding positional/RoPE/causal-Ewald encodings on unordered sets and dense vectors)"
    ]
  | .nonFm _ => #[
      .str "Declared non-flow-matching SBI capability policy satisfies NumenomicsPlan.SbiSpinorNonFmRef.checkNonFmContract_sound (capability typing, normalized-base checks, PSIS gate and base-KL ceiling on Hybrid Ratio, multimodal guard on raw non-unit EqM)"
    ]
  | .maskCond _ => #[
      .str "Declared arbitrary-conditioning and missingness policy satisfies NumenomicsPlan.SbiMaskCondRef.checkMaskCondContract_sound (disjoint target/cond masks, non-empty target, Train-only positive-shrinkage Stage-0 joint fit, observed-only encoder masking, capability discipline)"
    ]
  | .escalation _ => #[
      .str "Declared SBI escalation policy satisfies NumenomicsPlan.SbiEscalationRef.checkSbiEscalationContract_sound (OOD/PSIS gating, frozen transport typestate, heavy-tail base dominance, cross-fitted bridge proposals, positive defensive TSNPE mixing)"
    ]

private def parseStage0FitSplit (ctx : String) (j : Lean.Json) : Except String Stage0FitSplit := do
  let s ← parseExactString ctx j
  match s with
  | "train" => .ok .train
  | "selection" => .ok .selection
  | "calibration" => .ok .calibration
  | "evaluation" => .ok .evaluation
  | _ => .error s!"{ctx}: unknown stage0_fit_split '{s}' (expected train, selection, calibration, or evaluation)"

private def parseScaleTransformKind (ctx : String) (j : Lean.Json) : Except String ScaleTransformKind :=
  match j with
  | .str "shifted_softplus_arcsinh" => .ok .shiftedSoftplusArcsinh
  | .obj o => do
    checkExactKeys ctx o ["bounded_tanh_clamp"]
    let maxFactor ← parseExactNat s!"{ctx}.bounded_tanh_clamp" (← getField ctx o "bounded_tanh_clamp")
    .ok (.boundedTanhClamp maxFactor)
  | _ => .error s!"{ctx}: expected 'shifted_softplus_arcsinh' or bounded_tanh_clamp object, got {j.compress}"

private def parseObsModalityKind (ctx : String) (j : Lean.Json) : Except String ObsModalityKind := do
  let s ← parseExactString ctx j
  match s with
  | "dense" => .ok .dense
  | "sequence_1d" => .ok .sequence1d
  | "exchangeable_set" => .ok .exchangeableSet
  | "nested_set" => .ok .nestedSet
  | _ => .error s!"{ctx}: unknown modality '{s}' (expected dense, sequence_1d, exchangeable_set, or nested_set)"

private def parsePositionalEncodingKind (ctx : String) (j : Lean.Json) : Except String PositionalEncodingKind := do
  let s ← parseExactString ctx j
  match s with
  | "none" => .ok .none
  | "standard_rope" => .ok .standardRope
  | "abelian_gilbert_rope" => .ok .abelianGilbertRope
  | "non_abelian_loxo_rel" => .ok .nonAbelianLoxoRel
  | "causal_ewald" => .ok .causalEwald
  | _ => .error s!"{ctx}: unknown positional_encoding '{s}' (expected none, standard_rope, abelian_gilbert_rope, non_abelian_loxo_rel, or causal_ewald)"

private def parseNonFmMethodKind (ctx : String) (j : Lean.Json) : Except String NonFmMethodKind := do
  let s ← parseExactString ctx j
  match s with
  | "self_consistency_flow" => .ok .selfConsistencyFlow
  | "hybrid_flow_ratio_psis" => .ok .hybridFlowRatioPsis
  | "ar_riemann_bar_lomax" => .ok .arRiemannBarLomax
  | "conditional_mean_flow" => .ok .conditionalMeanFlow
  | "compositional_score_smc" => .ok .compositionalScoreSmc
  | "raw_eqm_non_unit_schedule" => .ok .rawEqmNonUnitSchedule
  | _ => .error s!"{ctx}: unknown non-FM method '{s}'"

private def parseNonFmCapability (ctx : String) (j : Lean.Json) : Except String NonFmCapability := do
  let s ← parseExactString ctx j
  match s with
  | "normalized_posterior" => .ok .normalizedPosterior
  | "unnormalized_ratio" => .ok .unnormalizedRatio
  | "posterior_sampler" => .ok .posteriorSampler
  | _ => .error s!"{ctx}: unknown claimed_capability '{s}' (expected normalized_posterior, unnormalized_ratio, or posterior_sampler)"

private def parseMaskCondMethodKind (ctx : String) (j : Lean.Json) : Except String MaskCondMethodKind := do
  let s ← parseExactString ctx j
  match s with
  | "schur_residual_masked_flow" => .ok .schurResidualMaskedFlow
  | "masked_autoregressive_flow" => .ok .maskedAutoregressiveFlow
  | "token_diffusion_simformer" => .ok .tokenDiffusionSimformer
  | _ => .error s!"{ctx}: unknown mask_cond method '{s}' (expected schur_residual_masked_flow, masked_autoregressive_flow, or token_diffusion_simformer)"

private def parseMaskCondCapability (ctx : String) (j : Lean.Json) : Except String MaskCondCapability := do
  let s ← parseExactString ctx j
  match s with
  | "normalized_posterior" => .ok .normalizedPosterior
  | "posterior_sampler" => .ok .posteriorSampler
  | _ => .error s!"{ctx}: unknown mask_cond claimed_capability '{s}' (expected normalized_posterior or posterior_sampler)"

private def parseEscalationRoute (ctx : String) (j : Lean.Json) : Except String EscalationRoute := do
  let s ← parseExactString ctx j
  match s with
  | "accept_amortized" => .ok .acceptAmortized
  | "psis_reweight" => .ok .psisReweight
  | "escalate_mcmc_smc" => .ok .escalateMcmcSmc
  | "tsnpe_defensive_round" => .ok .tsnpeDefensiveRound
  | _ => .error s!"{ctx}: unknown escalation route '{s}' (expected accept_amortized, psis_reweight, escalate_mcmc_smc, or tsnpe_defensive_round)"

private def parseSbiPolicyObj (ctx : String) (requireSchema : Bool) (j : Lean.Json) :
    Except String ParsedSbiPolicy := do
  let obj ← match j with
    | .obj o => .ok o
    | _ => .error s!"{ctx}: expected JSON object"
  if requireSchema then
    let schema ← parseExactString s!"{ctx}.schema" (← getField ctx obj "schema")
    if schema != "sbi-policy/v1" then
      throw s!"{ctx}.schema: expected 'sbi-policy/v1', got '{schema}'"
  let kind ← parseExactString s!"{ctx}.kind" (← getField ctx obj "kind")
  let prefixKeys := if requireSchema then ["schema", "kind"] else ["kind"]
  match kind with
  | "highd_flow" =>
    checkExactKeys ctx obj (prefixKeys ++ [
      "param_dim", "stage0_enabled", "stage0_fit_split", "stage0_all_diag_pos",
      "has_cross_block_mixing", "scale_kind", "target_contraction_x100",
      "act_norm_enabled", "zero_init_heads", "every_epoch_val_early_stop"
    ])
    let paramDim ← parseExactNat s!"{ctx}.param_dim" (← getField ctx obj "param_dim")
    let stage0Enabled ← parseExactBool s!"{ctx}.stage0_enabled" (← getField ctx obj "stage0_enabled")
    let stage0FitSplit ← parseStage0FitSplit s!"{ctx}.stage0_fit_split" (← getField ctx obj "stage0_fit_split")
    let stage0AllDiagPos ← parseExactBool s!"{ctx}.stage0_all_diag_pos" (← getField ctx obj "stage0_all_diag_pos")
    let hasCrossBlockMixing ← parseExactBool s!"{ctx}.has_cross_block_mixing" (← getField ctx obj "has_cross_block_mixing")
    let scaleKind ← parseScaleTransformKind s!"{ctx}.scale_kind" (← getField ctx obj "scale_kind")
    let targetContractionX100 ← parseExactNat s!"{ctx}.target_contraction_x100" (← getField ctx obj "target_contraction_x100")
    let actNormEnabled ← parseExactBool s!"{ctx}.act_norm_enabled" (← getField ctx obj "act_norm_enabled")
    let zeroInitHeads ← parseExactBool s!"{ctx}.zero_init_heads" (← getField ctx obj "zero_init_heads")
    let everyEpochValEarlyStop ← parseExactBool s!"{ctx}.every_epoch_val_early_stop" (← getField ctx obj "every_epoch_val_early_stop")
    .ok (.highDFlow {
      paramDim, stage0Enabled, stage0FitSplit, stage0AllDiagPos,
      hasCrossBlockMixing, scaleKind, targetContractionX100,
      actNormEnabled, zeroInitHeads, everyEpochValEarlyStop
    })
  | "huginn_loop" =>
    checkExactKeys ctx obj (prefixKeys ++ [
      "r_bptt_fixed", "eval_depth", "anchor_from_prelude",
      "eval_deterministic_halting", "eval_halting_obs_only",
      "trained_from_scratch", "rlt_only_in_conditioner"
    ])
    let rBpttFixed ← parseExactNat s!"{ctx}.r_bptt_fixed" (← getField ctx obj "r_bptt_fixed")
    let evalDepth ← parseExactNat s!"{ctx}.eval_depth" (← getField ctx obj "eval_depth")
    let anchorFromPrelude ← parseExactBool s!"{ctx}.anchor_from_prelude" (← getField ctx obj "anchor_from_prelude")
    let evalDeterministicHalting ← parseExactBool s!"{ctx}.eval_deterministic_halting" (← getField ctx obj "eval_deterministic_halting")
    let evalHaltingObsOnly ← parseExactBool s!"{ctx}.eval_halting_obs_only" (← getField ctx obj "eval_halting_obs_only")
    let trainedFromScratch ← parseExactBool s!"{ctx}.trained_from_scratch" (← getField ctx obj "trained_from_scratch")
    let rltOnlyInConditioner ← parseExactBool s!"{ctx}.rlt_only_in_conditioner" (← getField ctx obj "rlt_only_in_conditioner")
    .ok (.huginnLoop {
      rBpttFixed, evalDepth, anchorFromPrelude,
      evalDeterministicHalting, evalHaltingObsOnly,
      trainedFromScratch, rltOnlyInConditioner
    })
  | "encoder_modality" =>
    checkExactKeys ctx obj (prefixKeys ++ ["modality", "positional_encoding"])
    let modality ← parseObsModalityKind s!"{ctx}.modality" (← getField ctx obj "modality")
    let posEnc ← parsePositionalEncodingKind s!"{ctx}.positional_encoding" (← getField ctx obj "positional_encoding")
    .ok (.encoderModality modality posEnc)
  | "non_fm" =>
    checkExactKeys ctx obj (prefixKeys ++ [
      "method", "claimed_capability", "base_head_normalized",
      "psis_gate_enabled", "base_kl_nats_x100", "max_hybrid_kl_nats_x100",
      "target_is_multimodal_bayesian"
    ])
    let method ← parseNonFmMethodKind s!"{ctx}.method" (← getField ctx obj "method")
    let claimedCapability ← parseNonFmCapability s!"{ctx}.claimed_capability" (← getField ctx obj "claimed_capability")
    let baseHeadNormalized ← parseExactBool s!"{ctx}.base_head_normalized" (← getField ctx obj "base_head_normalized")
    let psisGateEnabled ← parseExactBool s!"{ctx}.psis_gate_enabled" (← getField ctx obj "psis_gate_enabled")
    let baseKlNatsX100 ← parseExactNat s!"{ctx}.base_kl_nats_x100" (← getField ctx obj "base_kl_nats_x100")
    let maxHybridKlNatsX100 ← parseExactNat s!"{ctx}.max_hybrid_kl_nats_x100" (← getField ctx obj "max_hybrid_kl_nats_x100")
    let targetIsMultimodalBayesian ← parseExactBool s!"{ctx}.target_is_multimodal_bayesian" (← getField ctx obj "target_is_multimodal_bayesian")
    .ok (.nonFm {
      method, claimedCapability, baseHeadNormalized,
      psisGateEnabled, baseKlNatsX100, maxHybridKlNatsX100,
      targetIsMultimodalBayesian
    })
  | "mask_cond" =>
    checkExactKeys ctx obj (prefixKeys ++ [
      "total_dim", "target_mask", "cond_mask",
      "stage0_joint_fit_split_is_train", "stage0_shrinkage_pos",
      "encoder_ignores_unobserved", "method", "claimed_capability"
    ])
    let totalDim ← parseExactNat s!"{ctx}.total_dim" (← getField ctx obj "total_dim")
    let targetMask ← parseBoolList s!"{ctx}.target_mask" (← getField ctx obj "target_mask")
    let condMask ← parseBoolList s!"{ctx}.cond_mask" (← getField ctx obj "cond_mask")
    let stage0JointFitSplitIsTrain ← parseExactBool s!"{ctx}.stage0_joint_fit_split_is_train" (← getField ctx obj "stage0_joint_fit_split_is_train")
    let stage0ShrinkagePos ← parseExactBool s!"{ctx}.stage0_shrinkage_pos" (← getField ctx obj "stage0_shrinkage_pos")
    let encoderIgnoresUnobserved ← parseExactBool s!"{ctx}.encoder_ignores_unobserved" (← getField ctx obj "encoder_ignores_unobserved")
    let method ← parseMaskCondMethodKind s!"{ctx}.method" (← getField ctx obj "method")
    let claimedCapability ← parseMaskCondCapability s!"{ctx}.claimed_capability" (← getField ctx obj "claimed_capability")
    .ok (.maskCond {
      totalDim, targetMask, condMask,
      stage0JointFitSplitIsTrain, stage0ShrinkagePos,
      encoderIgnoresUnobserved, method, claimedCapability
    })
  | "escalation" =>
    checkExactKeys ctx obj (prefixKeys ++ [
      "ood_rejected", "psis_k_hat_x100", "has_explicit_likelihood",
      "transport_frozen_before_sampling", "target_is_heavy_tailed",
      "base_is_heavy_tailed", "bridge_cross_fitted",
      "tsnpe_defensive_beta_x100", "route"
    ])
    let oodRejected ← parseExactBool s!"{ctx}.ood_rejected" (← getField ctx obj "ood_rejected")
    let psisKHatX100 ← parseExactNat s!"{ctx}.psis_k_hat_x100" (← getField ctx obj "psis_k_hat_x100")
    let hasExplicitLikelihood ← parseExactBool s!"{ctx}.has_explicit_likelihood" (← getField ctx obj "has_explicit_likelihood")
    let transportFrozenBeforeSampling ← parseExactBool s!"{ctx}.transport_frozen_before_sampling" (← getField ctx obj "transport_frozen_before_sampling")
    let targetIsHeavyTailed ← parseExactBool s!"{ctx}.target_is_heavy_tailed" (← getField ctx obj "target_is_heavy_tailed")
    let baseIsHeavyTailed ← parseExactBool s!"{ctx}.base_is_heavy_tailed" (← getField ctx obj "base_is_heavy_tailed")
    let bridgeCrossFitted ← parseExactBool s!"{ctx}.bridge_cross_fitted" (← getField ctx obj "bridge_cross_fitted")
    let tsnpeDefensiveBetaX100 ← parseExactNat s!"{ctx}.tsnpe_defensive_beta_x100" (← getField ctx obj "tsnpe_defensive_beta_x100")
    let route ← parseEscalationRoute s!"{ctx}.route" (← getField ctx obj "route")
    .ok (.escalation {
      oodRejected, psisKHatX100, hasExplicitLikelihood,
      transportFrozenBeforeSampling, targetIsHeavyTailed,
      baseIsHeavyTailed, bridgeCrossFitted,
      tsnpeDefensiveBetaX100, route
    })
  | _ => .error s!"{ctx}.kind: unknown policy kind '{kind}' (expected highd_flow, huginn_loop, encoder_modality, non_fm, mask_cond, or escalation)"

private structure SbiPolicyDiffCase where
  name : String
  policy : ParsedSbiPolicy
  expectedAdmitted : Bool
  deriving Inhabited

private inductive SbiPolicyInput where
  | single (policy : ParsedSbiPolicy)
  | batch (schema : String) (cases : Array SbiPolicyDiffCase)

private def parseSbiPolicyInputString (text : String) : Except String SbiPolicyInput := do
  let j ← Lean.Json.parse text
  let obj ← match j with
    | .obj o => .ok o
    | _ => .error "sbi_policy: expected top-level JSON object"
  if obj.contains "cases" then
    checkExactKeys "sbi_policy_batch" obj ["schema", "cases"]
    let schema ← parseExactString "sbi_policy_batch.schema" (← getField "sbi_policy_batch" obj "schema")
    if schema != "sbi-policy-diffref/v1" then
      throw s!"sbi_policy_batch.schema: expected 'sbi-policy-diffref/v1', got '{schema}'"
    let casesArr ← match (← getField "sbi_policy_batch" obj "cases") with
      | .arr a => .ok a
      | _ => .error "sbi_policy_batch.cases: expected JSON array"
    if casesArr.isEmpty then
      throw "sbi_policy_batch.cases: batch must contain at least one case"
    let mut out : Array SbiPolicyDiffCase := Array.mkEmpty casesArr.size
    for i in [:casesArr.size] do
      let cctx := s!"sbi_policy_batch.cases[{i}]"
      let cobj ← match casesArr[i]! with
        | .obj o => .ok o
        | _ => .error s!"{cctx}: expected JSON object"
      checkExactKeys cctx cobj ["name", "policy", "expected_admitted"]
      let name ← parseExactString s!"{cctx}.name" (← getField cctx cobj "name")
      let policy ← parseSbiPolicyObj s!"{cctx}.policy" false (← getField cctx cobj "policy")
      let expected ← parseExactBool s!"{cctx}.expected_admitted" (← getField cctx cobj "expected_admitted")
      out := out.push { name, policy, expectedAdmitted := expected }
    .ok (.batch schema out)
  else
    let policy ← parseSbiPolicyObj "sbi_policy" true j
    .ok (.single policy)

def runCheckSbiPolicy (path : String) : IO UInt32 := do
  let text ← try IO.FS.readFile path catch e => do
    IO.println (renderRejected "check-sbi-policy" "IO_ERROR" (toString e) sbiPolicyAssumedList sbiPolicyClaimedByOptimizer).pretty
    return 1
  match parseSbiPolicyInputString text with
  | .error msg =>
    IO.println (renderRejected "check-sbi-policy" "PARSE_ERROR" msg sbiPolicyAssumedList sbiPolicyClaimedByOptimizer).pretty
    return 1
  | .ok (.single policy) =>
    match checkParsedSbiPolicy policy with
    | .error code =>
      IO.println (renderRejected "check-sbi-policy" code s!"SBI policy rejected: {code}" sbiPolicyAssumedList sbiPolicyClaimedByOptimizer).pretty
      return 1
    | .ok () =>
      let receipt := Lean.Json.mkObj [
        ("status", .str "ACCEPTED"),
        ("mode", .str "check-sbi-policy"),
        ("schema", .str "sbi-policy/v1"),
        ("kind", .str policy.kindName),
        ("proved_if_assumptions_hold", .arr (describeSbiPolicyProved policy)),
        ("assumed", .arr sbiPolicyAssumedList),
        ("claimed_by_optimizer", .arr sbiPolicyClaimedByOptimizer),
        ("errors", .arr #[])
      ]
      IO.println receipt.pretty
      return 0
  | .ok (.batch schema cases) =>
    let mut results : Array Lean.Json := Array.mkEmpty cases.size
    let mut errors : Array Lean.Json := #[]
    let mut admittedCount : Nat := 0
    let mut rejectedCount : Nat := 0
    let mut highDAdm : Nat := 0
    let mut highDRej : Nat := 0
    let mut huginnAdm : Nat := 0
    let mut huginnRej : Nat := 0
    let mut modAdm : Nat := 0
    let mut modRej : Nat := 0
    let mut nonFmAdm : Nat := 0
    let mut nonFmRej : Nat := 0
    let mut maskCondAdm : Nat := 0
    let mut maskCondRej : Nat := 0
    let mut escAdm : Nat := 0
    let mut escRej : Nat := 0
    for i in [:cases.size] do
      let c := cases[i]!
      let checkRes := checkParsedSbiPolicy c.policy
      let admitted := checkRes.isOk
      if admitted then admittedCount := admittedCount + 1
      else rejectedCount := rejectedCount + 1
      match c.policy with
      | .highDFlow _ =>
        if admitted then highDAdm := highDAdm + 1 else highDRej := highDRej + 1
      | .huginnLoop _ =>
        if admitted then huginnAdm := huginnAdm + 1 else huginnRej := huginnRej + 1
      | .encoderModality _ _ =>
        if admitted then modAdm := modAdm + 1 else modRej := modRej + 1
      | .nonFm _ =>
        if admitted then nonFmAdm := nonFmAdm + 1 else nonFmRej := nonFmRej + 1
      | .maskCond _ =>
        if admitted then maskCondAdm := maskCondAdm + 1 else maskCondRej := maskCondRej + 1
      | .escalation _ =>
        if admitted then escAdm := escAdm + 1 else escRej := escRej + 1
      let reasonJson : Lean.Json := match checkRes with
        | .ok () => .null
        | .error r => .str r
      let matched := admitted == c.expectedAdmitted
      results := results.push (Lean.Json.mkObj [
        ("case", Lean.toJson i),
        ("name", .str c.name),
        ("kind", .str c.policy.kindName),
        ("admitted", .bool admitted),
        ("expected_admitted", .bool c.expectedAdmitted),
        ("matched", .bool matched),
        ("reason", reasonJson)
      ])
      if !matched then
        let msg := s!"case {i} ({c.name}): expected admitted={c.expectedAdmitted}, got admitted={admitted} ({match checkRes with | .error r => r | .ok () => "ok"})"
        errors := errors.push (Lean.Json.mkObj [
          ("code", .str "SBI_POLICY_DIFF_MISMATCH"),
          ("message", .str msg)
        ])
    let ok := errors.isEmpty
    let mut batchProved : Array Lean.Json := #[]
    if ok then
      batchProved := batchProved.push (.str s!"All {cases.size} SBI policy differential cases ({admittedCount} admitted, {rejectedCount} rejected) matched expected verdicts")
      if highDAdm > 0 then
        batchProved := batchProved.push (.str s!"{highDAdm} admitted High-D flow policy case(s) satisfy NumenomicsPlan.SbiHighDRef.checkHighDFlowContract_sound")
      if highDRej > 0 then
        batchProved := batchProved.push (.str s!"{highDRej} rejected High-D flow policy case(s) failed NumenomicsPlan.SbiHighDRef.checkHighDFlowContract admission")
      if huginnAdm > 0 then
        batchProved := batchProved.push (.str s!"{huginnAdm} admitted looped-conditioner policy case(s) satisfy NumenomicsPlan.SbiSpinorNonFmRef.checkHuginnLoopContract_sound")
      if huginnRej > 0 then
        batchProved := batchProved.push (.str s!"{huginnRej} rejected looped-conditioner policy case(s) failed NumenomicsPlan.SbiSpinorNonFmRef.checkHuginnLoopContract admission")
      if modAdm > 0 then
        batchProved := batchProved.push (.str s!"{modAdm} admitted encoder-modality policy case(s) satisfy NumenomicsPlan.SbiSpinorNonFmRef.checkEncoderModality_sound")
      if modRej > 0 then
        batchProved := batchProved.push (.str s!"{modRej} rejected encoder-modality policy case(s) failed NumenomicsPlan.SbiSpinorNonFmRef.checkEncoderModality admission")
      if nonFmAdm > 0 then
        batchProved := batchProved.push (.str s!"{nonFmAdm} admitted non-FM capability policy case(s) satisfy NumenomicsPlan.SbiSpinorNonFmRef.checkNonFmContract_sound")
      if nonFmRej > 0 then
        batchProved := batchProved.push (.str s!"{nonFmRej} rejected non-FM capability policy case(s) failed NumenomicsPlan.SbiSpinorNonFmRef.checkNonFmContract admission")
      if maskCondAdm > 0 then
        batchProved := batchProved.push (.str s!"{maskCondAdm} admitted masked-conditioning policy case(s) satisfy NumenomicsPlan.SbiMaskCondRef.checkMaskCondContract_sound")
      if maskCondRej > 0 then
        batchProved := batchProved.push (.str s!"{maskCondRej} rejected masked-conditioning policy case(s) failed NumenomicsPlan.SbiMaskCondRef.checkMaskCondContract admission")
      if escAdm > 0 then
        batchProved := batchProved.push (.str s!"{escAdm} admitted SBI escalation policy case(s) satisfy NumenomicsPlan.SbiEscalationRef.checkSbiEscalationContract_sound")
      if escRej > 0 then
        batchProved := batchProved.push (.str s!"{escRej} rejected SBI escalation policy case(s) failed NumenomicsPlan.SbiEscalationRef.checkSbiEscalationContract admission")
    let receipt := Lean.Json.mkObj [
      ("status", .str (if ok then "ACCEPTED" else "REJECTED")),
      ("mode", .str "check-sbi-policy"),
      ("schema", .str schema),
      ("case_count", Lean.toJson cases.size),
      ("mismatch_count", Lean.toJson errors.size),
      ("results", .arr results),
      ("proved_if_assumptions_hold", .arr batchProved),
      ("assumed", .arr sbiPolicyAssumedList),
      ("claimed_by_optimizer", .arr sbiPolicyClaimedByOptimizer),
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
  | ["check-sbi", path] => NumenomicsPlan.runCheckSbi path
  | ["check-sbi-policy", path] => NumenomicsPlan.runCheckSbiPolicy path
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
    IO.eprintln "  plan_validator check-sbi <artifact_or_batch.json>"
    IO.eprintln "  plan_validator check-sbi-policy <policy_or_batch.json>"
    return 2

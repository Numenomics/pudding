import NumenomicsPlan.Core

/-!
# `NumenomicsPlan.ContractCore` — Tier-2 Imperative Arena & Freeze Lifecycle Contract Checker (`contract-program/v3`)

Zero Mathlib dependencies so `plan_validator` compiles and links in seconds while proving
full structural soundness (`SummarySound`, `checkContract_sound`, `kernelWrite_disjoint_sound`)
directly in Lean 4 core.

Validates imperative single-trace arena/freeze lifecycles for cold-path CI tests:
* Stateful `FitTransport → FreezeTransport → RunPullback` lifecycle (no unfrozen pullback,
  no double-freeze).
* `ExactNorm` vs `UpToConstant` normalization provenance on `DeclareTarget` / `RunBridgeLogZ`
  (matching `numenomics-core/src/norm.rs` `#361`).
* SSA fresh-binding discipline (prevents variable shadowing).
* Flat `ScratchArena` `AllocSlice → KernelWrite → FreeSlice` bounds, pairwise live-slice
  disjointness, initialized-read enforcement, and disjoint write-read / write-write safety
  (`kernelWrite_disjoint_sound` → `arena_disjoint_write_sound`).
* Strictly parks `GuardedIndepChains` in research (rejected in production).
-/

namespace NumenomicsPlan.Contract

/-- Schema tag for imperative contract programs. -/
def expectedContractSchema : String := "contract-program/v3"

/-- Erased ghost metadata tracked per imperative variable. -/
inductive GhostBinding where
  | measure (rootName : String) (rootDim : Nat) (localDim : Nat)
      (eliminated : Bool) (isBase : Bool) (norm : NormTag)
      (pullbackParent : Option String) (pullbackTransport : Option String)
  | transport (measureVar : String) (family : Family) (frozen : Bool) (dim : Nat)
  | draws (measureVar : String) (rootName : String) (rootDim : Nat)
      (nChains : Nat) (kernel : SamplerKernel) (eliminated : Bool) (isBase : Bool)
  | slice (offset : Nat) (len : Nat) (alive : Bool) (initialized : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Imperative ghost environment (association list for 100% kernel reducibility under `decide`). -/
abbrev GhostEnv := List (String × GhostBinding)

def GhostEnv.lookup? (env : GhostEnv) (name : String) : Option GhostBinding :=
  (env.find? fun p => p.1 == name).map Prod.snd

def GhostEnv.insert (env : GhostEnv) (name : String) (b : GhostBinding) : GhostEnv :=
  (name, b) :: env.filter fun p => p.1 != name

/-- Imperative statement with explicit `requires`/`ensures` ghost semantics. -/
inductive ContractStmt where
  | declareTarget (out : String) (name : String) (dim : Nat) (norm : NormTag := .exactNorm)
  | runEliminate (out : String) (measure : String) (keptDim : Nat) (pass : ElimPass)
      (varSupports : Array VarSupport) (supportDeps : Array (Array Nat))
  | fitTransport (out : String) (measure : String) (family : Family)
  | freezeTransport (transport : String)
  | runPullback (out : String) (measure : String) (transport : String) (logDet : Bool)
  | runSample (out : String) (measure : String) (nChains : Nat) (kernel : SamplerKernel)
      (elideInteriorLp : Bool) (stateDependentGuard : Bool)
  | runPushForward (out : String) (draws : String) (transport : String)
  | runBridgeLogZ (measure : String) (draws : String) (norm : NormTag := .exactNorm)
  | runBasinEvidence (measure : String) (draws : String)
      (mode : BasinMode) (fitScheme : FitScheme)
  | allocSlice (name : String) (offset : Nat) (len : Nat)
  | kernelWrite (reads : Array String) (writes : Array String)
  | freeSlice (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Imperative contract program (`contract-program/v3`). -/
structure ContractProgram where
  schema : String
  arenaSize : Nat
  stmts : Array ContractStmt
  deriving DecidableEq, Repr, Inhabited

/-- Structured `requires`-violation errors with exact statement line index. -/
inductive ContractErr where
  | badSchema (got : String)
  | requiresFailed (line : Nat) (code : String) (clause : String)
  deriving DecidableEq, Repr

/-- Summary emitted on acceptance of a `ContractProgram`. -/
structure ContractSummary where
  finalEnv : GhostEnv
  bridgeTargets : List (String × Nat × NormTag)
  basinChecks : List (String × Nat × Nat × BasinMode × FitScheme)
  arenaWritesVerified : Nat
  deriving DecidableEq, Repr, Inhabited

def lookupLiveSlice? (env : GhostEnv) (name : String) : Option ArenaBuffer :=
  match env.lookup? name with
  | some (.slice offset len true _) => some { name, offset, len }
  | _ => none

def lookupInitLiveSlice? (env : GhostEnv) (name : String) : Option ArenaBuffer :=
  match env.lookup? name with
  | some (.slice offset len true true) => some { name, offset, len }
  | _ => none

/-- Mark a list of live arena slices as initialized after `KernelWrite`. -/
def markSlicesInitialized (env : GhostEnv) : List String → GhostEnv
  | [] => env
  | w :: ws =>
    let env' := match env.lookup? w with
      | some (.slice o l true _) => env.insert w (.slice o l true true)
      | _ => env
    markSlicesInitialized env' ws

/-- Check that a candidate slice `[offset, offset + len)` is disjoint from every currently
live slice in `env`. -/
def disjointFromLiveSlices (env : GhostEnv) (cand : ArenaBuffer) : Bool :=
  env.all fun p =>
    match p.2 with
    | .slice o l true _ => slicesDisjoint cand { name := p.1, offset := o, len := l }
    | _ => true

/-- Check that no existing `measure` binding in `env` has the same `rootName` with a conflicting
`rootDim` or `norm`. -/
def targetMetaConsistent (env : GhostEnv) (name : String) (dim : Nat) (norm : NormTag) : Bool :=
  env.all fun p =>
    match p.2 with
    | .measure rName rDim _ _ _ rNorm _ _ => rName != name || (rDim == dim && rNorm == norm)
    | _ => true

/-- Check one imperative statement against `(arenaSize, summary)` by discharging every `requires`
clause and applying its `ensures` ghost-state update. -/
def checkStmt (arenaSize : Nat) (line : Nat) (st : ContractSummary) (stmt : ContractStmt) :
    Except ContractErr ContractSummary :=
  let env := st.finalEnv
  match stmt with
  | .declareTarget out name dim norm =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else if name.isEmpty then
      .error (.requiresFailed line "EMPTY_TARGET_NAME" "requires !target.name.isEmpty")
    else if dim == 0 then
      .error (.requiresFailed line "ZERO_DIM" "requires target.dim > 0")
    else if !targetMetaConsistent env name dim norm then
      .error (.requiresFailed line "TARGET_META_CONFLICT" ("requires target '" ++ toString (name) ++ "' dim=" ++ toString (dim) ++ ", norm=" ++ toString (norm.toWire) ++ " matches earlier declaration"))
    else
      .ok { st with finalEnv := env.insert out (.measure name dim dim false true norm none none) }
  | .runEliminate out mVar keptDim pass varSupports supportDeps =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else
      match env.lookup? mVar with
      | some (.measure rName rDim lDim _ _ norm _ _) =>
        if keptDim == 0 || !(keptDim < lDim) then
          .error (.requiresFailed line "INVALID_KEPT_DIM" ("requires 0 < kept_dim < dim(" ++ toString (mVar) ++ ")=" ++ toString (lDim)))
        else if varSupports.size != lDim then
          .error (.requiresFailed line "VAR_SUPPORTS_LEN_MISMATCH" ("requires var_supports.len == " ++ toString (lDim)))
        else if !elimVarsSupportValid pass keptDim varSupports then
          let code := if pass.isDiscrete then "DRIFT_D_HMM_NON_DISCRETE_SUPPORT" else "DRIFT_D_BOUNDED_ELIM_SUPPORT"
          .error (.requiresFailed line code ("requires elimVarsSupportValid(" ++ toString (pass.toWire) ++ ", kept_dim=" ++ toString (keptDim) ++ ")"))
        else if supportDeps.size != lDim then
          .error (.requiresFailed line "SUPPORT_DEPS_LEN_MISMATCH" ("requires support_deps.len == " ++ toString (lDim)))
        else if !supportDepsInRange lDim supportDeps then
          .error (.requiresFailed line "SUPPORT_DEP_OUT_OF_RANGE" ("requires support_deps indices < " ++ toString (lDim)))
        else if !supportDepsFreeOfElim keptDim supportDeps then
          .error (.requiresFailed line "DRIFT_D_DEPENDENT_SUPPORT" ("requires supportDepsFreeOfElim(kept_dim=" ++ toString (keptDim) ++ ")"))
        else
          .ok { st with finalEnv := env.insert out (.measure rName rDim keptDim true false norm none none) }
      | _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .fitTransport out mVar family =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else
      match env.lookup? mVar with
      | some (.measure _ _ lDim _ _ _ _ _) =>
        .ok { st with finalEnv := env.insert out (.transport mVar family false lDim) }
      | _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .freezeTransport trVar =>
    match env.lookup? trVar with
    | some (.transport mVar fam false dim) =>
      .ok { st with finalEnv := env.insert trVar (.transport mVar fam true dim) }
    | some (.transport _ _ true _) =>
      .error (.requiresFailed line "CONTRACT_DOUBLE_FREEZE" ("requires !" ++ toString (trVar) ++ ".frozen before FreezeTransport"))
    | _ => .error (.requiresFailed line "EXPECTED_TRANSPORT" ("requires " ++ toString (trVar) ++ " : Transport"))
  | .runPullback out mVar trVar logDet =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else
      match env.lookup? mVar, env.lookup? trVar with
      | some (.measure rName rDim lDim elim _ norm _ _), some (.transport trMeasure _ frozen _) =>
        if trMeasure != mVar then
          .error (.requiresFailed line "TRANSPORT_MEASURE_MISMATCH" ("requires " ++ toString (trVar) ++ ".measure == " ++ toString (mVar)))
        else if !frozen then
          .error (.requiresFailed line "DRIFT_A_UNFROZEN_TRANSPORT" ("requires " ++ toString (trVar) ++ ".frozen == true"))
        else if !logDet then
          .error (.requiresFailed line "DRIFT_A_MISSING_LOG_DET" "requires log_det == true")
        else
          .ok { st with finalEnv := env.insert out (.measure rName rDim lDim elim false norm (some mVar) (some trVar)) }
      | none, _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
      | some (.measure _ _ _ _ _ _ _ _), _ =>
        .error (.requiresFailed line "EXPECTED_TRANSPORT" ("requires " ++ toString (trVar) ++ " : Transport"))
      | _, _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .runSample out mVar nChains kernel elideLp stateDepGuard =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else if arenaSize == 0 then
      .error (.requiresFailed line "CONTRACT_ZERO_ARENA_FOR_SAMPLE" "requires arena_size > 0 before RunSample")
    else if nChains == 0 then
      .error (.requiresFailed line "ZERO_CHAINS" "requires n_chains >= 1")
    else if elideLp && kernel != .hmc then
      .error (.requiresFailed line "TRACE_ELIDE_LP_REQUIRES_HMC" ("requires !elide_interior_lp || kernel == Hmc (got " ++ toString (kernel.toWire) ++ ")"))
    else if stateDepGuard then
      .error (.requiresFailed line "TRACE_STATE_DEPENDENT_GUARD" "requires !state_dependent_guard (SoaReversibility)")
    else
      match env.lookup? mVar with
      | some (.measure rName rDim _ elim isBase _ _ _) =>
        .ok { st with finalEnv := env.insert out (.draws mVar rName rDim nChains kernel elim isBase) }
      | _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .runPushForward out dVar trVar =>
    if out.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !out.isEmpty")
    else if env.lookup? out != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (out) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else
      match env.lookup? dVar with
      | some (.draws mVar rName rDim nChains kernel elim _) =>
        match env.lookup? mVar with
        | some (.measure _ _ _ _ _ _ (some parentVar) (some pbTr)) =>
          if pbTr != trVar then
            .error (.requiresFailed line "PUSHFORWARD_TRANSPORT_MISMATCH" ("requires " ++ toString (trVar) ++ " == pullback.transport (" ++ toString (pbTr) ++ ")"))
          else
            let parentBase := match env.lookup? parentVar with
              | some (.measure _ _ _ _ isBase _ _ _) => isBase
              | _ => false
            .ok { st with finalEnv := env.insert out (.draws parentVar rName rDim nChains kernel elim parentBase) }
        | _ => .error (.requiresFailed line "PUSHFORWARD_REQUIRES_PULLBACK" ("requires law(" ++ toString (dVar) ++ ") == Pullback(_, " ++ toString (trVar) ++ ")"))
      | _ => .error (.requiresFailed line "EXPECTED_DRAWS" ("requires " ++ toString (dVar) ++ " : Draws"))
  | .runBridgeLogZ mVar dVar reqNorm =>
    match env.lookup? mVar, env.lookup? dVar with
    | some (.measure rName rDim _ _ _ mNorm _ _), some (.draws lawVar _ _ _ _ _ _) =>
      if lawVar != mVar then
        .error (.requiresFailed line "DRIFT_C_LAW_MISMATCH" ("requires law(" ++ toString (dVar) ++ ") == " ++ toString (mVar) ++ " (got " ++ toString (lawVar) ++ ")"))
      else if reqNorm == .exactNorm && mNorm != .exactNorm then
        .error (.requiresFailed line "NORM_PROVENANCE_NOT_EXACT" ("requires " ++ toString (mVar) ++ ".norm == ExactNorm for ExactNorm BridgeLogZ"))
      else
        .ok { st with bridgeTargets := st.bridgeTargets ++ [(rName, rDim, reqNorm)] }
    | some (.measure _ _ _ _ _ _ _ _), _ =>
      .error (.requiresFailed line "EXPECTED_DRAWS" ("requires " ++ toString (dVar) ++ " : Draws"))
    | _, _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .runBasinEvidence mVar dVar mode fitScheme =>
    match env.lookup? mVar, env.lookup? dVar with
    | some (.measure rName rDim _ elim _ _ _ _), some (.draws lawVar _ _ nChains _ _ _) =>
      if lawVar != mVar then
        .error (.requiresFailed line "DRIFT_C_LAW_MISMATCH" ("requires law(" ++ toString (dVar) ++ ") == " ++ toString (mVar) ++ " (got " ++ toString (lawVar) ++ ")"))
      else if elim then
        .error (.requiresFailed line "DRIFT_D_BASIN_AFTER_ELIMINATE" ("requires !" ++ toString (mVar) ++ ".eliminated"))
      else if mode == .bulkEss then
        .error (.requiresFailed line "DRIFT_B_OUTSIDE_PROVED_COVERAGE" "requires mode ∈ {One, IndepChains}")
      else if mode == .guardedIndepChains then
        .error (.requiresFailed line "RESEARCH_ONLY_BASIN_MODE" "GuardedIndepChains is parked in research; production requires One or IndepChains")
      else if fitScheme != .pilotFrozen then
        .error (.requiresFailed line "DRIFT_E_SAME_CHAIN_HALF_SPLIT" "requires fit_scheme == PilotFrozen")
      else
        .ok { st with basinChecks := st.basinChecks ++ [(rName, rDim, nChains, mode, fitScheme)] }
    | some (.measure _ _ _ _ _ _ _ _), _ =>
      .error (.requiresFailed line "EXPECTED_DRAWS" ("requires " ++ toString (dVar) ++ " : Draws"))
    | _, _ => .error (.requiresFailed line "EXPECTED_MEASURE" ("requires " ++ toString (mVar) ++ " : Measure"))
  | .allocSlice name offset len =>
    if name.isEmpty then
      .error (.requiresFailed line "CONTRACT_EMPTY_VAR" "requires !slice.name.isEmpty")
    else if env.lookup? name != none then
      .error (.requiresFailed line "CONTRACT_REBIND_FORBIDDEN" ("requires " ++ toString (name) ++ " is fresh (SSA binding; only FreezeTransport/FreeSlice mutate state)"))
    else if len == 0 then
      .error (.requiresFailed line "CONTRACT_ZERO_SLICE" "requires slice.len > 0")
    else if offset + len > arenaSize then
      .error (.requiresFailed line "CONTRACT_ARENA_OOB" ("requires offset + len <= arena_size (" ++ toString (arenaSize) ++ ")"))
    else if !disjointFromLiveSlices env { name, offset, len } then
      .error (.requiresFailed line "CONTRACT_OVERLAPPING_LIVE_ALLOC" ("requires slice " ++ toString (name) ++ " [" ++ toString (offset) ++ ", " ++ toString (offset + len) ++ ") disjoint from all live arena slices"))
    else
      .ok { st with finalEnv := env.insert name (.slice offset len true false) }
  | .kernelWrite reads writes =>
    let rLive? := reads.toList.mapM (lookupLiveSlice? env)
    let rInit? := reads.toList.mapM (lookupInitLiveSlice? env)
    let wBufs? := writes.toList.mapM (lookupLiveSlice? env)
    match rLive?, wBufs? with
    | some _, some wBufs =>
      match rInit? with
      | none =>
        .error (.requiresFailed line "CONTRACT_UNINITIALIZED_READ" "requires all read slices have been initialized by a prior KernelWrite")
      | some rBufs =>
        if wBufs.isEmpty then
          .error (.requiresFailed line "CONTRACT_EMPTY_WRITES" "requires !writes.isEmpty")
        else if !(allPairwiseDisjoint wBufs && wBufs.all fun w => rBufs.all fun r => slicesDisjoint w r) then
          .error (.requiresFailed line "TRACE_ARENA_WRITE_CONFLICT" "requires pairwise disjoint writes and writes ∩ reads = ∅")
        else
          .ok { st with
            finalEnv := markSlicesInitialized env writes.toList,
            arenaWritesVerified := st.arenaWritesVerified + 1 }
    | _, _ =>
      .error (.requiresFailed line "CONTRACT_DEAD_OR_MISSING_SLICE" "requires all read/write slices are currently live in arena")
  | .freeSlice name =>
    match env.lookup? name with
    | some (.slice offset len true init) =>
      .ok { st with finalEnv := env.insert name (.slice offset len false init) }
    | _ => .error (.requiresFailed line "CONTRACT_DOUBLE_FREE" ("requires " ++ toString (name) ++ " is a live arena slice"))

/-- Recursive prefix verifier for clean induction in `checkContract_sound`. -/
def checkStmtsPrefix (arenaSize : Nat) (stmts : Array ContractStmt) :
    Nat → Except ContractErr ContractSummary
  | 0 => .ok { finalEnv := [], bridgeTargets := [], basinChecks := [], arenaWritesVerified := 0 }
  | k + 1 => do
    let st ← checkStmtsPrefix arenaSize stmts k
    match stmts[k]? with
    | none => .ok st
    | some stmt => checkStmt arenaSize k st stmt

/-- Top-level imperative contract checker. -/
def checkContract (prog : ContractProgram) : Except ContractErr ContractSummary := do
  if prog.schema != expectedContractSchema then
    throw (.badSchema prog.schema)
  if prog.stmts.isEmpty then
    throw (.requiresFailed 0 "CONTRACT_EMPTY_PROGRAM" "requires !stmts.isEmpty")
  checkStmtsPrefix prog.arenaSize prog.stmts prog.stmts.size

/-! ## Soundness (`SummarySound`, `kernelWrite_disjoint_sound`, `checkContract_sound`) -/

/-- Structural invariant on every verified `ContractSummary`:
1. Every live or freed slice in `finalEnv` has `0 < len` and `offset + len ≤ arenaSize`.
2. Any two distinct LIVE slices in `finalEnv` are strictly disjoint (`slicesDisjoint = true`).
3. Every pullback measure recorded in `finalEnv` points to a transport bound in `finalEnv`
   that is frozen (`frozen = true`).
4. Every recorded `RunBasinEvidence` check has `0 < nChains`, production-certified
   `mode ∈ {.one, .indepChains}`, and `fitScheme = .pilotFrozen`. -/
def SummarySound (arenaSize : Nat) (st : ContractSummary) : Prop :=
  (∀ name offset len alive init,
    st.finalEnv.lookup? name = some (.slice offset len alive init) →
    0 < len ∧ offset + len ≤ arenaSize) ∧
  (∀ n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂,
    n₁ ≠ n₂ →
    st.finalEnv.lookup? n₁ = some (.slice o₁ l₁ true i₁) →
    st.finalEnv.lookup? n₂ = some (.slice o₂ l₂ true i₂) →
    slicesDisjoint { name := n₁, offset := o₁, len := l₁ }
      { name := n₂, offset := o₂, len := l₂ } = true) ∧
  (∀ mName rName rDim lDim elim isBase norm par trVar,
    st.finalEnv.lookup? mName = some (.measure rName rDim lDim elim isBase norm par (some trVar)) →
    ∃ tMeas tFam tDim, st.finalEnv.lookup? trVar = some (.transport tMeas tFam true tDim)) ∧
  (∀ entry ∈ st.basinChecks,
    let (_, _, nChains, mode, fitScheme) := entry
    0 < nChains ∧
    (mode = .one ∨ mode = .indepChains) ∧
    fitScheme = .pilotFrozen)

private theorem lookup_insert_self (env : GhostEnv) (name : String) (b : GhostBinding) :
    (env.insert name b).lookup? name = some b := by
  simp [GhostEnv.insert, GhostEnv.lookup?]

private theorem lookup_insert_ne (env : GhostEnv) {name k : String} (hne : k ≠ name)
    (b : GhostBinding) :
    (env.insert name b).lookup? k = env.lookup? k := by
  unfold GhostEnv.insert GhostEnv.lookup?
  have h1 : (name == k) = false := beq_false_of_ne hne.symm
  simp only [List.find?_cons, h1]
  congr 1
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    by_cases hhd : hd.1 == name
    · have hne2 : (hd.1 == k) = false := by
        have heq : hd.1 = name := beq_iff_eq.mp hhd
        rw [heq]; exact h1
      have hbf : (hd.1 != name) = false := by simp [bne, hhd]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne2]
      exact ih
    · have hbn : (hd.1 != name) = true := by simp [bne, hhd]
      simp only [hbn, ↓reduceIte, List.find?_cons]
      by_cases hk : hd.1 == k
      · simp [hk]
      · simp [hk, ih]

private theorem slicesDisjoint_symm (a b : ArenaBuffer) :
    slicesDisjoint a b = slicesDisjoint b a := by
  unfold slicesDisjoint
  exact Bool.or_comm _ _

private theorem lookup_some_mem {env : GhostEnv} {k : String} {b : GhostBinding}
    (hlk : env.lookup? k = some b) : (k, b) ∈ env := by
  unfold GhostEnv.lookup? at hlk
  cases hfind : env.find? (fun p => p.1 == k) with
  | none => simp [hfind] at hlk
  | some p =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hlk
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = k := by
      have h := List.find?_some hfind
      simpa using h
    have hpeq : p = (k, b) := Prod.ext hp1 hlk
    rwa [← hpeq]

private theorem slices_preserved_of_non_slice {arenaSize : Nat} {env : GhostEnv}
    (hprev : ∀ n o l a i, env.lookup? n = some (.slice o l a i) → 0 < l ∧ o + l ≤ arenaSize)
    (var : String) (b : GhostBinding) (hns : ∀ o l a i, b ≠ .slice o l a i) :
    ∀ n o l a i, (env.insert var b).lookup? n = some (.slice o l a i) → 0 < l ∧ o + l ≤ arenaSize := by
  intro n o l a i hlk
  by_cases hEq : n = var
  · subst hEq; rw [lookup_insert_self] at hlk; exact (hns o l a i (Option.some.inj hlk)).elim
  · rw [lookup_insert_ne env hEq] at hlk; exact hprev n o l a i hlk

private theorem liveDisjoint_preserved_of_non_slice {env : GhostEnv}
    (hprev : ∀ n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂, n₁ ≠ n₂ →
      env.lookup? n₁ = some (.slice o₁ l₁ true i₁) →
      env.lookup? n₂ = some (.slice o₂ l₂ true i₂) →
      slicesDisjoint ⟨n₁, o₁, l₁⟩ ⟨n₂, o₂, l₂⟩ = true)
    (var : String) (b : GhostBinding) (hns : ∀ o l i, b ≠ .slice o l true i) :
    ∀ n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂, n₁ ≠ n₂ →
      (env.insert var b).lookup? n₁ = some (.slice o₁ l₁ true i₁) →
      (env.insert var b).lookup? n₂ = some (.slice o₂ l₂ true i₂) →
      slicesDisjoint ⟨n₁, o₁, l₁⟩ ⟨n₂, o₂, l₂⟩ = true := by
  intro n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂ hne h1 h2
  have h1ne : n₁ ≠ var := fun heq => by
    subst heq; rw [lookup_insert_self] at h1; exact hns o₁ l₁ i₁ (Option.some.inj h1)
  have h2ne : n₂ ≠ var := fun heq => by
    subst heq; rw [lookup_insert_self] at h2; exact hns o₂ l₂ i₂ (Option.some.inj h2)
  rw [lookup_insert_ne env h1ne] at h1
  rw [lookup_insert_ne env h2ne] at h2
  exact hprev n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂ hne h1 h2

private theorem pullbacksFrozen_preserved_of_fresh {env : GhostEnv}
    (hprev : ∀ mName rName rDim lDim elim isBase norm par trVar,
      env.lookup? mName = some (.measure rName rDim lDim elim isBase norm par (some trVar)) →
      ∃ tMeas tFam tDim, env.lookup? trVar = some (.transport tMeas tFam true tDim))
    (var : String) (hfresh : env.lookup? var = none) (b : GhostBinding)
    (hnew : ∀ rName rDim lDim elim isBase norm par trVar,
      b = .measure rName rDim lDim elim isBase norm par (some trVar) →
      ∃ tMeas tFam tDim, (env.insert var b).lookup? trVar = some (.transport tMeas tFam true tDim)) :
    ∀ mName rName rDim lDim elim isBase norm par trVar,
      (env.insert var b).lookup? mName = some (.measure rName rDim lDim elim isBase norm par (some trVar)) →
      ∃ tMeas tFam tDim, (env.insert var b).lookup? trVar = some (.transport tMeas tFam true tDim) := by
  intro mName rName rDim lDim elim isBase norm par trVar hlk
  by_cases hEq : mName = var
  · subst hEq
    rw [lookup_insert_self] at hlk
    exact hnew rName rDim lDim elim isBase norm par trVar (Option.some.inj hlk)
  · rw [lookup_insert_ne env hEq] at hlk
    obtain ⟨tMeas, tFam, tDim, htr⟩ := hprev mName rName rDim lDim elim isBase norm par trVar hlk
    have htrNe : trVar ≠ var := fun heq => by
      subst heq; rw [hfresh] at htr; cases htr
    exact ⟨tMeas, tFam, tDim, by rw [lookup_insert_ne env htrNe]; exact htr⟩

private theorem pullbacksFrozen_preserved_of_non_transport_update {env : GhostEnv}
    (hprev : ∀ mName rName rDim lDim elim isBase norm par trVar,
      env.lookup? mName = some (.measure rName rDim lDim elim isBase norm par (some trVar)) →
      ∃ tMeas tFam tDim, env.lookup? trVar = some (.transport tMeas tFam true tDim))
    (var : String) (b : GhostBinding)
    (hnotTr : ∀ tM tF tD, env.lookup? var ≠ some (.transport tM tF true tD))
    (hnotMeas : ∀ rN rD lD el ib nm par trV, b ≠ .measure rN rD lD el ib nm par (some trV)) :
    ∀ mName rName rDim lDim elim isBase norm par trVar,
      (env.insert var b).lookup? mName = some (.measure rName rDim lDim elim isBase norm par (some trVar)) →
      ∃ tMeas tFam tDim, (env.insert var b).lookup? trVar = some (.transport tMeas tFam true tDim) := by
  intro mName rName rDim lDim elim isBase norm par trVar hlk
  by_cases hEq : mName = var
  · subst hEq
    rw [lookup_insert_self] at hlk
    exact (hnotMeas rName rDim lDim elim isBase norm par trVar (Option.some.inj hlk)).elim
  · rw [lookup_insert_ne env hEq] at hlk
    obtain ⟨tMeas, tFam, tDim, htr⟩ := hprev mName rName rDim lDim elim isBase norm par trVar hlk
    have htrNe : trVar ≠ var := fun heq => by subst heq; exact hnotTr tMeas tFam tDim htr
    exact ⟨tMeas, tFam, tDim, by rw [lookup_insert_ne env htrNe]; exact htr⟩

private theorem markSlicesInitialized_lookup (env : GhostEnv) (ws : List String) (k : String) :
    (∀ o l a i, (markSlicesInitialized env ws).lookup? k = some (.slice o l a i) →
      ∃ i₀, env.lookup? k = some (.slice o l a i₀)) ∧
    (∀ r rd ld el ib nm par tr, (markSlicesInitialized env ws).lookup? k =
      some (.measure r rd ld el ib nm par tr) ↔ env.lookup? k = some (.measure r rd ld el ib nm par tr)) ∧
    (∀ m f fr d, (markSlicesInitialized env ws).lookup? k =
      some (.transport m f fr d) ↔ env.lookup? k = some (.transport m f fr d)) ∧
    (∀ m r rd nc kr el ib, (markSlicesInitialized env ws).lookup? k =
      some (.draws m r rd nc kr el ib) ↔ env.lookup? k = some (.draws m r rd nc kr el ib)) := by
  induction ws generalizing env with
  | nil =>
    exact ⟨fun o l a i h => ⟨i, h⟩, fun _ _ _ _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | cons w ws ih =>
    simp only [markSlicesInitialized]
    cases hw : env.lookup? w with
    | none => exact ih env
    | some b =>
      cases b with
      | slice o0 l0 a0 i0 =>
        cases a0 with
        | false => exact ih env
        | true =>
          obtain ⟨h1, h2, h3, h4⟩ := ih (env.insert w (.slice o0 l0 true true))
          refine ⟨fun o l a i hlk => ?_, fun r rd ld el ib nm par tr => ?_,
            fun m f fr d => ?_, fun m r rd nc kr el ib => ?_⟩
          · obtain ⟨i1, hi1⟩ := h1 o l a i hlk
            by_cases hkw : k = w
            · subst hkw
              rw [lookup_insert_self] at hi1
              cases Option.some.inj hi1
              exact ⟨i0, hw⟩
            · rw [lookup_insert_ne env hkw] at hi1
              exact ⟨i1, hi1⟩
          · rw [h2]
            by_cases hkw : k = w
            · subst hkw; simp [lookup_insert_self, hw]
            · rw [lookup_insert_ne env hkw]
          · rw [h3]
            by_cases hkw : k = w
            · subst hkw; simp [lookup_insert_self, hw]
            · rw [lookup_insert_ne env hkw]
          · rw [h4]
            by_cases hkw : k = w
            · subst hkw; simp [lookup_insert_self, hw]
            · rw [lookup_insert_ne env hkw]
      | measure _ _ _ _ _ _ _ _ | transport _ _ _ _ | draws _ _ _ _ _ _ _ =>
        exact ih env

/-- For every `KernelWrite` step accepted by `checkStmt`, every written slice is strictly
disjoint from every live initialized read slice and leaves every live read slice invariant
under `writeSlice` (`arena_disjoint_write_sound`). -/
theorem kernelWrite_disjoint_sound {arenaSize line : Nat} {st st' : ContractSummary}
    {reads writes : Array String}
    (hchk : checkStmt arenaSize line st (.kernelWrite reads writes) = .ok st')
    {wName rName : String} {wBuf rBuf : ArenaBuffer} {wInit : Bool}
    (hwMem : wName ∈ writes.toList) (hrMem : rName ∈ reads.toList)
    (hwLk : st.finalEnv.lookup? wName = some (.slice wBuf.offset wBuf.len true wInit))
    (hrLk : st.finalEnv.lookup? rName = some (.slice rBuf.offset rBuf.len true true))
    (hwNameEq : wBuf.name = wName) (hrNameEq : rBuf.name = rName) :
    slicesDisjoint wBuf rBuf = true ∧
    ∀ {α : Type} (mem : Nat → α) (vals : Fin wBuf.len → α),
      readSlice (writeSlice mem wBuf vals) rBuf = readSlice mem rBuf := by
  simp only [checkStmt] at hchk
  cases hrL : reads.toList.mapM (lookupLiveSlice? st.finalEnv) with
  | none => simp [hrL] at hchk
  | some rLive =>
    cases hwM : writes.toList.mapM (lookupLiveSlice? st.finalEnv) with
    | none => simp [hrL, hwM] at hchk
    | some wBufs =>
      simp only [hrL, hwM] at hchk
      cases hrI : reads.toList.mapM (lookupInitLiveSlice? st.finalEnv) with
      | none => simp [hrI] at hchk
      | some rBufs =>
        simp only [hrI] at hchk
        split at hchk
        · cases hchk
        · split at hchk
          · cases hchk
          · rename_i hdisj
            have hboth : allPairwiseDisjoint wBufs = true ∧
                (wBufs.all fun w => rBufs.all fun r => slicesDisjoint w r) = true := by
              simpa [Bool.and_eq_true] using hdisj
            have hmap_live : ∀ {l : List String} {bs : List ArenaBuffer} {s : String} {b : ArenaBuffer} {bi : Bool},
                l.mapM (lookupLiveSlice? st.finalEnv) = some bs →
                s ∈ l →
                st.finalEnv.lookup? s = some (.slice b.offset b.len true bi) →
                b.name = s → b ∈ bs := by
              intro l bs s b bi hm hs hlk hnm
              induction l generalizing bs with
              | nil => cases hs
              | cons x xs ih =>
                simp only [List.mapM_cons, bind, Option.bind] at hm
                cases hx : lookupLiveSlice? st.finalEnv x with
                | none => simp [hx] at hm
                | some bx =>
                  simp only [hx] at hm
                  cases hxs : xs.mapM (lookupLiveSlice? st.finalEnv) with
                  | none => simp [hxs] at hm
                  | some bxs =>
                    simp only [hxs, pure, Option.some.injEq] at hm
                    subst hm
                    rcases List.mem_cons.mp hs with rfl | hmem
                    · unfold lookupLiveSlice? at hx
                      rw [hlk] at hx
                      simp only [Option.some.injEq] at hx
                      have hbeq : b = bx := by
                        cases b; cases bx; simp only [ArenaBuffer.mk.injEq] at hx ⊢
                        dsimp only at hnm
                        exact ⟨by rw [hnm, hx.1], hx.2.1, hx.2.2⟩
                      rw [hbeq]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem bx (ih hxs hmem)
            have hmap_init : ∀ {l : List String} {bs : List ArenaBuffer} {s : String} {b : ArenaBuffer},
                l.mapM (lookupInitLiveSlice? st.finalEnv) = some bs →
                s ∈ l →
                st.finalEnv.lookup? s = some (.slice b.offset b.len true true) →
                b.name = s → b ∈ bs := by
              intro l bs s b hm hs hlk hnm
              induction l generalizing bs with
              | nil => cases hs
              | cons x xs ih =>
                simp only [List.mapM_cons, bind, Option.bind] at hm
                cases hx : lookupInitLiveSlice? st.finalEnv x with
                | none => simp [hx] at hm
                | some bx =>
                  simp only [hx] at hm
                  cases hxs : xs.mapM (lookupInitLiveSlice? st.finalEnv) with
                  | none => simp [hxs] at hm
                  | some bxs =>
                    simp only [hxs, pure, Option.some.injEq] at hm
                    subst hm
                    rcases List.mem_cons.mp hs with rfl | hmem
                    · unfold lookupInitLiveSlice? at hx
                      rw [hlk] at hx
                      simp only [Option.some.injEq] at hx
                      have hbeq : b = bx := by
                        cases b; cases bx; simp only [ArenaBuffer.mk.injEq] at hx ⊢
                        dsimp only at hnm
                        exact ⟨by rw [hnm, hx.1], hx.2.1, hx.2.2⟩
                      rw [hbeq]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem bx (ih hxs hmem)
            have hwIn : wBuf ∈ wBufs := hmap_live hwM hwMem hwLk hwNameEq
            have hrIn : rBuf ∈ rBufs := hmap_init hrI hrMem hrLk hrNameEq
            have hdisjWR : slicesDisjoint wBuf rBuf = true :=
              List.all_eq_true.mp (List.all_eq_true.mp hboth.2 wBuf hwIn) rBuf hrIn
            exact ⟨hdisjWR, fun mem vals => arena_disjoint_write_sound mem wBuf rBuf vals hdisjWR⟩

private def DrawsChainsPos (env : GhostEnv) : Prop :=
  ∀ name mVar rName rDim nChains k elim isBase,
    env.lookup? name = some (.draws mVar rName rDim nChains k elim isBase) → 0 < nChains

private theorem drawsChainsPos_of_non_draws {env : GhostEnv} (hprev : DrawsChainsPos env)
    (var : String) (b : GhostBinding)
    (hnd : ∀ m r rd nc k e ib, b ≠ .draws m r rd nc k e ib) :
    DrawsChainsPos (env.insert var b) := by
  intro name mVar rName rDim nChains k elim isBase hlk
  by_cases hEq : name = var
  · subst hEq; rw [lookup_insert_self] at hlk; exact (hnd _ _ _ _ _ _ _ (Option.some.inj hlk)).elim
  · rw [lookup_insert_ne env hEq] at hlk; exact hprev name mVar rName rDim nChains k elim isBase hlk

private theorem fresh_of_bne_none {env : GhostEnv} {v : String}
    (h : ¬ ((env.lookup? v != none) = true)) : env.lookup? v = none := by
  cases hlk : env.lookup? v with
  | none => rfl
  | some b => simp [hlk] at h

private theorem checkStmt_sound {arenaSize line : Nat} {st st' : ContractSummary}
    {stmt : ContractStmt}
    (hprev : SummarySound arenaSize st ∧ DrawsChainsPos st.finalEnv)
    (hchk : checkStmt arenaSize line st stmt = .ok st') :
    SummarySound arenaSize st' ∧ DrawsChainsPos st'.finalEnv := by
  obtain ⟨⟨hslices, hdisjLive, hpbFrozen, hbasins⟩, hdraws⟩ := hprev
  cases stmt with
  | declareTarget out name dim norm =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    cases hchk
    have hfresh := fresh_of_bne_none hreb
    exact ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
      liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
      pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
      hbasins⟩,
      drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
  | runEliminate out mVar keptDim pass varSupports supportDeps =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    have hfresh := fresh_of_bne_none hreb
    cases hlk : st.finalEnv.lookup? mVar with
    | none => simp [hlk] at hchk
    | some b =>
      rw [hlk] at hchk
      cases b with
      | measure rName rDim lDim elim isBase norm par tr =>
        simp only at hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        split at hchk; · cases hchk
        cases hchk
        exact ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
          liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
          pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
          hbasins⟩,
          drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
      | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | fitTransport out mVar family =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    have hfresh := fresh_of_bne_none hreb
    cases hlk : st.finalEnv.lookup? mVar with
    | none => simp [hlk] at hchk
    | some b =>
      rw [hlk] at hchk
      cases b with
      | measure _ _ _ _ _ _ _ _ =>
        cases hchk
        exact ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
          liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
          pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
          hbasins⟩,
          drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
      | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | freezeTransport trVar =>
    simp only [checkStmt] at hchk
    cases hlk : st.finalEnv.lookup? trVar with
    | none => simp [hlk] at hchk
    | some b =>
      rw [hlk] at hchk
      cases b with
      | transport mVar fam fr dim =>
        cases fr with
        | false =>
          cases hchk
          exact ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
            liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
            pullbacksFrozen_preserved_of_non_transport_update hpbFrozen trVar _
              (fun _ _ _ h => by rw [hlk] at h; cases h)
              (fun _ _ _ _ _ _ _ _ h => by cases h),
            hbasins⟩,
            drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
        | true => simp at hchk
      | measure _ _ _ _ _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | runPullback out mVar trVar logDet =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    have hfresh := fresh_of_bne_none hreb
    cases hlkM : st.finalEnv.lookup? mVar with
    | none => simp [hlkM] at hchk
    | some bm =>
      cases hlkT : st.finalEnv.lookup? trVar with
      | none => rw [hlkM, hlkT] at hchk; cases bm <;> simp at hchk
      | some bt =>
        rw [hlkM, hlkT] at hchk
        cases bm with
        | measure rName rDim lDim elim isBase norm par tr =>
          cases bt with
          | transport tm tf fr td =>
            simp only at hchk
            split at hchk; · cases hchk
            split at hchk; · cases hchk
            rename_i hfr
            split at hchk; · cases hchk
            cases hchk
            have hfrTrue : fr = true := by simpa using hfr
            have htrNeOut : trVar ≠ out := fun heq => by
              subst heq; rw [hfresh] at hlkT; cases hlkT
            refine ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
              liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
              pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ trV h => ?_),
              hbasins⟩,
              drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
            cases h
            exact ⟨tm, tf, td, by rw [lookup_insert_ne _ htrNeOut, hlkT, hfrTrue]⟩
          | measure _ _ _ _ _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
        | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | runSample out mVar nChains kernel elideLp stateDepGuard =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i h2
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    have hfresh := fresh_of_bne_none hreb
    have hncPos : 0 < nChains := by simp only [beq_iff_eq] at h2; omega
    cases hlk : st.finalEnv.lookup? mVar with
    | none => simp [hlk] at hchk
    | some b =>
      rw [hlk] at hchk
      cases b with
      | measure rName rDim lDim elim isBase norm par tr =>
        cases hchk
        refine ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
          liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
          pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
          hbasins⟩, ?_⟩
        intro name mV rN rD nc k e ib hlk'
        by_cases hEq : name = out
        · subst hEq; rw [lookup_insert_self] at hlk'; cases Option.some.inj hlk'; exact hncPos
        · rw [lookup_insert_ne _ hEq] at hlk'; exact hdraws name mV rN rD nc k e ib hlk'
      | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | runPushForward out dVar trVar =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    have hfresh := fresh_of_bne_none hreb
    cases hlkD : st.finalEnv.lookup? dVar with
    | none => simp [hlkD] at hchk
    | some bd =>
      rw [hlkD] at hchk
      cases bd with
      | draws mVar rName rDim nChains kernel elim isBase =>
        have hncPos := hdraws dVar mVar rName rDim nChains kernel elim isBase hlkD
        simp only at hchk
        cases hlkM : st.finalEnv.lookup? mVar with
        | none => simp [hlkM] at hchk
        | some bm =>
          rw [hlkM] at hchk
          cases bm with
          | measure _ _ _ _ _ _ par pbTr =>
            cases par with
            | none => simp at hchk
            | some parentVar =>
              cases pbTr with
              | none => simp at hchk
              | some pbTr =>
                simp only at hchk
                split at hchk; · cases hchk
                cases hchk
                refine ⟨⟨slices_preserved_of_non_slice hslices _ _ (fun _ _ _ _ h => by cases h),
                  liveDisjoint_preserved_of_non_slice hdisjLive _ _ (fun _ _ _ h => by cases h),
                  pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
                  hbasins⟩, ?_⟩
                intro name mV rN rD nc k e ib hlk'
                by_cases hEq : name = out
                · subst hEq; rw [lookup_insert_self] at hlk'; cases Option.some.inj hlk'; exact hncPos
                · rw [lookup_insert_ne _ hEq] at hlk'; exact hdraws name mV rN rD nc k e ib hlk'
          | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
      | measure _ _ _ _ _ _ _ _ | transport _ _ _ _ | slice _ _ _ _ => simp at hchk
  | runBridgeLogZ mVar dVar reqNorm =>
    simp only [checkStmt] at hchk
    cases hlkM : st.finalEnv.lookup? mVar with
    | none => simp [hlkM] at hchk
    | some bm =>
      cases hlkD : st.finalEnv.lookup? dVar with
      | none => rw [hlkM, hlkD] at hchk; cases bm <;> simp at hchk
      | some bd =>
        rw [hlkM, hlkD] at hchk
        cases bm with
        | measure _ _ _ _ _ _ _ _ =>
          cases bd with
          | draws _ _ _ _ _ _ _ =>
            simp only at hchk
            split at hchk; · cases hchk
            split at hchk; · cases hchk
            cases hchk
            exact ⟨⟨hslices, hdisjLive, hpbFrozen, hbasins⟩, hdraws⟩
          | measure _ _ _ _ _ _ _ _ | transport _ _ _ _ | slice _ _ _ _ => simp at hchk
        | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | runBasinEvidence mVar dVar mode fitScheme =>
    simp only [checkStmt] at hchk
    cases hlkM : st.finalEnv.lookup? mVar with
    | none => simp [hlkM] at hchk
    | some bm =>
      cases hlkD : st.finalEnv.lookup? dVar with
      | none => rw [hlkM, hlkD] at hchk; cases bm <;> simp at hchk
      | some bd =>
        rw [hlkM, hlkD] at hchk
        cases bm with
        | measure rName rDim lDim elim isBase norm par tr =>
          cases bd with
          | draws dm dr dd nChains dk de db =>
            simp only at hchk
            split at hchk; · cases hchk
            split at hchk; · cases hchk
            split at hchk; · cases hchk
            rename_i hbulk
            split at hchk; · cases hchk
            rename_i hguard
            split at hchk; · cases hchk
            rename_i hfit
            cases hchk
            have hncPos := hdraws dVar dm dr dd nChains dk de db hlkD
            have hmodeOk : mode = .one ∨ mode = .indepChains := by
              cases mode
              · exact Or.inl rfl
              · exact Or.inr rfl
              · simp at hguard
              · simp at hbulk
            have hfitOk : fitScheme = .pilotFrozen := by simpa [bne_iff_ne] using hfit
            refine ⟨⟨hslices, hdisjLive, hpbFrozen, fun entry hmem => ?_⟩, hdraws⟩
            rcases List.mem_append.mp hmem with hOld | hNew
            · exact hbasins entry hOld
            · simp only [List.mem_singleton] at hNew
              subst hNew
              exact ⟨hncPos, hmodeOk, hfitOk⟩
          | measure _ _ _ _ _ _ _ _ | transport _ _ _ _ | slice _ _ _ _ => simp at hchk
        | transport _ _ _ _ | draws _ _ _ _ _ _ _ | slice _ _ _ _ => simp at hchk
  | allocSlice name offset len =>
    simp only [checkStmt] at hchk
    split at hchk; · cases hchk
    split at hchk; · cases hchk
    rename_i hreb
    split at hchk; · cases hchk
    rename_i h2
    split at hchk; · cases hchk
    rename_i h3
    split at hchk; · cases hchk
    rename_i hdisj
    cases hchk
    have hfresh := fresh_of_bne_none hreb
    have hlenPos : 0 < len := by simp only [beq_iff_eq] at h2; omega
    have hleArena : offset + len ≤ arenaSize := by omega
    have hdisjAll : disjointFromLiveSlices st.finalEnv { name, offset, len } = true := by
      simpa using hdisj
    refine ⟨⟨fun n o l a i hlk => ?_, fun n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂ hne hlk1 hlk2 => ?_,
      pullbacksFrozen_preserved_of_fresh hpbFrozen _ hfresh _ (fun _ _ _ _ _ _ _ _ h => by cases h),
      hbasins⟩,
      drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
    · by_cases hEq : n = name
      · subst hEq; rw [lookup_insert_self] at hlk; cases Option.some.inj hlk; exact ⟨hlenPos, hleArena⟩
      · rw [lookup_insert_ne _ hEq] at hlk; exact hslices n o l a i hlk
    · by_cases h1Eq : n₁ = name
      · subst h1Eq
        rw [lookup_insert_self] at hlk1
        cases Option.some.inj hlk1
        rw [lookup_insert_ne _ hne.symm] at hlk2
        have hmem := lookup_some_mem hlk2
        exact List.all_eq_true.mp hdisjAll (n₂, .slice o₂ l₂ true i₂) hmem
      · by_cases h2Eq : n₂ = name
        · subst h2Eq
          rw [lookup_insert_self] at hlk2
          cases Option.some.inj hlk2
          rw [lookup_insert_ne _ h1Eq] at hlk1
          have hmem := lookup_some_mem hlk1
          have hd := List.all_eq_true.mp hdisjAll (n₁, .slice o₁ l₁ true i₁) hmem
          simpa [slicesDisjoint_symm] using hd
        · rw [lookup_insert_ne _ h1Eq] at hlk1
          rw [lookup_insert_ne _ h2Eq] at hlk2
          exact hdisjLive n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂ hne hlk1 hlk2
  | kernelWrite reads writes =>
    simp only [checkStmt] at hchk
    cases hrL : reads.toList.mapM (lookupLiveSlice? st.finalEnv) with
    | none => simp [hrL] at hchk
    | some rLive =>
      cases hwM : writes.toList.mapM (lookupLiveSlice? st.finalEnv) with
      | none => simp [hrL, hwM] at hchk
      | some wBufs =>
        simp only [hrL, hwM] at hchk
        cases hrI : reads.toList.mapM (lookupInitLiveSlice? st.finalEnv) with
        | none => simp [hrI] at hchk
        | some rBufs =>
          simp only [hrI] at hchk
          split at hchk; · cases hchk
          split at hchk; · cases hchk
          cases hchk
          refine ⟨⟨fun n o l a i hlk => ?_, fun n₁ n₂ o₁ l₁ i₁ o₂ l₂ i₂ hne h1 h2 => ?_,
            fun mName rName rDim lDim elim isBase norm par trVar hlk => ?_, hbasins⟩, ?_⟩
          · obtain ⟨i₀, hi₀⟩ := (markSlicesInitialized_lookup st.finalEnv writes.toList n).1 o l a i hlk
            exact hslices n o l a i₀ hi₀
          · obtain ⟨i₀, hi₀⟩ := (markSlicesInitialized_lookup st.finalEnv writes.toList n₁).1 o₁ l₁ true i₁ h1
            obtain ⟨j₀, hj₀⟩ := (markSlicesInitialized_lookup st.finalEnv writes.toList n₂).1 o₂ l₂ true i₂ h2
            exact hdisjLive n₁ n₂ o₁ l₁ i₀ o₂ l₂ j₀ hne hi₀ hj₀
          · have hlk0 := (markSlicesInitialized_lookup st.finalEnv writes.toList mName).2.1
              rName rDim lDim elim isBase norm par (some trVar) |>.mp hlk
            obtain ⟨tM, tF, tD, htr⟩ := hpbFrozen mName rName rDim lDim elim isBase norm par trVar hlk0
            exact ⟨tM, tF, tD, (markSlicesInitialized_lookup st.finalEnv writes.toList trVar).2.2.1
              tM tF true tD |>.mpr htr⟩
          · intro name mV rN rD nc k e ib hlk
            have hlk0 := (markSlicesInitialized_lookup st.finalEnv writes.toList name).2.2.2
              mV rN rD nc k e ib |>.mp hlk
            exact hdraws name mV rN rD nc k e ib hlk0
  | freeSlice name =>
    simp only [checkStmt] at hchk
    cases hlk : st.finalEnv.lookup? name with
    | none => simp [hlk] at hchk
    | some b =>
      rw [hlk] at hchk
      cases b with
      | slice offset len alive init =>
        cases alive with
        | false => simp at hchk
        | true =>
          cases hchk
          have hbound := hslices name offset len true init hlk
          refine ⟨⟨fun n o l a i hlk' => ?_,
            liveDisjoint_preserved_of_non_slice hdisjLive name _ (fun _ _ _ h => by cases h),
            pullbacksFrozen_preserved_of_non_transport_update hpbFrozen name _
              (fun _ _ _ h => by rw [hlk] at h; cases h)
              (fun _ _ _ _ _ _ _ _ h => by cases h),
            hbasins⟩,
            drawsChainsPos_of_non_draws hdraws _ _ (fun _ _ _ _ _ _ _ h => by cases h)⟩
          by_cases hEq : n = name
          · subst hEq; rw [lookup_insert_self] at hlk'; cases Option.some.inj hlk'; exact hbound
          · rw [lookup_insert_ne _ hEq] at hlk'; exact hslices n o l a i hlk'
      | measure _ _ _ _ _ _ _ _ | transport _ _ _ _ | draws _ _ _ _ _ _ _ => simp at hchk

/-- **Main Soundness Theorem for Tier-2 Imperative Contracts (`checkContract_sound`):**
Every accepted `ContractProgram` maintains slice bounds, pairwise live-slice disjointness,
frozen pullback transports, and production basin-evidence preconditions across its full execution. -/
theorem checkContract_sound {prog : ContractProgram} {summary : ContractSummary}
    (hchk : checkContract prog = .ok summary) :
    SummarySound prog.arenaSize summary := by
  unfold checkContract at hchk
  by_cases hs : (prog.schema != expectedContractSchema) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hchk
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hemp : prog.stmts.isEmpty = true
    · simp [hemp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hchk
    · simp only [Bool.not_eq_true] at hemp
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
      suffices H : ∀ (k : Nat) (st : ContractSummary),
          checkStmtsPrefix prog.arenaSize prog.stmts k = .ok st →
          SummarySound prog.arenaSize st ∧ DrawsChainsPos st.finalEnv from
        (H prog.stmts.size summary hchk).1
      intro k
      induction k with
      | zero =>
        intro st h
        simp [checkStmtsPrefix] at h
        subst h
        exact ⟨⟨fun _ _ _ _ _ hlk => by simp [GhostEnv.lookup?] at hlk,
          fun _ _ _ _ _ _ _ _ _ hlk _ => by simp [GhostEnv.lookup?] at hlk,
          fun _ _ _ _ _ _ _ _ _ hlk => by simp [GhostEnv.lookup?] at hlk,
          fun _ hmem => by cases hmem⟩,
          fun _ _ _ _ _ _ _ _ hlk => by simp [GhostEnv.lookup?] at hlk⟩
      | succ k ih =>
        intro st h
        simp only [checkStmtsPrefix] at h
        cases hpref : checkStmtsPrefix prog.arenaSize prog.stmts k with
        | error e => simp [hpref, bind, Except.bind] at h
        | ok prev =>
          simp only [hpref, bind, Except.bind] at h
          cases hstmt : prog.stmts[k]? with
          | none =>
            simp only [hstmt, Except.ok.injEq] at h
            subst h
            exact ih prev hpref
          | some stmt =>
            simp only [hstmt] at h
            exact checkStmt_sound (ih prev hpref) h

/-! ## Concrete Contract Witnesses (Kernel-Verified) -/

def canonicalContractGood : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 256
  stmts := #[
    .declareTarget "t0" "curved_funnel_64" 64 .exactNorm,
    .fitTransport "tr_gw" "t0" .groupWhitening,
    .freezeTransport "tr_gw",
    .runPullback "m_gw" "t0" "tr_gw" true,
    .fitTransport "tr_qs" "m_gw" .quadraticShear,
    .freezeTransport "tr_qs",
    .runPullback "m_z" "m_gw" "tr_qs" true,
    .allocSlice "q_buf" 0 64,
    .allocSlice "p_buf" 64 64,
    .allocSlice "g_buf" 128 64,
    .kernelWrite #[] #["q_buf", "p_buf"],
    .kernelWrite #["q_buf"] #["g_buf"],
    .kernelWrite #["p_buf", "g_buf"] #["q_buf"],
    .runSample "draws_z" "m_z" 16 .hmc true false,
    .runBridgeLogZ "m_z" "draws_z" .exactNorm,
    .runBasinEvidence "m_z" "draws_z" .one .pilotFrozen,
    .freeSlice "g_buf",
    .freeSlice "p_buf",
    .freeSlice "q_buf"
  ]

def contractMissingFreeze : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 256
  stmts := #[
    .declareTarget "t0" "curved_funnel_64" 64 .exactNorm,
    .fitTransport "tr_gw" "t0" .groupWhitening,
    .runPullback "m_gw" "t0" "tr_gw" true
  ]

def contractOverlappingAlloc : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 256
  stmts := #[
    .allocSlice "q_buf" 0 64,
    .allocSlice "g_buf" 32 64
  ]

def contractUninitRead : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 128
  stmts := #[
    .allocSlice "a" 0 8,
    .allocSlice "c" 8 8,
    .kernelWrite #["a"] #["c"]
  ]

def contractElideLpWalnuts : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 64
  stmts := #[
    .declareTarget "t0" "funnel_16" 16 .exactNorm,
    .runSample "d0" "t0" 4 .adaptiveWalnuts true false
  ]

def contractUseAfterFree : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 128
  stmts := #[
    .allocSlice "q_buf" 0 64,
    .allocSlice "g_buf" 64 64,
    .kernelWrite #[] #["q_buf"],
    .freeSlice "g_buf",
    .kernelWrite #["q_buf"] #["g_buf"]
  ]

def contractNormNotExact : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 64
  stmts := #[
    .declareTarget "t0" "stan_propto" 8 .upToConstant,
    .runSample "d0" "t0" 4 .hmc false false,
    .runBridgeLogZ "t0" "d0" .exactNorm
  ]

def contractResearchOnlyGuarded : ContractProgram where
  schema := expectedContractSchema
  arenaSize := 64
  stmts := #[
    .declareTarget "t0" "funnel_16" 16 .exactNorm,
    .runSample "d0" "t0" 4 .hmc false false,
    .runBasinEvidence "t0" "d0" .guardedIndepChains .pilotFrozen
  ]

theorem contract_full_pipeline_accepted :
    (checkContract canonicalContractGood).isOk = true := by decide

theorem contract_catches_missing_freeze :
    (match checkContract contractMissingFreeze with
     | .error (.requiresFailed 2 "DRIFT_A_UNFROZEN_TRANSPORT" _) => true
     | _ => false) = true := by decide

theorem contract_catches_overlapping_alloc :
    (match checkContract contractOverlappingAlloc with
     | .error (.requiresFailed 1 "CONTRACT_OVERLAPPING_LIVE_ALLOC" _) => true
     | _ => false) = true := by decide

theorem contract_catches_uninit_read :
    (match checkContract contractUninitRead with
     | .error (.requiresFailed 2 "CONTRACT_UNINITIALIZED_READ" _) => true
     | _ => false) = true := by decide

theorem contract_catches_elide_lp_walnuts :
    (match checkContract contractElideLpWalnuts with
     | .error (.requiresFailed 1 "TRACE_ELIDE_LP_REQUIRES_HMC" _) => true
     | _ => false) = true := by decide

theorem contract_catches_use_after_free :
    (match checkContract contractUseAfterFree with
     | .error (.requiresFailed 4 "CONTRACT_DEAD_OR_MISSING_SLICE" _) => true
     | _ => false) = true := by decide

theorem contract_catches_norm_not_exact :
    (match checkContract contractNormNotExact with
     | .error (.requiresFailed 2 "NORM_PROVENANCE_NOT_EXACT" _) => true
     | _ => false) = true := by decide

theorem contract_catches_research_only_guarded :
    (match checkContract contractResearchOnlyGuarded with
     | .error (.requiresFailed 2 "RESEARCH_ONLY_BASIN_MODE" _) => true
     | _ => false) = true := by decide


end NumenomicsPlan.Contract

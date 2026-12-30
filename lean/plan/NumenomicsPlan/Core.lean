
/-!
# `NumenomicsPlan.Core` — Production 8-Op `InferencePlan` (`inference-plan/v3`) & Rewrite Trace (`inference-rewrite-trace/v3`)

Zero Mathlib dependencies so `plan_validator` compiles and links in seconds while
`NumenomicsPlan.InferencePlan` and `NumenomicsPlan.RewriteWitness` prove full measure-theoretic
soundness directly against `checkPlan`, `checkRewrite`, and `checkTrace`.

## Design Calibration
* Catches accidental drift, silent soundness bugs, and spec mismatches at **0 ns runtime cost**
  (offline CI validation over strict JSON with `deny_unknown_fields` parity).
* Carries `ExactNorm` vs `UpToConstant` normalization provenance matching `numenomics-core/src/norm.rs`
  (`#361`), rejecting unnormalized targets from absolute-evidence `BridgeLogZ` nodes while allowing
  explicit `UpToConstant` relative `BridgeLogZ`.
* Keeps `GuardedIndepChains` strictly parked as research (rejected in production `checkPlan`).
* Drops exploratory Blackwell/Ozaki code and Byzantine tamper-proofing machinery.
-/

namespace NumenomicsPlan

/-! ## Plan Enums (`inference-plan/v3`) -/

/-- Normalization provenance tag mirroring `numenomics-core/src/norm.rs` (`#361`):
* `exactNorm`: normalizing constant is structurally certified exact (unlocks absolute `log Z`).
* `upToConstant`: density is known only up to an additive log-constant (relative `log Z` / MCMC only). -/
inductive NormTag where
  | exactNorm
  | upToConstant
  deriving DecidableEq, Repr, Inhabited

def NormTag.toWire : NormTag → String
  | .exactNorm => "ExactNorm"
  | .upToConstant => "UpToConstant"

def NormTag.ofWire? : String → Option NormTag
  | "ExactNorm" => some .exactNorm
  | "UpToConstant" => some .upToConstant
  | _ => none

/-- Closed enum of transport families backed by proved measure-change theorems in `pudding`:
* `groupWhitening`: `Cascade.Transforms.GroupWhitening.map_run`
* `affineWhitening`: `Cascade.Pullback.pullback_generic` (`S.det ≠ 0`)
* `quadraticShear`: `Cascade.Transforms.Shear` (`det = 1`, exact forward-substitution inverse) -/
inductive Family where
  | groupWhitening
  | affineWhitening
  | quadraticShear
  deriving DecidableEq, Repr, Inhabited

def Family.toWire : Family → String
  | .groupWhitening => "GroupWhitening"
  | .affineWhitening => "AffineWhitening"
  | .quadraticShear => "QuadraticShear"

def Family.ofWire? : String → Option Family
  | "GroupWhitening" => some .groupWhitening
  | "AffineWhitening" => some .affineWhitening
  | "QuadraticShear" => some .quadraticShear
  | _ => none

/-- Closed enum of elimination pass tags.
* Continuous Gaussian passes (`logQuad`, `denseGp`, `schur`) require `VarSupport.real` on all
  eliminated coordinates `keptDim..dim-1`.
* Discrete forward-algorithm pass (`hmm`, backed by `NumenomicsPPL.HmmMarginal`) requires
  `VarSupport.discrete` on all eliminated coordinates `keptDim..dim-1`. -/
inductive ElimPass where
  | logQuad
  | denseGp
  | hmm
  | schur
  deriving DecidableEq, Repr, Inhabited

def ElimPass.toWire : ElimPass → String
  | .logQuad => "LogQuad"
  | .denseGp => "DenseGp"
  | .hmm => "Hmm"
  | .schur => "Schur"

def ElimPass.ofWire? : String → Option ElimPass
  | "LogQuad" => some .logQuad
  | "DenseGp" => some .denseGp
  | "Hmm" => some .hmm
  | "Schur" => some .schur
  | _ => none

def ElimPass.isDiscrete : ElimPass → Bool
  | .hmm => true
  | _ => false

/-- Variable support kind declared on `Eliminate`. -/
inductive VarSupport where
  | real
  | bounded
  | discrete
  deriving DecidableEq, Repr, Inhabited

def VarSupport.toWire : VarSupport → String
  | .real => "Real"
  | .bounded => "Bounded"
  | .discrete => "Discrete"

def VarSupport.ofWire? : String → Option VarSupport
  | "Real" => some .real
  | "Bounded" => some .bounded
  | "Discrete" => some .discrete
  | _ => none

/-- Sampler transition kernel on `Sample`. Gates kernel-specific lowering passes (e.g.,
`ElideInteriorLogProb` and `PlateBatch` require fixed-length `hmc`). -/
inductive SamplerKernel where
  | hmc
  | adaptiveWalnuts
  | mams
  deriving DecidableEq, Repr, Inhabited

def SamplerKernel.toWire : SamplerKernel → String
  | .hmc => "Hmc"
  | .adaptiveWalnuts => "AdaptiveWalnuts"
  | .mams => "Mams"

def SamplerKernel.ofWire? : String → Option SamplerKernel
  | "Hmc" => some .hmc
  | "AdaptiveWalnuts" => some .adaptiveWalnuts
  | "Mams" => some .mams
  | _ => none

/-- Basin-evidence upper-bet mode.
* `one`: exponent `1` (`min_k` across chains), conservative production default (`#347`).
* `indepChains`: `K`-chain product `upperBetIndepChains` with shared `Q` and burn-in bias budget `η ≥ 0`.
* `guardedIndepChains`: **strictly parked in research** (rejected in production `checkPlan` due to
  Scenario B3 blind spot; never promoted to production defaults).
* `bulkEss`: heuristic within-chain `bulk_ess` exponent, outside proved coverage (rejected). -/
inductive BasinMode where
  | one
  | indepChains
  | guardedIndepChains
  | bulkEss
  deriving DecidableEq, Repr, Inhabited

def BasinMode.toWire : BasinMode → String
  | .one => "One"
  | .indepChains => "IndepChains"
  | .guardedIndepChains => "GuardedIndepChains"
  | .bulkEss => "BulkEss"

def BasinMode.ofWire? : String → Option BasinMode
  | "One" => some .one
  | "IndepChains" => some .indepChains
  | "GuardedIndepChains" => some .guardedIndepChains
  | "BulkEss" => some .bulkEss
  | _ => none

/-- Reference / transport fitting provenance for `BasinEvidence`. -/
inductive FitScheme where
  | pilotFrozen
  | sameChainHalfSplit
  deriving DecidableEq, Repr, Inhabited

def FitScheme.toWire : FitScheme → String
  | .pilotFrozen => "PilotFrozen"
  | .sameChainHalfSplit => "SameChainHalfSplit"

def FitScheme.ofWire? : String → Option FitScheme
  | "PilotFrozen" => some .pilotFrozen
  | "SameChainHalfSplit" => some .sameChainHalfSplit
  | _ => none

/-- The 8 algebraic combinators of `inference-plan/v3`, mirroring Rust `PlanOp` 1:1. -/
inductive PlanNode where
  | target (name : String) (dim : Nat) (norm : NormTag := .exactNorm)
  | eliminate (measure : Nat) (keptDim : Nat) (pass : ElimPass)
      (varSupports : Array VarSupport) (supportDeps : Array (Array Nat))
  | fitTransport (measure : Nat) (family : Family) (frozen : Bool)
  | pullback (measure : Nat) (transport : Nat) (logDet : Bool)
  | sample (measure : Nat) (nChains : Nat) (kernel : SamplerKernel)
  | pushForward (draws : Nat) (transport : Nat)
  | bridgeLogZ (measure : Nat) (draws : Nat) (norm : NormTag := .exactNorm)
  | basinEvidence (measure : Nat) (draws : Nat) (mode : BasinMode) (fitScheme : FitScheme)
  deriving DecidableEq, Repr, Inhabited

/-- Wire-level inference plan. `schedule` is uninterpreted JSON for `check-plan` and explicitly
partitioned into `claimed_by_optimizer` (lowering invariants are checked by `check-trace`
and `check-contract`). -/
structure InferencePlan where
  schema : String
  nodes : Array PlanNode
  outputs : Array Nat
  deriving Inhabited

/-- Schema version tag locked across Rust and Lean for `inference-plan/v3`. -/
def expectedSchema : String := "inference-plan/v3"

/-- Schema version tag locked across Rust and Lean for `inference-rewrite-trace/v3`. -/
def expectedTraceSchema : String := "inference-rewrite-trace/v3"

/-! ## Lean-computed support-admission predicates (100% kernel-reducible) -/

/-- Every eliminated coordinate `v ∈ keptDim .. varSupports.size - 1` must be unbounded
(`VarSupport.real`) for continuous Gaussian elimination (`LogQuad` / `DenseGp` / `Schur`). -/
def elimVarsUnbounded (keptDim : Nat) (varSupports : Array VarSupport) : Bool :=
  (varSupports.toList.drop keptDim).all fun s => s == .real

/-- Every eliminated coordinate `v ∈ keptDim .. varSupports.size - 1` must be discrete
(`VarSupport.discrete`) for discrete HMM forward elimination (`Hmm`). -/
def elimVarsDiscrete (keptDim : Nat) (varSupports : Array VarSupport) : Bool :=
  (varSupports.toList.drop keptDim).all fun s => s == .discrete

/-- Pass-specific support admission on eliminated variables `keptDim .. varSupports.size - 1`. -/
def elimVarsSupportValid (pass : ElimPass) (keptDim : Nat) (varSupports : Array VarSupport) : Bool :=
  if pass.isDiscrete then
    elimVarsDiscrete keptDim varSupports
  else
    elimVarsUnbounded keptDim varSupports

/-- Every referenced coordinate index `r` in `supportDeps` is a valid coordinate `< dim`. -/
def supportDepsInRange (dim : Nat) (supportDeps : Array (Array Nat)) : Bool :=
  supportDeps.toList.all fun row => row.toList.all fun r => r < dim

/-- Pass admission (`!support_bounds_ref_var`): no variable's declared support bounds reference
any eliminated coordinate `r ≥ keptDim`. -/
def supportDepsFreeOfElim (keptDim : Nat) (supportDeps : Array (Array Nat)) : Bool :=
  supportDeps.toList.all fun row => row.toList.all fun r => r < keptDim

/-! ## Typed node summaries & checker errors -/

/-- Checked semantic summary assigned to each node `idx < plan.nodes.size`. -/
inductive NodeInfo where
  | baseMeasure (name : String) (dim : Nat) (norm : NormTag)
  | elimMeasure (parentIdx : Nat) (pass : ElimPass)
      (rootIdx : Nat) (rootName : String) (rootDim : Nat) (localDim : Nat) (norm : NormTag)
  | pullbackMeasure (parentIdx : Nat) (transportIdx : Nat) (family : Family)
      (rootIdx : Nat) (rootName : String) (rootDim : Nat) (localDim : Nat)
      (eliminated : Bool) (norm : NormTag)
  | transport (measureIdx : Nat) (family : Family) (frozen : Bool) (dim : Nat)
  | draws (lawIdx : Nat) (rootIdx : Nat) (rootName : String) (rootDim : Nat)
      (localDim : Nat) (nChains : Nat) (kernel : SamplerKernel)
      (eliminated : Bool) (isBase : Bool) (rootNorm : NormTag)
  | bridgeLogZ (measureIdx : Nat) (drawsIdx : Nat)
      (rootIdx : Nat) (rootName : String) (rootDim : Nat)
      (nChains : Nat) (rootNorm : NormTag) (reqNorm : NormTag)
  | basinEvidence (measureIdx : Nat) (drawsIdx : Nat)
      (rootIdx : Nat) (rootName : String) (rootDim : Nat)
      (nChains : Nat) (mode : BasinMode) (fitScheme : FitScheme) (rootNorm : NormTag)
  deriving DecidableEq, Repr, Inhabited

/-- Summary extracted from any measure-producing `NodeInfo` (`Target`, `Eliminate`, or `Pullback`). -/
structure MeasureMeta where
  rootIdx : Nat
  rootName : String
  rootDim : Nat
  localDim : Nat
  eliminated : Bool
  isBase : Bool
  norm : NormTag
  deriving DecidableEq, Repr, Inhabited

/-- Extract measure metadata with exact `rootIdx` (`idx` itself for `baseMeasure`). -/
def NodeInfo.asMeasureAt? (idx : Nat) : NodeInfo → Option MeasureMeta
  | .baseMeasure name dim norm =>
      some { rootIdx := idx, rootName := name, rootDim := dim, localDim := dim,
             eliminated := false, isBase := true, norm }
  | .elimMeasure _ _ rootIdx rootName rootDim localDim norm =>
      some { rootIdx, rootName, rootDim, localDim, eliminated := true, isBase := false, norm }
  | .pullbackMeasure _ _ _ rootIdx rootName rootDim localDim eliminated norm =>
      some { rootIdx, rootName, rootDim, localDim, eliminated, isBase := false, norm }
  | _ => none

/-- Canonical estimand/output signature used by `checkRewrite`.
* `baseMeasure` / `baseDraws`: ONLY base-space (`isBase = true`) measure/draw outputs are
  accepted in `checkRewrite`, preserving `rootNorm` (and `nChains` for draws) so root
  normalization flips and silent chain drops are rejected.
* `bridgeLogZ`: preserves `(rootName, rootDim, nChains, rootNorm, reqNorm)` — certifies
  exact `mass(rootTarget)` invariance across `Eliminate` and nested `Pullback` rewrites
  while rejecting silent `n_chains` drops and `ExactNorm ↔ UpToConstant` root/request flips.
* `basinEvidence`: preserves `(rootName, rootDim, nChains, mode, fitScheme, rootNorm)`. -/
inductive NormalizedOutput where
  | baseMeasure (rootName : String) (rootDim : Nat) (rootNorm : NormTag)
  | baseDraws (rootName : String) (rootDim : Nat) (nChains : Nat) (rootNorm : NormTag)
  | bridgeLogZ (rootName : String) (rootDim : Nat) (nChains : Nat)
      (rootNorm : NormTag) (reqNorm : NormTag)
  | basinEvidence (rootName : String) (rootDim : Nat) (nChains : Nat)
      (mode : BasinMode) (fitScheme : FitScheme) (rootNorm : NormTag)
  deriving DecidableEq, Repr, Inhabited

/-- Structured checker errors with exact node indices and drift classifications. -/
inductive CheckErr where
  | badSchema (got : String)
  | emptyTargetName (nodeIdx : Nat)
  | zeroDim (nodeIdx : Nat)
  | zeroChains (nodeIdx : Nat)
  | refOutOfRange (nodeIdx : Nat) (refIdx : Nat)
  | expectedMeasure (nodeIdx : Nat) (refIdx : Nat)
  | expectedTransport (nodeIdx : Nat) (refIdx : Nat)
  | expectedDraws (nodeIdx : Nat) (refIdx : Nat)
  | invalidKeptDim (nodeIdx : Nat) (keptDim : Nat) (measureDim : Nat)
  | varSupportsLenMismatch (nodeIdx : Nat) (gotLen : Nat) (expectedDim : Nat)
  | invalidElimSupport (nodeIdx : Nat) (pass : ElimPass) (keptDim : Nat)
  | supportDepsLenMismatch (nodeIdx : Nat) (gotLen : Nat) (expectedDim : Nat)
  | supportDepOutOfRange (nodeIdx : Nat) (measureDim : Nat)
  | dependentSupport (nodeIdx : Nat) (keptDim : Nat)
  | transportMeasureMismatch (nodeIdx : Nat) (expectedMeasure : Nat) (gotMeasure : Nat)
  | unfrozenTransport (nodeIdx : Nat) (transportIdx : Nat)
  | missingLogDet (nodeIdx : Nat) (transportIdx : Nat)
  | pushForwardRequiresPullback (nodeIdx : Nat) (drawsIdx : Nat) (lawIdx : Nat)
  | pushForwardTransportMismatch (nodeIdx : Nat) (expectedTransport : Nat) (gotTransport : Nat)
  | lawMismatch (nodeIdx : Nat) (measureIdx : Nat) (drawsLawIdx : Nat)
  | normNotExact (nodeIdx : Nat) (measureIdx : Nat)
  | basinAfterEliminate (nodeIdx : Nat) (measureIdx : Nat)
  | unsupportedBasinMode (nodeIdx : Nat) (mode : BasinMode)
  | researchOnlyBasinMode (nodeIdx : Nat) (mode : BasinMode)
  | invalidFitScheme (nodeIdx : Nat) (scheme : FitScheme)
  | emptyOutputs
  | targetDimConflict (nodeIdx : Nat) (name : String) (prevDim : Nat) (newDim : Nat)
  | targetNormConflict (nodeIdx : Nat) (name : String) (prevNorm : NormTag) (newNorm : NormTag)
  | supportContradiction (nodeIdx : Nat) (measureIdx : Nat)
  | gradientKernelOnDiscrete (nodeIdx : Nat) (measureIdx : Nat)
  | continuousOpOnDiscrete (nodeIdx : Nat) (measureIdx : Nat)
  | outputOutOfRange (outIdx : Nat) (nodeCount : Nat)
  | rewriteNonBaseOutput (outIdx : Nat)
  | rewriteOutputMismatch (before : Array NormalizedOutput) (after : Array NormalizedOutput)
  deriving DecidableEq, Repr

def CheckErr.code : CheckErr → String
  | .badSchema _ => "BAD_SCHEMA"
  | .emptyTargetName _ => "EMPTY_TARGET_NAME"
  | .zeroDim _ => "ZERO_DIM"
  | .zeroChains _ => "ZERO_CHAINS"
  | .refOutOfRange _ _ => "REF_OUT_OF_RANGE"
  | .expectedMeasure _ _ => "EXPECTED_MEASURE"
  | .expectedTransport _ _ => "EXPECTED_TRANSPORT"
  | .expectedDraws _ _ => "EXPECTED_DRAWS"
  | .invalidKeptDim _ _ _ => "INVALID_KEPT_DIM"
  | .varSupportsLenMismatch _ _ _ => "VAR_SUPPORTS_LEN_MISMATCH"
  | .invalidElimSupport _ .hmm _ => "DRIFT_D_HMM_NON_DISCRETE_SUPPORT"
  | .invalidElimSupport _ _ _ => "DRIFT_D_BOUNDED_ELIM_SUPPORT"
  | .supportDepsLenMismatch _ _ _ => "SUPPORT_DEPS_LEN_MISMATCH"
  | .supportDepOutOfRange _ _ => "SUPPORT_DEP_OUT_OF_RANGE"
  | .dependentSupport _ _ => "DRIFT_D_DEPENDENT_SUPPORT"
  | .transportMeasureMismatch _ _ _ => "TRANSPORT_MEASURE_MISMATCH"
  | .unfrozenTransport _ _ => "DRIFT_A_UNFROZEN_TRANSPORT"
  | .missingLogDet _ _ => "DRIFT_A_MISSING_LOG_DET"
  | .pushForwardRequiresPullback _ _ _ => "PUSHFORWARD_REQUIRES_PULLBACK"
  | .pushForwardTransportMismatch _ _ _ => "PUSHFORWARD_TRANSPORT_MISMATCH"
  | .lawMismatch _ _ _ => "DRIFT_C_LAW_MISMATCH"
  | .normNotExact _ _ => "NORM_PROVENANCE_NOT_EXACT"
  | .basinAfterEliminate _ _ => "DRIFT_D_BASIN_AFTER_ELIMINATE"
  | .unsupportedBasinMode _ _ => "DRIFT_B_OUTSIDE_PROVED_COVERAGE"
  | .researchOnlyBasinMode _ _ => "RESEARCH_ONLY_BASIN_MODE"
  | .invalidFitScheme _ _ => "DRIFT_E_SAME_CHAIN_HALF_SPLIT"
  | .emptyOutputs => "EMPTY_OUTPUTS"
  | .targetDimConflict _ _ _ _ => "TARGET_DIM_CONFLICT"
  | .targetNormConflict _ _ _ _ => "TARGET_NORM_CONFLICT"
  | .supportContradiction _ _ => "SUPPORT_CONTRADICTION"
  | .gradientKernelOnDiscrete _ _ => "GRADIENT_KERNEL_ON_DISCRETE"
  | .continuousOpOnDiscrete _ _ => "CONTINUOUS_OP_ON_DISCRETE"
  | .outputOutOfRange _ _ => "OUTPUT_OUT_OF_RANGE"
  | .rewriteNonBaseOutput _ => "REWRITE_NON_BASE_OUTPUT_UNSUPPORTED"
  | .rewriteOutputMismatch _ _ => "REWRITE_ESTIMAND_MISMATCH"

def CheckErr.describe : CheckErr → String
  | .badSchema got =>
      ("unsupported schema '" ++ toString (got) ++ "'; expected '" ++ toString (expectedSchema) ++ "'")
  | .emptyTargetName i =>
      ("node " ++ toString (i) ++ ": Target.name must be non-empty")
  | .zeroDim i =>
      ("node " ++ toString (i) ++ ": Target.dim must be > 0")
  | .zeroChains i =>
      ("node " ++ toString (i) ++ ": Sample.n_chains must be >= 1")
  | .refOutOfRange i r =>
      ("node " ++ toString (i) ++ ": reference " ++ toString (r) ++ " must be strictly earlier (< " ++ toString (i) ++ ")")
  | .expectedMeasure i r =>
      ("node " ++ toString (i) ++ ": reference " ++ toString (r) ++ " must be a measure node (Target, Eliminate, or Pullback)")
  | .expectedTransport i r =>
      ("node " ++ toString (i) ++ ": reference " ++ toString (r) ++ " must be a FitTransport node")
  | .expectedDraws i r =>
      ("node " ++ toString (i) ++ ": reference " ++ toString (r) ++ " must be a draws node (Sample or PushForward)")
  | .invalidKeptDim i kept full =>
      ("node " ++ toString (i) ++ ": Eliminate kept_dim=" ++ toString (kept) ++ " must satisfy 0 < kept_dim < dim(measure)=" ++ toString (full))
  | .varSupportsLenMismatch i got exp =>
      ("node " ++ toString (i) ++ ": Eliminate var_supports length " ++ toString (got) ++ " does not match measure dim " ++ toString (exp))
  | .invalidElimSupport i .hmm kept =>
      ("node " ++ toString (i) ++ ": Drift D3 — Eliminate(Hmm) variable >= " ++ toString (kept) ++ " does not have Discrete support")
  | .invalidElimSupport i pass kept =>
      ("node " ++ toString (i) ++ ": Drift D3 — Eliminate(" ++ toString (pass.toWire) ++ ") variable >= " ++ toString (kept) ++ " has non-Real (Bounded/Discrete) support")
  | .supportDepsLenMismatch i got exp =>
      ("node " ++ toString (i) ++ ": Eliminate support_deps length " ++ toString (got) ++ " does not match measure dim " ++ toString (exp))
  | .supportDepOutOfRange i full =>
      ("node " ++ toString (i) ++ ": Eliminate support_deps contains variable index >= measure dim " ++ toString (full))
  | .dependentSupport i kept =>
      ("node " ++ toString (i) ++ ": Drift D1 — Eliminate support_deps references an eliminated coordinate (>= " ++ toString (kept) ++ "); PassCerts.dependent_support_couples_marginal proves marginalization is unsound when support bounds depend on eliminated variables")
  | .transportMeasureMismatch i exp got =>
      ("node " ++ toString (i) ++ ": Pullback measure " ++ toString (exp) ++ " does not match FitTransport measure " ++ toString (got))
  | .unfrozenTransport i tr =>
      ("node " ++ toString (i) ++ ": Drift A2 — transport " ++ toString (tr) ++ " has frozen=false; pullback requires a frozen transport")
  | .missingLogDet i tr =>
      ("node " ++ toString (i) ++ ": Drift A1 — Pullback using transport " ++ toString (tr) ++ " has log_det=false; change-of-variables requires log|det DT|")
  | .pushForwardRequiresPullback i d law =>
      ("node " ++ toString (i) ++ ": PushForward draws " ++ toString (d) ++ " has law " ++ toString (law) ++ ", which is not a Pullback measure")
  | .pushForwardTransportMismatch i exp got =>
      ("node " ++ toString (i) ++ ": PushForward transport " ++ toString (got) ++ " does not match Pullback transport " ++ toString (exp))
  | .lawMismatch i m law =>
      ("node " ++ toString (i) ++ ": Drift C — draws law is node " ++ toString (law) ++ ", but evidence evaluates measure node " ++ toString (m) ++ " (requires law(draws) = measure)")
  | .normNotExact i m =>
      ("node " ++ toString (i) ++ ": BridgeLogZ requires ExactNorm (AbsoluteEvidence), but measure " ++ toString (m) ++ " has normalization provenance UpToConstant (matches numenomics-core::norm #361; use norm=UpToConstant for RelativeLogZ)")
  | .basinAfterEliminate i m =>
      ("node " ++ toString (i) ++ ": Drift D2 — BasinEvidence on measure " ++ toString (m) ++ " rejected because ancestry passes through Eliminate")
  | .unsupportedBasinMode i mode =>
      ("node " ++ toString (i) ++ ": Drift B — rejected: outside proved coverage (mode = " ++ toString (mode.toWire) ++ "; production allows One and IndepChains)")
  | .researchOnlyBasinMode i mode =>
      ("node " ++ toString (i) ++ ": mode = " ++ toString (mode.toWire) ++ " is strictly parked in research (Scenario B3 blind spot); production NumenomicsPlan requires One (default) or IndepChains")
  | .invalidFitScheme i scheme =>
      ("node " ++ toString (i) ++ ": Drift E — rejected: fit_scheme = " ++ toString (scheme.toWire) ++ " violates reference-draw independence; BasinEvidence requires PilotFrozen")
  | .emptyOutputs =>
      "plan rejected: outputs must be non-empty"
  | .targetDimConflict i name d1 d2 =>
      ("node " ++ toString (i) ++ ": Target '" ++ toString (name) ++ "' redeclared with conflicting dim " ++ toString (d2) ++ " (earlier Target '" ++ toString (name) ++ "' had dim " ++ toString (d1) ++ ")")
  | .targetNormConflict i name n1 n2 =>
      ("node " ++ toString (i) ++ ": Target '" ++ toString (name) ++ "' redeclared with conflicting norm " ++ toString (n2.toWire) ++ " (earlier Target '" ++ toString (name) ++ "' had norm " ++ toString (n1.toWire) ++ ")")
  | .supportContradiction i m =>
      ("node " ++ toString (i) ++ ": contradictory var_supports declared for measure node " ++ toString (m))
  | .gradientKernelOnDiscrete i m =>
      ("node " ++ toString (i) ++ ": gradient-based continuous sampler applied to measure node " ++ toString (m) ++ " which has Discrete variable(s)")
  | .continuousOpOnDiscrete i m =>
      ("node " ++ toString (i) ++ ": continuous diffeomorphic transport/pullback applied to measure node " ++ toString (m) ++ " which has Discrete variable(s)")
  | .outputOutOfRange o n =>
      ("output index " ++ toString (o) ++ " out of range (plan has " ++ toString (n) ++ " nodes)")
  | .rewriteNonBaseOutput o =>
      ("rewrite rejected: output node " ++ toString (o) ++ " is a non-base Measure/Draws node whose transformed/reduced distribution cannot be certified identical across distinct plans")
  | .rewriteOutputMismatch _ _ =>
      "rewrite rejected: normalized output estimands differ between before and after plans"

/-! ## Executable verified plan checker (`checkPlan` & `checkRewrite`) -/

/-- Validate a single node at position `idx = infos.size` against already-checked prefix `infos`. -/
def checkNode (infos : Array NodeInfo) (idx : Nat) (node : PlanNode) : Except CheckErr NodeInfo :=
  match node with
  | .target name dim norm =>
    if name.isEmpty then
      .error (.emptyTargetName idx)
    else if dim == 0 then
      .error (.zeroDim idx)
    else
      .ok (.baseMeasure name dim norm)
  | .eliminate measureIdx keptDim pass varSupports supportDeps =>
    match infos[measureIdx]? with
    | none => .error (.refOutOfRange idx measureIdx)
    | some mInfo =>
      match mInfo.asMeasureAt? measureIdx with
      | none => .error (.expectedMeasure idx measureIdx)
      | some mmeta =>
        if keptDim == 0 || !(keptDim < mmeta.localDim) then
          .error (.invalidKeptDim idx keptDim mmeta.localDim)
        else if varSupports.size != mmeta.localDim then
          .error (.varSupportsLenMismatch idx varSupports.size mmeta.localDim)
        else if !elimVarsSupportValid pass keptDim varSupports then
          .error (.invalidElimSupport idx pass keptDim)
        else if supportDeps.size != mmeta.localDim then
          .error (.supportDepsLenMismatch idx supportDeps.size mmeta.localDim)
        else if !supportDepsInRange mmeta.localDim supportDeps then
          .error (.supportDepOutOfRange idx mmeta.localDim)
        else if !supportDepsFreeOfElim keptDim supportDeps then
          .error (.dependentSupport idx keptDim)
        else
          .ok (.elimMeasure measureIdx pass mmeta.rootIdx mmeta.rootName mmeta.rootDim keptDim mmeta.norm)
  | .fitTransport measureIdx family frozen =>
    match infos[measureIdx]? with
    | none => .error (.refOutOfRange idx measureIdx)
    | some mInfo =>
      match mInfo.asMeasureAt? measureIdx with
      | none => .error (.expectedMeasure idx measureIdx)
      | some mmeta =>
        .ok (.transport measureIdx family frozen mmeta.localDim)
  | .pullback measureIdx transportIdx logDet =>
    match infos[measureIdx]? with
    | none => .error (.refOutOfRange idx measureIdx)
    | some mInfo =>
      match mInfo.asMeasureAt? measureIdx with
      | none => .error (.expectedMeasure idx measureIdx)
      | some mmeta =>
        match infos[transportIdx]? with
        | none => .error (.refOutOfRange idx transportIdx)
        | some (.transport trMeasure fam frozen _) =>
          if trMeasure != measureIdx then
            .error (.transportMeasureMismatch idx measureIdx trMeasure)
          else if !frozen then
            .error (.unfrozenTransport idx transportIdx)
          else if !logDet then
            .error (.missingLogDet idx transportIdx)
          else
            .ok (.pullbackMeasure measureIdx transportIdx fam mmeta.rootIdx mmeta.rootName
              mmeta.rootDim mmeta.localDim mmeta.eliminated mmeta.norm)
        | some _ => .error (.expectedTransport idx transportIdx)
  | .sample measureIdx nChains kernel =>
    if nChains == 0 then
      .error (.zeroChains idx)
    else
      match infos[measureIdx]? with
      | none => .error (.refOutOfRange idx measureIdx)
      | some mInfo =>
        match mInfo.asMeasureAt? measureIdx with
        | none => .error (.expectedMeasure idx measureIdx)
        | some mmeta =>
          .ok (.draws measureIdx mmeta.rootIdx mmeta.rootName mmeta.rootDim mmeta.localDim
            nChains kernel mmeta.eliminated mmeta.isBase mmeta.norm)
  | .pushForward drawsIdx transportIdx =>
    match infos[drawsIdx]? with
    | none => .error (.refOutOfRange idx drawsIdx)
    | some (.draws lawIdx _ _ _ _ nChains kernel _ _ _) =>
      match infos[lawIdx]? with
      | some (.pullbackMeasure pbParent pbTransport _ pbRootIdx pbRootName pbRootDim pbLocalDim pbElim pbNorm) =>
        if pbTransport != transportIdx then
          .error (.pushForwardTransportMismatch idx pbTransport transportIdx)
        else
          let parentIsBase := match infos[pbParent]? with
            | some (.baseMeasure _ _ _) => true
            | _ => false
          .ok (.draws pbParent pbRootIdx pbRootName pbRootDim pbLocalDim nChains kernel pbElim parentIsBase pbNorm)
      | _ => .error (.pushForwardRequiresPullback idx drawsIdx lawIdx)
    | some _ => .error (.expectedDraws idx drawsIdx)
  | .bridgeLogZ measureIdx drawsIdx reqNorm =>
    match infos[measureIdx]? with
    | none => .error (.refOutOfRange idx measureIdx)
    | some mInfo =>
      match mInfo.asMeasureAt? measureIdx with
      | none => .error (.expectedMeasure idx measureIdx)
      | some mmeta =>
        match infos[drawsIdx]? with
        | none => .error (.refOutOfRange idx drawsIdx)
        | some (.draws lawIdx _ _ _ _ nChains _ _ _ _) =>
          if lawIdx != measureIdx then
            .error (.lawMismatch idx measureIdx lawIdx)
          else if reqNorm == .exactNorm && mmeta.norm != .exactNorm then
            .error (.normNotExact idx measureIdx)
          else
            .ok (.bridgeLogZ measureIdx drawsIdx mmeta.rootIdx mmeta.rootName mmeta.rootDim
              nChains mmeta.norm reqNorm)
        | some _ => .error (.expectedDraws idx drawsIdx)
  | .basinEvidence measureIdx drawsIdx mode fitScheme =>
    match infos[measureIdx]? with
    | none => .error (.refOutOfRange idx measureIdx)
    | some mInfo =>
      match mInfo.asMeasureAt? measureIdx with
      | none => .error (.expectedMeasure idx measureIdx)
      | some mmeta =>
        match infos[drawsIdx]? with
        | none => .error (.refOutOfRange idx drawsIdx)
        | some (.draws lawIdx _ _ _ _ nChains _ _ _ _) =>
          if lawIdx != measureIdx then
            .error (.lawMismatch idx measureIdx lawIdx)
          else if mmeta.eliminated then
            .error (.basinAfterEliminate idx measureIdx)
          else if mode == .bulkEss then
            .error (.unsupportedBasinMode idx mode)
          else if mode == .guardedIndepChains then
            .error (.researchOnlyBasinMode idx mode)
          else if fitScheme != .pilotFrozen then
            .error (.invalidFitScheme idx fitScheme)
          else
            .ok (.basinEvidence measureIdx drawsIdx mmeta.rootIdx mmeta.rootName mmeta.rootDim
              nChains mode fitScheme mmeta.norm)
        | some _ => .error (.expectedDraws idx drawsIdx)

/-- Check nodes `0 .. k-1` recursively (structured for clean induction in `NumenomicsPlan.InferencePlan`). -/
def checkNodesPrefix (nodes : Array PlanNode) : Nat → Except CheckErr (Array NodeInfo)
  | 0 => .ok #[]
  | k + 1 => do
    let infos ← checkNodesPrefix nodes k
    match nodes[k]? with
    | none => .error (.refOutOfRange k k)
    | some node =>
      let info ← checkNode infos k node
      .ok (infos.push info)

/-- Check all output indices lie within `0 .. n-1`. -/
def checkOutputs (nodeCount : Nat) (outputs : Array Nat) : Nat → Except CheckErr Unit
  | 0 => .ok ()
  | k + 1 => do
    checkOutputs nodeCount outputs k
    match outputs[k]? with
    | none => .ok ()
    | some o =>
      if o < nodeCount then .ok () else .error (.outputOutOfRange o nodeCount)

/-- Check that no two `Target` nodes with the same `name` declare conflicting dimensions or
conflicting normalization tags (`ExactNorm` vs `UpToConstant`). -/
def checkTargetConsistencyPrefix (nodes : Array PlanNode) :
    Nat → Except CheckErr (List (String × Nat × NormTag))
  | 0 => .ok []
  | k + 1 => do
    let seen ← checkTargetConsistencyPrefix nodes k
    match nodes[k]? with
    | some (.target name dim norm) =>
      match seen.find? fun p => p.1 == name with
      | some (_, prevDim, prevNorm) =>
        if prevDim != dim then
          .error (.targetDimConflict k name prevDim dim)
        else if prevNorm != norm then
          .error (.targetNormConflict k name prevNorm norm)
        else
          .ok seen
      | none => .ok ((name, dim, norm) :: seen)
    | _ => .ok seen

/-- Test whether any coordinate in a support array is `Discrete`. -/
def hasDiscreteSupport (vs : Array VarSupport) : Bool :=
  vs.toList.any fun s => s == .discrete

/-- Backward support collection: propagates `Eliminate` `var_supports` declarations back to
their parent measures (and across `Pullback` chains), rejecting conflicting declarations. -/
def backPropSupports (nodes : Array PlanNode) :
    Nat → Array (Option (Array VarSupport)) → Except CheckErr (Array (Option (Array VarSupport)))
  | 0, known => .ok known
  | k + 1, known => do
    let known' ← match nodes[k]? with
      | some (.eliminate mIdx _ _ vs _) =>
        match known.getD mIdx none with
        | some prev =>
          if prev != vs then .error (.supportContradiction k mIdx)
          else .ok known
        | none => .ok (known.set! mIdx (some vs))
      | some (.pullback mIdx _ _) =>
        match known.getD k none with
        | some vs =>
          match known.getD mIdx none with
          | some prev =>
            if prev != vs then .error (.supportContradiction k mIdx)
            else .ok known
          | none => .ok (known.set! mIdx (some vs))
        | none => .ok known
      | _ => .ok known
    backPropSupports nodes k known'

/-- Forward support propagation: propagates kept prefix supports through `Eliminate` and
`Pullback`, rejecting support flips (`Discrete` → `Real`) and continuous transports or
gradient samplers on measures containing `Discrete` variables. -/
def fwdPropSupportsPrefix (nodes : Array PlanNode) :
    Nat → Array (Option (Array VarSupport)) → Except CheckErr (Array (Option (Array VarSupport)))
  | 0, known => .ok known
  | k + 1, known => do
    let knownPrev ← fwdPropSupportsPrefix nodes k known
    match nodes[k]? with
    | some (.eliminate mIdx keptDim _ vs _) =>
      match knownPrev.getD mIdx none with
      | some prev =>
        if prev != vs then .error (.supportContradiction k mIdx)
        else
          let kept := (vs.toList.take keptDim).toArray
          match knownPrev.getD k none with
          | some prevK =>
            if prevK != kept then .error (.supportContradiction k k)
            else .ok knownPrev
          | none => .ok (knownPrev.set! k (some kept))
      | none =>
        let kept := (vs.toList.take keptDim).toArray
        match knownPrev.getD k none with
        | some prevK =>
          if prevK != kept then .error (.supportContradiction k k)
          else .ok knownPrev
        | none => .ok (knownPrev.set! k (some kept))
    | some (.fitTransport mIdx _ _) =>
      match knownPrev.getD mIdx none with
      | some vs =>
        if hasDiscreteSupport vs then .error (.continuousOpOnDiscrete k mIdx)
        else .ok knownPrev
      | none => .ok knownPrev
    | some (.pullback mIdx _ _) =>
      match knownPrev.getD mIdx none with
      | some vs =>
        if hasDiscreteSupport vs then .error (.continuousOpOnDiscrete k mIdx)
        else
          match knownPrev.getD k none with
          | some prevK =>
            if prevK != vs then .error (.supportContradiction k k)
            else .ok knownPrev
          | none => .ok (knownPrev.set! k (some vs))
      | none => .ok knownPrev
    | some (.sample mIdx _ _) =>
      match knownPrev.getD mIdx none with
      | some vs =>
        if hasDiscreteSupport vs then .error (.gradientKernelOnDiscrete k mIdx)
        else .ok knownPrev
      | none => .ok knownPrev
    | _ => .ok knownPrev

/-- Collect known `Target` support arrays by target name, rejecting conflicting support
declarations across duplicate `Target(name, dim)` nodes. -/
def collectTargetSupportsPrefix (nodes : Array PlanNode)
    (known : Array (Option (Array VarSupport))) :
    Nat → Except CheckErr (List (String × Array VarSupport))
  | 0 => .ok []
  | k + 1 => do
    let seen ← collectTargetSupportsPrefix nodes known k
    match nodes[k]?, known.getD k none with
    | some (.target name _ _), some vs =>
      match seen.find? fun p => p.1 == name with
      | some (_, prevVs) =>
        if prevVs != vs then .error (.supportContradiction k k)
        else .ok seen
      | none => .ok ((name, vs) :: seen)
    | _, _ => .ok seen

/-- Broadcast name-collected `Target` support arrays to all `Target(name, dim)` nodes. -/
def applyTargetSupportsPrefix (nodes : Array PlanNode)
    (byName : List (String × Array VarSupport)) :
    Nat → Array (Option (Array VarSupport)) → Array (Option (Array VarSupport))
  | 0, known => known
  | k + 1, known =>
    let known' := match nodes[k]? with
      | some (.target name _ _) =>
        match byName.find? fun p => p.1 == name with
        | some (_, vs) => known.set! k (some vs)
        | none => known
      | _ => known
    applyTargetSupportsPrefix nodes byName k known'

/-- Plan-wide consistency checks (non-empty outputs, consistent `Target` dims/norms, and
bidirectional + name-synced support propagation). -/
def checkPlanConsistency (plan : InferencePlan) : Except CheckErr Unit := do
  if plan.outputs.isEmpty then
    throw .emptyOutputs
  let _ ← checkTargetConsistencyPrefix plan.nodes plan.nodes.size
  let initKnown : Array (Option (Array VarSupport)) := Array.replicate plan.nodes.size none
  let afterBack ← backPropSupports plan.nodes plan.nodes.size initKnown
  let byName ← collectTargetSupportsPrefix plan.nodes afterBack plan.nodes.size
  let synced := applyTargetSupportsPrefix plan.nodes byName plan.nodes.size afterBack
  let _ ← fwdPropSupportsPrefix plan.nodes plan.nodes.size synced
  .ok ()

/-- Top-level verified plan checker. Returns per-node checked summaries on acceptance. -/
def checkPlan (plan : InferencePlan) : Except CheckErr (Array NodeInfo) := do
  if plan.schema != expectedSchema then
    throw (.badSchema plan.schema)
  let infos ← checkNodesPrefix plan.nodes plan.nodes.size
  checkOutputs plan.nodes.size plan.outputs plan.outputs.size
  checkPlanConsistency plan
  .ok infos

/-- Normalize one checked node summary to its rewrite-invariant output signature. -/
def NodeInfo.normalize : NodeInfo → Option NormalizedOutput
  | .baseMeasure name dim rootNorm => some (.baseMeasure name dim rootNorm)
  | .elimMeasure _ _ _ _ _ _ _ => none
  | .pullbackMeasure _ _ _ _ _ _ _ _ _ => none
  | .transport _ _ _ _ => none
  | .draws _ _ rootName rootDim _ nChains _ _ isBase rootNorm =>
      if isBase then some (.baseDraws rootName rootDim nChains rootNorm) else none
  | .bridgeLogZ _ _ _ rootName rootDim nChains rootNorm reqNorm =>
      some (.bridgeLogZ rootName rootDim nChains rootNorm reqNorm)
  | .basinEvidence _ _ _ rootName rootDim nChains mode fitScheme rootNorm =>
      some (.basinEvidence rootName rootDim nChains mode fitScheme rootNorm)

/-- Normalize outputs `0 .. k-1` recursively. -/
def normalizeOutputsPrefix (infos : Array NodeInfo) (outputs : Array Nat) :
    Nat → Except CheckErr (Array NormalizedOutput)
  | 0 => .ok #[]
  | k + 1 => do
    let acc ← normalizeOutputsPrefix infos outputs k
    match outputs[k]? with
    | none => .error (.outputOutOfRange k outputs.size)
    | some o =>
      match infos[o]? with
      | none => .error (.outputOutOfRange o infos.size)
      | some info =>
        match info.normalize with
        | some norm => .ok (acc.push norm)
        | none => .error (.rewriteNonBaseOutput o)

/-- Normalize all requested outputs of an accepted plan. -/
def normalizeOutputs (infos : Array NodeInfo) (outputs : Array Nat) :
    Except CheckErr (Array NormalizedOutput) :=
  normalizeOutputsPrefix infos outputs outputs.size

/-- Generic rewrite equivalence checker (`before → after`). -/
def checkRewrite (before after : InferencePlan) : Except CheckErr (Array NormalizedOutput) := do
  let infosBefore ← checkPlan before
  let infosAfter ← checkPlan after
  let normBefore ← normalizeOutputs infosBefore before.outputs
  let normAfter ← normalizeOutputs infosAfter after.outputs
  if normBefore == normAfter then
    .ok normAfter
  else
    .error (.rewriteOutputMismatch normBefore normAfter)

/-! ## Lowering & Arena Disjointness Primitives (`inference-rewrite-trace/v3`) -/

/-- Stage-level invariance classification for `HoistInvariant`. -/
inductive InvariantKind where
  | stageDataDist
  | stageDataConst
  | stagePilotParam
  | thetaDependent
  deriving DecidableEq, Repr, Inhabited

def InvariantKind.toWire : InvariantKind → String
  | .stageDataDist => "StageDataDist"
  | .stageDataConst => "StageDataConst"
  | .stagePilotParam => "StagePilotParam"
  | .thetaDependent => "ThetaDependent"

def InvariantKind.ofWire? : String → Option InvariantKind
  | "StageDataDist" => some .stageDataDist
  | "StageDataConst" => some .stageDataConst
  | "StagePilotParam" => some .stagePilotParam
  | "ThetaDependent" => some .thetaDependent
  | _ => none

/-- Scalar observation family for branchless `CondBranch → AssertPosFinite` guard hoisting (`#348`). -/
inductive DensityFamily where
  | normal
  | bernoulliLogit
  | studentT
  | gamma
  | beta
  | poissonLog
  | negBinomial2Log
  | logNormal
  deriving DecidableEq, Repr, Inhabited

def DensityFamily.toWire : DensityFamily → String
  | .normal => "Normal"
  | .bernoulliLogit => "BernoulliLogit"
  | .studentT => "StudentT"
  | .gamma => "Gamma"
  | .beta => "Beta"
  | .poissonLog => "PoissonLog"
  | .negBinomial2Log => "NegBinomial2Log"
  | .logNormal => "LogNormal"

def DensityFamily.ofWire? : String → Option DensityFamily
  | "Normal" => some .normal
  | "BernoulliLogit" => some .bernoulliLogit
  | "StudentT" => some .studentT
  | "Gamma" => some .gamma
  | "Beta" => some .beta
  | "PoissonLog" => some .poissonLog
  | "NegBinomial2Log" => some .negBinomial2Log
  | "LogNormal" => some .logNormal
  | _ => none

/-- Execution layout target for `PlateBatch`. -/
inductive BatchLayout where
  | soA
  | aoS
  | cudaStaged
  | cudaMegakernel
  deriving DecidableEq, Repr, Inhabited

def BatchLayout.toWire : BatchLayout → String
  | .soA => "SoA"
  | .aoS => "AoS"
  | .cudaStaged => "CudaStaged"
  | .cudaMegakernel => "CudaMegakernel"

def BatchLayout.ofWire? : String → Option BatchLayout
  | "SoA" => some .soA
  | "AoS" => some .aoS
  | "CudaStaged" => some .cudaStaged
  | "CudaMegakernel" => some .cudaMegakernel
  | _ => none

/-- Contiguous slice `[offset, offset + len)` inside a flat `ScratchArena`. -/
structure ArenaBuffer where
  name : String
  offset : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Computable half-open interval disjointness `[a.offset, a.offset + a.len) ∩ [b.offset, b.offset + b.len) = ∅`. -/
def slicesDisjoint (a b : ArenaBuffer) : Bool :=
  a.offset + a.len <= b.offset || b.offset + b.len <= a.offset

/-- Read slice `s` from a flat arena `mem : Nat → α`. -/
def readSlice {α : Type} (mem : Nat → α) (s : ArenaBuffer) : Fin s.len → α :=
  fun j => mem (s.offset + j.val)

/-- Write `vals : Fin s.len → α` into slice `s` of a flat arena `mem : Nat → α`. -/
def writeSlice {α : Type} (mem : Nat → α) (s : ArenaBuffer) (vals : Fin s.len → α) : Nat → α :=
  fun idx =>
    if h : s.offset ≤ idx ∧ idx < s.offset + s.len then
      vals ⟨idx - s.offset, by omega⟩
    else
      mem idx

/-- Forward direction of `slicesDisjoint` (unconditional). -/
theorem slicesDisjoint_imp {a b : ArenaBuffer} (h : slicesDisjoint a b = true) :
    ∀ idx : Nat, ¬ (a.offset ≤ idx ∧ idx < a.offset + a.len ∧
                    b.offset ≤ idx ∧ idx < b.offset + b.len) := by
  unfold slicesDisjoint at h
  intro idx ⟨ha1, ha2, hb1, hb2⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- Exact semantic characterization of `slicesDisjoint` for positive-length slices. -/
theorem slicesDisjoint_iff {a b : ArenaBuffer} (ha : 0 < a.len) (hb : 0 < b.len) :
    slicesDisjoint a b = true ↔
      ∀ idx : Nat, ¬ (a.offset ≤ idx ∧ idx < a.offset + a.len ∧
                      b.offset ≤ idx ∧ idx < b.offset + b.len) := by
  refine ⟨slicesDisjoint_imp, fun h => ?_⟩
  unfold slicesDisjoint
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : a.offset + a.len ≤ b.offset
  · exact Or.inl h1
  · by_cases h2 : b.offset + b.len ≤ a.offset
    · exact Or.inr h2
    · exfalso
      by_cases hab : a.offset ≤ b.offset
      · exact h b.offset ⟨hab, by omega, Nat.le_refl _, by omega⟩
      · exact h a.offset ⟨Nat.le_refl _, by omega, by omega, by omega⟩

/-- **In-Place `ScratchArena` Disjoint-Write Soundness (`arena_disjoint_write_sound`):**
Writing into slice `w` leaves every slice `r` satisfying `slicesDisjoint w r = true`
bit-for-bit identical to the pre-write arena (polymorphic over any element type `α`). -/
theorem arena_disjoint_write_sound {α : Type} (mem : Nat → α) (w r : ArenaBuffer)
    (vals : Fin w.len → α) (hdisj : slicesDisjoint w r = true) :
    readSlice (writeSlice mem w vals) r = readSlice mem r := by
  funext j
  unfold readSlice writeSlice
  have hno := slicesDisjoint_imp hdisj (r.offset + j.val)
  have hnot : ¬ (w.offset ≤ r.offset + j.val ∧ r.offset + j.val < w.offset + w.len) := fun hw =>
    hno ⟨hw.1, hw.2, Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  simp [hnot]

/-- **Commutativity of Disjoint In-Place Arena Writes (`arena_disjoint_writes_comm`):**
Writing two disjoint slices `w₁, w₂` in either order yields the exact same arena state. -/
theorem arena_disjoint_writes_comm {α : Type} (mem : Nat → α) (w₁ w₂ : ArenaBuffer)
    (v₁ : Fin w₁.len → α) (v₂ : Fin w₂.len → α) (hdisj : slicesDisjoint w₁ w₂ = true) :
    writeSlice (writeSlice mem w₁ v₁) w₂ v₂ = writeSlice (writeSlice mem w₂ v₂) w₁ v₁ := by
  funext idx
  unfold writeSlice
  have hno := slicesDisjoint_imp hdisj idx
  by_cases h1 : w₁.offset ≤ idx ∧ idx < w₁.offset + w₁.len
  · have h2 : ¬ (w₂.offset ≤ idx ∧ idx < w₂.offset + w₂.len) := fun h2 => hno ⟨h1.1, h1.2, h2.1, h2.2⟩
    simp [h1, h2]
  · by_cases h2 : w₂.offset ≤ idx ∧ idx < w₂.offset + w₂.len
    · simp [h1, h2]
    · simp [h1, h2]

/-- Lookup a named slice in a buffer table (kernel-reducible over `List`). -/
def findBuffer? (buffers : List ArenaBuffer) (name : String) : Option ArenaBuffer :=
  buffers.find? fun b => b.name == name

/-- Check pairwise distinctness of strings (kernel-reducible over `List`). -/
def namesDistinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && namesDistinct xs

/-- Check pairwise slice disjointness across a list of buffers (kernel-reducible). -/
def allPairwiseDisjoint : List ArenaBuffer → Bool
  | [] => true
  | b :: bs => (bs.all fun b' => slicesDisjoint b b') && allPairwiseDisjoint bs

/-- Decidable `ScratchArena` aliasing-freedom check for one lowered step. -/
def checkArenaStep (buffers : Array ArenaBuffer) (reads writes : Array String) : Bool :=
  let bufs := buffers.toList
  let validBufs := bufs.all fun b => !b.name.isEmpty && b.len > 0
  let distinctNames := namesDistinct (bufs.map fun b => b.name)
  let readBufs? := reads.toList.mapM (findBuffer? bufs)
  let writeBufs? := writes.toList.mapM (findBuffer? bufs)
  match readBufs?, writeBufs? with
  | some rBufs, some wBufs =>
    validBufs && distinctNames && !wBufs.isEmpty &&
      allPairwiseDisjoint wBufs &&
      wBufs.all fun w => rBufs.all fun r => slicesDisjoint w r
  | _, _ => false

/-- One atomic rewrite or lowering certificate emitted by an offline pass / optimizer. -/
inductive TraceStep where
  | eliminate (after : InferencePlan)
  | shearCompose (after : InferencePlan)
  | bridgeInFrozenCoords (after : InferencePlan)
  | pruneDeadPushForward (after : InferencePlan)
  | hoistInvariant (node : Nat) (invariantKind : InvariantKind)
  | hoistPosGuard (node : Nat) (family : DensityFamily)
      (dataDomainProved : Bool) (paramBijectorPos : Bool) (stateDependent : Bool)
  | plateBatch (sampleNode : Nat) (batchWidth : Nat) (layout : BatchLayout)
  | elideInteriorLogProb (sampleNode : Nat)
  | hoistGuard (sampleNode : Nat) (stateDependent : Bool)
  | arenaReuse (buffers : Array ArenaBuffer) (reads : Array String) (writes : Array String)
  | shareDiag (drawsNode : Nat) (consumers : Array String)
  deriving Inhabited

def TraceStep.ruleName : TraceStep → String
  | .eliminate _ => "Eliminate"
  | .shearCompose _ => "ShearCompose"
  | .bridgeInFrozenCoords _ => "BridgeInFrozenCoords"
  | .pruneDeadPushForward _ => "PruneDeadPushForward"
  | .hoistInvariant _ _ => "HoistInvariant"
  | .hoistPosGuard _ _ _ _ _ => "HoistPosGuard"
  | .plateBatch _ _ _ => "PlateBatch"
  | .elideInteriorLogProb _ => "ElideInteriorLogProb"
  | .hoistGuard _ _ => "HoistGuard"
  | .arenaReuse _ _ _ => "ArenaReuse"
  | .shareDiag _ _ => "ShareDiag"

/-- Full chronological rewrite-witness trace (`inference-rewrite-trace/v3`). -/
structure RewriteTrace where
  schema : String
  initial : InferencePlan
  steps : Array TraceStep
  final : InferencePlan
  deriving Inhabited

/-- Structured errors for `checkTrace`. -/
inductive TraceErr where
  | badTraceSchema (got : String)
  | invalidInitial (err : CheckErr)
  | invalidFinal (err : CheckErr)
  | stepPlanErr (stepIdx : Nat) (rule : String) (err : CheckErr)
  | rewriteAfterLowering (stepIdx : Nat) (rule : String)
  | noopRewrite (stepIdx : Nat) (rule : String)
  | stepWitnessMissing (stepIdx : Nat) (rule : String) (detail : String)
  | hoistThetaDependent (stepIdx : Nat) (nodeIdx : Nat)
  | unprovedPosGuard (stepIdx : Nat) (nodeIdx : Nat) (family : DensityFamily)
  | stateDependentGuard (stepIdx : Nat) (nodeIdx : Nat)
  | plateBatchRequiresHmc (stepIdx : Nat) (sampleNode : Nat) (got : SamplerKernel)
  | batchWidthOutOfRange (stepIdx : Nat) (sampleNode : Nat) (width : Nat) (nChains : Nat)
  | elideLogProbRequiresHmc (stepIdx : Nat) (sampleNode : Nat) (got : SamplerKernel)
  | arenaWriteConflict (stepIdx : Nat)
  | arenaMovedBuffer (stepIdx : Nat) (bufName : String)
  | arenaClobberedRead (stepIdx : Nat) (bufName : String)
  | emptyDiagConsumers (stepIdx : Nat) (drawsNode : Nat)
  | expectedSampleNode (stepIdx : Nat) (nodeIdx : Nat)
  | expectedMeasureNode (stepIdx : Nat) (nodeIdx : Nat)
  | expectedDrawsNode (stepIdx : Nat) (nodeIdx : Nat)
  | unreachableLoweringNode (stepIdx : Nat) (nodeIdx : Nat)
  | finalPlanMismatch
  deriving DecidableEq, Repr

def TraceErr.code : TraceErr → String
  | .badTraceSchema _ => "BAD_TRACE_SCHEMA"
  | .invalidInitial e => ("TRACE_INITIAL_" ++ toString (e.code))
  | .invalidFinal e => ("TRACE_FINAL_" ++ toString (e.code))
  | .stepPlanErr _ _ e => ("TRACE_STEP_" ++ toString (e.code))
  | .rewriteAfterLowering _ _ => "TRACE_REWRITE_AFTER_LOWERING"
  | .noopRewrite _ _ => "TRACE_NOOP_REWRITE"
  | .stepWitnessMissing _ _ _ => "TRACE_WITNESS_MISSING"
  | .hoistThetaDependent _ _ => "TRACE_HOIST_THETA_DEPENDENT"
  | .unprovedPosGuard _ _ _ => "TRACE_UNPROVED_DOMAIN_GUARD"
  | .stateDependentGuard _ _ => "TRACE_STATE_DEPENDENT_GUARD"
  | .plateBatchRequiresHmc _ _ _ => "TRACE_PLATE_BATCH_REQUIRES_HMC"
  | .batchWidthOutOfRange _ _ _ _ => "TRACE_BATCH_WIDTH_OUT_OF_RANGE"
  | .elideLogProbRequiresHmc _ _ _ => "TRACE_ELIDE_LP_REQUIRES_HMC"
  | .arenaWriteConflict _ => "TRACE_ARENA_WRITE_CONFLICT"
  | .arenaMovedBuffer _ _ => "TRACE_ARENA_MOVED_BUFFER"
  | .arenaClobberedRead _ _ => "TRACE_ARENA_CLOBBERED_READ"
  | .emptyDiagConsumers _ _ => "TRACE_INVALID_DIAG_CONSUMERS"
  | .expectedSampleNode _ _ => "TRACE_EXPECTED_SAMPLE_NODE"
  | .expectedMeasureNode _ _ => "TRACE_EXPECTED_MEASURE_NODE"
  | .expectedDrawsNode _ _ => "TRACE_EXPECTED_DRAWS_NODE"
  | .unreachableLoweringNode _ _ => "TRACE_UNREACHABLE_LOWERING_NODE"
  | .finalPlanMismatch => "TRACE_FINAL_MISMATCH"

def TraceErr.describe : TraceErr → String
  | .badTraceSchema got =>
      ("unsupported trace schema '" ++ toString (got) ++ "'; expected '" ++ toString (expectedTraceSchema) ++ "'")
  | .invalidInitial e => ("initial plan rejected: " ++ toString (e.describe))
  | .invalidFinal e => ("final plan rejected: " ++ toString (e.describe))
  | .stepPlanErr idx rule e => ("step " ++ toString (idx) ++ " (" ++ toString (rule) ++ "): " ++ toString (e.describe))
  | .rewriteAfterLowering idx rule =>
      ("step " ++ toString (idx) ++ " (" ++ toString (rule) ++ "): plan rewrite cannot appear after lowering steps (enforces rewrite-before-lowering phase order)")
  | .noopRewrite idx rule =>
      ("step " ++ toString (idx) ++ " (" ++ toString (rule) ++ "): rewrite step made no change to nodes/outputs")
  | .stepWitnessMissing idx rule detail => ("step " ++ toString (idx) ++ " (" ++ toString (rule) ++ "): missing structural witness (" ++ toString (detail) ++ ")")
  | .hoistThetaDependent idx n =>
      ("step " ++ toString (idx) ++ " (HoistInvariant): node " ++ toString (n) ++ " marked ThetaDependent cannot be hoisted out of the density loop")
  | .unprovedPosGuard idx n fam =>
      ("step " ++ toString (idx) ++ " (HoistPosGuard): node " ++ toString (n) ++ " (" ++ toString (fam.toWire) ++ ") requires BOTH data_domain_proved=true and param_bijector_pos=true")
  | .stateDependentGuard idx n =>
      ("step " ++ toString (idx) ++ " (HoistGuard): node " ++ toString (n) ++ " has state_dependent=true; state-dependent gates break leapfrog time-reversibility")
  | .plateBatchRequiresHmc idx n k =>
      ("step " ++ toString (idx) ++ " (PlateBatch): sample node " ++ toString (n) ++ " uses kernel " ++ toString (k.toWire) ++ "; lockstep batching requires fixed-length Hmc")
  | .batchWidthOutOfRange idx n w k =>
      ("step " ++ toString (idx) ++ " (PlateBatch): sample node " ++ toString (n) ++ " batch_width=" ++ toString (w) ++ " must satisfy 1 <= batch_width <= n_chains (" ++ toString (k) ++ ")")
  | .elideLogProbRequiresHmc idx n k =>
      ("step " ++ toString (idx) ++ " (ElideInteriorLogProb): sample node " ++ toString (n) ++ " uses kernel " ++ toString (k.toWire) ++ "; interior log-prob elision requires fixed-length Hmc")
  | .arenaWriteConflict idx =>
      ("step " ++ toString (idx) ++ " (ArenaReuse): overlapping write-write or read-write buffer slices in ScratchArena")
  | .arenaMovedBuffer idx name =>
      ("step " ++ toString (idx) ++ " (ArenaReuse): live buffer '" ++ toString (name) ++ "' changed offset/len across steps (accidental moved-buffer drift)")
  | .arenaClobberedRead idx name =>
      ("step " ++ toString (idx) ++ " (ArenaReuse): buffer '" ++ toString (name) ++ "' was overwritten by an overlapping earlier ArenaReuse write before being read")
  | .emptyDiagConsumers idx n =>
      ("step " ++ toString (idx) ++ " (ShareDiag): draws node " ++ toString (n) ++ " requires non-empty list of non-empty distinct consumer names")
  | .expectedSampleNode idx n =>
      ("step " ++ toString (idx) ++ ": node " ++ toString (n) ++ " is not a Sample node in current plan")
  | .expectedMeasureNode idx n =>
      ("step " ++ toString (idx) ++ ": node " ++ toString (n) ++ " is not a Measure node in current plan")
  | .expectedDrawsNode idx n =>
      ("step " ++ toString (idx) ++ ": node " ++ toString (n) ++ " is not a Draws node in current plan")
  | .unreachableLoweringNode idx n =>
      ("step " ++ toString (idx) ++ ": lowering witness targets dead (output-unreachable) node " ++ toString (n))
  | .finalPlanMismatch =>
      "trace rejected: final plan after replaying all steps does not match trace.final"

/-- Direct DAG dependencies of one `PlanNode`. -/
def nodeDeps : PlanNode → List Nat
  | .target _ _ _ => []
  | .eliminate m _ _ _ _ => [m]
  | .fitTransport m _ _ => [m]
  | .pullback m tr _ => [m, tr]
  | .sample m _ _ => [m]
  | .pushForward d tr => [d, tr]
  | .bridgeLogZ m d _ => [m, d]
  | .basinEvidence m d _ _ => [m, d]

/-- Mark a list of node indices as reachable in `flags`. -/
def markReachable (flags : Array Bool) : List Nat → Array Bool
  | [] => flags
  | d :: ds =>
    let flags' := if d < flags.size then flags.set! d true else flags
    markReachable flags' ds

/-- Backward topological reachability pass from `plan.outputs` (exact in 1 pass since refs `< k`). -/
def reachableLoop (nodes : Array PlanNode) : Nat → Array Bool → Array Bool
  | 0, flags => flags
  | k + 1, flags =>
    let flags' :=
      if flags.getD k false then
        match nodes[k]? with
        | some node => markReachable flags (nodeDeps node)
        | none => flags
      else
        flags
    reachableLoop nodes k flags'

/-- Exact output-reachability bitvector for `plan.nodes`. -/
def reachableNodes (plan : InferencePlan) : Array Bool :=
  let init := markReachable (Array.replicate plan.nodes.size false) plan.outputs.toList
  reachableLoop plan.nodes plan.nodes.size init

/-- Count `PushForward` nodes in a plan (kernel-reducible). -/
def countPushForwards (plan : InferencePlan) : Nat :=
  (plan.nodes.toList.filter fun n => match n with | .pushForward _ _ => true | _ => false).length

/-- Count output-reachable nodes satisfying predicate `p`. -/
def countReachableIdx (n : Nat) (reach : Array Bool) (p : Nat → Bool) : Nat :=
  (List.range n).foldl (fun acc i => if reach.getD i false && p i then acc + 1 else acc) 0

/-- Count output-reachable `Eliminate` nodes. -/
def reachCountElim (plan : InferencePlan) : Nat :=
  let reach := reachableNodes plan
  countReachableIdx plan.nodes.size reach fun i =>
    match plan.nodes[i]? with
    | some (.eliminate _ _ _ _ _) => true
    | _ => false

/-- Count output-reachable `Pullback` nodes. -/
def reachCountPullback (plan : InferencePlan) (infos : Array NodeInfo) : Nat :=
  let reach := reachableNodes plan
  countReachableIdx infos.size reach fun i =>
    match infos[i]? with
    | some (.pullbackMeasure _ _ _ _ _ _ _ _ _) => true
    | _ => false

/-- Count output-reachable nested `Pullback` nodes (a `Pullback` whose parent is a `Pullback`). -/
def reachCountNestedPullback (plan : InferencePlan) (infos : Array NodeInfo) : Nat :=
  let reach := reachableNodes plan
  countReachableIdx infos.size reach fun i =>
    match infos[i]? with
    | some (.pullbackMeasure parentIdx _ _ _ _ _ _ _ _) =>
      match infos[parentIdx]? with
      | some (.pullbackMeasure _ _ _ _ _ _ _ _ _) => true
      | _ => false
    | _ => false

/-- Count output-reachable `BridgeLogZ` nodes evaluating a `Pullback` measure. -/
def reachCountFrozenBridge (plan : InferencePlan) (infos : Array NodeInfo) : Nat :=
  let reach := reachableNodes plan
  countReachableIdx infos.size reach fun i =>
    match infos[i]? with
    | some (.bridgeLogZ measureIdx _ _ _ _ _ _ _) =>
      match infos[measureIdx]? with
      | some (.pullbackMeasure _ _ _ _ _ _ _ _ _) => true
      | _ => false
    | _ => false

/-- Find any live previously-written buffer whose `(offset, len)` accidentally drifted. -/
def findMovedBuffer? (liveWritten : List ArenaBuffer) (buffers : List ArenaBuffer) : Option String :=
  (liveWritten.find? fun prev =>
    buffers.any fun b => b.name == prev.name && (b.offset != prev.offset || b.len != prev.len)).map (·.name)

/-- Persistent state threaded through `checkTraceStepsPrefix`. -/
structure TraceState where
  plan : InferencePlan
  infos : Array NodeInfo
  lowered : Bool
  liveWritten : List ArenaBuffer
  clobbered : List String
  deriving Inhabited

/-- Check a single chronological rewrite or lowering step against `st : TraceState`. -/
def checkTraceStep (stepIdx : Nat) (st : TraceState) (step : TraceStep) :
    Except TraceErr TraceState :=
  let cur := st.plan
  let curInfos := st.infos
  match step with
  | .eliminate after =>
    if st.lowered then
      .error (.rewriteAfterLowering stepIdx "Eliminate")
    else if after.nodes == cur.nodes && after.outputs == cur.outputs then
      .error (.noopRewrite stepIdx "Eliminate")
    else
      match checkRewrite cur after with
      | .error e => .error (.stepPlanErr stepIdx "Eliminate" e)
      | .ok _ =>
        if !(reachCountElim after > reachCountElim cur) then
          .error (.stepWitnessMissing stepIdx "Eliminate"
            "after plan did not add an output-reachable Eliminate node")
        else
          match checkPlan after with
          | .error e => .error (.stepPlanErr stepIdx "Eliminate" e)
          | .ok afterInfos => .ok { st with plan := after, infos := afterInfos }
  | .shearCompose after =>
    if st.lowered then
      .error (.rewriteAfterLowering stepIdx "ShearCompose")
    else if after.nodes == cur.nodes && after.outputs == cur.outputs then
      .error (.noopRewrite stepIdx "ShearCompose")
    else
      match checkRewrite cur after with
      | .error e => .error (.stepPlanErr stepIdx "ShearCompose" e)
      | .ok _ =>
        match checkPlan after with
        | .error e => .error (.stepPlanErr stepIdx "ShearCompose" e)
        | .ok afterInfos =>
          if !(reachCountNestedPullback after afterInfos > reachCountNestedPullback cur curInfos) then
            .error (.stepWitnessMissing stepIdx "ShearCompose"
              "after plan did not add an output-reachable composed nested Pullback")
          else if reachCountElim after != reachCountElim cur then
            .error (.stepWitnessMissing stepIdx "ShearCompose"
              "ShearCompose cannot add or remove output-reachable Eliminate nodes")
          else
            .ok { st with plan := after, infos := afterInfos }
  | .bridgeInFrozenCoords after =>
    if st.lowered then
      .error (.rewriteAfterLowering stepIdx "BridgeInFrozenCoords")
    else if after.nodes == cur.nodes && after.outputs == cur.outputs then
      .error (.noopRewrite stepIdx "BridgeInFrozenCoords")
    else
      match checkRewrite cur after with
      | .error e => .error (.stepPlanErr stepIdx "BridgeInFrozenCoords" e)
      | .ok _ =>
        match checkPlan after with
        | .error e => .error (.stepPlanErr stepIdx "BridgeInFrozenCoords" e)
        | .ok afterInfos =>
          if !(reachCountFrozenBridge after afterInfos > reachCountFrozenBridge cur curInfos) then
            .error (.stepWitnessMissing stepIdx "BridgeInFrozenCoords"
              "after plan did not add an output-reachable BridgeLogZ on a Pullback measure")
          else if reachCountElim after != reachCountElim cur then
            .error (.stepWitnessMissing stepIdx "BridgeInFrozenCoords"
              "BridgeInFrozenCoords cannot add or remove output-reachable Eliminate nodes")
          else
            .ok { st with plan := after, infos := afterInfos }
  | .pruneDeadPushForward after =>
    if st.lowered then
      .error (.rewriteAfterLowering stepIdx "PruneDeadPushForward")
    else if after.nodes == cur.nodes && after.outputs == cur.outputs then
      .error (.noopRewrite stepIdx "PruneDeadPushForward")
    else
      match checkRewrite cur after with
      | .error e => .error (.stepPlanErr stepIdx "PruneDeadPushForward" e)
      | .ok _ =>
        if !(countPushForwards after < countPushForwards cur) then
          .error (.stepWitnessMissing stepIdx "PruneDeadPushForward"
            "after plan did not strictly reduce PushForward count")
        else
          match checkPlan after with
          | .error e => .error (.stepPlanErr stepIdx "PruneDeadPushForward" e)
          | .ok afterInfos =>
            if reachCountPullback after afterInfos < reachCountPullback cur curInfos then
              .error (.stepWitnessMissing stepIdx "PruneDeadPushForward"
                "PruneDeadPushForward cannot delete output-reachable Pullback transports")
            else if reachCountElim after != reachCountElim cur then
              .error (.stepWitnessMissing stepIdx "PruneDeadPushForward"
                "PruneDeadPushForward cannot add or remove output-reachable Eliminate nodes")
            else
              .ok { st with plan := after, infos := afterInfos }
  | .hoistInvariant nodeIdx kind =>
    let reach := reachableNodes cur
    if !reach.getD nodeIdx false then
      .error (.unreachableLoweringNode stepIdx nodeIdx)
    else
      match curInfos[nodeIdx]? with
      | some info =>
        match info.asMeasureAt? nodeIdx with
        | none => .error (.expectedMeasureNode stepIdx nodeIdx)
        | some _ =>
          if kind == .thetaDependent then
            .error (.hoistThetaDependent stepIdx nodeIdx)
          else
            .ok { st with lowered := true }
      | none => .error (.expectedMeasureNode stepIdx nodeIdx)
  | .hoistPosGuard nodeIdx fam dataDom paramPos stateDep =>
    let reach := reachableNodes cur
    if !reach.getD nodeIdx false then
      .error (.unreachableLoweringNode stepIdx nodeIdx)
    else
      match curInfos[nodeIdx]? with
      | some info =>
        match info.asMeasureAt? nodeIdx with
        | none => .error (.expectedMeasureNode stepIdx nodeIdx)
        | some _ =>
          if stateDep then
            .error (.stateDependentGuard stepIdx nodeIdx)
          else if !(dataDom && paramPos) then
            .error (.unprovedPosGuard stepIdx nodeIdx fam)
          else
            .ok { st with lowered := true }
      | none => .error (.expectedMeasureNode stepIdx nodeIdx)
  | .plateBatch sampleNode width _ =>
    let reach := reachableNodes cur
    if !reach.getD sampleNode false then
      .error (.unreachableLoweringNode stepIdx sampleNode)
    else
      match cur.nodes[sampleNode]? with
      | some (.sample _ nChains kernel) =>
        if kernel != .hmc then
          .error (.plateBatchRequiresHmc stepIdx sampleNode kernel)
        else if width == 0 || width > nChains then
          .error (.batchWidthOutOfRange stepIdx sampleNode width nChains)
        else
          .ok { st with lowered := true }
      | _ => .error (.expectedSampleNode stepIdx sampleNode)
  | .elideInteriorLogProb sampleNode =>
    let reach := reachableNodes cur
    if !reach.getD sampleNode false then
      .error (.unreachableLoweringNode stepIdx sampleNode)
    else
      match cur.nodes[sampleNode]? with
      | some (.sample _ _ kernel) =>
        if kernel != .hmc then
          .error (.elideLogProbRequiresHmc stepIdx sampleNode kernel)
        else
          .ok { st with lowered := true }
      | _ => .error (.expectedSampleNode stepIdx sampleNode)
  | .hoistGuard sampleNode stateDep =>
    let reach := reachableNodes cur
    if !reach.getD sampleNode false then
      .error (.unreachableLoweringNode stepIdx sampleNode)
    else
      match cur.nodes[sampleNode]? with
      | some (.sample _ _ _) =>
        if stateDep then
          .error (.stateDependentGuard stepIdx sampleNode)
        else
          .ok { st with lowered := true }
      | _ => .error (.expectedSampleNode stepIdx sampleNode)
  | .arenaReuse buffers reads writes =>
    if !checkArenaStep buffers reads writes then
      .error (.arenaWriteConflict stepIdx)
    else
      match findMovedBuffer? st.liveWritten buffers.toList with
      | some moved => .error (.arenaMovedBuffer stepIdx moved)
      | none =>
        match reads.toList.find? fun r => st.clobbered.contains r with
        | some badRead => .error (.arenaClobberedRead stepIdx badRead)
        | none =>
          let bufs := buffers.toList
          let wBufs := writes.toList.filterMap (findBuffer? bufs)
          let newlyClobbered :=
            (st.liveWritten.filter fun prev =>
              wBufs.any fun w => w.name != prev.name && !slicesDisjoint w prev).map (·.name)
          let survivingLive :=
            st.liveWritten.filter fun prev =>
              wBufs.all fun w => w.name != prev.name && slicesDisjoint w prev
          let nextLive := survivingLive ++ wBufs
          let nextClobbered :=
            (st.clobbered ++ newlyClobbered).filter fun n => !writes.toList.contains n
          .ok { st with lowered := true, liveWritten := nextLive, clobbered := nextClobbered }
  | .shareDiag drawsNode consumers =>
    let reach := reachableNodes cur
    if !reach.getD drawsNode false then
      .error (.unreachableLoweringNode stepIdx drawsNode)
    else
      match curInfos[drawsNode]? with
      | some (.draws _ _ _ _ _ _ _ _ _ _) =>
        if consumers.isEmpty ||
           !(consumers.toList.all fun s => !s.isEmpty) ||
           !namesDistinct consumers.toList then
          .error (.emptyDiagConsumers stepIdx drawsNode)
        else
          .ok { st with lowered := true }
      | _ => .error (.expectedDrawsNode stepIdx drawsNode)

/-- Check trace steps `0 .. k-1` recursively. -/
def checkTraceStepsPrefix (steps : Array TraceStep) (init : TraceState) :
    Nat → Except TraceErr TraceState
  | 0 => .ok init
  | k + 1 => do
    let st ← checkTraceStepsPrefix steps init k
    match steps[k]? with
    | none => .ok st
    | some step => checkTraceStep k st step

/-- Structural semantic equality of two plans (ignoring uninterpreted `schedule`). -/
def planSemEq (a b : InferencePlan) : Bool :=
  a.schema == b.schema && a.nodes == b.nodes && a.outputs == b.outputs

/-- Top-level offline rewrite-trace checker (`0%` search / cost-modeling in Lean TCB). -/
def checkTrace (trace : RewriteTrace) : Except TraceErr (Array NormalizedOutput) := do
  if trace.schema != expectedTraceSchema then
    throw (.badTraceSchema trace.schema)
  let initInfos ← match checkPlan trace.initial with
    | .error e => throw (.invalidInitial e)
    | .ok infos => .ok infos
  let initSt : TraceState := {
    plan := trace.initial, infos := initInfos, lowered := false,
    liveWritten := [], clobbered := []
  }
  let finSt ← checkTraceStepsPrefix trace.steps initSt trace.steps.size
  if !planSemEq finSt.plan trace.final then
    throw .finalPlanMismatch
  let _ ← match checkPlan trace.final with
    | .error e => throw (.invalidFinal e)
    | .ok infos => .ok infos
  match normalizeOutputs finSt.infos finSt.plan.outputs with
  | .error e => throw (.invalidFinal e)
  | .ok norms => .ok norms


end NumenomicsPlan

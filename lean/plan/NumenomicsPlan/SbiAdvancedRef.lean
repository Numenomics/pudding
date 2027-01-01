import NumenomicsPlan.SbiDiffRef
import NumenomicsPlan.SbiMafRqsRef

/-!
# `NumenomicsPlan.SbiAdvancedRef` — Layer 2 Zero-Runtime-Cost Executable Admission Contracts for Wave 2B `Prism` Extensions

Pure, computable Lean 4 executable admission checkers, proved `Except.ok () ↔ Prop` / verdict `iff`
soundness theorems, and discrete algebraic identities modeling `MixtureBaseMafRqs`,
`HierarchicalFactorizedPrism`, and `PrismModelComparison` admission contracts,
with **zero Mathlib dependencies**:

*Scope note:* These theorems establish consistency between the executable checkers and their
explicit metadata predicates (plus exact discrete permutation invariance of integer-scaled sums).
Analytic normalization, diffeomorphism bijectivity, empirical calibration, and Bayes-factor accuracy
are downstream mathematical/empirical obligations outside this zero-Mathlib checker layer.

1. **`MixtureBaseMafRqs` Admission Contract (`checkMixtureBaseMafContract_sound`):**
   * Requires a valid `MafRqsGate`, `1 ≤ numCharts`, chart-weight length match, exact simplex sum
     (`simplexWeightScale = 10000`), positive latent scale attestation, and non-saturated per-point
     chart status.
2. **`HierarchicalFactorizedPrism` Admission Contract (`checkHierFactorizedContract_sound`,
   `hierLocalLogSum_perm`):**
   * Requires `NormalizedPosterior` families for both `q_pop` and `q_local`, family-specific
     dimension admissibility (enforcing `2 ≤ d ≤ 16` whenever either head is `.autoregressiveSpline`),
     chart-support match, non-saturated per-point status, weight-shared local head, and unscaled
     group-sum scoring (rejecting `1/J`-scaled loss at scoring time).
   * Proves **full arbitrary permutation invariance (`List.Perm`)** of the unscaled local
     log-density sum (`hierLocalLogSum_perm`).
3. **`PrismModelComparison` Admission & All-OOD Abstention Contract
   (`evalModelComparisonDecision_eq_oodAbstain_iff`,
    `evalModelComparisonDecision_eq_posteriorProbabilities_iff`):**
   * Uses parts-per-million scale (`ppmScale = 1000000`) matching the specification's `1e-6`
     probability floor, requires `2 ≤ K` models, positive sampling priors (`samplingPriorsPositive`),
     disjoint frozen calibration split, matching OOD-flag length, and exact simplex sum.
   * Proves exhaustive `iff` characterizations for both `oodAbstain` and `posteriorProbabilities`.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiAdvancedRef

open NumenomicsPlan.SbiDiffRef NumenomicsPlan.SbiMafRqsRef

/-! ## Part 1: `MixtureBaseMafRqs` Admission Contract -/

/-- Input record for the `MixtureBaseMafRqs` executable admission contract. -/
structure MixtureBaseMafInput where
  mafGate : MafRqsGateInput
  numCharts : Nat
  chartWeightsX10000 : List Nat
  allScalesPositive : Bool
  pointSaturatedOrEndpointRounded : Bool
  deriving DecidableEq, Repr, Inhabited

def MixtureBaseMafValid (input : MixtureBaseMafInput) : Prop :=
  MafRqsGateValid input.mafGate ∧
  1 ≤ input.numCharts ∧
  input.chartWeightsX10000.length = input.numCharts ∧
  sumNat input.chartWeightsX10000 = simplexWeightScale ∧
  input.allScalesPositive = true ∧
  input.pointSaturatedOrEndpointRounded = false

/-- Executable admission checker for `MixtureBaseMafRqs`. -/
def checkMixtureBaseMafContract (input : MixtureBaseMafInput) : Except String Unit :=
  match checkMafRqsGate input.mafGate with
  | .error e => .error e
  | .ok () =>
    if input.numCharts == 0 then
      .error "MIX_MAF_ZERO_CHARTS"
    else if input.chartWeightsX10000.length != input.numCharts then
      .error "MIX_MAF_CHART_LEN_MISMATCH"
    else if sumNat input.chartWeightsX10000 != simplexWeightScale then
      .error "MIX_MAF_BAD_CHART_WEIGHT_SUM"
    else if !input.allScalesPositive then
      .error "MIX_MAF_NONPOSITIVE_SCALE"
    else if input.pointSaturatedOrEndpointRounded then
      .error "MIX_MAF_POINT_SATURATED"
    else
      .ok ()

theorem checkMixtureBaseMafContract_sound (input : MixtureBaseMafInput) :
    checkMixtureBaseMafContract input = .ok () ↔ MixtureBaseMafValid input := by
  unfold checkMixtureBaseMafContract MixtureBaseMafValid
  cases hg : checkMafRqsGate input.mafGate with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    intro ⟨hvalid, _⟩
    have hok := (checkMafRqsGate_sound input.mafGate).mpr hvalid
    rw [hg] at hok
    cases hok
  | ok u =>
    have hgValid : MafRqsGateValid input.mafGate := (checkMafRqsGate_sound input.mafGate).mp hg
    by_cases hk0 : input.numCharts = 0
    · simp [hk0]
    · have hkpos : 1 ≤ input.numCharts := by omega
      by_cases hlen : input.chartWeightsX10000.length = input.numCharts
      · by_cases hsum : sumNat input.chartWeightsX10000 = simplexWeightScale
        · cases hsc : input.allScalesPositive
          · simp [hk0, hlen, hsum]
          · cases hsat : input.pointSaturatedOrEndpointRounded
            · simp [hgValid, hk0, hkpos, hlen, hsum]
            · simp [hk0, hlen, hsum]
        · simp [hk0, hlen, hsum]
      · simp [hk0, hlen]

theorem checkMixtureBaseMafContract_rejects_bad_weight_sum (input : MixtureBaseMafInput)
    (hbad : sumNat input.chartWeightsX10000 ≠ simplexWeightScale) :
    checkMixtureBaseMafContract input ≠ .ok () := by
  intro hok
  have hv := (checkMixtureBaseMafContract_sound input).mp hok
  exact hbad hv.2.2.2.1

/-! ## Part 2: `HierarchicalFactorizedPrism` Admission Contract & `List.Perm` Invariance -/

/-- Family-specific dimension admissibility: enforces the MAF dimension band `[2, 16]` whenever
`.autoregressiveSpline` is selected, and `1 ≤ dim` for other normalized families. -/
def familyDimAdmissible (family : SbiEstimatorFamily) (dim : Nat) : Bool :=
  match family with
  | .autoregressiveSpline => decide (mafMinDim ≤ dim && dim ≤ mafMaxDim)
  | _ => decide (1 ≤ dim)

/-- Input record for the two-level factorized multilevel admission contract. -/
structure HierFactorizedInput where
  popFamily : SbiEstimatorFamily
  localFamily : SbiEstimatorFamily
  popDim : Nat
  localDim : Nat
  numGroups : Nat
  popChartSupportMatches : Bool
  localChartSupportMatches : Bool
  pointSaturatedOrEndpointRounded : Bool
  scoringUsesUnscaledGroupSum : Bool
  weightSharedLocalHead : Bool
  deriving DecidableEq, Repr, Inhabited

def HierFactorizedValid (input : HierFactorizedInput) : Prop :=
  familyProvidesNormalizedPosterior input.popFamily = true ∧
  familyProvidesNormalizedPosterior input.localFamily = true ∧
  familyDimAdmissible input.popFamily input.popDim = true ∧
  familyDimAdmissible input.localFamily input.localDim = true ∧
  1 ≤ input.numGroups ∧
  input.popChartSupportMatches = true ∧
  input.localChartSupportMatches = true ∧
  input.pointSaturatedOrEndpointRounded = false ∧
  input.scoringUsesUnscaledGroupSum = true ∧
  input.weightSharedLocalHead = true

/-- Executable admission checker for `HierarchicalFactorizedPrism`. -/
def checkHierFactorizedContract (input : HierFactorizedInput) : Except String Unit :=
  if !familyProvidesNormalizedPosterior input.popFamily then
    .error "HIER_POP_NON_NORMALIZED"
  else if !familyProvidesNormalizedPosterior input.localFamily then
    .error "HIER_LOCAL_NON_NORMALIZED"
  else if !familyDimAdmissible input.popFamily input.popDim then
    .error "HIER_POP_DIM_INADMISSIBLE"
  else if !familyDimAdmissible input.localFamily input.localDim then
    .error "HIER_LOCAL_DIM_INADMISSIBLE"
  else if input.numGroups == 0 then
    .error "HIER_ZERO_GROUPS"
  else if !input.popChartSupportMatches || !input.localChartSupportMatches then
    .error "HIER_CHART_SUPPORT_MISMATCH"
  else if input.pointSaturatedOrEndpointRounded then
    .error "HIER_POINT_SATURATED"
  else if !input.scoringUsesUnscaledGroupSum then
    .error "HIER_SCALED_SCORE_BREAKS_NORMALIZATION"
  else if !input.weightSharedLocalHead then
    .error "HIER_LOCAL_NOT_WEIGHT_SHARED"
  else
    .ok ()

theorem checkHierFactorizedContract_sound (input : HierFactorizedInput) :
    checkHierFactorizedContract input = .ok () ↔ HierFactorizedValid input := by
  unfold checkHierFactorizedContract HierFactorizedValid
  cases hp : familyProvidesNormalizedPosterior input.popFamily
  · simp
  · cases hl : familyProvidesNormalizedPosterior input.localFamily
    · simp
    · cases hpd : familyDimAdmissible input.popFamily input.popDim
      · simp
      · cases hld : familyDimAdmissible input.localFamily input.localDim
        · simp
        · by_cases hj : input.numGroups = 0
          · simp [hj]
          · have hjPos : 1 ≤ input.numGroups := by omega
            cases hpc : input.popChartSupportMatches
            · simp [hj]
            · cases hlc : input.localChartSupportMatches
              · simp [hj]
              · cases hsat : input.pointSaturatedOrEndpointRounded
                · cases hun : input.scoringUsesUnscaledGroupSum
                  · simp [hj]
                  · cases hws : input.weightSharedLocalHead
                    · simp [hj]
                    · simp [hj, hjPos]
                · simp [hj]

theorem checkHierFactorizedContract_rejects_scaled_scoring (input : HierFactorizedInput)
    (hscaled : input.scoringUsesUnscaledGroupSum = false) :
    checkHierFactorizedContract input ≠ .ok () := by
  intro hok
  have hv := (checkHierFactorizedContract_sound input).mp hok
  unfold HierFactorizedValid at hv
  rw [hscaled] at hv
  exact Bool.false_ne_true hv.2.2.2.2.2.2.2.2.1

theorem checkHierFactorizedContract_rejects_maf_high_local_dim (input : HierFactorizedInput)
    (hfam : input.localFamily = .autoregressiveSpline)
    (hhigh : mafMaxDim < input.localDim) :
    checkHierFactorizedContract input ≠ .ok () := by
  intro hok
  have hv := (checkHierFactorizedContract_sound input).mp hok
  unfold HierFactorizedValid at hv
  have hdim := hv.2.2.2.1
  rw [hfam] at hdim
  unfold familyDimAdmissible at hdim
  have hle : input.localDim ≤ mafMaxDim := by
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hdim
    exact hdim.2
  omega

/-- Integer-scaled sum of local group log-densities `∑_j log q_local(θ_j | ψ, h_j)`. -/
def sumInt (xs : List Int) : Int :=
  xs.foldl (fun acc x => acc + x) 0

private theorem foldl_int_add_shift (xs : List Int) (a : Int) :
    xs.foldl (fun acc y => acc + y) a = a + xs.foldl (fun acc y => acc + y) 0 := by
  induction xs generalizing a with
  | nil => simp [List.foldl]
  | cons y ys ih =>
    simp only [List.foldl, Int.zero_add]
    rw [ih (a + y), ih y]
    omega

private theorem sumInt_cons (x : Int) (xs : List Int) :
    sumInt (x :: xs) = x + sumInt xs := by
  unfold sumInt
  simp only [List.foldl, Int.zero_add]
  exact foldl_int_add_shift xs x

/-- Full arbitrary group-permutation invariance (`List.Perm`) of the unscaled local group
log-density sum. -/
theorem hierLocalLogSum_perm {xs ys : List Int} (hperm : xs.Perm ys) :
    sumInt xs = sumInt ys := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    rw [sumInt_cons, sumInt_cons, ih]
  | swap x y l =>
    rw [sumInt_cons, sumInt_cons, sumInt_cons, sumInt_cons]
    omega
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

/-! ## Part 3: `PrismModelComparison` Admission & All-OOD Abstention Contract -/

/-- Parts-per-million simplex scale (`1000000 = 1.0`, minimum positive floor `1 = 1e-6`,
for `PrismModelComparison`). -/
def ppmWeightScale : Nat := 1000000

/-- Verdict emitted by `PrismModelComparison`. -/
inductive ModelComparisonVerdict where
  | posteriorProbabilities
  | oodAbstain
  | invalidContract
  deriving DecidableEq, Repr, Inhabited

/-- Input record for amortized `K`-model comparison admission (`probsPpm` sums to `1000000`
with every model ≥ `1` ppm (`1e-6`), positive sampling priors `ρ_k > 0`, and frozen disjoint
per-model conformal calibration split). -/
structure ModelComparisonInput where
  probsPpm : List Nat
  oodFlags : List Bool
  samplingPriorsPositive : Bool
  calSplitDisjointFrozen : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Every candidate model has strictly positive probability (`≥ 1` ppm = `1e-6`). -/
def allProbsPositive (ps : List Nat) : Bool :=
  ps.all (fun p => decide (0 < p))

/-- All candidate models flagged the observation as out-of-distribution (union-null combined
conformal p-value `max_k p_k < α_ood`). -/
def allModelsOod (flags : List Bool) : Bool :=
  !flags.isEmpty && flags.all (fun f => f)

def ModelComparisonContractValid (input : ModelComparisonInput) : Prop :=
  2 ≤ input.probsPpm.length ∧
  input.oodFlags.length = input.probsPpm.length ∧
  sumNat input.probsPpm = ppmWeightScale ∧
  allProbsPositive input.probsPpm = true ∧
  input.samplingPriorsPositive = true ∧
  input.calSplitDisjointFrozen = true

/-- Executable amortized model-comparison admission & OOD abstention policy. -/
def evalModelComparisonDecision (input : ModelComparisonInput) : ModelComparisonVerdict :=
  if input.probsPpm.length < 2 ||
     input.oodFlags.length != input.probsPpm.length ||
     sumNat input.probsPpm != ppmWeightScale ||
     !allProbsPositive input.probsPpm ||
     !input.samplingPriorsPositive ||
     !input.calSplitDisjointFrozen then
    .invalidContract
  else if allModelsOod input.oodFlags then
    .oodAbstain
  else
    .posteriorProbabilities

private theorem mcInvalidCond_eq_false_iff (input : ModelComparisonInput) :
    (input.probsPpm.length < 2 ||
     input.oodFlags.length != input.probsPpm.length ||
     sumNat input.probsPpm != ppmWeightScale ||
     !allProbsPositive input.probsPpm ||
     !input.samplingPriorsPositive ||
     !input.calSplitDisjointFrozen) = false ↔ ModelComparisonContractValid input := by
  unfold ModelComparisonContractValid
  by_cases hlen : input.probsPpm.length < 2
  · have hnotge : ¬ (2 ≤ input.probsPpm.length) := by omega
    simp [hlen, hnotge]
  · have hge : 2 ≤ input.probsPpm.length := by omega
    by_cases hflen : input.oodFlags.length = input.probsPpm.length
    · by_cases hsum : sumNat input.probsPpm = ppmWeightScale
      · cases hpos : allProbsPositive input.probsPpm
        · simp [hlen, hflen, hsum]
        · cases hpri : input.samplingPriorsPositive
          · simp [hlen, hflen, hsum]
          · cases hcal : input.calSplitDisjointFrozen
            · simp [hlen, hflen, hsum]
            · simp [hlen, hge, hflen, hsum]
      · simp [hlen, hflen, hsum]
    · simp [hlen, hflen]

/-- Exhaustive `iff` characterization of `oodAbstain`: emitted iff the admission contract is valid
AND every candidate model flags OOD. -/
theorem evalModelComparisonDecision_eq_oodAbstain_iff (input : ModelComparisonInput) :
    evalModelComparisonDecision input = .oodAbstain ↔
      (ModelComparisonContractValid input ∧ allModelsOod input.oodFlags = true) := by
  unfold evalModelComparisonDecision
  cases hinv : (input.probsPpm.length < 2 ||
     input.oodFlags.length != input.probsPpm.length ||
     sumNat input.probsPpm != ppmWeightScale ||
     !allProbsPositive input.probsPpm ||
     !input.samplingPriorsPositive ||
     !input.calSplitDisjointFrozen)
  · have hv : ModelComparisonContractValid input := (mcInvalidCond_eq_false_iff input).mp hinv
    cases hood : allModelsOod input.oodFlags
    · simp [hv]
    · simp [hv]
  · have hnv : ¬ ModelComparisonContractValid input := by
      intro hv
      have hf := (mcInvalidCond_eq_false_iff input).mpr hv
      rw [hinv] at hf
      cases hf
    simp [hnv]

/-- Exhaustive `iff` characterization of `posteriorProbabilities`: emitted iff the admission
contract is valid AND at least one candidate model is in-distribution. -/
theorem evalModelComparisonDecision_eq_posteriorProbabilities_iff (input : ModelComparisonInput) :
    evalModelComparisonDecision input = .posteriorProbabilities ↔
      (ModelComparisonContractValid input ∧ allModelsOod input.oodFlags = false) := by
  unfold evalModelComparisonDecision
  cases hinv : (input.probsPpm.length < 2 ||
     input.oodFlags.length != input.probsPpm.length ||
     sumNat input.probsPpm != ppmWeightScale ||
     !allProbsPositive input.probsPpm ||
     !input.samplingPriorsPositive ||
     !input.calSplitDisjointFrozen)
  · have hv : ModelComparisonContractValid input := (mcInvalidCond_eq_false_iff input).mp hinv
    cases hood : allModelsOod input.oodFlags
    · simp [hv]
    · simp [hv]
  · have hnv : ¬ ModelComparisonContractValid input := by
      intro hv
      have hf := (mcInvalidCond_eq_false_iff input).mpr hv
      rw [hinv] at hf
      cases hf
    simp [hnv]

/-- Rejects any model with zero probability (`0` ppm), preventing division-by-zero Bayes factors. -/
theorem evalModelComparisonDecision_rejects_zero_prob (input : ModelComparisonInput)
    (hzero : 0 ∈ input.probsPpm) :
    evalModelComparisonDecision input = .invalidContract := by
  have hfalse : allProbsPositive input.probsPpm = false := by
    cases h : allProbsPositive input.probsPpm with
    | false => rfl
    | true =>
      unfold allProbsPositive at h
      have hgt := of_decide_eq_true (List.all_eq_true.mp h 0 hzero)
      omega
  unfold evalModelComparisonDecision
  simp [hfalse]

end NumenomicsPlan.SbiAdvancedRef

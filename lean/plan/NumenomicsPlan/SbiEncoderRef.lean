import NumenomicsPlan.SbiDiffRef

/-!
# `NumenomicsPlan.SbiEncoderRef` — Layer 2 Zero-Runtime-Cost `Prism` Encoder, Admission & Training Guard Reference Checker

Pure, computable Lean 4 reference checkers + proved `Bool ↔ Prop` / `Except.ok () ↔ Prop`
soundness theorems modeling the `Prism` encoder, selection, and per-point chart admission rules,
with **zero Mathlib dependencies** so it compiles in seconds on stock Lean `v4.37.0`:

1. **Count-Aware Set Pooling Necessity (`maxNat_append_self`, `length_append_self_gt`):**
   * Proves formally that pure `max` pooling collapses replicated datasets `X` and `X ++ X`
     (`maxNat (xs ++ xs) = maxNat xs`), whereas explicit set cardinality strictly separates
     every non-empty dataset from its replication (`xs.length < (xs ++ xs).length`).
   * Proves exact permutation invariance (`sumNat_swap`, `maxNat_swap`) for adjacent swaps
     generating `S_n`.
2. **Paired Selection-Split Member Admission Gate (`checkPairedMemberAdmission`):**
   * Enforces the paired selection-split admission gate (`selN ≥ 16`, finite statistics,
     `meanGainX10000 ≥ 200` (`0.02` nats), and one-sided `zScoreX1000 > 1500` (`z > 1.5`))
     before admitting any newly learned member into the stacked portfolio.
3. **Proximal Group-Lasso Column Shrinkage (`groupSoftThreshold`):**
   * Proves exact sparsity (`groupSoftThreshold norm thresh = 0 ↔ norm ≤ thresh`) and
     non-expansive norm contraction (`groupSoftThreshold norm thresh ≤ norm`) for the
     first-layer column group-lasso step (replacing the scale-invariant sigmoid gate).
4. **Fail-Closed `AdamState` Skipped-Step Guard (`checkAdamSkippedSteps`):**
   * Fails closed when `totalSteps = 0` or skipped non-finite gradient
     steps exceed 1% (`skippedSteps * 100 > totalSteps`).
5. **Per-Point Support-Chart Domain Guard (`checkPointChartSafe`):**
   * Enforces per-point refusal when either clamping saturates OR floating-point
     sigmoid/exp rounds onto a boundary endpoint (`lo`/`hi`).

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiEncoderRef

open NumenomicsPlan.SbiDiffRef

/-! ## Part 1: Count-Aware Set Pooling Invariants (Why Max-Pooling Alone Fails on Variable-`N`) -/

/-- Maximum over a list of natural numbers (0 on empty list). -/
def maxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNat xs)

theorem maxNat_append (xs ys : List Nat) :
    maxNat (xs ++ ys) = max (maxNat xs) (maxNat ys) := by
  induction xs with
  | nil => simp [maxNat]
  | cons x xs ih =>
    simp only [List.cons_append, maxNat, ih, Nat.max_assoc]

/-- Pure max pooling is blind to sample-size replication: `X` and `X ++ X` produce identical
maxima, erasing posterior concentration information on variable-`N` tasks like `ddm_varn`. -/
theorem maxNat_append_self (xs : List Nat) :
    maxNat (xs ++ xs) = maxNat xs := by
  rw [maxNat_append, Nat.max_self]

/-- Explicit sample-count features (`n`, `log n`, `1/√n`) strictly separate every non-empty
dataset `X` from its replication `X ++ X`. -/
theorem length_append_self_gt (xs : List Nat) (hne : xs ≠ []) :
    xs.length < (xs ++ xs).length := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [List.length_append, List.length_cons]
    omega

/-- Adjacent-transposition invariance of `maxNat` (generators of permutation group `S_n`). -/
theorem maxNat_swap (a b : Nat) (xs : List Nat) :
    maxNat (a :: b :: xs) = maxNat (b :: a :: xs) := by
  simp only [maxNat, Nat.max_left_comm]

private theorem sumNat_cons_eq (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := by
  unfold sumNat
  simp only [List.foldl, Nat.zero_add]
  suffices h : ∀ a, xs.foldl (fun acc y => acc + y) a = a + xs.foldl (fun acc y => acc + y) 0 by
    exact h x
  induction xs with
  | nil => intro a; simp [List.foldl]
  | cons y ys ih =>
    intro a
    simp only [List.foldl, Nat.zero_add]
    rw [ih (a + y), ih y]
    omega

/-- Adjacent-transposition invariance of `sumNat` (generators of permutation group `S_n`). -/
theorem sumNat_swap (a b : Nat) (xs : List Nat) :
    sumNat (a :: b :: xs) = sumNat (b :: a :: xs) := by
  rw [sumNat_cons_eq, sumNat_cons_eq, sumNat_cons_eq, sumNat_cons_eq]
  omega

/-! ## Part 2: Paired Selection-Split Member Admission Gate (`checkPairedMemberAdmission`) -/

/-- Minimum held-out selection split size required for paired member admission. -/
def minPairedSelN : Nat := 16

/-- Minimum held-out NLL gain in `1e-4` nats (`200` = `0.02` nats, matching `portfolio.rs`). -/
def minMeanGainX10000 : Int := 200

/-- Minimum paired one-sided z-score in `1e-3` units (`1500` = `z > 1.5`). -/
def minPairedZScoreX1000 : Int := 1500

/-- Input record for paired selection-split admission of a candidate learned member. -/
structure PairedAdmissionInput where
  selN : Nat
  statsFinite : Bool
  meanGainX10000 : Int
  zScoreX1000 : Int
  deriving DecidableEq, Repr, Inhabited

def PairedAdmissionValid (input : PairedAdmissionInput) : Prop :=
  minPairedSelN ≤ input.selN ∧
  input.statsFinite = true ∧
  minMeanGainX10000 ≤ input.meanGainX10000 ∧
  minPairedZScoreX1000 < input.zScoreX1000

/-- Executable paired selection-split admission gate (replaces naive unconditional EM stacking). -/
def checkPairedMemberAdmission (input : PairedAdmissionInput) : Except String Unit :=
  if input.selN < minPairedSelN then
    .error "SBI_ADMIT_SEL_TOO_SMALL"
  else if !input.statsFinite then
    .error "SBI_ADMIT_NONFINITE_STATS"
  else if input.meanGainX10000 < minMeanGainX10000 then
    .error "SBI_ADMIT_GAIN_BELOW_MARGIN"
  else if input.zScoreX1000 ≤ minPairedZScoreX1000 then
    .error "SBI_ADMIT_ZSCORE_TOO_LOW"
  else
    .ok ()

theorem checkPairedMemberAdmission_sound (input : PairedAdmissionInput) :
    checkPairedMemberAdmission input = .ok () ↔ PairedAdmissionValid input := by
  unfold checkPairedMemberAdmission PairedAdmissionValid
  by_cases hn : input.selN < minPairedSelN
  · have hnotge : ¬ (minPairedSelN ≤ input.selN) := by omega
    simp [hn, hnotge]
  · have hge : minPairedSelN ≤ input.selN := by omega
    cases hfin : input.statsFinite
    · simp [hn]
    · by_cases hg : input.meanGainX10000 < minMeanGainX10000
      · have hnotg : ¬ (minMeanGainX10000 ≤ input.meanGainX10000) := by omega
        simp [hn, hg, hnotg]
      · have hgge : minMeanGainX10000 ≤ input.meanGainX10000 := by omega
        by_cases hz : input.zScoreX1000 ≤ minPairedZScoreX1000
        · have hnotz : ¬ (minPairedZScoreX1000 < input.zScoreX1000) := by omega
          simp [hn, hg, hz, hnotz]
        · have hzgt : minPairedZScoreX1000 < input.zScoreX1000 := by omega
          simp [hn, hge, hg, hgge, hz, hzgt]

theorem checkPairedMemberAdmission_rejects_nonfinite (input : PairedAdmissionInput)
    (hbad : input.statsFinite = false) :
    checkPairedMemberAdmission input ≠ .ok () := by
  intro hok
  have hv := (checkPairedMemberAdmission_sound input).mp hok
  unfold PairedAdmissionValid at hv
  rw [hbad] at hv
  exact Bool.false_ne_true hv.2.1

/-! ## Part 3: Proximal Group-Lasso Column Shrinkage (`groupSoftThreshold`) -/

/-- Integer-scaled proximal group-lasso norm shrinkage `max(0, norm - thresh)` applied to each
input column of the first-layer weight matrix `W_1`. -/
def groupSoftThreshold (colNorm thresh : Nat) : Nat :=
  colNorm - thresh

/-- Exact sparsity characterization: proximal group-lasso drives a noise-distractor input column
to exact zero iff its L2 norm is at or below the threshold `thresh`. -/
theorem groupSoftThreshold_zero_iff (colNorm thresh : Nat) :
    groupSoftThreshold colNorm thresh = 0 ↔ colNorm ≤ thresh := by
  unfold groupSoftThreshold
  omega

/-- Non-expansive contraction: proximal group-lasso never amplifies a column norm. -/
theorem groupSoftThreshold_le (colNorm thresh : Nat) :
    groupSoftThreshold colNorm thresh ≤ colNorm := by
  unfold groupSoftThreshold
  omega

/-- Zero penalty (`thresh = 0`, mandatory control arm) is the exact identity map. -/
theorem groupSoftThreshold_zero_thresh (colNorm : Nat) :
    groupSoftThreshold colNorm 0 = colNorm := by
  unfold groupSoftThreshold
  omega

/-! ## Part 4: Fail-Closed `AdamState` Skipped-Step Guard (`checkAdamSkippedSteps`) -/

/-- Maximum permitted skipped-step rate in percent (`1` = 1% of optimizer steps). -/
def maxSkippedStepPercent : Nat := 1

/-- Input record for the fail-closed `AdamState` skipped-step guard. -/
structure AdamSkipGuardInput where
  totalSteps : Nat
  skippedSteps : Nat
  deriving DecidableEq, Repr, Inhabited

def AdamSkipGuardValid (input : AdamSkipGuardInput) : Prop :=
  0 < input.totalSteps ∧
  input.skippedSteps * 100 ≤ input.totalSteps * maxSkippedStepPercent

/-- Executable fail-closed guard rejecting fits with zero steps or >1% non-finite skipped
optimizer steps (prevents silent training halt from `sqrt(0)` or NaN gradients). -/
def checkAdamSkippedSteps (input : AdamSkipGuardInput) : Except String Unit :=
  if input.totalSteps == 0 then
    .error "SBI_ADAM_ZERO_STEPS"
  else if input.skippedSteps * 100 > input.totalSteps * maxSkippedStepPercent then
    .error "SBI_ADAM_EXCESSIVE_SKIPPED_STEPS"
  else
    .ok ()

theorem checkAdamSkippedSteps_sound (input : AdamSkipGuardInput) :
    checkAdamSkippedSteps input = .ok () ↔ AdamSkipGuardValid input := by
  unfold checkAdamSkippedSteps AdamSkipGuardValid
  by_cases h0 : input.totalSteps = 0
  · simp [h0]
  · have hpos : 0 < input.totalSteps := Nat.pos_of_ne_zero h0
    by_cases hgt : input.skippedSteps * 100 > input.totalSteps * maxSkippedStepPercent
    · have hnotle : ¬ (input.skippedSteps * 100 ≤ input.totalSteps * maxSkippedStepPercent) := by omega
      simp [h0, hgt, hnotle]
    · have hle : input.skippedSteps * 100 ≤ input.totalSteps * maxSkippedStepPercent := by omega
      simp [h0, hpos, hgt, hle]

/-! ## Part 5: Per-Point Support-Chart Safety Guard (`checkPointChartSafe`) -/

/-- Per-point chart evaluation status (refusal is strictly per evaluated point, not whole-artifact). -/
structure PointChartEvalInput where
  thetaFinite : Bool
  clamped : Bool
  roundedToEndpoint : Bool
  deriving DecidableEq, Repr, Inhabited

def PointChartSafe (input : PointChartEvalInput) : Prop :=
  input.thetaFinite = true ∧
  input.clamped = false ∧
  input.roundedToEndpoint = false

def checkPointChartSafe (input : PointChartEvalInput) : Except String Unit :=
  if !input.thetaFinite then
    .error "SBI_CHART_NONFINITE_THETA"
  else if input.clamped then
    .error "SBI_CHART_CLAMP_SATURATED"
  else if input.roundedToEndpoint then
    .error "SBI_CHART_ENDPOINT_ROUNDED"
  else
    .ok ()

theorem checkPointChartSafe_sound (input : PointChartEvalInput) :
    checkPointChartSafe input = .ok () ↔ PointChartSafe input := by
  unfold checkPointChartSafe PointChartSafe
  cases h1 : input.thetaFinite
  · simp
  · cases h2 : input.clamped
    · cases h3 : input.roundedToEndpoint
      · simp
      · simp
    · simp

theorem checkPointChartSafe_rejects_endpoint_rounding (input : PointChartEvalInput)
    (hround : input.roundedToEndpoint = true) :
    checkPointChartSafe input ≠ .ok () := by
  intro hok
  have hv := (checkPointChartSafe_sound input).mp hok
  unfold PointChartSafe at hv
  rw [hround] at hv
  exact Bool.false_ne_true hv.2.2.symm

/-! ## Part 6: Two-Level `NestedSet` Wreath-Product Invariance & Defensive-Prior Non-Pruning -/

/-- Two-level nested sum across groups `j = 1..J` of variable-cardinality sets `N_j`. -/
def nestedSumNat (groups : List (List Nat)) : Nat :=
  sumNat (groups.map sumNat)

/-- Exact outer-group swap invariance (`S_J` generator) of `nestedSumNat`. -/
theorem nestedSumNat_swap_outer (g1 g2 : List Nat) (gs : List (List Nat)) :
    nestedSumNat (g1 :: g2 :: gs) = nestedSumNat (g2 :: g1 :: gs) := by
  unfold nestedSumNat
  simp only [List.map]
  exact sumNat_swap (sumNat g1) (sumNat g2) (gs.map sumNat)

/-- Exact inner-item swap invariance (`S_{N_j}` generator) of `nestedSumNat`. -/
theorem nestedSumNat_swap_inner (a b : Nat) (xs : List Nat) (gs : List (List Nat)) :
    nestedSumNat ((a :: b :: xs) :: gs) = nestedSumNat ((b :: a :: xs) :: gs) := by
  unfold nestedSumNat
  simp only [List.map, sumNat_swap a b xs]

/-- Negligible-member pruning predicate that ALWAYS retains `.defensivePrior` regardless of
whether its floor weight (`1e-4`) falls below the negligible threshold (`1e-2`), preventing
pruning from stripping the full-support defensive floor. -/
def keepMemberUnderPrune (minWeightX10000 : Nat) (m : WeightedMember) : Bool :=
  (m.family == .defensivePrior && 0 < m.weightX10000) ||
  decide (minWeightX10000 ≤ m.weightX10000)

/-- A positive-weight `.defensivePrior` member is ALWAYS retained after threshold pruning, even
when `m.weightX10000 < minWeightX10000` (e.g. `1 < 100` for `1e-4 < 1e-2`). -/
theorem prune_retains_defensivePrior (minWeightX10000 : Nat) (members : List WeightedMember)
    (m : WeightedMember) (hmem : m ∈ members)
    (hdef : m.family = .defensivePrior) (hpos : 0 < m.weightX10000) :
    m ∈ members.filter (keepMemberUnderPrune minWeightX10000) := by
  apply List.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  unfold keepMemberUnderPrune
  simp [hdef, hpos]

/-- Eligibility predicate for energy-score Frank-Wolfe weight refinement (`portfolio.rs`):
only members with positive EM log-score weight (`wNllX10000 > 0`) or `.defensivePrior` may
receive positive refined weight, preventing low-density unimodal heads (e.g. `LinearGaussian`
on multimodal `slcp`) from re-entering the portfolio and injecting dead-center draws. -/
def esRefineEligible (m : WeightedMember) : Bool :=
  (m.family == .defensivePrior) || decide (0 < m.weightX10000)

/-- Any non-defensive member assigned zero weight by EM log-score stacking is strictly excluded
from ES Frank-Wolfe refinement. -/
theorem esRefineEligible_rejects_zero_nll_nonDefensive (m : WeightedMember)
    (hnotdef : m.family ≠ .defensivePrior) (hzero : m.weightX10000 = 0) :
    esRefineEligible m = false := by
  unfold esRefineEligible
  have h1 : (m.family == .defensivePrior) = false := beq_false_of_ne hnotdef
  simp [h1, hzero]

end NumenomicsPlan.SbiEncoderRef

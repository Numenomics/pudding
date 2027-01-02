/-!
# `NumenomicsPlan.SbiMaskCondRef` — Layer 2 Zero-Mathlib Contracts for Schur-Complement Conditioning, Missingness-Mask Invariance, and Arbitrary-Conditioning Admission

Pure, computable Lean 4 discrete algebraic theorems and declared-metadata admission checkers with
**zero Mathlib dependencies** and zero module imports, formalizing four invariants for
missing-observation and arbitrary-conditioning (`p(u_T | u_C)`) SBI:

1. **Part 1 — Exact Integer 2×2 Schur-Complement Completion & Shrinkage Positivity:**
   Proves the exact integer block-Gaussian completion identity
   `a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2) * y^2`
   (`quadForm2x2_schur_completion`), strict positive-definiteness from positive diagonal `a > 0`
   and positive Schur complement `a*c - b^2 > 0` (`quadForm2x2_pos_of_schur`), the discrete
   variational lower bound `(a*c - b^2)*y^2 ≤ a * Q(x, y)` (`schur_variational_lb`), and strict
   positivity of convex shrinkage diagonal entries `(M - α)*d + α*τ > 0`
   (`shrinkage_diag_strict_pos`).
2. **Part 2 — Exact Missingness-Mask Invariance (Zero Unobserved-Coordinate Leakage):**
   Defines observed-only `maskedDot` and `maskedSum` skipping every index with `mask_i = false`,
   proving exact invariance under arbitrary replacement or corruption of unobserved coordinates
   (`maskedDot_invariant_on_missing`, `maskedSum_invariant_on_missing`), permutation invariance
   of paired `(mask, weight, value)` aggregation (`maskedDotPairs_perm`), and count bounds
   (`maskedCount_le_length`, `maskedCount_pos_of_true`).
3. **Part 3 — Arbitrary-Conditioning Partition `(T, C)` Disjointness & Cardinality:**
   Defines boolean mask disjointness (`disjointMasks`) and proves its exact index-wise
   characterization (`disjointMasks_iff`), symmetry (`disjointMasks_symm`), and cardinality bound
   `maskedCount T + maskedCount C ≤ T.length` (`disjointMasks_count_le`).
4. **Part 4 — Declared Metadata Admission Checker for Arbitrary Conditioning (`checkMaskCondContract`):**
   Audits declared partition masks, `Train`-only joint covariance fit, positive shrinkage,
   observed-only encoder masking, and capability typing (`NormalizedPosterior` vs.
   `PosteriorSampler`), proving `Except.ok () ↔ Prop` soundness (`checkMaskCondContract_sound`)
   and targeted rejection theorems for overlapping `(T, C)` masks, empty target masks, and
   non-bijective token-diffusion models claiming `NormalizedPosterior`.

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiMaskCondRef

/-! ## Part 1: Exact Integer 2×2 Schur-Complement Completion & Shrinkage Positivity -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have hn : 0 < -x := by omega
    have hmul : 0 < (-x) * (-x) := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Exact integer 2×2 quadratic form `a*x^2 + 2*b*x*y + c*y^2`. -/
def quadForm2x2 (a b c x y : Int) : Int :=
  a * (x * x) + 2 * b * x * y + c * (y * y)

/-- Exact integer Schur-complement completion identity for a 2×2 symmetric matrix `[[a, b], [b, c]]`:
`a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2`. -/
theorem quadForm2x2_schur_completion (a b c x y : Int) :
    a * quadForm2x2 a b c x y =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  unfold quadForm2x2
  have hLHS : a * (a * (x * x) + 2 * b * x * y + c * (y * y)) =
      a * (a * (x * x)) + a * (2 * b * x * y) + a * (c * (y * y)) := by
    rw [Int.mul_add, Int.mul_add]
  have hSq : (a * x + b * y) * (a * x + b * y) =
      (a * x) * (a * x) + 2 * ((a * x) * (b * y)) + (b * y) * (b * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (b * y) * (a * x) = (a * x) * (b * y) := Int.mul_comm _ _
    rw [hc]; omega
  have hT1 : (a * x) * (a * x) = a * (a * (x * x)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc a x x]
  have hT2 : 2 * ((a * x) * (b * y)) = a * (2 * b * x * y) := by
    have p1 : (a * x) * (b * y) = a * (b * x * y) := by
      rw [Int.mul_assoc a x (b * y), ← Int.mul_assoc x b y, Int.mul_comm x b, Int.mul_assoc b x y]
    have p2 : 2 * (a * (b * x * y)) = a * (2 * (b * x * y)) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
    have p3 : 2 * (b * x * y) = 2 * b * x * y := by
      rw [← Int.mul_assoc 2 (b * x) y, ← Int.mul_assoc 2 b x]
    rw [p1, p2, p3]
  have hT3 : (b * y) * (b * y) = (b * b) * (y * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y b y, Int.mul_comm y b, Int.mul_assoc b y y, ← Int.mul_assoc]
  have hT4 : (a * c - b * b) * (y * y) = a * (c * (y * y)) - (b * b) * (y * y) := by
    rw [Int.sub_mul, Int.mul_assoc a c (y * y)]
  rw [hLHS, hSq, hT1, hT2, hT3, hT4]
  omega

/-- Strict positive-definiteness of a 2×2 integer symmetric matrix from positive pivot `a > 0`
and positive Schur complement `a*c - b^2 > 0`. -/
theorem quadForm2x2_pos_of_schur (a b c x y : Int)
    (ha : 0 < a) (hSchur : 0 < a * c - b * b) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < quadForm2x2 a b c x y := by
  have hComp := quadForm2x2_schur_completion a b c x y
  have hProdPos : 0 < a * quadForm2x2 a b c x y := by
    rw [hComp]
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by rcases hnz with h | h; exact h; exact False.elim (h rfl)
      have hax : a * x ≠ 0 := by
        intro h0
        have hpos : 0 < a * (x * x) := Int.mul_pos ha (int_sq_pos_of_ne_zero hx)
        have hsq0 : (a * x) * (a * x) = 0 := by rw [h0]; simp
        have hrel : (a * x) * (a * x) = a * (a * (x * x)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc a x x]
        have hpos2 : 0 < a * (a * (x * x)) := Int.mul_pos ha hpos
        omega
      have hsqPos : 0 < (a * x + b * 0) * (a * x + b * 0) := by
        simpa using int_sq_pos_of_ne_zero hax
      simp only [Int.mul_zero, Int.add_zero] at hsqPos ⊢
      exact hsqPos
    · have hy2 : 0 < y * y := int_sq_pos_of_ne_zero hy
      have hterm2 : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hSchur hy2
      have hterm1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg _
      omega
  by_cases hq : 0 < quadForm2x2 a b c x y
  · exact hq
  · have hle : quadForm2x2 a b c x y ≤ 0 := by omega
    have hmul : a * quadForm2x2 a b c x y ≤ a * 0 := Int.mul_le_mul_of_nonneg_left hle (by omega)
    simp only [Int.mul_zero] at hmul
    omega

/-- Discrete variational lower bound: for any `x`, the scaled Schur-complement energy
`(a*c - b^2) * y^2` is a lower bound on `a * quadForm2x2 a b c x y`. -/
theorem schur_variational_lb (a b c x y : Int) :
    (a * c - b * b) * (y * y) ≤ a * quadForm2x2 a b c x y := by
  rw [quadForm2x2_schur_completion]
  have hsq : 0 ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg _
  omega

/-- Strict positivity of convex shrinkage diagonal entries `(M - α)*d + α*τ` for shrinkage weight
`0 < α ≤ M`, non-negative empirical variance `0 ≤ d`, and strictly positive target variance `0 < τ`. -/
theorem shrinkage_diag_strict_pos (M alpha d tau : Int)
    (hAlphaPos : 0 < alpha) (hAlphaLe : alpha ≤ M) (hD : 0 ≤ d) (hTau : 0 < tau) :
    0 < (M - alpha) * d + alpha * tau := by
  have h1 : 0 ≤ (M - alpha) * d := Int.mul_nonneg (by omega) hD
  have h2 : 0 < alpha * tau := Int.mul_pos hAlphaPos hTau
  omega

/-! ## Part 2: Exact Missingness-Mask Invariance (Zero Unobserved-Coordinate Leakage) -/

/-- Observed-only dot product: accumulates `w_i * x_i` strictly when `mask_i = true`, never
reading or multiplying `x_i` when `mask_i = false`. -/
def maskedDot : List Bool → List Int → List Int → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | true :: ms, w :: ws, x :: xs => w * x + maskedDot ms ws xs
  | false :: ms, _ :: ws, _ :: xs => maskedDot ms ws xs

/-- Observed-only sum: accumulates `x_i` strictly when `mask_i = true`. -/
def maskedSum : List Bool → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | true :: ms, x :: xs => x + maskedSum ms xs
  | false :: ms, _ :: xs => maskedSum ms xs

/-- Count of observed (`true`) entries in a boolean mask. -/
def maskedCount : List Bool → Nat
  | [] => 0
  | true :: ms => 1 + maskedCount ms
  | false :: ms => maskedCount ms

/-- Pointwise agreement of two vectors `x` and `x'` on every coordinate marked `true` in `mask`. -/
def AgreeOnMask : List Bool → List Int → List Int → Prop
  | [], _, _ => True
  | _, [], _ => True
  | _, _, [] => True
  | true :: ms, x :: xs, x' :: xs' => x = x' ∧ AgreeOnMask ms xs xs'
  | false :: ms, _ :: xs, _ :: xs' => AgreeOnMask ms xs xs'

/-- Exact missingness invariance for `maskedDot`: arbitrary replacement or corruption of any
coordinate with `mask_i = false` leaves `maskedDot` identically unchanged. -/
theorem maskedDot_invariant_on_missing :
    ∀ (mask : List Bool) (w x x' : List Int),
      x.length = x'.length →
      AgreeOnMask mask x x' →
      maskedDot mask w x = maskedDot mask w x'
  | [], _, _, _, _, _ => by simp [maskedDot]
  | _ :: _, [], _, _, _, _ => by simp [maskedDot]
  | _ :: _, _ :: _, [], [], _, _ => by simp [maskedDot]
  | _ :: _, _ :: _, _ :: _, [], hLen, _ => by simp at hLen
  | _ :: _, _ :: _, [], _ :: _, hLen, _ => by simp at hLen
  | true :: ms, wi :: ws, xi :: xs, xi' :: xs', hLen, hAgree => by
    have hLen' : xs.length = xs'.length := by simpa using hLen
    rcases hAgree with ⟨hEq, hRest⟩
    simp only [maskedDot, hEq]
    rw [maskedDot_invariant_on_missing ms ws xs xs' hLen' hRest]
  | false :: ms, _ :: ws, _ :: xs, _ :: xs', hLen, hAgree => by
    have hLen' : xs.length = xs'.length := by simpa using hLen
    simp only [maskedDot]
    exact maskedDot_invariant_on_missing ms ws xs xs' hLen' hAgree

/-- Exact missingness invariance for `maskedSum`: arbitrary replacement of unobserved coordinates
leaves `maskedSum` identically unchanged. -/
theorem maskedSum_invariant_on_missing :
    ∀ (mask : List Bool) (x x' : List Int),
      x.length = x'.length →
      AgreeOnMask mask x x' →
      maskedSum mask x = maskedSum mask x'
  | [], _, _, _, _ => by simp [maskedSum]
  | _ :: _, [], [], _, _ => by simp [maskedSum]
  | _ :: _, _ :: _, [], hLen, _ => by simp at hLen
  | _ :: _, [], _ :: _, hLen, _ => by simp at hLen
  | true :: ms, xi :: xs, xi' :: xs', hLen, hAgree => by
    have hLen' : xs.length = xs'.length := by simpa using hLen
    rcases hAgree with ⟨hEq, hRest⟩
    simp only [maskedSum, hEq]
    rw [maskedSum_invariant_on_missing ms xs xs' hLen' hRest]
  | false :: ms, _ :: xs, _ :: xs', hLen, hAgree => by
    have hLen' : xs.length = xs'.length := by simpa using hLen
    simp only [maskedSum]
    exact maskedSum_invariant_on_missing ms xs xs' hLen' hAgree

/-- Paired observed-only aggregation for unordered sets with missing tokens. -/
def maskedDotPairs : List (Bool × Int × Int) → Int
  | [] => 0
  | (true, w, x) :: rest => w * x + maskedDotPairs rest
  | (false, _, _) :: rest => maskedDotPairs rest

/-- Exact permutation invariance of observed-only masked aggregation on unordered sets. -/
theorem maskedDotPairs_perm {xs ys : List (Bool × Int × Int)} (h : List.Perm xs ys) :
    maskedDotPairs xs = maskedDotPairs ys := by
  induction h with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨m, w, x⟩
    cases m <;> simp [maskedDotPairs, ih]
  | swap p q l =>
    rcases p with ⟨m1, w1, x1⟩
    rcases q with ⟨m2, w2, x2⟩
    cases m1 <;> cases m2 <;> simp [maskedDotPairs] <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem maskedCount_le_length : ∀ mask : List Bool, maskedCount mask ≤ mask.length
  | [] => by simp [maskedCount]
  | true :: ms => by
    have ih := maskedCount_le_length ms
    simp only [maskedCount, List.length_cons]; omega
  | false :: ms => by
    have ih := maskedCount_le_length ms
    simp only [maskedCount, List.length_cons]; omega

theorem maskedCount_pos_of_true : ∀ mask : List Bool, true ∈ mask → 0 < maskedCount mask
  | [], h => by simp at h
  | true :: _, _ => by simp only [maskedCount]; omega
  | false :: ms, h => by
    simp only [List.mem_cons, Bool.true_eq_false, false_or] at h
    simp only [maskedCount]
    exact maskedCount_pos_of_true ms h

/-! ## Part 3: Arbitrary-Conditioning Partition `(T, C)` Disjointness & Cardinality -/

/-- Exact disjointness predicate for equal-length target and conditioning boolean masks. -/
def disjointMasks : List Bool → List Bool → Bool
  | [], [] => true
  | true :: _, true :: _ => false
  | _ :: ts, _ :: cs => disjointMasks ts cs
  | _, _ => false

/-- Returns `true` iff at least one coordinate in the boolean mask is selected (`true`). -/
def hasAnyTrue : List Bool → Bool
  | [] => false
  | true :: _ => true
  | false :: ms => hasAnyTrue ms

theorem disjointMasks_iff :
    ∀ (t c : List Bool),
      disjointMasks t c = true ↔
        t.length = c.length ∧
        ∀ (i : Nat) (ht : i < t.length) (hc : i < c.length), ¬ (t[i] = true ∧ c[i] = true)
  | [], [] => by
    simp [disjointMasks]
  | [], _ :: _ => by
    simp [disjointMasks]
  | _ :: _, [] => by
    simp [disjointMasks]
  | tb :: ts, cb :: cs => by
    cases tb <;> cases cb
    · simp only [disjointMasks, List.length_cons, Nat.add_right_cancel_iff]
      rw [disjointMasks_iff ts cs]
      constructor
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun i ht hc => ?_⟩
        cases i with
        | zero => simp
        | succ k => exact hAll k (by simpa using ht) (by simpa using hc)
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun k ht hc => hAll (k + 1) (by simpa using ht) (by simpa using hc)⟩
    · simp only [disjointMasks, List.length_cons, Nat.add_right_cancel_iff]
      rw [disjointMasks_iff ts cs]
      constructor
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun i ht hc => ?_⟩
        cases i with
        | zero => simp
        | succ k => exact hAll k (by simpa using ht) (by simpa using hc)
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun k ht hc => hAll (k + 1) (by simpa using ht) (by simpa using hc)⟩
    · simp only [disjointMasks, List.length_cons, Nat.add_right_cancel_iff]
      rw [disjointMasks_iff ts cs]
      constructor
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun i ht hc => ?_⟩
        cases i with
        | zero => simp
        | succ k => exact hAll k (by simpa using ht) (by simpa using hc)
      · rintro ⟨hLen, hAll⟩
        refine ⟨hLen, fun k ht hc => hAll (k + 1) (by simpa using ht) (by simpa using hc)⟩
    · simp only [disjointMasks, Bool.false_eq_true, false_iff]
      rintro ⟨_, hAll⟩
      exact hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) ⟨rfl, rfl⟩

theorem disjointMasks_symm : ∀ (t c : List Bool), disjointMasks t c = disjointMasks c t
  | [], [] => rfl
  | [], cb :: _ => by cases cb <;> rfl
  | tb :: _, [] => by cases tb <;> rfl
  | tb :: ts, cb :: cs => by
    cases tb <;> cases cb <;> simp [disjointMasks, disjointMasks_symm ts cs]

theorem disjointMasks_count_le :
    ∀ (t c : List Bool), disjointMasks t c = true →
      maskedCount t + maskedCount c ≤ t.length
  | [], [], _ => by simp [maskedCount]
  | [], _ :: _, h => by simp [disjointMasks] at h
  | _ :: _, [], h => by simp [disjointMasks] at h
  | tb :: ts, cb :: cs, h => by
    cases tb <;> cases cb
    · have ih := disjointMasks_count_le ts cs (by simpa [disjointMasks] using h)
      simp only [maskedCount, List.length_cons]; omega
    · have ih := disjointMasks_count_le ts cs (by simpa [disjointMasks] using h)
      simp only [maskedCount, List.length_cons]; omega
    · have ih := disjointMasks_count_le ts cs (by simpa [disjointMasks] using h)
      simp only [maskedCount, List.length_cons]; omega
    · simp [disjointMasks] at h

/-! ## Part 4: Declared Metadata Admission Checker for Arbitrary Conditioning & Missingness -/

inductive MaskCondMethodKind where
  | schurResidualMaskedFlow
  | maskedAutoregressiveFlow
  | tokenDiffusionSimformer
  deriving DecidableEq, Repr, Inhabited

inductive MaskCondCapability where
  | normalizedPosterior
  | posteriorSampler
  deriving DecidableEq, Repr, Inhabited

structure MaskCondContractInput where
  totalDim : Nat
  targetMask : List Bool
  condMask : List Bool
  stage0JointFitSplitIsTrain : Bool
  stage0ShrinkagePos : Bool
  encoderIgnoresUnobserved : Bool
  method : MaskCondMethodKind
  claimedCapability : MaskCondCapability
  deriving DecidableEq, Repr, Inhabited

def MaskCondContractValid (input : MaskCondContractInput) : Prop :=
  1 ≤ input.totalDim ∧
  input.targetMask.length = input.totalDim ∧
  input.condMask.length = input.totalDim ∧
  disjointMasks input.targetMask input.condMask = true ∧
  hasAnyTrue input.targetMask = true ∧
  input.stage0JointFitSplitIsTrain = true ∧
  input.stage0ShrinkagePos = true ∧
  input.encoderIgnoresUnobserved = true ∧
  (input.method = .tokenDiffusionSimformer → input.claimedCapability = .posteriorSampler)

def checkMaskCondContract (input : MaskCondContractInput) : Except String Unit :=
  if input.totalDim == 0 then
    .error "MASK_COND_ZERO_TOTAL_DIM"
  else if input.targetMask.length != input.totalDim then
    .error "MASK_COND_TARGET_LEN_MISMATCH"
  else if input.condMask.length != input.totalDim then
    .error "MASK_COND_COND_LEN_MISMATCH"
  else if !disjointMasks input.targetMask input.condMask then
    .error "MASK_COND_OVERLAPPING_TARGET_AND_COND"
  else if !hasAnyTrue input.targetMask then
    .error "MASK_COND_EMPTY_TARGET"
  else if !input.stage0JointFitSplitIsTrain then
    .error "MASK_COND_STAGE0_SPLIT_LEAKAGE"
  else if !input.stage0ShrinkagePos then
    .error "MASK_COND_STAGE0_NONPOS_SHRINKAGE"
  else if !input.encoderIgnoresUnobserved then
    .error "MASK_COND_UNOBSERVED_LEAKAGE"
  else if input.method == .tokenDiffusionSimformer && input.claimedCapability != .posteriorSampler then
    .error "MASK_COND_SIMFORMER_MUST_BE_SAMPLER"
  else
    .ok ()

theorem checkMaskCondContract_sound (input : MaskCondContractInput) :
    checkMaskCondContract input = .ok () ↔ MaskCondContractValid input := by
  unfold checkMaskCondContract MaskCondContractValid
  cases hdim : input.totalDim with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq,
      not_false_eq_true, true_and]
    by_cases htlen : input.targetMask.length = n + 1
    · by_cases hclen : input.condMask.length = n + 1
      · cases hdisj : disjointMasks input.targetMask input.condMask <;>
          cases hany : hasAnyTrue input.targetMask <;>
          cases htr : input.stage0JointFitSplitIsTrain <;>
          cases hsh : input.stage0ShrinkagePos <;>
          cases hign : input.encoderIgnoresUnobserved <;>
          cases hm : input.method <;>
          cases hc : input.claimedCapability <;>
          simp [htlen, hclen]
      · simp [htlen, hclen]
    · simp [htlen]

theorem checkMaskCondContract_rejects_overlap (input : MaskCondContractInput)
    (hOverlap : disjointMasks input.targetMask input.condMask = false) :
    checkMaskCondContract input ≠ .ok () := by
  intro h
  have hv := (checkMaskCondContract_sound input).mp h
  unfold MaskCondContractValid at hv
  rw [hOverlap] at hv
  cases hv.2.2.2.1

theorem checkMaskCondContract_rejects_empty_target (input : MaskCondContractInput)
    (hEmpty : hasAnyTrue input.targetMask = false) :
    checkMaskCondContract input ≠ .ok () := by
  intro h
  have hv := (checkMaskCondContract_sound input).mp h
  unfold MaskCondContractValid at hv
  rw [hEmpty] at hv
  cases hv.2.2.2.2.1

theorem checkMaskCondContract_rejects_simformer_normalized (input : MaskCondContractInput)
    (hm : input.method = .tokenDiffusionSimformer)
    (hc : input.claimedCapability = .normalizedPosterior) :
    checkMaskCondContract input ≠ .ok () := by
  intro h
  have hv := (checkMaskCondContract_sound input).mp h
  unfold MaskCondContractValid at hv
  have hcap := hv.2.2.2.2.2.2.2.2 hm
  rw [hc] at hcap
  cases hcap

end NumenomicsPlan.SbiMaskCondRef

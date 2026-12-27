import NumenomicsPPL.FpRewrite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tail-stable forms of the multi-dimensional bijectors

Each bijector in the Numenomics runtime has a textbook form that loses precision in the
tails, through `1 - tanh² u`, `1 - sigmoid u` or `stick / (1 - stick)`. This file proves
that the stable replacements compute the same real functions.

As in `NumenomicsPPL.FpRewrite`, all statements concern real numbers. Rounding, underflow
and non-finite machine inputs are outside this semantics. In particular `0 < sech u` does
not say that the machine value of `sech u` is nonzero for every finite input.
-/

noncomputable section

open Matrix

namespace NumenomicsPPL

/-! ## CholCorr: hyperbolic secant without `1 - tanh² u` -/

/-- Hyperbolic secant with nonpositive exponents only. -/
def sech (u : ℝ) : ℝ := 2 * Real.exp (-|u|) / (1 + Real.exp (-2 * |u|))

/-- Logarithm of `sech`, finite wherever `|u|` is. -/
def logSech (u : ℝ) : ℝ := Real.log 2 - |u| - log1p (Real.exp (-2 * |u|))

theorem sech_pos (u : ℝ) : 0 < sech u := by
  unfold sech
  positivity

theorem sech_eq_inv_cosh (u : ℝ) : sech u = (Real.cosh u)⁻¹ := by
  have h : Real.exp (-2 * |u|) = Real.exp (-|u|) * Real.exp (-|u|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp |u| * Real.exp (-|u|) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← Real.cosh_abs, Real.cosh_eq, sech, h, inv_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * h1

theorem sech_sq_eq_one_sub_tanh_sq (u : ℝ) : (sech u) ^ 2 = 1 - (Real.tanh u) ^ 2 := by
  have hc := (Real.cosh_pos u).ne'
  rw [sech_eq_inv_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -Real.cosh_sq_sub_sinh_sq u

theorem sqrt_one_sub_tanh_sq_eq_sech (u : ℝ) :
    Real.sqrt (1 - (Real.tanh u) ^ 2) = sech u := by
  rw [← sech_sq_eq_one_sub_tanh_sq, Real.sqrt_sq (sech_pos u).le]

theorem logSech_eq_log_sech (u : ℝ) : logSech u = Real.log (sech u) := by
  rw [sech, Real.log_div (by positivity) (by positivity),
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, logSech, log1p]
  ring

theorem two_logSech_eq_log_one_sub_tanh_sq (u : ℝ) :
    2 * logSech u = Real.log (1 - (Real.tanh u) ^ 2) := by
  rw [← sech_sq_eq_one_sub_tanh_sq, Real.log_pow, logSech_eq_log_sech]
  norm_num

theorem hasDerivAt_sech (u : ℝ) : HasDerivAt sech (-Real.tanh u * sech u) u := by
  have hc := (Real.cosh_pos u).ne'
  rw [show sech = Real.cosh⁻¹ from funext sech_eq_inv_cosh]
  convert (Real.hasDerivAt_cosh u).inv hc using 1
  rw [Pi.inv_apply, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem hasDerivAt_tanh_sech (u : ℝ) : HasDerivAt Real.tanh ((sech u) ^ 2) u := by
  have hc := (Real.cosh_pos u).ne'
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc using 1
  rw [sech_eq_inv_cosh]
  field_simp
  linear_combination -Real.cosh_sq_sub_sinh_sq u

section CholCorr

variable {r : ℕ} (u : Fin r → ℝ)

/-- Square root of the row mass left before column `j`. -/
def cholPrefix (j : Fin r) : ℝ := ∏ m : Fin r with m < j, sech (u m)

/-- Off-diagonal entry `j` of one correlation Cholesky row. -/
def cholEntry (j : Fin r) : ℝ := Real.tanh (u j) * cholPrefix u j

/-- Diagonal entry of one correlation Cholesky row. -/
def cholDiag : ℝ := ∏ m : Fin r, sech (u m)

theorem chol_corr_row_diag_pos : 0 < ∏ m : Fin r, sech (u m) :=
  Finset.prod_pos fun m _ => sech_pos (u m)

theorem chol_corr_row_unit_norm :
    (∑ j : Fin r, (cholEntry u j) ^ 2) + (cholDiag u) ^ 2 = 1 := by
  have h := Finset.prod_one_sub_ordered Finset.univ fun j => (Real.tanh (u j)) ^ 2
  simp only [← sech_sq_eq_one_sub_tanh_sq, Finset.prod_pow] at h
  simp only [cholEntry, cholPrefix, cholDiag, mul_pow]
  rw [h]
  ring

end CholCorr

/-- The runtime's log-Jacobian coefficient, rewritten as a weight on `logSech`.
The identity holds for every `r` and `c`; the runtime uses it for `c < r`. -/
theorem chol_corr_jacobian_weight_eq (r c : ℕ) (u : ℝ) :
    (1 + ((r - 1 - c : ℕ) : ℝ) / 2) * Real.log (1 - (Real.tanh u) ^ 2) =
      (2 + ((r - 1 - c : ℕ) : ℝ)) * logSech u := by
  rw [← two_logSech_eq_log_one_sub_tanh_sq]
  ring

/-- The quantities in the reverse pass, expressed through the prefix product of `sech`.
None of them divides by the diagonal entry or by a prefix. -/
theorem chol_corr_vjp_prefix_identity {r : ℕ} (u : Fin r → ℝ) (k : Fin r) (s : ℝ) :
    (∏ m : Fin r with m < k, (sech (u m)) ^ 2) = (cholPrefix u k) ^ 2 ∧
    (∏ m : Fin r with m < k, (sech (u m)) ^ 2) * (1 - (Real.tanh (u k)) ^ 2) =
      (cholPrefix u k * sech (u k)) ^ 2 ∧
    HasDerivAt (fun t => Real.tanh t * s) (s * (sech (u k)) ^ 2) (u k) ∧
    HasDerivAt sech (-Real.tanh (u k) * sech (u k)) (u k) := by
  have h : (∏ m : Fin r with m < k, (sech (u m)) ^ 2) = (cholPrefix u k) ^ 2 :=
    Finset.prod_pow _ _ _
  refine ⟨h, ?_, ?_, hasDerivAt_sech _⟩
  · rw [h, ← sech_sq_eq_one_sub_tanh_sq, mul_pow]
  · simpa only [mul_comm] using (hasDerivAt_tanh_sech (u k)).mul_const s

/-- One division-free step of the reverse pass. With prefix `s`, cotangent `g` of the
current entry and cotangent `b` of the next prefix, this is the cotangent of `u k`. -/
theorem chol_corr_vjp_step (g b s u : ℝ) :
    HasDerivAt (fun t => g * (Real.tanh t * s) + b * (s * sech t))
      (g * s * (sech u) ^ 2 - b * s * Real.tanh u * sech u) u := by
  convert (((hasDerivAt_tanh_sech u).mul_const s).const_mul g).add
    (((hasDerivAt_sech u).const_mul s).const_mul b) using 1
  ring

/-! ## Simplex: stick breaking in log space -/

/-- Log of the stick proportion. -/
def logStick (z : ℝ) : ℝ := -log1pExp (-z)

/-- Log of the proportion that remains after the stick is removed. -/
def logOneSubStick (z : ℝ) : ℝ := -log1pExp z

theorem sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  positivity

theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = sigmoid (-z) := by
  simp only [sigmoid, neg_neg, Real.exp_neg]
  field_simp
  ring

theorem exp_logStick_eq_sigmoid (z : ℝ) : Real.exp (logStick z) = sigmoid z := by
  rw [logStick, ← fp_log_sigmoid, Real.exp_log (sigmoid_pos z)]

theorem exp_logOneSubStick_eq_one_sub_sigmoid (z : ℝ) :
    Real.exp (logOneSubStick z) = 1 - sigmoid z := by
  rw [one_sub_sigmoid, ← exp_logStick_eq_sigmoid, logStick, neg_neg, logOneSubStick]

/-- The two log proportions differ by exactly the logit. -/
theorem logStick_sub_logOneSubStick (z : ℝ) : logStick z - logOneSubStick z = z := by
  have h := fp_log_add_exp_shift z 0
  rw [Real.exp_zero, fp_log_exp_add_one, zero_sub] at h
  rw [logStick, logOneSubStick, h]
  ring

section Simplex

variable {K : ℕ} (z : Fin K → ℝ)

/-- Log of the mass left before stick `k`. -/
def simplexLogRem (k : Fin K) : ℝ := ∑ j : Fin K with j < k, logOneSubStick (z j)

/-- Simplex entry `k`, assembled in log space. -/
def simplexEntry (k : Fin K) : ℝ := Real.exp (simplexLogRem z k + logStick (z k))

/-- The last simplex entry, which takes all of the remaining mass. -/
def simplexLast : ℝ := Real.exp (∑ j : Fin K, logOneSubStick (z j))

theorem simplex_entries_pos : (∀ k, 0 < simplexEntry z k) ∧ 0 < simplexLast z :=
  ⟨fun _ => Real.exp_pos _, Real.exp_pos _⟩

theorem simplex_log_stick_sum_one : (∑ k : Fin K, simplexEntry z k) + simplexLast z = 1 := by
  have h := Finset.prod_one_sub_ordered Finset.univ fun k => sigmoid (z k)
  simp only [simplexEntry, simplexLast, simplexLogRem, Real.exp_add, Real.exp_sum,
    exp_logStick_eq_sigmoid, exp_logOneSubStick_eq_one_sub_sigmoid]
  rw [h]
  simp only [mul_comm (sigmoid _)]
  ring

/-- Invert a stick by a difference of logs, without forming `stick / (1 - stick)`. -/
theorem simplex_log_stick_inverse (k : Fin K) :
    Real.log (simplexEntry z k) - (simplexLogRem z k + logOneSubStick (z k)) = z k := by
  rw [simplexEntry, Real.log_exp, add_sub_add_left_eq_sub, logStick_sub_logOneSubStick]

/-- Collect the accumulated remainders into one integer weight per coordinate. -/
theorem simplex_log_jacobian_identity :
    ∑ k : Fin K, (simplexLogRem z k + logStick (z k) + logOneSubStick (z k)) =
      ∑ k : Fin K, (logStick (z k) + ((K - k.val : ℕ) : ℝ) * logOneSubStick (z k)) := by
  have h : ∑ k : Fin K, simplexLogRem z k =
      ∑ j : Fin K, ((K - 1 - j.val : ℕ) : ℝ) * logOneSubStick (z j) := by
    simp only [simplexLogRem]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j) (by simp)]
    simp only [Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, h]
  rw [add_right_comm, ← Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : K - k.val = K - 1 - k.val + 1 := by omega
  rw [hk]
  push_cast
  ring

end Simplex

/-! ## Interval: symmetric tails -/

/-- For positive `u` the offset is measured from `b`, where it is small. -/
theorem interval_upper_branch (a b u : ℝ) :
    a + (b - a) * sigmoid u = b - (b - a) * sigmoid (-u) := by
  rw [← one_sub_sigmoid]
  ring

theorem interval_in_open {a b : ℝ} (h : a < b) (u : ℝ) :
    a < a + (b - a) * sigmoid u ∧ a + (b - a) * sigmoid u < b := by
  constructor
  · linarith [mul_pos (sub_pos.mpr h) (sigmoid_pos u)]
  · rw [interval_upper_branch]
    linarith [mul_pos (sub_pos.mpr h) (sigmoid_pos (-u))]

theorem interval_log_jac {a b : ℝ} (h : a < b) (u : ℝ) :
    Real.log ((b - a) * sigmoid u * (1 - sigmoid u)) =
      Real.log (b - a) - log1pExp (-u) - log1pExp u := by
  have hab := (sub_pos.mpr h).ne'
  have hs := (sigmoid_pos u).ne'
  have ht : 1 - sigmoid u ≠ 0 := one_sub_sigmoid u ▸ (sigmoid_pos (-u)).ne'
  rw [Real.log_mul (mul_ne_zero hab hs) ht, Real.log_mul hab hs, fp_log_sigmoid,
    fp_log_one_sub_sigmoid]
  ring

theorem interval_inverse_exact {a b : ℝ} (h : a < b) (u : ℝ) :
    let x := a + (b - a) * sigmoid u
    Real.log (x - a) - Real.log (b - x) = u := by
  intro x
  have hab := (sub_pos.mpr h).ne'
  have hl : x - a = (b - a) * sigmoid u := add_sub_cancel_left _ _
  have hu : b - x = (b - a) * sigmoid (-u) := by
    simp only [x, interval_upper_branch]
    ring
  rw [hl, hu, Real.log_mul hab (sigmoid_pos u).ne', Real.log_mul hab (sigmoid_pos (-u)).ne',
    fp_log_sigmoid, fp_log_sigmoid, neg_neg, add_sub_add_left_eq_sub]
  exact logStick_sub_logOneSubStick u

/-! ## Ordered: positive steps -/

theorem ordered_step_pos (u : ℝ) : 0 < Real.exp u := Real.exp_pos u

theorem ordered_inverse_step (x0 u : ℝ) : Real.log ((x0 + Real.exp u) - x0) = u := by
  rw [add_sub_cancel_left, Real.log_exp]

/-! ## ZeroSum: the Helmert basis

The map sends `ℝⁿ⁻¹` into `ℝⁿ`, so its Jacobian `J` is not square. Its volume factor is
`√det(Jᵀ J)`, which plays the role of `|det J|`.
-/

/-- The Helmert basis. Column `j` holds `1 / √((j+1)(j+2))` in rows `0, …, j` and
`-(j+1) / √((j+1)(j+2))` in row `j + 1`. -/
def helmert (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ := fun i j =>
  (if i.val ≤ j.val then 1 else if i.val = j.val + 1 then -((j.val : ℝ) + 1) else 0) /
    Real.sqrt (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))

/-- The forward map `zero_sum_forward`. It is linear, and `helmert n` is its Jacobian. -/
def zeroSumForward (n : ℕ) (u : Fin (n - 1) → ℝ) : Fin n → ℝ := helmert n *ᵥ u

/-- The scaled coordinate that the runtime adds to its running suffix. -/
def zeroSumScaled {m : ℕ} (u : Fin m → ℝ) (j : Fin m) : ℝ :=
  u j / Real.sqrt (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))

/-- Entry zero is the full suffix, as the runtime assigns after its loop. -/
theorem zero_sum_forward_zero (m : ℕ) (u : Fin m → ℝ) :
    zeroSumForward (m + 1) u 0 = ∑ j : Fin m, zeroSumScaled u j := by
  change ∑ j : Fin m, helmert (m + 1) 0 j * u j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [helmert, zeroSumScaled, Fin.val_zero, Nat.zero_le, ite_true]
  ring

/-- Entry `i + 1` is the suffix after `i` minus the scaled pivot, as in the runtime loop. -/
theorem zero_sum_forward_succ (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    zeroSumForward (m + 1) u i.succ =
      (∑ j : Fin m with i < j, zeroSumScaled u j) - ((i.val : ℝ) + 1) * zeroSumScaled u i := by
  have h : ∀ j : Fin m, helmert (m + 1) i.succ j * u j =
      (if i < j then zeroSumScaled u j else 0) -
        (if j = i then ((i.val : ℝ) + 1) * zeroSumScaled u i else 0) := by
    intro j
    simp only [helmert, zeroSumScaled, Fin.val_succ, Fin.lt_def, Fin.ext_iff]
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · simp [Nat.succ_le_of_lt hij, hij, hij.ne']
      ring
    · have : i = j := Fin.ext hij
      subst this
      simp
      ring
    · simp [show ¬ i.val + 1 ≤ j.val by omega, show i.val ≠ j.val by omega,
        show ¬ i.val < j.val by omega, show j.val ≠ i.val by omega]
  change ∑ j : Fin m, helmert (m + 1) i.succ j * u j = _
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_filter,
    Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

/-- Appending a coordinate shifts every old entry by the same amount. -/
private theorem zeroSumForward_castSucc (m : ℕ) (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    zeroSumForward (m + 2) u i.castSucc =
      zeroSumForward (m + 1) (fun j => u j.castSucc) i + zeroSumScaled u (Fin.last m) := by
  change ∑ j : Fin (m + 1), helmert (m + 2) i.castSucc j * u j = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  simp only [helmert, zeroSumScaled, Fin.val_castSucc, Fin.val_last, hi, ite_true]
  ring

private theorem zeroSumForward_last (m : ℕ) (u : Fin (m + 1) → ℝ) :
    zeroSumForward (m + 2) u (Fin.last (m + 1)) =
      -((m : ℝ) + 1) * zeroSumScaled u (Fin.last m) := by
  rw [← Fin.succ_last, zero_sum_forward_succ, Finset.filter_false_of_mem
    (fun j _ => not_lt.mpr (Fin.le_last j)), Finset.sum_empty, Fin.val_last]
  ring

theorem zero_sum_helmert_sum_zero (n : ℕ) (u : Fin (n - 1) → ℝ) :
    ∑ i, zeroSumForward n u i = 0 := by
  rcases n with _ | m
  · simp
  induction m with
  | zero => simp [zeroSumForward, mulVec, dotProduct]
  | succ m ih =>
    change Fin (m + 1) → ℝ at u
    rw [Fin.sum_univ_castSucc, zeroSumForward_last]
    simp only [zeroSumForward_castSucc, Finset.sum_add_distrib]
    rw [ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem zero_sum_helmert_isometry (n : ℕ) (u : Fin (n - 1) → ℝ) :
    ∑ i, (zeroSumForward n u i) ^ 2 = ∑ j, (u j) ^ 2 := by
  rcases n with _ | m
  · simp
  induction m with
  | zero => simp [zeroSumForward, mulVec, dotProduct]
  | succ m ih =>
    change Fin (m + 1) → ℝ at u
    have hs : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (zeroSumScaled u (Fin.last m)) ^ 2 =
        (u (Fin.last m)) ^ 2 := by
      rw [zeroSumScaled, Fin.val_last, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have h0 := zero_sum_helmert_sum_zero (m + 1) fun j => u j.castSucc
    have h1 := ih fun j => u j.castSucc
    change _ = ∑ j : Fin (m + 1), (u j) ^ 2
    change _ = ∑ j : Fin m, (u j.castSucc) ^ 2 at h1
    rw [Fin.sum_univ_castSucc, zeroSumForward_last, Fin.sum_univ_castSucc (fun j => (u j) ^ 2),
      ← hs, ← h1]
    simp only [zeroSumForward_castSucc, add_sq, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [h0]
    simp
    ring

/-- The Helmert columns are orthonormal, by polarization of the isometry. -/
theorem zero_sum_helmert_orthonormal (n : ℕ) : (helmert n)ᵀ * helmert n = 1 := by
  have hsq : ∀ u : Fin (n - 1) → ℝ, (helmert n *ᵥ u) ⬝ᵥ (helmert n *ᵥ u) = u ⬝ᵥ u := by
    intro u
    simpa only [dotProduct, ← sq, zeroSumForward] using zero_sum_helmert_isometry n u
  have hdot : ∀ u v : Fin (n - 1) → ℝ, (helmert n *ᵥ u) ⬝ᵥ (helmert n *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    have h := hsq (u + v)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsq] at h
    rw [dotProduct_comm (helmert n *ᵥ v) (helmert n *ᵥ u), dotProduct_comm v u] at h
    linarith
  refine Matrix.ext fun i j => ?_
  have h := hdot (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct, Pi.single_apply] at h
  exact h.trans Matrix.one_apply.symm

/-- The transpose recovers the unconstrained coordinates exactly. -/
theorem zero_sum_helmert_inverse (n : ℕ) (u : Fin (n - 1) → ℝ) :
    (helmert n)ᵀ *ᵥ zeroSumForward n u = u := by
  rw [zeroSumForward, mulVec_mulVec, zero_sum_helmert_orthonormal, one_mulVec]

theorem zero_sum_helmert_volume_factor (n : ℕ) :
    Real.sqrt ((helmert n)ᵀ * helmert n).det = 1 := by
  rw [zero_sum_helmert_orthonormal, det_one, Real.sqrt_one]

theorem zero_sum_helmert_log_jac (n : ℕ) :
    Real.log (Real.sqrt ((helmert n)ᵀ * helmert n).det) = 0 := by
  rw [zero_sum_helmert_volume_factor, Real.log_one]

end NumenomicsPPL

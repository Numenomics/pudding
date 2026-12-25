import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Logistic Second-Order Hessian Control Variate & Godambe/Lyddon Trace Identities

Proves the analytical and algebraic foundations behind the 10WH Win #16 optimizations:

1. **Exact Global Logistic Second-Derivative Bound** (`logistic_cubic_sq_bound`,
   `logistic_cubic_abs_le`, `abs_sigmoid_second_deriv_le`):
   For all `p ∈ [0, 1]`, `108 * (p (1 - p) (1 - 2 p))² ≤ 1`, hence `|σ''(η)| ≤ 1 / (6 √3)`
   everywhere on `ℝ`.
2. **Second-Order Taylor Remainder Bound for Logistic Control Variate**
   (`sigmoid_taylor2_remainder_le`, `sigmoid_taylor2_remainder_linear_le`):
   For all `η, η₀ ∈ ℝ`,
   `|σ(η) - σ(η₀) - σ'(η₀)(η - η₀)| ≤ (η - η₀)² / (12 √3)`
   and also `≤ |η - η₀| / 4`, guaranteeing exact thinning envelope dominance (`0` bound
   violations) both near and far from `x_ref`.
3. **Unbiasedness & Envelope Dominance of 1-Row Subsampled Hessian-CV Estimator**
   (`importance_sample_unbiased`, `hessian_cv_one_row_unbiased`,
   `hessian_cv_envelope_dominates`):
   For non-negative weights `w_i` summing to `W > 0`, sampling row `I` with probability
   `w_I / W` yields an exact unbiased estimator of the full logistic gradient with a tight
   almost-sure remainder envelope.
4. **Godambe / Lyddon Trace Factorization Identities** (`cholesky_inv_right`,
   `cholesky_inv_left`, `trace_transpose_mul_self`, `godambe_trace_factorization`,
   `lyddon_trace_factorization`):
   For `H = L_H L_Hᵀ` (`L_H` invertible) and `J = Gᵀ G`,
   `tr(H⁻¹ J) = tr((L_H⁻¹ Gᵀ)ᵀ (L_H⁻¹ Gᵀ)) = ‖L_H⁻¹ Gᵀ‖_F²`,
   and for `J_reg = L_J L_Jᵀ`,
   `tr(H J_reg⁻¹ Hᵀ) = tr((L_J⁻¹ Hᵀ)ᵀ (L_J⁻¹ Hᵀ)) = ‖L_J⁻¹ Hᵀ‖_F²`.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace Cascade.Kernels.LogisticHessianCv

/-! ## 1. Exact Global Logistic Second-Derivative Bound -/

/-- Logistic sigmoid function `σ(η) = (1 + exp(-η))⁻¹`. -/
def sigmoid (η : ℝ) : ℝ :=
  (1 + Real.exp (-η))⁻¹

theorem sigmoid_pos (η : ℝ) : 0 < sigmoid η := by
  unfold sigmoid
  exact inv_pos.mpr (by positivity)

theorem sigmoid_lt_one (η : ℝ) : sigmoid η < 1 := by
  unfold sigmoid
  have h1 : (1 : ℝ) < 1 + Real.exp (-η) := by linarith [Real.exp_pos (-η)]
  exact inv_lt_one_of_one_lt₀ h1

theorem one_sub_sigmoid (η : ℝ) : 1 - sigmoid η = Real.exp (-η) * sigmoid η := by
  unfold sigmoid
  have hne : 1 + Real.exp (-η) ≠ 0 := by positivity
  field_simp [hne]
  ring

theorem hasDerivAt_sigmoid (η : ℝ) :
    HasDerivAt sigmoid (sigmoid η * (1 - sigmoid η)) η := by
  have hne : 1 + Real.exp (-η) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-η)) η := by
    have h1 := (hasDerivAt_neg η).exp
    simpa using h1
  have hden : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-η)) η := by
    simpa using hexp.const_add (1 : ℝ)
  have hinv : HasDerivAt sigmoid (-(-Real.exp (-η)) / (1 + Real.exp (-η)) ^ 2) η :=
    hden.inv hne
  convert hinv using 1
  rw [one_sub_sigmoid]
  unfold sigmoid
  field_simp [hne]

theorem hasDerivAt_sigmoid_deriv (η : ℝ) :
    HasDerivAt (fun x => sigmoid x * (1 - sigmoid x))
      (sigmoid η * (1 - sigmoid η) * (1 - 2 * sigmoid η)) η := by
  have hs := hasDerivAt_sigmoid η
  have h1s : HasDerivAt (fun x => 1 - sigmoid x) (-(sigmoid η * (1 - sigmoid η))) η := by
    simpa using hs.const_sub (1 : ℝ)
  have hprod := hs.mul h1s
  convert hprod using 1
  ring

theorem deriv_sigmoid_eq (η : ℝ) : deriv sigmoid η = sigmoid η * (1 - sigmoid η) :=
  (hasDerivAt_sigmoid η).deriv

theorem deriv_deriv_sigmoid_eq (η : ℝ) :
    deriv (deriv sigmoid) η = sigmoid η * (1 - sigmoid η) * (1 - 2 * sigmoid η) := by
  have hfun : deriv sigmoid = fun x => sigmoid x * (1 - sigmoid x) := by
    funext x
    exact deriv_sigmoid_eq x
  rw [hfun]
  exact (hasDerivAt_sigmoid_deriv η).deriv

/-- Algebraic core: for `p ∈ [0, 1]`, `108 · (p(1 - p)(1 - 2p))² ≤ 1`. -/
theorem logistic_cubic_sq_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 ≤ 1 := by
  have ht : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ 4 - 3 * (1 - 2 * p) ^ 2 := by linarith
  have hsq : 0 ≤ (1 - 3 * (1 - 2 * p) ^ 2) ^ 2 := sq_nonneg _
  have hid :
      1 - 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 =
        (1 / 4 : ℝ) * (1 - 3 * (1 - 2 * p) ^ 2) ^ 2 * (4 - 3 * (1 - 2 * p) ^ 2) := by
    ring
  have hnonneg : 0 ≤ 1 - 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 := by
    rw [hid]
    exact mul_nonneg (mul_nonneg (by positivity) hsq) h4
  linarith

/-- Sharp global bound `|p(1 - p)(1 - 2p)| ≤ 1 / (6 √3)` for `p ∈ [0, 1]`. -/
theorem logistic_cubic_abs_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |p * (1 - p) * (1 - 2 * p)| ≤ 1 / (6 * Real.sqrt 3) := by
  have hpos : 0 < 6 * Real.sqrt 3 := by positivity
  have hsq : (6 * Real.sqrt 3) ^ 2 = 108 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (6 * Real.sqrt 3) ^ 2 = 36 * Real.sqrt 3 ^ 2 := by ring
      _ = 36 * 3 := by rw [h3]
      _ = 108 := by norm_num
  have hbound := logistic_cubic_sq_bound hp0 hp1
  rw [le_div_iff₀ hpos]
  have hmul_sq : (|p * (1 - p) * (1 - 2 * p)| * (6 * Real.sqrt 3)) ^ 2 ≤ 1 ^ 2 := by
    calc
      (|p * (1 - p) * (1 - 2 * p)| * (6 * Real.sqrt 3)) ^ 2
          = (6 * Real.sqrt 3) ^ 2 * (p * (1 - p) * (1 - 2 * p)) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
      _ = 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 := by rw [hsq]
      _ ≤ 1 ^ 2 := by linarith
  have hnonneg : 0 ≤ |p * (1 - p) * (1 - 2 * p)| * (6 * Real.sqrt 3) := by positivity
  nlinarith

/-- Everywhere on `ℝ`, the second derivative of the logistic sigmoid satisfies
`|σ''(η)| ≤ 1 / (6 √3)`. -/
theorem abs_sigmoid_second_deriv_le (η : ℝ) :
    |deriv (deriv sigmoid) η| ≤ 1 / (6 * Real.sqrt 3) := by
  rw [deriv_deriv_sigmoid_eq]
  exact logistic_cubic_abs_le (le_of_lt (sigmoid_pos η)) (le_of_lt (sigmoid_lt_one η))

/-! ## 2. Second-Order Taylor Remainder Bound for Logistic Control Variate -/

private lemma sigmoid_taylor2_upper (η η₀ : ℝ) :
    sigmoid η - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (η - η₀) ≤
      (η - η₀) ^ 2 / (12 * Real.sqrt 3) := by
  set M : ℝ := 1 / (6 * Real.sqrt 3)
  let g : ℝ → ℝ := fun x =>
    sigmoid x - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (x - η₀) - (M / 2) * (x - η₀) ^ 2
  let g' : ℝ → ℝ := fun x =>
    sigmoid x * (1 - sigmoid x) - sigmoid η₀ * (1 - sigmoid η₀) - M * (x - η₀)
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => sigmoid t - sigmoid η₀) (sigmoid x * (1 - sigmoid x)) x :=
      (hasDerivAt_sigmoid x).sub_const _
    have h2 : HasDerivAt (fun t => sigmoid η₀ * (1 - sigmoid η₀) * (t - η₀))
        (sigmoid η₀ * (1 - sigmoid η₀) * 1) x :=
      ((hasDerivAt_id x).sub_const η₀).const_mul _
    have h3 : HasDerivAt (fun t => (M / 2) * (t - η₀) ^ 2)
        ((M / 2) * ((2 : ℕ) * (x - η₀) ^ (2 - 1) * 1)) x :=
      (((hasDerivAt_id x).sub_const η₀).pow 2).const_mul (M / 2)
    convert (h1.sub h2).sub h3 using 1
    dsimp only [g']
    ring
  have hg'_deriv : ∀ x, HasDerivAt g'
      (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) - M) x := by
    intro x
    have h1 := (hasDerivAt_sigmoid_deriv x).sub_const (sigmoid η₀ * (1 - sigmoid η₀))
    have h2 : HasDerivAt (fun t => M * (t - η₀)) (M * 1) x :=
      ((hasDerivAt_id x).sub_const η₀).const_mul M
    convert h1.sub h2 using 1
    ring
  have hg'_anti : Antitone g' := by
    apply antitone_of_deriv_nonpos (fun x => (hg'_deriv x).differentiableAt)
    intro x
    rw [(hg'_deriv x).deriv]
    have hle := logistic_cubic_abs_le (le_of_lt (sigmoid_pos x)) (le_of_lt (sigmoid_lt_one x))
    have hle' : sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) ≤ M := (abs_le.mp hle).2
    linarith
  have hg'_zero : g' η₀ = 0 := by simp [g']
  have hg_zero : g η₀ = 0 := by simp [g]
  have hle : g η ≤ g η₀ := by
    rcases le_total η₀ η with h | h
    · have hanti : AntitoneOn g (Set.Ici η₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici η₀)
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have hx' : η₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [hg'_anti hx', hg'_zero]
      exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
    · have hmono : MonotoneOn g (Set.Iic η₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic η₀)
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have hx' : x ≤ η₀ := le_of_lt (by simpa [interior_Iic] using hx)
          linarith [hg'_anti hx', hg'_zero]
      exact hmono (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  rw [hg_zero] at hle
  have hM : (M / 2) * (η - η₀) ^ 2 = (η - η₀) ^ 2 / (12 * Real.sqrt 3) := by
    dsimp only [M]
    ring
  dsimp only [g] at hle
  linarith

private lemma sigmoid_taylor2_lower (η η₀ : ℝ) :
    -((η - η₀) ^ 2 / (12 * Real.sqrt 3)) ≤
      sigmoid η - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (η - η₀) := by
  set M : ℝ := 1 / (6 * Real.sqrt 3)
  let g : ℝ → ℝ := fun x =>
    sigmoid x - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (x - η₀) + (M / 2) * (x - η₀) ^ 2
  let g' : ℝ → ℝ := fun x =>
    sigmoid x * (1 - sigmoid x) - sigmoid η₀ * (1 - sigmoid η₀) + M * (x - η₀)
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => sigmoid t - sigmoid η₀) (sigmoid x * (1 - sigmoid x)) x :=
      (hasDerivAt_sigmoid x).sub_const _
    have h2 : HasDerivAt (fun t => sigmoid η₀ * (1 - sigmoid η₀) * (t - η₀))
        (sigmoid η₀ * (1 - sigmoid η₀) * 1) x :=
      ((hasDerivAt_id x).sub_const η₀).const_mul _
    have h3 : HasDerivAt (fun t => (M / 2) * (t - η₀) ^ 2)
        ((M / 2) * ((2 : ℕ) * (x - η₀) ^ (2 - 1) * 1)) x :=
      (((hasDerivAt_id x).sub_const η₀).pow 2).const_mul (M / 2)
    convert (h1.sub h2).add h3 using 1
    dsimp only [g']
    ring
  have hg'_deriv : ∀ x, HasDerivAt g'
      (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) + M) x := by
    intro x
    have h1 := (hasDerivAt_sigmoid_deriv x).sub_const (sigmoid η₀ * (1 - sigmoid η₀))
    have h2 : HasDerivAt (fun t => M * (t - η₀)) (M * 1) x :=
      ((hasDerivAt_id x).sub_const η₀).const_mul M
    convert h1.add h2 using 1
    ring
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt)
    intro x
    rw [(hg'_deriv x).deriv]
    have hle := logistic_cubic_abs_le (le_of_lt (sigmoid_pos x)) (le_of_lt (sigmoid_lt_one x))
    have hge : -M ≤ sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) := (abs_le.mp hle).1
    linarith
  have hg'_zero : g' η₀ = 0 := by simp [g']
  have hg_zero : g η₀ = 0 := by simp [g]
  have hge : g η₀ ≤ g η := by
    rcases le_total η₀ η with h | h
    · have hmono : MonotoneOn g (Set.Ici η₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici η₀)
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have hx' : η₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [hg'_mono hx', hg'_zero]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
    · have hanti : AntitoneOn g (Set.Iic η₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic η₀)
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have hx' : x ≤ η₀ := le_of_lt (by simpa [interior_Iic] using hx)
          linarith [hg'_mono hx', hg'_zero]
      exact hanti (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  rw [hg_zero] at hge
  have hM : (M / 2) * (η - η₀) ^ 2 = (η - η₀) ^ 2 / (12 * Real.sqrt 3) := by
    dsimp only [M]
    ring
  dsimp only [g] at hge
  linarith

/-- Global second-order Taylor remainder bound for the logistic Hessian control variate:
`|σ(η) - σ(η₀) - σ'(η₀)(η - η₀)| ≤ (η - η₀)² / (12 √3)`. -/
theorem sigmoid_taylor2_remainder_le (η η₀ : ℝ) :
    |sigmoid η - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (η - η₀)| ≤
      (η - η₀) ^ 2 / (12 * Real.sqrt 3) :=
  abs_le.mpr ⟨sigmoid_taylor2_lower η η₀, sigmoid_taylor2_upper η η₀⟩

/-- Complementary global first-order bound on the same Hessian-CV remainder (tighter far from `η₀`):
`|σ(η) - σ(η₀) - σ'(η₀)(η - η₀)| ≤ (1 / 4) * |η - η₀|`. -/
theorem sigmoid_taylor2_remainder_linear_le (η η₀ : ℝ) :
    |sigmoid η - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (η - η₀)| ≤
      (1 / 4 : ℝ) * |η - η₀| := by
  let r : ℝ → ℝ := fun x =>
    sigmoid x - sigmoid η₀ - sigmoid η₀ * (1 - sigmoid η₀) * (x - η₀)
  have hr_deriv : ∀ x, HasDerivAt r
      (sigmoid x * (1 - sigmoid x) - sigmoid η₀ * (1 - sigmoid η₀)) x := by
    intro x
    have h1 := (hasDerivAt_sigmoid x).sub_const (sigmoid η₀)
    have h2 : HasDerivAt (fun t => sigmoid η₀ * (1 - sigmoid η₀) * (t - η₀))
        (sigmoid η₀ * (1 - sigmoid η₀) * 1) x :=
      ((hasDerivAt_id x).sub_const η₀).const_mul _
    convert h1.sub h2 using 1
    ring
  have hslope : ∀ x, ‖deriv r x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    rw [(hr_deriv x).deriv, Real.norm_eq_abs]
    have hx0 := sigmoid_pos x
    have hx1 := sigmoid_lt_one x
    have h00 := sigmoid_pos η₀
    have h01 := sigmoid_lt_one η₀
    have hwx_pos : 0 < sigmoid x * (1 - sigmoid x) := mul_pos hx0 (sub_pos.mpr hx1)
    have hwx_le : sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid x - 1 / 2)]
    have hw0_pos : 0 < sigmoid η₀ * (1 - sigmoid η₀) := mul_pos h00 (sub_pos.mpr h01)
    have hw0_le : sigmoid η₀ * (1 - sigmoid η₀) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid η₀ - 1 / 2)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hr_deriv x).differentiableAt)
    (fun x _ => hslope x)
    convex_univ (Set.mem_univ η₀) (Set.mem_univ η)
  have hr0 : r η₀ = 0 := by simp [r]
  simpa [r, hr0, Real.norm_eq_abs] using hlip

/-! ## 3. Unbiasedness & Envelope Dominance of 1-Row Subsampled Hessian-CV Estimator -/

/-- Importance-weighted 1-row estimator is exact in expectation for any non-negative weights
summing to `W ≠ 0` whose support covers `g`. -/
theorem importance_sample_unbiased {ι : Type*} [Fintype ι] (w g : ι → ℝ)
    (hW : (∑ i, w i) ≠ 0) (hsupp : ∀ i, w i = 0 → g i = 0) :
    ∑ i, (w i / ∑ k, w k) * (((∑ k, w k) / w i) * g i) = ∑ i, g i := by
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hwi : w i = 0
  · simp [hwi, hsupp i hwi]
  · field_simp [hW, hwi]

/-- Exact unbiasedness of the 1-row subsampled second-order Hessian control-variate gradient
estimator for logistic regression. -/
theorem hessian_cv_one_row_unbiased {ι : Type*} [Fintype ι] (a y η η₀ w : ι → ℝ)
    (hW : (∑ i, w i) ≠ 0)
    (hsupp : ∀ i, w i = 0 →
      a i * (sigmoid (η i) - sigmoid (η₀ i) -
        sigmoid (η₀ i) * (1 - sigmoid (η₀ i)) * (η i - η₀ i)) = 0) :
    (∑ i, a i * (sigmoid (η₀ i) - y i)) +
      (∑ i, a i * (sigmoid (η₀ i) * (1 - sigmoid (η₀ i))) * (η i - η₀ i)) +
      ∑ i, (w i / ∑ k, w k) * (((∑ k, w k) / w i) *
        (a i * (sigmoid (η i) - sigmoid (η₀ i) -
          sigmoid (η₀ i) * (1 - sigmoid (η₀ i)) * (η i - η₀ i)))) =
      ∑ i, a i * (sigmoid (η i) - y i) := by
  rw [importance_sample_unbiased w _ hW hsupp]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Envelope dominance: when row `I` has importance weight `w_I = |a_I| * c_I` and its remainder
satisfies `|r_I| ≤ c_I * R`, the realized 1-row estimator magnitude is bounded by `W * R`
independently of the sampled row `I`. -/
theorem hessian_cv_envelope_dominates {a r W c R : ℝ}
    (hW : 0 ≤ W) (hc : 0 < c) (ha : a ≠ 0) (hr : |r| ≤ c * R) :
    |(W / (|a| * c)) * (a * r)| ≤ W * R := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hden_pos : 0 < |a| * c := mul_pos ha_pos hc
  have hsimp : |(W / (|a| * c)) * (a * r)| = (W / c) * |r| := by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hW, abs_of_pos hden_pos]
    field_simp [ha_pos.ne', hc.ne']
  rw [hsimp]
  have h1 : (W / c) * |r| ≤ (W / c) * (c * R) :=
    mul_le_mul_of_nonneg_left hr (div_nonneg hW (le_of_lt hc))
  have h2 : (W / c) * (c * R) = W * R := by
    field_simp [hc.ne']
  linarith

/-! ## 4. Godambe / Lyddon Trace Factorization Identities -/

/-- If `L` is invertible with inverse `L_inv`, then `L_invᵀ * L_inv` is the right inverse of
`L * Lᵀ`. -/
theorem cholesky_inv_right {d : ℕ} (L L_inv : Matrix (Fin d) (Fin d) ℝ)
    (h_left : L_inv * L = 1) (h_right : L * L_inv = 1) :
    (L * Lᵀ) * (L_invᵀ * L_inv) = 1 := by
  have hT : Lᵀ * L_invᵀ = 1 := by
    rw [← Matrix.transpose_mul, h_left, Matrix.transpose_one]
  calc
    (L * Lᵀ) * (L_invᵀ * L_inv) = L * (Lᵀ * L_invᵀ) * L_inv := by
      simp [Matrix.mul_assoc]
    _ = L * 1 * L_inv := by rw [hT]
    _ = L * L_inv := by simp
    _ = 1 := h_right

/-- If `L` is invertible with inverse `L_inv`, then `L_invᵀ * L_inv` is the left inverse of
`L * Lᵀ`. -/
theorem cholesky_inv_left {d : ℕ} (L L_inv : Matrix (Fin d) (Fin d) ℝ)
    (h_left : L_inv * L = 1) (h_right : L * L_inv = 1) :
    (L_invᵀ * L_inv) * (L * Lᵀ) = 1 := by
  have hT : L_invᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, h_right, Matrix.transpose_one]
  calc
    (L_invᵀ * L_inv) * (L * Lᵀ) = L_invᵀ * (L_inv * L) * Lᵀ := by
      simp [Matrix.mul_assoc]
    _ = L_invᵀ * 1 * Lᵀ := by rw [h_left]
    _ = L_invᵀ * Lᵀ := by simp
    _ = 1 := hT

/-- `tr(Aᵀ A) = ‖A‖_F²` for any real matrix `A`. -/
theorem trace_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Godambe sandwich trace factorization: for `H = L_H L_Hᵀ` (`H⁻¹ = L_H⁻¹ᵀ L_H⁻¹`) and
`J = Gᵀ G`, `tr(H⁻¹ J) = tr((L_H⁻¹ Gᵀ)ᵀ (L_H⁻¹ Gᵀ)) = ‖L_H⁻¹ Gᵀ‖_F²`. -/
theorem godambe_trace_factorization {n d : ℕ}
    (L_H_inv : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    Matrix.trace ((L_H_invᵀ * L_H_inv) * (Gᵀ * G)) =
      Matrix.trace ((L_H_inv * Gᵀ)ᵀ * (L_H_inv * Gᵀ)) ∧
    Matrix.trace ((L_H_inv * Gᵀ)ᵀ * (L_H_inv * Gᵀ)) =
      ∑ i, ∑ j, (L_H_inv * Gᵀ) i j ^ 2 := by
  constructor
  · have hT : (L_H_inv * Gᵀ)ᵀ = G * L_H_invᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hT]
    calc
      Matrix.trace ((L_H_invᵀ * L_H_inv) * (Gᵀ * G))
          = Matrix.trace ((L_H_invᵀ * (L_H_inv * Gᵀ)) * G) := by
              simp [Matrix.mul_assoc]
      _ = Matrix.trace (G * (L_H_invᵀ * (L_H_inv * Gᵀ))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((G * L_H_invᵀ) * (L_H_inv * Gᵀ)) := by
              simp [Matrix.mul_assoc]
  · exact trace_transpose_mul_self (L_H_inv * Gᵀ)

/-- Lyddon-Holmes-Walker Fisher trace factorization: for `J = L_J L_Jᵀ` (`J⁻¹ = L_J⁻¹ᵀ L_J⁻¹`),
`tr(H J⁻¹ Hᵀ) = tr((L_J⁻¹ Hᵀ)ᵀ (L_J⁻¹ Hᵀ)) = ‖L_J⁻¹ Hᵀ‖_F²`. -/
theorem lyddon_trace_factorization {d : ℕ}
    (L_J_inv H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (H * (L_J_invᵀ * L_J_inv) * Hᵀ) =
      Matrix.trace ((L_J_inv * Hᵀ)ᵀ * (L_J_inv * Hᵀ)) ∧
    Matrix.trace ((L_J_inv * Hᵀ)ᵀ * (L_J_inv * Hᵀ)) =
      ∑ i, ∑ j, (L_J_inv * Hᵀ) i j ^ 2 := by
  constructor
  · have hT : (L_J_inv * Hᵀ)ᵀ = H * L_J_invᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hT]
    simp [Matrix.mul_assoc]
  · exact trace_transpose_mul_self (L_J_inv * Hᵀ)

end Cascade.Kernels.LogisticHessianCv

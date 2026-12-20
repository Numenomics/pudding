import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral recovery from independent funnel blocks, and scalar Gaussian proposal risk. -/

noncomputable section
namespace CascadeVNext.ConditionalGaussianRisk

open Matrix MeasureTheory Real

section Drivers

variable {r d : ℕ}

/-- An orthonormal family of drivers and its mutually orthogonal transverse blocks.
The diagonal and off-diagonal cases of the product encode idempotence and orthogonality. -/
structure Frame (r d : ℕ) where
  a : Fin r → Fin d → ℝ
  P : Fin r → Matrix (Fin d) (Fin d) ℝ
  m : Fin r → ℝ
  orth : ∀ j k, a j ⬝ᵥ a k = if j = k then 1 else 0
  symm : ∀ j, (P j)ᵀ = P j
  kill : ∀ j k, P j *ᵥ a k = 0
  proj : ∀ j k, P j * P k = if j = k then P j else 0
  rank : ∀ j, (P j).trace = m j

variable (F : Frame r d)

private def block (j : Fin r) (i b : Fin d) : Fin d → ℝ :=
  F.a j i • F.P j b + F.a j b • F.P j i + F.P j i b • F.a j

/-- Third derivative at the anchor, with the last index left as a vector. -/
def thirdDeriv (i b : Fin d) : Fin d → ℝ := -∑ j, block F j i b

theorem thirdDeriv_apply (i b c : Fin d) :
    thirdDeriv F i b c = -∑ j, (F.a j i * F.P j b c + F.a j b * F.P j i c +
      F.a j c * F.P j i b) := by
  simp [thirdDeriv, block, Finset.sum_apply, mul_comm]

/-- Contraction over the two trailing indices. -/
def gram : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i l => ∑ b, ∑ c, thirdDeriv F i b c * thirdDeriv F l b c

private theorem row_dot (j k : Fin r) (i l : Fin d) :
    F.P j i ⬝ᵥ F.P k l = if j = k then F.P j i l else 0 := by
  change (F.P j * (F.P k)ᵀ) i l = _
  rw [F.symm, F.proj]
  split <;> rfl

private theorem row_driver (j k : Fin r) (i : Fin d) :
    F.P j i ⬝ᵥ F.a k = 0 :=
  congrFun (F.kill j k) i

private theorem driver_row (j k : Fin r) (i : Fin d) :
    F.a j ⬝ᵥ F.P k i = 0 := by
  rw [dotProduct_comm, row_driver]

private theorem block_cross (j k : Fin r) (hne : j ≠ k) (i l b : Fin d) :
    block F j i b ⬝ᵥ block F k l b = 0 := by
  simp [block, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    row_dot, row_driver, driver_row, F.orth, hne]

private theorem block_self (j : Fin r) (i l : Fin d) :
    ∑ b, block F j i b ⬝ᵥ block F j l b =
      F.m j * F.a j i * F.a j l + 2 * F.P j i l := by
  calc
    _ = ∑ b, (F.a j i * F.a j l * F.P j b b +
        F.a j i * (F.P j l b * F.a j b) + F.a j l * (F.P j i b * F.a j b) +
        F.P j i l * (F.a j b * F.a j b) + F.P j i b * F.P j l b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : F.P j b l = F.P j l b := congrArg (fun A => A l b) (F.symm j)
      simp only [block, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        row_dot, row_driver, driver_row, F.orth, ite_true, smul_eq_mul, hs]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change F.a j i * F.a j l * (F.P j).trace +
        F.a j i * (F.P j l ⬝ᵥ F.a j) + F.a j l * (F.P j i ⬝ᵥ F.a j) +
        F.P j i l * (F.a j ⬝ᵥ F.a j) + F.P j i ⬝ᵥ F.P j l = _
      rw [F.rank, row_driver, row_driver, F.orth, row_dot]
      simp only [↓reduceIte]
      ring

theorem multidriver_third_deriv_gram_exact (i l : Fin d) :
    gram F i l = ∑ j, (F.m j * F.a j i * F.a j l + 2 * F.P j i l) := by
  change ∑ b, thirdDeriv F i b ⬝ᵥ thirdDeriv F l b = _
  simp only [thirdDeriv, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [sum_dotProduct]
  simp only [dotProduct_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← block_self]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun k _ h => block_cross F j k (Ne.symm h) i l b)

private theorem gram_action (v : Fin d → ℝ) :
    gram F *ᵥ v = ∑ j, ((F.m j * (F.a j ⬝ᵥ v)) • F.a j + (2 : ℝ) • (F.P j *ᵥ v)) := by
  funext i
  simp only [mulVec, dotProduct, multidriver_third_deriv_gram_exact, Finset.sum_mul,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Each driver has eigenvalue its block dimension. Every vector in the image
of the corresponding transverse projection has eigenvalue two. -/
theorem multidriver_gram_eigenvalues (j : Fin r) :
    gram F *ᵥ F.a j = F.m j • F.a j ∧
    ∀ v ∈ Set.range (F.P j *ᵥ ·), gram F *ᵥ v = (2 : ℝ) • v := by
  constructor
  · rw [gram_action, Finset.sum_eq_single j]
    · simp [F.orth, F.kill]
    · intro k _ hne
      simp [F.orth, F.kill, hne]
    · simp
  · rintro _ ⟨w, rfl⟩
    have hz (k : Fin r) : F.a k ⬝ᵥ F.P j *ᵥ w = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, F.symm, F.kill, zero_dotProduct]
    rw [gram_action, Finset.sum_eq_single j]
    · simp [hz, mulVec_mulVec, F.proj]
    · intro k _ hne
      simp [hz, mulVec_mulVec, F.proj, hne]
    · simp

/-- Spectral thresholding recovers the full driver span even when the dimensions
differ and the largest eigenvalue alone would miss smaller blocks. -/
theorem multidriver_gram_driver_span (hm : ∀ j, 2 < F.m j) :
    Submodule.span ℝ {v | ∃ t : ℝ, 2 < t ∧ gram F *ᵥ v = t • v} =
      Submodule.span ℝ (Set.range F.a) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨t, ht, he⟩
    rw [gram_action] at he
    have hz (k : Fin r) : F.P k *ᵥ v = 0 := by
      have h := congrArg (F.P k *ᵥ ·) he
      simp only [mulVec_sum, mulVec_add, mulVec_smul, F.kill, smul_zero, zero_add,
        mulVec_mulVec, F.proj] at h
      rw [Finset.sum_eq_single k] at h
      · simp only [ite_true] at h
        exact (smul_eq_zero.mp (show (t - 2) • (F.P k *ᵥ v) = 0 by
          rw [sub_smul, h, sub_self])).resolve_left (sub_pos.mpr ht).ne'
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have hmem : t • v ∈ Submodule.span ℝ (Set.range F.a) := by
      rw [← he]
      apply Submodule.sum_mem
      intro j _
      rw [hz, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    exact (Submodule.smul_mem_iff _ (by linarith : t ≠ 0)).mp hmem
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨F.m j, hm j, (multidriver_gram_eigenvalues F j).1⟩

end Drivers

section Gaussian

/-- Centered Gaussian density parametrized by standard deviation. -/
def gaussian (σ x : ℝ) : ℝ := exp (-x^2 / (2 * σ^2)) / (σ * √(2 * π))

def gaussianSquareRatio (σ τ x : ℝ) : ℝ := gaussian σ x ^ 2 / gaussian τ x

variable {σ τ : ℝ}

private def rate (σ τ : ℝ) := (2 * τ^2 - σ^2) / (2 * σ^2 * τ^2)

private theorem ratio_eq (hσ : 0 < σ) (hτ : 0 < τ) :
    gaussianSquareRatio σ τ = fun x : ℝ =>
      τ / (σ^2 * √(2 * π)) * exp (-rate σ τ * x^2) := by
  funext x
  have hex : -rate σ τ * x^2 =
      (-x^2 / (2 * σ^2) + -x^2 / (2 * σ^2)) - -x^2 / (2 * τ^2) := by
    unfold rate
    field_simp
    ring
  unfold gaussianSquareRatio gaussian
  rw [hex, exp_sub, exp_add]
  field_simp

/-- Finiteness of one plus the Pearson χ² divergence. -/
theorem gaussian_chi2_finite_iff (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (gaussianSquareRatio σ τ) ↔ σ^2 < 2 * τ^2 := by
  rw [ratio_eq hσ hτ, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)),
    integrable_exp_neg_mul_sq_iff]
  unfold rate
  rw [div_pos_iff_of_pos_right (by positivity), sub_pos]

theorem gaussian_square_ratio_integral (hσ : 0 < σ) (hτ : 0 < τ)
    (h : σ^2 < 2 * τ^2) :
    ∫ x, gaussianSquareRatio σ τ x = τ^2 / (σ * √(2 * τ^2 - σ^2)) := by
  have hd := sub_pos.mpr h
  have hr : 0 < rate σ τ := by unfold rate; positivity
  rw [ratio_eq hσ hτ, integral_const_mul, integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    div_pow, mul_pow, sq_sqrt hd.le]
  unfold rate
  field_simp

/-- At the threshold the ratio is constant. Above it the ratio grows with |x|. -/
theorem gaussian_square_ratio_mono_abs (hσ : 0 < σ) (hτ : 0 < τ)
    (h : 2 * τ^2 ≤ σ^2) {x y : ℝ} (hxy : |x| ≤ |y|) :
    gaussianSquareRatio σ τ x ≤ gaussianSquareRatio σ τ y := by
  have hr : rate σ τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)
  rw [ratio_eq hσ hτ]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hxy) (neg_nonneg.mpr hr))) (by positivity)

/-- The positive lower bound includes equality at the variance threshold.
Use the extended integral to express divergence without the Bochner zero convention. -/
theorem gaussian_chi2_divergent (hσ : 0 < σ) (hτ : 0 < τ) (h : 2 * τ^2 ≤ σ^2) :
    (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ gaussianSquareRatio σ τ x) ∧
    ¬ Integrable (gaussianSquareRatio σ τ) ∧
    (∫⁻ x, ENNReal.ofReal (gaussianSquareRatio σ τ x)) = ⊤ := by
  have hp : 0 < gaussianSquareRatio σ τ 0 := by rw [ratio_eq hσ hτ]; positivity
  have hl (x : ℝ) : gaussianSquareRatio σ τ 0 ≤ gaussianSquareRatio σ τ x :=
    gaussian_square_ratio_mono_abs hσ hτ h (by simp)
  have hn := (gaussian_chi2_finite_iff hσ hτ).not.mpr (not_lt.mpr h)
  refine ⟨⟨_, hp, hl⟩, hn, ?_⟩
  have hc : Continuous (gaussianSquareRatio σ τ) := by rw [ratio_eq hσ hτ]; fun_prop
  by_contra ht
  exact hn ((lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (ae_of_all _ fun x => hp.le.trans (hl x))).mp ht)

end Gaussian

end CascadeVNext.ConditionalGaussianRisk

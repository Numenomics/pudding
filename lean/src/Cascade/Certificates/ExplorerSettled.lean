import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic

/-!
# When has an explorer settled in its basin?

Cascade starts short chains ("explorers") to find posterior modes. From the
stored draws `x₁, …, xₙ` in `ℝᵈ` and the gradients `gᵢ = ∇ log p(xᵢ)` it computes

`V = -(1 / (n d)) ∑ᵢ ⟨xᵢ - x̄, gᵢ⟩`

and calls the explorer settled if `V` is close to one.

## What is proven

1. `V` does not change under an invertible affine change of coordinates, nor if
   one constant vector is added to all gradients.
2. For every center `c`, `-(1/n) ∑ᵢ ⟨xᵢ - c, gᵢ⟩ = d V - ⟨x̄ - c, ḡ⟩`. In a basin
   with gradient `-P (x - m)`, `d V = tr(P Sₙ)` for the sample covariance `Sₙ`
   with divisor `n`. A chain that never moved has `V = 0`.
3. If the draws satisfy the Stein identity `E ⟨xᵢ - m, gᵢ⟩ = -d`, then
   `E[1 - V] = -(1/d) E ⟨x̄ - m, ḡ⟩`. In a Gaussian basin this is
   `E |x̄ - m|²_P / d ≥ 0`. The identity holds for a law with mean `m` and
   covariance `P⁻¹`.
4. `√(1 + 1/e) ≤ r` is the same as `1/e ≤ r² - 1`; `r = 21/20` gives `41/400`.
5. Doubling the number of draws stops below twice the needed length, and a cap
   is never exceeded if the first length does not exceed it.
6. The Good–Turing bound on the unseen mass holds for independent starts with
   different laws, and still holds if labels are split further.
7. The exact change of the number of singletons if one explorer gets a label of
   its own.
8. The integer kernels meet their specifications for all `u32` inputs.

## What is only assumed

* The Stein identity in part 3 is a hypothesis about the chain. It holds for a
  stationary chain if the density decays at infinity. Nothing here shows that a
  given explorer is stationary.
* **`V ≈ 1` does not show that the explorer found the right basin or all
  basins.** `V` sees only the draws and their gradients. A chain trapped in a
  wrong basin satisfies the Stein identity of that basin and does look settled.
* Part 3 is a statement on the mean of `V`. It bounds neither the variance of
  `V` nor the probability of a wrong decision, and `V ≈ 1` in one run does not
  imply the Stein identity.
* `V` may be negative away from a Gaussian basin. The unsigned kernel input
  cannot express that, so the caller has to clamp a negative value to zero.
* Part 6 needs independent starts and the basin of each start as its label. The
  unseen mass is that of a new start whose law is that of a uniformly chosen
  old one.
-/

namespace Cascade.Certificates.ExplorerSettled

open scoped BigOperators Matrix
open MeasureTheory Finset

/-! ## 1. The statistic and its invariances -/

section Statistic

variable {n d : ℕ}

/-- Average of `n` vectors. -/
noncomputable def mean (x : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i, x i

/-- `V = -(1 / (n d)) ∑ᵢ ⟨xᵢ - x̄, gᵢ⟩`. -/
noncomputable def virial (x g : Fin n → Fin d → ℝ) : ℝ :=
  -(1 / ((n : ℝ) * d)) * ∑ i, (x i - mean x) ⬝ᵥ g i

/-- Sample covariance with divisor `n`. -/
noncomputable def sampleCov (x : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, Matrix.vecMulVec (x i - mean x) (x i - mean x)

theorem sum_sub_mean (x : Fin n → Fin d → ℝ) : ∑ i, (x i - mean x) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, mean,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul, sub_self]

theorem sum_sub_mean_dotProduct (x : Fin n → Fin d → ℝ) (c : Fin d → ℝ) :
    ∑ i, (x i - mean x) ⬝ᵥ c = 0 := by
  rw [← sum_dotProduct, sum_sub_mean, zero_dotProduct]

/-- A constant vector added to all gradients does not change `V`. -/
theorem virial_add_const (x g : Fin n → Fin d → ℝ) (c : Fin d → ℝ) :
    virial x (fun i => g i + c) = virial x g := by
  simp only [virial, dotProduct_add, sum_add_distrib, sum_sub_mean_dotProduct, add_zero]

theorem mean_affine (hn : n ≠ 0) (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) :
    mean (fun i => A *ᵥ x i + b) = A *ᵥ mean x + b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mean, mean, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul,
    Matrix.mulVec_smul, Matrix.mulVec_sum]

/-- `V` does not change under `x ↦ A x + b`, `g ↦ (A⁻¹)ᵀ g` for invertible `A`. -/
theorem virial_affine (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) (b : Fin d → ℝ)
    (x g : Fin n → Fin d → ℝ) :
    virial (fun i => A *ᵥ x i + b) (fun i => (A⁻¹)ᵀ *ᵥ g i) = virial x g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [virial]
  · unfold virial
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [mean_affine hn.ne', add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
      Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec, dotProduct_comm]

/-- A chain that never moved has `V = 0`, so it does not look settled. -/
theorem virial_const (c : Fin d → ℝ) (g : Fin n → Fin d → ℝ) :
    virial (fun _ => c) g = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [virial]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have : mean (fun _ : Fin n => c) = c := by
      rw [mean, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hn', one_smul]
    simp [virial, this]

/-! ## 2. Other centers and Gaussian basins -/

theorem dim_mul_virial (x g : Fin n → Fin d → ℝ) :
    (d : ℝ) * virial x g = -(1 / (n : ℝ)) * ∑ i, (x i - mean x) ⬝ᵥ g i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dotProduct]
  · have hd' : (d : ℝ) ≠ 0 := by positivity
    unfold virial
    rw [one_div, one_div, mul_inv]
    field_simp

/-- The same sum around any center `c` differs from `d V` by `⟨x̄ - c, ḡ⟩`. -/
theorem virial_shift (x g : Fin n → Fin d → ℝ) (c : Fin d → ℝ) :
    -(1 / (n : ℝ)) * ∑ i, (x i - c) ⬝ᵥ g i =
      d * virial x g - (mean x - c) ⬝ᵥ mean g := by
  have h : ∑ i, (x i - c) ⬝ᵥ g i =
      ∑ i, (x i - mean x) ⬝ᵥ g i + (mean x - c) ⬝ᵥ ∑ i, g i := by
    rw [dotProduct_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_dotProduct, sub_add_sub_cancel]
  rw [dim_mul_virial, h, mean, mean, dotProduct_smul, smul_eq_mul]
  ring

/-- In a basin with gradient `-P (x - m)`, `d V` is the average of the squared
`P`-distance to the sample mean. `P` need not be symmetric. -/
theorem dim_mul_virial_gaussian (P : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) :
    (d : ℝ) * virial x (fun i => -(P *ᵥ (x i - m))) =
      1 / (n : ℝ) * ∑ i, (x i - mean x) ⬝ᵥ P *ᵥ (x i - mean x) := by
  have h : (fun i => -(P *ᵥ (x i - m))) =
      fun i => -(P *ᵥ (x i - mean x)) + -(P *ᵥ (mean x - m)) := by
    funext i
    rw [← neg_add, ← Matrix.mulVec_add, sub_add_sub_cancel]
  rw [h, virial_add_const, dim_mul_virial]
  simp only [dotProduct_neg, sum_neg_distrib]
  ring

/-- In a basin with gradient `-P (x - m)`, `d V = tr(P Sₙ)`. -/
theorem dim_mul_virial_gaussian_trace (P : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) :
    (d : ℝ) * virial x (fun i => -(P *ᵥ (x i - m))) = (P * sampleCov x).trace := by
  rw [dim_mul_virial_gaussian, sampleCov, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, smul_eq_mul, one_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem mean_gaussian_gradient (hn : n ≠ 0) (P : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) :
    mean (fun i => -(P *ᵥ (x i - m))) = -(P *ᵥ (mean x - m)) := by
  have h : (fun i => -(P *ᵥ (x i - m))) = fun i => (-P) *ᵥ x i + P *ᵥ m := by
    funext i
    rw [Matrix.mulVec_sub, Matrix.neg_mulVec]
    abel
  rw [h, mean_affine hn, Matrix.mulVec_sub, Matrix.neg_mulVec]
  abel

/-- The average squared `P`-distance to `m` is `d V` plus that of the sample mean. -/
theorem gaussian_energy_eq (hn : n ≠ 0) (P : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) :
    1 / (n : ℝ) * ∑ i, (x i - m) ⬝ᵥ P *ᵥ (x i - m) =
      d * virial x (fun i => -(P *ᵥ (x i - m))) + (mean x - m) ⬝ᵥ P *ᵥ (mean x - m) := by
  have h := virial_shift x (fun i => -(P *ᵥ (x i - m))) m
  rw [mean_gaussian_gradient hn] at h
  simp only [dotProduct_neg, sum_neg_distrib] at h
  linarith

/-- `V ≥ 0` in a Gaussian basin with a nonnegative quadratic form. -/
theorem virial_gaussian_nonneg (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ v, 0 ≤ v ⬝ᵥ P *ᵥ v) (m : Fin d → ℝ) (x : Fin n → Fin d → ℝ) :
    0 ≤ virial x (fun i => -(P *ᵥ (x i - m))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [virial]
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine nonneg_of_mul_nonneg_right ?_ hd'
    rw [dim_mul_virial_gaussian]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hP _)

/-- `V ≥ 0` in a Gaussian basin with positive semidefinite precision. -/
theorem virial_gaussian_nonneg_of_posSemidef {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (m : Fin d → ℝ) (x : Fin n → Fin d → ℝ) :
    0 ≤ virial x (fun i => -(P *ᵥ (x i - m))) :=
  virial_gaussian_nonneg P (fun v => by simpa using hP.dotProduct_mulVec_nonneg v) m x

end Statistic

/-! ## 3. The mean of the statistic for a stationary chain -/

section Expectation

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If every draw satisfies the Stein identity, then
`E[1 - V] = -(1/d) E ⟨x̄ - m, ḡ⟩`. No integrability has to be assumed: the Stein
identity gives that of `⟨xᵢ - m, gᵢ⟩` as `d ≠ 0`, and if `⟨x̄ - m, ḡ⟩` is not
integrable, both Bochner integrals are zero by convention. -/
theorem expect_one_sub_virial [IsProbabilityMeasure μ] (hn : n ≠ 0) (hd : d ≠ 0)
    (X G : Fin n → Ω → Fin d → ℝ) (m : Fin d → ℝ)
    (hStein : ∀ i, ∫ ω, (X i ω - m) ⬝ᵥ G i ω ∂μ = -(d : ℝ)) :
    ∫ ω, (1 - virial (fun i => X i ω) (fun i => G i ω)) ∂μ =
      -(1 / (d : ℝ)) *
        ∫ ω, (mean (fun i => X i ω) - m) ⬝ᵥ mean (fun i => G i ω) ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hint : ∀ i, Integrable (fun ω => (X i ω - m) ⬝ᵥ G i ω) μ := by
    intro i
    by_contra h
    have h0 := hStein i
    rw [integral_undef h] at h0
    exact hd' (by linarith)
  set F : Ω → ℝ := fun ω => 1 + 1 / ((n : ℝ) * d) * ∑ i, (X i ω - m) ⬝ᵥ G i ω with hF
  set R : Ω → ℝ := fun ω => (mean (fun i => X i ω) - m) ⬝ᵥ mean (fun i => G i ω) with hR
  have hsplit : (fun ω => 1 - virial (fun i => X i ω) (fun i => G i ω)) =
      fun ω => F ω + -(1 / (d : ℝ)) * R ω := by
    funext ω
    have h := virial_shift (fun i => X i ω) (fun i => G i ω) m
    have hV : virial (fun i => X i ω) (fun i => G i ω) =
        1 / (d : ℝ) * (-(1 / (n : ℝ)) * ∑ i, (X i ω - m) ⬝ᵥ G i ω + R ω) := by
      rw [h, hR]
      field_simp
      ring
    rw [hV, hF]
    field_simp
    ring
  have hsumInt : Integrable (fun ω => ∑ i, (X i ω - m) ⬝ᵥ G i ω) μ :=
    integrable_finsetSum _ fun i _ => hint i
  have hFint : Integrable F μ := (integrable_const _).add (hsumInt.const_mul _)
  have hF0 : ∫ ω, F ω ∂μ = 0 := by
    rw [hF, integral_add (integrable_const _) (hsumInt.const_mul _), integral_const_mul,
      integral_finsetSum _ fun i _ => hint i]
    simp only [hStein, integral_const, probReal_univ, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hsplit]
  by_cases hRint : Integrable R μ
  · rw [integral_add hFint (hRint.const_mul _), hF0, zero_add, integral_const_mul]
  · have hnot : ¬ Integrable (fun ω => F ω + -(1 / (d : ℝ)) * R ω) μ := by
      intro h
      have h2 := (h.sub hFint).const_mul (-(d : ℝ))
      refine hRint (h2.congr (Filter.Eventually.of_forall fun ω => ?_))
      simp only [Pi.sub_apply]
      field_simp
      ring
    rw [integral_undef hnot, integral_undef hRint, mul_zero]

/-- In a Gaussian basin the shortfall of `V` is the squared `P`-distance of the
sample mean to `m`, per dimension. -/
theorem expect_one_sub_virial_gaussian [IsProbabilityMeasure μ] (hn : n ≠ 0) (hd : d ≠ 0)
    (P : Matrix (Fin d) (Fin d) ℝ) (X : Fin n → Ω → Fin d → ℝ) (m : Fin d → ℝ)
    (hStein : ∀ i, ∫ ω, (X i ω - m) ⬝ᵥ -(P *ᵥ (X i ω - m)) ∂μ = -(d : ℝ)) :
    ∫ ω, (1 - virial (fun i => X i ω) (fun i => -(P *ᵥ (X i ω - m)))) ∂μ =
      (∫ ω, (mean (fun i => X i ω) - m) ⬝ᵥ P *ᵥ (mean (fun i => X i ω) - m) ∂μ) / d := by
  rw [expect_one_sub_virial hn hd X (fun i ω => -(P *ᵥ (X i ω - m))) m hStein]
  simp only [mean_gaussian_gradient hn, dotProduct_neg, integral_neg]
  ring

/-- In a Gaussian basin `V` falls short of one on average. -/
theorem expect_one_sub_virial_gaussian_nonneg [IsProbabilityMeasure μ] (hn : n ≠ 0)
    (hd : d ≠ 0) (P : Matrix (Fin d) (Fin d) ℝ) (hP : ∀ v, 0 ≤ v ⬝ᵥ P *ᵥ v)
    (X : Fin n → Ω → Fin d → ℝ) (m : Fin d → ℝ)
    (hStein : ∀ i, ∫ ω, (X i ω - m) ⬝ᵥ -(P *ᵥ (X i ω - m)) ∂μ = -(d : ℝ)) :
    0 ≤ ∫ ω, (1 - virial (fun i => X i ω) (fun i => -(P *ᵥ (X i ω - m)))) ∂μ := by
  rw [expect_one_sub_virial_gaussian hn hd P X m hStein]
  exact div_nonneg (integral_nonneg fun ω => hP _) (by positivity)

/-- If the sample mean is as precise as that of `e` independent draws,
`E |x̄ - m|²_P = d / e`, then the mean shortfall of `V` is `1 / e`. -/
theorem expect_one_sub_virial_gaussian_of_ess [IsProbabilityMeasure μ] (hn : n ≠ 0)
    (hd : d ≠ 0) (P : Matrix (Fin d) (Fin d) ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (m : Fin d → ℝ) (e : ℝ)
    (hStein : ∀ i, ∫ ω, (X i ω - m) ⬝ᵥ -(P *ᵥ (X i ω - m)) ∂μ = -(d : ℝ))
    (hess : ∫ ω, (mean (fun i => X i ω) - m) ⬝ᵥ P *ᵥ (mean (fun i => X i ω) - m) ∂μ =
      d / e) :
    ∫ ω, (1 - virial (fun i => X i ω) (fun i => -(P *ᵥ (X i ω - m)))) ∂μ = 1 / e := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [expect_one_sub_virial_gaussian hn hd P X m hStein, hess]
  field_simp

/-- The Stein identity holds for every law with second moments `C` around `m`
if `P C = 1`, hence for the Gaussian law with mean `m` and precision `P`. -/
theorem stein_of_second_moments (P C : Matrix (Fin d) (Fin d) ℝ) (hPC : P * C = 1)
    (Y : Ω → Fin d → ℝ) (m : Fin d → ℝ)
    (hint : ∀ a b, Integrable (fun ω => (Y ω a - m a) * (Y ω b - m b)) μ)
    (hcov : ∀ a b, ∫ ω, (Y ω a - m a) * (Y ω b - m b) ∂μ = C a b) :
    ∫ ω, (Y ω - m) ⬝ᵥ -(P *ᵥ (Y ω - m)) ∂μ = -(d : ℝ) := by
  have h : ∀ ω, (Y ω - m) ⬝ᵥ -(P *ᵥ (Y ω - m)) =
      -∑ a, ∑ b, P a b * ((Y ω b - m b) * (Y ω a - m a)) := by
    intro ω
    rw [dotProduct_neg]
    refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
    rw [Matrix.mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [Pi.sub_apply]
    ring
  have hterm : ∀ a b, Integrable (fun ω => P a b * ((Y ω b - m b) * (Y ω a - m a))) μ :=
    fun a b => (hint b a).const_mul _
  have h2 : ∀ a, ∫ ω, ∑ b, P a b * ((Y ω b - m b) * (Y ω a - m a)) ∂μ = (P * C) a a := by
    intro a
    refine (integral_finsetSum _ fun b _ => hterm a b).trans ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [integral_const_mul, hcov]
  have h3 : ∫ ω, ∑ a, ∑ b, P a b * ((Y ω b - m b) * (Y ω a - m a)) ∂μ = d := by
    refine (integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b).trans ?_
    simp [h2, hPC]
  rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_neg, h3]

/-- The Stein identity holds for the Gaussian law with mean `m` and covariance `C`
in a basin with precision `P = C⁻¹`. -/
theorem stein_multivariateGaussian (P C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosSemidef)
    (hPC : P * C = 1) (m : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (y.ofLp - m.ofLp) ⬝ᵥ -(P *ᵥ (y.ofLp - m.ofLp))
      ∂(ProbabilityTheory.multivariateGaussian m C) = -(d : ℝ) := by
  have hL2 : ∀ a, MemLp (fun y : EuclideanSpace ℝ (Fin d) => y a) 2
      (ProbabilityTheory.multivariateGaussian m C) := fun a =>
    ProbabilityTheory.IsGaussian.memLp_two_id.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) a)
  have hmean : ∀ a, ∫ y, y a ∂(ProbabilityTheory.multivariateGaussian m C) = m a := by
    intro a
    have h := (EuclideanSpace.proj (𝕜 := ℝ) a :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
        (ProbabilityTheory.IsGaussian.integrable_id
          (μ := ProbabilityTheory.multivariateGaussian m C))
    simp only [id, ProbabilityTheory.integral_id_multivariateGaussian] at h
    exact h
  have hcov : ∀ a b, ∫ y, (y a - m a) * (y b - m b)
      ∂(ProbabilityTheory.multivariateGaussian m C) = C a b := by
    intro a b
    have h := ProbabilityTheory.covariance_eval_multivariateGaussian (μ := m) hC a b
    rw [ProbabilityTheory.covariance, hmean, hmean] at h
    exact h
  have : IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian m C) := inferInstance
  generalize ProbabilityTheory.multivariateGaussian m C = ν at *
  exact stein_of_second_moments P C hPC (fun y : EuclideanSpace ℝ (Fin d) => y.ofLp) m.ofLp
    (fun a b => ((hL2 a).sub (memLp_const (m a))).integrable_mul
      ((hL2 b).sub (memLp_const (m b)))) hcov

end Expectation

/-! ## 4. The tolerance -/

/-- A bound `r` on `√(1 + 1/e)` is a bound `r² - 1` on `1/e`. -/
theorem sqrt_one_add_inv_le_iff {r : ℝ} (hr : 0 ≤ r) (e : ℝ) :
    √(1 + 1 / e) ≤ r ↔ 1 / e ≤ r ^ 2 - 1 := by
  rw [Real.sqrt_le_left hr]
  constructor <;> intro h <;> linarith

theorem sqrt_one_add_inv_le_21_20_iff (e : ℝ) :
    √(1 + 1 / e) ≤ 21 / 20 ↔ 1 / e ≤ 41 / 400 := by
  rw [sqrt_one_add_inv_le_iff (by norm_num)]
  norm_num

/-! ## 5. Doubling the number of draws -/

/-- Doubling from `n₀` first reaches `N` at a length below `2 N`. -/
theorem doubling_stop {n₀ N : ℕ} (h0 : 1 ≤ n₀) (hN : n₀ ≤ N) :
    ∃ k, N ≤ n₀ * 2 ^ k ∧ (∀ j < k, n₀ * 2 ^ j < N) ∧ n₀ * 2 ^ k < 2 * N := by
  have hex : ∃ k, N ≤ n₀ * 2 ^ k :=
    ⟨N, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ h0)⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.mp (Nat.find_min hex hj), ?_⟩
  rcases hk : Nat.find hex with _ | k
  · simp only [pow_zero, mul_one]
    omega
  · have := not_le.mp (Nat.find_min hex (m := k) (by omega))
    rw [pow_succ, ← mul_assoc]
    omega

/-- Specification of the next length: double, but not beyond the cap. -/
def nextDraws (cap cur : ℕ) : ℕ :=
  min (2 * cur) cap

/-- After `k` steps from `n₀ ≤ C` the length is `min (n₀ 2ᵏ) C`. -/
theorem nextDraws_iterate {n₀ C : ℕ} (h : n₀ ≤ C) (k : ℕ) :
    (nextDraws C)^[k] n₀ = min (n₀ * 2 ^ k) C := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nextDraws, pow_succ, ← mul_assoc]
    omega

/-- The cap is never exceeded if the first length does not exceed it. -/
theorem nextDraws_iterate_le {n₀ C : ℕ} (h : n₀ ≤ C) (k : ℕ) :
    (nextDraws C)^[k] n₀ ≤ C := by
  rw [nextDraws_iterate h]
  exact min_le_right _ _

/-- Without a condition on `n₀`, the cap holds from the first step on. -/
theorem nextDraws_iterate_succ_le (n₀ C k : ℕ) : (nextDraws C)^[k + 1] n₀ ≤ C := by
  rw [Function.iterate_succ_apply']
  exact min_le_right _ _

/-- Capped doubling first reaches the smaller of the needed length and the cap
at a length below twice the needed one and within the cap. -/
theorem capped_doubling_stop {n₀ N C : ℕ} (h0 : 1 ≤ n₀) (hN : n₀ ≤ N) (hC : n₀ ≤ C) :
    ∃ k, min N C ≤ (nextDraws C)^[k] n₀ ∧ (∀ j < k, (nextDraws C)^[j] n₀ < min N C) ∧
      (nextDraws C)^[k] n₀ < 2 * N ∧ (nextDraws C)^[k] n₀ ≤ C := by
  obtain ⟨k, h1, h2, h3⟩ := doubling_stop h0 (le_min hN hC)
  refine ⟨k, ?_, fun j hj => ?_, ?_, nextDraws_iterate_le hC k⟩
  · rw [nextDraws_iterate hC]
    omega
  · rw [nextDraws_iterate hC]
    have := h2 j hj
    omega
  · rw [nextDraws_iterate hC]
    omega

/-! ## 6. Singletons and labels -/

section Singletons

variable {ι β γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [DecidableEq γ]

/-- Number of indices whose label no other index has. -/
def singletonCount (f : ι → β) : ℕ :=
  (univ.filter fun i => ∀ j, j ≠ i → f j ≠ f i).card

/-- Number of indices with the same label as `i`, `i` included. -/
def classSize (f : ι → β) (i : ι) : ℕ :=
  (univ.filter fun j => f j = f i).card

/-- Splitting labels further never lowers the number of singletons. So any set
of explorers may get labels of their own. -/
theorem singletonCount_le_of_refines (f : ι → β) (g : ι → γ)
    (h : ∀ i j, g i = g j → f i = f j) : singletonCount f ≤ singletonCount g := by
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact fun j hj hg => hi j hj (h j i hg)

/-- A new label for `i` alone adds nothing if `i` was a singleton, two if `i` was
in a pair (its partner becomes a singleton as well) and one otherwise. -/
theorem singletonCount_update_fresh (f : ι → β) (i : ι) (b : β)
    (hb : ∀ j, j ≠ i → f j ≠ b) :
    singletonCount (Function.update f i b) = singletonCount f +
      (if classSize f i = 1 then 0 else if classSize f i = 2 then 2 else 1) := by
  have hnew : ∀ j, (∀ k, k ≠ j → Function.update f i b k ≠ Function.update f i b j) ↔
      j = i ∨ ∀ k, k ≠ j → k ≠ i → f k ≠ f j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [true_or, iff_true]
      intro k hk
      rw [Function.update_of_ne hk, Function.update_self]
      exact hb k hk
    · simp only [hj, false_or, Function.update_of_ne hj]
      constructor
      · intro h k hk hki
        simpa [Function.update_of_ne hki] using h k hk
      · intro h k hk
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
          exact (hb j hj).symm
        · rw [Function.update_of_ne hki]
          exact h k hk hki
  have hset : (univ.filter fun j => ∀ k, k ≠ j →
      Function.update f i b k ≠ Function.update f i b j) =
      univ.filter fun j => j = i ∨ ∀ k, k ≠ j → k ≠ i → f k ≠ f j :=
    filter_congr fun j _ => hnew j
  have himem : i ∈ univ.filter fun j => f j = f i := by simp
  unfold singletonCount
  rw [hset]
  by_cases h1 : classSize f i = 1
  · rw [ite_eq_left h1, add_zero]
    have hcls : (univ.filter fun j => f j = f i) = {i} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      rw [ha] at himem ⊢
      rw [mem_singleton.mp himem]
    have hi : ∀ k, f k = f i → k = i := by
      intro k hk
      have : k ∈ univ.filter fun j => f j = f i := by simp [hk]
      rw [hcls] at this
      exact mem_singleton.mp this
    congr 1
    refine filter_congr fun j _ => ?_
    constructor
    · rintro (rfl | h)
      · exact fun k hk hf => hk (hi k hf)
      · intro k hk hf
        by_cases hki : k = i
        · subst hki
          exact hk (hi j hf.symm).symm
        · exact h k hk hki hf
    · exact fun h => Or.inr fun k hk _ => h k hk
  · rw [ite_eq_right h1]
    have hex : ∃ p, p ≠ i ∧ f p = f i := by
      by_contra hno
      push Not at hno
      refine h1 (card_eq_one.mpr ⟨i, ?_⟩)
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => by_contra fun hne => hno j hne hj, fun hj => by rw [hj]⟩
    obtain ⟨p, hpi, hpf⟩ := hex
    have hi_old : i ∉ univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j := by
      simp only [mem_filter, mem_univ, true_and, not_forall]
      exact ⟨p, hpi, fun h => h hpf⟩
    by_cases h2 : classSize f i = 2
    · rw [ite_eq_left h2]
      have hcls : ∀ k, f k = f i → k = i ∨ k = p := by
        have hsub : ({i, p} : Finset ι) ⊆ univ.filter fun j => f j = f i := by
          intro k hk
          rcases mem_insert.mp hk with rfl | hk
          · simp
          · simp [mem_singleton.mp hk, hpf]
        have heq := eq_of_subset_of_card_le hsub
          (by rw [card_pair hpi.symm]; exact h2.le)
        intro k hk
        have : k ∈ univ.filter fun j => f j = f i := by simp [hk]
        rw [← heq] at this
        simpa using this
      have hp_old : p ∉ univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j := by
        simp only [mem_filter, mem_univ, true_and, not_forall]
        exact ⟨i, hpi.symm, fun h => h hpf.symm⟩
      have hip : i ∉ insert p (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j) := by
        rw [mem_insert, not_or]
        exact ⟨hpi.symm, hi_old⟩
      rw [show (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j).card + 2 =
        (insert i (insert p (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j))).card by
          rw [card_insert_of_notMem hip, card_insert_of_notMem hp_old]]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hji : f j = f i
          · rcases hcls j hji with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · refine Or.inr (Or.inr fun k hk hf => ?_)
            by_cases hki : k = i
            · subst hki
              exact hji hf.symm
            · exact h k hk hki hf
      · rintro (h | rfl | h)
        · exact Or.inl h
        · refine Or.inr fun k hk hki hf => ?_
          rcases hcls k (hf.trans hpf) with h' | h'
          · exact hki h'
          · exact hk h'
        · exact Or.inr fun k hk _ => h k hk
    · rw [ite_eq_right h2, ← card_insert_of_notMem hi_old]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hj : j = i
          · exact Or.inl hj
          refine Or.inr fun k hk hf => ?_
          by_cases hki : k = i
          · subst hki
            refine h2 ?_
            have : (univ.filter fun l => f l = f k) = {k, j} := by
              ext l
              simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
              constructor
              · intro hl
                by_contra hne
                rw [not_or] at hne
                exact h l hne.2 hne.1 (hl.trans hf)
              · rintro (rfl | rfl)
                · rfl
                · exact hf.symm
            rw [classSize, this, card_pair (Ne.symm hj)]
          · exact h k hk hki hf
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr fun k hk _ => h k hk

/-- A label of its own for one index never lowers the number of singletons. -/
theorem singletonCount_le_update_fresh (f : ι → β) (i : ι) (b : β)
    (hb : ∀ j, j ≠ i → f j ≠ b) :
    singletonCount f ≤ singletonCount (Function.update f i b) := by
  rw [singletonCount_update_fresh f i b hb]
  exact Nat.le_add_right _ _

end Singletons

/-! ## 7. Good–Turing for independent starts with different laws -/

section GoodTuring

variable {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- Average probability of basin `b` over the starts. -/
noncomputable def pooled (q : Fin n → β → ℝ) (b : β) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, q i b

/-- Expected pooled mass of the basins that no start hits. -/
noncomputable def unseenMass (q : Fin n → β → ℝ) : ℝ :=
  ∑ b, pooled q b * ∏ i, (1 - q i b)

/-- Closed form of the expected number of singletons. -/
noncomputable def singletonMass (q : Fin n → β → ℝ) : ℝ :=
  ∑ b, ∑ i, q i b * ∏ j ∈ univ.erase i, (1 - q j b)

/-- Mean of `F` if start `i` lands in basin `b` with probability `q i b`,
independently of the others. -/
noncomputable def expect (q : Fin n → β → ℝ) (F : (Fin n → β) → ℝ) : ℝ :=
  ∑ w : Fin n → β, (∏ i, q i (w i)) * F w

omit [DecidableEq β] in
theorem expect_prod (q h : Fin n → β → ℝ) :
    expect q (fun w => ∏ i, h i (w i)) = ∏ i, ∑ c, q i c * h i c := by
  unfold expect
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => prod_mul_distrib.symm

omit [DecidableEq β] in
theorem expect_sum {κ : Type*} (s : Finset κ) (q : Fin n → β → ℝ)
    (F : κ → (Fin n → β) → ℝ) :
    expect q (fun w => ∑ a ∈ s, F a w) = ∑ a ∈ s, expect q (F a) := by
  unfold expect
  simp only [mul_sum]
  exact sum_comm

omit [DecidableEq β] in
theorem expect_const_mul (q : Fin n → β → ℝ) (c : ℝ) (F : (Fin n → β) → ℝ) :
    expect q (fun w => c * F w) = c * expect q F := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun w _ => by ring

omit [DecidableEq β] in
theorem expect_const (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) (c : ℝ) :
    expect q (fun _ => c) = c := by
  have h := expect_prod q (fun _ _ => 1)
  simp only [prod_const_one, mul_one, hsum] at h
  have h2 := expect_const_mul q c (fun _ => 1)
  rw [h] at h2
  simpa using h2

omit [DecidableEq β] in
theorem expect_mono (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    {F G : (Fin n → β) → ℝ} (h : ∀ w, F w ≤ G w) : expect q F ≤ expect q G :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (prod_nonneg fun i _ => hq0 i _)

theorem sum_mul_ne_ite (p : β → ℝ) (hp : ∑ c, p c = 1) (b : β) :
    ∑ c, p c * (if c ≠ b then 1 else 0) = 1 - p b := by
  have h : ∀ c, p c * (if c ≠ b then 1 else 0) = p c - if c = b then p c else 0 := by
    intro c
    by_cases hc : c = b <;> simp [hc]
  simp only [h, sum_sub_distrib, hp, sum_ite_eq', mem_univ, ite_true]

/-- `unseenMass` is the expected pooled mass of the unseen basins. -/
theorem expect_unseen (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) :
    expect q (fun w => ∑ b, pooled q b * if ∀ i, w i ≠ b then 1 else 0) = unseenMass q := by
  rw [expect_sum, unseenMass]
  refine sum_congr rfl fun b _ => ?_
  rw [expect_const_mul]
  congr 1
  have h : (fun w : Fin n → β => if ∀ i, w i ≠ b then (1 : ℝ) else 0) =
      fun w => ∏ i, if w i ≠ b then (1 : ℝ) else 0 := by
    funext w
    rw [prod_boole]
    simp
  rw [h, expect_prod q (fun _ c => if c ≠ b then 1 else 0)]
  exact prod_congr rfl fun i _ => sum_mul_ne_ite (q i) (hsum i) b

/-- `singletonMass` is the expected number of starts that are alone in their basin. -/
theorem expect_singletonCount (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) :
    expect q (fun w => (singletonCount w : ℝ)) = singletonMass q := by
  let h : Fin n → β → Fin n → β → ℝ := fun i b j c =>
    if j = i then (if c = b then 1 else 0) else (if c ≠ b then 1 else 0)
  have hcount : (fun w : Fin n → β => (singletonCount w : ℝ)) =
      fun w => ∑ b, ∑ i, ∏ j, h i b j (w j) := by
    funext w
    rw [sum_comm, singletonCount, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have hterm : ∀ b, ∏ j, h i b j (w j) =
        (if w i = b then 1 else 0) * ∏ j ∈ univ.erase i, if w j ≠ b then (1 : ℝ) else 0 := by
      intro b
      rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [h]
      · exact prod_congr rfl fun j hj => by simp [h, ne_of_mem_erase hj]
    simp only [hterm, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [prod_boole]
    simp
  rw [hcount, expect_sum, singletonMass]
  refine sum_congr rfl fun b _ => ?_
  rw [expect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_prod q (h i b), ← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp [h]
  · refine prod_congr rfl fun j hj => ?_
    simp only [h, ite_eq_right (ne_of_mem_erase hj)]
    exact sum_mul_ne_ite (q j) (hsum j) b

omit [DecidableEq β] in
/-- The gap between expected singletons and `n` times the unseen mass. -/
theorem singletonMass_sub_unseenMass (q : Fin n → β → ℝ) :
    singletonMass q - n * unseenMass q =
      ∑ b, ∑ i, q i b ^ 2 * ∏ j ∈ univ.erase i, (1 - q j b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [singletonMass]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [singletonMass, unseenMass, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [pooled, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn', one_mul, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun j => 1 - q j b) (mem_univ i)]
    ring

omit [DecidableEq β] in
/-- `n U` is at most the expected number of singletons. Only `q i b ≤ 1` is
needed, neither a common law nor a total mass of one. -/
theorem mul_unseenMass_le_singletonMass (q : Fin n → β → ℝ) (hq1 : ∀ i b, q i b ≤ 1) :
    n * unseenMass q ≤ singletonMass q := by
  rw [← sub_nonneg, singletonMass_sub_unseenMass]
  exact sum_nonneg fun b _ => sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => sub_nonneg.mpr (hq1 j b))

omit [DecidableEq β] in
/-- Starts with different laws miss no more mass than the same number of starts
from the pooled law. -/
theorem unseenMass_le_pooled (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hq1 : ∀ i b, q i b ≤ 1) :
    unseenMass q ≤ ∑ b, pooled q b * (1 - pooled q b) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [unseenMass, pooled]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (sum_nonneg fun i _ => hq0 i b))
    have hz : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ 1 - q i b :=
      fun i _ => sub_nonneg.mpr (hq1 i b)
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (n : ℝ)⁻¹)
      (fun i => 1 - q i b) (fun _ _ => by positivity) (by simp [hn']) hz
    rw [Real.finsetProd_rpow _ _ hz] at h
    have hmean : ∑ i, (n : ℝ)⁻¹ * (1 - q i b) = 1 - pooled q b := by
      rw [← mul_sum, sum_sub_distrib, pooled]
      simp [mul_sub, hn']
    rw [hmean] at h
    have hprod : 0 ≤ ∏ i, (1 - q i b) := prod_nonneg hz
    calc ∏ i, (1 - q i b) = ((∏ i, (1 - q i b)) ^ (n : ℝ)⁻¹) ^ n :=
          (Real.rpow_inv_natCast_pow hprod hn.ne').symm
      _ ≤ (1 - pooled q b) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) h n

omit [DecidableEq β] in
theorem unseenMass_le_one (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hsum : ∀ i, ∑ b, q i b = 1) : unseenMass q ≤ 1 := by
  have hq1 : ∀ i b, q i b ≤ 1 := fun i b =>
    (single_le_sum (fun c _ => hq0 i c) (mem_univ b)).trans (hsum i).le
  calc unseenMass q ≤ ∑ b, pooled q b :=
        sum_le_sum fun b _ => mul_le_of_le_one_right
          (mul_nonneg (by positivity) (sum_nonneg fun i _ => hq0 i b))
          (prod_le_one₀ (fun i _ => sub_nonneg.mpr (hq1 i b)) fun i _ => by linarith [hq0 i b])
    _ = (n : ℝ)⁻¹ * n := by
        unfold pooled
        rw [← mul_sum, sum_comm]
        simp [hsum]
    _ ≤ 1 := inv_mul_le_one

/-- The Good–Turing bound still holds in expectation if labels are split further,
for instance if each unsettled explorer gets a label of its own. The split may
depend on the outcome. -/
theorem unseenMass_le_expect_goodTuring_of_refines {γ : Type*} [DecidableEq γ]
    (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b) (hsum : ∀ i, ∑ b, q i b = 1)
    (label : (Fin n → β) → Fin n → γ)
    (hlabel : ∀ w i j, label w i = label w j → w i = w j) :
    unseenMass q ≤
      expect q (fun w => ((singletonCount (label w) : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have hq1 : ∀ i b, q i b ≤ 1 := fun i b =>
    (single_le_sum (fun c _ => hq0 i c) (mem_univ b)).trans (hsum i).le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsingle : expect q (fun w => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) =
      (singletonMass q + 1) / ((n : ℝ) + 1) := by
    rw [← expect_singletonCount q hsum]
    have h1 : (fun w : Fin n → β => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) =
        fun w => ((n : ℝ) + 1)⁻¹ * ∑ a ∈ (univ : Finset Bool),
          (if a then (singletonCount w : ℝ) else 1) := by
      funext w
      simp [div_eq_inv_mul]
    rw [h1, expect_const_mul, expect_sum]
    simp [expect_const q hsum, div_eq_inv_mul]
  calc unseenMass q ≤ (singletonMass q + 1) / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hpos]
        linarith [mul_unseenMass_le_singletonMass q hq1, unseenMass_le_one q hq0 hsum]
    _ = _ := hsingle.symm
    _ ≤ _ := expect_mono q hq0 fun w => by
        have := singletonCount_le_of_refines w (label w) (hlabel w)
        gcongr

/-- `U ≤ E[(singletons + 1) / (n + 1)]` for independent starts with different laws. -/
theorem unseenMass_le_expect_goodTuring (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hsum : ∀ i, ∑ b, q i b = 1) :
    unseenMass q ≤ expect q (fun w => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) :=
  unseenMass_le_expect_goodTuring_of_refines q hq0 hsum (fun w => w) fun _ _ _ h => h

end GoodTuring

/-! ## 8. Integer kernels

The definitions below use `UInt32`, whose operations wrap like those of a Rust
`u32` in release mode. The theorems compare them with exact integers. -/

/-- `explorer_settled(v_milli, tol_milli)`. -/
def explorerSettled (vMilli tolMilli : UInt32) : UInt32 :=
  let gap := if vMilli ≤ 1000 then 1000 - vMilli else vMilli - 1000
  if gap ≤ tolMilli then 1 else 0

/-- `next_explorer_draws(have, cap)`. The sum is formed only if it stays within
the cap. -/
def nextExplorerDraws (cur cap : UInt32) : UInt32 :=
  if cur ≤ cap then (if cur ≤ cap - cur then cur + cur else cap) else cap

/-- The kernel answers one exactly if `|v_milli - 1000| ≤ tol_milli` over `ℤ`. -/
theorem explorerSettled_eq_one_iff (v tol : UInt32) :
    explorerSettled v tol = 1 ↔ |(v.toNat : ℤ) - 1000| ≤ (tol.toNat : ℤ) := by
  have h1000 : (1000 : UInt32).toNat = 1000 := rfl
  have hgap : (if v ≤ 1000 then 1000 - v else v - 1000).toNat =
      ((v.toNat : ℤ) - 1000).natAbs := by
    split_ifs with h
    · have h' := UInt32.le_iff_toNat_le.mp h
      rw [UInt32.toNat_sub_of_le _ _ h, h1000]
      omega
    · have h' : (1000 : UInt32) ≤ v := by
        rw [UInt32.le_iff_toNat_le] at h ⊢
        omega
      have h'' := UInt32.le_iff_toNat_le.mp h'
      rw [UInt32.toNat_sub_of_le _ _ h', h1000]
      omega
  have hiff : explorerSettled v tol = 1 ↔
      (if v ≤ 1000 then 1000 - v else v - 1000) ≤ tol := by
    unfold explorerSettled
    dsimp only
    by_cases h : (if v ≤ 1000 then 1000 - v else v - 1000) ≤ tol <;> simp [h]
  rw [hiff, UInt32.le_iff_toNat_le, hgap, Int.abs_eq_natAbs]
  exact Int.ofNat_le.symm

/-- The kernel answers only zero or one. -/
theorem explorerSettled_eq_zero_or_one (v tol : UInt32) :
    explorerSettled v tol = 0 ∨ explorerSettled v tol = 1 := by
  unfold explorerSettled
  dsimp only
  split_ifs <;> simp

/-- If `v_milli` is within `δ` of `1000 V`, then a settled verdict bounds `|V - 1|`. -/
theorem explorerSettled_sound {v tol : UInt32} {V δ : ℝ}
    (hround : |(v.toNat : ℝ) - 1000 * V| ≤ δ) (h : explorerSettled v tol = 1) :
    |V - 1| ≤ (tol.toNat + δ) / 1000 := by
  have h1 : |(v.toNat : ℝ) - 1000| ≤ (tol.toNat : ℝ) := by
    exact_mod_cast (explorerSettled_eq_one_iff v tol).mp h
  rw [abs_le] at *
  constructor <;> linarith [hround.1, hround.2, h1.1, h1.2]

/-- With rounding to the nearest integer, a tolerance of `102` keeps `|V - 1|`
within the bound `41/400` that belongs to `r = 21/20`. -/
theorem explorerSettled_sound_102 {v : UInt32} {V : ℝ}
    (hround : |(v.toNat : ℝ) - 1000 * V| ≤ 1 / 2) (h : explorerSettled v 102 = 1) :
    |V - 1| ≤ 41 / 400 := by
  have h2 := explorerSettled_sound hround h
  have h102 : ((102 : UInt32).toNat : ℝ) = 102 := by
    exact_mod_cast (rfl : (102 : UInt32).toNat = 102)
  rw [h102] at h2
  norm_num at h2 ⊢
  exact h2

/-- The kernel computes `min (2 have) cap` over `ℕ` for all inputs. -/
theorem nextExplorerDraws_toNat (cur cap : UInt32) :
    (nextExplorerDraws cur cap).toNat = nextDraws cap.toNat cur.toNat := by
  have hlt := cap.toNat_lt
  unfold nextExplorerDraws nextDraws
  split_ifs with h1 h2
  · have h1' := UInt32.le_iff_toNat_le.mp h1
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ h1] at h2
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1' := UInt32.le_iff_toNat_le.mp h1
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ h1] at h2
    omega
  · rw [UInt32.le_iff_toNat_le] at h1
    omega

theorem nextExplorerDraws_le_cap (cur cap : UInt32) :
    (nextExplorerDraws cur cap).toNat ≤ cap.toNat := by
  rw [nextExplorerDraws_toNat]
  exact min_le_right _ _

/-- The next length is never below `min have cap`. -/
theorem min_le_nextExplorerDraws (cur cap : UInt32) :
    min cur.toNat cap.toNat ≤ (nextExplorerDraws cur cap).toNat := by
  rw [nextExplorerDraws_toNat, nextDraws]
  omega

/-- The next length exceeds the present one exactly if `0 < have < cap`. -/
theorem lt_nextExplorerDraws_iff (cur cap : UInt32) :
    cur.toNat < (nextExplorerDraws cur cap).toNat ↔
      0 < cur.toNat ∧ cur.toNat < cap.toNat := by
  rw [nextExplorerDraws_toNat, nextDraws]
  omega

end Cascade.Certificates.ExplorerSettled

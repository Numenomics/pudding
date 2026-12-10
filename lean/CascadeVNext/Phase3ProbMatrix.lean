/-
  Cascade vNext — Phase 3 Wave 7 Batch T proofs (T1–T8).
  Proves every Prop of the frozen `Phase3ProbMatrixSpec`.
-/

import CascadeVNext.Phase3ProbMatrixSpec
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3ProbMatrix

open scoped BigOperators
open CascadeVNext.Phase3ProbMatrixSpec

/-! ## T1 -/

theorem schur_complement_2x2_pd : SchurComplement2x2PdProp := by
  intro a b c x y ha hD
  have h1 : a * (b / a) = b := by field_simp
  have key : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(2 * x * y + b / a * y ^ 2)) * h1
  · refine le_of_mul_le_mul_left ?_ ha
    rw [mul_zero, key]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))
  · constructor
    · intro hQ
      have h0 : (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 = 0 := by
        rw [← key, hQ, mul_zero]
      have hnn : 0 ≤ (a * c - b ^ 2) * y ^ 2 := mul_nonneg hD.le (sq_nonneg _)
      have hy2 : (a * c - b ^ 2) * y ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (a * x + b * y)]) hnn
      have hy : y = 0 := by
        rcases mul_eq_zero.1 hy2 with h | h
        · exact absurd h hD.ne'
        · exact mul_self_eq_zero.1 (by linear_combination h)
      have hxy : a * x + b * y = 0 :=
        mul_self_eq_zero.1 (by linear_combination h0 - hy2)
      have hax : a * x = 0 := by rw [hy] at hxy; linarith
      exact ⟨(mul_eq_zero.1 hax).resolve_left ha.ne', hy⟩
    · rintro ⟨rfl, rfl⟩
      ring

/-! ## T2 -/

theorem bivariate_gaussian_conditional_var_reduction :
    BivariateGaussianConditionalVarReductionProp := by
  intro σ ρ hσ h1 h2
  refine ⟨mul_nonneg hσ.le (by nlinarith), ?_, ?_⟩
  · nlinarith [mul_nonneg hσ.le (sq_nonneg ρ)]
  · intro hρ
    have hp : 0 < ρ ^ 2 := lt_of_le_of_ne (sq_nonneg ρ) (Ne.symm (pow_ne_zero 2 hρ))
    nlinarith [mul_pos hσ hp]

/-! ## T3 -/

private lemma mul_vecMulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    A * Matrix.vecMulVec w z = Matrix.vecMulVec (A.mulVec w) z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma vecMulVec_mul' {n : ℕ} (u v : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vecMulVec u v * B = Matrix.vecMulVec u (Matrix.vecMul v B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma vecMulVec_mul_vecMulVec' {n : ℕ} (u v w z : Fin n → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z =
      (dotProduct v w) • Matrix.vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sherman_morrison_rank1_identity : ShermanMorrisonRank1IdentityProp := by
  intro n A Ainv u v hA w z s hs
  have hw : A.mulVec w = u := by
    show A.mulVec (Ainv.mulVec u) = u
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hz : Matrix.vecMul v Ainv = z := rfl
  have hvw : dotProduct v w = s - 1 := by
    show _ = (1 + dotProduct v w) - 1
    ring
  have hc : (1 : ℝ) - 1 / s - 1 / s * (s - 1) = 0 := by
    have := mul_inv_cancel₀ hs
    simp only [one_div]
    linear_combination (-1 : ℝ) * this
  rw [add_mul, mul_sub, mul_sub, hA, Matrix.mul_smul, Matrix.mul_smul,
    mul_vecMulVec' A w z, vecMulVec_mul' u v Ainv, vecMulVec_mul_vecMulVec' u v w z,
    hw, hz, hvw, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (Matrix.vecMulVec u z i j) * hc

/-! ## T4 -/

theorem expected_quadratic_form_identity : ExpectedQuadraticFormIdentityProp := by
  intro m n p X A hp _hA μ
  have hμ : ∀ i, ∑ k, p k * X k i = μ i := fun i => rfl
  have reorder : ∀ g : Fin m → Fin n → Fin n → ℝ,
      ∑ k, p k * ∑ i, ∑ j, g k i j = ∑ i, ∑ j, ∑ k, p k * g k i j := by
    intro g
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have key : ∀ i j, ∑ k, p k * ((X k i - μ i) * A i j * (X k j - μ j)) =
      ∑ k, p k * (X k i * A i j * X k j) - μ i * A i j * μ j := by
    intro i j
    have e : ∀ k, p k * ((X k i - μ i) * A i j * (X k j - μ j)) =
        p k * (X k i * A i j * X k j) - μ i * A i j * (p k * X k j)
          - p k * X k i * A i j * μ j + p k * (μ i * A i j * μ j) := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => e k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hμ, hp]
    ring
  rw [reorder, reorder]
  simp only [key, Finset.sum_sub_distrib]
  ring

/-! ## T5 -/

theorem ridge_regression_optimal_lambda : RidgeRegressionOptimalLambdaProp := by
  intro θ σ2 s lam hσ hs hl mse hθ lamStar
  have ht : 0 < θ ^ 2 := lt_of_le_of_ne (sq_nonneg θ) (Ne.symm (pow_ne_zero 2 hθ))
  have hden : 0 < s * θ ^ 2 + σ2 := by positivity
  have h1 : mse lamStar = σ2 * θ ^ 2 / (s * θ ^ 2 + σ2) := by
    simp only [mse, lamStar]
    field_simp
  have h0 : mse 0 = σ2 / s := by
    simp only [mse]
    field_simp
    ring
  have hlam : mse lam = (s * σ2 + lam ^ 2 * θ ^ 2) / (s + lam) ^ 2 := by
    simp only [mse]
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h0, div_lt_div_iff₀ hden hs]
    nlinarith [mul_pos hσ hσ]
  · rw [h1, hlam, div_le_div_iff₀ hden (by positivity)]
    nlinarith [mul_nonneg hs.le (sq_nonneg (σ2 - lam * θ ^ 2))]

/-! ## T6 -/

theorem paley_zygmund_inequality_finite : PaleyZygmundInequalityFiniteProp := by
  intro n p Z θ hp hp1 hZ hμ hθ0 hθ1 μ m2
  have hsplit : ∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i * Z i +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ θ * μ ≤ Z i), p i * Z i = μ :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hle : ∑ i ∈ Finset.univ.filter (fun i => ¬ θ * μ ≤ Z i), p i ≤ 1 :=
    calc _ ≤ ∑ i, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => hp i)
      _ = 1 := hp1
  have hθμ : 0 ≤ θ * μ := mul_nonneg hθ0 hμ.le
  have hnot : ∑ i ∈ Finset.univ.filter (fun i => ¬ θ * μ ≤ Z i), p i * Z i ≤ θ * μ :=
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ θ * μ ≤ Z i), p i * (θ * μ) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (le_of_lt (not_le.1 (Finset.mem_filter.1 hi).2)) (hp i)
      _ = (∑ i ∈ Finset.univ.filter (fun i => ¬ θ * μ ≤ Z i), p i) * (θ * μ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (θ * μ) := mul_le_mul_of_nonneg_right hle hθμ
      _ = θ * μ := one_mul _
  have hA : (1 - θ) * μ ≤ ∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i * Z i := by
    linarith
  have hA0 : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith) hμ.le
  have hP : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i :=
    Finset.sum_nonneg fun i _ => hp i
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ.filter (fun i => θ * μ ≤ Z i)) (r := fun i => p i * Z i)
    (f := p) (g := fun i => p i * Z i ^ 2) (fun i _ => hp i)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  have hm2S : ∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i * Z i ^ 2 ≤ m2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _))
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have key : (1 - θ) ^ 2 * μ ^ 2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i) * m2 := by
    have hsq := mul_le_mul hA hA hA0 (hA0.trans hA)
    have hm := mul_le_mul_of_nonneg_left hm2S hP
    nlinarith
  rcases hm2.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hP
  · rw [div_le_iff₀ h]
    exact key

/-! ## T7 -/

theorem cantelli_one_sided_chebyshev_finite : CantelliOneSidedChebyshevFiniteProp := by
  intro n p X t hp hp1 ht μ v
  have hd0 : ∑ i, p i * (X i - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    exact sub_self μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hsum : ∑ i, p i * (t * (X i - μ) + v) ^ 2 = v * (t ^ 2 + v) := by
    have e : ∀ i, p i * (t * (X i - μ) + v) ^ 2 =
        t ^ 2 * (p i * (X i - μ) ^ 2) + 2 * t * v * (p i * (X i - μ)) + v ^ 2 * p i :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hd0, hp1]
    show t ^ 2 * v + 2 * t * v * 0 + v ^ 2 * 1 = v * (t ^ 2 + v)
    ring
  have h0 : 0 ≤ t ^ 2 + v := by positivity
  have hS : (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i - μ), p i) * (t ^ 2 + v) ^ 2 ≤
      v * (t ^ 2 + v) :=
    calc _ = ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i - μ), p i * (t ^ 2 + v) ^ 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i - μ),
            p i * (t * (X i - μ) + v) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i)
          have h := (Finset.mem_filter.1 hi).2
          have h1 : t ^ 2 + v ≤ t * (X i - μ) + v := by
            nlinarith [mul_le_mul_of_nonneg_left h ht.le]
          nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]
      _ ≤ ∑ i, p i * (t * (X i - μ) + v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _))
      _ = v * (t ^ 2 + v) := hsum
  have hpos : 0 < t ^ 2 + v := by positivity
  rw [le_div_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [hS]

/-! ## T8 -/

theorem fenchel_young_log_exp_duality : FenchelYoungLogExpDualityProp := by
  intro x y hx0
  have hx : Real.exp (Real.log x) = x := Real.exp_log hx0
  have key : Real.exp y = x * Real.exp (y - Real.log x) := by
    rw [Real.exp_sub, hx]
    field_simp
  have h2 : x * ((y - Real.log x) + 1) ≤ Real.exp y := by
    rw [key]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx0.le
  refine ⟨by nlinarith, ⟨fun heq => ?_, fun h => ?_⟩⟩
  · by_contra hne
    have h3 := Real.add_one_lt_exp (sub_ne_zero.2 hne)
    have h4 : x * ((y - Real.log x) + 1) < Real.exp y := by
      rw [key]
      exact mul_lt_mul_of_pos_left h3 hx0
    nlinarith
  · subst h
    rw [hx]
    ring

end CascadeVNext.Phase3ProbMatrix

#print axioms CascadeVNext.Phase3ProbMatrix.schur_complement_2x2_pd
#print axioms CascadeVNext.Phase3ProbMatrix.bivariate_gaussian_conditional_var_reduction
#print axioms CascadeVNext.Phase3ProbMatrix.sherman_morrison_rank1_identity
#print axioms CascadeVNext.Phase3ProbMatrix.expected_quadratic_form_identity
#print axioms CascadeVNext.Phase3ProbMatrix.ridge_regression_optimal_lambda
#print axioms CascadeVNext.Phase3ProbMatrix.paley_zygmund_inequality_finite
#print axioms CascadeVNext.Phase3ProbMatrix.cantelli_one_sided_chebyshev_finite
#print axioms CascadeVNext.Phase3ProbMatrix.fenchel_young_log_exp_duality

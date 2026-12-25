import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Identities for Subspace Discovery, PoE Score Matching, and Joint Diagonalization

Self-contained algebraic proofs supporting three algorithmic speedups in `numenomics-vnext`:

1. **Exact Score-Matching Lyapunov / Sylvester Reduction (`tce/poe.rs`):**
   Minimizing the weighted score-matching objective
   `L(P, b) = ∑ s, ‖r s • (P *ᵥ x s - b) + g s‖₂²`
   over symmetric `P` and intercept `b` eliminates `b*(P) = P *ᵥ x̄ + ḡ` identically and
   reduces global optimality to the exact `d × d` Lyapunov equation
   `A * P + P * A = -(B + Bᵀ)`, with unique closed-form symmetric solution in the
   eigenbasis of `A` whenever `λ i + λ j ≠ 0`.
2. **Exact Schur-Complement Block Elimination (`cascade/discover.rs`):**
   Solving the 2×2 block system `[H₁₁, H₁₂; H₂₁, D₂₂] [u; w] = [r₁; r₂]` with invertible
   (in particular, non-zero diagonal) `D₂₂` is equivalent to solving the reduced Schur system
   `(H₁₁ - H₁₂ D₂₂⁻¹ H₂₁) u = r₁ - H₁₂ D₂₂⁻¹ r₂` and back-substituting
   `w = D₂₂⁻¹ (r₂ - H₂₁ u)`. For symmetric block matrices with `H₂₁ = H₁₂ᵀ` and positive
   diagonal `D₂₂`, the Schur complement is symmetric and preserves positive (semi)definiteness.
3. **Orthogonal Similarity Preservation of Frobenius Norm (`cascade/v06/child_funnels.rs`):**
   For orthogonal `Q` (`Qᵀ * Q = 1`), `‖Qᵀ M Q‖_F² = ‖M‖_F²`, so minimizing off-diagonal
   Frobenius energy over a family of matrices is equivalent to maximizing diagonal sum of
   squares, and any orthogonal warmstart preserves the joint-diagonalization objective
   identically.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.DiscoverAndPoeIdentities

/-! ## 1. Exact Score-Matching Lyapunov / Sylvester Reduction (`tce/poe.rs`) -/

section ScoreMatchingLyapunov

variable {N d : ℕ}

/-- Weighted score-matching residual sum of squares
`L(P, b) = ∑ s, ∑ i, (r s * ((P *ᵥ x s) i - b i) + g s i) ^ 2`. -/
def scoreLoss (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) : ℝ :=
  ∑ s : Fin N, ∑ i : Fin d, (r s * ((P *ᵥ x s) i - b i) + g s i) ^ 2

/-- Weighted mean of locations `x̄ = (∑ s, (r s)^2 • x s) / (∑ s, (r s)^2)`. -/
def weightedMeanX (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ) : Fin d → ℝ :=
  let W := ∑ s : Fin N, (r s) ^ 2
  fun i => (∑ s : Fin N, (r s) ^ 2 * x s i) / W

/-- Weighted mean of scores `ḡ = (∑ s, r s • g s) / (∑ s, (r s)^2)`. -/
def weightedMeanG (g : Fin N → Fin d → ℝ) (r : Fin N → ℝ) : Fin d → ℝ :=
  let W := ∑ s : Fin N, (r s) ^ 2
  fun i => (∑ s : Fin N, r s * g s i) / W

/-- Optimal intercept `b*(P) = P *ᵥ x̄ + ḡ`. -/
def optimalIntercept (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  P *ᵥ weightedMeanX x r + weightedMeanG g r

/-- Centered locations `dx s = x s - x̄`. -/
def centeredX (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ) (s : Fin N) : Fin d → ℝ :=
  fun i => x s i - weightedMeanX x r i

/-- Centered scores `dg s = g s - r s • ḡ`. -/
def centeredG (g : Fin N → Fin d → ℝ) (r : Fin N → ℝ) (s : Fin N) : Fin d → ℝ :=
  fun i => g s i - r s * weightedMeanG g r i

/-- Weighted centered scatter matrix `A = ∑ s, (r s)^2 dx_s dx_sᵀ`. -/
def scatterA (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑ s : Fin N, (r s) ^ 2 * centeredX x r s i * centeredX x r s j

/-- Weighted centered cross-covariance `B = ∑ s, r s dx_s dg_sᵀ`. -/
def crossB (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑ s : Fin N, r s * centeredX x r s i * centeredG g r s j

/-- `scatterA` is symmetric. -/
theorem scatterA_transpose (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ) :
    (scatterA x r)ᵀ = scatterA x r := by
  ext i j
  simp only [transpose_apply, scatterA, of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Centered locations have zero `r^2`-weighted sum whenever `W = ∑ r_s^2 ≠ 0`. -/
lemma sum_r_sq_centeredX_eq_zero (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (hW : (∑ s : Fin N, (r s) ^ 2) ≠ 0) (i : Fin d) :
    ∑ s : Fin N, (r s) ^ 2 * centeredX x r s i = 0 := by
  simp only [centeredX, weightedMeanX, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [hW]
  ring

/-- Centered scores have zero `r`-weighted sum whenever `W = ∑ r_s^2 ≠ 0`. -/
lemma sum_r_centeredG_eq_zero (g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (hW : (∑ s : Fin N, (r s) ^ 2) ≠ 0) (i : Fin d) :
    ∑ s : Fin N, r s * centeredG g r s i = 0 := by
  have h1 : ∑ s : Fin N, r s * centeredG g r s i =
      (∑ s : Fin N, r s * g s i) - (∑ s : Fin N, (r s) ^ 2) * weightedMeanG g r i := by
    simp only [centeredG]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [h1]
  simp only [weightedMeanG]
  field_simp [hW]
  ring

/-- `crossB` is unchanged if uncentered `g_s` is used in place of `dg_s = g_s - r_s ḡ`. -/
theorem crossB_eq_uncentered (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (hW : (∑ s : Fin N, (r s) ^ 2) ≠ 0) :
    crossB x g r = Matrix.of fun i j => ∑ s : Fin N, r s * centeredX x r s i * g s j := by
  ext i j
  simp only [crossB, centeredG, of_apply]
  have h0 := sum_r_sq_centeredX_eq_zero x r hW i
  have hsub :
      (∑ s : Fin N, r s * centeredX x r s i * (g s j - r s * weightedMeanG g r j)) =
      (∑ s : Fin N, r s * centeredX x r s i * g s j) -
        (∑ s : Fin N, (r s) ^ 2 * centeredX x r s i) * weightedMeanG g r j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hsub, h0, zero_mul, sub_zero]

/-- Residual rewriting at `b*(P) = P *ᵥ x̄ + ḡ`. -/
lemma residual_at_optimalIntercept (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (s : Fin N) (i : Fin d) :
    r s * ((P *ᵥ x s) i - optimalIntercept x g r P i) + g s i =
      r s * (P *ᵥ centeredX x r s) i + centeredG g r s i := by
  simp only [optimalIntercept, Pi.add_apply, mulVec, dotProduct, centeredX, centeredG]
  have hlin :
      (∑ j : Fin d, P i j * (x s j - weightedMeanX x r j)) =
        (∑ j : Fin d, P i j * x s j) - (∑ j : Fin d, P i j * weightedMeanX x r j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlin]
  ring

/-- Exact intercept completion of the square:
`L(P, b) = L(P, b*(P)) + (∑ r_s^2) * ‖b - b*(P)‖₂²`. -/
theorem scoreLoss_intercept_decomp (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (hW : (∑ s : Fin N, (r s) ^ 2) ≠ 0)
    (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    scoreLoss x g r P b =
      scoreLoss x g r P (optimalIntercept x g r P) +
        (∑ s : Fin N, (r s) ^ 2) * ∑ i : Fin d, (b i - optimalIntercept x g r P i) ^ 2 := by
  set b0 := optimalIntercept x g r P
  set W := ∑ s : Fin N, (r s) ^ 2
  have hcross_i : ∀ i : Fin d,
      ∑ s : Fin N, r s * (r s * ((P *ᵥ x s) i - b0 i) + g s i) = 0 := by
    intro i
    calc ∑ s : Fin N, r s * (r s * ((P *ᵥ x s) i - b0 i) + g s i)
        = ∑ s : Fin N, r s * (r s * (P *ᵥ centeredX x r s) i + centeredG g r s i) := by
            refine Finset.sum_congr rfl fun s _ => by rw [residual_at_optimalIntercept]
      _ = (∑ s : Fin N, (r s) ^ 2 * (P *ᵥ centeredX x r s) i) +
            ∑ s : Fin N, r s * centeredG g r s i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ j : Fin d, P i j * (∑ s : Fin N, (r s) ^ 2 * centeredX x r s j)) + 0 := by
            rw [sum_r_centeredG_eq_zero g r hW i]
            congr 1
            simp only [mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by
            simp only [sum_r_sq_centeredX_eq_zero x r hW, mul_zero, Finset.sum_const_zero, add_zero]
  unfold scoreLoss
  have hexp : ∀ s i,
      (r s * ((P *ᵥ x s) i - b i) + g s i) ^ 2 =
        (r s * ((P *ᵥ x s) i - b0 i) + g s i) ^ 2 -
          2 * (b i - b0 i) * (r s * (r s * ((P *ᵥ x s) i - b0 i) + g s i)) +
          (r s) ^ 2 * (b i - b0 i) ^ 2 := by
    intro s i; ring
  calc ∑ s : Fin N, ∑ i : Fin d, (r s * ((P *ᵥ x s) i - b i) + g s i) ^ 2
      = ∑ s : Fin N, ∑ i : Fin d,
          ((r s * ((P *ᵥ x s) i - b0 i) + g s i) ^ 2 -
            2 * (b i - b0 i) * (r s * (r s * ((P *ᵥ x s) i - b0 i) + g s i)) +
            (r s) ^ 2 * (b i - b0 i) ^ 2) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => hexp s i
    _ = (∑ s : Fin N, ∑ i : Fin d, (r s * ((P *ᵥ x s) i - b0 i) + g s i) ^ 2) -
          (∑ i : Fin d, 2 * (b i - b0 i) *
            ∑ s : Fin N, r s * (r s * ((P *ᵥ x s) i - b0 i) + g s i)) +
          W * ∑ i : Fin d, (b i - b0 i) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
    _ = (∑ s : Fin N, ∑ i : Fin d, (r s * ((P *ᵥ x s) i - b0 i) + g s i) ^ 2) +
          W * ∑ i : Fin d, (b i - b0 i) ^ 2 := by
          simp only [hcross_i, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Quadratic trace identity: `∑ s, ∑ i, (r s * (M *ᵥ dx_s) i)^2 = tr(M * A * Mᵀ)`. -/
lemma sum_sq_mulVec_centeredX_eq_trace (x : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ s : Fin N, ∑ i : Fin d, (r s * (M *ᵥ centeredX x r s) i) ^ 2 =
      (M * scatterA x r * Mᵀ).trace := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, scatterA,
    Matrix.of_apply, mulVec, dotProduct]
  calc ∑ s : Fin N, ∑ i : Fin d, (r s * ∑ j : Fin d, M i j * centeredX x r s j) ^ 2
      = ∑ s : Fin N, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (r s) ^ 2 * (M i j * centeredX x r s j) * (M i k * centeredX x r s k) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, pow_two (∑ j : Fin d, M i j * centeredX x r s j),
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ i : Fin d, ∑ s : Fin N, ∑ j : Fin d, ∑ k : Fin d,
          (r s) ^ 2 * (M i j * centeredX x r s j) * (M i k * centeredX x r s k) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin d, ∑ k : Fin d,
          (∑ j : Fin d, M i j * ∑ s : Fin N, (r s) ^ 2 * centeredX x r s j * centeredX x r s k) *
            M i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrhs :
              ∑ k : Fin d,
                (∑ j : Fin d, M i j *
                  ∑ s : Fin N, (r s) ^ 2 * centeredX x r s j * centeredX x r s k) * M i k =
              ∑ k : Fin d, ∑ j : Fin d, ∑ s : Fin N,
                (r s) ^ 2 * (M i j * centeredX x r s j) * (M i k * centeredX x r s k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
          rw [hrhs]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          ring

/-- Reduced score-matching loss after eliminating `b = b*(P)` equals
`tr(P A Pᵀ) + 2 tr(P B) + ∑ s, ‖dg_s‖₂²`. -/
theorem scoreLoss_reduced_trace (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    scoreLoss x g r P (optimalIntercept x g r P) =
      (P * scatterA x r * Pᵀ).trace + 2 * (P * crossB x g r).trace +
        ∑ s : Fin N, ∑ i : Fin d, (centeredG g r s i) ^ 2 := by
  have hlin_term :
      ∑ s : Fin N, ∑ i : Fin d, 2 * (r s * (P *ᵥ centeredX x r s) i) * centeredG g r s i =
        2 * (P * crossB x g r).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, crossB, Matrix.of_apply, mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrhs :
        2 * ∑ j : Fin d, P i j * ∑ s : Fin N, r s * centeredX x r s j * centeredG g r s i =
          ∑ j : Fin d, ∑ s : Fin N,
            2 * (r s * (P i j * centeredX x r s j)) * centeredG g r s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  unfold scoreLoss
  calc ∑ s : Fin N, ∑ i : Fin d, (r s * ((P *ᵥ x s) i - optimalIntercept x g r P i) + g s i) ^ 2
      = ∑ s : Fin N, ∑ i : Fin d,
          ((r s * (P *ᵥ centeredX x r s) i) ^ 2 +
            2 * (r s * (P *ᵥ centeredX x r s) i) * centeredG g r s i +
            (centeredG g r s i) ^ 2) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
          rw [residual_at_optimalIntercept]; ring
    _ = (∑ s : Fin N, ∑ i : Fin d, (r s * (P *ᵥ centeredX x r s) i) ^ 2) +
          (∑ s : Fin N, ∑ i : Fin d, 2 * (r s * (P *ᵥ centeredX x r s) i) * centeredG g r s i) +
          (∑ s : Fin N, ∑ i : Fin d, (centeredG g r s i) ^ 2) := by
          simp only [Finset.sum_add_distrib]
    _ = (P * scatterA x r * Pᵀ).trace + 2 * (P * crossB x g r).trace +
          ∑ s : Fin N, ∑ i : Fin d, (centeredG g r s i) ^ 2 := by
          rw [sum_sq_mulVec_centeredX_eq_trace, hlin_term]

/-- Exact quadratic expansion of the reduced loss around a symmetric matrix `P` along a
symmetric perturbation `Δ`:
`L(P + Δ, b*(P + Δ)) = L(P, b*(P)) + tr(Δ (A P + P A + B + Bᵀ)) + ∑ s, ‖r_s Δ dx_s‖₂²`. -/
theorem scoreLoss_symm_perturbation (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    {P Δ : Matrix (Fin d) (Fin d) ℝ} (hP : Pᵀ = P) (hΔ : Δᵀ = Δ) :
    scoreLoss x g r (P + Δ) (optimalIntercept x g r (P + Δ)) =
      scoreLoss x g r P (optimalIntercept x g r P) +
        (Δ * (scatterA x r * P + P * scatterA x r + (crossB x g r + (crossB x g r)ᵀ))).trace +
        ∑ s : Fin N, ∑ i : Fin d, (r s * (Δ *ᵥ centeredX x r s) i) ^ 2 := by
  set A := scatterA x r
  set B := crossB x g r
  rw [scoreLoss_reduced_trace, scoreLoss_reduced_trace, sum_sq_mulVec_centeredX_eq_trace]
  have h1 : ((P + Δ) * A * (P + Δ)ᵀ).trace =
      (P * A * Pᵀ).trace + (Δ * (A * P)).trace + (Δ * (P * A)).trace + (Δ * A * Δᵀ).trace := by
    rw [transpose_add, hP, hΔ, add_mul, add_mul, mul_add, mul_add,
      trace_add, trace_add, trace_add]
    have hcyc : (P * A * Δ).trace = (Δ * (P * A)).trace := trace_mul_comm (P * A) Δ
    have hassoc : (Δ * A * P).trace = (Δ * (A * P)).trace := by rw [Matrix.mul_assoc]
    rw [hcyc, hassoc]
    ring
  have h2 : 2 * ((P + Δ) * B).trace =
      2 * (P * B).trace + (Δ * B).trace + (Δ * Bᵀ).trace := by
    rw [add_mul, trace_add]
    have htr : (Δ * Bᵀ).trace = (Δ * B).trace := by
      calc (Δ * Bᵀ).trace = ((Δ * Bᵀ)ᵀ).trace := (trace_transpose _).symm
        _ = (B * Δᵀ).trace := by rw [transpose_mul, transpose_transpose]
        _ = (B * Δ).trace := by rw [hΔ]
        _ = (Δ * B).trace := trace_mul_comm B Δ
    linarith
  have h3 : (Δ * (A * P + P * A + (B + Bᵀ))).trace =
      (Δ * (A * P)).trace + (Δ * (P * A)).trace + (Δ * B).trace + (Δ * Bᵀ).trace := by
    simp only [mul_add, trace_add]
    ring
  linarith

/-- For a symmetric matrix `R`, `tr(R * R) = ∑ i, ∑ j, (R i j)^2`. -/
lemma trace_sq_symm {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ = R) :
    (R * R).trace = ∑ i : Fin d, ∑ j : Fin d, (R i j) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : R j i = R i j := by
    have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hR
    simpa [transpose_apply] using this
  rw [hij, sq]

/-- Exact Lyapunov equivalence: when `W = ∑ r_s^2 ≠ 0`, a symmetric matrix `P` together with
`b*(P) = P *ᵥ x̄ + ḡ` is a global minimizer of `scoreLoss` over all symmetric `Q` and all `b`
if and only if `P` satisfies the `d × d` Lyapunov equation `A P + P A = -(B + Bᵀ)`. -/
theorem scoreLoss_lyapunov_iff_global_min (x g : Fin N → Fin d → ℝ) (r : Fin N → ℝ)
    (hW : (∑ s : Fin N, (r s) ^ 2) ≠ 0)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : Pᵀ = P) :
    scatterA x r * P + P * scatterA x r = -(crossB x g r + (crossB x g r)ᵀ) ↔
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ = Q → ∀ b : Fin d → ℝ,
        scoreLoss x g r P (optimalIntercept x g r P) ≤ scoreLoss x g r Q b := by
  set A := scatterA x r
  set B := crossB x g r
  have hA : Aᵀ = A := scatterA_transpose x r
  constructor
  · intro hLyap Q hQ b
    have hΔ : (Q - P)ᵀ = Q - P := by rw [transpose_sub, hQ, hP]
    have hQeq : P + (Q - P) = Q := by abel
    have hpert := scoreLoss_symm_perturbation x g r hP hΔ
    rw [hQeq] at hpert
    have hRzero : A * P + P * A + (B + Bᵀ) = 0 := by
      rw [hLyap]; abel
    rw [hRzero, Matrix.mul_zero, trace_zero, add_zero] at hpert
    rw [scoreLoss_intercept_decomp x g r hW Q b, hpert]
    have hterm1 : 0 ≤ ∑ s : Fin N, ∑ i : Fin d, (r s * ((Q - P) *ᵥ centeredX x r s) i) ^ 2 :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    have hterm2 : 0 ≤ (∑ s : Fin N, (r s) ^ 2) *
        ∑ i : Fin d, (b i - optimalIntercept x g r Q i) ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun s _ => sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  · intro hmin
    set R := A * P + P * A + (B + Bᵀ)
    have hR : Rᵀ = R := by
      simp only [R, transpose_add, transpose_mul, transpose_transpose, hA, hP]
      abel
    have hT_nonneg : 0 ≤ (R * R).trace := by
      rw [trace_sq_symm hR]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    set c := ∑ s : Fin N, ∑ i : Fin d, (r s * (R *ᵥ centeredX x r s) i) ^ 2
    have hc_nonneg : 0 ≤ c :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    have hT_zero : (R * R).trace = 0 := by
      by_contra hne
      have hT_pos : 0 < (R * R).trace := lt_of_le_of_ne hT_nonneg (Ne.symm hne)
      set t := (R * R).trace / (2 * (c + 1))
      have ht_pos : 0 < t := div_pos hT_pos (by linarith)
      have hΔ : ((-t) • R)ᵀ = (-t) • R := by rw [transpose_smul, hR]
      have hQsym : (P + (-t) • R)ᵀ = P + (-t) • R := by rw [transpose_add, hP, hΔ]
      have hle := hmin (P + (-t) • R) hQsym (optimalIntercept x g r (P + (-t) • R))
      have hpert := scoreLoss_symm_perturbation x g r hP hΔ
      have hquad :
          ∑ s : Fin N, ∑ i : Fin d, (r s * (((-t) • R) *ᵥ centeredX x r s) i) ^ 2 =
            t ^ 2 * c := by
        simp only [c, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have hlin : (((-t) • R) * R).trace = -t * (R * R).trace := by
        rw [smul_mul, trace_smul, smul_eq_mul]
      rw [hquad, hlin] at hpert
      have hineq : 0 ≤ -t * (R * R).trace + t ^ 2 * c := by linarith
      have hstrict : -t * (R * R).trace + t ^ 2 * c < 0 := by
        have h1 : t * c < t * (c + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
        have h2 : t * (c + 1) = (R * R).trace / 2 := by
          dsimp only [t]
          field_simp [show c + 1 ≠ 0 by linarith]
        have h3 : t * c - (R * R).trace < 0 := by linarith
        nlinarith
      linarith
    rw [trace_sq_symm hR] at hT_zero
    have hR0 : R = 0 := by
      ext i j
      have hi : ∑ j' : Fin d, (R i j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun j' _ => sq_nonneg _).mp hT_zero i (Finset.mem_univ i)
      have hij : (R i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
    calc A * P + P * A = R - (B + Bᵀ) := by simp only [R]; abel
      _ = -(B + Bᵀ) := by rw [hR0, zero_sub]

/-- Closed-form eigenbasis solution of the `d × d` Lyapunov equation `A P + P A = -C`:
when `A = U * diag(lam) * Uᵀ` with orthogonal `U` (`Uᵀ * U = 1`) and `lam i + lam j ≠ 0`,
setting `P̃ i j = -(Uᵀ * C * U) i j / (lam i + lam j)` and `P = U * P̃ * Uᵀ` yields the
unique solution (automatically symmetric whenever `Cᵀ = C`). -/
theorem lyapunov_eigenbasis_solution
    {A C U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hUtU : Uᵀ * U = 1)
    (hA : A = U * Matrix.diagonal lam * Uᵀ)
    (hC : Cᵀ = C)
    (hlam : ∀ i j : Fin d, lam i + lam j ≠ 0) :
    let Ctilde := Uᵀ * C * U
    let Ptilde : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => -Ctilde i j / (lam i + lam j)
    let P := U * Ptilde * Uᵀ
    Pᵀ = P ∧ A * P + P * A = -C ∧ ∀ Q : Matrix (Fin d) (Fin d) ℝ, A * Q + Q * A = -C → Q = P := by
  intro Ctilde Ptilde P
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hCtilde_sym : Ctildeᵀ = Ctilde := by
    simp only [Ctilde, transpose_mul, transpose_transpose, hC, Matrix.mul_assoc]
  have hPtilde_sym : Ptildeᵀ = Ptilde := by
    ext i j
    simp only [transpose_apply, Ptilde, of_apply]
    have hij : Ctilde j i = Ctilde i j := by
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hCtilde_sym
      simpa [transpose_apply] using this
    rw [hij, add_comm]
  have hPsym : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, hPtilde_sym, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal lam * Ptilde + Ptilde * Matrix.diagonal lam = -Ctilde := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    simp only [Ptilde, Matrix.of_apply]
    have hne := hlam i j
    field_simp [hne]
    ring
  have hsol : A * P + P * A = -C := by
    calc A * P + P * A
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Ptilde +
            Ptilde * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
            simp only [hA, P, mul_add, add_mul, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Ptilde + Ptilde * Matrix.diagonal lam) * Uᵀ := by
            simp only [hUtU, Matrix.mul_one]
      _ = U * (-Ctilde) * Uᵀ := by rw [hdiag]
      _ = -((U * Uᵀ) * C * (U * Uᵀ)) := by
            simp only [Ctilde, mul_neg, neg_mul, Matrix.mul_assoc]
      _ = -C := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
  have huniq : ∀ Q : Matrix (Fin d) (Fin d) ℝ, A * Q + Q * A = -C → Q = P := by
    intro Q hQ
    set Qtilde := Uᵀ * Q * U
    have hQdiag : Matrix.diagonal lam * Qtilde + Qtilde * Matrix.diagonal lam = -Ctilde := by
      calc Matrix.diagonal lam * Qtilde + Qtilde * Matrix.diagonal lam
          = Uᵀ * (A * Q + Q * A) * U := by
              simp only [hA, Qtilde, mul_add, add_mul, Matrix.mul_assoc]
              have hL1 : Uᵀ * (U * (Matrix.diagonal lam * (Uᵀ * (Q * U)))) =
                  (Uᵀ * U) * (Matrix.diagonal lam * (Uᵀ * (Q * U))) := by
                simp only [Matrix.mul_assoc]
              rw [hL1, hUtU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (-C) * U := by rw [hQ]
        _ = -Ctilde := by simp only [Ctilde, mul_neg, neg_mul]
    have hQtilde_eq : Qtilde = Ptilde := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hQdiag
      rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at hij
      simp only [Ptilde, Matrix.of_apply]
      have hne := hlam i j
      exact eq_div_of_mul_eq hne (by linarith)
    calc Q = (U * Uᵀ) * Q * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = U * Qtilde * Uᵀ := by simp only [Qtilde, Matrix.mul_assoc]
      _ = P := by rw [hQtilde_eq]
  exact ⟨hPsym, hsol, huniq⟩

end ScoreMatchingLyapunov

/-! ## 2. Exact Schur-Complement Block Elimination (`cascade/discover.rs`) -/

section SchurBlockElimination

variable {m n : ℕ}

/-- Exact block-elimination equivalence for a 2×2 block linear system with invertible
bottom-right block `D₂₂`: solving `[H₁₁, H₁₂; H₂₁, D₂₂] [u; w] = [r₁; r₂]` is equivalent to
solving the Schur-complement system `(H₁₁ - H₁₂ D₂₂⁻¹ H₂₁) u = r₁ - H₁₂ D₂₂⁻¹ r₂` and
back-substituting `w = D₂₂⁻¹ (r₂ - H₂₁ u)`. -/
theorem schur_block_system_iff
    (H11 : Matrix (Fin m) (Fin m) ℝ)
    (H12 : Matrix (Fin m) (Fin n) ℝ)
    (H21 : Matrix (Fin n) (Fin m) ℝ)
    (D22 D22inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : D22inv * D22 = 1) (hR : D22 * D22inv = 1)
    (r1 : Fin m → ℝ) (r2 : Fin n → ℝ)
    (u : Fin m → ℝ) (w : Fin n → ℝ) :
    (H11 *ᵥ u + H12 *ᵥ w = r1 ∧ H21 *ᵥ u + D22 *ᵥ w = r2) ↔
      ((H11 - H12 * D22inv * H21) *ᵥ u = r1 - H12 *ᵥ (D22inv *ᵥ r2) ∧
        w = D22inv *ᵥ (r2 - H21 *ᵥ u)) := by
  have htriple : (H12 * D22inv * H21) *ᵥ u = H12 *ᵥ (D22inv *ᵥ (H21 *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    have hw : w = D22inv *ᵥ (r2 - H21 *ᵥ u) := by
      have hD : D22 *ᵥ w = r2 - H21 *ᵥ u := eq_sub_of_add_eq' h2
      calc w = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := (one_mulVec w).symm
        _ = (D22inv * D22) *ᵥ w := by rw [hL]
        _ = D22inv *ᵥ (D22 *ᵥ w) := (mulVec_mulVec w D22inv D22).symm
        _ = D22inv *ᵥ (r2 - H21 *ᵥ u) := by rw [hD]
    refine ⟨?_, hw⟩
    calc (H11 - H12 * D22inv * H21) *ᵥ u
        = H11 *ᵥ u - (H12 * D22inv * H21) *ᵥ u := sub_mulVec _ _ _
      _ = H11 *ᵥ u - H12 *ᵥ (D22inv *ᵥ (H21 *ᵥ u)) := by rw [htriple]
      _ = H11 *ᵥ u + H12 *ᵥ (D22inv *ᵥ (r2 - H21 *ᵥ u)) - H12 *ᵥ (D22inv *ᵥ r2) := by
            simp only [mulVec_sub]; abel
      _ = H11 *ᵥ u + H12 *ᵥ w - H12 *ᵥ (D22inv *ᵥ r2) := by rw [← hw]
      _ = r1 - H12 *ᵥ (D22inv *ᵥ r2) := by rw [h1]
  · rintro ⟨hu, hw⟩
    have h2 : H21 *ᵥ u + D22 *ᵥ w = r2 := by
      rw [hw, mulVec_mulVec, hR, one_mulVec]
      abel
    have h1 : H11 *ᵥ u + H12 *ᵥ w = r1 := by
      rw [sub_mulVec, htriple] at hu
      rw [hw, mulVec_sub, mulVec_sub]
      have hadd := congrArg (fun v => v + H12 *ᵥ (D22inv *ᵥ r2)) hu
      rw [sub_add_cancel] at hadd
      rw [← hadd]
      abel
    exact ⟨h1, h2⟩

/-- Specialization to a non-zero diagonal fiber–fiber block `D₂₂ = diag(d)` (the exact
structure exploited by `cascade/discover.rs` after Jacobi warmstart). -/
theorem schur_diagonal_block_system_iff
    (H11 : Matrix (Fin m) (Fin m) ℝ)
    (H12 : Matrix (Fin m) (Fin n) ℝ)
    (H21 : Matrix (Fin n) (Fin m) ℝ)
    (d : Fin n → ℝ) (hd : ∀ k, d k ≠ 0)
    (r1 : Fin m → ℝ) (r2 : Fin n → ℝ)
    (u : Fin m → ℝ) (w : Fin n → ℝ) :
    (H11 *ᵥ u + H12 *ᵥ w = r1 ∧ H21 *ᵥ u + Matrix.diagonal d *ᵥ w = r2) ↔
      ((H11 - H12 * Matrix.diagonal (fun k => (d k)⁻¹) * H21) *ᵥ u =
          r1 - H12 *ᵥ (Matrix.diagonal (fun k => (d k)⁻¹) *ᵥ r2) ∧
        ∀ k : Fin n, w k = (r2 k - (H21 *ᵥ u) k) / d k) := by
  have hL : Matrix.diagonal (fun k => (d k)⁻¹) * Matrix.diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hR : Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [schur_block_system_iff H11 H12 H21 (Matrix.diagonal d)
    (Matrix.diagonal (fun k => (d k)⁻¹)) hL hR r1 r2 u w]
  constructor
  · rintro ⟨hu, hw⟩
    refine ⟨hu, fun k => ?_⟩
    have hwk := congrFun hw k
    simp only [mulVec_diagonal, Pi.sub_apply] at hwk
    rw [hwk, div_eq_inv_mul]
  · rintro ⟨hu, hw⟩
    refine ⟨hu, ?_⟩
    ext k
    simp only [mulVec_diagonal, Pi.sub_apply]
    rw [hw k, div_eq_inv_mul]

/-- Symmetry of the diagonal-eliminated Schur complement when `H₁₁` is symmetric and `H₂₁ = H₁₂ᵀ`. -/
theorem schur_diagonal_transpose
    (H11 : Matrix (Fin m) (Fin m) ℝ) (hH11 : H11ᵀ = H11)
    (H12 : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    (H11 - H12 * Matrix.diagonal (fun k => (d k)⁻¹) * H12ᵀ)ᵀ =
      H11 - H12 * Matrix.diagonal (fun k => (d k)⁻¹) * H12ᵀ := by
  simp only [transpose_sub, transpose_mul, transpose_transpose, diagonal_transpose, hH11,
    Matrix.mul_assoc]

/-- Quadratic-form identity for the diagonal-eliminated Schur complement:
`uᵀ S u` equals the full 2×2 block quadratic form evaluated at `(u, w*)` with
`w* = -D₂₂⁻¹ H₁₂ᵀ u`. Hence any SPD/PSD 2×2 normal matrix induces an SPD/PSD Schur complement. -/
theorem schur_diagonal_quadForm_eq
    (H11 : Matrix (Fin m) (Fin m) ℝ)
    (H12 : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) (u : Fin m → ℝ) :
    let Dinv := Matrix.diagonal (fun k => (d k)⁻¹)
    let S := H11 - H12 * Dinv * H12ᵀ
    let w := -(Dinv *ᵥ (H12ᵀ *ᵥ u))
    dotProduct u (S *ᵥ u) =
      dotProduct u (H11 *ᵥ u) + dotProduct u (H12 *ᵥ w) +
        dotProduct w (H12ᵀ *ᵥ u) + dotProduct w (Matrix.diagonal d *ᵥ w) := by
  intro Dinv S w
  have hDDinv : Matrix.diagonal d * Dinv = 1 := by
    simp only [Dinv, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hDw : Matrix.diagonal d *ᵥ w = -(H12ᵀ *ᵥ u) := by
    simp only [w, mulVec_neg, mulVec_mulVec]
    rw [← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
  have hcancel : dotProduct w (H12ᵀ *ᵥ u) + dotProduct w (Matrix.diagonal d *ᵥ w) = 0 := by
    rw [hDw, dotProduct_neg]
    ring
  rw [add_assoc, hcancel, add_zero]
  have htriple : (H12 * Dinv * H12ᵀ) *ᵥ u = H12 *ᵥ (Dinv *ᵥ (H12ᵀ *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [S, sub_mulVec, dotProduct_sub, w, mulVec_neg, dotProduct_neg]
  rw [htriple]
  ring

end SchurBlockElimination

/-! ## 3. Orthogonal Similarity Preservation of Frobenius Norm (`child_funnels.rs`) -/

section OrthogonalFrobenius

variable {p K : ℕ}

/-- Squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, (M i j)^2`. -/
def frobSq (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, (M i j) ^ 2

/-- Sum of squared diagonal entries `∑ i, (M i i)^2`. -/
def diagSq (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p, (M i i) ^ 2

/-- Sum of squared off-diagonal entries `∑ i, ∑ j ≠ i, (M i j)^2`. -/
def offDiagSq (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2

/-- `‖M‖_F² = tr(Mᵀ * M)`. -/
theorem frobSq_eq_trace_transpose_mul (M : Matrix (Fin p) (Fin p) ℝ) :
    frobSq M = (Mᵀ * M).trace := by
  unfold frobSq
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Exact decomposition `‖M‖_F² = diagSq(M) + offDiagSq(M)`. -/
theorem frobSq_eq_diagSq_add_offDiagSq (M : Matrix (Fin p) (Fin p) ℝ) :
    frobSq M = diagSq M + offDiagSq M := by
  unfold frobSq diagSq offDiagSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.add_sum_erase Finset.univ (fun j => (M i j) ^ 2) (Finset.mem_univ i)).symm

/-- Orthogonal similarity preserves Frobenius norm squared:
for orthogonal `Q` (`Qᵀ * Q = 1`), `‖Qᵀ M Q‖_F² = ‖M‖_F²`. -/
theorem frobSq_orth_conj (Q M : Matrix (Fin p) (Fin p) ℝ)
    (hQtQ : Qᵀ * Q = 1) :
    frobSq (Qᵀ * M * Q) = frobSq M := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  rw [frobSq_eq_trace_transpose_mul, frobSq_eq_trace_transpose_mul]
  calc ((Qᵀ * M * Q)ᵀ * (Qᵀ * M * Q)).trace
      = (Qᵀ * Mᵀ * (Q * Qᵀ) * M * Q).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = (Qᵀ * (Mᵀ * M) * Q).trace := by
          rw [hQQt, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = ((Q * Qᵀ) * (Mᵀ * M)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by
          rw [hQQt, Matrix.one_mul]

/-- Off-diagonal energy of a family under orthogonal conjugation equals the invariant total
Frobenius energy minus the diagonal energy. -/
theorem family_offDiagSq_orth_conj (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQtQ : Qᵀ * Q = 1)
    (H : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    (∑ k : Fin K, offDiagSq (Qᵀ * H k * Q)) =
      (∑ k : Fin K, frobSq (H k)) - ∑ k : Fin K, diagSq (Qᵀ * H k * Q) := by
  have hterm : ∀ k : Fin K,
      offDiagSq (Qᵀ * H k * Q) = frobSq (H k) - diagSq (Qᵀ * H k * Q) := by
    intro k
    have h1 := frobSq_eq_diagSq_add_offDiagSq (Qᵀ * H k * Q)
    have h2 := frobSq_orth_conj Q (H k) hQtQ
    linarith
  simp only [hterm, Finset.sum_sub_distrib]

/-- Minimizing off-diagonal Frobenius energy over orthogonal matrices is equivalent to
maximizing diagonal sum of squares. -/
theorem family_offDiagSq_le_iff_diagSq_ge
    (Q1 Q2 : Matrix (Fin p) (Fin p) ℝ)
    (h1 : Q1ᵀ * Q1 = 1) (h2 : Q2ᵀ * Q2 = 1)
    (H : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    (∑ k : Fin K, offDiagSq (Q1ᵀ * H k * Q1)) ≤ (∑ k : Fin K, offDiagSq (Q2ᵀ * H k * Q2)) ↔
      (∑ k : Fin K, diagSq (Q2ᵀ * H k * Q2)) ≤ (∑ k : Fin K, diagSq (Q1ᵀ * H k * Q1)) := by
  rw [family_offDiagSq_orth_conj Q1 h1 H, family_offDiagSq_orth_conj Q2 h2 H]
  constructor <;> intro h <;> linarith

end OrthogonalFrobenius

end Cascade.Transforms.DiscoverAndPoeIdentities

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient-statistic and caching identities for PFN nonlinear AR(1) and Student-t adapter

Formalizes the exact algebraic identities behind:
1. Stationary AR(1) energy sufficient-statistic telescoping (`Q₀ - 2 ρ Q₁ + ρ² Q₂`) for all `n ≥ 1`,
   including the `n = 1` and `n = 2` boundary cases and non-negativity for `|ρ| ≤ 1`.
2. Quadratic-form expansion of `Q₀`, `Q₁`, `Q₂`, and the combined AR(1) energy in regression
   coefficients `β` using precomputed symmetric sufficient matrices `(A₀, A₁, A₂)`, vectors
   `(b₀, b₁, b₂)`, and scalars `(c₀, c₁, c₂)`.
3. Diagonal multivariate Student-t log-density equivalence when hoisting `log_norm` and
   `inv_scale = 1 / scale` (`adapter.rs`).
-/

noncomputable section

open Finset
open scoped Matrix

namespace CascadeVNext.ArSufficientStats

/-- Stationary AR(1) innovation energy
`(1 - ρ²) e₀² + ∑_{j=0}^{n-2} (e_{j+1} - ρ e_j)²`. -/
def ar1Energy {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * e ⟨0, hn⟩ ^ 2 +
    ∑ j : Fin (n - 1), (e ⟨j.1 + 1, by omega⟩ - ρ * e ⟨j.1, by omega⟩) ^ 2

/-- Sum of squared residuals `Q₀ = ∑_{i=0}^{n-1} e_i²`. -/
def ar1Q0 {n : ℕ} (e : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, e i ^ 2

/-- Lag-1 residual cross-sum `Q₁ = ∑_{j=0}^{n-2} e_{j+1} e_j` (`0` when `n = 1`). -/
def ar1Q1 {n : ℕ} (e : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), e ⟨j.1 + 1, by omega⟩ * e ⟨j.1, by omega⟩

/-- Interior residual sum of squares `Q₂`: `-(e 0)²` when `n = 1`, else `∑_{i=1}^{n-2} e_i²`. -/
def ar1Q2 {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) : ℝ :=
  if n = 1 then -(e ⟨0, hn⟩ ^ 2)
  else ∑ j : Fin (n - 2), e ⟨j.1 + 1, by omega⟩ ^ 2

/-- Splitting `∑_{i : Fin n} f i` into `f 0 + ∑_{j : Fin (n - 1)} f (j + 1)` for `n ≥ 1`. -/
private theorem sum_fin_split_first {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ j : Fin (n - 1), f ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Fin.sum_univ_succ]
  rfl

/-- Splitting `∑_{i : Fin n} f i` into `∑_{j : Fin (n - 1)} f j + f (n - 1)` for `n ≥ 1`. -/
private theorem sum_fin_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ j : Fin (n - 1), f ⟨j.1, by omega⟩) + f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Fin.sum_univ_castSucc]
  rfl

/-- For every `n ≥ 1` (including `n = 1` and `n = 2`), `Q₂ = Q₀ - e₀² - e_{n-1}²`. -/
theorem ar1_Q2_eq_sub {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ar1Q2 hn e = ar1Q0 e - e ⟨0, hn⟩ ^ 2 - e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2 := by
  unfold ar1Q2 ar1Q0
  split_ifs with h1
  · subst h1
    simp only [Fin.sum_univ_one]
    change -e 0 ^ 2 = e 0 ^ 2 - e 0 ^ 2 - e 0 ^ 2
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : (Fin.last (m + 1) : Fin (m + 2)) = ⟨m + 2 - 1, by omega⟩ := rfl
    have hzero : (0 : Fin (m + 1)).castSucc = ⟨0, hn⟩ := rfl
    have hmid :
        (∑ x : Fin m, e x.succ.castSucc ^ 2) =
          ∑ j : Fin (m + 2 - 2), e ⟨j.1 + 1, by omega⟩ ^ 2 := rfl
    rw [hlast, hzero, hmid]
    ring

/-- Stationary AR(1) energy telescopes exactly into `Q₀ - 2 ρ Q₁ + ρ² Q₂` for all `n ≥ 1`. -/
theorem ar1_energy_sufficient_stats {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) :
    ar1Energy hn e ρ = ar1Q0 e - 2 * ρ * ar1Q1 e + ρ ^ 2 * ar1Q2 hn e := by
  rw [ar1_Q2_eq_sub hn e]
  unfold ar1Energy ar1Q0 ar1Q1
  have hexp :
      ∑ j : Fin (n - 1), (e ⟨j.1 + 1, by omega⟩ - ρ * e ⟨j.1, by omega⟩) ^ 2 =
        (∑ j : Fin (n - 1), e ⟨j.1 + 1, by omega⟩ ^ 2)
        - 2 * ρ * (∑ j : Fin (n - 1), e ⟨j.1 + 1, by omega⟩ * e ⟨j.1, by omega⟩)
        + ρ ^ 2 * (∑ j : Fin (n - 1), e ⟨j.1, by omega⟩ ^ 2) := by
    have hterm :
        ∀ j : Fin (n - 1),
          (e ⟨j.1 + 1, by omega⟩ - ρ * e ⟨j.1, by omega⟩) ^ 2 =
            e ⟨j.1 + 1, by omega⟩ ^ 2
            - 2 * ρ * (e ⟨j.1 + 1, by omega⟩ * e ⟨j.1, by omega⟩)
            + ρ ^ 2 * e ⟨j.1, by omega⟩ ^ 2 := fun j => by ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [hexp]
  have hfirst := sum_fin_split_first hn (fun i => e i ^ 2)
  have hlast := sum_fin_split_last hn (fun i => e i ^ 2)
  have htail :
      ∑ j : Fin (n - 1), e ⟨j.1 + 1, by omega⟩ ^ 2 = (∑ i : Fin n, e i ^ 2) - e ⟨0, hn⟩ ^ 2 := by
    linarith
  have hinit :
      ∑ j : Fin (n - 1), e ⟨j.1, by omega⟩ ^ 2 =
        (∑ i : Fin n, e i ^ 2) - e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2 := by
    linarith
  rw [htail, hinit]
  ring

/-- Non-negativity of the stationary AR(1) energy for all `|ρ| ≤ 1`. -/
theorem ar1_energy_nonneg {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    0 ≤ ar1Energy hn e ρ := by
  unfold ar1Energy
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hsq : |ρ| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg ρ]
    simpa [sq_abs] using hsq
  have h1 : 0 ≤ (1 - ρ ^ 2) * e ⟨0, hn⟩ ^ 2 := mul_nonneg (sub_nonneg.mpr hρ2) (sq_nonneg _)
  have h2 : 0 ≤ ∑ j : Fin (n - 1), (e ⟨j.1 + 1, by omega⟩ - ρ * e ⟨j.1, by omega⟩) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Linear regression residual `e_i = y_i - ⟨x_i, β⟩`. -/
def residual {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (β : Fin d → ℝ) (i : Fin n) : ℝ :=
  y i - X i ⬝ᵥ β

/-- Full Gram matrix `A₀ = ∑_{i=0}^{n-1} x_i x_iᵀ`. -/
def gramMat {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => ∑ i : Fin n, X i a * X i b

/-- Full right-hand side `b₀ = ∑_{i=0}^{n-1} y_i x_i`. -/
def rhsVec {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun a => ∑ i : Fin n, y i * X i a

/-- Full response sum of squares `c₀ = ∑_{i=0}^{n-1} y_i²`. -/
def respSq {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, y i ^ 2

/-- Symmetrized lag-1 cross-Gram matrix `A₁ = ½ ∑_{j=0}^{n-2} (x_{j+1} x_jᵀ + x_j x_{j+1}ᵀ)`. -/
def lag1SymMat {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
      (X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1, by omega⟩ b +
        X ⟨j.1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b)

/-- Symmetrized lag-1 cross-RHS vector `b₁ = ½ ∑_{j=0}^{n-2} (y_{j+1} x_j + y_j x_{j+1})`. -/
def lag1RhsVec {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun a =>
    (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
      (y ⟨j.1 + 1, by omega⟩ * X ⟨j.1, by omega⟩ a +
        y ⟨j.1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a)

/-- Lag-1 response cross-sum `c₁ = ∑_{j=0}^{n-2} y_{j+1} y_j`. -/
def lag1Scalar {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), y ⟨j.1 + 1, by omega⟩ * y ⟨j.1, by omega⟩

/-- Interior Gram matrix `A₂`: `-x₀ x₀ᵀ` when `n = 1`, else `∑_{i=1}^{n-2} x_i x_iᵀ`. -/
def innerGramMat {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if n = 1 then
    Matrix.of fun a b => -(X ⟨0, hn⟩ a * X ⟨0, hn⟩ b)
  else
    Matrix.of fun a b => ∑ j : Fin (n - 2), X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b

/-- Interior RHS vector `b₂`: `-y₀ x₀` when `n = 1`, else `∑_{i=1}^{n-2} y_i x_i`. -/
def innerRhsVec {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  if n = 1 then
    fun a => -(y ⟨0, hn⟩ * X ⟨0, hn⟩ a)
  else
    fun a => ∑ j : Fin (n - 2), y ⟨j.1 + 1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a

/-- Interior response sum of squares `c₂`: `-y₀²` when `n = 1`, else `∑_{i=1}^{n-2} y_i²`. -/
def innerScalar {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) : ℝ :=
  if n = 1 then -(y ⟨0, hn⟩ ^ 2)
  else ∑ j : Fin (n - 2), y ⟨j.1 + 1, by omega⟩ ^ 2

/-- Symmetry of the full Gram matrix `A₀`. -/
theorem gramMat_isSymm {n d : ℕ} (X : Fin n → Fin d → ℝ) : (gramMat X).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, gramMat, Matrix.of_apply]
  exact sum_congr rfl fun i _ => mul_comm (X i b) (X i a)

/-- Symmetry of the lag-1 cross-Gram matrix `A₁`. -/
theorem lag1SymMat_isSymm {n d : ℕ} (X : Fin n → Fin d → ℝ) : (lag1SymMat X).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, lag1SymMat, Matrix.of_apply]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Symmetry of the interior Gram matrix `A₂`. -/
theorem innerGramMat_isSymm {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) :
    (innerGramMat hn X).IsSymm := by
  ext a b
  unfold innerGramMat
  split_ifs
  · simp only [Matrix.transpose_apply, Matrix.of_apply]
    ring
  · simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _

/-- Pointwise quadratic expansion of `(y - ⟨u, β⟩) * (z - ⟨v, β⟩)` with symmetric bilinear form. -/
private theorem bilinear_residual_expand {d : ℕ} (u v β : Fin d → ℝ) (y z : ℝ) :
    (y - u ⬝ᵥ β) * (z - v ⬝ᵥ β) =
      (∑ a : Fin d, β a * ∑ b : Fin d, ((1 / 2 : ℝ) * (u a * v b + v a * u b)) * β b)
      - 2 * (∑ a : Fin d, ((1 / 2 : ℝ) * (y * v a + z * u a)) * β a)
      + y * z := by
  have h1 :
      ∑ a : Fin d, β a * ∑ b : Fin d, ((1 / 2 : ℝ) * (u a * v b + v a * u b)) * β b =
        (u ⬝ᵥ β) * (v ⬝ᵥ β) := by
    have hsplit :
        ∀ a : Fin d,
          β a * ∑ b : Fin d, ((1 / 2 : ℝ) * (u a * v b + v a * u b)) * β b =
            (1 / 2 : ℝ) * ((u a * β a) * (v ⬝ᵥ β) + (v a * β a) * (u ⬝ᵥ β)) := by
      intro a
      simp only [dotProduct, mul_sum]
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hsplit, ← mul_sum, sum_add_distrib, ← sum_mul]
    simp only [dotProduct]
    ring
  have h2 :
      2 * (∑ a : Fin d, ((1 / 2 : ℝ) * (y * v a + z * u a)) * β a) =
        y * (v ⬝ᵥ β) + z * (u ⬝ᵥ β) := by
    simp only [dotProduct, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [h1, h2]
  ring

/-- Quadratic-form expansion of `Q₀ = ∑_i (y_i - ⟨x_i, β⟩)²`. -/
theorem ar1_Q0_quadratic_expansion {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q0 (residual X y β) =
      β ⬝ᵥ (gramMat X *ᵥ β) - 2 * (rhsVec X y ⬝ᵥ β) + respSq y := by
  unfold ar1Q0 residual gramMat rhsVec respSq
  have hquad :
      β ⬝ᵥ (Matrix.of (fun a b => ∑ i : Fin n, X i a * X i b) *ᵥ β) =
        ∑ i : Fin n, (X i ⬝ᵥ β) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    trans ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, β a * (X i a * X i b) * β b
    · refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    · rw [sum_comm]
      trans ∑ b : Fin d, ∑ i : Fin n, ∑ a : Fin d, β a * (X i a * X i b) * β b
      · exact sum_congr rfl fun b _ => sum_comm
      · rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sq, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring
  have hlin :
      (fun a => ∑ i : Fin n, y i * X i a) ⬝ᵥ β = ∑ i : Fin n, y i * (X i ⬝ᵥ β) := by
    simp only [dotProduct]
    trans ∑ a : Fin d, ∑ i : Fin n, y i * X i a * β a
    · exact sum_congr rfl fun a _ => sum_mul _ _ _
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      ring
  rw [hquad, hlin]
  have hterm : ∀ i : Fin n, (y i - X i ⬝ᵥ β) ^ 2 = (X i ⬝ᵥ β) ^ 2 - 2 * (y i * (X i ⬝ᵥ β)) + y i ^ 2 :=
    fun i => by ring
  simp_rw [hterm]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- Quadratic-form expansion of `Q₁ = ∑_{j=0}^{n-2} e_{j+1} e_j` with symmetric `A₁`. -/
theorem ar1_Q1_quadratic_expansion {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q1 (residual X y β) =
      β ⬝ᵥ (lag1SymMat X *ᵥ β) - 2 * (lag1RhsVec X y ⬝ᵥ β) + lag1Scalar y := by
  unfold ar1Q1 residual lag1SymMat lag1RhsVec lag1Scalar
  have hterm :
      ∀ j : Fin (n - 1),
        (y ⟨j.1 + 1, by omega⟩ - X ⟨j.1 + 1, by omega⟩ ⬝ᵥ β) *
            (y ⟨j.1, by omega⟩ - X ⟨j.1, by omega⟩ ⬝ᵥ β) =
          (∑ a : Fin d, β a * ∑ b : Fin d,
              ((1 / 2 : ℝ) * (X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1, by omega⟩ b +
                X ⟨j.1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b)) * β b)
          - 2 * (∑ a : Fin d, ((1 / 2 : ℝ) * (y ⟨j.1 + 1, by omega⟩ * X ⟨j.1, by omega⟩ a +
              y ⟨j.1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a)) * β a)
          + y ⟨j.1 + 1, by omega⟩ * y ⟨j.1, by omega⟩ :=
    fun j => bilinear_residual_expand (X ⟨j.1 + 1, by omega⟩) (X ⟨j.1, by omega⟩) β
      (y ⟨j.1 + 1, by omega⟩) (y ⟨j.1, by omega⟩)
  simp_rw [hterm]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hquad :
      (∑ j : Fin (n - 1), ∑ a : Fin d, β a * ∑ b : Fin d,
          ((1 / 2 : ℝ) * (X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1, by omega⟩ b +
            X ⟨j.1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b)) * β b) =
        β ⬝ᵥ (Matrix.of (fun a b => (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
          (X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1, by omega⟩ b +
            X ⟨j.1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b)) *ᵥ β) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, sum_mul]
  have hlin :
      (∑ j : Fin (n - 1), ∑ a : Fin d,
          ((1 / 2 : ℝ) * (y ⟨j.1 + 1, by omega⟩ * X ⟨j.1, by omega⟩ a +
            y ⟨j.1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a)) * β a) =
        (fun a => (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
          (y ⟨j.1 + 1, by omega⟩ * X ⟨j.1, by omega⟩ a +
            y ⟨j.1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a)) ⬝ᵥ β := by
    simp only [dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
  rw [hquad, hlin]

/-- Quadratic-form expansion of `Q₂` for all `n ≥ 1` (including `n = 1` and `n = 2`). -/
theorem ar1_Q2_quadratic_expansion {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q2 hn (residual X y β) =
      β ⬝ᵥ (innerGramMat hn X *ᵥ β) - 2 * (innerRhsVec hn X y ⬝ᵥ β) + innerScalar hn y := by
  unfold ar1Q2 innerGramMat innerRhsVec innerScalar
  split_ifs with h1
  · unfold residual
    have hq :
        β ⬝ᵥ (Matrix.of (fun a b => -(X ⟨0, hn⟩ a * X ⟨0, hn⟩ b)) *ᵥ β) =
          -(X ⟨0, hn⟩ ⬝ᵥ β) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [sq, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      ring
    have hl :
        (fun a => -(y ⟨0, hn⟩ * X ⟨0, hn⟩ a)) ⬝ᵥ β = -(y ⟨0, hn⟩ * (X ⟨0, hn⟩ ⬝ᵥ β)) := by
      simp only [dotProduct, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      ring
    rw [hq, hl]
    ring
  · let X' : Fin (n - 2) → Fin d → ℝ := fun j => X ⟨j.1 + 1, by omega⟩
    let y' : Fin (n - 2) → ℝ := fun j => y ⟨j.1 + 1, by omega⟩
    exact ar1_Q0_quadratic_expansion X' y' β

/-- Combined AR(1) precision matrix `A(ρ) = A₀ - 2 ρ A₁ + ρ² A₂`. -/
def ar1CombinedMat {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (ρ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  gramMat X - (2 * ρ) • lag1SymMat X + (ρ ^ 2) • innerGramMat hn X

/-- Combined AR(1) RHS vector `b(ρ) = b₀ - 2 ρ b₁ + ρ² b₂`. -/
def ar1CombinedRhs {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (ρ : ℝ) :
    Fin d → ℝ :=
  rhsVec X y - (2 * ρ) • lag1RhsVec X y + (ρ ^ 2) • innerRhsVec hn X y

/-- Combined AR(1) scalar `c(ρ) = c₀ - 2 ρ c₁ + ρ² c₂`. -/
def ar1CombinedScalar {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  respSq y - 2 * ρ * lag1Scalar y + ρ ^ 2 * innerScalar hn y

/-- Symmetry of the combined AR(1) quadratic-form matrix `A(ρ)`. -/
theorem ar1CombinedMat_isSymm {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (ρ : ℝ) :
    (ar1CombinedMat hn X ρ).IsSymm := by
  unfold ar1CombinedMat
  exact ((gramMat_isSymm X).sub ((lag1SymMat_isSymm X).smul (2 * ρ))).add
    ((innerGramMat_isSymm hn X).smul (ρ ^ 2))

/-- Full AR(1) energy as a single `O(d²)` quadratic form in `β` using precomputed sufficient
statistics `(A₀, b₀, c₀)`, `(A₁, b₁, c₁)`, `(A₂, b₂, c₂)`. -/
theorem ar1_energy_quadratic_form {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) (ρ : ℝ) :
    ar1Energy hn (residual X y β) ρ =
      β ⬝ᵥ (ar1CombinedMat hn X ρ *ᵥ β) - 2 * (ar1CombinedRhs hn X y ρ ⬝ᵥ β) +
        ar1CombinedScalar hn y ρ := by
  rw [ar1_energy_sufficient_stats hn (residual X y β) ρ,
    ar1_Q0_quadratic_expansion X y β,
    ar1_Q1_quadratic_expansion X y β,
    ar1_Q2_quadratic_expansion hn X y β]
  unfold ar1CombinedMat ar1CombinedRhs ar1CombinedScalar
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul,
    add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Direct diagonal multivariate Student-t log-density as evaluated per query. -/
def studentTLogProbDirect {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (μ σ x : Fin d → ℝ) : ℝ :=
  (lg ((ν + d) / 2) - lg (ν / 2) - (d : ℝ) / 2 * Real.log (ν * Real.pi) -
      ∑ i : Fin d, Real.log (σ i)) -
    ((ν + d) / 2) * Real.log (1 + (∑ i : Fin d, ((x i - μ i) / σ i) ^ 2) / ν)

/-- Precomputed constant log-normalizer for `StudentTDefensiveProposal`. -/
def studentTLogNorm {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (σ : Fin d → ℝ) : ℝ :=
  lg ((ν + d) / 2) - lg (ν / 2) - (d : ℝ) / 2 * Real.log (ν * Real.pi) -
    ∑ i : Fin d, Real.log (σ i)

/-- Cached diagonal multivariate Student-t log-density using precomputed `logNorm` and
`invσ_i = 1 / σ_i`. -/
def studentTLogProbCached {d : ℕ} (logNorm : ℝ) (ν : ℝ) (μ invσ x : Fin d → ℝ) : ℝ :=
  logNorm - ((ν + d) / 2) * Real.log (1 + (1 / ν) * ∑ i : Fin d, ((x i - μ i) * invσ i) ^ 2)

/-- Hoisting `log_norm` and `inv_scale = 1 / scale` preserves the exact diagonal
multivariate Student-t log-density algebraically. -/
theorem student_t_cached_log_prob_eq {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (μ σ x : Fin d → ℝ) :
    studentTLogProbCached (studentTLogNorm lg ν σ) ν μ (fun i => (σ i)⁻¹) x =
      studentTLogProbDirect lg ν μ σ x := by
  unfold studentTLogProbCached studentTLogNorm studentTLogProbDirect
  congr 3
  have hsum :
      (∑ i : Fin d, ((x i - μ i) * (σ i)⁻¹) ^ 2) =
        ∑ i : Fin d, ((x i - μ i) / σ i) ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
  rw [hsum]
  ring

end CascadeVNext.ArSufficientStats

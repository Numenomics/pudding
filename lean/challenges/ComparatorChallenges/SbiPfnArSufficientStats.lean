import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Statement-only comparator challenge for `Sbi.Pfn.ArSufficientStats`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Cascade.ArSufficientStats

def ar1Energy {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * e ⟨0, hn⟩ ^ 2 +
    ∑ j : Fin (n - 1), (e ⟨j.1 + 1, by omega⟩ - ρ * e ⟨j.1, by omega⟩) ^ 2

def ar1Q0 {n : ℕ} (e : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, e i ^ 2

def ar1Q1 {n : ℕ} (e : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), e ⟨j.1 + 1, by omega⟩ * e ⟨j.1, by omega⟩

def ar1Q2 {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) : ℝ :=
  if n = 1 then -(e ⟨0, hn⟩ ^ 2)
  else ∑ j : Fin (n - 2), e ⟨j.1 + 1, by omega⟩ ^ 2

theorem ar1_Q2_eq_sub {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ar1Q2 hn e = ar1Q0 e - e ⟨0, hn⟩ ^ 2 - e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2 := by
  sorry

theorem ar1_energy_sufficient_stats {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) :
    ar1Energy hn e ρ = ar1Q0 e - 2 * ρ * ar1Q1 e + ρ ^ 2 * ar1Q2 hn e := by
  sorry

theorem ar1_energy_nonneg {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    0 ≤ ar1Energy hn e ρ := by
  sorry

def residual {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (β : Fin d → ℝ) (i : Fin n) : ℝ :=
  y i - X i ⬝ᵥ β

def gramMat {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => ∑ i : Fin n, X i a * X i b

def rhsVec {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun a => ∑ i : Fin n, y i * X i a

def respSq {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, y i ^ 2

def lag1SymMat {n d : ℕ} (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
      (X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1, by omega⟩ b +
        X ⟨j.1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b)

def lag1RhsVec {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun a =>
    (1 / 2 : ℝ) * ∑ j : Fin (n - 1),
      (y ⟨j.1 + 1, by omega⟩ * X ⟨j.1, by omega⟩ a +
        y ⟨j.1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a)

def lag1Scalar {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (n - 1), y ⟨j.1 + 1, by omega⟩ * y ⟨j.1, by omega⟩

def innerGramMat {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if n = 1 then
    Matrix.of fun a b => -(X ⟨0, hn⟩ a * X ⟨0, hn⟩ b)
  else
    Matrix.of fun a b => ∑ j : Fin (n - 2), X ⟨j.1 + 1, by omega⟩ a * X ⟨j.1 + 1, by omega⟩ b

def innerRhsVec {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  if n = 1 then
    fun a => -(y ⟨0, hn⟩ * X ⟨0, hn⟩ a)
  else
    fun a => ∑ j : Fin (n - 2), y ⟨j.1 + 1, by omega⟩ * X ⟨j.1 + 1, by omega⟩ a

def innerScalar {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) : ℝ :=
  if n = 1 then -(y ⟨0, hn⟩ ^ 2)
  else ∑ j : Fin (n - 2), y ⟨j.1 + 1, by omega⟩ ^ 2

theorem gramMat_isSymm {n d : ℕ} (X : Fin n → Fin d → ℝ) : (gramMat X).IsSymm := by
  sorry

theorem lag1SymMat_isSymm {n d : ℕ} (X : Fin n → Fin d → ℝ) : (lag1SymMat X).IsSymm := by
  sorry

theorem innerGramMat_isSymm {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) :
    (innerGramMat hn X).IsSymm := by
  sorry

theorem ar1_Q0_quadratic_expansion {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q0 (residual X y β) =
      β ⬝ᵥ (gramMat X *ᵥ β) - 2 * (rhsVec X y ⬝ᵥ β) + respSq y := by
  sorry

theorem ar1_Q1_quadratic_expansion {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q1 (residual X y β) =
      β ⬝ᵥ (lag1SymMat X *ᵥ β) - 2 * (lag1RhsVec X y ⬝ᵥ β) + lag1Scalar y := by
  sorry

theorem ar1_Q2_quadratic_expansion {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) :
    ar1Q2 hn (residual X y β) =
      β ⬝ᵥ (innerGramMat hn X *ᵥ β) - 2 * (innerRhsVec hn X y ⬝ᵥ β) + innerScalar hn y := by
  sorry

def ar1CombinedMat {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (ρ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  gramMat X - (2 * ρ) • lag1SymMat X + (ρ ^ 2) • innerGramMat hn X

def ar1CombinedRhs {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (ρ : ℝ) :
    Fin d → ℝ :=
  rhsVec X y - (2 * ρ) • lag1RhsVec X y + (ρ ^ 2) • innerRhsVec hn X y

def ar1CombinedScalar {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  respSq y - 2 * ρ * lag1Scalar y + ρ ^ 2 * innerScalar hn y

theorem ar1CombinedMat_isSymm {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (ρ : ℝ) :
    (ar1CombinedMat hn X ρ).IsSymm := by
  sorry

theorem ar1_energy_quadratic_form {n d : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) (ρ : ℝ) :
    ar1Energy hn (residual X y β) ρ =
      β ⬝ᵥ (ar1CombinedMat hn X ρ *ᵥ β) - 2 * (ar1CombinedRhs hn X y ρ ⬝ᵥ β) +
        ar1CombinedScalar hn y ρ := by
  sorry

def studentTLogProbDirect {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (μ σ x : Fin d → ℝ) : ℝ :=
  (lg ((ν + d) / 2) - lg (ν / 2) - (d : ℝ) / 2 * Real.log (ν * Real.pi) -
      ∑ i : Fin d, Real.log (σ i)) -
    ((ν + d) / 2) * Real.log (1 + (∑ i : Fin d, ((x i - μ i) / σ i) ^ 2) / ν)

def studentTLogNorm {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (σ : Fin d → ℝ) : ℝ :=
  lg ((ν + d) / 2) - lg (ν / 2) - (d : ℝ) / 2 * Real.log (ν * Real.pi) -
    ∑ i : Fin d, Real.log (σ i)

def studentTLogProbCached {d : ℕ} (logNorm : ℝ) (ν : ℝ) (μ invσ x : Fin d → ℝ) : ℝ :=
  logNorm - ((ν + d) / 2) * Real.log (1 + (1 / ν) * ∑ i : Fin d, ((x i - μ i) * invσ i) ^ 2)

theorem student_t_cached_log_prob_eq {d : ℕ} (lg : ℝ → ℝ) (ν : ℝ) (μ σ x : Fin d → ℝ) :
    studentTLogProbCached (studentTLogNorm lg ν σ) ν μ (fun i => (σ i)⁻¹) x =
      studentTLogProbDirect lg ν μ σ x := by
  sorry

end Cascade.ArSufficientStats

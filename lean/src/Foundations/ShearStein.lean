import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — Triangular Polynomial Shear & ZV-Stein Control Variates

Formalizes the mathematical invariants of Rank 3 (`tce/polish.rs`: `TriangularShear`)
and Rank 2 (`tce/stein_zv.rs`: `ZvStein`):

1. `polynomial_shear_bijection_unit_jacobian`:
   Any strictly lower-triangular shear `T(u)_k = u_k - p_k(u_{0:k-1})` on `ℝ^d`
   is a bijection with explicit `O(d)` forward-substitution inverse, and any unit
   lower-triangular Jacobian matrix `DT(u)` has `det DT(u) = 1`.
2. `stein_control_variate_unbiased`:
   For any frozen coefficient vector `c : Fin p → ℝ` and Stein basis `{g_m}`
   satisfying `∫ g_m dμ = 0`, `∫ (f - ∑ m, c m * g m) dμ = ∫ f dμ` (F-11 exact).
3. `stein_zv_variance_reduction`:
   At the optimal coefficient `β* = Cov(f, g) / Var(g)` (with `∫ g dμ = 0`),
   `Var(f - β* g) = Var(f) - Cov(f, g)^2 / Var(g) ≤ Var(f)`, and the inequality
   is strict whenever `Cov(f, g) ≠ 0`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CascadeVNext.Phase3ShearStein

/-- Forward map of a strictly lower-triangular shear on `Fin d → ℝ`. -/
def shearForward {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ) :
    Fin d → ℝ :=
  fun k => u k - p k (fun i => u ⟨i.1, lt_trans i.2 k.2⟩)

/-- Auxiliary forward-substitution inverse on `ℕ`, defined by well-founded recursion. -/
def shearInverseAux {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (z : Fin d → ℝ) :
    ℕ → ℝ
  | k =>
    if hk : k < d then
      z ⟨k, hk⟩ + p ⟨k, hk⟩ (fun i => shearInverseAux p z i.1)
    else
      0
termination_by k => k
decreasing_by exact i.2

/-- Explicit `O(d)` forward-substitution inverse of `shearForward p`. -/
def shearInverse {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (z : Fin d → ℝ) :
    Fin d → ℝ :=
  fun k => shearInverseAux p z k.1

lemma shearInverseAux_eq {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (z : Fin d → ℝ)
    {k : ℕ} (hk : k < d) :
    shearInverseAux p z k =
      z ⟨k, hk⟩ + p ⟨k, hk⟩ (fun i => shearInverseAux p z i.1) := by
  rw [shearInverseAux]
  simp [hk]

lemma shearInverse_left {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ) :
    shearInverse p (shearForward p u) = u := by
  ext k
  have hmain : ∀ m : ℕ, ∀ hm : m < d, shearInverseAux p (shearForward p u) m = u ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [shearInverseAux_eq p (shearForward p u) hm]
      have hsub : (fun i : Fin m => shearInverseAux p (shearForward p u) i.1) =
          (fun i : Fin m => u ⟨i.1, lt_trans i.2 hm⟩) := by
        ext i
        exact ih i.1 i.2 (lt_trans i.2 hm)
      rw [hsub]
      dsimp [shearForward]
      ring
  exact hmain k.1 k.2

lemma shearInverse_right {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (z : Fin d → ℝ) :
    shearForward p (shearInverse p z) = z := by
  ext k
  dsimp [shearForward, shearInverse]
  rw [shearInverseAux_eq p z k.2]
  ring

/-- **Theorem 1 (Triangular Shear Bijection & Unit Jacobian):**
Every strictly lower-triangular shear `T(u)_k = u_k - p_k(u_{0:k-1})` is a bijection
`ℝ^d → ℝ^d` with explicit forward-substitution inverse, and any unit lower-triangular
Jacobian matrix `J` satisfies `det J = 1`. -/
theorem polynomial_shear_bijection_unit_jacobian
    (d : ℕ) (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ)
    (h_lower : ∀ i j : Fin d, i < j → J i j = 0)
    (h_diag : ∀ i : Fin d, J i i = 1) :
    Function.Bijective (shearForward p) ∧
    (∀ u, shearInverse p (shearForward p u) = u) ∧
    (∀ z, shearForward p (shearInverse p z) = z) ∧
    J.det = 1 := by
  refine ⟨?_, shearInverse_left p, shearInverse_right p, ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨shearInverse p, shearInverse_left p, shearInverse_right p⟩
  · rw [Matrix.det_of_isLowerTriangular J h_lower]
    simp [h_diag]

/-- **Theorem 2 (ZV-Stein Control Variate Exact F-11 Unbiasedness):**
For any frozen coefficient vector `c : Fin p → ℝ` and Stein basis `{g_m}` with
`∫ g_m dμ = 0`, subtracting `∑ m, c m * g m` preserves `∫ f dμ` exactly. -/
theorem stein_control_variate_unbiased
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ) (f : Ω → ℝ) (g : Fin p → Ω → ℝ) (c : Fin p → ℝ)
    (hf : Integrable f μ)
    (hg_int : ∀ m : Fin p, Integrable (g m) μ)
    (hg_zero : ∀ m : Fin p, ∫ ω, g m ω ∂μ = 0) :
    ∫ ω, (f ω - ∑ m : Fin p, c m * g m ω) ∂μ = ∫ ω, f ω ∂μ := by
  have h_ind : ∀ s : Finset (Fin p),
      Integrable (fun ω => ∑ m ∈ s, c m * g m ω) μ ∧
      ∫ ω, (∑ m ∈ s, c m * g m ω) ∂μ = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have ha_int : Integrable (fun ω => c a * g a ω) μ := (hg_int a).const_mul (c a)
      have h_eq : (fun ω => ∑ m ∈ insert a s, c m * g m ω) =
          (fun ω => c a * g a ω + ∑ m ∈ s, c m * g m ω) := by
        ext ω
        exact Finset.sum_insert ha
      rw [h_eq]
      refine ⟨ha_int.add ih.1, ?_⟩
      rw [integral_add ha_int ih.1, integral_const_mul, hg_zero a, mul_zero, zero_add, ih.2]
  have hsum_int : Integrable (fun ω => ∑ m : Fin p, c m * g m ω) μ := (h_ind Finset.univ).1
  have hsum_zero : ∫ ω, (∑ m : Fin p, c m * g m ω) ∂μ = 0 := (h_ind Finset.univ).2
  rw [integral_sub hf hsum_int, hsum_zero, sub_zero]

/-- **Theorem 3 (ZV-Stein Optimal Variance Reduction):**
When `g` satisfies the Stein identity `∫ g dμ = 0` and `Var(g) > 0`, the optimal
control-variate coefficient `β* = Cov(f, g) / Var(g)` achieves
`Var(f - β* g) = Var(f) - Cov(f, g)^2 / Var(g) ≤ Var(f)`, with strict inequality
whenever `Cov(f, g) ≠ 0`. -/
theorem stein_zv_variance_reduction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hg_zero : ∫ ω, g ω ∂μ = 0)
    (hg_pos : 0 < ∫ ω, (g ω) ^ 2 ∂μ) :
    let mf := ∫ ω, f ω ∂μ
    let varf := ∫ ω, (f ω - mf) ^ 2 ∂μ
    let varg := ∫ ω, (g ω) ^ 2 ∂μ
    let cov := ∫ ω, (f ω - mf) * g ω ∂μ
    let βStar := cov / varg
    let varZV := ∫ ω, ((f ω - βStar * g ω) - mf) ^ 2 ∂μ
    varZV = varf - cov ^ 2 / varg ∧
    varZV ≤ varf ∧
    (cov ≠ 0 → varZV < varf) := by
  intro mf varf varg cov βStar varZV
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hfc_mem : MemLp (fun ω => f ω - mf) 2 μ := hf.sub (memLp_const mf)
  have h_sq_f : Integrable (fun ω => (f ω - mf) ^ 2) μ := hfc_mem.integrable_sq
  have h_sq_g : Integrable (fun ω => (g ω) ^ 2) μ := hg.integrable_sq
  have h_cross : Integrable (fun ω => (f ω - mf) * g ω) μ := hfc_mem.integrable_mul hg
  have h_expand :
      varZV = varf - 2 * βStar * cov + βStar ^ 2 * varg := by
    calc
      varZV = ∫ ω, (fun ω => (f ω - mf) ^ 2) ω +
          ((fun ω => -2 * βStar * ((f ω - mf) * g ω)) + (fun ω => βStar ^ 2 * g ω ^ 2)) ω ∂μ := by
            dsimp [varZV]
            congr 1
            ext ω
            ring
      _ = ∫ ω, (f ω - mf) ^ 2 ∂μ +
          ∫ ω, ((fun ω => -2 * βStar * ((f ω - mf) * g ω)) + (fun ω => βStar ^ 2 * g ω ^ 2)) ω ∂μ :=
            integral_add h_sq_f ((h_cross.const_mul (-2 * βStar)).add (h_sq_g.const_mul (βStar ^ 2)))
      _ = varf + ((-2 * βStar) * cov + (βStar ^ 2) * varg) := by
            have h2 := integral_add (h_cross.const_mul (-2 * βStar)) (h_sq_g.const_mul (βStar ^ 2))
            erw [h2, integral_const_mul, integral_const_mul]
      _ = varf - 2 * βStar * cov + βStar ^ 2 * varg := by ring
  have h_id : varZV = varf - cov ^ 2 / varg := by
    rw [h_expand]
    dsimp [βStar]
    have hvne : varg ≠ 0 := ne_of_gt hg_pos
    field_simp [hvne]
    ring
  have h_nonneg : 0 ≤ cov ^ 2 / varg := div_nonneg (sq_nonneg cov) (le_of_lt hg_pos)
  refine ⟨h_id, ?_, ?_⟩
  · linarith
  · intro hcov
    have h_pos : 0 < cov ^ 2 / varg := div_pos (sq_pos_of_ne_zero hcov) hg_pos
    linarith

end CascadeVNext.Phase3ShearStein

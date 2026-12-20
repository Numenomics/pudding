import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — Triangular Polynomial Shear & ZV-Stein Control Variates

Formalizes the mathematical invariants of Rank 3 (`tce/polish.rs`: `TriangularShear`)
and Rank 2 (`tce/stein_zv.rs`: `ZvStein`):

1. `polynomial_shear_bijection_unit_jacobian`:
   Any strictly lower-triangular shear `T(u)_k = u_k - p_k(u_{0:k-1})` on `ℝ^d`
   is a bijection with explicit `O(d)` forward-substitution inverse, and whenever
   each `p_k` is differentiable, its actual Fréchet Jacobian matrix
   `DT(u)_{i,j} = (fderiv ℝ T u (Pi.single j 1)) i` is unit lower-triangular and
   has `det DT(u) = 1`.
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
open MeasureTheory ProbabilityTheory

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

/-- Continuous linear projection onto the strict prefix coordinates `0..k-1`. -/
def shearPrefixProj {d : ℕ} (k : Fin d) : (Fin d → ℝ) →L[ℝ] (Fin k.1 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin k.1 =>
    ContinuousLinearMap.proj (R := ℝ) ⟨i.1, lt_trans i.2 k.2⟩

/-- Explicit Fréchet derivative of `shearForward p` at `u`. -/
def shearFDeriv {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin d =>
    ContinuousLinearMap.proj (R := ℝ) k -
      (fderiv ℝ (p k) (shearPrefixProj k u)).comp (shearPrefixProj k)

/-- Actual Jacobian matrix of `shearForward p` at `u`, defined from its Fréchet derivative. -/
def shearJacobian {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (fderiv ℝ (shearForward p) u (Pi.single j 1)) i

lemma shearForward_hasFDerivAt {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ)
    (hp : ∀ k : Fin d, DifferentiableAt ℝ (p k) (fun i => u ⟨i.1, lt_trans i.2 k.2⟩)) :
    HasFDerivAt (shearForward p) (shearFDeriv p u) u := by
  refine hasFDerivAt_pi.mpr fun k => ?_
  have hproj : HasFDerivAt (shearPrefixProj k) (shearPrefixProj k) u :=
    (shearPrefixProj k).hasFDerivAt
  have hpk : HasFDerivAt (p k) (fderiv ℝ (p k) (shearPrefixProj k u)) (shearPrefixProj k u) :=
    (hp k).hasFDerivAt
  exact (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.sub (hpk.comp u hproj)

lemma shearForward_differentiableAt {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ)
    (hp : ∀ k : Fin d, DifferentiableAt ℝ (p k) (fun i => u ⟨i.1, lt_trans i.2 k.2⟩)) :
    DifferentiableAt ℝ (shearForward p) u :=
  (shearForward_hasFDerivAt p u hp).differentiableAt

lemma shearPrefixProj_single_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≤ j) :
    shearPrefixProj i (Pi.single j (1 : ℝ)) = 0 := by
  ext m
  have hne : (⟨m.1, lt_trans m.2 i.2⟩ : Fin d) ≠ j := by
    intro h
    have : m.1 = j.1 := congrArg Fin.val h
    exact (lt_of_lt_of_le m.2 hij).ne this
  simp [shearPrefixProj, Pi.single_eq_of_ne hne]

lemma shearJacobian_upper_eq_zero {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ)
    (hp : ∀ k : Fin d, DifferentiableAt ℝ (p k) (fun i => u ⟨i.1, lt_trans i.2 k.2⟩))
    {i j : Fin d} (hij : i < j) :
    shearJacobian p u i j = 0 := by
  have hf := (shearForward_hasFDerivAt p u hp).fderiv
  have hne : i ≠ j := ne_of_lt hij
  simp [shearJacobian, hf, shearFDeriv, shearPrefixProj_single_eq_zero hij.le,
    Pi.single_eq_of_ne hne]

lemma shearJacobian_diag_eq_one {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ)
    (hp : ∀ k : Fin d, DifferentiableAt ℝ (p k) (fun i => u ⟨i.1, lt_trans i.2 k.2⟩))
    (i : Fin d) :
    shearJacobian p u i i = 1 := by
  have hf := (shearForward_hasFDerivAt p u hp).fderiv
  simp [shearJacobian, hf, shearFDeriv, shearPrefixProj_single_eq_zero le_rfl]

lemma shearJacobian_det_eq_one {d : ℕ} (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ) (u : Fin d → ℝ)
    (hp : ∀ k : Fin d, DifferentiableAt ℝ (p k) (fun i => u ⟨i.1, lt_trans i.2 k.2⟩)) :
    (shearJacobian p u).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (shearJacobian p u)
    (fun _ _ hij => shearJacobian_upper_eq_zero p u hp hij)]
  simp [shearJacobian_diag_eq_one p u hp]

/-- **Theorem 1 (Triangular Shear Bijection & Unit Jacobian):**
Every strictly lower-triangular shear `T(u)_k = u_k - p_k(u_{0:k-1})` is a bijection
`ℝ^d → ℝ^d` with explicit forward-substitution inverse, and whenever each `p_k` is
differentiable, the actual Fréchet Jacobian matrix `shearJacobian p u` satisfies
`det (shearJacobian p u) = 1` at every point `u`. -/
theorem polynomial_shear_bijection_unit_jacobian
    (d : ℕ) (p : ∀ k : Fin d, (Fin k.1 → ℝ) → ℝ)
    (hp : ∀ k : Fin d, Differentiable ℝ (p k)) :
    Function.Bijective (shearForward p) ∧
    (∀ u, shearInverse p (shearForward p u) = u) ∧
    (∀ z, shearForward p (shearInverse p z) = z) ∧
    (∀ u, (shearJacobian p u).det = 1) := by
  refine ⟨?_, shearInverse_left p, shearInverse_right p, ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨shearInverse p, shearInverse_left p, shearInverse_right p⟩
  · intro u
    exact shearJacobian_det_eq_one p u (fun k => hp k _)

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
  have hcg : ∀ i ∈ Finset.univ, Integrable (fun ω => c i * g i ω) μ :=
    fun i _ => (hg_int i).const_mul (c i)
  rw [integral_sub hf (integrable_finsetSum _ hcg), integral_finsetSum _ hcg]
  simp [integral_const_mul, hg_zero]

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
  have hβg := hg.const_mul βStar
  have h_expand : varZV = varf - 2 * (βStar * cov) + βStar ^ 2 * varg := by
    have hfg : AEMeasurable (fun ω => f ω - βStar * g ω) μ := hf.aemeasurable.sub hβg.aemeasurable
    have h := variance_fun_sub hf hβg
    rw [covariance_const_mul_right, variance_const_mul, variance_eq_integral hfg,
      variance_eq_integral hf.aemeasurable, variance_eq_integral hg.aemeasurable] at h
    simpa only [covariance, integral_sub (hf.integrable one_le_two) (hβg.integrable one_le_two),
      integral_const_mul, hg_zero, mul_zero, sub_zero] using h
  have h_id : varZV = varf - cov ^ 2 / varg := by
    rw [h_expand]
    dsimp only [βStar]
    have hvne : varg ≠ 0 := ne_of_gt hg_pos
    field_simp [hvne]
    ring
  rw [h_id]
  exact ⟨rfl, sub_le_self _ (div_nonneg (sq_nonneg _) hg_pos.le),
    fun h => sub_lt_self _ (div_pos (sq_pos_of_ne_zero h) hg_pos)⟩

end CascadeVNext.Phase3ShearStein

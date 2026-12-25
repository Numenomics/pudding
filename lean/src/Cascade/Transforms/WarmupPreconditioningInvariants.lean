import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warmup Preconditioning, Relative Funnel Guard, Dual Averaging & `lp_hist` Invariants

Formalizes the mathematical invariants behind Cascade v0.8 warmup preconditioning and
explorer caching fixes:

1. **Scale equivariance of relative gradient-growth funnel guard** (`v06/scout.rs`):
   - `gradNorm_smul`, `relative_grad_growth_scale_invariant`: under any positive coordinate
     rescaling `θ ↦ c · θ` (`c > 0`, so `∇f` scales by `1 / c`), the relative growth check
     `‖g_k‖ > factor · ‖g_0‖` is strictly invariant.
   - `absolute_grad_threshold_not_scale_invariant`: by contrast, any fixed absolute threshold
     `‖g‖ > C` is violated on sufficiently steep scales `c ≪ 1`, explaining why an iter-0
     absolute cutoff aborts smooth anisotropic targets.

2. **Soft-recenter Dual Averaging positivity & no-jump invariant** (`nuts.rs`):
   - `daStep_pos`: `exp(μ - (√m / γ) h̄) > 0` for all finite inputs.
   - `soft_recenter_da_no_jump`: setting `μ = ln ε₀` yields exact continuity `ε_m = ε₀` at
     `h̄ = 0` (including `m = 1`), with zero step-size jump.
   - `naive_reset_da_tenfold_jump`: setting `μ = ln(10 ε₀)` injects an exact `10×` spike at
     `m = 1, h̄ = 0`.

3. **Metric-aware whitening, diagonal scale clamp bounds & kinetic energy** (`adaptive_walnuts.rs`):
   - `diagMetric_isSymm`, `diagMetric_posDef`: for positive scales `s_i > 0`, `M⁻¹ = diag(s²)` is
     symmetric positive definite.
   - `diagMetric_quadForm_bounds`, `diagMetric_condition_le`: for `s_i ∈ [lo, hi]` with
     `0 < lo ≤ hi`, `lo² ‖v‖² ≤ vᵀ M⁻¹ v ≤ hi² ‖v‖²` and `κ(M⁻¹) ≤ (hi / lo)²`.
   - `kinetic_energy_whitening_exact`, `kinetic_energy_expected_half_dim`: with `p = M^{1/2} z`
     (`p_i = s_i⁻¹ z_i`), the kinetic energy is identically `½ ‖z‖²`, and when each `z_i` has
     unit second moment its expectation is exactly `d / 2` independent of anisotropy.

4. **Exact `lp_hist` ring-buffer loop invariant** (`nuts.rs`, `basin_explorers.rs`):
   - `lpHist_empty`, `lpHist_append`, `lpHist_overwrite`, `lpHist_map_invariant`,
     `lpHist_zero_eval_error`: recording `(pos, lp)` at evaluation time maintains
     `lp_hist[i] = log_density(pos_hist[i])` across resets, appends, ring overwrites, and
     target-preserving coordinate symmetries, eliminating redundant `log_density` evaluations
     with zero approximation error.
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace Cascade.Transforms.WarmupPreconditioningInvariants

/-! ## 1. Scale Equivariance of Relative Gradient-Growth Funnel Guard -/

/-- Euclidean norm of a gradient vector in `ℝ^d`. -/
def gradNorm {d : ℕ} (g : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (g i) ^ 2)

/-- Rescaling every coordinate by `c > 0` scales the Euclidean gradient norm by `c⁻¹`. -/
theorem gradNorm_smul {d : ℕ} {c : ℝ} (hc : 0 < c) (g : Fin d → ℝ) :
    gradNorm (fun i => c⁻¹ * g i) = c⁻¹ * gradNorm g := by
  unfold gradNorm
  have hsum : (∑ i : Fin d, (c⁻¹ * g i) ^ 2) = (c⁻¹) ^ 2 * ∑ i : Fin d, (g i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le)]

/-- The relative gradient-growth funnel guard `‖g_k‖ > factor * ‖g_0‖` is strictly invariant
under any positive coordinate rescaling `θ ↦ c · θ` (`c > 0`). -/
theorem relative_grad_growth_scale_invariant {d : ℕ} {c factor : ℝ} (hc : 0 < c)
    (g_k g_0 : Fin d → ℝ) :
    gradNorm (fun i => c⁻¹ * g_k i) > factor * gradNorm (fun i => c⁻¹ * g_0 i) ↔
      gradNorm g_k > factor * gradNorm g_0 := by
  rw [gradNorm_smul hc g_k, gradNorm_smul hc g_0]
  have hinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hmul : factor * (c⁻¹ * gradNorm g_0) = c⁻¹ * (factor * gradNorm g_0) := by ring
  rw [hmul]
  exact mul_lt_mul_iff_right₀ hinv

/-- Any fixed absolute threshold `‖g‖ > C` fails to be scale-invariant: for every nonzero
gradient `g` and every finite threshold `C > 0`, a sufficiently steep coordinate scale `c > 0`
trips the absolute threshold immediately. -/
theorem absolute_grad_threshold_not_scale_invariant {d : ℕ} {C : ℝ} (hC : 0 < C)
    (g : Fin d → ℝ) (hg : 0 < gradNorm g) :
    ∃ c : ℝ, 0 < c ∧ gradNorm (fun i => c⁻¹ * g i) > C := by
  refine ⟨gradNorm g / (2 * C), div_pos hg (by linarith), ?_⟩
  rw [gradNorm_smul (div_pos hg (by linarith)) g]
  have hne : gradNorm g ≠ 0 := hg.ne'
  have hcalc : (gradNorm g / (2 * C))⁻¹ * gradNorm g = 2 * C := by
    field_simp [hne]
  rw [hcalc]
  linarith

/-! ## 2. Soft-Recenter Dual Averaging Positivity & No-Jump Invariant -/

/-- Dual-averaging step size at iteration `m`: `ε_m = exp(μ - (√m / γ) h̄)`. -/
def daStep (mu gamma h_bar : ℝ) (m : ℕ) : ℝ :=
  Real.exp (mu - (Real.sqrt (m : ℝ) / gamma) * h_bar)

/-- Dual-averaging step sizes are strictly positive for all finite parameters and error averages. -/
theorem daStep_pos (mu gamma h_bar : ℝ) (m : ℕ) :
    0 < daStep mu gamma h_bar m :=
  Real.exp_pos _

/-- Soft recentering (`μ = ln ε₀`) guarantees exact continuity at zero error (`h̄ = 0`) for every
iteration `m` (and in particular at `m = 1`), injecting zero step-size jump. -/
theorem soft_recenter_da_no_jump {eps0 gamma : ℝ} (heps : 0 < eps0) (m : ℕ) :
    daStep (Real.log eps0) gamma 0 m = eps0 := by
  unfold daStep
  simp [Real.exp_log heps]

/-- In contrast, initializing `μ = ln(10 ε₀)` injects an exact `10×` step-size spike at `m = 1`
with zero error (`h̄ = 0`). -/
theorem naive_reset_da_tenfold_jump {eps0 gamma : ℝ} (heps : 0 < eps0) :
    daStep (Real.log (10 * eps0)) gamma 0 1 = 10 * eps0 := by
  unfold daStep
  have hpos : 0 < 10 * eps0 := by linarith
  simp [Real.exp_log hpos]

/-! ## 3. Metric-Aware Whitening, Diagonal Scale Clamp Bounds & Kinetic Energy -/

/-- Diagonal inverse mass matrix `M⁻¹ = diag(s²)`. -/
def diagMetric {d : ℕ} (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => (s i) ^ 2)

/-- Quadratic form `vᵀ M⁻¹ v = ∑_i s_i² v_i²`. -/
def diagQuadForm {d : ℕ} (s v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (s i) ^ 2 * (v i) ^ 2

/-- `M⁻¹ = diag(s²)` is symmetric. -/
theorem diagMetric_isSymm {d : ℕ} (s : Fin d → ℝ) : (diagMetric s).IsSymm := by
  unfold diagMetric
  exact Matrix.isSymm_diagonal _

/-- `M⁻¹ = diag(s²)` is strictly symmetric positive definite whenever all scales are positive. -/
theorem diagMetric_posDef {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    (diagMetric s).PosDef := by
  unfold diagMetric
  exact Matrix.posDef_diagonal_iff.mpr fun i => sq_pos_of_pos (hs i)

/-- Clamped diagonal scales `s_i ∈ [lo, hi]` (`0 < lo ≤ hi`) sandwich the quadratic form
`lo² ‖v‖² ≤ vᵀ M⁻¹ v ≤ hi² ‖v‖²`. -/
theorem diagMetric_quadForm_bounds {d : ℕ} {s : Fin d → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) (v : Fin d → ℝ) :
    lo ^ 2 * ∑ i : Fin d, (v i) ^ 2 ≤ diagQuadForm s v ∧
      diagQuadForm s v ≤ hi ^ 2 * ∑ i : Fin d, (v i) ^ 2 := by
  unfold diagQuadForm
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : lo ^ 2 ≤ (s i) ^ 2 := by nlinarith [(hs i).1]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi_nonneg : 0 ≤ s i := le_trans hlo.le (hs i).1
    have hsq : (s i) ^ 2 ≤ hi ^ 2 := by nlinarith [(hs i).2]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i))

/-- Every pairwise eigenvalue ratio of `M⁻¹ = diag(s²)` is bounded by `(hi / lo)²`, so the
condition number satisfies `κ(M⁻¹) ≤ (hi / lo)²`. -/
theorem diagMetric_condition_le {d : ℕ} {s : Fin d → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) (i j : Fin d) :
    (s i) ^ 2 / (s j) ^ 2 ≤ (hi / lo) ^ 2 := by
  have hsi_pos : 0 < s i := lt_of_lt_of_le hlo (hs i).1
  have hsj_pos : 0 < s j := lt_of_lt_of_le hlo (hs j).1
  have hsi_sq : (s i) ^ 2 ≤ hi ^ 2 := by nlinarith [(hs i).2]
  have hsj_sq : lo ^ 2 ≤ (s j) ^ 2 := by nlinarith [(hs j).1]
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hsj_pos) (sq_pos_of_pos hlo)]
  have hhi_nonneg : 0 ≤ hi ^ 2 := sq_nonneg hi
  nlinarith

/-- Pointwise kinetic-energy whitening: for `p = M^{1/2} z` (`p_i = s_i⁻¹ z_i`),
`½ pᵀ M⁻¹ p = ½ ‖z‖²` identically for any positive diagonal scales `s_i > 0`. -/
theorem kinetic_energy_whitening_exact {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin d → ℝ) :
    (1 / 2 : ℝ) * diagQuadForm s (fun i => (s i)⁻¹ * z i) =
      (1 / 2 : ℝ) * ∑ i : Fin d, (z i) ^ 2 := by
  congr 1
  unfold diagQuadForm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : s i ≠ 0 := (hs i).ne'
  field_simp [hne]

/-- Under metric-matched momentum `p = M^{1/2} Z` where each whitened component `Z_i` is
square-integrable with unit second moment `𝔼[Z_i²] = 1` (e.g. `Z ~ N(0, I)`, `p ~ N(0, M)`),
the expected Hamiltonian kinetic energy is exactly `d / 2`, completely independent of the
anisotropy scales `s`. -/
theorem kinetic_energy_expected_half_dim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i)
    {Z : Fin d → Ω → ℝ}
    (hint : ∀ i, Integrable (fun ω => (Z i ω) ^ 2) μ)
    (hunit : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = 1) :
    ∫ ω, (1 / 2 : ℝ) * diagQuadForm s (fun i => (s i)⁻¹ * Z i ω) ∂μ = (d : ℝ) / 2 := by
  have hfun :
      (fun ω => (1 / 2 : ℝ) * diagQuadForm s (fun i => (s i)⁻¹ * Z i ω)) =
        (fun ω => (1 / 2 : ℝ) * ∑ i : Fin d, (Z i ω) ^ 2) := by
    funext ω
    exact kinetic_energy_whitening_exact hs (fun i => Z i ω)
  have hsum_int :
      ∀ (S : Finset (Fin d)),
        Integrable (fun ω => ∑ i ∈ S, (Z i ω) ^ 2) μ ∧
          ∫ ω, ∑ i ∈ S, (Z i ω) ^ 2 ∂μ = ∑ i ∈ S, ∫ ω, (Z i ω) ^ 2 ∂μ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨by simp, by simp⟩
    | @insert a S ha ih =>
        have hadd_fn :
            (fun ω => ∑ i ∈ insert a S, (Z i ω) ^ 2) =
              fun ω => (Z a ω) ^ 2 + ∑ i ∈ S, (Z i ω) ^ 2 := by
          funext ω
          exact Finset.sum_insert ha
        rw [hadd_fn]
        refine ⟨(hint a).add ih.1, ?_⟩
        rw [integral_add (hint a) ih.1, ih.2, Finset.sum_insert ha]
  rw [hfun, integral_const_mul, (hsum_int Finset.univ).2]
  simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ## 4. Exact `lp_hist` Ring-Buffer Loop Invariant -/

/-- History buffer invariant: `pos_hist` and `lp_hist` have equal length and every cached entry
matches `log_density` at the corresponding position identically. -/
structure LpHistInv {α : Type*} (log_density : α → ℝ) (pos_hist : List α) (lp_hist : List ℝ) :
    Prop where
  hlen : pos_hist.length = lp_hist.length
  hget : ∀ (i : ℕ) (h : i < pos_hist.length),
    lp_hist[i]'(hlen ▸ h) = log_density (pos_hist[i]'h)

/-- An empty (or reset) history buffer trivially satisfies `LpHistInv`. -/
theorem lpHist_empty {α : Type*} (log_density : α → ℝ) :
    LpHistInv log_density [] [] :=
  ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- Appending `(x, log_density x)` to a valid buffer preserves `LpHistInv`. -/
theorem lpHist_append {α : Type*} (log_density : α → ℝ)
    {pos_hist : List α} {lp_hist : List ℝ}
    (hinv : LpHistInv log_density pos_hist lp_hist) (x : α) :
    LpHistInv log_density (pos_hist ++ [x]) (lp_hist ++ [log_density x]) := by
  refine ⟨by simp [hinv.hlen], fun i hi => ?_⟩
  by_cases hlt : i < pos_hist.length
  · have hlt_lp : i < lp_hist.length := hinv.hlen ▸ hlt
    rw [List.getElem_append_left hlt_lp, List.getElem_append_left hlt]
    exact hinv.hget i hlt
  · have heq : i = pos_hist.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    subst heq
    simp [hinv.hlen]

/-- Overwriting ring-buffer slot `idx` with `(x, log_density x)` preserves `LpHistInv`. -/
theorem lpHist_overwrite {α : Type*} (log_density : α → ℝ)
    {pos_hist : List α} {lp_hist : List ℝ}
    (hinv : LpHistInv log_density pos_hist lp_hist) (idx : ℕ) (x : α) :
    LpHistInv log_density (pos_hist.set idx x) (lp_hist.set idx (log_density x)) := by
  refine ⟨by simp [hinv.hlen], fun i hi => ?_⟩
  have hi' : i < pos_hist.length := by simpa using hi
  by_cases hix : idx = i
  · subst hix
    simp
  · rw [List.getElem_set_ne hix, List.getElem_set_ne hix]
    exact hinv.hget i hi'

/-- Mapping buffered positions by any target-preserving symmetry `g` (`log_density (g x) = log_density x`)
preserves `LpHistInv` with zero changes to `lp_hist` and zero re-evaluations. -/
theorem lpHist_map_invariant {α : Type*} (log_density : α → ℝ) (g : α → α)
    (hsym : ∀ x, log_density (g x) = log_density x)
    {pos_hist : List α} {lp_hist : List ℝ}
    (hinv : LpHistInv log_density pos_hist lp_hist) :
    LpHistInv log_density (pos_hist.map g) lp_hist := by
  refine ⟨by simp [hinv.hlen], fun i hi => ?_⟩
  have hi' : i < pos_hist.length := by simpa using hi
  rw [List.getElem_map, hsym]
  exact hinv.hget i hi'

/-- Under `LpHistInv`, reusing `lp_hist` incurs identically zero approximation error relative to
re-evaluating `log_density` at every buffered position. -/
theorem lpHist_zero_eval_error {α : Type*} (log_density : α → ℝ)
    {pos_hist : List α} {lp_hist : List ℝ}
    (hinv : LpHistInv log_density pos_hist lp_hist)
    (i : ℕ) (hi : i < pos_hist.length) :
    |lp_hist[i]'(hinv.hlen ▸ hi) - log_density (pos_hist[i]'hi)| = 0 := by
  rw [hinv.hget i hi, sub_self, abs_zero]

end Cascade.Transforms.WarmupPreconditioningInvariants

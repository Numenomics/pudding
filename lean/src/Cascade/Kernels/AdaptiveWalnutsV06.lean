import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 M2 — Layer-1 Adaptive-WALNUTS Formal Verification

Formalizes the mathematical invariants for Layer-1 Adaptive-WALNUTS:

1. **Fisher geometric-mean diagonal positivity, clamping, and log-space shrinkage**:
   - `fisherDiagRaw_pos`: strict positivity of `√(v_pos / v_grad)` for `v_pos, v_grad > 0`.
   - `clamp_mem_Icc` and `fisherDiag_pos_and_mem_Icc`: clamped Fisher diagonal lies strictly
     in `[lo, hi]` and is strictly positive for `0 < lo ≤ hi`.
   - `logShrink_pos`, `logShrink_self`, and `logShrink_mem_Icc`: convex log-space shrinkage
     `exp(w * log d_new + (1 - w) * log d_old)` preserves positivity, fixed points, and `[lo, hi]`.

2. **DPLR (Diagonal + Low-Rank) metric positivity, conditioning, and whitening identity**:
   - `lowRankApply_symm`, `lowRankApply_comp`, `lowRank_bessel`, and `lowRank_quadForm_eq`:
     exact symmetry, spectral composition, Bessel identity, and quadratic form for a finite
     orthonormal rank-`m` update `C(v) = v + ∑_a (λ_a - 1) ⟨u_a, v⟩ u_a`.
   - `lowRank_quadForm_bounds`, `lowRank_spd`, and `lowRank_condition_bound`: exact spectral
     sandwich `lam_lo ‖v‖² ≤ ⟨v, C v⟩ ≤ lam_hi ‖v‖²`, strict SPD, and condition number
     bound `≤ lam_hi / lam_lo`.
   - `lowRank_whitening_identity`: exact `⟨C^{-1/2} v, C (C^{-1/2} v)⟩ = ‖v‖²`.
   - `dplr_quadForm_bounds`, `dplr_spd`, and `dplr_whitening_kinetic_energy`: full DPLR
     operator `D^{1/2} C D^{1/2}` bounds, SPD, and kinetic energy `(1/2) pᵀ M⁻¹ p = (1/2) ‖z‖²`.

3. **Frozen-metric warmup/production separation (conditional invariance)**:
   - `detailed_balance_preserves_pi`: a `π`-reversible row-stochastic kernel `K(θ)` preserves `π`.
   - `frozen_plan_iter_preserves_pi`: every `t`-step production iterate `K(θ)^t` preserves `π`
     when initialized at `π` (conditional invariance given detailed balance, row-stochasticity,
     and stationary initialization; does not prove ergodicity or convergence from arbitrary
     non-stationary initializations, nor that the runtime warmup produces reversible kernels).
   - `pilot_averaged_production_preserves_pi`: averaging over any normalized pilot plan law `ν`
     preserves `π` identically at every production horizon `t` when each frozen kernel satisfies
     detailed balance and is initialized at `π`.

4. **WALNUTS cumulative continuation-probability ratio antisymmetry and bounded halving**:
   - `pCont_eq_div`, `pCont_pos`, and `pCont_bounds`: `0 ≤ p_cont(e) < 1` for `e ≥ 0`, `tol > 0`
     (and `0 < p_cont(e)` for `e > 0`).
   - `logRatio_eq_log_cont_div`, `logRatio_antisym`, `logRatio_self`, and
     `walnuts_logRatio_sum_antisym`: exact antisymmetry of the coarse-level continuation-probability
     log-ratio `log p_cont(e_rev) - log p_cont(e_fwd)` (assuming symmetric acceptance `p_acc`
     cancels at the selected level `k`, matching `RandomizedWalnuts.lean` and `nuts.rs`).
   - `walnuts_cumulative_cont_ratio_eq_exp_sum`, `walnuts_detailed_balance_weight_cancel`, and
     `walnuts_detailed_balance_cont_prod_cancel`: algebraic Boltzmann weight cancellation for
     the cumulative continuation-probability ratio `∑_{j<k} [log p_cont(e_{r,j}) - log p_cont(e_{f,j})]`.
     (Does not formalize full leapfrog integrator reversibility or floating-point rounding.)
   - `pCont_at_tol` and `walnuts_bounded_halving_accept_floor`: halving floor `1 / 2` for `e ≤ tol`.
-/

noncomputable section

namespace Cascade.Kernels.AdaptiveWalnutsV06

open scoped BigOperators

/-! ## 1. Fisher Geometric-Mean Diagonal Positivity, Clamping & Log-Space Shrinkage -/

/-- Clamp `x` to the closed interval `[lo, hi]`. -/
def clamp (x lo hi : ℝ) : ℝ :=
  max lo (min x hi)

/-- Unclamped Fisher geometric-mean diagonal scale `√(v_pos / v_grad)`. -/
def fisherDiagRaw (v_pos v_grad : ℝ) : ℝ :=
  Real.sqrt (v_pos / v_grad)

/-- Clamped Fisher geometric-mean diagonal scale. -/
def fisherDiag (v_pos v_grad lo hi : ℝ) : ℝ :=
  clamp (fisherDiagRaw v_pos v_grad) lo hi

/-- Log-space convex shrinkage `exp(w * log d_new + (1 - w) * log d_old)`. -/
def logShrink (w d_new d_old : ℝ) : ℝ :=
  Real.exp (w * Real.log d_new + (1 - w) * Real.log d_old)

/-- The unclamped Fisher diagonal is strictly positive for positive variance estimates. -/
theorem fisherDiagRaw_pos {v_pos v_grad : ℝ} (hp : 0 < v_pos) (hg : 0 < v_grad) :
    0 < fisherDiagRaw v_pos v_grad :=
  Real.sqrt_pos.mpr (div_pos hp hg)

/-- Clamping places any real number inside `[lo, hi]` when `lo ≤ hi`. -/
theorem clamp_mem_Icc {x lo hi : ℝ} (hlo_hi : lo ≤ hi) :
    lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi :=
  ⟨le_max_left lo (min x hi), max_le hlo_hi (min_le_right x hi)⟩

/-- Clamped Fisher geometric-mean diagonal lies in `[lo, hi]` and is strictly positive. -/
theorem fisherDiag_pos_and_mem_Icc {v_pos v_grad lo hi : ℝ}
    (_hp : 0 < v_pos) (_hg : 0 < v_grad) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    lo ≤ fisherDiag v_pos v_grad lo hi ∧
      fisherDiag v_pos v_grad lo hi ≤ hi ∧
      0 < fisherDiag v_pos v_grad lo hi := by
  have hmem := clamp_mem_Icc (x := fisherDiagRaw v_pos v_grad) hlo_hi
  exact ⟨hmem.1, hmem.2, lt_of_lt_of_le hlo hmem.1⟩

/-- Log-space shrinkage is always strictly positive. -/
theorem logShrink_pos (w d_new d_old : ℝ) : 0 < logShrink w d_new d_old :=
  Real.exp_pos _

/-- Shrinking two equal positive scales returns the same scale. -/
theorem logShrink_self {w d : ℝ} (hd : 0 < d) : logShrink w d d = d := by
  unfold logShrink
  have h : w * Real.log d + (1 - w) * Real.log d = Real.log d := by ring
  rw [h, Real.exp_log hd]

/-- Convex log-space shrinkage preserves the interval `[lo, hi]` for `0 < lo`. -/
theorem logShrink_mem_Icc {w d_new d_old lo hi : ℝ}
    (hlo : 0 < lo) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hnew_lo : lo ≤ d_new) (hnew_hi : d_new ≤ hi)
    (hold_lo : lo ≤ d_old) (hold_hi : d_old ≤ hi) :
    lo ≤ logShrink w d_new d_old ∧ logShrink w d_new d_old ≤ hi := by
  have hnew_pos : 0 < d_new := lt_of_lt_of_le hlo hnew_lo
  have hold_pos : 0 < d_old := lt_of_lt_of_le hlo hold_lo
  have hhi_pos : 0 < hi := lt_of_lt_of_le hnew_pos hnew_hi
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hlog_lo : Real.log lo ≤ w * Real.log d_new + (1 - w) * Real.log d_old := by
    have h1 : w * Real.log lo ≤ w * Real.log d_new :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hlo hnew_lo) hw0
    have h2 : (1 - w) * Real.log lo ≤ (1 - w) * Real.log d_old :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hlo hold_lo) h1w
    linarith
  have hlog_hi : w * Real.log d_new + (1 - w) * Real.log d_old ≤ Real.log hi := by
    have h1 : w * Real.log d_new ≤ w * Real.log hi :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hnew_pos hnew_hi) hw0
    have h2 : (1 - w) * Real.log d_old ≤ (1 - w) * Real.log hi :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hold_pos hold_hi) h1w
    linarith
  unfold logShrink
  constructor
  · rw [← Real.exp_log hlo]
    exact Real.exp_le_exp.mpr hlog_lo
  · rw [← Real.exp_log hhi_pos]
    exact Real.exp_le_exp.mpr hlog_hi

/-! ## 2. DPLR Metric Positivity, Conditioning & Whitening Identity -/

section DplrMetric

variable {n m : ℕ}

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dot (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm (x : Fin n → ℝ) : ℝ :=
  dot x x

/-- Orthonormality predicate for a finite family of low-rank basis vectors. -/
def IsOrthonormal (u : Fin m → Fin n → ℝ) : Prop :=
  ∀ a b : Fin m, dot (u a) (u b) = if a = b then 1 else 0

/-- Orthogonal low-rank symmetric operator `C(v) = v + ∑_a (λ_a - 1) ⟨u_a, v⟩ u_a`. -/
def lowRankApply (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i + ∑ a : Fin m, (lam a - 1) * dot (u a) v * u a i

/-- Inverse-square-root operator `C^{-1/2}(v) = v + ∑_a (1 / √λ_a - 1) ⟨u_a, v⟩ u_a`. -/
def lowRankInvSqrt (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  lowRankApply u (fun a => 1 / Real.sqrt (lam a)) v

/-- Diagonal scaling `D^{1/2} v`. -/
def diagSqrtScale (d : Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (d i) * v i

/-- Inverse diagonal scaling `D^{-1/2} v`. -/
def diagInvSqrtScale (d : Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i / Real.sqrt (d i)

/-- Full DPLR inverse-mass operator `M⁻¹ = D^{1/2} C D^{1/2}`. -/
def dplrApply (d : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  diagSqrtScale d (lowRankApply u lam (diagSqrtScale d v))

/-- Full DPLR square-root map `M^{1/2} z = D^{-1/2} C^{-1/2} z`. -/
def dplrSqrtMap (d : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  diagInvSqrtScale d (lowRankInvSqrt u lam z)

private lemma dot_comm (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dot_add_right (x y z : Fin n → ℝ) :
    dot x (fun i => y i + z i) = dot x y + dot x z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dot_sum_right {α : Type*} (s : Finset α) (x : Fin n → ℝ) (f : α → Fin n → ℝ) :
    dot x (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, dot x (f a) := by
  unfold dot
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma dot_smul_right (x y : Fin n → ℝ) (c : ℝ) :
    dot x (fun i => c * y i) = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma sqNorm_nonneg (x : Fin n → ℝ) : 0 ≤ sqNorm x := by
  unfold sqNorm dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma sqNorm_pos_of_ne_zero {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  unfold sqNorm dot
  exact Finset.sum_pos'
    (fun i _ => by
      have : x i * x i = (x i) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, by
      have : x i₀ * x i₀ = (x i₀) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero hi₀⟩

private lemma dot_lowRankApply_basis (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (v : Fin n → ℝ) (b : Fin m) :
    dot (u b) (lowRankApply u lam v) = lam b * dot (u b) v := by
  unfold lowRankApply
  rw [dot_add_right, dot_sum_right]
  have hterm : ∀ a : Fin m,
      dot (u b) (fun i => (lam a - 1) * dot (u a) v * u a i) =
        if b = a then (lam a - 1) * dot (u a) v else 0 := by
    intro a
    rw [dot_smul_right, hu b a]
    split_ifs <;> ring
  simp_rw [hterm]
  simp
  ring

/-- Symmetry of the low-rank operator `lowRankApply u lam`. -/
theorem lowRankApply_symm (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (x y : Fin n → ℝ) :
    dot x (lowRankApply u lam y) = dot (lowRankApply u lam x) y := by
  calc
    dot x (lowRankApply u lam y)
        = dot x y + ∑ a : Fin m, (lam a - 1) * dot (u a) y * dot x (u a) := by
            unfold lowRankApply
            rw [dot_add_right, dot_sum_right]
            congr 1
            refine Finset.sum_congr rfl fun a _ => dot_smul_right _ _ _
    _ = dot y x + ∑ a : Fin m, (lam a - 1) * dot (u a) x * dot y (u a) := by
            congr 1
            · exact dot_comm x y
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [dot_comm (u a) y, dot_comm x (u a)]
              ring
    _ = dot y (lowRankApply u lam x) := by
            unfold lowRankApply
            rw [dot_add_right, dot_sum_right]
            congr 1
            refine Finset.sum_congr rfl fun a _ => (dot_smul_right _ _ _).symm
    _ = dot (lowRankApply u lam x) y := dot_comm _ _

/-- Spectral composition law: for an orthonormal basis `{u}`, composing two low-rank operators
multiplies their eigenvalues pointwise. -/
theorem lowRankApply_comp (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (α β : Fin m → ℝ) (v : Fin n → ℝ) :
    lowRankApply u α (lowRankApply u β v) = lowRankApply u (fun a => α a * β a) v := by
  ext i
  unfold lowRankApply
  have hdot : ∀ a : Fin m,
      dot (u a) (fun j => v j + ∑ b : Fin m, (β b - 1) * dot (u b) v * u b j) =
        β a * dot (u a) v :=
    fun a => dot_lowRankApply_basis u hu β v a
  simp_rw [hdot]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact identity law when all eigenvalues equal `1`. -/
theorem lowRankApply_one (u : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    lowRankApply u (fun _ => 1) v = v := by
  ext i
  simp [lowRankApply]

/-- Exact Bessel identity for an orthonormal family `{u}` on `Fin n → ℝ`. -/
theorem lowRank_bessel (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u) (v : Fin n → ℝ) :
    sqNorm (fun i => v i - ∑ a : Fin m, dot (u a) v * u a i) +
      ∑ a : Fin m, (dot (u a) v) ^ 2 = sqNorm v := by
  let c : Fin m → ℝ := fun a => dot (u a) v
  let s : Fin n → ℝ := fun i => ∑ a : Fin m, c a * u a i
  have hvs : dot v s = ∑ a : Fin m, (c a) ^ 2 := by
    rw [dot_sum_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dot_smul_right, dot_comm v (u a)]
    change c a * c a = (c a) ^ 2
    ring
  have hss : dot s s = ∑ a : Fin m, (c a) ^ 2 := by
    rw [dot_sum_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dot_smul_right, dot_comm s (u a), dot_sum_right]
    have hinner : ∀ b : Fin m, dot (u a) (fun i => c b * u b i) = if a = b then c b else 0 := by
      intro b
      rw [dot_smul_right, hu a b]
      split_ifs <;> ring
    simp_rw [hinner]
    simp [sq]
  have hexpand : sqNorm (fun i => v i - s i) = sqNorm v - 2 * dot v s + dot s s := by
    unfold sqNorm dot
    have h1 : ∑ i : Fin n, (v i - s i) * (v i - s i) =
        ∑ i : Fin n, (v i * v i - 2 * (v i * s i) + s i * s i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hvs, hss]
  ring

/-- Exact quadratic form of the low-rank operator `lowRankApply u lam`. -/
theorem lowRank_quadForm_eq (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (v : Fin n → ℝ) :
    dot v (lowRankApply u lam v) = sqNorm v + ∑ a : Fin m, (lam a - 1) * (dot (u a) v) ^ 2 := by
  unfold lowRankApply sqNorm
  rw [dot_add_right, dot_sum_right]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dot_smul_right, dot_comm v (u a)]
  ring

/-- Exact spectral quadratic-form bounds:
`lam_lo * ‖v‖² ≤ ⟨v, C v⟩ ≤ lam_hi * ‖v‖²` for `lam_lo ≤ 1 ≤ lam_hi` and `lam_a ∈ [lam_lo, lam_hi]`. -/
theorem lowRank_quadForm_bounds (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) {lam_lo lam_hi : ℝ}
    (hlo_one : lam_lo ≤ 1) (hone_hi : 1 ≤ lam_hi)
    (hlam : ∀ a : Fin m, lam_lo ≤ lam a ∧ lam a ≤ lam_hi) (v : Fin n → ℝ) :
    lam_lo * sqNorm v ≤ dot v (lowRankApply u lam v) ∧
      dot v (lowRankApply u lam v) ≤ lam_hi * sqNorm v := by
  let r : Fin n → ℝ := fun i => v i - ∑ a : Fin m, dot (u a) v * u a i
  have hbes : sqNorm r + ∑ a : Fin m, (dot (u a) v) ^ 2 = sqNorm v := lowRank_bessel u hu v
  have hdecomp : dot v (lowRankApply u lam v) =
      sqNorm r + ∑ a : Fin m, lam a * (dot (u a) v) ^ 2 := by
    rw [lowRank_quadForm_eq, ← hbes, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hr_nn : 0 ≤ sqNorm r := sqNorm_nonneg r
  rw [hdecomp, ← hbes]
  constructor
  · rw [mul_add, Finset.mul_sum]
    refine add_le_add (mul_le_of_le_one_left hr_nn hlo_one) ?_
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hlam a).1 (sq_nonneg _)
  · rw [mul_add, Finset.mul_sum]
    refine add_le_add (le_mul_of_one_le_left hr_nn hone_hi) ?_
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hlam a).2 (sq_nonneg _)

/-- Strict positive definiteness of the orthogonal low-rank operator when `0 < lam_lo`. -/
theorem lowRank_spd (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) {lam_lo lam_hi : ℝ}
    (hlo_pos : 0 < lam_lo) (hlo_one : lam_lo ≤ 1) (hone_hi : 1 ≤ lam_hi)
    (hlam : ∀ a : Fin m, lam_lo ≤ lam a ∧ lam a ≤ lam_hi)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dot v (lowRankApply u lam v) := by
  have hb := (lowRank_quadForm_bounds u hu lam hlo_one hone_hi hlam v).1
  exact lt_of_lt_of_le (mul_pos hlo_pos (sqNorm_pos_of_ne_zero hv)) hb

/-- Condition number bound: the ratio of Rayleigh quotients is bounded by `lam_hi / lam_lo`. -/
theorem lowRank_condition_bound (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) {lam_lo lam_hi : ℝ}
    (hlo_pos : 0 < lam_lo) (hlo_one : lam_lo ≤ 1) (hone_hi : 1 ≤ lam_hi)
    (hlam : ∀ a : Fin m, lam_lo ≤ lam a ∧ lam a ≤ lam_hi)
    {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (dot v (lowRankApply u lam v) / sqNorm v) /
      (dot w (lowRankApply u lam w) / sqNorm w) ≤ lam_hi / lam_lo := by
  have hv_pos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hv
  have hw_pos : 0 < sqNorm w := sqNorm_pos_of_ne_zero hw
  have hbv := (lowRank_quadForm_bounds u hu lam hlo_one hone_hi hlam v).2
  have hbw := (lowRank_quadForm_bounds u hu lam hlo_one hone_hi hlam w).1
  have hr_v : dot v (lowRankApply u lam v) / sqNorm v ≤ lam_hi :=
    (div_le_iff₀ hv_pos).mpr hbv
  have hr_w : lam_lo ≤ dot w (lowRankApply u lam w) / sqNorm w :=
    (le_div_iff₀ hw_pos).mpr hbw
  have hr_w_pos : 0 < dot w (lowRankApply u lam w) / sqNorm w :=
    lt_of_lt_of_le hlo_pos hr_w
  calc
    (dot v (lowRankApply u lam v) / sqNorm v) /
        (dot w (lowRankApply u lam w) / sqNorm w)
        ≤ lam_hi / (dot w (lowRankApply u lam w) / sqNorm w) :=
          div_le_div_of_nonneg_right hr_v hr_w_pos.le
    _ ≤ lam_hi / lam_lo :=
          div_le_div_of_nonneg_left (by linarith) hlo_pos hr_w

/-- Exact inverse-square-root whitening identity: `⟨C^{-1/2} v, C (C^{-1/2} v)⟩ = ‖v‖²`. -/
theorem lowRank_whitening_identity (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) (v : Fin n → ℝ) :
    dot (lowRankInvSqrt u lam v) (lowRankApply u lam (lowRankInvSqrt u lam v)) = sqNorm v := by
  unfold lowRankInvSqrt
  rw [lowRankApply_symm, lowRankApply_comp u hu, ← lowRankApply_symm, lowRankApply_comp u hu]
  have h_one : (fun a => lam a * (1 / Real.sqrt (lam a)) * (1 / Real.sqrt (lam a))) =
      fun _ => (1 : ℝ) := by
    ext a
    have hsq : Real.sqrt (lam a) ^ 2 = lam a := Real.sq_sqrt (hlam_pos a).le
    have hne : Real.sqrt (lam a) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos a)).ne'
    field_simp [hne]
    exact hsq.symm
  rw [h_one, lowRankApply_one]
  rfl

private lemma sqNorm_diagSqrtScale_bounds (d : Fin n → ℝ) {d_lo d_hi : ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd : ∀ i, d_lo ≤ d i ∧ d i ≤ d_hi) (v : Fin n → ℝ) :
    d_lo * sqNorm v ≤ sqNorm (diagSqrtScale d v) ∧
      sqNorm (diagSqrtScale d v) ≤ d_hi * sqNorm v := by
  unfold sqNorm dot diagSqrtScale
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have hsq : Real.sqrt (d i) * v i * (Real.sqrt (d i) * v i) = d i * (v i * v i) := by
      have hs := Real.mul_self_sqrt (hd_pos i).le
      calc
        Real.sqrt (d i) * v i * (Real.sqrt (d i) * v i)
            = (Real.sqrt (d i) * Real.sqrt (d i)) * (v i * v i) := by ring
        _ = d i * (v i * v i) := by rw [hs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (hd i).1 (mul_self_nonneg (v i))
  · refine Finset.sum_le_sum fun i _ => ?_
    have hsq : Real.sqrt (d i) * v i * (Real.sqrt (d i) * v i) = d i * (v i * v i) := by
      have hs := Real.mul_self_sqrt (hd_pos i).le
      calc
        Real.sqrt (d i) * v i * (Real.sqrt (d i) * v i)
            = (Real.sqrt (d i) * Real.sqrt (d i)) * (v i * v i) := by ring
        _ = d i * (v i * v i) := by rw [hs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (hd i).2 (mul_self_nonneg (v i))

private lemma dot_diagSqrtScale_symm (d x y : Fin n → ℝ) :
    dot x (diagSqrtScale d y) = dot (diagSqrtScale d x) y := by
  unfold dot diagSqrtScale
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact quadratic-form bounds for the full DPLR operator `M⁻¹ = D^{1/2} C D^{1/2}`. -/
theorem dplr_quadForm_bounds (d : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) {d_lo d_hi lam_lo lam_hi : ℝ}
    (hd_lo_pos : 0 < d_lo) (hd : ∀ i, d_lo ≤ d i ∧ d i ≤ d_hi)
    (hlam_lo_pos : 0 < lam_lo) (hlo_one : lam_lo ≤ 1) (hone_hi : 1 ≤ lam_hi)
    (hlam : ∀ a, lam_lo ≤ lam a ∧ lam a ≤ lam_hi) (v : Fin n → ℝ) :
    (d_lo * lam_lo) * sqNorm v ≤ dot v (dplrApply d u lam v) ∧
      dot v (dplrApply d u lam v) ≤ (d_hi * lam_hi) * sqNorm v := by
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le hd_lo_pos (hd i).1
  unfold dplrApply
  rw [dot_diagSqrtScale_symm]
  have hC := lowRank_quadForm_bounds u hu lam hlo_one hone_hi hlam (diagSqrtScale d v)
  have hD := sqNorm_diagSqrtScale_bounds d hd_pos hd v
  constructor
  · calc
      (d_lo * lam_lo) * sqNorm v = lam_lo * (d_lo * sqNorm v) := by ring
      _ ≤ lam_lo * sqNorm (diagSqrtScale d v) :=
            mul_le_mul_of_nonneg_left hD.1 hlam_lo_pos.le
      _ ≤ dot (diagSqrtScale d v) (lowRankApply u lam (diagSqrtScale d v)) := hC.1
  · calc
      dot (diagSqrtScale d v) (lowRankApply u lam (diagSqrtScale d v))
          ≤ lam_hi * sqNorm (diagSqrtScale d v) := hC.2
      _ ≤ lam_hi * (d_hi * sqNorm v) :=
            mul_le_mul_of_nonneg_left hD.2 (by linarith)
      _ = (d_hi * lam_hi) * sqNorm v := by ring

/-- Strict positive definiteness of the full DPLR inverse-mass operator. -/
theorem dplr_spd (d : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) {d_lo d_hi lam_lo lam_hi : ℝ}
    (hd_lo_pos : 0 < d_lo) (hd : ∀ i, d_lo ≤ d i ∧ d i ≤ d_hi)
    (hlam_lo_pos : 0 < lam_lo) (hlo_one : lam_lo ≤ 1) (hone_hi : 1 ≤ lam_hi)
    (hlam : ∀ a, lam_lo ≤ lam a ∧ lam a ≤ lam_hi)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dot v (dplrApply d u lam v) := by
  have hb := (dplr_quadForm_bounds d u hu lam hd_lo_pos hd hlam_lo_pos hlo_one hone_hi hlam v).1
  exact lt_of_lt_of_le (mul_pos (mul_pos hd_lo_pos hlam_lo_pos) (sqNorm_pos_of_ne_zero hv)) hb

/-- Exact DPLR whitening kinetic energy identity:
for `p = M^{1/2} z = D^{-1/2} C^{-1/2} z`, `(1 / 2) * pᵀ M⁻¹ p = (1 / 2) * ‖z‖²`. -/
theorem dplr_whitening_kinetic_energy (d : Fin n → ℝ) (hd_pos : ∀ i, 0 < d i)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a, 0 < lam a) (z : Fin n → ℝ) :
    (1 / 2) * dot (dplrSqrtMap d u lam z) (dplrApply d u lam (dplrSqrtMap d u lam z)) =
      (1 / 2) * sqNorm z := by
  congr 1
  unfold dplrApply dplrSqrtMap
  rw [dot_diagSqrtScale_symm]
  have hcancel : diagSqrtScale d (diagInvSqrtScale d (lowRankInvSqrt u lam z)) =
      lowRankInvSqrt u lam z := by
    ext i
    unfold diagSqrtScale diagInvSqrtScale
    have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos i)).ne'
    field_simp [hne]
  rw [hcancel]
  exact lowRank_whitening_identity u hu lam hlam_pos z

end DplrMetric

/-! ## 3. Frozen-Metric Warmup/Production Separation (Conditional Invariance) -/

section FrozenPlanSeparation

variable {Plan : Type*} {n : ℕ}

/-- One transition step of a frozen-plan Markov kernel `K θ` acting on a row distribution `μ`. -/
def kernelStep (K : Plan → Fin n → Fin n → ℝ) (θ : Plan) (μ : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, μ i * K θ i j

/-- `t`-step production iterate of a frozen-plan Markov kernel `K θ`. -/
def kernelIter (K : Plan → Fin n → Fin n → ℝ) (θ : Plan) : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, μ => μ
  | t + 1, μ => kernelStep K θ (kernelIter K θ t μ)

/-- Detailed balance and row-stochasticity imply that `K θ` preserves `π`. -/
theorem detailed_balance_preserves_pi
    (K : Plan → Fin n → Fin n → ℝ) (π : Fin n → ℝ) (θ : Plan)
    (hdb : ∀ i j : Fin n, π i * K θ i j = π j * K θ j i)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, K θ i j = 1) (j : Fin n) :
    kernelStep K θ π j = π j := by
  unfold kernelStep
  calc
    ∑ i : Fin n, π i * K θ i j
        = ∑ i : Fin n, π j * K θ j i := Finset.sum_congr rfl fun i _ => hdb i j
    _ = π j * ∑ i : Fin n, K θ j i := by rw [← Finset.mul_sum]
    _ = π j * 1 := by rw [hrow j]
    _ = π j := mul_one _

/-- For any fixed frozen warmup plan `θ`, every `t`-step production iterate `K(θ)^t`
preserves `π` identically. -/
theorem frozen_plan_iter_preserves_pi
    (K : Plan → Fin n → Fin n → ℝ) (π : Fin n → ℝ) (θ : Plan)
    (hdb : ∀ i j : Fin n, π i * K θ i j = π j * K θ j i)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, K θ i j = 1) :
    ∀ t : ℕ, kernelIter K θ t π = π
  | 0 => rfl
  | t + 1 => by
      simp only [kernelIter]
      rw [frozen_plan_iter_preserves_pi K π θ hdb hrow t]
      exact funext fun j => detailed_balance_preserves_pi K π θ hdb hrow j

/-- Averaging over any normalized pilot plan distribution `ν` preserves `π` identically
at every production step `t`, conditioned on each frozen kernel `K θ` satisfying detailed
balance and row-stochasticity and on stationary initialization at `π`. (Does not prove
ergodicity or convergence from an arbitrary non-stationary warmup state.) -/
theorem pilot_averaged_production_preserves_pi [Fintype Plan]
    (ν : Plan → ℝ) (hν_sum : ∑ θ : Plan, ν θ = 1)
    (K : Plan → Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hdb : ∀ θ (i j : Fin n), π i * K θ i j = π j * K θ j i)
    (hrow : ∀ θ (i : Fin n), ∑ j : Fin n, K θ i j = 1)
    (t : ℕ) (j : Fin n) :
    ∑ θ : Plan, ν θ * kernelIter K θ t π j = π j := by
  have hθ : ∀ θ : Plan, kernelIter K θ t π j = π j := fun θ =>
    congr_fun (frozen_plan_iter_preserves_pi K π θ (hdb θ) (hrow θ) t) j
  simp_rw [hθ, ← Finset.sum_mul, hν_sum, one_mul]

end FrozenPlanSeparation

/-! ## 4. WALNUTS Cumulative Continuation-Probability Ratio & Bounded Halving -/

/-- Sixth-power level-acceptance probability `1 / (1 + (e / tol)^6)`. -/
def pAcc (tol e : ℝ) : ℝ :=
  1 / (1 + (e / tol) ^ 6)

/-- Continuation probability `p_cont(e) = 1 - 1 / (1 + (e / tol)^6)`. -/
def pCont (tol e : ℝ) : ℝ :=
  1 - pAcc tol e

/-- Coarse-level log continuation-probability ratio between reverse and forward
refinement paths: `log (p_cont(e_rev)) - log (p_cont(e_fwd))`.
(Matches `RandomizedWalnuts.walnutsLevelProb_coarse_ratio` and `nuts.rs`: when
forward/reverse acceptance `p_acc` at the selected level `k` is symmetric, it cancels,
leaving only the coarser continuation factors `j < k`.) -/
def logRatio (tol e_fwd e_rev : ℝ) : ℝ :=
  Real.log (pCont tol e_rev) - Real.log (pCont tol e_fwd)

private lemma sixth_pow_nonneg (x : ℝ) : 0 ≤ x ^ 6 := by
  have h : x ^ 6 = (x ^ 3) ^ 2 := by ring
  rw [h]
  positivity

/-- Closed-form ratio representation of `pCont`. -/
theorem pCont_eq_div (tol e : ℝ) :
    pCont tol e = (e / tol) ^ 6 / (1 + (e / tol) ^ 6) := by
  unfold pCont pAcc
  have h6 : 0 ≤ (e / tol) ^ 6 := sixth_pow_nonneg (e / tol)
  have hd : 1 + (e / tol) ^ 6 ≠ 0 := by linarith
  field_simp [hd]
  ring

/-- For strictly positive error `e > 0` and tolerance `tol > 0`, `0 < p_cont(e)`. -/
theorem pCont_pos {tol e : ℝ} (htol : 0 < tol) (he : 0 < e) :
    0 < pCont tol e := by
  rw [pCont_eq_div]
  positivity

/-- For any error `e ≥ 0` and tolerance `tol > 0`, `0 ≤ p_cont(e) < 1`. -/
theorem pCont_bounds {tol e : ℝ} (_htol : 0 < tol) (_he : 0 ≤ e) :
    0 ≤ pCont tol e ∧ pCont tol e < 1 := by
  have h6 : 0 ≤ (e / tol) ^ 6 := sixth_pow_nonneg (e / tol)
  constructor
  · rw [pCont_eq_div]
    exact div_nonneg h6 (by linarith)
  · unfold pCont pAcc
    have : 0 < 1 / (1 + (e / tol) ^ 6) := div_pos one_pos (by linarith)
    linarith

/-- Expresses `logRatio` as `log (pCont tol e_rev / pCont tol e_fwd)` for positive errors. -/
theorem logRatio_eq_log_cont_div {tol e_fwd e_rev : ℝ}
    (htol : 0 < tol) (hfwd : 0 < e_fwd) (hrev : 0 < e_rev) :
    logRatio tol e_fwd e_rev = Real.log (pCont tol e_rev / pCont tol e_fwd) := by
  unfold logRatio
  rw [Real.log_div (pCont_pos htol hrev).ne' (pCont_pos htol hfwd).ne']

/-- Exact antisymmetry of the WALNUTS coarse continuation log-ratio under trajectory reversal. -/
theorem logRatio_antisym (tol e_fwd e_rev : ℝ) :
    logRatio tol e_fwd e_rev = -logRatio tol e_rev e_fwd := by
  unfold logRatio
  ring

/-- Equal forward and reverse errors yield zero log-ratio. -/
theorem logRatio_self (tol e : ℝ) : logRatio tol e e = 0 := by
  unfold logRatio
  ring

/-- Accumulated continuation log-ratio across `k` coarser halving levels is antisymmetric
under reversal. -/
theorem walnuts_logRatio_sum_antisym {k : ℕ} (tol : ℝ) (e_fwd e_rev : Fin k → ℝ) :
    ∑ j : Fin k, logRatio tol (e_fwd j) (e_rev j) =
      -∑ j : Fin k, logRatio tol (e_rev j) (e_fwd j) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => logRatio_antisym tol (e_fwd j) (e_rev j)

/-- Exact exponential identity linking the cumulative continuation log-ratio
`∑_{j<k} [log p_cont(e_{r,j}) - log p_cont(e_{f,j})]` to the product of coarse-level
continuation-probability ratios `∏_{j<k} (p_cont(e_{r,j}) / p_cont(e_{f,j}))`. -/
theorem walnuts_cumulative_cont_ratio_eq_exp_sum {k : ℕ} {tol : ℝ}
    (e_fwd e_rev : Fin k → ℝ) (htol : 0 < tol)
    (hfwd : ∀ j : Fin k, 0 < e_fwd j) (hrev : ∀ j : Fin k, 0 < e_rev j) :
    Real.exp (∑ j : Fin k, logRatio tol (e_fwd j) (e_rev j)) =
      ∏ j : Fin k, (pCont tol (e_rev j) / pCont tol (e_fwd j)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [logRatio_eq_log_cont_div htol (hfwd j) (hrev j),
    Real.exp_log (div_pos (pCont_pos htol (hrev j)) (pCont_pos htol (hfwd j)))]

/-- Exact algebraic Boltzmann detailed-balance weight cancellation for WALNUTS proposals
using the cumulative continuation-probability ratio `∑_{j<k} [log p_cont(e_{r,j}) - log p_cont(e_{f,j})]`. -/
theorem walnuts_detailed_balance_weight_cancel {k : ℕ}
    (H0 H1 tol : ℝ) (e_fwd e_rev : Fin k → ℝ) :
    Real.exp (-H1) * Real.exp (∑ j : Fin k, logRatio tol (e_fwd j) (e_rev j)) =
      Real.exp (-H0) *
        Real.exp (-(H1 - H0) + ∑ j : Fin k, logRatio tol (e_fwd j) (e_rev j)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Explicit continuation-product detailed-balance cancellation across `k` coarser halving levels
(with symmetric acceptance `p_acc` already canceled at the selected level `k`):
`exp(-H1) * ∏_{j<k} p_cont(e_{r,j}) = exp(-H0) * (∏_{j<k} p_cont(e_{f,j})) * exp(-(H1 - H0) + ∑_{j<k} logRatio)`. -/
theorem walnuts_detailed_balance_cont_prod_cancel {k : ℕ}
    (H0 H1 tol : ℝ) (e_fwd e_rev : Fin k → ℝ) (htol : 0 < tol)
    (hfwd : ∀ j : Fin k, 0 < e_fwd j) (hrev : ∀ j : Fin k, 0 < e_rev j) :
    Real.exp (-H1) * (∏ j : Fin k, pCont tol (e_rev j)) =
      Real.exp (-H0) * (∏ j : Fin k, pCont tol (e_fwd j)) *
        Real.exp (-(H1 - H0) + ∑ j : Fin k, logRatio tol (e_fwd j) (e_rev j)) := by
  rw [Real.exp_add, walnuts_cumulative_cont_ratio_eq_exp_sum e_fwd e_rev htol hfwd hrev]
  have hcancel :
      (∏ j : Fin k, pCont tol (e_fwd j)) *
          (∏ j : Fin k, (pCont tol (e_rev j) / pCont tol (e_fwd j))) =
        ∏ j : Fin k, pCont tol (e_rev j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact mul_div_cancel₀ _ (pCont_pos htol (hfwd j)).ne'
  have hH : Real.exp (-H0) * Real.exp (-(H1 - H0)) = Real.exp (-H1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-H1) * (∏ j : Fin k, pCont tol (e_rev j))
        = (Real.exp (-H0) * Real.exp (-(H1 - H0))) *
            ((∏ j : Fin k, pCont tol (e_fwd j)) *
              (∏ j : Fin k, (pCont tol (e_rev j) / pCont tol (e_fwd j)))) := by
            rw [hH, hcancel]
    _ = Real.exp (-H0) * (∏ j : Fin k, pCont tol (e_fwd j)) *
          (Real.exp (-(H1 - H0)) *
            (∏ j : Fin k, (pCont tol (e_rev j) / pCont tol (e_fwd j)))) := by
            ring

/-- At the tolerance boundary `e = tol`, continuation probability is exactly `1 / 2`. -/
theorem pCont_at_tol {tol : ℝ} (htol : 0 < tol) : pCont tol tol = 1 / 2 := by
  unfold pCont pAcc
  rw [div_self htol.ne']
  norm_num

/-- Whenever `0 ≤ e ≤ tol`, the acceptance complement `1 - p_cont(e)` is at least `1 / 2`. -/
theorem walnuts_bounded_halving_accept_floor {tol e : ℝ}
    (htol : 0 < tol) (he_nn : 0 ≤ e) (he : e ≤ tol) :
    1 / 2 ≤ 1 - pCont tol e := by
  have hr_nn : 0 ≤ e / tol := div_nonneg he_nn htol.le
  have hr_le : e / tol ≤ 1 := (div_le_one htol).mpr he
  have hpow_le : (e / tol) ^ 6 ≤ 1 := pow_le_one₀ hr_nn hr_le
  have hpow_nn : 0 ≤ (e / tol) ^ 6 := sixth_pow_nonneg (e / tol)
  unfold pCont pAcc
  have hs : 1 - (1 - 1 / (1 + (e / tol) ^ 6)) = 1 / (1 + (e / tol) ^ 6) := by ring
  rw [hs]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

end Cascade.Kernels.AdaptiveWalnutsV06

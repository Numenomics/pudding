import Cascade.Kernels.RandomizedWalnuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.WithDensity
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

5. **General invertible block-congruence `BdLr` SPD & kinetic-whitening theorems**:
   - `lowRankApply_spd_of_pos`, `lowRankMatrix_mulVec`, `lowRankMatrix_isSymm`, `lowRankMatrix_posDef`:
     matrix bridge for `A = I + ∑_a (λ_a - 1) u_a u_aᵀ` assuming only `IsOrthonormal u` and `λ_a > 0`.
   - `bdlrMatrix_isSymm`, `bdlr_quadForm_eq`, `bdlrMatrix_posDef`, `bdlr_kinetic_whitening_eq`,
     `bdlr_kinetic_whitening_pos`, and `bdlr_full_whitening_kinetic_energy`: symmetry, strict SPD, and
     exact kinetic-energy whitening `(1/2) pᵀ M⁻¹ p = (1/2) (Cᵀ p)ᵀ A (Cᵀ p) = (1/2) ‖z‖²` for any
     invertible congruence `C` (with `p = C⁻ᵀ A⁻¹/² z`).
   - `diagSqrtMatrix_isUnit_det`, `bdlrBlock_isUnit_det`, `bdlrBlock_isSymm`, `bdlrBlock_posDef`,
     `bdlrBlock_full_whitening_kinetic_energy`, and `bdlrBlock_eq_dplr_of_one`: specialization to the
     `nuts.rs` block operator `M⁻¹ = D^{1/2} L_blk A L_blkᵀ D^{1/2}`, recovering `dplrApply` at `L_blk = I`.

6. **Soft-randomized capped WALNUTS level normalization & labelled-flux bridge**:
   - Bridges directly to `Cascade.RandomizedWalnuts` (`pAcc_eq_walnutsSoftAccept`,
     `pCont_eq_one_sub_walnutsSoftAccept`, `softLevelProb_lt`, `softLevelProb_cap`).
   - `softLevelProb_nonneg` and `softLevelProb_sum_eq_one`: exact nonnegativity and normalization
     `∑_{k=0}^{kMax} P(k) = 1` for all `e_j ∈ ℝ`, including `e_j = 0`.
   - `softLevelProb_zero_error_cut`, `softLevelProb_zero_error_at_zero`,
     `softLevelProb_zero_error_gt_zero`, and `softLevelProb_pos_implies_coarse_pos`: exact zero-error
     boundary behavior and positive-support nonvanishing (no division by zero or `log 0`).
   - `softLevelProb_coarse_ratio` and `softLevelProb_ratio_eq_exp_logRatio_sum`: exact coarse-level
     ratio and exponential log-ratio identity on the positive-probability support.
   - `softAcceptProb_nonneg`, `softAcceptProb_le_one`, `softAcceptProb_eq_min_exp_delta`,
     `softLevelFlux_eq_min`, `softLevelFlux_sym`, `softLevelFlux_sym_of_exp_ratio`,
     `softLevel_integral_detailed_balance`, `softLevel_capped_sum_detailed_balance`, and
     `softLevel_capped_boltzmann_invariance`: general-state / continuous-state labelled-flux detailed
     balance and unconditional Boltzmann-measure invariance for the capped soft-randomized level
     kernel with volume-preserving, flip-involutive dyadic leapfrog maps `Φ_k`.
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

/-! ## 5. General Invertible Block-Congruence `BdLr` SPD & Kinetic-Whitening Theorems

Extends Section 2 from the diagonal-congruence case (`M⁻¹ = D^{1/2} A D^{1/2}`) to the full
block-diagonal-plus-low-rank congruence operator implemented in `nuts.rs`:
`M⁻¹ = C A Cᵀ` where `A = I + U diag(λ - 1) Uᵀ` with orthonormal columns `U` and `λ_a > 0`,
and `C` is any invertible matrix (covering `C = D^{1/2} L_blk` for any positive diagonal `D`
and invertible block factor `L_blk`). -/

section BdlrMetric

open scoped Matrix

variable {n m : ℕ}

/-- Strict positive definiteness of `lowRankApply u lam` assuming only `∀ a, 0 < lam a`
(no caller-supplied eigenvalue bounds `lam_lo ≤ 1 ≤ lam_hi` required). -/
theorem lowRankApply_spd_of_pos (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dot v (lowRankApply u lam v) := by
  let r : Fin n → ℝ := fun i => v i - ∑ a : Fin m, dot (u a) v * u a i
  have hbes : sqNorm r + ∑ a : Fin m, (dot (u a) v) ^ 2 = sqNorm v := lowRank_bessel u hu v
  have hdecomp : dot v (lowRankApply u lam v) =
      sqNorm r + ∑ a : Fin m, lam a * (dot (u a) v) ^ 2 := by
    rw [lowRank_quadForm_eq, ← hbes, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hdecomp]
  have hr_nn : 0 ≤ sqNorm r := sqNorm_nonneg r
  have hs_nn : 0 ≤ ∑ a : Fin m, lam a * (dot (u a) v) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hlam_pos a).le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero : sqNorm r + ∑ a : Fin m, lam a * (dot (u a) v) ^ 2 = 0 := le_antisymm hle (add_nonneg hr_nn hs_nn)
  have hr_zero : sqNorm r = 0 := by linarith
  have hs_zero : ∑ a : Fin m, lam a * (dot (u a) v) ^ 2 = 0 := by linarith
  have hdot_zero : ∀ a : Fin m, dot (u a) v = 0 := by
    intro a
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (hlam_pos b).le (sq_nonneg _))).mp hs_zero a (Finset.mem_univ a)
    have hsq_zero : (dot (u a) v) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left (hlam_pos a).ne'
    exact sq_eq_zero_iff.mp hsq_zero
  have hr_fun_zero : r = 0 := by
    by_contra hr_ne
    exact (sqNorm_pos_of_ne_zero hr_ne).ne' hr_zero
  apply hv
  ext i
  have hri : v i - ∑ a : Fin m, dot (u a) v * u a i = 0 := congr_fun hr_fun_zero i
  have hsum_zero : ∑ a : Fin m, dot (u a) v * u a i = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hdot_zero a, zero_mul]
  change v i = 0
  linarith

/-- Matrix representation of the orthogonal low-rank core
`A = I + ∑_a (λ_a - 1) u_a u_aᵀ`. -/
def lowRankMatrix (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + ∑ a : Fin m, (lam a - 1) • Matrix.vecMulVec (u a) (u a)

/-- Diagonal square-root matrix `D^{1/2}`. -/
def diagSqrtMatrix (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => Real.sqrt (d i)

/-- General congruence `BdLr` inverse-mass matrix `M⁻¹ = C A Cᵀ`. -/
def bdlrMatrix (C : Matrix (Fin n) (Fin n) ℝ) (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  C * lowRankMatrix u lam * Matrix.transpose C

/-- Matrix-vector action of `lowRankMatrix` agrees identically with `lowRankApply`. -/
theorem lowRankMatrix_mulVec (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (v : Fin n → ℝ) :
    (lowRankMatrix u lam).mulVec v = lowRankApply u lam v := by
  ext i
  unfold lowRankMatrix lowRankApply
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  calc
    ∑ j : Fin n, (∑ a : Fin m, (lam a - 1) * (u a i * u a j)) * v j
        = ∑ j : Fin n, ∑ a : Fin m, (lam a - 1) * (u a j * v j) * u a i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin m, ∑ j : Fin n, (lam a - 1) * (u a j * v j) * u a i :=
            Finset.sum_comm
    _ = ∑ a : Fin m, (lam a - 1) * dot (u a) v * u a i := by
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold dot
            rw [Finset.mul_sum, Finset.sum_mul]

/-- Symmetry of the low-rank core matrix `A = I + ∑_a (λ_a - 1) u_a u_aᵀ`. -/
theorem lowRankMatrix_isSymm (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    (lowRankMatrix u lam).IsSymm := by
  unfold lowRankMatrix
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  congr 1
  · by_cases h : i = j <;> simp [h, eq_comm]
  · refine Finset.sum_congr rfl fun a _ => by ring

/-- Strict positive definiteness of `lowRankMatrix u lam` for orthonormal `u` and `λ_a > 0`. -/
theorem lowRankMatrix_posDef (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) :
    (lowRankMatrix u lam).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (lowRankMatrix_isSymm u lam).eq
  · intro v hv
    rw [star_trivial, lowRankMatrix_mulVec]
    exact lowRankApply_spd_of_pos u hu lam hlam_pos hv

/-- Symmetry of the general congruence operator `M⁻¹ = C A Cᵀ`. -/
theorem bdlrMatrix_isSymm (C : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    (bdlrMatrix C u lam).IsSymm := by
  unfold bdlrMatrix
  change (C * lowRankMatrix u lam * Matrix.transpose C)ᵀ =
    C * lowRankMatrix u lam * Matrix.transpose C
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (lowRankMatrix_isSymm u lam).eq, Matrix.mul_assoc]

/-- Exact congruence quadratic-form identity:
`pᵀ (C A Cᵀ) p = (Cᵀ p)ᵀ A (Cᵀ p)`. -/
theorem bdlr_quadForm_eq (C : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (p : Fin n → ℝ) :
    dotProduct p ((bdlrMatrix C u lam).mulVec p) =
      dotProduct (Cᵀ.mulVec p) ((lowRankMatrix u lam).mulVec (Cᵀ.mulVec p)) := by
  unfold bdlrMatrix
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Strict positive definiteness of `M⁻¹ = C A Cᵀ` for any invertible matrix `C`,
orthonormal columns `u`, and positive eigenvalues `λ_a > 0`. -/
theorem bdlrMatrix_posDef (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsUnit C.det)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) :
    (bdlrMatrix C u lam).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (bdlrMatrix_isSymm C u lam).eq
  · intro p hp
    rw [star_trivial, bdlr_quadForm_eq]
    have hCT_ne : Cᵀ.mulVec p ≠ 0 := by
      intro hzero
      apply hp
      have hCT_unit : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
      have hinv : Cᵀ⁻¹ * Cᵀ = 1 := Matrix.nonsing_inv_mul Cᵀ hCT_unit
      calc
        p = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec p := (Matrix.one_mulVec p).symm
        _ = (Cᵀ⁻¹ * Cᵀ).mulVec p := by rw [hinv]
        _ = Cᵀ⁻¹.mulVec (Cᵀ.mulVec p) := (Matrix.mulVec_mulVec p Cᵀ⁻¹ Cᵀ).symm
        _ = Cᵀ⁻¹.mulVec 0 := by rw [hzero]
        _ = 0 := Matrix.mulVec_zero _
    rw [lowRankMatrix_mulVec]
    exact lowRankApply_spd_of_pos u hu lam hlam_pos hCT_ne

/-- Exact kinetic-energy whitening identity for any congruence matrix `C`:
`(1 / 2) pᵀ M⁻¹ p = (1 / 2) (Cᵀ p)ᵀ A (Cᵀ p)`. -/
theorem bdlr_kinetic_whitening_eq (C : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) (p : Fin n → ℝ) :
    (1 / 2 : ℝ) * dotProduct p ((bdlrMatrix C u lam).mulVec p) =
      (1 / 2 : ℝ) * dotProduct (Cᵀ.mulVec p) ((lowRankMatrix u lam).mulVec (Cᵀ.mulVec p)) := by
  rw [bdlr_quadForm_eq]

/-- Strict positivity of the kinetic energy `(1 / 2) pᵀ M⁻¹ p` for all nonzero momenta `p`. -/
theorem bdlr_kinetic_whitening_pos (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsUnit C.det)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a)
    {p : Fin n → ℝ} (hp : p ≠ 0) :
    0 < (1 / 2 : ℝ) * dotProduct p ((bdlrMatrix C u lam).mulVec p) := by
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (bdlrMatrix_posDef C hC u hu lam hlam_pos)).2 hp
  rw [star_trivial] at hpos
  linarith

/-- Full whitened kinetic-energy identity for `M⁻¹ = C A Cᵀ`:
for `p = C⁻ᵀ A⁻¹/² z`, `(1 / 2) pᵀ M⁻¹ p = (1 / 2) ‖z‖²`. -/
theorem bdlr_full_whitening_kinetic_energy (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsUnit C.det)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) (z : Fin n → ℝ) :
    let p : Fin n → ℝ := (C⁻¹)ᵀ.mulVec (lowRankInvSqrt u lam z)
    (1 / 2 : ℝ) * dotProduct p ((bdlrMatrix C u lam).mulVec p) = (1 / 2 : ℝ) * sqNorm z := by
  intro p
  rw [bdlr_kinetic_whitening_eq]
  have hcancel : Cᵀ.mulVec p = lowRankInvSqrt u lam z := by
    dsimp only [p]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul C hC,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [hcancel, lowRankMatrix_mulVec]
  congr 1
  exact lowRank_whitening_identity u hu lam hlam_pos z

/-- `diagSqrtMatrix d` is invertible whenever all diagonal entries satisfy `0 < d i`. -/
theorem diagSqrtMatrix_isUnit_det (d : Fin n → ℝ) (hd_pos : ∀ i : Fin n, 0 < d i) :
    IsUnit (diagSqrtMatrix d).det := by
  unfold diagSqrtMatrix
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ =>
    (Real.sqrt_pos.mpr (hd_pos i)).ne'

/-- Invertibility of the `nuts.rs` block-diagonal congruence factor `C = D^{1/2} L_blk`. -/
theorem bdlrBlock_isUnit_det (d : Fin n → ℝ) (hd_pos : ∀ i : Fin n, 0 < d i)
    (L_blk : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L_blk.det) :
    IsUnit (diagSqrtMatrix d * L_blk).det := by
  rw [Matrix.det_mul]
  exact (diagSqrtMatrix_isUnit_det d hd_pos).mul hL

/-- Symmetry of the `nuts.rs` operator
`M⁻¹ = D^{1/2} L_blk [I + U diag(λ - 1) Uᵀ] L_blkᵀ D^{1/2}`. -/
theorem bdlrBlock_isSymm (d : Fin n → ℝ) (L_blk : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → Fin n → ℝ) (lam : Fin m → ℝ) :
    (bdlrMatrix (diagSqrtMatrix d * L_blk) u lam).IsSymm :=
  bdlrMatrix_isSymm (diagSqrtMatrix d * L_blk) u lam

/-- Strict positive definiteness of the `nuts.rs` operator
`M⁻¹ = D^{1/2} L_blk [I + U diag(λ - 1) Uᵀ] L_blkᵀ D^{1/2}`. -/
theorem bdlrBlock_posDef (d : Fin n → ℝ) (hd_pos : ∀ i : Fin n, 0 < d i)
    (L_blk : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L_blk.det)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) :
    (bdlrMatrix (diagSqrtMatrix d * L_blk) u lam).PosDef :=
  bdlrMatrix_posDef (diagSqrtMatrix d * L_blk)
    (bdlrBlock_isUnit_det d hd_pos L_blk hL) u hu lam hlam_pos

/-- Exact whitened kinetic energy for the `nuts.rs` block-congruence operator
`M⁻¹ = (D^{1/2} L_blk) A (D^{1/2} L_blk)ᵀ`. -/
theorem bdlrBlock_full_whitening_kinetic_energy (d : Fin n → ℝ) (hd_pos : ∀ i : Fin n, 0 < d i)
    (L_blk : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L_blk.det)
    (u : Fin m → Fin n → ℝ) (hu : IsOrthonormal u)
    (lam : Fin m → ℝ) (hlam_pos : ∀ a : Fin m, 0 < lam a) (z : Fin n → ℝ) :
    let C := diagSqrtMatrix d * L_blk
    let p : Fin n → ℝ := (C⁻¹)ᵀ.mulVec (lowRankInvSqrt u lam z)
    (1 / 2 : ℝ) * dotProduct p ((bdlrMatrix C u lam).mulVec p) = (1 / 2 : ℝ) * sqNorm z :=
  bdlr_full_whitening_kinetic_energy (diagSqrtMatrix d * L_blk)
    (bdlrBlock_isUnit_det d hd_pos L_blk hL) u hu lam hlam_pos z

/-- Setting `L_blk = I` recovers the diagonal-congruence `dplrApply` operator identically. -/
theorem bdlrBlock_eq_dplr_of_one (d : Fin n → ℝ) (u : Fin m → Fin n → ℝ)
    (lam : Fin m → ℝ) (v : Fin n → ℝ) :
    (bdlrMatrix (diagSqrtMatrix d * 1) u lam).mulVec v = dplrApply d u lam v := by
  have hdiag : ∀ w : Fin n → ℝ, (diagSqrtMatrix d).mulVec w = diagSqrtScale d w := by
    intro w
    ext i
    simp [diagSqrtMatrix, diagSqrtScale, Matrix.mulVec_diagonal]
  have hsymm : (diagSqrtMatrix d)ᵀ = diagSqrtMatrix d := by
    simp [diagSqrtMatrix]
  unfold bdlrMatrix dplrApply
  rw [Matrix.mul_one, hsymm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdiag, lowRankMatrix_mulVec, hdiag]

end BdlrMetric

/-! ## 6. Soft-Randomized Capped WALNUTS Level Normalization & Labelled-Flux Bridge

Connects Section 4 directly to `Cascade.RandomizedWalnuts`:
- Proves exact nonnegativity and normalization `∑_{k=0}^{kMax} P(k) = 1` for all `e_j ∈ ℝ`,
  including `e_j = 0` (`a(0) = 1`, `c(0) = 0`).
- Proves exact zero-error boundary behavior (`e_0 = 0 ⟹ P(0) = 1 ∧ ∀ k ≥ 1, P(k) = 0`)
  and positive-support nonvanishing (`P(k) > 0 ⟹ ∀ j < k, pCont(e_j) > 0`), eliminating
  any division by zero or `log 0` on positive-probability paths.
- Proves general-state / continuous-state labelled-flux detailed balance and Boltzmann
  measure invariance for the capped soft-randomized level kernel using volume-preserving,
  flip-involutive dyadic leapfrog maps `Φ_k`. -/

/-- `pAcc` coincides definitionally with `Cascade.RandomizedWalnuts.walnutsSoftAccept`. -/
theorem pAcc_eq_walnutsSoftAccept (tol e : ℝ) :
    pAcc tol e = Cascade.RandomizedWalnuts.walnutsSoftAccept e tol :=
  rfl

/-- `pCont` coincides definitionally with `1 - Cascade.RandomizedWalnuts.walnutsSoftAccept`. -/
theorem pCont_eq_one_sub_walnutsSoftAccept (tol e : ℝ) :
    pCont tol e = 1 - Cascade.RandomizedWalnuts.walnutsSoftAccept e tol :=
  rfl

/-- Capped soft-randomized WALNUTS level selection probability with acceptance `pAcc tol (e j)`
for `j < kMax` and residual mass `∏_{j < kMax} pCont tol (e j)` at `k = kMax`. -/
def softLevelProb (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  Cascade.RandomizedWalnuts.walnutsLevelProb kMax (fun j => pAcc tol (e j)) k

/-- Below the cap (`k < kMax`), `softLevelProb` equals `(∏_{j < k} c(e_j)) * a(e_k)`. -/
theorem softLevelProb_lt {kMax k : ℕ} (hk : k < kMax) (tol : ℝ) (e : ℕ → ℝ) :
    softLevelProb kMax tol e k =
      (∏ j ∈ Finset.range k, pCont tol (e j)) * pAcc tol (e k) := by
  simp only [softLevelProb, Cascade.RandomizedWalnuts.walnutsLevelProb, hk, ↓reduceIte, pCont]
  ring

/-- At the cap (`k = kMax`), `softLevelProb` carries the exact residual mass `∏_{j < kMax} c(e_j)`. -/
theorem softLevelProb_cap (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ) :
    softLevelProb kMax tol e kMax = ∏ j ∈ Finset.range kMax, pCont tol (e j) := by
  simp [softLevelProb, Cascade.RandomizedWalnuts.walnutsLevelProb, pCont]

/-- Exact nonnegativity of `softLevelProb` for *all* `e : ℕ → ℝ` (including `e_j = 0`). -/
theorem softLevelProb_nonneg (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    0 ≤ softLevelProb kMax tol e k :=
  Cascade.RandomizedWalnuts.walnutsLevelProb_nonneg kMax (fun j => pAcc tol (e j))
    (fun j _ =>
      ⟨(Cascade.RandomizedWalnuts.walnutsSoftAccept_pos (e j) tol).le,
       Cascade.RandomizedWalnuts.walnutsSoftAccept_le_one (e j) tol⟩) k

/-- Exact probability normalization `∑_{k=0}^{kMax} P(k) = 1` for *all* `e : ℕ → ℝ`
(including `e_j = 0`, where `a(0) = 1` and `c(0) = 0`). -/
theorem softLevelProb_sum_eq_one (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ) :
    ∑ k ∈ Finset.range (kMax + 1), softLevelProb kMax tol e k = 1 :=
  Cascade.RandomizedWalnuts.walnutsLevelProb_sum_eq_one kMax (fun j => pAcc tol (e j))

/-- General zero-error cutoff: if `e j₀ = 0` at any level `j₀ < kMax`, every strictly finer
level `k > j₀` receives probability `0`. -/
theorem softLevelProb_zero_error_cut {kMax j₀ k : ℕ} (_hj₀ : j₀ < kMax) (hjk : j₀ < k)
    (tol : ℝ) (e : ℕ → ℝ) (he : e j₀ = 0) :
    softLevelProb kMax tol e k = 0 := by
  unfold softLevelProb Cascade.RandomizedWalnuts.walnutsLevelProb
  have hprod_zero : ∏ j ∈ Finset.range k, (1 - pAcc tol (e j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hjk) (by
      rw [he, pAcc_eq_walnutsSoftAccept, Cascade.RandomizedWalnuts.walnutsSoftAccept_at_zero,
        sub_self])
  rw [hprod_zero, mul_zero]

/-- Zero-error boundary at level `0`: if `e 0 = 0`, then `P(0) = 1` (for every cap `kMax`). -/
theorem softLevelProb_zero_error_at_zero (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ) (he : e 0 = 0) :
    softLevelProb kMax tol e 0 = 1 := by
  cases kMax with
  | zero => simp [softLevelProb, Cascade.RandomizedWalnuts.walnutsLevelProb]
  | succ m =>
    rw [softLevelProb_lt (Nat.zero_lt_succ m)]
    simp [he, pAcc_eq_walnutsSoftAccept, Cascade.RandomizedWalnuts.walnutsSoftAccept_at_zero]

/-- Zero-error boundary above level `0`: if `e 0 = 0`, then `P(k) = 0` for all `k ≥ 1`. -/
theorem softLevelProb_zero_error_gt_zero (kMax : ℕ) (tol : ℝ) (e : ℕ → ℝ)
    (he : e 0 = 0) {k : ℕ} (hk : 1 ≤ k) :
    softLevelProb kMax tol e k = 0 := by
  cases kMax with
  | zero =>
    have hnot_lt : ¬ (k < 0) := by omega
    have hnot_eq : k ≠ 0 := by omega
    simp [softLevelProb, Cascade.RandomizedWalnuts.walnutsLevelProb, hnot_lt, hnot_eq]
  | succ m =>
    exact softLevelProb_zero_error_cut (Nat.zero_lt_succ m) (by omega) tol e he

/-- Any level `k` with strictly positive selection probability `softLevelProb kMax tol e k > 0`
has strictly positive continuation probability `pCont tol (e j) > 0` at every coarser level `j < k`
(ruling out division by zero and `log 0` on positive-probability paths). -/
theorem softLevelProb_pos_implies_coarse_pos {kMax k : ℕ} {tol : ℝ} {e : ℕ → ℝ}
    (hpos : 0 < softLevelProb kMax tol e k) {j : ℕ} (hj : j < k) :
    0 < pCont tol (e j) := by
  have hnn : 0 ≤ pCont tol (e j) := by
    rw [pCont_eq_one_sub_walnutsSoftAccept]
    linarith [Cascade.RandomizedWalnuts.walnutsSoftAccept_le_one (e j) tol]
  by_contra hle
  push Not at hle
  have hzero : pCont tol (e j) = 0 := le_antisymm hle hnn
  have hprod_zero : ∏ i ∈ Finset.range k, (1 - pAcc tol (e i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzero
  have hp_zero : softLevelProb kMax tol e k = 0 := by
    unfold softLevelProb Cascade.RandomizedWalnuts.walnutsLevelProb
    rw [hprod_zero, mul_zero]
  linarith

/-- On positive forward probability, symmetric selected-level acceptance reduces
`softLevelProb kMax tol eRev k / softLevelProb kMax tol eFwd k` exclusively to coarser levels `j < k`. -/
theorem softLevelProb_coarse_ratio {kMax k : ℕ} {tol : ℝ} {eFwd eRev : ℕ → ℝ}
    (hk : k ≤ kMax)
    (hFwdPos : 0 < softLevelProb kMax tol eFwd k)
    (hsel : k < kMax → pAcc tol (eRev k) = pAcc tol (eFwd k)) :
    softLevelProb kMax tol eRev k / softLevelProb kMax tol eFwd k =
      ∏ j ∈ Finset.range k, (pCont tol (eRev j) / pCont tol (eFwd j)) := by
  refine Cascade.RandomizedWalnuts.walnutsLevelProb_coarse_ratio kMax k
    (fun j => pAcc tol (eFwd j)) (fun j => pAcc tol (eRev j)) hk ?_ ?_
  · intro hlt
    exact ⟨hsel hlt, (Cascade.RandomizedWalnuts.walnutsSoftAccept_pos (eFwd k) tol).ne'⟩
  · intro j hj
    exact (softLevelProb_pos_implies_coarse_pos hFwdPos hj).ne'

/-- Exact exponential log-ratio identity on the positive-probability support
(`P_fwd(k) > 0` and `P_rev(k) > 0`): no external `e_j > 0` assumption is needed because
positivity of both path probabilities automatically rules out `pCont = 0`. -/
theorem softLevelProb_ratio_eq_exp_logRatio_sum {kMax k : ℕ} {tol : ℝ} {eFwd eRev : ℕ → ℝ}
    (hk : k ≤ kMax)
    (hFwdPos : 0 < softLevelProb kMax tol eFwd k)
    (hRevPos : 0 < softLevelProb kMax tol eRev k)
    (hsel : k < kMax → pAcc tol (eRev k) = pAcc tol (eFwd k)) :
    softLevelProb kMax tol eRev k / softLevelProb kMax tol eFwd k =
      Real.exp (∑ j ∈ Finset.range k, logRatio tol (eFwd j) (eRev j)) := by
  rw [softLevelProb_coarse_ratio hk hFwdPos hsel, Real.exp_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hcf : 0 < pCont tol (eFwd j) := softLevelProb_pos_implies_coarse_pos hFwdPos hjlt
  have hcr : 0 < pCont tol (eRev j) := softLevelProb_pos_implies_coarse_pos hRevPos hjlt
  unfold logRatio
  rw [← Real.log_div hcr.ne' hcf.ne', Real.exp_log (div_pos hcr hcf)]

section SoftLevelFluxBalance

open MeasureTheory

/-- Acceptance probability for a level-`k` leapfrog proposal `z ↦ Φ z` with forward/reverse
selection probabilities `pFwd`, `pRev`, returning `0` outside the positive-probability support
(`pFwd z > 0 ∧ pRev z > 0`) so zero continuation probabilities never divide by zero. -/
def softAcceptProb {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) (z : α) : ℝ :=
  if 0 < pFwd z ∧ 0 < pRev z then
    min 1 (Real.exp (-(H (Φ z) - H z)) * (pRev z / pFwd z))
  else 0

/-- Boltzmann-weighted level-`k` labelled flux `exp(-H z) * pFwd z * softAcceptProb`. -/
def softLevelFlux {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) (z : α) : ℝ :=
  Real.exp (-H z) * pFwd z * softAcceptProb H Φ pFwd pRev z

theorem softAcceptProb_nonneg {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) (z : α) :
    0 ≤ softAcceptProb H Φ pFwd pRev z := by
  unfold softAcceptProb
  split_ifs with h
  · exact le_min (by norm_num) (mul_nonneg (Real.exp_pos _).le (div_nonneg h.2.le h.1.le))
  · exact le_rfl

theorem softAcceptProb_le_one {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) (z : α) :
    softAcceptProb H Φ pFwd pRev z ≤ 1 := by
  unfold softAcceptProb
  split_ifs
  · exact min_le_left _ _
  · norm_num

/-- On the positive-probability support where `pRev z / pFwd z = exp Δ`, `softAcceptProb`
equals the exact log-ratio Metropolis rule `min 1 (exp(-(H(Φ z) - H z) + Δ))`. -/
theorem softAcceptProb_eq_min_exp_delta {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) {z : α} {Δ : ℝ}
    (hpos : 0 < pFwd z ∧ 0 < pRev z)
    (hratio : pRev z / pFwd z = Real.exp Δ) :
    softAcceptProb H Φ pFwd pRev z = min 1 (Real.exp (-(H (Φ z) - H z) + Δ)) := by
  unfold softAcceptProb
  rw [ite_eq_left hpos, hratio, ← Real.exp_add]

/-- Explicit symmetric-min representation of the Boltzmann-weighted level-`k` flux. -/
theorem softLevelFlux_eq_min {α : Type*} (H : α → ℝ) (Φ : α → α)
    (pFwd pRev : α → ℝ) (z : α) :
    softLevelFlux H Φ pFwd pRev z =
      if 0 < pFwd z ∧ 0 < pRev z then
        min (Real.exp (-H z) * pFwd z) (Real.exp (-H (Φ z)) * pRev z)
      else 0 := by
  unfold softLevelFlux softAcceptProb
  split_ifs with h
  · have hwf_pos : 0 < Real.exp (-H z) * pFwd z := mul_pos (Real.exp_pos _) h.1
    rw [mul_min_of_nonneg _ _ hwf_pos.le, mul_one]
    congr 1
    have hE : Real.exp (-H z) * Real.exp (-(H (Φ z) - H z)) = Real.exp (-H (Φ z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-H z) * pFwd z * (Real.exp (-(H (Φ z) - H z)) * (pRev z / pFwd z))
          = (Real.exp (-H z) * Real.exp (-(H (Φ z) - H z))) *
              (pFwd z * (pRev z / pFwd z)) := by ring
      _ = Real.exp (-H (Φ z)) * pRev z := by
            rw [hE, mul_div_cancel₀ _ h.1.ne']
  · simp

/-- Pointwise labelled-flux detailed balance for a flip-involutive leapfrog map `Φ` with
even Hamiltonian `H`: the forward Boltzmann-weighted flux from `z` to `flip (Φ z)` equals
the reverse flux from `flip (Φ z)` to `z` everywhere (both inside and outside positive support). -/
theorem softLevelFlux_sym {α : Type*} (H : α → ℝ) (flip Φ : α → α)
    (p : α → ℝ)
    (hHeven : ∀ z, H (flip z) = H z)
    (hRev : ∀ z, flip (Φ (flip (Φ z))) = z)
    (z : α) :
    let pRev := fun x => p (flip (Φ x))
    softLevelFlux H Φ p pRev (flip (Φ z)) = softLevelFlux H Φ p pRev z := by
  intro pRev
  rw [softLevelFlux_eq_min, softLevelFlux_eq_min]
  have hH1 : H (flip (Φ z)) = H (Φ z) := hHeven (Φ z)
  have hH2 : H (Φ (flip (Φ z))) = H z := by
    calc
      H (Φ (flip (Φ z))) = H (flip (Φ (flip (Φ z)))) := (hHeven _).symm
      _ = H z := by rw [hRev z]
  have hp1 : p (flip (Φ z)) = pRev z := rfl
  have hp2 : pRev (flip (Φ z)) = p z := by
    dsimp only [pRev]
    rw [hRev z]
  rw [hH1, hH2, hp1, hp2]
  by_cases hc : 0 < p z ∧ 0 < pRev z
  · simp [hc, min_comm]
  · simp only [hc, ↓reduceIte]
    exact ite_eq_right (fun h => hc ⟨h.2, h.1⟩)

/-- Pointwise labelled-flux balance expressed via `exp Δ_soft` on the positive-probability support
(directly matching the `nuts.rs` soft log-ratio acceptance formula). -/
theorem softLevelFlux_sym_of_exp_ratio {α : Type*} (H : α → ℝ) (flip Φ : α → α)
    (p Δ : α → ℝ)
    (hHeven : ∀ z, H (flip z) = H z)
    (hRev : ∀ z, flip (Φ (flip (Φ z))) = z)
    (hRatio : ∀ z, 0 < p z → 0 < p (flip (Φ z)) →
      p (flip (Φ z)) / p z = Real.exp (Δ z))
    (z : α) :
    let pRev := fun x => p (flip (Φ x))
    let αFwd := if 0 < p z ∧ 0 < pRev z then
        min 1 (Real.exp (-(H (Φ z) - H z) + Δ z))
      else 0
    let αBwd := if 0 < p (flip (Φ z)) ∧ 0 < pRev (flip (Φ z)) then
        min 1 (Real.exp (-(H (Φ (flip (Φ z))) - H (flip (Φ z))) + Δ (flip (Φ z))))
      else 0
    Real.exp (-H (flip (Φ z))) * p (flip (Φ z)) * αBwd =
      Real.exp (-H z) * p z * αFwd := by
  intro pRev αFwd αBwd
  have h1 : αFwd = softAcceptProb H Φ p pRev z := by
    dsimp only [αFwd]
    split_ifs with h
    · exact (softAcceptProb_eq_min_exp_delta H Φ p pRev h (hRatio z h.1 h.2)).symm
    · simp [softAcceptProb, h]
  have h2 : αBwd = softAcceptProb H Φ p pRev (flip (Φ z)) := by
    dsimp only [αBwd]
    split_ifs with h
    · exact (softAcceptProb_eq_min_exp_delta H Φ p pRev h
        (hRatio (flip (Φ z)) h.1 h.2)).symm
    · simp [softAcceptProb, h]
  rw [h1, h2]
  exact softLevelFlux_sym H flip Φ p hHeven hRev z

private lemma softLevelFlux_measurable {α : Type*} [MeasurableSpace α]
    (H : α → ℝ) (flip Φ : α → α) (p : α → ℝ)
    (hHMeas : Measurable H) (hFlipMeas : Measurable flip)
    (hΦMeas : Measurable Φ) (hPMeas : Measurable p) :
    Measurable fun z =>
      ENNReal.ofReal (softLevelFlux H Φ p (fun x => p (flip (Φ x))) z) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hpRevMeas : Measurable fun z => p (flip (Φ z)) :=
    hPMeas.comp (hFlipMeas.comp hΦMeas)
  have hCondMeas : MeasurableSet {z : α | 0 < p z ∧ 0 < p (flip (Φ z))} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hPMeas).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hpRevMeas)
  have hEq : (fun z => softLevelFlux H Φ p (fun x => p (flip (Φ x))) z) =
      Set.indicator {z : α | 0 < p z ∧ 0 < p (flip (Φ z))}
        (fun z => min (Real.exp (-H z) * p z) (Real.exp (-H (Φ z)) * p (flip (Φ z)))) := by
    funext z
    rw [softLevelFlux_eq_min]
    by_cases h : 0 < p z ∧ 0 < p (flip (Φ z)) <;> simp [Set.indicator, h]
  change Measurable (fun z => softLevelFlux H Φ p (fun x => p (flip (Φ x))) z)
  rw [hEq]
  exact Measurable.indicator
    ((Real.continuous_exp.measurable.comp hHMeas.neg |>.mul hPMeas).min
      ((Real.continuous_exp.measurable.comp (hHMeas.comp hΦMeas).neg).mul hpRevMeas))
    hCondMeas

private lemma lintegral_sum_finset {α β : Type*} [MeasurableSpace α] [DecidableEq β]
    (μ : Measure α) (s : Finset β) (f : β → α → ENNReal)
    (hf : ∀ b ∈ s, Measurable (f b)) :
    ∫⁻ z, ∑ b ∈ s, f b z ∂μ = ∑ b ∈ s, ∫⁻ z, f b z ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have ht : ∀ b ∈ t, Measurable (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    calc
      ∫⁻ z, ∑ b ∈ insert a t, f b z ∂μ
          = ∫⁻ z, f a z + ∑ b ∈ t, f b z ∂μ := by
              refine lintegral_congr fun z => Finset.sum_insert hat
      _ = (∫⁻ z, f a z ∂μ) + ∫⁻ z, ∑ b ∈ t, f b z ∂μ := lintegral_add_left ha _
      _ = (∫⁻ z, f a z ∂μ) + ∑ b ∈ t, ∫⁻ z, f b z ∂μ := by rw [ih ht]
      _ = ∑ b ∈ insert a t, ∫⁻ z, f b z ∂μ :=
            (Finset.sum_insert (f := fun b => ∫⁻ z, f b z ∂μ) hat).symm

/-- General-state / continuous-state integral detailed balance for a single dyadic level-`k`
soft-randomized WALNUTS proposal `z ↦ flip (Φ z)` with respect to any reference measure `μ`
(e.g., Lebesgue measure `volume` on `ℝ^{2d}`). -/
theorem softLevel_integral_detailed_balance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (H : α → ℝ) (flip Φ : α → α) (p : α → ℝ)
    (hHMeas : Measurable H) (hHeven : ∀ z, H (flip z) = H z)
    (hFlipMeas : Measurable flip) (hFlipMP : MeasurePreserving flip μ μ)
    (hΦMeas : Measurable Φ) (hΦMP : MeasurePreserving Φ μ μ)
    (hRev : ∀ z, flip (Φ (flip (Φ z))) = z)
    (hPMeas : Measurable p)
    (f g : α → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z, f z * g (flip (Φ z)) *
        ENNReal.ofReal (softLevelFlux H Φ p (fun x => p (flip (Φ x))) z) ∂μ =
      ∫⁻ w, f (flip (Φ w)) * g w *
        ENNReal.ofReal (softLevelFlux H Φ p (fun x => p (flip (Φ x))) w) ∂μ := by
  let ψ : α → α := flip ∘ Φ
  have hψMP : MeasurePreserving ψ μ μ := hFlipMP.comp hΦMP
  have hψMeas : Measurable ψ := hFlipMeas.comp hΦMeas
  have hψInvol : ∀ z, ψ (ψ z) = z := hRev
  let F : α → ENNReal := fun w =>
    f (ψ w) * g w * ENNReal.ofReal (softLevelFlux H Φ p (fun x => p (ψ x)) w)
  have hFMeas : Measurable F :=
    ((hf.comp hψMeas).mul hg).mul (softLevelFlux_measurable H flip Φ p hHMeas hFlipMeas hΦMeas hPMeas)
  have hcomp : ∫⁻ z, F (ψ z) ∂μ = ∫⁻ w, F w ∂μ := by
    rw [← lintegral_map hFMeas hψMeas, hψMP.map_eq]
  have hL : ∫⁻ z, f z * g (flip (Φ z)) *
        ENNReal.ofReal (softLevelFlux H Φ p (fun x => p (flip (Φ x))) z) ∂μ =
      ∫⁻ z, F (ψ z) ∂μ := by
    refine lintegral_congr fun z => ?_
    dsimp only [F, ψ, Function.comp_apply]
    rw [hRev z, softLevelFlux_sym H flip Φ p hHeven hRev z]
  exact hL.trans hcomp

/-- Combined capped level-sum Boltzmann-weighted detailed balance across all
`k ∈ {0, ..., kMax}` for the soft-randomized WALNUTS level selection law
`P(k | z) = softLevelProb kMax tol (err z) k`. -/
theorem softLevel_capped_sum_detailed_balance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (H : α → ℝ) (flip : α → α) (Φ : ℕ → α → α)
    (kMax : ℕ) (tol : ℝ) (err : α → ℕ → ℝ)
    (hHMeas : Measurable H) (hHeven : ∀ z, H (flip z) = H z)
    (hFlipMeas : Measurable flip) (hFlipMP : MeasurePreserving flip μ μ)
    (hΦMeas : ∀ k ≤ kMax, Measurable (Φ k))
    (hΦMP : ∀ k ≤ kMax, MeasurePreserving (Φ k) μ μ)
    (hRev : ∀ k ≤ kMax, ∀ z, flip (Φ k (flip (Φ k z))) = z)
    (hPMeas : ∀ k ≤ kMax, Measurable fun z => softLevelProb kMax tol (err z) k)
    (f g : α → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z, ∑ k ∈ Finset.range (kMax + 1),
        f z * g (flip (Φ k z)) *
          ENNReal.ofReal (softLevelFlux H (Φ k)
            (fun x => softLevelProb kMax tol (err x) k)
            (fun x => softLevelProb kMax tol (err (flip (Φ k x))) k) z) ∂μ =
      ∫⁻ w, ∑ k ∈ Finset.range (kMax + 1),
        f (flip (Φ k w)) * g w *
          ENNReal.ofReal (softLevelFlux H (Φ k)
            (fun x => softLevelProb kMax tol (err x) k)
            (fun x => softLevelProb kMax tol (err (flip (Φ k x))) k) w) ∂μ := by
  have hLMeas : ∀ k ∈ Finset.range (kMax + 1), Measurable fun z =>
      f z * g (flip (Φ k z)) *
        ENNReal.ofReal (softLevelFlux H (Φ k)
          (fun x => softLevelProb kMax tol (err x) k)
          (fun x => softLevelProb kMax tol (err (flip (Φ k x))) k) z) := by
    intro k hk
    have hkle : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hf.mul (hg.comp (hFlipMeas.comp (hΦMeas k hkle)))).mul
      (softLevelFlux_measurable H flip (Φ k) (fun z => softLevelProb kMax tol (err z) k)
        hHMeas hFlipMeas (hΦMeas k hkle) (hPMeas k hkle))
  have hRMeas : ∀ k ∈ Finset.range (kMax + 1), Measurable fun w =>
      f (flip (Φ k w)) * g w *
        ENNReal.ofReal (softLevelFlux H (Φ k)
          (fun x => softLevelProb kMax tol (err x) k)
          (fun x => softLevelProb kMax tol (err (flip (Φ k x))) k) w) := by
    intro k hk
    have hkle : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ((hf.comp (hFlipMeas.comp (hΦMeas k hkle))).mul hg).mul
      (softLevelFlux_measurable H flip (Φ k) (fun z => softLevelProb kMax tol (err z) k)
        hHMeas hFlipMeas (hΦMeas k hkle) (hPMeas k hkle))
  rw [lintegral_sum_finset μ _ _ hLMeas, lintegral_sum_finset μ _ _ hRMeas]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact softLevel_integral_detailed_balance μ H flip (Φ k)
    (fun z => softLevelProb kMax tol (err z) k)
    hHMeas hHeven hFlipMeas hFlipMP (hΦMeas k hkle) (hΦMP k hkle) (hRev k hkle)
    (hPMeas k hkle) f g hf hg

/-- Unconditional Boltzmann-measure invariance of the normalized capped soft-randomized WALNUTS
level kernel (including cap residual mass and rejection mass, requiring no assumed detailed balance). -/
theorem softLevel_capped_boltzmann_invariance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (H : α → ℝ) (flip : α → α) (Φ : ℕ → α → α)
    (kMax : ℕ) (tol : ℝ) (err : α → ℕ → ℝ)
    (hHMeas : Measurable H) (hHeven : ∀ z, H (flip z) = H z)
    (hFlipMeas : Measurable flip) (hFlipMP : MeasurePreserving flip μ μ)
    (hΦMeas : ∀ k ≤ kMax, Measurable (Φ k))
    (hΦMP : ∀ k ≤ kMax, MeasurePreserving (Φ k) μ μ)
    (hRev : ∀ k ≤ kMax, ∀ z, flip (Φ k (flip (Φ k z))) = z)
    (hPMeas : ∀ k ≤ kMax, Measurable fun z => softLevelProb kMax tol (err z) k)
    (g : α → ENNReal) (hg : Measurable g) :
    let π := μ.withDensity fun z => ENNReal.ofReal (Real.exp (-H z))
    let P := fun k z => softLevelProb kMax tol (err z) k
    let αK := fun k z => softAcceptProb H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z
    let pStay := fun z => 1 - ∑ k ∈ Finset.range (kMax + 1), P k z * αK k z
    ∫⁻ z, (ENNReal.ofReal (pStay z) * g z +
        ∑ k ∈ Finset.range (kMax + 1), ENNReal.ofReal (P k z * αK k z) * g (flip (Φ k z))) ∂π =
      ∫⁻ z, g z ∂π := by
  intro π P αK pStay
  have hDensMeas : Measurable fun z => ENNReal.ofReal (Real.exp (-H z)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hHMeas.neg)
  have hTermMeas : ∀ k ∈ Finset.range (kMax + 1),
      Measurable fun z => ENNReal.ofReal (P k z * αK k z) := by
    intro k hk
    have hkle : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hFlux := softLevelFlux_measurable H flip (Φ k) (P k)
      hHMeas hFlipMeas (hΦMeas k hkle) (hPMeas k hkle)
    have hEq : (fun z => ENNReal.ofReal (P k z * αK k z)) =
        fun z => ENNReal.ofReal (Real.exp (H z)) *
          ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z) := by
      funext z
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold softLevelFlux
      dsimp only [αK]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hEq]
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hHMeas)).mul hFlux
  have hStayMeas : Measurable fun z => ENNReal.ofReal (pStay z) := by
    have hsumMeas : Measurable fun z =>
        ∑ k ∈ Finset.range (kMax + 1), ENNReal.ofReal (P k z * αK k z) :=
      Finset.measurable_sum _ hTermMeas
    have hEq : (fun z => ENNReal.ofReal (pStay z)) =
        fun z => 1 - ∑ k ∈ Finset.range (kMax + 1), ENNReal.ofReal (P k z * αK k z) := by
      funext z
      have hnn : ∀ k ∈ Finset.range (kMax + 1), 0 ≤ P k z * αK k z := fun k _ =>
        mul_nonneg (softLevelProb_nonneg kMax tol (err z) k)
          (softAcceptProb_nonneg H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z)
      dsimp only [pStay]
      rw [ENNReal.ofReal_sub 1 (Finset.sum_nonneg hnn), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg hnn]
    rw [hEq]
    exact measurable_const.sub hsumMeas
  have hStayG : Measurable fun z => ENNReal.ofReal (pStay z) * g z := hStayMeas.mul hg
  have hAccTermG : ∀ k ∈ Finset.range (kMax + 1),
      Measurable fun z => ENNReal.ofReal (P k z * αK k z) * g (flip (Φ k z)) := fun k hk =>
    (hTermMeas k hk).mul
      (hg.comp (hFlipMeas.comp (hΦMeas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))
  have hSelfTermG : ∀ k ∈ Finset.range (kMax + 1),
      Measurable fun z => ENNReal.ofReal (P k z * αK k z) * g z := fun k hk =>
    (hTermMeas k hk).mul hg
  rw [lintegral_add_left hStayG, lintegral_sum_finset π _ _ hAccTermG]
  have hSwap : ∑ k ∈ Finset.range (kMax + 1),
        ∫⁻ z, ENNReal.ofReal (P k z * αK k z) * g (flip (Φ k z)) ∂π =
      ∑ k ∈ Finset.range (kMax + 1),
        ∫⁻ z, ENNReal.ofReal (P k z * αK k z) * g z ∂π := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hL : ∫⁻ z, ENNReal.ofReal (P k z * αK k z) * g (flip (Φ k z)) ∂π =
        ∫⁻ z, 1 * g (flip (Φ k z)) *
          ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z) ∂μ := by
      dsimp only [π]
      rw [lintegral_withDensity_eq_lintegral_mul μ hDensMeas (hAccTermG k hk)]
      refine lintegral_congr fun z => ?_
      have hmul : ENNReal.ofReal (Real.exp (-H z)) * ENNReal.ofReal (P k z * αK k z) =
          ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        unfold softLevelFlux
        dsimp only [αK]
        ring
      calc
        ENNReal.ofReal (Real.exp (-H z)) * (ENNReal.ofReal (P k z * αK k z) * g (flip (Φ k z)))
            = (ENNReal.ofReal (Real.exp (-H z)) * ENNReal.ofReal (P k z * αK k z)) *
                g (flip (Φ k z)) := by rw [mul_assoc]
        _ = ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z) *
              g (flip (Φ k z)) := by rw [hmul]
        _ = 1 * g (flip (Φ k z)) *
              ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z) := by
            rw [one_mul, mul_comm]
    have hR : ∫⁻ w, 1 * g w *
          ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) w) ∂μ =
        ∫⁻ w, ENNReal.ofReal (P k w * αK k w) * g w ∂π := by
      dsimp only [π]
      rw [lintegral_withDensity_eq_lintegral_mul μ hDensMeas (hSelfTermG k hk)]
      refine lintegral_congr fun w => ?_
      have hmul : ENNReal.ofReal (Real.exp (-H w)) * ENNReal.ofReal (P k w * αK k w) =
          ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) w) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        unfold softLevelFlux
        dsimp only [αK]
        ring
      calc
        1 * g w * ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) w)
            = ENNReal.ofReal (softLevelFlux H (Φ k) (P k) (fun x => P k (flip (Φ k x))) w) *
                g w := by rw [one_mul, mul_comm]
        _ = (ENNReal.ofReal (Real.exp (-H w)) * ENNReal.ofReal (P k w * αK k w)) * g w := by
            rw [hmul]
        _ = ENNReal.ofReal (Real.exp (-H w)) * (ENNReal.ofReal (P k w * αK k w) * g w) := by
            rw [mul_assoc]
    rw [hL, softLevel_integral_detailed_balance μ H flip (Φ k) (P k)
      hHMeas hHeven hFlipMeas hFlipMP (hΦMeas k hkle) (hΦMP k hkle) (hRev k hkle)
      (hPMeas k hkle) (fun _ => 1) g measurable_const hg, hR]
  rw [hSwap, ← lintegral_sum_finset π _ _ hSelfTermG, ← lintegral_add_left hStayG]
  refine lintegral_congr fun z => ?_
  rw [← Finset.sum_mul, ← add_mul]
  have hnn : ∀ k ∈ Finset.range (kMax + 1), 0 ≤ P k z * αK k z := fun k _ =>
    mul_nonneg (softLevelProb_nonneg kMax tol (err z) k)
      (softAcceptProb_nonneg H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z)
  have hle1 : ∑ k ∈ Finset.range (kMax + 1), P k z * αK k z ≤ 1 := by
    calc
      ∑ k ∈ Finset.range (kMax + 1), P k z * αK k z
          ≤ ∑ k ∈ Finset.range (kMax + 1), P k z * 1 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                (softAcceptProb_le_one H (Φ k) (P k) (fun x => P k (flip (Φ k x))) z)
                (softLevelProb_nonneg kMax tol (err z) k)
      _ = ∑ k ∈ Finset.range (kMax + 1), P k z := by simp
      _ = 1 := softLevelProb_sum_eq_one kMax tol (err z)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hle1) (Finset.sum_nonneg hnn),
    sub_add_cancel, ENNReal.ofReal_one, one_mul]

end SoftLevelFluxBalance

end Cascade.Kernels.AdaptiveWalnutsV06

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade-Next Performance Identities (10WH Win #27)

Formalizes the exact algebraic and analytic identities underlying the `cascade-next`
performance optimizations in `numenomics/crates/cascade-next`:

1. **Implicit Householder Trailing-Columns Action (`transport/conditional.rs`)**:
   - Unnormalized Householder reflector `H = I - (2 / ‖v‖²) v vᵀ` is symmetric,
     involutive (`H² = I`), and orthogonal (`Hᵀ H = I`).
   - Its trailing columns `B = H[:, 1:]` satisfy `Bᵀ B = I` and `Bᵀ H[:, 0] = 0`.
   - With the non-cancelling sign choice `v₀ = u₀ + s` (`s = ±1` matching `sign(u₀)`),
     `‖v‖² = 2 (1 + |u₀|) ≥ 2 > 0` and `H[:, 0] = -s · u`, so `Bᵀ u = 0`.
   - Both `B y` and `Bᵀ g` reduce to exact `O(d)` vector operations without
     materializing the `(d - 1) × d` basis matrix.

2. **Gram Distance Polarization & Log-Sum-Exp Tail Cutoff (`shell.rs::ShellFit::Cloud`)**:
   - `‖z - c‖² = ‖z‖² + ‖c‖² - 2 ⟨z, c⟩`.
   - Dropping terms with `tⱼ - M ≤ -τ` (`M = max_j t_j`, `τ > 0`) introduces a
     non-negative error bounded above by `n · exp(-τ)`.
   - With the adaptive threshold `τ(n) = τ₀ + log(max(1, n / N₀))`, the error is
     uniformly bounded by `N₀ · exp(-τ₀)` for every `n ≥ 1`.

3. **Fused KDK Leapfrog & Cached-Transpose Triangular Matvec (`hmc.rs`, `chart.rs`, `radial.rs`)**:
   - Consecutive half-kicks fuse identically (`kick(ε/2) ∘ kick(ε/2) = kick(ε)`),
     so a fused `k`-step leapfrog rollout is identical to `k` KDK steps and
     preserves exact time-reversibility.
   - For lower-triangular `L`, `(Lᵀ v)ⱼ` equals the contiguous row-major upper-triangular
     dot product `upperTriMatvec Lᵀ v j`, and `‖Lᵀ v‖² = upperTriMatvecNormSq Lᵀ v`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.CascadeNextIdentities

/-! ## 1. Implicit Householder Trailing-Columns Action (`Frame`) -/

/-- Unnormalized Householder reflection `H(v) = I - (2 / ‖v‖²) v vᵀ`. -/
def householderUnnorm {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / dotProduct v v) • Matrix.vecMulVec v v

/-- First column `H(v)[:, 0]` of the Householder reflection in `ℝ^{d+1}`. -/
def firstCol {d : ℕ} (v : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun i => householderUnnorm v i 0

/-- Trailing `d` columns `B = H(v)[:, 1:]` of the Householder reflection in `ℝ^{d+1}`. -/
def trailingCols {d : ℕ} (v : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  fun i j => householderUnnorm v i j.succ

/-- Zero-prepend embedding `(0, y) ∈ ℝ^{d+1}` of a fiber vector `y ∈ ℝ^d`. -/
def embedZero {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases 0 y

/-- Non-cancelling Householder vector `v = u + sign(u₀) e₀` for a unit axis `u`. -/
def householderVec {d : ℕ} (u : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun i => if i = 0 then u 0 + (if 0 ≤ u 0 then 1 else -1) else u i

/-- Every unnormalized Householder matrix is symmetric. -/
theorem householderUnnorm_symm {m : ℕ} (v : Fin m → ℝ) :
    (householderUnnorm v)ᵀ = householderUnnorm v := by
  unfold householderUnnorm
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

/-- Every unnormalized Householder reflection with nonzero `v` is an involution: `H² = I`. -/
theorem householderUnnorm_involutive {m : ℕ} (v : Fin m → ℝ) (hv : dotProduct v v ≠ 0) :
    householderUnnorm v * householderUnnorm v = 1 := by
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
      (dotProduct v v) • Matrix.vecMulVec v v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : Fin m, v i * v k * (v k * v j)
        = (∑ k : Fin m, v k * v k) * (v i * v j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = dotProduct v v * (v i * v j) := rfl
  unfold householderUnnorm
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcoef : 2 / dotProduct v v * (2 / dotProduct v v) * dotProduct v v =
      2 * (2 / dotProduct v v) := by
    field_simp [hv]
  rw [hcoef]
  ring

/-- Every unnormalized Householder reflection with nonzero `v` is orthogonal: `Hᵀ H = I`. -/
theorem householderUnnorm_orthogonal {m : ℕ} (v : Fin m → ℝ) (hv : dotProduct v v ≠ 0) :
    (householderUnnorm v)ᵀ * householderUnnorm v = 1 := by
  rw [householderUnnorm_symm]
  exact householderUnnorm_involutive v hv

/-- The trailing `d` columns `B = H[:, 1:]` are orthonormal: `Bᵀ B = I_d`. -/
theorem trailingCols_orthonormal {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : dotProduct v v ≠ 0) :
    (trailingCols v)ᵀ * trailingCols v = 1 := by
  have horth := householderUnnorm_orthogonal v hv
  ext j k
  have hjk := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M j.succ k.succ) horth
  simpa [Matrix.mul_apply, Matrix.one_apply, trailingCols] using hjk

/-- The trailing columns `B` are orthogonal to the first column `H[:, 0]`: `Bᵀ H[:, 0] = 0`. -/
theorem firstCol_orthog_trailingCols {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : dotProduct v v ≠ 0) :
    (trailingCols v)ᵀ *ᵥ firstCol v = 0 := by
  have horth := householderUnnorm_orthogonal v hv
  ext j
  have hj := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M j.succ 0) horth
  have hne : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hne,
    trailingCols, firstCol] using hj

/-- Non-cancellation norm identity: for unit `u`, `‖v‖² = 2 (1 + |u₀|)`. -/
theorem householderVec_norm_sq {d : ℕ} (u : Fin (d + 1) → ℝ) (hu : dotProduct u u = 1) :
    dotProduct (householderVec u) (householderVec u) = 2 * (1 + |u 0|) := by
  have hsplit : dotProduct (householderVec u) (householderVec u) =
      householderVec u 0 * householderVec u 0 +
      ∑ j : Fin d, householderVec u j.succ * householderVec u j.succ := by
    simp only [dotProduct, Fin.sum_univ_succ]
  have husplit : dotProduct u u = u 0 * u 0 + ∑ j : Fin d, u j.succ * u j.succ := by
    simp only [dotProduct, Fin.sum_univ_succ]
  have htail : ∑ j : Fin d, householderVec u j.succ * householderVec u j.succ =
      ∑ j : Fin d, u j.succ * u j.succ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [householderVec, Fin.succ_ne_zero]
  rw [hsplit, htail]
  have hsum_tail : ∑ j : Fin d, u j.succ * u j.succ = 1 - u 0 * u 0 := by
    linarith [hu, husplit]
  rw [hsum_tail]
  by_cases h0 : 0 ≤ u 0
  · simp only [householderVec, ↓reduceIte, h0, abs_of_nonneg h0]
    ring
  · have hlt : u 0 < 0 := not_le.mp h0
    simp only [householderVec, ↓reduceIte, h0, abs_of_neg hlt]
    ring

/-- The non-cancelling Householder vector always has squared norm at least `2` (never zero). -/
theorem householderVec_norm_sq_ge_two {d : ℕ} (u : Fin (d + 1) → ℝ) (hu : dotProduct u u = 1) :
    2 ≤ dotProduct (householderVec u) (householderVec u) := by
  rw [householderVec_norm_sq u hu]
  linarith [abs_nonneg (u 0)]

/-- The first column of `H(householderVec u)` equals `-s • u`, where `s = sign(u₀) ∈ {-1, 1}`. -/
theorem householderVec_firstCol {d : ℕ} (u : Fin (d + 1) → ℝ) (hu : dotProduct u u = 1) :
    firstCol (householderVec u) = (-(if 0 ≤ u 0 then (1 : ℝ) else -1)) • u := by
  set s : ℝ := if 0 ≤ u 0 then 1 else -1
  have hnorm : dotProduct (householderVec u) (householderVec u) = 2 * (1 + |u 0|) :=
    householderVec_norm_sq u hu
  have hpos : 0 < 1 + |u 0| := by linarith [abs_nonneg (u 0)]
  have hne : 1 + |u 0| ≠ 0 := hpos.ne'
  have hv0 : householderVec u 0 = u 0 + s := by simp [householderVec, s]
  have hs_mul : s * (1 + |u 0|) = u 0 + s := by
    by_cases h0 : 0 ≤ u 0
    · simp only [s, h0, ↓reduceIte, abs_of_nonneg h0]; ring
    · have hlt : u 0 < 0 := not_le.mp h0
      simp only [s, h0, ↓reduceIte, abs_of_neg hlt]; ring
  ext i
  simp only [firstCol, householderUnnorm, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.smul_apply]
  rw [hnorm, hv0]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, householderVec]
    change 1 - 2 / (2 * (1 + |u 0|)) * ((u 0 + s) * (u 0 + s)) = -s * u 0
    have hsq : (u 0 + s) * (u 0 + s) = (1 + |u 0|) * (1 + s * u 0) := by
      by_cases h0 : 0 ≤ u 0
      · simp only [s, h0, ↓reduceIte, abs_of_nonneg h0]; ring
      · have hlt : u 0 < 0 := not_le.mp h0
        simp only [s, h0, ↓reduceIte, abs_of_neg hlt]; ring
    rw [hsq]
    field_simp [hne]
    ring
  · simp only [hi, ↓reduceIte, householderVec]
    change 0 - 2 / (2 * (1 + |u 0|)) * (u i * (u 0 + s)) = -s * u i
    rw [← hs_mul]
    field_simp [hne]
    ring

/-- The trailing columns `B` of `H(householderVec u)` are orthogonal to the unit axis `u`. -/
theorem trailingCols_orthog_axis {d : ℕ} (u : Fin (d + 1) → ℝ) (hu : dotProduct u u = 1) :
    (trailingCols (householderVec u))ᵀ *ᵥ u = 0 := by
  have hv : dotProduct (householderVec u) (householderVec u) ≠ 0 := by
    linarith [householderVec_norm_sq_ge_two u hu]
  have hfc := firstCol_orthog_trailingCols (householderVec u) hv
  rw [householderVec_firstCol u hu, Matrix.mulVec_smul] at hfc
  set s : ℝ := if 0 ≤ u 0 then 1 else -1
  have hsnz : -s ≠ 0 := by
    by_cases h0 : 0 ≤ u 0 <;> simp [s, h0]
  exact (smul_eq_zero.mp hfc).resolve_left hsnz

/-- Exact `O(d)` forward action of `B = H(v)[:, 1:]` on a fiber vector `y ∈ ℝ^d`:
`B y = (0, y) - (2 / ‖v‖²) ⟨v[1:], y⟩ v`. -/
theorem trailingCols_mulVec_eq {d : ℕ} (v : Fin (d + 1) → ℝ) (y : Fin d → ℝ) :
    trailingCols v *ᵥ y =
      embedZero y - ((2 / dotProduct v v) * dotProduct (fun j => v j.succ) y) • v := by
  set α : ℝ := 2 / dotProduct v v
  ext i
  simp only [Matrix.mulVec, dotProduct, trailingCols, householderUnnorm,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
  change ∑ j : Fin d, ((if i = j.succ then (1 : ℝ) else 0) - α * (v i * v j.succ)) * y j =
    embedZero y i - (α * ∑ j : Fin d, v j.succ * y j) * v i
  have hsum :
      ∑ j : Fin d, ((if i = j.succ then (1 : ℝ) else 0) - α * (v i * v j.succ)) * y j =
      (∑ j : Fin d, (if i = j.succ then (1 : ℝ) else 0) * y j) -
      (α * ∑ j : Fin d, v j.succ * y j) * v i := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  congr 1
  cases i using Fin.cases with
  | zero =>
    simp [embedZero, (Fin.succ_ne_zero _).symm]
  | succ k =>
    simp only [embedZero, Fin.cases_succ, Fin.succ_inj]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/-- Exact `O(d)` transpose projection of `Bᵀ` on a vector `g ∈ ℝ^{d+1}`:
`(Bᵀ g)_j = g_{j+1} - (2 / ‖v‖²) v_{j+1} ⟨v, g⟩`. -/
theorem trailingCols_transpose_mulVec_eq {d : ℕ} (v g : Fin (d + 1) → ℝ) (j : Fin d) :
    ((trailingCols v)ᵀ *ᵥ g) j =
      g j.succ - (2 / dotProduct v v) * v j.succ * dotProduct v g := by
  set α : ℝ := 2 / dotProduct v v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, trailingCols, householderUnnorm,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  change ∑ i : Fin (d + 1), ((if i = j.succ then (1 : ℝ) else 0) - α * (v i * v j.succ)) * g i =
    g j.succ - α * v j.succ * ∑ i : Fin (d + 1), v i * g i
  have hsum :
      ∑ i : Fin (d + 1), ((if i = j.succ then (1 : ℝ) else 0) - α * (v i * v j.succ)) * g i =
      (∑ i : Fin (d + 1), (if i = j.succ then (1 : ℝ) else 0) * g i) -
      α * v j.succ * ∑ i : Fin (d + 1), v i * g i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  congr 1
  rw [Finset.sum_eq_single j.succ]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hj
    exact absurd (Finset.mem_univ j.succ) hj

/-- Exact `O(d)` frame point reconstruction `t • u + B y`. -/
theorem frame_point_eq {d : ℕ} (u v : Fin (d + 1) → ℝ) (t : ℝ) (y : Fin d → ℝ) :
    t • u + trailingCols v *ᵥ y =
      t • u + embedZero y - ((2 / dotProduct v v) * dotProduct (fun j => v j.succ) y) • v := by
  rw [trailingCols_mulVec_eq, add_sub_assoc]

/-! ## 2. Gram Distance Polarization & Log-Sum-Exp Tail Cutoff (`ShellFit::Cloud`) -/

/-- Exact polarization identity for squared Euclidean distance:
`‖z - c‖² = ‖z‖² + ‖c‖² - 2 ⟨z, c⟩`. -/
theorem polarization_sq_dist {d : ℕ} (z c : Fin d → ℝ) :
    ∑ i : Fin d, (z i - c i) ^ 2 = dotProduct z z + dotProduct c c - 2 * dotProduct z c := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The kept sum `∑_{j ∈ S} exp(t_j - M)` is at least `1` when `M` is attained and `τ > 0`. -/
theorem lse_kept_sum_ge_one {n : ℕ} (t : Fin n → ℝ) (M τ : ℝ)
    (hAtt : ∃ j₀ : Fin n, t j₀ = M) (hτ : 0 < τ) :
    let S := Finset.univ.filter fun j : Fin n => -τ < t j - M
    1 ≤ ∑ j ∈ S, Real.exp (t j - M) := by
  intro S
  rcases hAtt with ⟨j₀, hj₀⟩
  have hmem : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj₀, sub_self]
    linarith
  have hsingle : Real.exp (t j₀ - M) ≤ ∑ j ∈ S, Real.exp (t j - M) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hmem
  rw [hj₀, sub_self, Real.exp_zero] at hsingle
  exact hsingle

/-- Dropping terms with `t_j - M ≤ -τ` never overestimates the log-sum-exp. -/
theorem lse_tail_cutoff_nonneg {n : ℕ} (t : Fin n → ℝ) (M τ : ℝ)
    (hAtt : ∃ j₀ : Fin n, t j₀ = M) (hτ : 0 < τ) :
    let S := Finset.univ.filter fun j : Fin n => -τ < t j - M
    0 ≤ Real.log (∑ j : Fin n, Real.exp (t j - M)) -
        Real.log (∑ j ∈ S, Real.exp (t j - M)) := by
  intro S
  have hA : 1 ≤ ∑ j ∈ S, Real.exp (t j - M) := lse_kept_sum_ge_one t M τ hAtt hτ
  have hA_pos : 0 < ∑ j ∈ S, Real.exp (t j - M) := by linarith
  have hle : ∑ j ∈ S, Real.exp (t j - M) ≤ ∑ j : Fin n, Real.exp (t j - M) :=
    Finset.sum_le_univ_sum_of_nonneg fun j => (Real.exp_pos _).le
  have hlog := Real.log_le_log hA_pos hle
  linarith

/-- Exact upper bound on the log-sum-exp truncation error when dropping terms with
`t_j - M ≤ -τ`: `log(∑_j exp(t_j - M)) - log(∑_{j ∈ S} exp(t_j - M)) ≤ n · exp(-τ)`. -/
theorem lse_tail_cutoff_le {n : ℕ} (t : Fin n → ℝ) (M τ : ℝ)
    (hAtt : ∃ j₀ : Fin n, t j₀ = M) (hτ : 0 < τ) :
    let S := Finset.univ.filter fun j : Fin n => -τ < t j - M
    Real.log (∑ j : Fin n, Real.exp (t j - M)) -
        Real.log (∑ j ∈ S, Real.exp (t j - M)) ≤ (n : ℝ) * Real.exp (-τ) := by
  intro S
  set A : ℝ := ∑ j ∈ S, Real.exp (t j - M)
  set B : ℝ := ∑ j ∈ Sᶜ, Real.exp (t j - M)
  have hA_ge : 1 ≤ A := lse_kept_sum_ge_one t M τ hAtt hτ
  have hA_pos : 0 < A := by linarith
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hsplit : ∑ j : Fin n, Real.exp (t j - M) = A + B := by
    simpa [A, B] using (Finset.sum_add_sum_compl S (fun j : Fin n => Real.exp (t j - M))).symm
  have hAB_pos : 0 < A + B := by linarith
  have hlog_sub : Real.log (A + B) - Real.log A = Real.log (1 + B / A) := by
    have hdiv : (A + B) / A = 1 + B / A := by field_simp [hA_pos.ne']
    rw [← Real.log_div hAB_pos.ne' hA_pos.ne', hdiv]
  have hlog_le : Real.log (1 + B / A) ≤ B / A := by
    have hpos : 0 < 1 + B / A := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hdiv_le : B / A ≤ B := div_le_self hB_nonneg hA_ge
  have hB_le : B ≤ (n : ℝ) * Real.exp (-τ) := by
    have hterm : ∀ j ∈ Sᶜ, Real.exp (t j - M) ≤ Real.exp (-τ) := by
      intro j hj
      have hnot : ¬ (-τ < t j - M) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hj
      exact Real.exp_le_exp.mpr (not_lt.mp hnot)
    calc B = ∑ j ∈ Sᶜ, Real.exp (t j - M) := rfl
      _ ≤ ∑ _j ∈ Sᶜ, Real.exp (-τ) := Finset.sum_le_sum hterm
      _ = (Sᶜ.card : ℝ) * Real.exp (-τ) := by simp
      _ ≤ (n : ℝ) * Real.exp (-τ) := by
        have hcard : Sᶜ.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ Sᶜ
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.exp_pos _).le
  rw [hsplit, hlog_sub]
  linarith

/-- Adaptive threshold bound: for `τ = τ₀ + log(max(1, n / N₀))`, the truncation error
`n · exp(-τ)` is uniformly bounded by `N₀ · exp(-τ₀)` for every `n ≥ 1`. -/
theorem lse_adaptive_cutoff_bound (n N₀ : ℕ) (τ₀ : ℝ) (hn : 0 < n) (hN₀ : 0 < N₀) :
    let τ := τ₀ + Real.log (max 1 ((n : ℝ) / (N₀ : ℝ)))
    (n : ℝ) * Real.exp (-τ) ≤ (N₀ : ℝ) * Real.exp (-τ₀) := by
  intro τ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hm_pos : 0 < max (1 : ℝ) ((n : ℝ) / (N₀ : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio_le : (n : ℝ) / (N₀ : ℝ) ≤ max 1 ((n : ℝ) / (N₀ : ℝ)) := le_max_right _ _
  have hexp : Real.exp (-τ) = Real.exp (-τ₀) * (max 1 ((n : ℝ) / (N₀ : ℝ)))⁻¹ := by
    dsimp only [τ]
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hm_pos]
  rw [hexp]
  have hfrac : (n : ℝ) * (max 1 ((n : ℝ) / (N₀ : ℝ)))⁻¹ ≤ (N₀ : ℝ) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm_pos]
    have hmul := mul_le_mul_of_nonneg_left hratio_le hN₀_pos.le
    have hcancel : (N₀ : ℝ) * ((n : ℝ) / (N₀ : ℝ)) = (n : ℝ) := by field_simp [hN₀_pos.ne']
    linarith
  nlinarith [Real.exp_pos (-τ₀)]

/-! ## 3. Fused KDK Leapfrog & Cached-Transpose Triangular Matvec -/

/-- Momentum kick `p ↦ p + dt · Lᵀ g`. -/
def kickStep {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ)
    (p g : Fin d → ℝ) : Fin d → ℝ :=
  p + dt • (Lᵀ *ᵥ g)

/-- Position drift `x ↦ x + dt · L p`. -/
def driftStep {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ)
    (x p : Fin d → ℝ) : Fin d → ℝ :=
  x + dt • (L *ᵥ p)

/-- Single KDK leapfrog step `(x, p) ↦ (x₁, p₂)` with step size `ε`. -/
def kdkStep {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (L : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let p₁ := kickStep L (ε / 2) s.2 (grad s.1)
  let x₁ := driftStep L ε s.1 p₁
  let p₂ := kickStep L (ε / 2) p₁ (grad x₁)
  (x₁, p₂)

/-- Standard `k`-step KDK leapfrog rollout. -/
def kdkRollout {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (L : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | k + 1, s => kdkRollout grad L ε k (kdkStep grad L ε s)

/-- Interior fused loop: given `(x, p)` already half-kicked, run `k` full `(drift, full-kick)`
steps followed by a final `(drift, half-kick)`. -/
def fusedInner {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (L : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, x, p =>
      let x₁ := driftStep L ε x p
      (x₁, kickStep L (ε / 2) p (grad x₁))
  | k + 1, x, p =>
      let x₁ := driftStep L ε x p
      let p₁ := kickStep L ε p (grad x₁)
      fusedInner grad L ε k x₁ p₁

/-- Fused `k`-step KDK leapfrog rollout: 1 initial half-kick, `k - 1` full kicks, 1 final half-kick. -/
def fusedKdkRollout {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (L : Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | k + 1, s => fusedInner grad L ε k s.1 (kickStep L (ε / 2) s.2 (grad s.1))

/-- Momentum sign-flip involution `(x, p) ↦ (x, -p)`. -/
def momFlip {d : ℕ} (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, -s.2)

/-- Consecutive kicks at the same gradient add their step sizes identically. -/
theorem kickStep_add {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (dt₁ dt₂ : ℝ)
    (p g : Fin d → ℝ) :
    kickStep L dt₂ (kickStep L dt₁ p g) g = kickStep L (dt₁ + dt₂) p g := by
  ext i
  simp only [kickStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Two consecutive half-kicks fuse identically into a single full kick. -/
theorem half_kick_fuse {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (p g : Fin d → ℝ) :
    kickStep L (ε / 2) (kickStep L (ε / 2) p g) g = kickStep L ε p g := by
  rw [kickStep_add, add_halves]

/-- The fused `k`-step rollout produces the exact same state as `k` unfused KDK steps. -/
theorem fusedKdkRollout_eq_kdkRollout {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (L : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    ∀ k s, fusedKdkRollout grad L ε k s = kdkRollout grad L ε k s := by
  intro k
  cases k with
  | zero => intro s; rfl
  | succ m =>
    suffices h : ∀ m (x p : Fin d → ℝ),
        fusedInner grad L ε m x (kickStep L (ε / 2) p (grad x)) =
          kdkRollout grad L ε (m + 1) (x, p) by
      intro s
      exact h m s.1 s.2
    intro m
    induction m with
    | zero =>
      intro x p
      rfl
    | succ m ih =>
      intro x p
      simp only [fusedInner, kdkRollout, kdkStep]
      rw [← half_kick_fuse L ε (kickStep L (ε / 2) p (grad x)) (grad (driftStep L ε x (kickStep L (ε / 2) p (grad x))))]
      exact ih (driftStep L ε x (kickStep L (ε / 2) p (grad x)))
        (kickStep L (ε / 2) (kickStep L (ε / 2) p (grad x))
          (grad (driftStep L ε x (kickStep L (ε / 2) p (grad x)))))

/-- A single KDK leapfrog step is exactly time-reversible under momentum negation. -/
theorem kdkStep_reversible {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (L : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (kdkStep grad L ε (momFlip (kdkStep grad L ε s))) = s := by
  rcases s with ⟨x, p⟩
  simp only [momFlip, kdkStep, kickStep, driftStep]
  have hp1 : -(p + (ε / 2) • (Lᵀ *ᵥ grad x) +
      (ε / 2) • (Lᵀ *ᵥ grad (x + ε • (L *ᵥ (p + (ε / 2) • (Lᵀ *ᵥ grad x)))))) +
      (ε / 2) • (Lᵀ *ᵥ grad (x + ε • (L *ᵥ (p + (ε / 2) • (Lᵀ *ᵥ grad x))))) =
      -(p + (ε / 2) • (Lᵀ *ᵥ grad x)) := by
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hp1]
  have hx : x + ε • (L *ᵥ (p + (ε / 2) • (Lᵀ *ᵥ grad x))) +
      ε • (L *ᵥ (-(p + (ε / 2) • (Lᵀ *ᵥ grad x)))) = x := by
    rw [Matrix.mulVec_neg, smul_neg, add_neg_cancel_right]
  rw [hx]
  ext i
  · rfl
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Any `k`-step KDK rollout is exactly time-reversible under momentum negation. -/
theorem kdkRollout_reversible {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (L : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    ∀ k s, momFlip (kdkRollout grad L ε k (momFlip (kdkRollout grad L ε k s))) = s := by
  intro k
  induction k with
  | zero =>
    intro ⟨x, p⟩
    simp [kdkRollout, momFlip]
  | succ k ih =>
    have hshift : ∀ n t, kdkRollout grad L ε (n + 1) t = kdkStep grad L ε (kdkRollout grad L ε n t) := by
      intro n
      induction n with
      | zero => intro t; rfl
      | succ n ihn =>
        intro t
        simp only [kdkRollout]
        exact ihn (kdkStep grad L ε t)
    intro s
    have hflip : ∀ t : (Fin d → ℝ) × (Fin d → ℝ), momFlip (momFlip t) = t := by
      intro ⟨a, b⟩; simp [momFlip]
    have hinner : kdkRollout grad L ε k (momFlip (kdkRollout grad L ε k (kdkStep grad L ε s))) =
        momFlip (kdkStep grad L ε s) := by
      have h := congrArg momFlip (ih (kdkStep grad L ε s))
      simpa [hflip] using h
    rw [hshift k (momFlip (kdkRollout grad L ε (k + 1) s))]
    change momFlip (kdkStep grad L ε
      (kdkRollout grad L ε k (momFlip (kdkRollout grad L ε k (kdkStep grad L ε s))))) = s
    rw [hinner, kdkStep_reversible]

/-- Any `k`-step fused KDK leapfrog rollout is exactly time-reversible. -/
theorem fusedKdkRollout_reversible {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (L : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (k : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (fusedKdkRollout grad L ε k (momFlip (fusedKdkRollout grad L ε k s))) = s := by
  rw [fusedKdkRollout_eq_kdkRollout, fusedKdkRollout_eq_kdkRollout]
  exact kdkRollout_reversible grad L ε k s

/-- Contiguous upper-triangular matrix-vector product `∑_{i ≥ j} U_{j, i} v_i`. -/
def upperTriMatvec {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i), U j i * v i

/-- Squared Euclidean norm `‖upperTriMatvec U v‖²`. -/
def upperTriMatvecNormSq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (upperTriMatvec U v j) ^ 2

/-- For lower-triangular `L`, `(Lᵀ v)_j` equals `upperTriMatvec Lᵀ v j`. -/
theorem lower_transpose_mulVec_eq_upperTriMatvec {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hLower : ∀ i j : Fin d, i < j → L i j = 0) (v : Fin d → ℝ) (j : Fin d) :
    (Lᵀ *ᵥ v) j = upperTriMatvec Lᵀ v j := by
  simp only [Matrix.mulVec, dotProduct, upperTriMatvec]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i _ hi
  have hlt : i < j := by
    have hnot : ¬ j ≤ i := by simpa [Finset.mem_filter] using hi
    exact not_le.mp hnot
  simp [Matrix.transpose_apply, hLower i j hlt]

/-- For lower-triangular `L`, `‖Lᵀ v‖² = upperTriMatvecNormSq Lᵀ v`. -/
theorem lower_transpose_norm_sq_eq_upperTriMatvecNormSq {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hLower : ∀ i j : Fin d, i < j → L i j = 0) (v : Fin d → ℝ) :
    dotProduct (Lᵀ *ᵥ v) (Lᵀ *ᵥ v) = upperTriMatvecNormSq Lᵀ v := by
  simp only [dotProduct, upperTriMatvecNormSq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lower_transpose_mulVec_eq_upperTriMatvec L hLower v j, sq]

end Cascade.Transforms.CascadeNextIdentities

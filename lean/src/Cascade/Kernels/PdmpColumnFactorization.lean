import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PDMP Column Factorization, Incremental Affine Updates, Lazy BPS Sync & Stuck-Clock Invariance

Formal algebraic and probabilistic foundations for Cascade v0.8 PDMP runtime optimizations
in `numenomics-algo/src/cascade_pdmp.rs` and `numenomics-cert-pdmp/src/spdmp.rs`:

1. **Gaussian Cholesky Precision Column Factorization** (`SparsePrecisionCholeskyOracle` &
   `SparseCholeskyBarrierOracle`):
   - `trace_scatter_cholesky_eq_col_sum`: `tr(S (L Lᵀ)) = ∑_c L_{·,c}ᵀ S L_{·,c}`,
     and its lower-triangular restricted form `trace_scatter_cholesky_lowerTri`.
   - `cholesky_logDet_eq_two_sum_diag`: for lower-triangular `L` with positive diagonal,
     `log det(L Lᵀ) = 2 ∑_c log L_{c,c}`.
   - `cholesky_potential_col_decomp`: the Gaussian Cholesky negative log-density decomposes
     strictly as a sum over independent columns `c = 0..p-1`.
   - `cholesky_partial_deriv_exact` & `cholesky_partial_deriv_col_independent`: the partial
     derivative `∂U/∂L_{r,c}` depends solely on column `c`.

2. **Incremental `O(p)` Affine Trajectory Update Identities**:
   - `affine_trajectory_mulVec`: along `x(t + Δt) = x(t) + v Δt`,
     `S x(t + Δt) = S x(t) + (S v) Δt`.
   - `coord_vel_update_mulVec`: updating `v_r` by `Δv` shifts `(S v)_i` by `S_{i,r} Δv`.
   - `affine_rate_from_cached_mulVec`: exact affine reflection rate `a + b s` computed in
     `O(1)` from cached `(S x)_r` and `(S v)_r`.

3. **Lazy Single-Coordinate Sync Identity for Sticky BPS** (`run_sticky_bps`):
   - `lazy_bps_pos_sync_identity`: splitting linear motion across an intermediate event time
     `t_ev` equals a single lazy advance to `t_glob`.
   - `lazy_bps_first_moment_split` & `lazy_bps_second_moment_split`: exact piecewise-linear
     moment integral additivity for lazy vs. eager coordinate advancement.
   - `lazy_bps_single_coord_event_equiv`: syncing only the active coordinate `i` at `t_ev`
     before a global sync at `t_glob` yields the exact same state vector as eager global sync.
   - `bps_diag_quad_ray_bound_update`: exact `O(1)` incremental update of the global ray-rate
     bound `(a, b)` on a single-coordinate stick/unstick event.

4. **Memoryless Stuck-Clock Invariance**:
   - `exp_survival_memoryless`: memoryless exponential survival ratio for constant rate `r > 0`.
   - `constant_sticky_clock_independent_of_neighbors`: for a constant unstick rate `κ > 0`,
     the conditional remaining wait distribution is invariant to neighbor velocity flips.
   - `state_dependent_sticky_clock_not_invariant`: counterexample showing state-dependent
     `κ(x_{-i})` (such as `ImplicitIsingLatticeOracle` with `J ≠ 0`) requires rescheduling.
-/

noncomputable section

open Matrix Real
open scoped BigOperators

namespace Cascade.Kernels.PdmpColumnFactorization

/-! ## 1. Gaussian Cholesky Precision Column Factorization -/

/-- The `c`-th column of a matrix `L : Matrix (Fin p) (Fin p) ℝ`. -/
def colVec {p : ℕ} (L : Matrix (Fin p) (Fin p) ℝ) (c : Fin p) : Fin p → ℝ :=
  fun r => L r c

/-- `tr(S (L Lᵀ))` decomposes strictly as the sum of column quadratic forms
`∑ c, L_{·,c}ᵀ S L_{·,c}`. -/
theorem trace_scatter_cholesky_eq_col_sum {p : ℕ}
    (S L : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (S * (L * Lᵀ)) =
      ∑ c : Fin p, dotProduct (colVec L c) (S *ᵥ colVec L c) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, colVec]
  calc
    ∑ i : Fin p, ∑ j : Fin p, S i j * ∑ c : Fin p, L j c * L i c
      = ∑ i : Fin p, ∑ j : Fin p, ∑ c : Fin p, S i j * (L j c * L i c) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ i : Fin p, ∑ c : Fin p, ∑ j : Fin p, S i j * (L j c * L i c) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c : Fin p, ∑ i : Fin p, ∑ j : Fin p, S i j * (L j c * L i c) := Finset.sum_comm
    _ = ∑ c : Fin p, ∑ i : Fin p, L i c * ∑ j : Fin p, S i j * L j c := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- When `L` is lower-triangular (`L r c = 0` for `r < c`), each column quadratic form
`L_{·,c}ᵀ S L_{·,c}` sums only over indices `r, k ≥ c`. -/
theorem trace_scatter_cholesky_lowerTri {p : ℕ}
    (S L : Matrix (Fin p) (Fin p) ℝ)
    (hL_tri : ∀ r c : Fin p, r < c → L r c = 0) :
    Matrix.trace (S * (L * Lᵀ)) =
      ∑ c : Fin p,
        ∑ r ∈ Finset.univ.filter (fun r : Fin p => c ≤ r),
          ∑ k ∈ Finset.univ.filter (fun k : Fin p => c ≤ k),
            L r c * (S r k * L k c) := by
  rw [trace_scatter_cholesky_eq_col_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [dotProduct, Matrix.mulVec, colVec]
  have houter :
      (∑ r : Fin p, L r c * ∑ k : Fin p, S r k * L k c) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin p => c ≤ r),
          L r c * ∑ k : Fin p, S r k * L k c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hcr : c ≤ r
    · simp [hcr]
    · have hlt : r < c := lt_of_not_ge hcr
      simp [hcr, hL_tri r c hlt]
  rw [houter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hck : c ≤ k
  · simp [hck]
  · have hlt : k < c := lt_of_not_ge hck
    simp [hck, hL_tri k c hlt]

/-- For a lower-triangular Cholesky factor `L` with strictly positive diagonal entries,
`log det(L Lᵀ) = 2 ∑_c log L_{c,c}`. -/
theorem cholesky_logDet_eq_two_sum_diag {p : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ)
    (hL_tri : ∀ r c : Fin p, r < c → L r c = 0)
    (hL_pos : ∀ c : Fin p, 0 < L c c) :
    Real.log (L * Lᵀ).det = 2 * ∑ c : Fin p, Real.log (L c c) := by
  have hdetL : L.det = ∏ c : Fin p, L c c := Matrix.det_of_isLowerTriangular L hL_tri
  have hdet : (L * Lᵀ).det = (∏ c : Fin p, L c c) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdetL, sq]
  have hprod_ne : ∀ c ∈ (Finset.univ : Finset (Fin p)), L c c ≠ 0 := fun c _ => (hL_pos c).ne'
  rw [hdet, Real.log_pow, Real.log_prod hprod_ne]
  norm_num

/-- Per-column Gaussian Cholesky precision potential for column `c` (`u = L_{·,c}`). -/
def colPotential {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (nObs priorPrec : ℝ)
    (c : Fin p) (u : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct u (S *ᵥ u) +
    (1 / 2 : ℝ) * priorPrec * (∑ r : Fin p, (u r) ^ 2) -
    nObs * Real.log (u c)

/-- Full Gaussian Cholesky precision negative log-density:
`U(L) = (1/2) tr(S L Lᵀ) + (1/2) τ ‖L‖_F² - (N/2) log det(L Lᵀ)`. -/
def choleskyPotential {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (nObs priorPrec : ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (S * (L * Lᵀ)) +
    (1 / 2 : ℝ) * priorPrec * (∑ r : Fin p, ∑ c : Fin p, (L r c) ^ 2) -
    (nObs / 2 : ℝ) * Real.log (L * Lᵀ).det

/-- Exact column factorization of the Gaussian Cholesky precision potential:
`U(L) = ∑_c colPotential S nObs priorPrec c (colVec L c)`. -/
theorem cholesky_potential_col_decomp {p : ℕ}
    (S L : Matrix (Fin p) (Fin p) ℝ) (nObs priorPrec : ℝ)
    (hL_tri : ∀ r c : Fin p, r < c → L r c = 0)
    (hL_pos : ∀ c : Fin p, 0 < L c c) :
    choleskyPotential S nObs priorPrec L =
      ∑ c : Fin p, colPotential S nObs priorPrec c (colVec L c) := by
  unfold choleskyPotential colPotential
  rw [trace_scatter_cholesky_eq_col_sum S L, cholesky_logDet_eq_two_sum_diag L hL_tri hL_pos]
  have hfrob : (∑ r : Fin p, ∑ c : Fin p, (L r c) ^ 2) =
      ∑ c : Fin p, ∑ r : Fin p, (colVec L c r) ^ 2 := Finset.sum_comm
  rw [hfrob, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [colVec]
  ring

/-- Helper: entry-wise derivative of a single-entry matrix update. -/
private def updateEntry {p : ℕ} (L : Matrix (Fin p) (Fin p) ℝ) (r0 c0 : Fin p) (t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun r c => if r = r0 ∧ c = c0 then t else L r c

/-- Exact derivative of the column potential `colPotential S nObs priorPrec c` with respect to
entry `r` of column `u` when `S` is symmetric (`Sᵀ = S`). -/
theorem colPotential_hasDerivAt {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : Sᵀ = S)
    (nObs priorPrec : ℝ) (c r : Fin p) (u : Fin p → ℝ)
    (hpos : r = c → 0 < u c) :
    HasDerivAt (fun t : ℝ => colPotential S nObs priorPrec c (Function.update u r t))
      ((S *ᵥ u) r + priorPrec * u r - if r = c then nObs / u c else 0) (u r) := by
  have hquad :
      HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) * dotProduct (Function.update u r t)
          (S *ᵥ Function.update u r t))
        ((S *ᵥ u) r) (u r) := by
    have hupd : ∀ i : Fin p,
        HasDerivAt (fun t : ℝ => Function.update u r t i) (if i = r then 1 else 0) (u r) := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id (u i)
      · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
        exact hasDerivAt_const (u r) (u i)
    have hval : ∀ i : Fin p, Function.update u r (u r) i = u i := fun i => by
      rw [Function.update_eq_self]
    have hterm : ∀ i j : Fin p,
        HasDerivAt (fun t : ℝ => Function.update u r t i * (S i j * Function.update u r t j))
          ((if i = r then 1 else 0) * (S i j * u j) +
            u i * (S i j * (if j = r then 1 else 0))) (u r) := by
      intro i j
      have h1 := hupd i
      have h2 := (hupd j).const_mul (S i j)
      have hmul := h1.mul h2
      simp only [hval] at hmul
      exact hmul
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin p))) fun i _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin p))) fun j _ => hterm i j
    have hscaled := hsum.const_mul (1 / 2 : ℝ)
    have hfn_eq :
        (fun t : ℝ => (1 / 2 : ℝ) * dotProduct (Function.update u r t)
          (S *ᵥ Function.update u r t)) =
        (fun t : ℝ => (1 / 2 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
          Function.update u r t i * (S i j * Function.update u r t j)) := by
      funext t
      congr 1
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hfn_eq]
    refine hscaled.congr_deriv ?_
    have heval1 :
        (∑ i : Fin p, ∑ j : Fin p, (if i = r then (1 : ℝ) else 0) * (S i j * u j)) =
          (S *ᵥ u) r := by
      simp [Matrix.mulVec, dotProduct]
    have heval2 :
        (∑ i : Fin p, ∑ j : Fin p, u i * (S i j * (if j = r then (1 : ℝ) else 0))) =
          (S *ᵥ u) r := by
      have h1 : ∀ i : Fin p,
          (∑ j : Fin p, u i * (S i j * (if j = r then (1 : ℝ) else 0))) = u i * S i r := by
        intro i
        simp [mul_ite]
      simp_rw [h1]
      have hSsym : ∀ i : Fin p, S i r = S r i := fun i => by
        have := congr_fun (congr_fun hS r) i
        simpa [Matrix.transpose_apply] using this
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSsym i]
      ring
    have hsplit :
        (∑ i : Fin p, ∑ j : Fin p,
          ((if i = r then (1 : ℝ) else 0) * (S i j * u j) +
            u i * (S i j * (if j = r then (1 : ℝ) else 0)))) =
        (∑ i : Fin p, ∑ j : Fin p, (if i = r then (1 : ℝ) else 0) * (S i j * u j)) +
          (∑ i : Fin p, ∑ j : Fin p, u i * (S i j * (if j = r then (1 : ℝ) else 0))) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, heval1, heval2]
    ring
  have hprior :
      HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) * priorPrec * ∑ i : Fin p, (Function.update u r t i) ^ 2)
        (priorPrec * u r) (u r) := by
    have hsq : ∀ i : Fin p,
        HasDerivAt (fun t : ℝ => (Function.update u r t i) ^ 2)
          (if i = r then 2 * u r else 0) (u r) := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        simpa using (hasDerivAt_pow 2 (u i))
      · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
        exact hasDerivAt_const (u r) ((u i) ^ 2)
    have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin p))) fun i _ => hsq i).const_mul
      ((1 / 2 : ℝ) * priorPrec)
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hbar :
      HasDerivAt (fun t : ℝ => nObs * Real.log (Function.update u r t c))
        (if r = c then nObs / u c else 0) (u r) := by
    by_cases hrc : r = c
    · subst hrc
      simp only [Function.update_self, ↓reduceIte]
      have hlog := (Real.hasDerivAt_log (hpos rfl).ne').const_mul nObs
      refine hlog.congr_deriv ?_
      ring
    · have hne : c ≠ r := Ne.symm hrc
      simp only [Function.update_of_ne hne, hrc, ↓reduceIte]
      exact hasDerivAt_const (u r) (nObs * Real.log (u c))
  unfold colPotential
  exact (hquad.add hprior).sub hbar

/-- Exact column-wise partial derivative of the full Cholesky negative log-density `U(L)`
with respect to entry `(r, c)` (`c ≤ r`), showing it equals `(S L_{·,c})_r + τ L_{r,c} -
1_{r=c} N / L_{c,c}` and depends solely on column `c`. -/
theorem cholesky_partial_deriv_exact {p : ℕ}
    (S L : Matrix (Fin p) (Fin p) ℝ) (hS : Sᵀ = S)
    (nObs priorPrec : ℝ) (r c : Fin p) (hcr : c ≤ r)
    (hL_tri : ∀ i j : Fin p, i < j → L i j = 0)
    (hL_pos : ∀ j : Fin p, 0 < L j j) :
    HasDerivAt (fun t : ℝ => choleskyPotential S nObs priorPrec (updateEntry L r c t))
      ((S *ᵥ colVec L c) r + priorPrec * L r c - if r = c then nObs / L c c else 0)
      (L r c) := by
  have hdecomp_near :
      ∀ᶠ t in nhds (L r c),
        choleskyPotential S nObs priorPrec (updateEntry L r c t) =
          colPotential S nObs priorPrec c (Function.update (colVec L c) r t) +
            ∑ j ∈ Finset.univ.erase c, colPotential S nObs priorPrec j (colVec L j) := by
    have hopen : ∀ᶠ t in nhds (L r c), ∀ j : Fin p, 0 < updateEntry L r c t j j := by
      by_cases hrc : r = c
      · subst hrc
        have hpos_nhds : ∀ᶠ t in nhds (L r r), 0 < t := IsOpen.mem_nhds isOpen_Ioi (hL_pos r)
        refine hpos_nhds.mono fun t ht j => ?_
        unfold updateEntry
        by_cases hj : j = r
        · subst hj; simpa using ht
        · simp [hj, hL_pos j]
      · refine Filter.Eventually.of_forall fun t j => ?_
        unfold updateEntry
        have hne : ¬(j = r ∧ j = c) := fun ⟨h1, h2⟩ => hrc (h1.symm.trans h2)
        simp [hne, hL_pos j]
    refine hopen.mono fun t ht_pos => ?_
    have ht_tri : ∀ i j : Fin p, i < j → updateEntry L r c t i j = 0 := by
      intro i j hij
      unfold updateEntry
      have hne : ¬(i = r ∧ j = c) := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_ge hcr hij
      simp [hne, hL_tri i j hij]
    rw [cholesky_potential_col_decomp S (updateEntry L r c t) nObs priorPrec ht_tri ht_pos]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    congr 1
    · congr 1
      funext i
      unfold colVec updateEntry
      by_cases hir : i = r
      · subst hir; simp
      · simp [hir]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
      congr 1
      funext i
      unfold colVec updateEntry
      simp [hjc]
  have hcol := colPotential_hasDerivAt S hS nObs priorPrec c r (colVec L c)
    (fun hrc => by subst hrc; exact hL_pos r)
  have hsum := hcol.add (hasDerivAt_const (L r c)
    (∑ j ∈ Finset.univ.erase c, colPotential S nObs priorPrec j (colVec L j)))
  rw [add_zero] at hsum
  exact hsum.congr_of_eventuallyEq hdecomp_near

/-- Two lower-triangular matrices agreeing on column `c` have identical column-`c`
potentials and partial derivatives (zero cross-column coupling). -/
theorem cholesky_partial_deriv_col_independent {p : ℕ}
    (S L₁ L₂ : Matrix (Fin p) (Fin p) ℝ) (nObs priorPrec : ℝ) (r c : Fin p)
    (hcol : colVec L₁ c = colVec L₂ c) :
    colPotential S nObs priorPrec c (colVec L₁ c) =
      colPotential S nObs priorPrec c (colVec L₂ c) ∧
    ((S *ᵥ colVec L₁ c) r + priorPrec * L₁ r c - if r = c then nObs / L₁ c c else 0) =
      ((S *ᵥ colVec L₂ c) r + priorPrec * L₂ r c - if r = c then nObs / L₂ c c else 0) := by
  have hrc : L₁ r c = L₂ r c := congr_fun hcol r
  have hcc : L₁ c c = L₂ c c := congr_fun hcol c
  rw [hcol, hrc, hcc]
  exact ⟨rfl, rfl⟩

/-! ## 2. Incremental `O(p)` Affine Trajectory Update Identities -/

/-- Advancing linearly along `x(t + Δt) = x + Δt • v` updates `S *ᵥ x` in `O(p)` time
as `S *ᵥ (x + Δt • v) = S *ᵥ x + Δt • (S *ᵥ v)`. -/
theorem affine_trajectory_mulVec {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (x v : Fin p → ℝ) (Δt : ℝ) :
    S *ᵥ (x + Δt • v) = S *ᵥ x + Δt • (S *ᵥ v) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Pointwise form of `affine_trajectory_mulVec` matching the cached array update
`quad_x[i] += quad_v[i] * dt`. -/
theorem affine_trajectory_mulVec_entry {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (x v : Fin p → ℝ) (Δt : ℝ) (i : Fin p) :
    (S *ᵥ (fun k => x k + v k * Δt)) i = (S *ᵥ x) i + (S *ᵥ v) i * Δt := by
  have h := congr_fun (affine_trajectory_mulVec S x v Δt) i
  have hfun : (fun k => x k + v k * Δt) = x + Δt • v := by
    funext k
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun, h]
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Updating a single velocity entry `v[r]` by `Δv` updates `S *ᵥ v` in `O(p)` time
via a single column addition `(S *ᵥ v') i = (S *ᵥ v) i + S i r * Δv`. -/
theorem coord_vel_update_mulVec {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (r : Fin p) (Δv : ℝ) (i : Fin p) :
    (S *ᵥ Function.update v r (v r + Δv)) i = (S *ᵥ v) i + S i r * Δv := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∀ k : Fin p,
      S i k * Function.update v r (v r + Δv) k =
        S i k * v k + (if k = r then S i r * Δv else 0) := by
    intro k
    by_cases hk : k = r
    · subst hk; simp; ring
    · simp [hk]
  simp_rw [hsplit]
  simp [Finset.sum_add_distrib]

/-- Exact affine rate along a ray `x(s) = x + s • v` for the quadratic + Gaussian-prior part
of coordinate `r`, expressed directly in `O(1)` from cached `quad_x = (S *ᵥ x) r` and
`quad_v = (S *ᵥ v) r`. -/
theorem affine_rate_from_cached_mulVec {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (x v priorMean : Fin p → ℝ)
    (priorPrec s : ℝ) (r : Fin p) :
    v r * ((S *ᵥ (fun k => x k + v k * s)) r +
        priorPrec * ((x r + v r * s) - priorMean r)) =
      (v r * ((S *ᵥ x) r + priorPrec * (x r - priorMean r))) +
        s * (v r * ((S *ᵥ v) r + priorPrec * v r)) := by
  rw [affine_trajectory_mulVec_entry S x v s r]
  ring

/-! ## 3. Lazy Single-Coordinate Sync Identity for Sticky BPS -/

/-- Exact position identity: advancing an untouched coordinate eagerly in two steps
`t0 → t_ev → t_glob` gives the exact same position as a single lazy jump `t0 → t_glob`. -/
theorem lazy_bps_pos_sync_identity (x0 v t0 t_ev t_glob : ℝ) :
    (x0 + v * (t_ev - t0)) + v * (t_glob - t_ev) = x0 + v * (t_glob - t0) := by
  ring

/-- Exact first-moment integral identity: trapezoidal path integration over `[t0, t_ev]`
plus `[t_ev, t_glob]` equals the single lazy trapezoidal integral over `[t0, t_glob]`. -/
theorem lazy_bps_first_moment_split (x0 v t0 t_ev t_glob : ℝ) :
    let x_ev := x0 + v * (t_ev - t0)
    let x_glob := x0 + v * (t_glob - t0)
    (t_ev - t0) * ((1 / 2 : ℝ) * (x0 + x_ev)) +
        (t_glob - t_ev) * ((1 / 2 : ℝ) * (x_ev + x_glob)) =
      (t_glob - t0) * ((1 / 2 : ℝ) * (x0 + x_glob)) := by
  dsimp only
  ring

/-- Exact second-moment integral identity: Simpson/cubic path integration over `[t0, t_ev]`
plus `[t_ev, t_glob]` equals the single lazy integral over `[t0, t_glob]`. -/
theorem lazy_bps_second_moment_split (x0 v t0 t_ev t_glob : ℝ) :
    let x_ev := x0 + v * (t_ev - t0)
    let x_glob := x0 + v * (t_glob - t0)
    ((t_ev - t0) / 3 : ℝ) * (x0 * x0 + x0 * x_ev + x_ev * x_ev) +
        ((t_glob - t_ev) / 3 : ℝ) * (x_ev * x_ev + x_ev * x_glob + x_glob * x_glob) =
      ((t_glob - t0) / 3 : ℝ) * (x0 * x0 + x0 * x_glob + x_glob * x_glob) := by
  dsimp only
  ring

/-- Single-coordinate Sticky BPS event equivalence: updating only coordinate `i` at `t_ev`
(sticking to `(0, 0)` or unsticking to `(0, v_new)`) and deferring all other coordinates
`j ≠ i` until the next global sync at `t_glob` yields the exact same position vector
at `t_glob` as advancing all `d` coordinates eagerly at `t_ev` and again at `t_glob`. -/
theorem lazy_bps_single_coord_event_equiv {d : ℕ}
    (x v : Fin d → ℝ) (i : Fin d) (v_new t0 t_ev t_glob : ℝ) :
    let x_eager_ev := fun j : Fin d => if j = i then 0 else x j + v j * (t_ev - t0)
    let v_after := Function.update v i v_new
    let x_eager_glob := fun j : Fin d => x_eager_ev j + v_after j * (t_glob - t_ev)
    let x_lazy_ev := Function.update x i 0
    let last_t_ev := Function.update (fun _ : Fin d => t0) i t_ev
    let x_lazy_glob := fun j : Fin d => x_lazy_ev j + v_after j * (t_glob - last_t_ev j)
    x_lazy_glob = x_eager_glob := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]
    ring

/-- Incremental `O(1)` ray-rate bound update for a separable quadratic BPS target
`U(x) = (1/2) ∑_k τ_k (x_k - μ_k)²` when coordinate `i` changes `(x_i, v_i) → (x_i', v_i')`
at elapsed time `dt = t_ev - t_ref`: shifting the cached affine rate `a(dt) = a + b * dt`
and replacing coordinate `i`'s contribution equals the exact recomputed full-vector sum. -/
theorem bps_diag_quad_ray_bound_update {d : ℕ}
    (tau mu x v : Fin d → ℝ) (i : Fin d) (x_i_new v_i_new dt : ℝ) :
    let a0 := ∑ k : Fin d, tau k * (x k - mu k) * v k
    let b0 := ∑ k : Fin d, tau k * v k * v k
    let x_ev := fun k : Fin d => x k + v k * dt
    let x' := Function.update x_ev i x_i_new
    let v' := Function.update v i v_i_new
    let a_new :=
      (a0 + b0 * dt) - tau i * (x_ev i - mu i) * v i + tau i * (x_i_new - mu i) * v_i_new
    let b_new := b0 - tau i * v i * v i + tau i * v_i_new * v_i_new
    a_new = (∑ k : Fin d, tau k * (x' k - mu k) * v' k) ∧
      b_new = (∑ k : Fin d, tau k * v' k * v' k) := by
  dsimp only
  have hshift :
      (∑ k : Fin d, tau k * (x k - mu k) * v k) +
          (∑ k : Fin d, tau k * v k * v k) * dt =
        ∑ k : Fin d, tau k * (x k + v k * dt - mu k) * v k := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  constructor
  · rw [hshift]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun k => tau k * (Function.update (fun k => x k + v k * dt) i x_i_new k - mu k) * Function.update v i v_i_new k) _ (Finset.mem_univ i)]
    have hrest :
        (∑ k ∈ Finset.univ.erase i, tau k * (x k + v k * dt - mu k) * v k) =
          ∑ k ∈ Finset.univ.erase i,
            tau k * (Function.update (fun k => x k + v k * dt) i x_i_new k - mu k) *
              Function.update v i v_i_new k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    simp only [Function.update_self]
    rw [hrest]
    ring
  · rw [← Finset.add_sum_erase (f := fun k => tau k * v k * v k) _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun k => tau k * Function.update v i v_i_new k * Function.update v i v_i_new k) _ (Finset.mem_univ i)]
    have hrest :
        (∑ k ∈ Finset.univ.erase i, tau k * v k * v k) =
          ∑ k ∈ Finset.univ.erase i,
            tau k * Function.update v i v_i_new k * Function.update v i v_i_new k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    simp only [Function.update_self]
    rw [hrest]
    ring

/-! ## 4. Memoryless Stuck-Clock Invariance -/

/-- Exponential survival function `S(r, t) = exp(-r * t)` for rate `r > 0`. -/
def expSurvival (r t : ℝ) : ℝ :=
  Real.exp (-(r * t))

/-- Memoryless property of the exponential unsticking clock:
`P(T > t + u | T > t) = exp(-r(t + u)) / exp(-r t) = exp(-r u)`. -/
theorem exp_survival_memoryless (r t u : ℝ) :
    expSurvival r (t + u) / expSurvival r t = expSurvival r u := by
  unfold expSurvival
  rw [← Real.exp_sub]
  congr 1
  ring

/-- For a constant sticky rate `κ(x) = κ₀` (independent of neighbor coordinates),
the conditional remaining unsticking survival probability of a stuck coordinate `i`
after a neighbor flips at `t_ev` is identical to drawing a fresh exponential waiting time
at `t_ev`, regardless of the neighbor state `x_after`. -/
theorem constant_sticky_clock_independent_of_neighbors {S : Type*}
    (kappa : S → ℝ) (hconst : ∀ s₁ s₂ : S, kappa s₁ = kappa s₂)
    (velScale t_ev u : ℝ) (s_before s_after : S) :
    expSurvival (velScale * kappa s_before) (t_ev + u) /
        expSurvival (velScale * kappa s_before) t_ev =
      expSurvival (velScale * kappa s_after) u := by
  rw [exp_survival_memoryless, hconst s_before s_after]

/-- Counterexample: when the sticky rate `κ` genuinely depends on neighbor state
(`κ(s_before) ≠ κ(s_after)` with `velScale > 0`, as in `ImplicitIsingLatticeOracle`
with `ising_j ≠ 0`), skipping rescheduling changes the unsticking survival law at
every positive lead time `u > 0`. -/
theorem state_dependent_sticky_clock_not_invariant {S : Type*}
    (kappa : S → ℝ) (velScale t_ev u : ℝ) (s_before s_after : S)
    (hs : 0 < velScale) (hu : 0 < u) (hne : kappa s_before ≠ kappa s_after) :
    expSurvival (velScale * kappa s_before) (t_ev + u) /
        expSurvival (velScale * kappa s_before) t_ev ≠
      expSurvival (velScale * kappa s_after) u := by
  rw [exp_survival_memoryless]
  unfold expSurvival
  intro heq
  have harg : -(velScale * kappa s_before * u) = -(velScale * kappa s_after * u) :=
    Real.exp_injective heq
  have hmul : velScale * kappa s_before * u = velScale * kappa s_after * u := by linarith
  have hku : velScale * kappa s_before = velScale * kappa s_after :=
    mul_right_cancel₀ hu.ne' hmul
  exact hne (mul_left_cancel₀ hs.ne' hku)

end Cascade.Kernels.PdmpColumnFactorization

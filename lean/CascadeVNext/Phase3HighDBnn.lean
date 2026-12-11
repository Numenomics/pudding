import CascadeVNext.Phase3HighDBnnSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cascade vNext Phase 3 — High-D BNN Optimization Proofs

Proves H1–H4 from `Phase3HighDBnnSpec.lean`:
- `dense_cov_dof_underdetermined`
- `centered_funnel_sufficient_stats`
- `low_rank_diag_spd`
- `high_d_sym_t2_mixture_invariance`
-/

noncomputable section

open scoped BigOperators

namespace CascadeVNext
namespace Phase3HighDBnn

/-- H1: Degrees-of-freedom rank-deficiency bound for dense `d x d` covariance estimation. -/
theorem dense_cov_dof_underdetermined :
    CascadeVNext.Phase3HighDBnnSpec.DenseCovDofUnderdeterminedProp := by
  intro d N hd
  refine ⟨fun h => ?_, fun hN => ?_⟩
  · omega
  · have h_mul : 2 * N + 2 ≤ d * (d + 1) := by nlinarith
    omega

/-- H2: Exact algebraic equivalence of centered-column sufficient-statistic funnel regression. -/
theorem centered_funnel_sufficient_stats :
    CascadeVNext.Phase3HighDBnnSpec.CenteredFunnelSufficientStatsProp := by
  intro N c_j c_s y beta y0 y_bar hcs
  refine ⟨fun hbeta => ?_, ?_⟩
  · have hexp :
        (∑ k : Fin N, (c_j k - beta * c_s k) ^ 2) =
          (∑ k : Fin N, c_j k ^ 2) - 2 * beta * (∑ k : Fin N, c_s k * c_j k) +
            beta ^ 2 * (∑ k : Fin N, c_s k ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ k : Fin N, 2 * c_j k * (beta * c_s k)) =
          2 * beta * ∑ k : Fin N, c_s k * c_j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have h2 : (∑ k : Fin N, (beta * c_s k) ^ 2) = beta ^ 2 * ∑ k : Fin N, c_s k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1, h2]
    rw [hexp, hbeta]
    ring
  · have hstep :
        (∑ k : Fin N, c_s k * ((y k - y0) - (y_bar - y0))) =
          (∑ k : Fin N, c_s k * y k) - y_bar * (∑ k : Fin N, c_s k) := by
      have h_eq : ∀ k : Fin N, c_s k * ((y k - y0) - (y_bar - y0)) =
          c_s k * y k - y_bar * c_s k := fun k => by ring
      simp_rw [h_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hstep, hcs, mul_zero, sub_zero]

/-- H3: Strict positive-definiteness of `LowRankDiagMetric` quadratic form. -/
theorem low_rank_diag_spd :
    CascadeVNext.Phase3HighDBnnSpec.LowRankDiagSpdProp := by
  intro d r diag u lam p hdiag hlam hu_norm hu_orth ⟨i0, hi0⟩
  dsimp only
  set v : Fin d → ℝ := fun i => Real.sqrt (diag i) * p i
  set c : Fin r → ℝ := fun m => ∑ i : Fin d, u m i * v i
  set v_perp : Fin d → ℝ := fun i => v i - ∑ m : Fin r, c m * u m i
  have hv_norm_pos : 0 < ∑ i : Fin d, v i ^ 2 := by
    have hi0_sq : 0 < v i0 ^ 2 := by
      have hs : 0 < Real.sqrt (diag i0) := Real.sqrt_pos.mpr (hdiag i0)
      have hvi0 : v i0 ≠ 0 := mul_ne_zero (ne_of_gt hs) hi0
      exact sq_pos_of_ne_zero hvi0
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i0, Finset.mem_univ i0, hi0_sq⟩
  -- Orthogonal decomposition: `∑ i, v i ^ 2 = ∑ m, c m ^ 2 + ∑ i, v_perp i ^ 2`.
  have hv_perp_orth : ∀ m : Fin r, (∑ i : Fin d, u m i * v_perp i) = 0 := by
    intro m
    have h_expand : ∀ i : Fin d, u m i * v_perp i =
        u m i * v i - ∑ m' : Fin r, c m' * (u m i * u m' i) := by
      intro i
      simp only [v_perp, mul_sub, Finset.mul_sum]
      refine congrArg (u m i * v i - ·) (Finset.sum_congr rfl fun m' _ => by ring)
    simp_rw [h_expand, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have h_inner : (∑ m' : Fin r, ∑ i : Fin d, c m' * (u m i * u m' i)) = c m := by
      have h_term : ∀ m' : Fin r, (∑ i : Fin d, c m' * (u m i * u m' i)) =
          if m' = m then c m else 0 := by
        intro m'
        rw [← Finset.mul_sum]
        split_ifs with hm
        · subst hm
          have hsq : (∑ i : Fin d, u m' i * u m' i) = 1 := by
            simpa [sq] using hu_norm m'
          rw [hsq, mul_one]
        · rw [hu_orth m m' (Ne.symm hm), mul_zero]
      simp [h_term]
    rw [h_inner]
    exact sub_self (c m)
  have h_pyth : (∑ i : Fin d, v i ^ 2) =
      (∑ m : Fin r, c m ^ 2) + ∑ i : Fin d, v_perp i ^ 2 := by
    have hv_eq : ∀ i : Fin d, v i = (∑ m : Fin r, c m * u m i) + v_perp i := fun i => by
      simp only [v_perp]; ring
    have h_cross : (∑ i : Fin d, (∑ m : Fin r, c m * u m i) * v_perp i) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h_eq : (∑ i : Fin d, c m * u m i * v_perp i) = c m * ∑ i : Fin d, u m i * v_perp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h_eq, hv_perp_orth m, mul_zero]
    have h_proj_sq : (∑ i : Fin d, (∑ m : Fin r, c m * u m i) ^ 2) = ∑ m : Fin r, c m ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      have h_term : ∀ m' : Fin r, (∑ i : Fin d, c m * u m i * (c m' * u m' i)) =
          if m' = m then c m ^ 2 else 0 := by
        intro m'
        have h_fac : (∑ i : Fin d, c m * u m i * (c m' * u m' i)) =
            (c m * c m') * ∑ i : Fin d, u m i * u m' i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h_fac]
        split_ifs with hm
        · subst hm
          have hsq : (∑ i : Fin d, u m' i * u m' i) = 1 := by
            simpa [sq] using hu_norm m'
          rw [hsq]; ring
        · rw [hu_orth m m' (Ne.symm hm), mul_zero]
      simp [h_term, sq]
    have h_sum_sq : (∑ i : Fin d, v i ^ 2) =
        (∑ i : Fin d, (∑ m : Fin r, c m * u m i) ^ 2) +
          2 * (∑ i : Fin d, (∑ m : Fin r, c m * u m i) * v_perp i) +
          ∑ i : Fin d, v_perp i ^ 2 := by
      have h_pt : ∀ i : Fin d, v i ^ 2 =
          (∑ m : Fin r, c m * u m i) ^ 2 +
            2 * ((∑ m : Fin r, c m * u m i) * v_perp i) + v_perp i ^ 2 := fun i => by
        rw [hv_eq i]; ring
      simp_rw [h_pt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_sum_sq, h_cross, h_proj_sq, mul_zero, add_zero]
  -- Rewrite quadratic form as `∑ i, v_perp i ^ 2 + ∑ m, lam m * c m ^ 2`.
  have h_quad : (∑ i : Fin d, v i ^ 2) + ∑ m : Fin r, (lam m - 1) * c m ^ 2 =
      (∑ i : Fin d, v_perp i ^ 2) + ∑ m : Fin r, lam m * c m ^ 2 := by
    rw [h_pyth]
    have h_m : (∑ m : Fin r, c m ^ 2) + ∑ m : Fin r, (lam m - 1) * c m ^ 2 =
        ∑ m : Fin r, lam m * c m ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith
  rw [h_quad]
  have hv_perp_nn : 0 ≤ ∑ i : Fin d, v_perp i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (v_perp i)
  have hlam_nn : 0 ≤ ∑ m : Fin r, lam m * c m ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (le_of_lt (hlam m)) (sq_nonneg (c m))
  by_cases hvp : 0 < ∑ i : Fin d, v_perp i ^ 2
  · linarith
  · have hvp0 : ∑ i : Fin d, v_perp i ^ 2 = 0 := le_antisymm (not_lt.mp hvp) hv_perp_nn
    have hc_pos : 0 < ∑ m : Fin r, c m ^ 2 := by linarith
    have hc_ne : ∃ m : Fin r, c m ^ 2 > 0 := by
      by_contra h_none
      push Not at h_none
      have hc0 : ∑ m : Fin r, c m ^ 2 ≤ 0 := Finset.sum_nonpos fun m _ => h_none m
      linarith
    rcases hc_ne with ⟨m0, hm0⟩
    have hm0_pos : 0 < lam m0 * c m0 ^ 2 := mul_pos (hlam m0) hm0
    have hlam_pos : 0 < ∑ m : Fin r, lam m * c m ^ 2 :=
      Finset.sum_pos' (fun m _ => mul_nonneg (le_of_lt (hlam m)) (sq_nonneg (c m)))
        ⟨m0, Finset.mem_univ m0, hm0_pos⟩
    linarith

/-- H4: Exact `pi`-invariance of a convex mixture of `B` `pi`-invariant kernels. -/
theorem high_d_sym_t2_mixture_invariance :
    CascadeVNext.Phase3HighDBnnSpec.HighDSymT2MixtureInvarianceProp := by
  intro α B w K π hw hlin hinv f
  rw [hlin (fun b x => K b f x)]
  simp_rw [hinv, ← Finset.sum_mul, hw, one_mul]

end Phase3HighDBnn

export Phase3HighDBnn
  (dense_cov_dof_underdetermined centered_funnel_sufficient_stats
   low_rank_diag_spd high_d_sym_t2_mixture_invariance)

end CascadeVNext

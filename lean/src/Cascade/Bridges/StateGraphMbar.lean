import Cascade.Specs.EnginePhase2Spec
/-!
# Cascade vNext, `StateGraph`: MBAR self-consistency and its convex dual

Proofs of the `mbar_*` targets of `CascadeVNext.Phase2Spec` (§3), for the Rust `mbar` of
`numenomics-vnext/src/state_graph.rs`:

* the weights and (with `Σ N_j = N`) the dual objective are invariant under a gauge shift;
* the derivative of the dual objective in `f_k` is `N_k (1 - Σ_n W_nk)`;
* self-consistency is equivalent to global optimality of the dual objective (Jensen for
  `exp` in one direction, Fermat's rule in the other);
* the fixed-point form `Z_k = Σ_n q_k(x_n) / D_n`;
* unsampled-state recovery `f_i += ln Σ_n W_ni` solves that state's equation and leaves all
  other weights alone;
* a two-state self-consistent witness.

Write `D_n = Σ_j N_j exp(u_jn - f_j)` (`Mbar.denom`); it is positive as soon as the counts
are nonnegative and one of them is positive.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Mbar

variable {S Smp : Type*} [Fintype S]

lemma denom_pos {cnt : S → ℝ} (u : S → Smp → ℝ) (f : S → ℝ) (n : Smp)
    (h0 : ∀ j, 0 ≤ cnt j) (hp : ∃ j, 0 < cnt j) : 0 < denom cnt u f n := by
  obtain ⟨j, hj⟩ := hp
  unfold denom
  exact lt_of_lt_of_le (mul_pos hj (Real.exp_pos _))
    (Finset.single_le_sum (fun i _ => mul_nonneg (h0 i) (Real.exp_pos _).le)
      (Finset.mem_univ j))

lemma denom_shift (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (c : ℝ) (n : Smp) :
    denom cnt u (fun j => f j + c) n = Real.exp (-c) * denom cnt u f n := by
  unfold denom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show u j n - (f j + c) = -c + (u j n - f j) by ring, Real.exp_add]
  ring

lemma sum_cnt_weight (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (n : Smp)
    (hD : denom cnt u f n ≠ 0) : ∑ j, cnt j * weight cnt u f j n = 1 := by
  unfold weight
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div]
  exact div_self hD

section update

variable [DecidableEq S]

lemma denom_update (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (k : S) (t : ℝ) (n : Smp) :
    denom cnt u (Function.update f k t) n
      = cnt k * Real.exp (u k n - t)
        + ∑ j ∈ Finset.univ.erase k, cnt j * Real.exp (u j n - f j) := by
  unfold denom
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma lin_update (cnt : S → ℝ) (f : S → ℝ) (k : S) (t : ℝ) :
    ∑ j, cnt j * Function.update f k t j
      = cnt k * t + ∑ j ∈ Finset.univ.erase k, cnt j * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma denom_split (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (k : S) (n : Smp) :
    cnt k * Real.exp (u k n - f k)
        + ∑ j ∈ Finset.univ.erase k, cnt j * Real.exp (u j n - f j)
      = denom cnt u f n :=
  Finset.add_sum_erase _ (fun j => cnt j * Real.exp (u j n - f j)) (Finset.mem_univ k)

/-- With `N_i = 0`, `D_n` does not depend on `f_i`. -/
lemma denom_update_unsampled (cnt : S → ℝ) (u : S → Smp → ℝ) (f : S → ℝ) (i : S)
    (hi : cnt i = 0) (t : ℝ) (n : Smp) :
    denom cnt u (Function.update f i t) n = denom cnt u f n := by
  unfold denom
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [hi, zero_mul, zero_mul]
  · rw [Function.update_of_ne hj]

end update

/-- Jensen for `exp` with the weights `p_j = N_j W_jn`:
`log D'_n - log D_n ≥ -Σ_j p_j (f'_j - f_j)`. -/
lemma log_denom_ge {cnt : S → ℝ} (u : S → Smp → ℝ) (f f' : S → ℝ) (n : Smp)
    (h0 : ∀ j, 0 ≤ cnt j) (hp : ∃ j, 0 < cnt j) :
    -(∑ j, cnt j * weight cnt u f j n * (f' j - f j))
      ≤ Real.log (denom cnt u f' n) - Real.log (denom cnt u f n) := by
  have hD := denom_pos u f n h0 hp
  have hD' := denom_pos u f' n h0 hp
  have hw : ∀ j ∈ Finset.univ, 0 ≤ cnt j * weight cnt u f j n := fun j _ =>
    mul_nonneg (h0 j) (div_nonneg (Real.exp_pos _).le hD.le)
  have hJ := convexOn_exp.map_sum_le hw (sum_cnt_weight cnt u f n hD.ne')
    (fun j _ => Set.mem_univ (-(f' j - f j)))
  simp only [smul_eq_mul] at hJ
  have hratio : ∑ j, cnt j * weight cnt u f j n * Real.exp (-(f' j - f j))
      = denom cnt u f' n / denom cnt u f n := by
    conv_rhs => rw [show denom cnt u f' n = ∑ j, cnt j * Real.exp (u j n - f' j) from rfl]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold weight
    rw [show u j n - f' j = (u j n - f j) + -(f' j - f j) by ring, Real.exp_add]
    ring
  have hl := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, hratio, Real.log_div hD'.ne' hD.ne'] at hl
  simp only [mul_neg, Finset.sum_neg_distrib] at hl
  exact hl

end Mbar

theorem mbar_weight_shift_invariant : Spec2.mbar_weight_shift_invariant := by
  unfold Spec2.mbar_weight_shift_invariant
  intro S Smp _ _ cnt u f c k n
  unfold Mbar.weight
  rw [Mbar.denom_shift, show u k n - (f k + c) = -c + (u k n - f k) by ring, Real.exp_add,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem mbar_objective_shift_invariant : Spec2.mbar_objective_shift_invariant := by
  unfold Spec2.mbar_objective_shift_invariant
  intro S Smp _ _ cnt u f c h0 hp hsum
  unfold Mbar.objective
  have hlog : ∀ n, Real.log (Mbar.denom cnt u (fun j => f j + c) n)
      = -c + Real.log (Mbar.denom cnt u f n) := fun n => by
    rw [Mbar.denom_shift, Real.log_mul (Real.exp_pos _).ne' (Mbar.denom_pos u f n h0 hp).ne',
      Real.log_exp]
  have hlin : ∑ j, cnt j * (f j + c) = ∑ j, cnt j * f j + (Fintype.card Smp : ℝ) * c := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, Finset.sum_congr rfl fun n _ => hlog n, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem mbar_objective_hasDerivAt : Spec2.mbar_objective_hasDerivAt := by
  unfold Spec2.mbar_objective_hasDerivAt
  intro S Smp _ _ _ cnt u f k h0 hp
  have hd : ∀ n, HasDerivAt
      (fun t => Real.log (cnt k * Real.exp (u k n - t)
        + ∑ j ∈ Finset.univ.erase k, cnt j * Real.exp (u j n - f j)))
      (cnt k * (Real.exp (u k n - f k) * -1) / Mbar.denom cnt u f n) (f k) := fun n => by
    have h1 := ((((hasDerivAt_id' (f k)).const_sub (u k n)).exp).const_mul (cnt k)).add_const
      (∑ j ∈ Finset.univ.erase k, cnt j * Real.exp (u j n - f j))
    have h2 := h1.log (by rw [Mbar.denom_split]; exact (Mbar.denom_pos u f n h0 hp).ne')
    rw [Mbar.denom_split] at h2
    exact h2
  have hs := HasDerivAt.sum (u := Finset.univ) (fun n _ => hd n)
  have hl := ((hasDerivAt_id' (f k)).const_mul (cnt k)).add_const
    (∑ j ∈ Finset.univ.erase k, cnt j * f j)
  convert hs.add hl using 1
  · funext t
    unfold Mbar.objective
    rw [Mbar.lin_update]
    simp only [Mbar.denom_update, Pi.add_apply, Finset.sum_apply]
  · unfold Mbar.weight
    rw [mul_sub, Finset.mul_sum, mul_one, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring

theorem mbar_selfconsistent_minimizes : Spec2.mbar_selfconsistent_minimizes := by
  unfold Spec2.mbar_selfconsistent_minimizes
  intro S Smp _ _ cnt u f h0 hp hsc f'
  have hswap : ∑ n, ∑ j, cnt j * Mbar.weight cnt u f j n * (f' j - f j)
      = ∑ j, cnt j * (f' j - f j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (h0 j).lt_or_eq with hj | hj
    · calc ∑ n, cnt j * Mbar.weight cnt u f j n * (f' j - f j)
            = cnt j * (f' j - f j) * ∑ n, Mbar.weight cnt u f j n := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
        _ = cnt j * (f' j - f j) := by rw [hsc j hj, mul_one]
    · simp [← hj]
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) =>
    Mbar.log_denom_ge u f f' n h0 hp
  rw [Finset.sum_neg_distrib, hswap, Finset.sum_sub_distrib] at hsum
  have hlin : ∑ j, cnt j * f' j - ∑ j, cnt j * f j = ∑ j, cnt j * (f' j - f j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold Mbar.objective
  linarith

theorem mbar_minimizer_selfconsistent : Spec2.mbar_minimizer_selfconsistent := by
  unfold Spec2.mbar_minimizer_selfconsistent
  intro S Smp _ _ cnt u f h0 hp hmin k hk
  classical
  have hloc : IsLocalMin (fun t => Mbar.objective cnt u (Function.update f k t)) (f k) :=
    Filter.Eventually.of_forall fun t => by
      simp only [Function.update_eq_self]
      exact hmin _
  have hz := hloc.hasDerivAt_eq_zero (mbar_objective_hasDerivAt cnt u f k h0 hp)
  have := (mul_eq_zero.mp hz).resolve_left hk.ne'
  linarith

theorem mbar_fixed_point_form : Spec2.mbar_fixed_point_form := by
  unfold Spec2.mbar_fixed_point_form
  intro S Smp _ _ cnt u f k
  have h : ∑ n, Mbar.weight cnt u f k n
      = (Real.exp (f k))⁻¹ * ∑ n, Real.exp (u k n) / Mbar.denom cnt u f n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Mbar.weight
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    ring
  rw [h]
  exact inv_mul_eq_one₀ (Real.exp_pos _).ne'

theorem mbar_unsampled_recovery : Spec2.mbar_unsampled_recovery := by
  unfold Spec2.mbar_unsampled_recovery
  intro S Smp _ _ _ cnt u f i hi hpos
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ n', Mbar.weight cnt u f i n' := ⟨_, rfl⟩
  rw [← hs] at hpos ⊢
  refine ⟨?_, fun k hk n => ?_⟩
  · have hW : ∀ n, Mbar.weight cnt u (Function.update f i (f i + Real.log s)) i n
        = s⁻¹ * Mbar.weight cnt u f i n := fun n => by
      unfold Mbar.weight
      rw [Mbar.denom_update_unsampled cnt u f i hi, Function.update_self,
        show u i n - (f i + Real.log s) = (u i n - f i) + -Real.log s by ring, Real.exp_add,
        Real.exp_neg, Real.exp_log hpos]
      ring
    rw [Finset.sum_congr rfl fun n _ => hW n, ← Finset.mul_sum, ← hs,
      inv_mul_cancel₀ hpos.ne']
  · unfold Mbar.weight
    rw [Mbar.denom_update_unsampled cnt u f i hi, Function.update_of_ne hk]

theorem mbar_selfconsistent_witness : Spec2.mbar_selfconsistent_witness := by
  unfold Spec2.mbar_selfconsistent_witness
  refine ⟨fun _ => 1, ![![0, 1], ![1, 0]], 0, fun _ => one_pos, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro k _
    have hpos : (0 : ℝ) < 1 + Real.exp 1 := by positivity
    fin_cases k <;>
      simp [Mbar.weight, Mbar.denom, Fin.sum_univ_two] <;>
      field_simp <;> ring
end CascadeVNext

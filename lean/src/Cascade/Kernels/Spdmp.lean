import Cascade.Specs.EnginePhase1Spec

/-!
# `AutoHorizon-SPDMP` (`numenomics-cert-pdmp/src/spdmp.rs`)

Proves the frozen `CascadeVNext.Spec` statements for the event engine: the exact
analytic log-barrier hazard inversion (trajectories never reach the wall), the Ising
inclusion-mask face-flux balance of the sticky release rate, the exact affine Zig-Zag
rate of the lattice slab, and the Lubachevsky conservative lookahead bound.
-/

noncomputable section

namespace CascadeVNext.Spdmp

open CascadeVNext Real MeasureTheory
open scoped BigOperators

/-! ## Analytic log-barrier -/

theorem barrier_rate_is_energy_slope : Spec.barrier_rate_is_energy_slope := by
  intro x v n s hpos
  have h1 : HasDerivAt (fun s' : ℝ => x + s' * v) v s := by
    simpa using ((hasDerivAt_id s).mul_const v).const_add x
  have h2 : HasDerivAt (fun s' : ℝ => -(n * Real.log (x + s' * v))) (-(n * (v / (x + s * v)))) s :=
    ((h1.log hpos.ne').const_mul n).neg
  have hval : barrierRate x v n s = -(n * (v / (x + s * v))) := by
    unfold barrierRate
    ring
  rw [hval]
  exact h2

/-- Before the pole the ray stays strictly inside the domain. -/
private lemma ray_pos {x v t s : ℝ} (hv : v < 0) (ht : t < x / (-v)) (hs : s ≤ t) :
    0 < x + s * v := by
  have hnv : 0 < -v := neg_pos.mpr hv
  have h1 : t * (-v) < x := (lt_div_iff₀ hnv).mp ht
  have h2 : s * (-v) ≤ t * (-v) := mul_le_mul_of_nonneg_right hs hnv.le
  nlinarith

private lemma div_neg_mul_self {x v : ℝ} (hv : v ≠ 0) : x / (-v) * v = -x := by
  rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hv)]
  ring

/-- The integrated hazard up to any time before the pole. -/
private lemma hazard_integral {x v n t : ℝ} (hx : 0 < x) (hv : v < 0) (ht0 : 0 ≤ t)
    (ht : t < x / (-v)) :
    (∫ s in (0 : ℝ)..t, barrierRate x v n s) = -(n * Real.log ((x + t * v) / x)) := by
  have hpos : ∀ s ∈ Set.uIcc (0 : ℝ) t, 0 < x + s * v := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    exact ray_pos hv ht hs.2
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s' : ℝ => -(n * Real.log (x + s' * v))) (barrierRate x v n s) s :=
    fun s hs => barrier_rate_is_energy_slope x v n s (hpos s hs)
  have hcont : ContinuousOn (fun s : ℝ => barrierRate x v n s) (Set.uIcc (0 : ℝ) t) := by
    intro s hs
    have hne : x + s * v ≠ 0 := (hpos s hs).ne'
    have h1 : ContinuousAt (fun s' : ℝ => x + s' * v) s := by fun_prop
    have h2 : ContinuousAt (fun s' : ℝ => n * (-v) / (x + s' * v)) s :=
      continuousAt_const.div h1 hne
    exact h2.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_div (ray_pos hv ht le_rfl).ne' hx.ne']
  simp only [zero_mul, add_zero]
  ring

private lemma barrierTime_facts {x v n E : ℝ} (hx : 0 < x) (hv : v < 0) (hn : 0 < n)
    (hE : 0 < E) :
    0 < barrierTime x v n E ∧ barrierTime x v n E < x / (-v)
      ∧ x + barrierTime x v n E * v = x * Real.exp (-E / n) := by
  have hnv : 0 < -v := neg_pos.mpr hv
  have hexp_lt : Real.exp (-E / n) < 1 := by
    have h := Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hE) hn)
    rwa [Real.exp_zero] at h
  have hexp_pos : 0 < Real.exp (-E / n) := Real.exp_pos _
  have hq : 0 < x / (-v) := div_pos hx hnv
  refine ⟨?_, ?_, ?_⟩
  · unfold barrierTime
    exact mul_pos hq (by linarith)
  · unfold barrierTime
    nlinarith
  · unfold barrierTime
    rw [show x + x / (-v) * (1 - Real.exp (-E / n)) * v
        = x + x / (-v) * v * (1 - Real.exp (-E / n)) by ring, div_neg_mul_self hv.ne]
    ring

theorem barrier_time_solves : Spec.barrier_time_solves := by
  intro x v n E hx hv hn hE
  obtain ⟨h0, h1, h2⟩ := barrierTime_facts hx hv hn hE
  refine ⟨h0, h1, ?_, h2⟩
  rw [hazard_integral hx hv h0.le h1, h2, mul_div_cancel_left₀ _ hx.ne', Real.log_exp]
  field_simp

theorem barrier_time_unique : Spec.barrier_time_unique := by
  intro x v n E t hx hv hn hE ht0 ht
  refine ⟨hazard_integral hx hv ht0 ht, fun h => ?_⟩
  rw [hazard_integral hx hv ht0 ht] at h
  have hpos : 0 < x + t * v := ray_pos hv ht le_rfl
  have hlog : Real.log ((x + t * v) / x) = -E / n := by
    field_simp
    linarith
  have hratio : (x + t * v) / x = Real.exp (-E / n) := by
    rw [← hlog, Real.exp_log (div_pos hpos hx)]
  have hval : x + t * v = x * Real.exp (-E / n) := by
    rw [← hratio]
    field_simp
  unfold barrierTime
  refine mul_right_cancel₀ hv.ne ?_
  rw [show x / (-v) * (1 - Real.exp (-E / n)) * v
      = x / (-v) * v * (1 - Real.exp (-E / n)) by ring, div_neg_mul_self hv.ne]
  linarith

theorem barrier_never_hits : Spec.barrier_never_hits := by
  intro x v n E s hx hv hn hE _ hs
  obtain ⟨-, h1, -⟩ := barrierTime_facts hx hv hn hE
  exact ray_pos hv h1 hs

/-! ## Ising inclusion-mask sticky release -/

section Ising

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private lemma activeNbrs_eq_sum (S : Finset V) (i : V) :
    activeNbrs G S i = ∑ b ∈ S, if G.Adj i b then 1 else 0 := by
  unfold activeNbrs
  rw [Finset.card_filter]

omit [Fintype V] [DecidableEq V] in
private lemma adjPairs_eq_sum (S : Finset V) :
    adjPairs G S = ∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then 1 else 0 := by
  unfold adjPairs
  rw [Finset.card_filter, Finset.sum_product]

omit [Fintype V] in
/-- Activating `i` adds one ordered pair in each direction per active neighbour. -/
private lemma adjPairs_insert (S : Finset V) (i : V) (hi : i ∉ S) :
    adjPairs G (insert i S) = adjPairs G S + 2 * activeNbrs G S i := by
  have hsymm : (∑ a ∈ S, if G.Adj a i then 1 else 0) = ∑ b ∈ S, if G.Adj i b then 1 else 0 :=
    Finset.sum_congr rfl fun a _ => by simp only [G.adj_comm a i]
  rw [adjPairs_eq_sum, adjPairs_eq_sum, activeNbrs_eq_sum, Finset.sum_insert hi,
    Finset.sum_insert hi]
  simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
  have hinner : ∀ a ∈ S, (∑ b ∈ insert i S, if G.Adj a b then 1 else 0)
      = (if G.Adj a i then 1 else 0) + ∑ b ∈ S, if G.Adj a b then 1 else 0 :=
    fun a _ => Finset.sum_insert hi
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hsymm]
  ring

theorem ising_face_flux_balance : Spec.ising_face_flux_balance := by
  intro V _ _ G _ kappa0 s h J U S i x hs hi
  have hexp : Real.exp (maskLogWeight h J G (insert i S))
      = Real.exp (h + J * (activeNbrs G S i : ℝ)) * Real.exp (maskLogWeight h J G S) := by
    rw [← Real.exp_add]
    congr 1
    unfold maskLogWeight
    rw [Finset.card_insert_of_notMem hi, adjPairs_insert G S i hi]
    push_cast
    ring
  have hks : s * (kappa0 / s) = kappa0 := mul_div_cancel₀ _ hs.ne'
  unfold faceDensity stickyRate
  rw [hexp, Finset.card_insert_of_notMem hi, pow_succ]
  linear_combination
    ((kappa0 / s) ^ S.card * Real.exp (h + J * (activeNbrs G S i : ℝ))
      * Real.exp (maskLogWeight h J G S) * Real.exp (-(U x))) * hks

theorem ising_release_rate : Spec.ising_release_rate := by
  intro V _ _ G _ kappa0 s h J U S i x hs hk hi
  have hne : faceDensity kappa0 s h J G U S x ≠ 0 := by
    unfold faceDensity
    have : 0 < kappa0 / s := div_pos hk hs
    positivity
  rw [eq_div_iff hne]
  exact (ising_face_flux_balance G kappa0 s h J U S i x hs hi).symm

/-- The same balance in the engine's convention (`compute_next_event`, `spdmp.rs:615-616`):
`sticky_rate_lazy` returns `κ_i(x_S)` and a frozen coordinate is released at rate
`s_i · κ_i(x_S)`. The stationary face weight is then `κ_0^{|S|} e^{h|S| + J #edges(S)}`,
independent of the speed. This is `ising_face_flux_balance` at `kappa0 := s · κ_0`. -/
theorem ising_face_flux_balance_engine (kappa0 s h J : ℝ) (U : (V → ℝ) → ℝ) (S : Finset V)
    (i : V) (x : V → ℝ) (hs : 0 < s) (hi : i ∉ S) :
    s * (kappa0 ^ (insert i S).card * Real.exp (maskLogWeight h J G (insert i S))
          * Real.exp (-(U x)))
      = (s * stickyRate kappa0 h J G S i)
          * (kappa0 ^ S.card * Real.exp (maskLogWeight h J G S) * Real.exp (-(U x))) := by
  have key := ising_face_flux_balance G (s * kappa0) s h J U S i x hs hi
  have hk : s * kappa0 / s = kappa0 := mul_div_cancel_left₀ kappa0 hs.ne'
  have hr : stickyRate (s * kappa0) h J G S i = s * stickyRate kappa0 h J G S i := by
    unfold stickyRate
    ring
  unfold faceDensity at key
  rw [hk, hr] at key
  exact key

private lemma sum_delta (i : V) (F : V → ℝ) :
    (∑ a, (if a = i then (1 : ℝ) else 0) * F a) = F i := by
  simp [ite_mul]

theorem ising_slab_partial : Spec.ising_slab_partial := by
  intro V _ _ G _ tau beta mu x i
  -- derivative of one updated coordinate
  have hupd : ∀ a : V,
      HasDerivAt (fun t : ℝ => Function.update x i t a) (if a = i then (1 : ℝ) else 0) (x i) := by
    intro a
    by_cases ha : a = i
    · rw [ha]
      simp only [Function.update_self, ↓reduceIte]
      exact hasDerivAt_id' (x i)
    · simp only [Function.update_of_ne ha, ha, ↓reduceIte]
      exact hasDerivAt_const (x i) (x a)
  have hval : ∀ a : V, Function.update x i (x i) a = x a := fun a => by
    rw [Function.update_eq_self]
  have hsq : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' (x i) →
      HasDerivAt (fun t => f t ^ 2) (2 * f (x i) * f') (x i) := by
    intro f f' hf
    exact (hf.fun_pow 2).congr_deriv (by norm_num)
  have hvert : ∀ a : V,
      HasDerivAt (fun t : ℝ => (Function.update x i t a - mu a) ^ 2)
        (2 * (x a - mu a) * (if a = i then (1 : ℝ) else 0)) (x i) := by
    intro a
    have := hsq _ _ ((hupd a).sub_const (mu a))
    simp only [hval] at this
    exact this
  have hpair : ∀ a b : V,
      HasDerivAt
        (fun t : ℝ =>
          if G.Adj a b then (Function.update x i t a - Function.update x i t b) ^ 2 else 0)
        (if G.Adj a b then
          2 * (x a - x b) * ((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0))
        else 0) (x i) := by
    intro a b
    by_cases hab : G.Adj a b
    · simp only [hab, ↓reduceIte]
      refine (hsq (fun t => Function.update x i t a - Function.update x i t b) _
        ((hupd a).sub (hupd b))).congr_deriv ?_
      simp only [hval]
    · simp only [hab, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hsum1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hvert a
  have hsum2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hpair a b
  have htotal := (hsum1.const_mul (0.5 * tau)).add (hsum2.const_mul (0.25 * beta))
  unfold slabEnergy
  refine htotal.congr_deriv ?_
  -- evaluate the two derivative sums
  have e1 : (∑ a, 2 * (x a - mu a) * (if a = i then (1 : ℝ) else 0)) = 2 * (x i - mu i) := by
    have := sum_delta i fun a => 2 * (x a - mu a)
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by ring
  have key : ∀ a b : V,
      (if G.Adj a b then
          2 * (x a - x b) * ((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0))
        else 0)
        = (if a = i then (1 : ℝ) else 0) * (if G.Adj a b then 2 * (x a - x b) else 0)
          - (if b = i then (1 : ℝ) else 0) * (if G.Adj a b then 2 * (x a - x b) else 0) := by
    intro a b
    by_cases hab : G.Adj a b <;> simp only [hab, ↓reduceIte] <;> ring
  have e2 : (∑ a, ∑ b,
      if G.Adj a b then
        2 * (x a - x b) * ((if a = i then (1 : ℝ) else 0) - (if b = i then (1 : ℝ) else 0))
      else 0) = 4 * ∑ m, if G.Adj i m then x i - x m else 0 := by
    simp_rw [key, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_delta i fun a => ∑ b, if G.Adj a b then 2 * (x a - x b) else 0, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [sum_delta i fun b => ∑ a, if G.Adj a b then 2 * (x a - x b) else 0]
    have hflip : (∑ a, if G.Adj a i then 2 * (x a - x i) else 0)
        = -∑ m, if G.Adj i m then 2 * (x i - x m) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [G.adj_comm a i]
      split_ifs <;> ring
    have hdouble : (∑ m, if G.Adj i m then 2 * (x i - x m) else 0)
        = 2 * ∑ m, if G.Adj i m then x i - x m else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hflip, hdouble]
    ring
  rw [e1, e2]
  unfold slabGrad
  ring

theorem ising_ray_rate_affine : Spec.ising_ray_rate_affine := by
  intro V _ _ G _ tau beta mu x v i s
  have hdeg : ∀ c : ℝ, (∑ m, if G.Adj i m then c else 0)
      = ((Finset.univ.filter (G.Adj i)).card : ℝ) * c := by
    intro c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsplit : (∑ m, if G.Adj i m then x i + s * v i - (x m + s * v m) else 0)
      = (∑ m, if G.Adj i m then x i + s * v i else 0) - (∑ m, if G.Adj i m then x m else 0)
        - s * ∑ m, if G.Adj i m then v m else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  unfold slabGrad slabRateA slabRateB
  rw [hsplit, hdeg]
  ring

end Ising

/-! ## Lubachevsky conservative lookahead -/

theorem lookahead_bound : Spec.lookahead_bound := by
  intro x v t Δ c hΔ hcont hderiv hbound s hs
  have hmain : |x s - x t| ≤ c * (s - t) := by
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := x) (f' := v) (C := c)
      hcont hderiv (fun y hy => by simpa [Real.norm_eq_abs] using hbound y hy) s hs
    simpa [Real.norm_eq_abs] using this
  refine ⟨hmain, hmain.trans ?_⟩
  rcases hΔ.eq_or_lt with h0 | hpos
  · have hst : s = t := by
      have h1 := hs.1
      have h2 := hs.2
      rw [← h0, add_zero] at h2
      exact le_antisymm h2 h1
    rw [hst, ← h0]
    simp
  · have hc : 0 ≤ c := (abs_nonneg _).trans (hbound t ⟨le_rfl, by linarith⟩)
    exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hc

theorem lookahead_unit_speed : Spec.lookahead_unit_speed := by
  intro x v t Δ hΔ hcont hderiv hbound s hs
  have := (lookahead_bound x v t Δ 1 hΔ hcont hderiv hbound s hs).2
  simpa using this

end CascadeVNext.Spdmp

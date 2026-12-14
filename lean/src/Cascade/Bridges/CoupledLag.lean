import Cascade.Specs.EnginePhase2Spec

/-!
# Cascade vNext, `L`-lag coupled estimator

Proofs of the targets of section 2 of `CascadeVNext.Phase2Spec`
(`numenomics-vnext/src/tce/coupled.rs`):

* `bc_count_exact`, `bc_count_lag_one`: the integer count of `bias_correction_weight` is the
  number of lag-`L` estimators `H_l`, `l ∈ [k, m]`, containing the time-`t` difference;
* `coupled_lag_telescope`, `coupled_single_sum_eq_time_average`: the single-sum estimator
  equals the time average of the `H_l`, pathwise and for every lag;
* `coupled_weights_telescope`, `coupled_weights_limit`, `coupled_unbiased_bounded_meeting`:
  applied to marginal means the weights telescope to `a_∞`, so the estimator is unbiased under
  a bounded meeting time;
* `tv_term_count`: the per-chain term of `tv_upper_bound` counts the lag steps before `tau`.

The key step re-indexes `H_l`'s inner sum by `t = l + jL`: the `t` that occur are those with
`l + L ≤ t < tau` and `L ∣ t - l`, and `bc_count_exact` counts, for fixed `t`, the matching `l`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Coupled

/-- The `l ∈ [k, m]` whose estimator contains time `t` are `t - jL`, `j ∈ [j_min, j_max]`. -/
lemma filter_eq_image (t k m L : ℕ) (hL : 1 ≤ L) (h : ¬ (t < k + L ∨ m < k)) :
    (Finset.Icc k m).filter (fun l => l + L ≤ t ∧ L ∣ (t - l))
      = (Finset.Icc (max (if m < t then (t - m + L - 1) / L else 0) 1) ((t - k) / L)).image
          (fun j => t - j * L) := by
  have hL0 : 0 < L := hL
  ext l
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hkl, hlm⟩, hlt, j, hj⟩
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [mul_zero] at hj; omega
      · exact hj0
    refine ⟨j, ⟨max_le ?_ hj1, ?_⟩, ?_⟩
    · split_ifs with hmt
      · rw [Nat.div_le_iff_le_mul_add_pred hL0]; omega
      · exact Nat.zero_le _
    · rw [Nat.le_div_iff_mul_le hL0, mul_comm]; omega
    · rw [mul_comm]; omega
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    have hjL : j * L ≤ t - k := (Nat.le_div_iff_mul_le hL0).1 h2
    have h1j : 1 ≤ j := le_trans (le_max_right _ _) h1
    have hLj : L ≤ j * L := by simpa using Nat.mul_le_mul_right L h1j
    have hm : t - j * L ≤ m := by
      by_cases hmt : m < t
      · have h3 := le_trans (le_max_left _ _) h1
        simp only [hmt, ↓reduceIte] at h3
        rw [Nat.div_le_iff_le_mul_add_pred hL0, mul_comm] at h3
        omega
      · omega
    exact ⟨⟨by omega, hm⟩, by omega, ⟨j, by rw [Nat.sub_sub_self (by omega), mul_comm]⟩⟩

/-- For fixed `l ≥ k`, the inner sum of `H_l` re-indexed by the time `t = l + jL`. -/
lemma inner_reindex (x y : ℕ → ℝ) (k L tau l : ℕ) (hL : 1 ≤ L) (hkl : k ≤ l) :
    (∑ j ∈ Finset.Icc 1 tau,
        if l + j * L < tau then x (l + j * L) - y (l + (j - 1) * L) else 0)
      = ∑ t ∈ Finset.Ico (k + L) tau,
          if l + L ≤ t ∧ L ∣ (t - l) then x t - y (t - L) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => l + j * L)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    have hLj : L ≤ j * L := by simpa using Nat.mul_le_mul_right L hj.1.1
    exact ⟨⟨by omega, hj.2⟩, by omega, ⟨j, by rw [Nat.add_sub_cancel_left, mul_comm]⟩⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (by omega)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨⟨_, h2⟩, h3, c, hc⟩ := ht
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · rw [mul_zero] at hc; omega
      · exact hc0
    have hcL : c ≤ L * c := by nlinarith
    refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hc1, by omega⟩, ?_⟩
      rw [mul_comm]; omega
    · rw [mul_comm]; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hLj : L ≤ j * L := by simpa using Nat.mul_le_mul_right L hj.1.1
    have e : l + (j - 1) * L = l + j * L - L := by rw [Nat.sub_mul, one_mul]; omega
    rw [e]

/-- The `j ∈ [1, T + 1]` with `l + jL ≤ T` are `[1, (T - l) / L]`. -/
lemma lag_filter (L l T : ℕ) (hL : 1 ≤ L) :
    (Finset.Icc 1 (T + 1)).filter (fun j => l + j * L < T + 1) = Finset.Icc 1 ((T - l) / L) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : j ≤ j * L := by nlinarith
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

/-- The `j ∈ [1, tau]` with `t + jL < tau` are `[1, (tau - t - 1) / L]`. -/
lemma tv_filter (tau L t : ℕ) (hL : 1 ≤ L) :
    (Finset.Icc 1 tau).filter (fun j => t + j * L < tau) = Finset.Icc 1 ((tau - t - 1) / L) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : j ≤ j * L := by nlinarith
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

end Coupled

theorem bc_count_exact : Spec2.bc_count_exact := by
  intro t k m L hL
  by_cases h : t < k + L ∨ m < k
  · rw [Coupled.bcCount]
    simp only [h, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro l hl ⟨h1, _⟩
    rw [Finset.mem_Icc] at hl
    omega
  · rw [Coupled.bcCount]
    simp only [h, ↓reduceIte]
    rw [Coupled.filter_eq_image t k m L hL h,
      Finset.card_image_of_injOn, Nat.card_Icc]
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hL0 : 0 < L := hL
    have ha' : a * L ≤ t - k := (Nat.le_div_iff_mul_le hL0).1 ha.2
    have hb' : b * L ≤ t - k := (Nat.le_div_iff_mul_le hL0).1 hb.2
    have hab' : t - a * L = t - b * L := hab
    exact Nat.eq_of_mul_eq_mul_right hL0 (by omega)

theorem bc_count_lag_one : Spec2.bc_count_lag_one := by
  intro t k m hkm hkt
  have h : ¬ (t < k + 1 ∨ m < k) := by omega
  rw [Coupled.bcCount]
  simp only [h, ↓reduceIte, max_def, min_def, Nat.div_one]
  split_ifs <;> omega

theorem coupled_lag_telescope : Spec2.coupled_lag_telescope := by
  intro a L l J
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih, Nat.add_sub_cancel]
    ring

theorem coupled_single_sum_eq_time_average : Spec2.coupled_single_sum_eq_time_average := by
  intro x y k m L tau hL hkm
  have hH : ∀ l ∈ Finset.Icc k m, Coupled.lagEstimator x y L tau l
      = x l + ∑ t ∈ Finset.Ico (k + L) tau,
          if l + L ≤ t ∧ L ∣ (t - l) then x t - y (t - L) else 0 := fun l hl => by
    rw [Coupled.lagEstimator, Coupled.inner_reindex x y k L tau l hL (Finset.mem_Icc.1 hl).1]
  have h1 : ∑ l ∈ Finset.Icc k m, Coupled.lagEstimator x y L tau l
      = ∑ l ∈ Finset.Icc k m, x l + ∑ t ∈ Finset.Ico (k + L) tau,
          (Coupled.bcCount t k m L : ℝ) * (x t - y (t - L)) := by
    trans ∑ l ∈ Finset.Icc k m, (x l + ∑ t ∈ Finset.Ico (k + L) tau,
          if l + L ≤ t ∧ L ∣ (t - l) then x t - y (t - L) else 0)
    · exact Finset.sum_congr rfl hH
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, bc_count_exact t k m L hL]
  rw [h1, add_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Coupled.bcWeight]
  ring

theorem coupled_weights_telescope : Spec2.coupled_weights_telescope := by
  intro a k m L T hL hkm hmT
  have h := coupled_single_sum_eq_time_average a a k m L (T + 1) hL hkm
  have hI : Finset.Ico (k + L) (T + 1) = Finset.Icc (k + L) T := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Coupled.lagEstimator, ← Finset.sum_filter, Coupled.lag_filter L l T hL,
    coupled_lag_telescope a L l]

theorem coupled_weights_limit : Spec2.coupled_weights_limit := by
  intro a ainf k m L hL hkm ha
  have hn : ((m - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hg : ∀ l : ℕ, Filter.Tendsto (fun T : ℕ => l + ((T - l) / L) * L)
      Filter.atTop Filter.atTop := by
    intro l
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + L + l, fun T hT => ?_⟩
    have h1 := Nat.div_add_mod (T - l) L
    have h2 := Nat.mod_lt (T - l) (by omega : L > 0)
    rw [mul_comm] at h1
    omega
  have hval : (∑ _l ∈ Finset.Icc k m, ainf) / ((m - k + 1 : ℕ) : ℝ) = ainf := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show m + 1 - k = m - k + 1 by omega,
      mul_div_cancel_left₀ _ hn]
  have hlim := (tendsto_finsetSum (Finset.Icc k m) fun l _ => ha.comp (hg l)).div_const
    ((m - k + 1 : ℕ) : ℝ)
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with T hT
  exact (coupled_weights_telescope a k m L T hL hkm hT).symm

theorem coupled_unbiased_bounded_meeting : Spec2.coupled_unbiased_bounded_meeting := by
  intro Ω _ P _ X Y a ainf k m L Tbar hL hkm hX hY hXa hYa ha hmeet
  have hmean : ∀ t, Tbar ≤ t → a t = a (t - L) := fun t ht => by
    rw [← hXa t, ← hYa (t - L)]
    exact integral_congr_ae (ae_of_all _ fun ω => hmeet ω t ht)
  have e1 : ∫ ω, (∑ l ∈ Finset.Icc k m, X l ω) / ((m - k + 1 : ℕ) : ℝ) ∂P
      = (∑ l ∈ Finset.Icc k m, a l) / ((m - k + 1 : ℕ) : ℝ) := by
    rw [integral_div, integral_finsetSum]
    · exact congrArg (· / ((m - k + 1 : ℕ) : ℝ)) (Finset.sum_congr rfl fun l _ => hXa l)
    · exact fun l _ => hX l
  have e2 : ∫ ω, ∑ t ∈ Finset.Ico (k + L) Tbar,
        Coupled.bcWeight t k m L * (X t ω - Y (t - L) ω) ∂P
      = ∑ t ∈ Finset.Ico (k + L) Tbar, Coupled.bcWeight t k m L * (a t - a (t - L)) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul, integral_sub (hX t) (hY _), hXa, hYa]
    · exact fun t _ => ((hX t).sub (hY _)).const_mul _
  rw [integral_add, e1, e2]
  · refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (coupled_weights_limit a ainf k m L hL hkm ha)
    filter_upwards [Filter.eventually_ge_atTop Tbar] with T hT
    congr 1
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
      omega
    · intro t ht hnt
      simp only [Finset.mem_Ico, Finset.mem_Icc, not_and, not_lt] at ht hnt
      rw [hmean t (hnt ht.1), sub_self, mul_zero]
  · exact (integrable_finsetSum _ fun l _ => hX l).div_const _
  · exact integrable_finsetSum _ fun t _ => ((hX t).sub (hY _)).const_mul _

theorem tv_term_count : Spec2.tv_term_count := by
  intro tau L t hL
  rw [Coupled.tv_filter tau L t hL, Nat.card_Icc, Nat.add_sub_cancel]
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  rcases le_or_gt tau t with h | h
  · have hq : (tau - t - 1) / L = 0 := by rw [show tau - t - 1 = 0 by omega, Nat.zero_div]
    rw [hq, Nat.cast_zero]
    apply max_eq_left
    rw [Int.ceil_le, Int.cast_zero, div_le_iff₀ hL']
    have : (tau : ℝ) ≤ t := by exact_mod_cast h
    linarith
  · have hdm := Nat.div_add_mod (tau - t - 1) L
    have hr := Nat.mod_lt (tau - t - 1) (by omega : L > 0)
    set q := (tau - t - 1) / L
    set r := (tau - t - 1) % L
    have hreal : (tau : ℝ) = t + L * q + r + 1 := by
      have : tau = t + L * q + r + 1 := by omega
      exact_mod_cast this
    have hrL : (r : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : r + 1 ≤ L)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hc : ⌈((tau : ℝ) - L - t) / L⌉ = (q : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hL', hreal]; nlinarith
      · rw [div_le_iff₀ hL', hreal]; nlinarith
    rw [hc]
    exact max_eq_right (Nat.cast_nonneg q)

end CascadeVNext

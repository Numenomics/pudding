import Cascade.Specs.EnginePhase1Spec
import Mathlib.Data.List.GetD

/-!
# Cascade vNext, Phase 1 — SBI calibration and CAP

Proofs of the targets of section 6 of `CascadeVNext.Phase1Spec`
(`numenomics-sbi/src/{calibration,cap,nn}.rs`):

* **Split conformal calibration.** Order statistics by counting
  (`conformal_sorted_rank`), the three threshold branches of
  `SplitConformalCalibrator::contains` (`conformal_contains_iff`), the rank bounds,
  the deterministic counting core (`conformal_count`) and the finite-sample coverage
  guarantee `P(S_test ≤ threshold) ≥ 1 - α` for exchangeable scores
  (`conformal_coverage`). The coverage proof is the classical exchangeability argument:
  the events `C i = {#{j ≠ i | s_j < s_i} < k}` have equal probability, and at least
  `k` of them hold at every outcome.
* **CAP defensive importance sampling.** `log_prob_block` is the log of the defensive
  mixture, the weights are bounded by `C / λ`, unbiased for the block evidence (also as
  the mean of the fresh draws), and their second moment is bounded by `(C / λ) Z`.
* **Square-root allocation law.** With `u = K - 1`, fixed cost `a` and `b = 2 (1 + χ²)`,
  `(a + u)(1 + b / u) = a + b + 2 √(ab) + (u - √(ab))² / u`; this identity gives the
  unique minimiser for both cost models, the strict suboptimality of the Rust law under
  the `C + K` cost, the rounding of `square_root_allocation_k` and the integer step rule.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CascadeVNext.SbiCalibration

open CascadeVNext

/-! ## Split conformal calibration -/

/-- Rank lemma on a sorted list: the entries `< x` form a prefix. -/
private lemma sorted_rank_aux (x : ℝ) :
    ∀ (l : List ℝ) (k : ℕ), l.Pairwise (· ≤ ·) → 0 < k → k ≤ l.length →
      (x ≤ l.getD (k - 1) 0 ↔ (l.filter fun s => decide (s < x)).length < k)
  | [], k, _, hk, hkl => by simp at hkl; omega
  | a :: t, k, hs, hk, hkl => by
    rw [List.pairwise_cons] at hs
    obtain ⟨ha, ht⟩ := hs
    have hkl' : k ≤ t.length + 1 := by simpa using hkl
    by_cases hax : a < x
    · have hfil : ((a :: t).filter fun s => decide (s < x)).length
          = (t.filter fun s => decide (s < x)).length + 1 := by
        simp [hax]
      rw [hfil]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · subst h0
        simp only [Nat.sub_self, List.getD_cons_zero]
        constructor
        · intro h; linarith
        · intro h; omega
      · have ih := sorted_rank_aux x t k' ht h0 (by omega)
        obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        simp only [Nat.add_sub_cancel, List.getD_cons_succ] at ih ⊢
        rw [ih]
        omega
    · replace hax := not_lt.1 hax
      have hzero : (t.filter fun s => decide (s < x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b hb
        have := ha b hb
        simp only [decide_eq_true_eq, not_lt]
        linarith
      have hfil : ((a :: t).filter fun s => decide (s < x)).length = 0 := by
        simp [not_lt.2 hax, hzero]
      rw [hfil]
      simp only [hk, iff_true]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rcases k' with _ | k'
      · simpa using hax
      · rw [List.getD_cons_succ]
        have hlt : k' < t.length := by omega
        rw [List.getD_eq_getElem _ _ hlt]
        exact hax.trans (ha _ (List.getElem_mem hlt))

theorem conformal_sorted_rank : Spec.conformal_sorted_rank := by
  unfold Spec.conformal_sorted_rank
  intro l l' k x hp hs hk hkl
  rw [← (hp.filter (fun s => decide (s < x))).length_eq]
  exact sorted_rank_aux x l' k hs hk (by rw [hp.length_eq]; exact hkl)

theorem conformal_contains_iff : Spec.conformal_contains_iff := by
  unfold Spec.conformal_contains_iff
  intro scores alpha x
  unfold Conformal.threshold
  split_ifs with h0 h1
  · rw [h0]
    constructor
    · intro h
      exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot x)
    · intro h
      omega
  · rw [EReal.coe_le_coe_iff]
    refine conformal_sorted_rank scores _ _ x (List.mergeSort_perm _ _) ?_
      (Nat.pos_of_ne_zero h0) h1
    exact (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total a b) scores).imp (fun h => of_decide_eq_true h)
  · simp only [le_top, true_iff]
    exact lt_of_le_of_lt (List.length_filter_le _ _) (not_le.1 h1)

theorem conformal_rank_bounds : Spec.conformal_rank_bounds := by
  unfold Spec.conformal_rank_bounds Conformal.orderRank
  intro n alpha h0 h1
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨Nat.ceil_pos.2 (mul_pos hn (by linarith)), Nat.ceil_le.2 ?_, ?_⟩
  · push_cast
    nlinarith
  · rw [le_div_iff₀ hn, mul_comm]
    exact Nat.le_ceil _

theorem conformal_count : Spec.conformal_count := by
  unfold Spec.conformal_count
  intro n k s hk
  by_contra hlt
  replace hlt := not_le.1 hlt
  set A := Finset.univ.filter fun i : Fin (n + 1) =>
    (Finset.univ.filter fun j : Fin (n + 1) => j ≠ i ∧ s j < s i).card < k with hA
  have hne : (Finset.univ \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ \ A) s hne
  apply (Finset.mem_sdiff.1 hi₀).2
  rw [hA, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.card_le_card ?_) hlt⟩
  intro j hj
  rw [Finset.mem_filter] at hj
  by_contra hjA
  have := hmin j (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjA⟩)
  linarith [hj.2.2]

/-- Number of scores strictly below score `i`, among the others. -/
private def cnt {n : ℕ} (i : Fin (n + 1)) (s : Fin (n + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) => j ≠ i ∧ s j < s i).card

/-- The conformal event of index `i` at rank `k`. -/
private def cset {n : ℕ} (k : ℕ) (i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {s | cnt i s < k}

private lemma cnt_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (s : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : cnt i (s ∘ σ) = cnt (σ i) s := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp σ (fun j => if j ≠ σ i ∧ s j < s (σ i) then 1 else 0)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma cset_meas {n : ℕ} (k : ℕ) (i : Fin (n + 1)) : MeasurableSet (cset k i) := by
  have hm : Measurable fun s : Fin (n + 1) → ℝ => (cnt i s : ℝ) := by
    have : (fun s : Fin (n + 1) → ℝ => (cnt i s : ℝ))
        = fun s => ∑ j, if j ≠ i ∧ s j < s i then (1 : ℝ) else 0 := by
      funext s
      unfold cnt
      rw [Finset.natCast_card_filter]
    rw [this]
    refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ measurable_const measurable_const)
    exact (MeasurableSet.const _).inter
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
  have : cset k i = (fun s => (cnt i s : ℝ)) ⁻¹' Set.Iio (k : ℝ) := by
    ext s
    simp [cset]
  rw [this]
  exact hm measurableSet_Iio

private lemma ofFn_filter_length :
    ∀ (n : ℕ) (g : Fin n → ℝ) (x : ℝ),
      ((List.ofFn g).filter fun s => decide (s < x)).length
        = (Finset.univ.filter fun i => g i < x).card
  | 0, g, x => by simp
  | n + 1, g, x => by
    rw [List.ofFn_succ, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter,
      ← ofFn_filter_length n (fun i => g i.succ) x]
    by_cases h : g 0 < x
    · simp [h, add_comm]
    · simp [h]

private lemma card_castSucc (n : ℕ) (s : Fin (n + 1) → ℝ) :
    (Finset.univ.filter fun j : Fin (n + 1) => j ≠ Fin.last n ∧ s j < s (Fin.last n)).card
      = (Finset.univ.filter fun i : Fin n => s i.castSucc < s (Fin.last n)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last]

theorem conformal_coverage : Spec.conformal_coverage := by
  unfold Spec.conformal_coverage
  intro Ω _ μ _ n S alpha hS hex h0 h1
  obtain ⟨hk1, hkn, hkα⟩ := conformal_rank_bounds n alpha h0 h1
  set k := Conformal.orderRank n alpha with hk
  have hX : Measurable fun ω (j : Fin (n + 1)) => S j ω := Measurable.of_eval hS
  have hXσ : ∀ σ : Equiv.Perm (Fin (n + 1)), Measurable fun ω (j : Fin (n + 1)) => S (σ j) ω :=
    fun σ => Measurable.of_eval (fun j => hS (σ j))
  -- the coverage event is the conformal event of the test index
  have hevent : {ω | ((S (Fin.last n) ω : ℝ) : EReal)
      ≤ Conformal.threshold (List.ofFn fun i : Fin n => S i.castSucc ω) alpha}
      = (fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k (Fin.last n) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, cset]
    rw [conformal_contains_iff, List.length_ofFn, ofFn_filter_length, cnt,
      card_castSucc n (fun j => S j ω)]
  rw [hevent]
  -- exchangeability: all conformal events have the same probability
  have heq : ∀ i, μ ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i)
      = μ ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k (Fin.last n)) := by
    intro i
    rw [← Measure.map_apply hX (cset_meas k i), ← hex (Equiv.swap i (Fin.last n)),
      Measure.map_apply (hXσ _) (cset_meas k i)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, cset, Set.mem_ofPred_eq]
    have h := cnt_perm (Equiv.swap i (Fin.last n)) (fun j => S j ω) i
    rw [Equiv.swap_apply_left] at h
    exact Iff.of_eq (congrArg (· < k) h)
  -- at every outcome at least `k` conformal events hold
  have hint : ∀ i, Integrable
      (((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i).indicator (1 : Ω → ℝ)) μ :=
    fun i => (integrable_const (1 : ℝ)).indicator (hX (cset_meas k i))
  have hsum : ∫ ω, ∑ i, ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i).indicator
      (1 : Ω → ℝ) ω ∂μ = ∑ i, μ.real ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i) := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_congr rfl (fun i _ => integral_indicator_one (hX (cset_meas k i)))
  have hlow : (k : ℝ) ≤ ∫ ω, ∑ i, ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i).indicator
      (1 : Ω → ℝ) ω ∂μ := by
    have hc : ∫ _ω, (k : ℝ) ∂μ = k := by simp
    rw [← hc]
    refine integral_mono (integrable_const _) (integrable_finsetSum _ (fun i _ => hint i))
      (fun ω => ?_)
    have hcount := conformal_count n k (fun j => S j ω) hkn
    have hrw : ∑ i, ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i).indicator (1 : Ω → ℝ) ω
        = ((Finset.univ.filter fun i => cnt i (fun j => S j ω) < k).card : ℝ) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : cnt i (fun j => S j ω) < k
      · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ (fun ω (j : Fin (n + 1)) => S j ω) ⁻¹'
          cset k i from h)]
        rfl
      · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ (fun ω (j : Fin (n + 1)) => S j ω) ⁻¹'
          cset k i from h)]
    simp only
    rw [hrw]
    exact_mod_cast hcount
  have hsumeq : ∑ i, μ.real ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k i)
      = ((n : ℝ) + 1) * μ.real ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k (Fin.last n)) := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [measureReal_def, heq i, ← measureReal_def])]
    simp
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkle : (k : ℝ)
      ≤ ((n : ℝ) + 1) * μ.real ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k (Fin.last n)) := by
    rw [← hsumeq, ← hsum]
    exact hlow
  calc 1 - alpha ≤ (k : ℝ) / ((n : ℝ) + 1) := hkα
    _ ≤ μ.real ((fun ω (j : Fin (n + 1)) => S j ω) ⁻¹' cset k (Fin.last n)) := by
      rw [div_le_iff₀ hn, mul_comm]
      exact hkle

/-! ## CAP defensive importance sampling -/

private lemma logAddExp_eq (x y : ℝ) :
    Cap.logAddExp x y = Real.log (Real.exp x + Real.exp y) := by
  unfold Cap.logAddExp
  have key : ∀ p q : ℝ,
      p + Real.log (1 + Real.exp (q - p)) = Real.log (Real.exp p + Real.exp q) := by
    intro p q
    have h1 : (0 : ℝ) < 1 + Real.exp (q - p) := by positivity
    have hpq : p + (q - p) = q := by ring
    calc p + Real.log (1 + Real.exp (q - p))
        = Real.log (Real.exp p) + Real.log (1 + Real.exp (q - p)) := by rw [Real.log_exp]
      _ = Real.log (Real.exp p * (1 + Real.exp (q - p))) :=
          (Real.log_mul (Real.exp_pos p).ne' h1.ne').symm
      _ = Real.log (Real.exp p + Real.exp q) := by
          rw [mul_add, mul_one, ← Real.exp_add, hpq]
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, key, add_comm]
  · rw [max_eq_left h, min_eq_right h, key]

theorem cap_log_prob_block : Spec.cap_log_prob_block := by
  unfold Spec.cap_log_prob_block
  intro lam lpPsi lpDef h0 h1
  rw [logAddExp_eq, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), Real.exp_log h0]

private lemma mix_pos {Θ : Type} {lam : ℝ} {qPsi qDef : Θ → ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hPsi : ∀ θ, 0 ≤ qPsi θ) (hDef : ∀ θ, 0 < qDef θ) (θ : Θ) :
    0 < Cap.mixDensity lam qPsi qDef θ := by
  unfold Cap.mixDensity
  have := mul_nonneg (sub_nonneg.2 hlam1) (hPsi θ)
  have := mul_pos hlam (hDef θ)
  linarith

theorem cap_weight_bounded : Spec.cap_weight_bounded := by
  unfold Spec.cap_weight_bounded
  intro Θ lam C qPsi qDef f hlam hlam1 hPsi hDef hf hfC θ
  have hmix := mix_pos hlam hlam1 hPsi hDef θ
  have hC : 0 ≤ C := by
    by_contra h
    replace h := not_le.1 h
    nlinarith [hf θ, hfC θ, hDef θ]
  rw [div_le_div_iff₀ hmix hlam]
  unfold Cap.mixDensity
  nlinarith [mul_nonneg hC (mul_nonneg (sub_nonneg.2 hlam1) (hPsi θ)),
    mul_nonneg hlam.le (sub_nonneg.2 (hfC θ))]

theorem cap_weight_bounded_likelihood : Spec.cap_weight_bounded_likelihood := by
  unfold Spec.cap_weight_bounded_likelihood
  intro Θ lam Lmax qPsi prior lik hlam hlam1 hPsi hprior hlik hL θ
  exact cap_weight_bounded lam Lmax qPsi prior (fun θ => prior θ * lik θ) hlam hlam1 hPsi hprior
    (fun θ => mul_nonneg (hprior θ).le (hlik θ))
    (fun θ => by rw [mul_comm Lmax]; exact mul_le_mul_of_nonneg_left (hL θ) (hprior θ).le) θ

private lemma mix_meas {Θ : Type} [MeasurableSpace Θ] {lam : ℝ} {qPsi qDef : Θ → ℝ}
    (hmPsi : Measurable qPsi) (hmDef : Measurable qDef) :
    Measurable (Cap.mixDensity lam qPsi qDef) := by
  unfold Cap.mixDensity
  fun_prop

theorem cap_weight_unbiased : Spec.cap_weight_unbiased := by
  unfold Spec.cap_weight_unbiased
  intro Θ _ μ lam qPsi qDef f hlam hlam1 hmPsi hmDef hPsi hDef
  have hdm : Measurable fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ) :=
    ENNReal.measurable_ofReal.comp (mix_meas hmPsi hmDef)
  rw [integral_withDensity_eq_integral_toReal_smul hdm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have hmix := mix_pos hlam hlam1 hPsi hDef θ
  simp only
  rw [ENNReal.toReal_ofReal hmix.le, smul_eq_mul]
  field_simp

/-- The weight is integrable under the defensive proposal when the target is integrable. -/
private lemma weight_integrable {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ} {lam : ℝ}
    {qPsi qDef f : Θ → ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hmPsi : Measurable qPsi)
    (hmDef : Measurable qDef) (hPsi : ∀ θ, 0 ≤ qPsi θ) (hDef : ∀ θ, 0 < qDef θ)
    (hfi : Integrable f μ) :
    Integrable (fun θ => f θ / Cap.mixDensity lam qPsi qDef θ)
      (μ.withDensity fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ)) := by
  have hdm : Measurable fun θ => ENNReal.ofReal (Cap.mixDensity lam qPsi qDef θ) :=
    ENNReal.measurable_ofReal.comp (mix_meas hmPsi hmDef)
  rw [integrable_withDensity_iff_integrable_smul' hdm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hfi.congr (Filter.Eventually.of_forall fun θ => ?_)
  have hmix := mix_pos hlam hlam1 hPsi hDef θ
  simp only
  rw [ENNReal.toReal_ofReal hmix.le, smul_eq_mul]
  field_simp

theorem cap_evidence_unbiased : Spec.cap_evidence_unbiased := by
  unfold Spec.cap_evidence_unbiased
  intro Ω Θ _ _ P μ lam qPsi qDef f nF draw hlam hlam1 hmPsi hmDef hmf hPsi hDef hfi hn hdraw
    hlaw
  have hwm : Measurable fun θ => f θ / Cap.mixDensity lam qPsi qDef θ :=
    hmf.div (mix_meas hmPsi hmDef)
  have hwi := weight_integrable (μ := μ) hlam hlam1 hmPsi hmDef hPsi hDef hfi
  have hint : ∀ k, Integrable
      (fun ω => f (draw k ω) / Cap.mixDensity lam qPsi qDef (draw k ω)) P := by
    intro k
    have h := (integrable_map_measure hwm.aestronglyMeasurable (hdraw k).aemeasurable).1
      (by rw [hlaw k]; exact hwi)
    exact h
  have hterm : ∀ k, ∫ ω, f (draw k ω) / Cap.mixDensity lam qPsi qDef (draw k ω) ∂P
      = ∫ θ, f θ ∂μ := by
    intro k
    have h := integral_map (μ := P) (hdraw k).aemeasurable hwm.aestronglyMeasurable
    rw [hlaw k] at h
    rw [← cap_weight_unbiased μ lam qPsi qDef f hlam hlam1 hmPsi hmDef hPsi hDef]
    exact h.symm
  rw [integral_div, integral_finsetSum _ (fun k _ => hint k),
    Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (nF : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem cap_second_moment : Spec.cap_second_moment := by
  unfold Spec.cap_second_moment
  intro Θ _ μ lam C qPsi qDef f hlam hlam1 hmPsi hmDef hmf hPsi hDef hf hfC hfi
  have hwi := weight_integrable (μ := μ) hlam hlam1 hmPsi hmDef hPsi hDef hfi
  rw [← cap_weight_unbiased μ lam qPsi qDef f hlam hlam1 hmPsi hmDef hPsi hDef,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => sq_nonneg _)
    (hwi.const_mul _) (Filter.Eventually.of_forall fun θ => ?_)
  have hmix := mix_pos hlam hlam1 hPsi hDef θ
  have hw0 : 0 ≤ f θ / Cap.mixDensity lam qPsi qDef θ := div_nonneg (hf θ) hmix.le
  have hb := cap_weight_bounded lam C qPsi qDef f hlam hlam1 hPsi hDef hf hfC θ
  simp only
  rw [sq]
  exact mul_le_mul_of_nonneg_right hb hw0

/-! ## Square-root allocation law -/

private lemma ratio_eq {chi2 K : ℝ} (hc : 0 ≤ chi2) (hK : 1 < K) :
    (1 + Cap.rho1 chi2 K) / (1 - Cap.rho1 chi2 K) = 1 + 2 * (1 + chi2) / (K - 1) := by
  unfold Cap.rho1
  have h1 : K + chi2 ≠ 0 := by linarith
  have h2 : K - 1 ≠ 0 := by linarith
  have h3 : 1 - (1 + chi2) / (K + chi2) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq h1]
    linarith
  rw [div_eq_iff h3]
  field_simp
  ring

/-- `(a + u)(1 + b/u) = a + b + 2 √(ba) + (u - √(ba))² / u`. -/
private lemma alloc_identity (a b u : ℝ) (hab : 0 ≤ b * a) (hu : u ≠ 0) :
    (a + u) * (1 + b / u)
      = a + b + 2 * Real.sqrt (b * a) + (u - Real.sqrt (b * a)) ^ 2 / u := by
  have hs := Real.sq_sqrt hab
  set s := Real.sqrt (b * a) with hsdef
  have e1 : (a + u) * (1 + b / u) = a + b + u + b * a / u := by
    field_simp
    ring
  have e2 : (u - s) ^ 2 / u = u - 2 * s + b * a / u := by
    rw [← hs]
    field_simp
    ring
  rw [e1, e2]
  ring

/-- `u ↦ (a + u)(1 + b/u)` has the unique minimiser `√(ba)` on `u > 0`. -/
private lemma alloc_min (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt (b * a)
      ∧ (∀ u, 0 < u →
          (a + Real.sqrt (b * a)) * (1 + b / Real.sqrt (b * a)) ≤ (a + u) * (1 + b / u))
      ∧ (∀ u, 0 < u →
          (a + u) * (1 + b / u) = (a + Real.sqrt (b * a)) * (1 + b / Real.sqrt (b * a)) →
          u = Real.sqrt (b * a)) := by
  have hab : 0 < b * a := mul_pos hb ha
  have hs : 0 < Real.sqrt (b * a) := Real.sqrt_pos.2 hab
  refine ⟨hs, fun u hu => ?_, fun u hu h => ?_⟩
  · rw [alloc_identity a b u hab.le hu.ne', alloc_identity a b _ hab.le hs.ne', sub_self,
      zero_pow two_ne_zero, zero_div, add_zero]
    have : 0 ≤ (u - Real.sqrt (b * a)) ^ 2 / u := div_nonneg (sq_nonneg _) hu.le
    linarith
  · rw [alloc_identity a b u hab.le hu.ne', alloc_identity a b _ hab.le hs.ne', sub_self,
      zero_pow two_ne_zero, zero_div, add_zero] at h
    have h2 : (u - Real.sqrt (b * a)) ^ 2 / u = 0 := by linarith
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · have := (pow_eq_zero_iff two_ne_zero).1 h3
      linarith
    · exact absurd h3 hu.ne'

private lemma csirCost_eq {C chi2 K : ℝ} (hc : 0 ≤ chi2) (hK : 1 < K) :
    Cap.csirCost C chi2 K = ((C + 1) + (K - 1)) * (1 + 2 * (1 + chi2) / (K - 1)) := by
  unfold Cap.csirCost
  rw [ratio_eq hc hK]
  ring

private lemma csirCostFresh_eq {C chi2 K : ℝ} (hc : 0 ≤ chi2) (hK : 1 < K) :
    Cap.csirCostFresh C chi2 K = (C + (K - 1)) * (1 + 2 * (1 + chi2) / (K - 1)) := by
  unfold Cap.csirCostFresh
  rw [ratio_eq hc hK]

theorem sqrt_alloc_simplify : Spec.sqrt_alloc_simplify := by
  unfold Spec.sqrt_alloc_simplify
  intro C chi2 K hc hK
  unfold Cap.csirCost
  rw [ratio_eq hc hK]

theorem sqrt_alloc_exact : Spec.sqrt_alloc_exact := by
  unfold Spec.sqrt_alloc_exact
  intro C chi2 hC hchi
  obtain ⟨hs, hmin, huniq⟩ := alloc_min (C + 1) (2 * (1 + chi2)) (by linarith) (by linarith)
  have hK : 1 < 1 + Real.sqrt (2 * (1 + chi2) * (C + 1)) := by linarith
  have hsub : 1 + Real.sqrt (2 * (1 + chi2) * (C + 1)) - 1
      = Real.sqrt (2 * (1 + chi2) * (C + 1)) := by ring
  refine ⟨hK, fun K hK1 => ?_, fun K hK1 h => ?_⟩
  · rw [csirCost_eq hchi hK, csirCost_eq hchi hK1, hsub]
    exact hmin (K - 1) (by linarith)
  · rw [csirCost_eq hchi hK, csirCost_eq hchi hK1, hsub] at h
    have := huniq (K - 1) (by linarith) h
    linarith

theorem sqrt_alloc_fresh : Spec.sqrt_alloc_fresh := by
  unfold Spec.sqrt_alloc_fresh
  intro C chi2 hC hchi
  obtain ⟨hs, hmin, huniq⟩ := alloc_min C (2 * (1 + chi2)) hC (by linarith)
  have hK : 1 < 1 + Real.sqrt (2 * (1 + chi2) * C) := by linarith
  have hsub : 1 + Real.sqrt (2 * (1 + chi2) * C) - 1 = Real.sqrt (2 * (1 + chi2) * C) := by
    ring
  refine ⟨hK, fun K hK1 => ?_, fun K hK1 h => ?_⟩
  · rw [csirCostFresh_eq hchi hK, csirCostFresh_eq hchi hK1, hsub]
    exact hmin (K - 1) (by linarith)
  · rw [csirCostFresh_eq hchi hK, csirCostFresh_eq hchi hK1, hsub] at h
    have := huniq (K - 1) (by linarith) h
    linarith

theorem sqrt_alloc_rust_suboptimal : Spec.sqrt_alloc_rust_suboptimal := by
  unfold Spec.sqrt_alloc_rust_suboptimal
  intro C chi2 hC hchi
  obtain ⟨_, hle, huniq⟩ := sqrt_alloc_exact C chi2 hC.le hchi
  have hr : 1 < 1 + Real.sqrt (2 * (1 + chi2) * C) := by
    have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * (1 + chi2) * C)
    linarith
  refine lt_of_le_of_ne (hle _ hr) (fun h => ?_)
  have h1 := huniq _ hr h.symm
  have h2 : Real.sqrt (2 * (1 + chi2) * C) = Real.sqrt (2 * (1 + chi2) * (C + 1)) := by
    linarith
  rw [Real.sqrt_inj (by positivity) (by positivity)] at h2
  linarith

theorem sqrt_alloc_rust_k : Spec.sqrt_alloc_rust_k := by
  unfold Spec.sqrt_alloc_rust_k
  intro chi2 C hC hchi
  have hK : Cap.squareRootAllocationK chi2 C
      = 1 + max ⌈Real.sqrt (2 * (1 + chi2) * C)⌉₊ 1 := by
    unfold Cap.squareRootAllocationK
    rw [ite_eq_right (not_le.2 hC), max_eq_left hchi]
  rw [hK]
  have hs0 : 0 ≤ Real.sqrt (2 * (1 + chi2) * C) := Real.sqrt_nonneg _
  have hceil : Real.sqrt (2 * (1 + chi2) * C) ≤ (⌈Real.sqrt (2 * (1 + chi2) * C)⌉₊ : ℝ) :=
    Nat.le_ceil _
  refine ⟨?_, ?_, fun h1 => ?_⟩
  · have := le_max_right ⌈Real.sqrt (2 * (1 + chi2) * C)⌉₊ 1
    omega
  · push_cast
    have := le_max_left (⌈Real.sqrt (2 * (1 + chi2) * C)⌉₊ : ℝ) 1
    linarith
  · have hc1 : 1 ≤ ⌈Real.sqrt (2 * (1 + chi2) * C)⌉₊ := by
      exact_mod_cast h1.trans hceil
    rw [max_eq_left hc1]
    push_cast
    have := Nat.ceil_lt_add_one hs0
    linarith

theorem sqrt_alloc_integer_step : Spec.sqrt_alloc_integer_step := by
  unfold Spec.sqrt_alloc_integer_step
  intro a b m ha hb hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have e : (a + ((m : ℝ) + 1)) * (1 + b / ((m : ℝ) + 1)) - (a + m) * (1 + b / m)
      = ((m : ℝ) * ((m : ℝ) + 1) - a * b) / ((m : ℝ) * ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [← sub_nonneg, e, le_div_iff₀ hm1, zero_mul, sub_nonneg]

end CascadeVNext.SbiCalibration

import Cascade.Specs.EnginePhase1Spec
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Certified core allocation

The variance bounds cover cost-weighted allocation and bounded stratified samples.
The work-ratio results use the minimum of a sum of two real powers.
-/

namespace CascadeVNext.CertAllocation

open CascadeVNext MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem theoremA_lower : Spec.theoremA_lower := by
  unfold Spec.theoremA_lower
  intro K _ sigma c n B _ hc hn hB hbudget
  have hvar : ∀ k, 0 ≤ sigma k ^ 2 / n k :=
    fun k => div_nonneg (sq_nonneg _) (hn k).le
  apply (div_le_iff₀ hB).2
  calc
    (∑ k, sigma k * Real.sqrt (c k)) ^ 2
        ≤ (∑ k, sigma k ^ 2 / n k) * ∑ k, n k * c k := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
            (fun k _ => hvar k) (fun k _ => mul_nonneg (hn k).le (hc k).le) ?_
          intro k _
          apply le_of_eq
          rw [mul_pow, Real.sq_sqrt (hc k).le, ← mul_assoc, div_mul_cancel₀ _ (hn k).ne']
    _ ≤ (∑ k, sigma k ^ 2 / n k) * B :=
      mul_le_mul_of_nonneg_left hbudget (Finset.sum_nonneg fun k _ => hvar k)

theorem theoremA_attained : Spec.theoremA_attained := by
  unfold Spec.theoremA_attained
  intro K _ _ sigma c B hs hc hB
  let S := ∑ k, sigma k * Real.sqrt (c k)
  have hS : 0 < S := Finset.sum_pos
    (fun k _ => mul_pos (hs k) (Real.sqrt_pos.2 (hc k))) Finset.univ_nonempty
  have hsqrt (k : K) : 0 < Real.sqrt (c k) := Real.sqrt_pos.2 (hc k)
  change (∀ k, 0 < B * sigma k / (Real.sqrt (c k) * S)) ∧
    (∑ k, B * sigma k / (Real.sqrt (c k) * S) * c k) = B ∧
    (∑ k, sigma k ^ 2 / (B * sigma k / (Real.sqrt (c k) * S))) = S ^ 2 / B
  refine ⟨fun k => div_pos (mul_pos hB (hs k)) (mul_pos (hsqrt k) hS), ?_, ?_⟩
  · calc
      (∑ k, B * sigma k / (Real.sqrt (c k) * S) * c k) =
          ∑ k, (sigma k * Real.sqrt (c k)) * (B / S) := by
        apply Finset.sum_congr rfl
        intro k _
        calc
          _ = B * sigma k / (Real.sqrt (c k) * S) * Real.sqrt (c k) ^ 2 := by
            rw [Real.sq_sqrt (hc k).le]
          _ = _ := by field_simp [(hsqrt k).ne', hS.ne']
      _ = B := by
        rw [← Finset.sum_mul]
        change S * (B / S) = B
        field_simp [hS.ne']
  · calc
      (∑ k, sigma k ^ 2 / (B * sigma k / (Real.sqrt (c k) * S))) =
          ∑ k, (sigma k * Real.sqrt (c k)) * (S / B) := by
        apply Finset.sum_congr rfl
        intro k _
        field_simp [(hs k).ne', hB.ne']
      _ = S ^ 2 / B := by
        rw [← Finset.sum_mul]
        change S * (S / B) = S ^ 2 / B
        ring

theorem theoremA_cell_local_lower : Spec.theoremA_cell_local_lower := by
  unfold Spec.theoremA_cell_local_lower
  intro K Mth _ _ _ sigma c B m n hs hc hn hB hbudget
  let r (k : K) (j : Mth) := sigma j k * Real.sqrt (c j k)
  let best (k : K) := Finset.univ.inf' Finset.univ_nonempty (r k)
  have hbest (k : K) (j : Mth) : best k ≤ r k j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  have hnonneg (k : K) : 0 ≤ best k := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (r k)
    rw [show best k = r k j from hj]
    exact mul_nonneg (hs j k) (Real.sqrt_nonneg _)
  have hsum : (∑ k, best k) ≤ ∑ k, r k (m k) :=
    Finset.sum_le_sum fun k _ => hbest k (m k)
  exact (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hnonneg k) hsum 2) hB.le).trans
    (theoremA_lower (fun k => sigma (m k) k) (fun k => c (m k) k) n B
      (fun k => hs (m k) k) (fun k => hc (m k) k) hn hB hbudget)

theorem theoremA_cell_local_attained : Spec.theoremA_cell_local_attained := by
  unfold Spec.theoremA_cell_local_attained
  intro K Mth _ _ _ _ sigma c B hs hc hB
  let r (k : K) (j : Mth) := sigma j k * Real.sqrt (c j k)
  let best (k : K) := Finset.univ.inf' Finset.univ_nonempty (r k)
  have hex (k : K) : ∃ j, best k = r k j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (r k)
    exact ⟨j, hj⟩
  choose m hm using hex
  let s (k : K) := sigma (m k) k
  let d (k : K) := c (m k) k
  let n (k : K) := B * s k / (Real.sqrt (d k) * ∑ j, s j * Real.sqrt (d j))
  obtain ⟨hn, hcost, hvar⟩ := theoremA_attained s d B
    (fun k => hs (m k) k) (fun k => hc (m k) k) hB
  refine ⟨m, n, ?_, hn, hcost, ?_⟩
  · intro k j
    change r k (m k) ≤ r k j
    rw [← hm k]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · change (∑ k, s k ^ 2 / n k) = (∑ k, best k) ^ 2 / B
    change (∑ k, s k ^ 2 / n k) = (∑ k, r k (m k)) ^ 2 / B at hvar
    simpa only [← hm] using hvar

theorem theoremB_popoviciu : Spec.theoremB_popoviciu := by
  unfold Spec.theoremB_popoviciu
  intro Ω _ μ _ X a b hm hb
  calc
    variance X μ ≤ ((b - a) / 2) ^ 2 := variance_le_sq_of_bounded hb hm
    _ = (b - a) ^ 2 / 4 := by ring

private theorem zHat_eq_sum {Ω K : Type} [Fintype K] (n : K → ℕ)
    (X : (k : K) → Fin (n k) → Ω → ℝ) :
    Cert.zHat n X = fun ω => ∑ q : (k : K) × Fin (n k), X q.1 q.2 ω / (n q.1 : ℝ) := by
  funext ω
  simp only [Cert.zHat, Fintype.sum_sigma, Finset.sum_div]

theorem theoremB_unbiased : Spec.theoremB_unbiased := by
  unfold Spec.theoremB_unbiased
  intro Ω _ μ K _ n X Z hn hi hZ
  rw [zHat_eq_sum, integral_finsetSum (Finset.univ : Finset ((k : K) × Fin (n k)))
    (fun q _ => (hi q.1 q.2).div_const (n q.1 : ℝ))]
  simp only [integral_div, hZ, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (n k : ℝ) ≠ 0 := by exact_mod_cast (hn k).ne'
  field_simp [hk]

theorem theoremB_stratified : Spec.theoremB_stratified := by
  unfold Spec.theoremB_stratified
  intro Ω _ μ _ K _ n X a b hn hm hind hb
  let Y (q : (k : K) × Fin (n k)) (ω : Ω) := X q.1 q.2 ω / (n q.1 : ℝ)
  have hY : iIndepFun Y μ :=
    hind.comp (fun q x => x / (n q.1 : ℝ)) (fun _ => measurable_id.div_const _)
  have hLp (q : (k : K) × Fin (n k)) : MemLp (Y q) 2 μ := by
    have h := memLp_of_bounded (hb q.1 q.2) (hm q.1 q.2).aestronglyMeasurable 2
    simpa only [Y, div_eq_mul_inv] using h.mul_const ((n q.1 : ℝ)⁻¹)
  have hsum : variance (Cert.zHat n X) μ = ∑ q, variance (Y q) μ := by
    have hzhat : Cert.zHat n X = ∑ q, Y q := by
      funext ω
      simp only [zHat_eq_sum, Finset.sum_apply, Y]
    rw [hzhat]
    apply IndepFun.variance_sum (fun q _ => hLp q)
    intro i _ j _ hij
    exact hY.indepFun hij
  rw [hsum]
  calc
    (∑ q, variance (Y q) μ) ≤
        ∑ q : (k : K) × Fin (n k), (b q.1 - a q.1) ^ 2 / (4 * (n q.1 : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun q _ => ?_
      change variance (fun ω => X q.1 q.2 ω / (n q.1 : ℝ)) μ ≤ _
      simp only [div_eq_mul_inv, variance_mul_const, inv_pow]
      have h := theoremB_popoviciu μ (X q.1 q.2) (a q.1) (b q.1)
        (hm q.1 q.2).aemeasurable (hb q.1 q.2)
      have hq : (n q.1 : ℝ) ≠ 0 := by exact_mod_cast (hn q.1).ne'
      refine (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sq_nonneg (n q.1 : ℝ)))).trans_eq ?_
      field_simp [hq]
    _ = ∑ k, (b k - a k) ^ 2 / (4 * (n k : ℝ)) := by
      simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hk : (n k : ℝ) ≠ 0 := by exact_mod_cast (hn k).ne'
      field_simp [hk]

theorem theoremB_proportional : Spec.theoremB_proportional := by
  unfold Spec.theoremB_proportional
  intro K _ g N hg hN
  let Δ := ∑ k, g k
  have hΔ : 0 ≤ Δ := Finset.sum_nonneg fun k _ => (hg k).le
  change (∑ k, g k ^ 2 / (4 * (N * g k / Δ))) = Δ ^ 2 / (4 * N) ∧
    Real.sqrt (Δ ^ 2 / (4 * N)) = Δ / (2 * Real.sqrt N)
  constructor
  · rcases isEmpty_or_nonempty K with hK | hK
    · simp [Δ]
    · have hΔpos : 0 < Δ := Finset.sum_pos (fun k _ => hg k) Finset.univ_nonempty
      calc
        (∑ k, g k ^ 2 / (4 * (N * g k / Δ))) =
            ∑ k, g k * (Δ / (4 * N)) := by
          apply Finset.sum_congr rfl
          intro k _
          field_simp [(hg k).ne', hN.ne', hΔpos.ne']
        _ = Δ ^ 2 / (4 * N) := by
          rw [← Finset.sum_mul]
          change Δ * (Δ / (4 * N)) = _
          ring
  · rw [Real.sqrt_div (sq_nonneg Δ), Real.sqrt_sq hΔ,
      Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    norm_num

theorem theoremB_hoeffding : Spec.theoremB_hoeffding := by
  unfold Spec.theoremB_hoeffding
  intro Ω _ μ _ K _ n X a b t hn hm hind hb ht
  let Y (q : (k : K) × Fin (n k)) (ω : Ω) := X q.1 q.2 ω / (n q.1 : ℝ)
  let Z (q : (k : K) × Fin (n k)) (ω : Ω) := Y q ω - ∫ v, Y q v ∂μ
  let c (q : (k : K) × Fin (n k)) : ℝ≥0 :=
    (‖b q.1 / (n q.1 : ℝ) - a q.1 / (n q.1 : ℝ)‖₊ / 2) ^ 2
  have hnR (k : K) : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hYm (q : (k : K) × Fin (n k)) : Measurable (Y q) :=
    (hm q.1 q.2).div_const _
  have hYb (q : (k : K) × Fin (n k)) :
      ∀ᵐ ω ∂μ, Y q ω ∈ Set.Icc (a q.1 / (n q.1 : ℝ)) (b q.1 / (n q.1 : ℝ)) := by
    filter_upwards [hb q.1 q.2] with ω hω
    exact ⟨div_le_div_of_nonneg_right hω.1 (hnR _).le,
      div_le_div_of_nonneg_right hω.2 (hnR _).le⟩
  have hZi : iIndepFun Z μ :=
    hind.comp (fun q x => x / (n q.1 : ℝ) - ∫ v, Y q v ∂μ)
      (fun _ => (measurable_id.div_const _).sub_const _)
  have hc : ∀ q, HasSubgaussianMGF (Z q) (c q) μ :=
    fun q => hasSubgaussianMGF_of_mem_Icc (hYm q).aemeasurable (hYb q)
  have hcenter : (fun ω => ∑ q, Z q ω) =
      fun ω => Cert.zHat n X ω - ∫ v, Cert.zHat n X v ∂μ := by
    funext ω
    have hi (q : (k : K) × Fin (n k)) : Integrable (Y q) μ :=
      (memLp_of_bounded (hYb q) (hYm q).aestronglyMeasurable 1).integrable le_rfl
    rw [zHat_eq_sum, integral_finsetSum Finset.univ (fun q _ => hi q)]
    exact Finset.sum_sub_distrib _ _
  have hsub := HasSubgaussianMGF.sum_of_iIndepFun hZi (s := Finset.univ)
    (fun q _ => hc q)
  rw [hcenter] at hsub
  let V := ∑ k, (b k - a k) ^ 2 / (n k : ℝ)
  have hparam : ((∑ q, c q : ℝ≥0) : ℝ) = V / 4 := by
    have hcoe (q : (k : K) × Fin (n k)) :
        (c q : ℝ) = ((b q.1 / (n q.1 : ℝ) - a q.1 / (n q.1 : ℝ)) / 2) ^ 2 := by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, div_pow, sq_abs]
    dsimp only [V]
    rw [NNReal.coe_sum, Finset.sum_div]
    simp only [hcoe, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [(hnR k).ne']
    ring
  have hexp : Real.exp (-t ^ 2 / (2 * ((∑ q, c q : ℝ≥0) : ℝ))) =
      Real.exp (-2 * t ^ 2 / V) := by
    rw [hparam]
    congr 1
    by_cases hV : V = 0
    · simp [hV]
    · field_simp [hV]
      ring
  have hup := hsub.measure_ge_le ht.le
  have hdown := hsub.neg.measure_ge_le ht.le
  rw [hexp] at hup hdown
  let D (ω : Ω) := Cert.zHat n X ω - ∫ v, Cert.zHat n X v ∂μ
  change μ.real {ω | t ≤ D ω} ≤ Real.exp (-2 * t ^ 2 / V) at hup
  change μ.real {ω | t ≤ -D ω} ≤ Real.exp (-2 * t ^ 2 / V) at hdown
  have hevent : {ω | t ≤ |D ω|} = {ω | t ≤ D ω} ∪ {ω | t ≤ -D ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff]
  change μ.real {ω | t ≤ |D ω|} ≤ 2 * Real.exp (-2 * t ^ 2 / V)
  rw [hevent, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hup hdown)

private noncomputable def powerCost (a b α β x : ℝ) : ℝ :=
  a * x ^ (-α) + b * x ^ β

private noncomputable def powerMinimum (a b α β : ℝ) : ℝ :=
  (α * a / (β * b)) ^ (1 / (α + β))

private theorem power_cost_optimum (a b α β : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    let s := powerMinimum a b α β
    let f := powerCost a b α β
    0 < s ∧ (∀ x, 0 < x → f s ≤ f x) ∧
      (∀ x, 0 < x → f x = f s → x = s) ∧
      (∀ R x, 0 < x → x ≤ R → f (min s R) ≤ f x) ∧
      a * s ^ (-α) / (b * s ^ β) = β / α := by
  dsimp only
  let s := powerMinimum a b α β
  let f := powerCost a b α β
  have hbase : 0 < α * a / (β * b) := by positivity
  have hsum : 0 < α + β := add_pos hα hβ
  have hs : 0 < s := Real.rpow_pos_of_pos hbase _
  have hsPow : s ^ (α + β) = α * a / (β * b) := by
    change ((α * a / (β * b)) ^ (1 / (α + β))) ^ (α + β) = _
    rw [← Real.rpow_mul hbase.le, one_div, inv_mul_cancel₀ hsum.ne', Real.rpow_one]
  have hbalance : β * b * s ^ (α + β) = α * a := by
    rw [hsPow]
    field_simp [hβ.ne', hb.ne']
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (x ^ (-α - 1) * (β * b * x ^ (α + β) - α * a)) x := by
    have h₁ := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul a
    have h₂ := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.ne')).const_mul b
    convert h₁.add h₂ using 1
    · rfl
    · have hpow : x ^ (β - 1) = x ^ (-α - 1) * x ^ (α + β) := by
        calc
          _ = x ^ ((-α - 1) + (α + β)) := by congr 1; ring
          _ = _ := Real.rpow_add hx _ _
      rw [hpow]
      ring
  have hAnti : StrictAntiOn f (Set.Ioc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 s)
    · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x hx.1).deriv]
      have hp := Real.rpow_lt_rpow hx.1.le hx.2 hsum
      have hn := mul_lt_mul_of_pos_left hp (mul_pos hβ hb)
      rw [hbalance] at hn
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (sub_neg.2 hn)
  have hMono : StrictMonoOn f (Set.Ici s) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici s)
    · exact fun x hx => (hderiv x (hs.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : s < x := hx
      rw [(hderiv x (hs.trans hx')).deriv]
      have hp := Real.rpow_lt_rpow hs.le hx' hsum
      have hn := mul_lt_mul_of_pos_left hp (mul_pos hβ hb)
      rw [hbalance] at hn
      exact mul_pos (Real.rpow_pos_of_pos (hs.trans hx') _) (sub_pos.2 hn)
  have hstrict (x : ℝ) (hx : 0 < x) (hne : x ≠ s) : f s < f x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hAnti ⟨hx, hlt.le⟩ ⟨hs, le_rfl⟩ hlt
    · exact hMono (Set.mem_Ici.2 (le_refl s)) (Set.mem_Ici.2 hgt.le) hgt
  have hmin (x : ℝ) (hx : 0 < x) : f s ≤ f x := by
    rcases eq_or_ne x s with rfl | hne
    · exact le_rfl
    · exact (hstrict x hx hne).le
  refine ⟨hs, hmin, fun x hx heq => by_contra fun hne => (hstrict x hx hne).ne heq.symm,
    ?_, ?_⟩
  · intro R x hx hxR
    rcases le_or_gt s R with hsR | hsR
    · rw [min_eq_left hsR]
      exact hmin x hx
    · rw [min_eq_right hsR.le]
      exact hAnti.antitoneOn ⟨hx, hxR.trans hsR.le⟩ ⟨hx.trans_le hxR, hsR.le⟩ hxR
  · rw [Real.rpow_neg hs.le]
    calc
      a * (s ^ α)⁻¹ / (b * s ^ β) = a / (b * (s ^ α * s ^ β)) := by
        have h₁ := (Real.rpow_pos_of_pos hs α).ne'
        have h₂ := (Real.rpow_pos_of_pos hs β).ne'
        field_simp [hb.ne', h₁, h₂]
      _ = β / α := by
        rw [← Real.rpow_add hs, hsPow]
        field_simp [ha.ne', hb.ne', hα.ne', hβ.ne']

private theorem costH_terms (R cCell Mp eps cEval : ℝ) (d p : ℕ) {h : ℝ} (hh : 0 < h) :
    (R / h) ^ d * cCell = (R ^ d * cCell) * h ^ (-(d : ℝ)) ∧
    (Mp * h ^ p / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval =
      ((Mp / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval) * h ^ (2 * (p : ℝ)) := by
  constructor
  · rw [div_pow, Real.rpow_neg hh.le, Real.rpow_natCast, div_eq_mul_inv]
    ring
  · rw [show 2 * (p : ℝ) = (p : ℝ) * 2 by ring, Real.rpow_natCast_mul hh.le,
      Real.rpow_two, mul_div_right_comm, mul_pow]
    ring

private theorem costH_eq_powerCost (R cCell Mp eps cEval : ℝ) (d p : ℕ)
    {h : ℝ} (hh : 0 < h) :
    Cert.costH R cCell Mp eps cEval d p h =
      powerCost (R ^ d * cCell) ((Mp / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval)
        (d : ℝ) (2 * (p : ℝ)) h := by
  obtain ⟨h₁, h₂⟩ := costH_terms R cCell Mp eps cEval d p hh
  rw [Cert.costH, powerCost, h₁, h₂]

theorem work_ratio_h : Spec.work_ratio_h := by
  unfold Spec.work_ratio_h
  intro R cCell Mp eps cEval d p hR hc hM he hE hd hp
  let a := R ^ d * cCell
  let b := (Mp / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval
  let s := Cert.hStar R cCell Mp eps cEval d p
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hfR : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  obtain ⟨hs, hmin, hunique, _, hratio⟩ :=
    power_cost_optimum a b (d : ℝ) (2 * (p : ℝ)) (by dsimp [a]; positivity)
      (by dsimp [b]; positivity) hdR (by positivity)
  change 0 < s at hs
  have hcost {h : ℝ} (hh : 0 < h) :
      Cert.costH R cCell Mp eps cEval d p h = powerCost a b d (2 * (p : ℝ)) h :=
    costH_eq_powerCost R cCell Mp eps cEval d p hh
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro h hh
    rw [hcost hs, hcost hh]
    exact hmin h hh
  · intro h hh heq
    rw [hcost hh, hcost hs] at heq
    exact hunique h hh heq
  · obtain ⟨h₁, h₂⟩ := costH_terms R cCell Mp eps cEval d p hs
    change (R / s) ^ d * cCell / ((Mp * s ^ p / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval)
      = 2 * (p : ℝ) / (d : ℝ)
    rw [h₁, h₂]
    exact hratio

theorem work_ratio_clamp : Spec.work_ratio_clamp := by
  unfold Spec.work_ratio_clamp
  intro R cCell Mp eps cEval d p hR hc hM he hE hd hp h hh hhR
  let a := R ^ d * cCell
  let b := (Mp / (2 * (p.factorial : ℝ) * eps)) ^ 2 * cEval
  let s := Cert.hStar R cCell Mp eps cEval d p
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hfR : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  obtain ⟨hs, _, _, hclamp, _⟩ :=
    power_cost_optimum a b (d : ℝ) (2 * (p : ℝ)) (by dsimp [a]; positivity)
      (by dsimp [b]; positivity) hdR (by positivity)
  change 0 < s at hs
  have hpos : 0 < min s R := lt_min hs hR
  rw [costH_eq_powerCost R cCell Mp eps cEval d p hpos,
    costH_eq_powerCost R cCell Mp eps cEval d p hh]
  exact hclamp R h hh hhR

theorem work_ratio_N : Spec.work_ratio_N := by
  unfold Spec.work_ratio_N
  intro cCell A eps cEval d p hc hA he hE hd hp
  let a := A ^ 2 * cEval / (4 * eps ^ 2)
  let α := 2 * (p : ℝ) / (d : ℝ)
  let s := Cert.nStar cCell A eps cEval d p
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < α := by dsimp [α]; positivity
  have hsEq : s = powerMinimum a cCell α 1 := by
    unfold s Cert.nStar powerMinimum
    rw [one_mul]
    change (α * a / cCell) ^ ((d : ℝ) / ((d : ℝ) + 2 * (p : ℝ))) =
      (α * a / cCell) ^ (1 / (α + 1))
    congr 1
    dsimp [α]
    have hdp : 0 < (d : ℝ) + 2 * (p : ℝ) := by positivity
    field_simp [hdR.ne', hdp.ne']
    ring
  have hsample (x : ℝ) (hx : 0 < x) :
      (A * x ^ (-((p : ℝ) / (d : ℝ)))) ^ 2 * cEval / (4 * eps ^ 2) =
        a * x ^ (-α) := by
    have hexponent : -α = (-((p : ℝ) / (d : ℝ))) * 2 := by dsimp [α]; ring
    rw [hexponent, Real.rpow_mul hx.le, Real.rpow_two, mul_pow]
    dsimp [a]
    ring
  have hcost (x : ℝ) (hx : 0 < x) :
      Cert.costN cCell A eps cEval d p x = powerCost a cCell α 1 x := by
    rw [Cert.costN, hsample x hx, powerCost, Real.rpow_one]
    ring
  obtain ⟨hs, hmin, hunique, _, hratio⟩ :=
    power_cost_optimum a cCell α 1 (by dsimp [a]; positivity) hc hα zero_lt_one
  change 0 < powerMinimum a cCell α 1 at hs
  rw [← hsEq] at hs
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro x hx
    rw [hcost _ hs, hcost _ hx]
    simpa only [← hsEq] using hmin x hx
  · intro x hx heq
    rw [hcost _ hx, hcost _ hs] at heq
    change powerCost a cCell α 1 x = powerCost a cCell α 1 s at heq
    change x = s
    rw [hsEq] at heq ⊢
    exact hunique x hx heq
  · have hsamp : (A * s ^ (-((p : ℝ) / (d : ℝ)))) ^ 2 / (4 * eps ^ 2) * cEval =
        a * s ^ (-α) := by
      rw [div_mul_eq_mul_div, hsample s hs]
    change s * cCell / ((A * s ^ (-((p : ℝ) / (d : ℝ)))) ^ 2 / (4 * eps ^ 2) * cEval) = α
    rw [hsamp, mul_comm s cCell, hsEq]
    change cCell * powerMinimum a cCell α 1 / (a * powerMinimum a cCell α 1 ^ (-α)) = α
    calc
      _ = (a * powerMinimum a cCell α 1 ^ (-α) /
          (cCell * powerMinimum a cCell α 1))⁻¹ := (inv_div ..).symm
      _ = α := by
        have hr : a * powerMinimum a cCell α 1 ^ (-α) /
            (cCell * powerMinimum a cCell α 1) = 1 / α := by
          simpa only [Real.rpow_one] using hratio
        rw [hr, one_div, inv_inv]

end CascadeVNext.CertAllocation

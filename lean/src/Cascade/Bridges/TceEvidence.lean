import Cascade.Specs.EnginePhase2Spec
import Mathlib.Order.Interval.Set.Union

/-! # TCE evidence

The weighted-cloud identity for frozen SMC, the resampling and tempering identities,
and the independence requirement for production importance sampling.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext
namespace Smc

variable {E : Type*} [MeasurableSpace E] {N P : ℕ}

private lemma measurable_avg {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (avg (N := N) f) := by
  change Measurable (fun x : Fin N → E => (∑ i, f (x i)) / (N : ℝ≥0∞))
  simp only [div_eq_mul_inv]
  exact (Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_pi_apply i)).mul_const _

private lemma lintegral_div_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    (∫⁻ x, f x / (n : ℝ≥0∞) ∂μ) = (∫⁻ x, f x ∂μ) / (n : ℝ≥0∞) := by
  simpa only [div_eq_mul_inv] using lintegral_mul_const (μ := μ) ((n : ℝ≥0∞)⁻¹) hf

private lemma lintegral_avg (μ : Measure (Fin N → E)) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y, avg f y ∂μ) = (∑ i, ∫⁻ y, f (y i) ∂μ) / (N : ℝ≥0∞) := by
  have hm (i : Fin N) : Measurable (fun y : Fin N → E => f (y i)) :=
    hf.comp (measurable_pi_apply i)
  unfold avg
  rw [lintegral_div_nat μ (Finset.measurable_fun_sum Finset.univ fun i _ => hm i) N,
    lintegral_finsetSum Finset.univ (fun i _ => hm i)]

private lemma repeated_mean (n : ℕ) (hn : 0 < n) (a : ℝ≥0∞) :
    (∑ _ : Fin n, a) / (n : ℝ≥0∞) = a := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    mul_comm (n : ℝ≥0∞) a, div_eq_mul_inv,
    ENNReal.mul_inv_cancel_right hn0 (ENNReal.natCast_ne_top n)]

private def WeightedCloud (μ : Measure ((Fin N → E) × ℝ≥0∞)) (γ : Measure E) : Prop :=
  ∀ f : E → ℝ≥0∞, Measurable f →
    ∫⁻ p, p.2 * avg f p.1 ∂μ = ∫⁻ z, f z ∂γ

private def mutationMean (mv : Fin P → Kernel E E) (f : E → ℝ≥0∞)
    (x : E) : ℝ≥0∞ :=
  (∑ p, ∫⁻ y, f y ∂mv p x) / (P : ℝ≥0∞)

private lemma measurable_mutationMean (mv : Fin P → Kernel E E) {f : E → ℝ≥0∞}
    (hf : Measurable f) : Measurable (mutationMean mv f) := by
  change Measurable (fun x => (∑ p, ∫⁻ y, f y ∂mv p x) / (P : ℝ≥0∞))
  simp only [div_eq_mul_inv]
  exact (Finset.measurable_fun_sum _ fun p _ =>
    (Measure.measurable_lintegral hf).comp (mv p).measurable).mul_const _

private lemma lintegral_mutationMean (γ : Measure E)
    (mv : Fin P → Kernel E E) (hP : 0 < P) (hInv : ∀ p, (mv p).Invariant γ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, mutationMean mv f z ∂γ = ∫⁻ z, f z ∂γ := by
  have hm (p : Fin P) : Measurable (fun z => ∫⁻ y, f y ∂mv p z) :=
    (Measure.measurable_lintegral hf).comp (mv p).measurable
  unfold mutationMean
  rw [lintegral_div_nat γ (Finset.measurable_fun_sum _ fun p _ => hm p),
    lintegral_finsetSum _ (fun p _ => hm p)]
  have he (p : Fin P) : (∫⁻ z, ∫⁻ y, f y ∂mv p z ∂γ) = ∫⁻ z, f z ∂γ := by
    rw [← Measure.lintegral_bind (mv p).aemeasurable hf.aemeasurable]
    exact congrArg (fun m => ∫⁻ z, f z ∂m) (hInv p).def
  simp_rw [he]
  exact repeated_mean P hP _

private lemma step_weightedCloud
    (μ : Measure ((Fin N → E) × ℝ≥0∞)) [SFinite μ]
    (γ : Measure E) (s : Stage E N P) (hs : s.Valid γ)
    (hP : 0 < P) (hμ : WeightedCloud μ γ) :
    WeightedCloud (step s μ) (γ.withDensity s.G) := by
  let _ : IsMarkovKernel s.κ := hs.2.1
  intro f hf
  have hmap : Measurable (fun p : ((Fin N → E) × ℝ≥0∞) × (Fin N → E) =>
      (p.2, p.1.2 * avg s.G p.1.1)) :=
    measurable_snd.prodMk
      ((measurable_snd.comp measurable_fst).mul
        ((measurable_avg hs.1).comp (measurable_fst.comp measurable_fst)))
  have ht : Measurable (fun p : (Fin N → E) × ℝ≥0∞ => p.2 * avg f p.1) :=
    measurable_snd.mul ((measurable_avg hf).comp measurable_fst)
  have hcomp : Measurable (fun p : ((Fin N → E) × ℝ≥0∞) × (Fin N → E) =>
      (p.1.2 * avg s.G p.1.1) * avg f p.2) := ht.comp hmap
  unfold step
  rw [lintegral_map ht hmap]
  change (∫⁻ p, (p.1.2 * avg s.G p.1.1) * avg f p.2 ∂(μ ⊗ₘ s.κ.comap Prod.fst measurable_fst)) = _
  rw [Measure.lintegral_compProd hcomp]
  calc
    _ = ∫⁻ p, p.2 * avg (fun z => s.G z * mutationMean s.mv f z) p.1 ∂μ := by
      apply lintegral_congr
      intro p
      change (∫⁻ y, (p.2 * avg s.G p.1) * avg f y ∂s.κ p.1) = _
      rw [lintegral_const_mul _ (measurable_avg hf), mul_assoc]
      congr 1
      calc
        _ = ((∑ j, s.G (p.1 j)) * ∫⁻ y, avg f y ∂s.κ p.1) / (N : ℝ≥0∞) := by
          change ((∑ j, s.G (p.1 j)) / (N : ℝ≥0∞)) *
            (∫⁻ y, avg f y ∂s.κ p.1) = _
          simp only [div_eq_mul_inv]
          ac_rfl
        _ = _ := congrArg (fun a => a / (N : ℝ≥0∞)) (hs.2.2.2 p.1 f hf)
    _ = ∫⁻ z, s.G z * mutationMean s.mv f z ∂γ :=
      hμ _ (hs.1.mul (measurable_mutationMean s.mv hf))
    _ = ∫⁻ z, mutationMean s.mv f z ∂(γ.withDensity s.G) := by
      simpa only [Pi.mul_apply] using
        (lintegral_withDensity_eq_lintegral_mul γ hs.1 (measurable_mutationMean s.mv hf)).symm
    _ = ∫⁻ z, f z ∂(γ.withDensity s.G) :=
      lintegral_mutationMean _ s.mv hP hs.2.2.1 hf

private lemma fold_weightedCloud (stages : List (Stage E N P))
    (μ : Measure ((Fin N → E) × ℝ≥0∞)) [SFinite μ]
    (γ : Measure E) (hP : 0 < P) (hμ : WeightedCloud μ γ)
    (hs : ValidLadder γ stages) :
    WeightedCloud (stages.foldl (fun ν s => step s ν) μ) (flow γ stages) := by
  induction stages generalizing μ γ with
  | nil => exact hμ
  | cons s rest ih =>
    obtain ⟨hstage, hrest⟩ := hs
    let _ : IsMarkovKernel s.κ := hstage.2.1
    have : SFinite (step s μ) := by unfold step; infer_instance
    exact ih (step s μ) (γ.withDensity s.G) (step_weightedCloud μ γ s hstage hP hμ) hrest

end Smc

theorem smc_frozen_feynman_kac : Spec2.smc_frozen_feynman_kac := by
  intro E _ N P q0 init _ stages _ hP hinit hs
  have hmap : Measurable (fun x : Fin N → E => (x, (1 : ℝ≥0∞))) :=
    measurable_id.prodMk measurable_const
  have hbase : Smc.WeightedCloud (init.map fun x => (x, 1)) q0 := by
    intro f hf
    have ht : Measurable (fun p : (Fin N → E) × ℝ≥0∞ => p.2 * Smc.avg f p.1) :=
      measurable_snd.mul ((Smc.measurable_avg hf).comp measurable_fst)
    rw [lintegral_map ht hmap]
    simpa only [one_mul] using hinit f hf
  exact Smc.fold_weightedCloud stages _ q0 hP hbase hs

theorem smc_frozen_unbiased : Spec2.smc_frozen_unbiased := by
  intro E _ N P q0 init _ stages hN hP hinit hs
  have h := smc_frozen_feynman_kac q0 init stages hN hP hinit hs (fun _ => 1) measurable_const
  simpa only [Smc.avg, Smc.repeated_mean N hN, mul_one, lintegral_const, one_mul] using h

theorem smc_init_iid : Spec2.smc_init_iid := by
  intro E _ N q0 _ hN f hf
  rw [Smc.lintegral_avg _ hf]
  have h (i : Fin N) :
      ∫⁻ y : Fin N → E, f (y i) ∂(Measure.pi fun _ : Fin N => q0) = ∫⁻ y, f y ∂q0 :=
    (measurePreserving_eval (fun _ : Fin N => q0) i).lintegral_comp hf
  simp_rw [h]
  exact Smc.repeated_mean N hN _

theorem resample_move_of_marginals : Spec2.resample_move_of_marginals := by
  intro E _ N M P G mv κ e A _ hslot hmass x f hf
  have hN : N = M * P := by simpa using (Fintype.card_congr e).symm
  by_cases hM : M = 0
  · have hzero : N = 0 := by simp [hN, hM]
    subst hzero
    simp
  have hcast : (N : ℝ≥0∞) = (M : ℝ≥0∞) * P := by exact_mod_cast hN
  let K (p : Fin P) (j : Fin N) := ∫⁻ z, f z ∂mv p (x j)
  have he :
      (∑ i, ∫⁻ y : Fin N → E, f (y i) ∂κ x) =
        ∑ j, (∑ m, A x m j) * (∑ p, K p j) := by
    calc
      _ = ∑ mp : Fin M × Fin P, ∫⁻ y : Fin N → E, f (y (e mp)) ∂κ x :=
        (e.sum_comp _).symm
      _ = ∑ m, ∑ p, ∑ j, A x m j * K p j := by
        rw [Fintype.sum_prod_type]
        have htest (m : Fin M) (p : Fin P) :
            (∫⁻ y : Fin N → E, f (y (e (m, p))) ∂κ x) =
              ∑ j, A x m j * K p j := hslot x m p f hf
        simp only [htest]
      _ = ∑ m, ∑ j, A x m j * (∑ p, K p j) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
  let S := ∑ i, G (x i)
  change S * (∫⁻ y, Smc.avg f y ∂κ x) = ∑ j, G (x j) * ((∑ p, K p j) / (P : ℝ≥0∞))
  calc
    _ = (S * ∑ j, (∑ m, A x m j) * (∑ p, K p j)) / (N : ℝ≥0∞) := by
      rw [Smc.lintegral_avg _ hf, he]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = ((M : ℝ≥0∞) * ∑ j, G (x j) * (∑ p, K p j)) / (N : ℝ≥0∞) := by
      rw [Finset.mul_sum _ _ S, Finset.mul_sum _ _ (M : ℝ≥0∞)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hmass x j, mul_assoc]
    _ = (∑ j, G (x j) * (∑ p, K p j)) / (P : ℝ≥0∞) := by
      rw [hcast, ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hM) (ENNReal.natCast_ne_top M)]
    _ = _ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv, mul_assoc]

namespace Smc

private lemma systematic_interval {M : ℕ} (hM : 0 < (M : ℝ)) (a b : ℝ) (k : ℕ) :
    volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ (u + k) / M ∈ Set.Ico a b} =
      volume (Set.Ico (k : ℝ) (k + 1) ∩ Set.Ico (a * M) (b * M)) := by
  have he : {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ (u + k) / M ∈ Set.Ico a b} =
      (fun u : ℝ => u + (k : ℝ)) ⁻¹' (Set.Ico (k : ℝ) (k + 1) ∩ Set.Ico (a * M) (b * M)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico,
      le_div_iff₀ hM, div_lt_iff₀ hM]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      exact ⟨⟨by linarith, by linarith⟩, h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      exact ⟨⟨by linarith, by linarith⟩, h⟩
  rw [he]
  exact measure_preimage_add_right volume (k : ℝ) _

private lemma consecutive_intervals (M : ℕ) (c d : ℝ) (hc : 0 ≤ c) (hd : d ≤ M) :
    (⋃ k ∈ Finset.range M, Set.Ico (k : ℝ) (k + 1) ∩ Set.Ico c d) = Set.Ico c d := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right
  · intro x hx
    have hxM : x ∈ Set.Ico ((0 : ℕ) : ℝ) (M : ℝ) :=
      ⟨(by simpa using hc.trans hx.1), hx.2.trans_le hd⟩
    have h := Ico_subset_biUnion_Ico M (fun k : ℕ => (k : ℝ)) hxM
    simp only [Set.mem_iUnion] at h ⊢
    obtain ⟨k, hk, hxk⟩ := h
    exact ⟨k, hk, by simpa only [Nat.cast_add, Nat.cast_one, Set.mem_inter_iff] using And.intro hxk hx⟩

private lemma disjoint_intervals (M : ℕ) (c d : ℝ) :
    (↑(Finset.range M) : Set ℕ).PairwiseDisjoint
      (fun k => Set.Ico (k : ℝ) (k + 1) ∩ Set.Ico c d) := by
  intro i _ j _ hij
  have hdis {m n : ℕ} (hlt : m < n) :
      Disjoint (Set.Ico (m : ℝ) (m + 1) ∩ Set.Ico c d)
        (Set.Ico (n : ℝ) (n + 1) ∩ Set.Ico c d) := by
    have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    exact Set.disjoint_left.mpr fun _ hm hn => (hm.1.2.trans_le hle).not_ge hn.1.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact hdis h
  · exact (hdis h).symm

end Smc

theorem systematic_expected_offspring : Spec2.systematic_expected_offspring := by
  intro M a b hM ha _ hb
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  simp_rw [Smc.systematic_interval hp a b]
  rw [← measure_biUnion_finset (Smc.disjoint_intervals M (a * M) (b * M))
    (fun _ _ => measurableSet_Ico.inter measurableSet_Ico),
    Smc.consecutive_intervals M _ _ (mul_nonneg ha hp.le)
      (by simpa using mul_le_mul_of_nonneg_right hb hp.le),
    Real.volume_Ico]
  congr 1
  ring

namespace Smc

variable {E : Type*} [MeasurableSpace E] {N P : ℕ}

private lemma flow_withDensity_pow (q0 : Measure E) (w : E → ℝ≥0∞) (hw : Measurable w)
    (stages : List (Stage E N P)) (incs : List ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hi : ∀ d ∈ incs, 0 ≤ d)
    (he : stages.map (fun s => s.G) = incs.map (fun (d : ℝ) (x : E) => w x ^ d)) :
    flow (q0.withDensity fun x => w x ^ c) stages = q0.withDensity fun x => w x ^ (c + incs.sum) := by
  have hm (r : ℝ) : Measurable (fun x => w x ^ r) :=
    ENNReal.continuous_rpow_const.measurable.comp hw
  induction stages generalizing incs c with
  | nil =>
    cases incs with
    | nil => simp [flow]
    | cons d ds => simp at he
  | cons s rest ih =>
    cases incs with
    | nil => simp at he
    | cons d ds =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨hG, htail⟩ := he
      have hd : 0 ≤ d := hi d (by simp)
      have hdensity : (q0.withDensity fun x => w x ^ c).withDensity s.G =
          q0.withDensity (fun x => w x ^ (c + d)) := by
        rw [hG, ← withDensity_mul q0 (hm c) (hm d)]
        congr 1
        funext x
        exact (ENNReal.rpow_add_of_nonneg c d hc hd).symm
      change flow ((q0.withDensity fun x => w x ^ c).withDensity s.G) rest = _
      rw [hdensity, ih ds (c + d) (add_nonneg hc hd)
        (fun r hr => hi r (List.mem_cons_of_mem _ hr)) htail, List.sum_cons, add_assoc]

end Smc

theorem tempered_flow : Spec2.tempered_flow := by
  intro E _ N P q0 w stages incs hw hi he
  have h := Smc.flow_withDensity_pow q0 w hw stages incs 0 le_rfl hi he
  have hzero : (fun x => w x ^ (0 : ℝ)) = (1 : E → ℝ≥0∞) :=
    funext fun _ => ENNReal.rpow_zero
  rwa [hzero, withDensity_one, zero_add] at h

theorem smc_tempered_unbiased : Spec2.smc_tempered_unbiased := by
  intro E _ N P q0 init _ w stages incs hN hP hinit hvalid hw hi he
  have h := smc_frozen_unbiased q0 init stages hN hP hinit hvalid
  rw [tempered_flow q0 w stages incs hw hi he, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact ⟨h, fun hone => by simpa only [hone, ENNReal.rpow_one] using h⟩

theorem island_mean_unbiased : Spec2.island_mean_unbiased := by
  intro Ω _ μ I Zi Z hI hm hZ
  rw [Smc.lintegral_div_nat μ (Finset.measurable_fun_sum _ fun i _ => hm i),
    lintegral_finsetSum _ (fun i _ => hm i)]
  simp_rw [hZ]
  exact Smc.repeated_mean I hI Z

theorem island_log_mean : Spec2.island_log_mean := by
  intro I lz hI
  have hsum : 0 < ∑ i, exp (lz i) :=
    Finset.sum_pos (fun i _ => exp_pos (lz i)) ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  rw [Real.exp_sub, Real.exp_log hsum, Real.exp_log (Nat.cast_pos.mpr hI)]

namespace Smc

private lemma production_coefficient_sum {Pl : Type*} (A : Set Pl) (nMax : ℕ)
    (size : Pl → ℕ) (s : Pl) (hs : 1 ≤ size s ∧ size s ≤ nMax) :
    (∑ i : Fin nMax, A.indicator
      (fun t => if (i : ℕ) < size t then (size t : ℝ≥0∞)⁻¹ else 0) s)
      = A.indicator (fun _ => (1 : ℝ≥0∞)) s := by
  classical
  by_cases hA : s ∈ A
  · simp only [Set.indicator_of_mem hA]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
      min_eq_right hs.2, ENNReal.mul_inv_cancel]
    · exact_mod_cast (Nat.ne_of_gt hs.1)
    · exact ENNReal.natCast_ne_top _
  · simp [hA]

end Smc

theorem depth0_fresh_unbiased : Spec2.depth0_fresh_unbiased := by
  classical
  intro Ω Pl E _ _ _ μ _ q0 w pilot nMax X size A hw hp hX hs hA hlaw hind hsize
  let c (i : Fin nMax) :=
    A.indicator (fun t => if (i : ℕ) < size t then (size t : ℝ≥0∞)⁻¹ else 0)
  have hc (i : Fin nMax) : Measurable (c i) := by
    have hm : MeasurableSet {s | (i : ℕ) < size s} :=
      hs (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | (i : ℕ) < n})
    exact (Measurable.ite hm ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp hs)
      measurable_const).indicator hA
  have hx (i : Fin nMax) : (∫⁻ ω, w (X i ω) ∂μ) = ∫⁻ z, w z ∂q0 := by
    rw [← lintegral_map hw (hX i), hlaw i]
  have hpoint (ω : Ω) : (pilot ⁻¹' A).indicator
      (fun ω => (∑ i : Fin nMax, if (i : ℕ) < size (pilot ω) then w (X i ω) else 0)
        / (size (pilot ω) : ℝ≥0∞)) ω = ∑ i, c i (pilot ω) * w (X i ω) := by
    by_cases h : pilot ω ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ pilot ⁻¹' A from h), div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < size (pilot ω) <;> simp [c, h, hi, mul_comm]
    · simp [c, h]
  rw [← lintegral_indicator (hp hA)]
  simp_rw [hpoint]
  have hterm (i : Fin nMax) : Measurable (fun ω => c i (pilot ω) * w (X i ω)) :=
    ((hc i).comp hp).mul (hw.comp (hX i))
  rw [lintegral_finsetSum Finset.univ (fun i _ => hterm i)]
  have he (i : Fin nMax) : (∫⁻ ω, c i (pilot ω) * w (X i ω) ∂μ) =
      (∫⁻ ω, c i (pilot ω) ∂μ) * (∫⁻ z, w z ∂q0) := by
    rw [← hx i]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hc i).comp hp) (hw.comp (hX i)) ((hind i).comp (hc i) hw)
  simp_rw [he]
  have hpterm (i : Fin nMax) : Measurable (fun ω => c i (pilot ω)) := (hc i).comp hp
  rw [← Finset.sum_mul, ← lintegral_finsetSum Finset.univ (fun i _ => hpterm i)]
  have hsum (ω : Ω) : (∑ i, c i (pilot ω)) =
      (pilot ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Smc.production_coefficient_sum A nMax size (pilot ω) (hsize (pilot ω))
  simp_rw [hsum]
  rw [lintegral_indicator_const (hp hA) 1, one_mul, mul_comm]

namespace Smc

private def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance coin_probability : IsProbabilityMeasure coin := by
  constructor
  simpa only [coin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    using ENNReal.add_halves 1

private def coinWeight (x : Bool) : ℝ≥0∞ := if x then 2 else 0

private lemma coin_true : coin {true} = 1 / 2 := by
  simp [coin, smul_eq_mul]

private lemma coin_half_mul_two : (1 / 2 : ℝ≥0∞) * 2 = 1 :=
  ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma coin_mean : ∫⁻ x, coinWeight x ∂coin = 1 := by
  rw [coin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  change (1 / 2 : ℝ≥0∞) * 2 + (1 / 2 : ℝ≥0∞) * 0 = 1
  rw [mul_zero, add_zero, coin_half_mul_two]

private lemma coin_selected : ∫⁻ x in {true}, coinWeight x ∂coin = 1 := by
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, coin_true]
  exact coin_half_mul_two

private def witnessWeight (b : Bool) : ℝ≥0∞ := if b then 1 else 0

private def witnessCloud (x : Fin 2 → Bool) : Fin 2 → Bool := fun _ => x 0 || x 1

private lemma witnessCloud_measurable : Measurable witnessCloud := measurable_of_finite _

private def witnessStage : Stage Bool 2 1 where
  G := witnessWeight
  mv := fun _ => Kernel.id
  κ := Kernel.deterministic witnessCloud witnessCloud_measurable

private lemma witness_valid : witnessStage.Valid coin := by
  refine ⟨measurable_of_finite _, by unfold witnessStage; infer_instance, ?_, ?_⟩
  · intro p
    change (coin.withDensity witnessWeight).bind Measure.dirac = coin.withDensity witnessWeight
    exact Measure.bind_dirac
  · intro x f hf
    change (∑ j, witnessWeight (x j)) *
        (∫⁻ y, avg f y ∂Kernel.deterministic witnessCloud witnessCloud_measurable x) =
      ∑ j, witnessWeight (x j) * ((∑ _ : Fin 1, ∫⁻ z, f z ∂Kernel.id (x j)) / (1 : ℝ≥0∞))
    rw [Kernel.lintegral_deterministic' witnessCloud_measurable (measurable_avg hf)]
    have havg : avg f (witnessCloud x) = f (x 0 || x 1) :=
      repeated_mean 2 (by decide) _
    rw [havg]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Kernel.lintegral_id, div_one]
    generalize x 0 = b₀
    generalize x 1 = b₁
    cases b₀ <;> cases b₁ <;> simp [witnessWeight]
    rw [add_mul, one_mul]

end Smc

theorem depth0_pilot_reuse_biased : Spec2.depth0_pilot_reuse_biased := by
  refine ⟨Smc.coin, inferInstance, Smc.coinWeight, {true}, Smc.coin_mean, ?_, ?_⟩
  · rw [Smc.coin_true]
    exact (ENNReal.half_pos one_ne_zero).ne'
  · rw [Smc.coin_selected, Smc.coin_true, one_mul, one_div]
    exact ENNReal.one_half_lt_one.ne'

theorem completion_conditioning_biased : Spec2.completion_conditioning_biased := by
  refine ⟨Smc.coin, inferInstance, Smc.coinWeight, {true}, Smc.coin_mean, ?_, ?_⟩
  · rw [Smc.coin_true]
    exact (ENNReal.half_pos one_ne_zero).ne'
  · rw [Smc.coin_selected, Smc.coin_true, one_div, one_div, inv_inv]
    exact ENNReal.one_lt_two.ne'

theorem smc_valid_ladder_witness : Spec2.smc_valid_ladder_witness := by
  refine ⟨Smc.coin, inferInstance, Smc.witnessStage, ⟨Smc.witness_valid, trivial⟩, ?_⟩
  exact one_ne_zero

end CascadeVNext

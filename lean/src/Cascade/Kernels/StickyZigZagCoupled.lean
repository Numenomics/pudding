import Cascade.Specs.Milestone5Spec
import Cascade.Kernels.StickyZigZag

/-!
# Milestone 5, Slice 2: Coupled `d`-Dimensional Sticky Zig-Zag Generator Invariance

Proves Target 5 from `Cascade.Milestone5Spec`:
`coupledStickyZigZagGeneratorInvariant` — generator invariance of the coupled
`(d + 1)`-dimensional Preconditioned Sticky Zig-Zag PDMP against the true product
spike-and-slab measure `spikeSlabProd κ = Measure.pi (fun i => volume + κ_i⁻¹ • δ_0)`
via `Measure.pi` Fubini disintegration (`measurePreserving_piFinSuccAbove`) and
reduction of each 1D coordinate slice to `Cascade.StickyZigZag.stickyZigZag1DGeneratorInvariant`.
-/

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cascade.StickyZigZagCoupled

/-! ### Measure-theoretic properties of `spikeSlab1D` and `spikeSlabProd` -/

private lemma spikeSlab1D_Icc_lt_top (κi a b : ℝ) :
    spikeSlab1D κi (Set.Icc a b) < ⊤ := by
  unfold spikeSlab1D
  rw [add_apply, smul_apply, smul_eq_mul]
  apply ENNReal.add_lt_top.mpr
  refine ⟨?_, ?_⟩
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    calc Measure.dirac (0 : ℝ) (Set.Icc a b)
        ≤ Measure.dirac (0 : ℝ) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top

private lemma spikeSlab1D_sigmaFinite (κi : ℝ) : SigmaFinite (spikeSlab1D κi) := by
  refine ⟨⟨{
    set := fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)
    set_mem := fun _ => Set.mem_univ _
    finite := fun n => spikeSlab1D_Icc_lt_top κi (-(n : ℝ)) (n : ℝ)
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      refine ⟨n, ?_, ?_⟩
      · have := neg_abs_le x
        linarith
      · exact le_trans (le_abs_self x) hn
  }⟩⟩

private lemma spikeSlabProd_box_lt_top {d : ℕ} (κ : Fin d → ℝ) (R : ℝ) :
    spikeSlabProd κ (Set.univ.pi fun _ : Fin d => Set.Icc (-R) R) < ⊤ := by
  have : ∀ j : Fin d, SigmaFinite (spikeSlab1D (κ j)) := fun j => spikeSlab1D_sigmaFinite (κ j)
  unfold spikeSlabProd
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun j _ => spikeSlab1D_Icc_lt_top (κ j) (-R) R)

/-! ### Coordinate insertion helpers on `Fin (d + 1)` -/

private lemma continuous_insertNth {d : ℕ} (i : Fin (d + 1)) (xRest : Vec d) :
    Continuous (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) i t xRest) := by
  refine continuous_pi (fun j => ?_)
  by_cases hji : j = i
  · subst hji
    simp only [Fin.insertNth_apply_same]
    exact continuous_id
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp only [Fin.insertNth_apply_succAbove]
    exact continuous_const

private lemma update_insertNth {d : ℕ} {α : Type*} (i : Fin (d + 1))
    (t u : α) (xRest : Fin d → α) :
    Function.update (Fin.insertNth (α := fun _ => α) i t xRest) i u =
      Fin.insertNth (α := fun _ => α) i u xRest := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp

private lemma stickyOctant_insertNth {d : ℕ} (i : Fin (d + 1))
    (t : ℝ) (xRest : Vec d) (b : Bool) (σRest : Fin d → Bool) :
    (fun j : Fin (d + 1) =>
      if Fin.insertNth (α := fun _ => ℝ) i t xRest j = 0
      then !(Fin.insertNth (α := fun _ => Bool) i b σRest j)
      else decide (0 ≤ Fin.insertNth (α := fun _ => ℝ) i t xRest j)) =
      Fin.insertNth (α := fun _ => Bool) i (if t = 0 then !b else decide (0 ≤ t))
        (fun k : Fin d => if xRest k = 0 then !(σRest k) else decide (0 ≤ xRest k)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp

/-! ### Measurability, support, and integrability of the coupled integrand -/

private def coupledIntegrand {d : ℕ} (s κ : Fin (d + 1) → ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) (x : Vec (d + 1)) : ℝ :=
  coupledStickyCoordAction s κ gradU f df i x σ * Real.exp (-U x)

private lemma measurable_octant {d : ℕ} (σ : Fin (d + 1) → Bool) :
    Measurable (fun x : Vec (d + 1) =>
      fun j : Fin (d + 1) => if x j = 0 then !(σ j) else decide (0 ≤ x j)) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  have hzero : MeasurableSet {x : Vec (d + 1) | x j = 0} :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hcond : MeasurableSet {x : Vec (d + 1) | (0 : ℝ) ≤ x j} :=
    measurableSet_le measurable_const (measurable_pi_apply j)
  have hdec : Measurable (fun x : Vec (d + 1) => decide (0 ≤ x j)) := by
    have hfun : (fun x : Vec (d + 1) => decide (0 ≤ x j)) =
        fun x => if 0 ≤ x j then true else false := by
      funext x
      by_cases hx : 0 ≤ x j <;> simp [hx]
    rw [hfun]
    exact Measurable.ite hcond measurable_const measurable_const
  exact Measurable.ite hzero measurable_const hdec

private lemma measurable_comp_octant {d : ℕ} (σ : Fin (d + 1) → Bool)
    (F : Vec (d + 1) → (Fin (d + 1) → Bool) → ℝ)
    (hF : ∀ q, Measurable (fun x => F x q)) :
    Measurable (fun x : Vec (d + 1) =>
      F x (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j))) := by
  have heq : (fun x : Vec (d + 1) =>
        F x (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j))) =
      fun x => ∑ q' : Fin (d + 1) → Bool,
        if (fun j : Fin (d + 1) => if x j = 0 then !(σ j) else decide (0 ≤ x j)) = q'
        then F x q' else 0 := by
    funext x
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ (fun q' _ => ?_)
  have hset : MeasurableSet
      {x : Vec (d + 1) | (fun j : Fin (d + 1) => if x j = 0 then !(σ j) else decide (0 ≤ x j)) = q'} :=
    measurableSet_eq_fun (measurable_octant σ) measurable_const
  exact Measurable.ite hset (hF q') measurable_const

private lemma coupledIntegrand_measurable {d : ℕ} (s κ : Fin (d + 1) → ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (hUCont : Continuous U) (hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) :
    Measurable (coupledIntegrand s κ U gradU f df i σ) := by
  unfold coupledIntegrand coupledStickyCoordAction
  have hBranchZero : Measurable (fun x : Vec (d + 1) =>
      s i * κ i *
        (f x σ (Function.update (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)) i (σ i)) -
         f x σ (Function.update (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)) i (!(σ i))))) := by
    refine measurable_comp_octant σ
      (fun x q => s i * κ i *
        (f x σ (Function.update q i (σ i)) - f x σ (Function.update q i (!(σ i))))) (fun q => ?_)
    exact (((hfCont σ _).measurable).sub ((hfCont σ _).measurable)).const_mul (s i * κ i)
  have hBranchNonzero : Measurable (fun x : Vec (d + 1) =>
      (if σ i then s i else -(s i)) *
        df i x σ (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)) +
      max 0 ((if σ i then s i else -(s i)) * gradU x i) *
        (f x (Function.update σ i (!(σ i)))
            (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)) -
         f x σ (fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)))) := by
    refine measurable_comp_octant σ
      (fun x q =>
        (if σ i then s i else -(s i)) * df i x σ q +
        max 0 ((if σ i then s i else -(s i)) * gradU x i) *
          (f x (Function.update σ i (!(σ i))) q - f x σ q)) (fun q => ?_)
    have h1 : Measurable (fun x => (if σ i then s i else -(s i)) * df i x σ q) :=
      ((hdfCont i σ q).measurable).const_mul _
    have h2 : Measurable (fun x => max 0 ((if σ i then s i else -(s i)) * gradU x i)) :=
      measurable_const.max (((hGradCont i).measurable).const_mul _)
    have h3 : Measurable (fun x => f x (Function.update σ i (!(σ i))) q - f x σ q) :=
      ((hfCont _ q).measurable).sub ((hfCont σ q).measurable)
    exact h1.add (h2.mul h3)
  have hCond : MeasurableSet {x : Vec (d + 1) | x i = 0} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hAct : Measurable (fun x : Vec (d + 1) => coupledStickyCoordAction s κ gradU f df i x σ) :=
    Measurable.ite hCond hBranchZero hBranchNonzero
  exact hAct.mul (Real.continuous_exp.comp hUCont.neg).measurable

private lemma coupledIntegrand_eq_zero_of_exists_ge {d : ℕ} (s κ : Fin (d + 1) → ℝ) (R : ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hSupp : ∀ x σ q, (∃ j, R ≤ |x j|) → f x σ q = 0 ∧ ∀ i, df i x σ q = 0)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) (x : Vec (d + 1))
    (hx : ∃ j, R ≤ |x j|) :
    coupledIntegrand s κ U gradU f df i σ x = 0 := by
  unfold coupledIntegrand coupledStickyCoordAction
  dsimp only
  by_cases h0 : x i = 0
  · simp only [h0, ↓reduceIte]
    rw [(hSupp x σ _ hx).1, (hSupp x σ _ hx).1]
    ring
  · simp only [h0, ↓reduceIte]
    rw [(hSupp x σ _ hx).2 i, (hSupp x _ _ hx).1, (hSupp x σ _ hx).1]
    ring

private lemma exists_continuous_bound_coupledIntegrand {d : ℕ} (s κ : Fin (d + 1) → ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (hUCont : Continuous U) (hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) :
    ∃ B : Vec (d + 1) → ℝ, Continuous B ∧
      ∀ x, ‖coupledIntegrand s κ U gradU f df i σ x‖ ≤ B x := by
  let b0 : (Fin (d + 1) → Bool) → Vec (d + 1) → ℝ := fun q x =>
    (s i * κ i *
      (f x σ (Function.update q i (σ i)) - f x σ (Function.update q i (!(σ i))))) *
      Real.exp (-U x)
  let b1 : (Fin (d + 1) → Bool) → Vec (d + 1) → ℝ := fun q x =>
    ((if σ i then s i else -(s i)) * df i x σ q +
      max 0 ((if σ i then s i else -(s i)) * gradU x i) *
        (f x (Function.update σ i (!(σ i))) q - f x σ q)) *
      Real.exp (-U x)
  refine ⟨fun x => ∑ q : Fin (d + 1) → Bool, (|b0 q x| + |b1 q x|), ?_, ?_⟩
  · have hterm : ∀ q : Fin (d + 1) → Bool, Continuous (fun x => |b0 q x| + |b1 q x|) := by
      intro q
      have hb0 : Continuous (b0 q) := by
        refine Continuous.mul ?_ (Real.continuous_exp.comp hUCont.neg)
        exact continuous_const.mul ((hfCont σ _).sub (hfCont σ _))
      have hb1 : Continuous (b1 q) := by
        refine Continuous.mul ?_ (Real.continuous_exp.comp hUCont.neg)
        have h1 : Continuous (fun x => (if σ i then s i else -(s i)) * df i x σ q) :=
          continuous_const.mul (hdfCont i σ q)
        have h2 : Continuous (fun x => max 0 ((if σ i then s i else -(s i)) * gradU x i)) :=
          continuous_const.max (continuous_const.mul (hGradCont i))
        have h3 : Continuous (fun x => f x (Function.update σ i (!(σ i))) q - f x σ q) :=
          (hfCont _ q).sub (hfCont σ q)
        exact h1.add (h2.mul h3)
      exact hb0.abs.add hb1.abs
    have hsum : ∀ s : Finset (Fin (d + 1) → Bool),
        Continuous (fun x => ∑ q ∈ s, (|b0 q x| + |b1 q x|)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have hstep : (fun x => ∑ q ∈ Finset.cons a s ha, (|b0 q x| + |b1 q x|)) =
            fun x => (|b0 a x| + |b1 a x|) + ∑ q ∈ s, (|b0 q x| + |b1 q x|) := by
          funext x
          exact Finset.sum_cons ha
        rw [hstep]
        exact (hterm a).add ih
    exact hsum Finset.univ
  · intro x
    let q0 : Fin (d + 1) → Bool := fun j => if x j = 0 then !(σ j) else decide (0 ≤ x j)
    have hnonneg : ∀ q : Fin (d + 1) → Bool, 0 ≤ |b0 q x| + |b1 q x| :=
      fun q => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hmem : |b0 q0 x| + |b1 q0 x| ≤ ∑ q : Fin (d + 1) → Bool, (|b0 q x| + |b1 q x|) :=
      Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ q0)
    rw [Real.norm_eq_abs]
    unfold coupledIntegrand coupledStickyCoordAction
    dsimp only
    by_cases h0 : x i = 0
    · simp only [h0, ↓reduceIte]
      calc |b0 q0 x| ≤ |b0 q0 x| + |b1 q0 x| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ ∑ q : Fin (d + 1) → Bool, (|b0 q x| + |b1 q x|) := hmem
    · simp only [h0, ↓reduceIte]
      calc |b1 q0 x| ≤ |b0 q0 x| + |b1 q0 x| := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ ∑ q : Fin (d + 1) → Bool, (|b0 q x| + |b1 q x|) := hmem

private lemma coupledIntegrand_integrable {d : ℕ} (s κ : Fin (d + 1) → ℝ) (R : ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (hUCont : Continuous U) (hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (hSupp : ∀ x σ q, (∃ j, R ≤ |x j|) → f x σ q = 0 ∧ ∀ i, df i x σ q = 0)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) :
    Integrable (coupledIntegrand s κ U gradU f df i σ) (spikeSlabProd κ) := by
  let K : Set (Vec (d + 1)) := Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-R) R
  have hKCompact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKMeas : MeasurableSet K := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hKFin : spikeSlabProd κ K < ⊤ := spikeSlabProd_box_lt_top κ R
  obtain ⟨B, hBCont, hBLe⟩ :=
    exists_continuous_bound_coupledIntegrand s κ U gradU hUCont hGradCont f df hfCont hdfCont i σ
  obtain ⟨M, hMBound⟩ := hKCompact.exists_bound_of_continuousOn hBCont.continuousOn
  have hDomInt : Integrable (K.indicator (fun _ : Vec (d + 1) => max M 0)) (spikeSlabProd κ) := by
    rw [integrable_indicator_iff hKMeas]
    exact integrableOn_const (hs := hKFin.ne)
  refine hDomInt.mono'
    (coupledIntegrand_measurable s κ U gradU hUCont hGradCont f df hfCont hdfCont i σ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    calc ‖coupledIntegrand s κ U gradU f df i σ x‖
        ≤ B x := hBLe x
      _ ≤ |B x| := le_abs_self _
      _ = ‖B x‖ := (Real.norm_eq_abs _).symm
      _ ≤ M := hMBound x hx
      _ ≤ max M 0 := le_max_left M 0
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ j : Fin (d + 1), R ≤ |x j| := by
      simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, not_forall,
        not_and_or, not_le] at hx
      obtain ⟨j, hj | hj⟩ := hx
      · refine ⟨j, ?_⟩
        have hneg : -(x j) ≤ |x j| := neg_le_abs (x j)
        linarith
      · exact ⟨j, le_trans (le_of_lt hj) (le_abs_self (x j))⟩
    rw [coupledIntegrand_eq_zero_of_exists_ge s κ R U gradU f df hSupp i σ x hex, norm_zero]

private lemma coupledIntegrand_slice_integrable {d : ℕ} (s κ : Fin (d + 1) → ℝ) (R : ℝ)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (hUCont : Continuous U) (hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (hSupp : ∀ x σ q, (∃ j, R ≤ |x j|) → f x σ q = 0 ∧ ∀ i, df i x σ q = 0)
    (i : Fin (d + 1)) (σ : Fin (d + 1) → Bool) (xRest : Vec d)
    (μ : Measure ℝ) (hμFin : μ (Set.Icc (-R) R) < ⊤) :
    Integrable (fun t : ℝ =>
      coupledIntegrand s κ U gradU f df i σ (Fin.insertNth (α := fun _ => ℝ) i t xRest)) μ := by
  let I : Set ℝ := Set.Icc (-R) R
  have hIMeas : MeasurableSet I := measurableSet_Icc
  have hφCont : Continuous (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) i t xRest) :=
    continuous_insertNth i xRest
  obtain ⟨B, hBCont, hBLe⟩ :=
    exists_continuous_bound_coupledIntegrand s κ U gradU hUCont hGradCont f df hfCont hdfCont i σ
  obtain ⟨M, hMBound⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (hBCont.comp hφCont).continuousOn
  have hDomInt : Integrable (I.indicator (fun _ : ℝ => max M 0)) μ := by
    rw [integrable_indicator_iff hIMeas]
    exact integrableOn_const (hs := hμFin.ne)
  have hMeas : Measurable (fun t : ℝ =>
      coupledIntegrand s κ U gradU f df i σ (Fin.insertNth (α := fun _ => ℝ) i t xRest)) :=
    (coupledIntegrand_measurable s κ U gradU hUCont hGradCont f df hfCont hdfCont i σ).comp
      hφCont.measurable
  refine hDomInt.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
  by_cases ht : t ∈ I
  · rw [Set.indicator_of_mem ht]
    calc ‖coupledIntegrand s κ U gradU f df i σ (Fin.insertNth (α := fun _ => ℝ) i t xRest)‖
        ≤ B (Fin.insertNth (α := fun _ => ℝ) i t xRest) := hBLe _
      _ ≤ |B (Fin.insertNth (α := fun _ => ℝ) i t xRest)| := le_abs_self _
      _ = ‖B (Fin.insertNth (α := fun _ => ℝ) i t xRest)‖ := (Real.norm_eq_abs _).symm
      _ ≤ M := hMBound t ht
      _ ≤ max M 0 := le_max_left M 0
  · rw [Set.indicator_of_notMem ht]
    have hex : ∃ j : Fin (d + 1), R ≤ |(Fin.insertNth (α := fun _ => ℝ) i t xRest) j| := by
      refine ⟨i, ?_⟩
      simp only [Fin.insertNth_apply_same]
      simp only [I, Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · have hneg : -t ≤ |t| := neg_le_abs t
        linarith
      · exact le_trans (le_of_lt ht) (le_abs_self t)
    rw [coupledIntegrand_eq_zero_of_exists_ge s κ R U gradU f df hSupp i σ _ hex, norm_zero]

/-! ### 1D slice reduction to `stickyZigZag1DGeneratorInvariant` -/

private lemma inner_spikeSlab_sum_eq_zero {d : ℕ} (s κ : Fin (d + 1) → ℝ) (R : ℝ)
    (hs : ∀ i, 0 < s i) (hκ : ∀ i, 0 < κ i) (hR : 0 < R)
    (U : Vec (d + 1) → ℝ) (gradU : Vec (d + 1) → Vec (d + 1))
    (hUCont : Continuous U)
    (hU : ∀ x i, HasDerivAt (fun t => U (Function.update x i t)) (gradU x i) (x i))
    (hGradCont : ∀ i, Continuous fun x => gradU x i)
    (f : Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (df : Fin (d + 1) → Vec (d + 1) → (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) → ℝ)
    (hfCont : ∀ σ q, Continuous fun x => f x σ q)
    (hf : ∀ i x σ q, HasDerivAt (fun t => f (Function.update x i t) σ q) (df i x σ q) (x i))
    (hdfCont : ∀ i σ q, Continuous fun x => df i x σ q)
    (hSupp : ∀ x σ q, (∃ j, R ≤ |x j|) → f x σ q = 0 ∧ ∀ i, df i x σ q = 0)
    (i : Fin (d + 1)) (σRest : Fin d → Bool) (xRest : Vec d) :
    (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
        (Fin.insertNth (α := fun _ => Bool) i true σRest)
        (Fin.insertNth (α := fun _ => ℝ) i t xRest)
        ∂(spikeSlab1D (κ i))) +
    (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
        (Fin.insertNth (α := fun _ => Bool) i false σRest)
        (Fin.insertNth (α := fun _ => ℝ) i t xRest)
        ∂(spikeSlab1D (κ i))) = 0 := by
  let φ : ℝ → Vec (d + 1) := fun t => Fin.insertNth (α := fun _ => ℝ) i t xRest
  let σP : Fin (d + 1) → Bool := Fin.insertNth (α := fun _ => Bool) i true σRest
  let σM : Fin (d + 1) → Bool := Fin.insertNth (α := fun _ => Bool) i false σRest
  let qRest : Fin d → Bool := fun k => if xRest k = 0 then !(σRest k) else decide (0 ≤ xRest k)
  let qP : Fin (d + 1) → Bool := Fin.insertNth (α := fun _ => Bool) i true qRest
  let qM : Fin (d + 1) → Bool := Fin.insertNth (α := fun _ => Bool) i false qRest
  let hP : ℝ → ℝ := fun t => coupledIntegrand s κ U gradU f df i σP (φ t)
  let hM : ℝ → ℝ := fun t => coupledIntegrand s κ U gradU f df i σM (φ t)
  have hφCont : Continuous φ := continuous_insertNth i xRest
  have hVolFin : (volume : Measure ℝ) (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hDiracFin : (ENNReal.ofReal (κ i)⁻¹ • Measure.dirac (0 : ℝ)) (Set.Icc (-R) R) < ⊤ := by
    rw [smul_apply, smul_eq_mul]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    calc Measure.dirac (0 : ℝ) (Set.Icc (-R) R)
        ≤ Measure.dirac (0 : ℝ) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hPVol : Integrable hP volume :=
    coupledIntegrand_slice_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp
      i σP xRest volume hVolFin
  have hMVol : Integrable hM volume :=
    coupledIntegrand_slice_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp
      i σM xRest volume hVolFin
  have hPDirac : Integrable hP (ENNReal.ofReal (κ i)⁻¹ • Measure.dirac 0) :=
    coupledIntegrand_slice_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp
      i σP xRest _ hDiracFin
  have hMDirac : Integrable hM (ENNReal.ofReal (κ i)⁻¹ • Measure.dirac 0) :=
    coupledIntegrand_slice_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp
      i σM xRest _ hDiracFin
  -- Split `spikeSlab1D (κ i)` integral into Lebesgue integral + `(κ i)⁻¹ * h 0`
  have hSplit1D : ∀ (h : ℝ → ℝ),
      Integrable h volume → Integrable h (ENNReal.ofReal (κ i)⁻¹ • Measure.dirac 0) →
      (∀ t, t ∉ Set.Ioc (-R) R → h t = 0) →
      ∫ t, h t ∂(spikeSlab1D (κ i)) =
        (∫ t in (-R)..0, h t) + (∫ t in (0 : ℝ)..R, h t) + (κ i)⁻¹ * h 0 := by
    intro h hIntV hIntD hZeroOut
    unfold spikeSlab1D
    rw [integral_add_measure hIntV hIntD, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt (hκ i))), smul_eq_mul]
    have hEqSet : (∫ t, h t ∂volume) = ∫ t in Set.Ioc (-R) R, h t ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hZeroOut).symm
    have hEqInt : (∫ t in Set.Ioc (-R) R, h t ∂volume) = ∫ t in (-R)..R, h t :=
      (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
    have hAdj : (∫ t in (-R)..0, h t) + (∫ t in (0 : ℝ)..R, h t) = ∫ t in (-R)..R, h t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hIntV.integrableOn.intervalIntegrable) (hIntV.integrableOn.intervalIntegrable)
    rw [hEqSet, hEqInt, ← hAdj]
  have hZeroOutP : ∀ t, t ∉ Set.Ioc (-R) R → hP t = 0 := by
    intro t ht
    apply coupledIntegrand_eq_zero_of_exists_ge s κ R U gradU f df hSupp i σP (φ t)
    refine ⟨i, ?_⟩
    simp only [φ, Fin.insertNth_apply_same]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · have : -t ≤ |t| := neg_le_abs t
      linarith
    · exact le_trans (le_of_lt ht) (le_abs_self t)
  have hZeroOutM : ∀ t, t ∉ Set.Ioc (-R) R → hM t = 0 := by
    intro t ht
    apply coupledIntegrand_eq_zero_of_exists_ge s κ R U gradU f df hSupp i σM (φ t)
    refine ⟨i, ?_⟩
    simp only [φ, Fin.insertNth_apply_same]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · have : -t ≤ |t| := neg_le_abs t
      linarith
    · exact le_trans (le_of_lt ht) (le_abs_self t)
  change (∫ t, hP t ∂(spikeSlab1D (κ i))) + (∫ t, hM t ∂(spikeSlab1D (κ i))) = 0
  rw [hSplit1D hP hPVol hPDirac hZeroOutP, hSplit1D hM hMVol hMDirac hZeroOutM]
  -- Evaluate `hP` and `hM` on `t < 0`, `0 < t`, and `t = 0`
  have hσP_i : σP i = true := Fin.insertNth_apply_same (α := fun _ => Bool) i true σRest
  have hσM_i : σM i = false := Fin.insertNth_apply_same (α := fun _ => Bool) i false σRest
  have hσP_flip : Function.update σP i (!(σP i)) = σM := by
    rw [hσP_i]; exact update_insertNth i true false σRest
  have hσM_flip : Function.update σM i (!(σM i)) = σP := by
    rw [hσM_i]; exact update_insertNth i false true σRest
  have hφ_at : ∀ t : ℝ, φ t i = t := fun t => Fin.insertNth_apply_same (α := fun _ => ℝ) i t xRest
  have hZeroEval :
      (κ i)⁻¹ * hP 0 + (κ i)⁻¹ * hM 0 =
        (κ i)⁻¹ * Real.exp (-U (φ 0)) *
          ((s i * κ i) * (f (φ 0) σP qP - f (φ 0) σP qM) +
           (s i * κ i) * (f (φ 0) σM qM - f (φ 0) σM qP)) := by
    have hφ0 : φ 0 i = 0 := hφ_at 0
    have hq0P_base : (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σP j) else decide (0 ≤ φ 0 j)) = qM := by
      have := stickyOctant_insertNth i (0 : ℝ) xRest true σRest
      simpa [φ, σP, qM, qRest] using this
    have hq0M_base : (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σM j) else decide (0 ≤ φ 0 j)) = qP := by
      have := stickyOctant_insertNth i (0 : ℝ) xRest false σRest
      simpa [φ, σM, qP, qRest] using this
    have hq0P_T : Function.update (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σP j) else decide (0 ≤ φ 0 j)) i true = qP := by
      rw [hq0P_base]; exact update_insertNth i false true qRest
    have hq0P_F : Function.update (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σP j) else decide (0 ≤ φ 0 j)) i false = qM := by
      rw [hq0P_base]; exact update_insertNth i false false qRest
    have hq0M_T : Function.update (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σM j) else decide (0 ≤ φ 0 j)) i true = qP := by
      rw [hq0M_base]; exact update_insertNth i true true qRest
    have hq0M_F : Function.update (fun j : Fin (d + 1) => if φ 0 j = 0 then !(σM j) else decide (0 ≤ φ 0 j)) i false = qM := by
      rw [hq0M_base]; exact update_insertNth i true false qRest
    have hhP0 : hP 0 = (s i * κ i * (f (φ 0) σP qP - f (φ 0) σP qM)) * Real.exp (-U (φ 0)) := by
      dsimp only [hP, coupledIntegrand, coupledStickyCoordAction]
      simp only [hφ0, ↓reduceIte, hσP_i, Bool.not_true, hq0P_T, hq0P_F]
    have hhM0 : hM 0 = (s i * κ i * (f (φ 0) σM qM - f (φ 0) σM qP)) * Real.exp (-U (φ 0)) := by
      dsimp only [hM, coupledIntegrand, coupledStickyCoordAction]
      simp only [hφ0, ↓reduceIte, hσM_i, Bool.not_false, hq0M_T, hq0M_F]
    rw [hhP0, hhM0]
    ring
  have hNegEval : ∀ t : ℝ, t < 0 →
      hP t + hM t =
        ((s i * df i (φ t) σP qM + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qM - f (φ t) σP qM)) +
         ((-s i) * df i (φ t) σM qM + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qM - f (φ t) σM qM))) *
          Real.exp (-U (φ t)) := by
    intro t ht
    have htne : t ≠ 0 := ne_of_lt ht
    have hφt : φ t i ≠ 0 := by
      rw [hφ_at]; exact htne
    have hdec : decide (0 ≤ t) = false := decide_eq_false (not_le.mpr ht)
    have hqtP : (fun j : Fin (d + 1) => if φ t j = 0 then !(σP j) else decide (0 ≤ φ t j)) = qM := by
      have := stickyOctant_insertNth i t xRest true σRest
      simpa [φ, σP, qM, qRest, htne, hdec] using this
    have hqtM : (fun j : Fin (d + 1) => if φ t j = 0 then !(σM j) else decide (0 ≤ φ t j)) = qM := by
      have := stickyOctant_insertNth i t xRest false σRest
      simpa [φ, σM, qM, qRest, htne, hdec] using this
    have hhPt : hP t =
        (s i * df i (φ t) σP qM + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qM - f (φ t) σP qM)) *
          Real.exp (-U (φ t)) := by
      dsimp only [hP, coupledIntegrand, coupledStickyCoordAction]
      rw [hσP_flip]
      simp only [hφt, ↓reduceIte, hqtP, hσP_i]
    have hhMt : hM t =
        ((-s i) * df i (φ t) σM qM + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qM - f (φ t) σM qM)) *
          Real.exp (-U (φ t)) := by
      dsimp only [hM, coupledIntegrand, coupledStickyCoordAction]
      rw [hσM_flip]
      simp only [hφt, ↓reduceIte, hqtM, hσM_i, Bool.false_eq_true]
    rw [hhPt, hhMt]
    ring
  have hPosEval : ∀ t : ℝ, 0 < t →
      hP t + hM t =
        ((s i * df i (φ t) σP qP + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qP - f (φ t) σP qP)) +
         ((-s i) * df i (φ t) σM qP + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qP - f (φ t) σM qP))) *
          Real.exp (-U (φ t)) := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have hφt : φ t i ≠ 0 := by
      rw [hφ_at]; exact htne
    have hdec : decide (0 ≤ t) = true := decide_eq_true (le_of_lt ht)
    have hqtP : (fun j : Fin (d + 1) => if φ t j = 0 then !(σP j) else decide (0 ≤ φ t j)) = qP := by
      have := stickyOctant_insertNth i t xRest true σRest
      simpa [φ, σP, qP, qRest, htne, hdec] using this
    have hqtM : (fun j : Fin (d + 1) => if φ t j = 0 then !(σM j) else decide (0 ≤ φ t j)) = qP := by
      have := stickyOctant_insertNth i t xRest false σRest
      simpa [φ, σM, qP, qRest, htne, hdec] using this
    have hhPt : hP t =
        (s i * df i (φ t) σP qP + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qP - f (φ t) σP qP)) *
          Real.exp (-U (φ t)) := by
      dsimp only [hP, coupledIntegrand, coupledStickyCoordAction]
      rw [hσP_flip]
      simp only [hφt, ↓reduceIte, hqtP, hσP_i]
    have hhMt : hM t =
        ((-s i) * df i (φ t) σM qP + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qP - f (φ t) σM qP)) *
          Real.exp (-U (φ t)) := by
      dsimp only [hM, coupledIntegrand, coupledStickyCoordAction]
      rw [hσM_flip]
      simp only [hφt, ↓reduceIte, hqtM, hσM_i, Bool.false_eq_true]
    rw [hhPt, hhMt]
    ring
  -- Combine the `(-R)..0` and `0..R` integrals for `hP` and `hM`
  have hNegInt :
      (∫ t in (-R)..0, hP t) + (∫ t in (-R)..0, hM t) =
        ∫ t in (-R)..0,
          ((s i * df i (φ t) σP qM + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qM - f (φ t) σP qM)) +
           ((-s i) * df i (φ t) σM qM + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qM - f (φ t) σM qM))) *
            Real.exp (-U (φ t)) := by
    rw [← intervalIntegral.integral_add
      (hPVol.integrableOn.intervalIntegrable) (hMVol.integrableOn.intervalIntegrable)]
    apply intervalIntegral.integral_congr_ae
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne0] with t ht0 hmem
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    exact hNegEval t (lt_of_le_of_ne hmem.2 ht0)
  have hPosInt :
      (∫ t in (0 : ℝ)..R, hP t) + (∫ t in (0 : ℝ)..R, hM t) =
        ∫ t in (0 : ℝ)..R,
          ((s i * df i (φ t) σP qP + max 0 (s i * gradU (φ t) i) * (f (φ t) σM qP - f (φ t) σP qP)) +
           ((-s i) * df i (φ t) σM qP + max 0 (-s i * gradU (φ t) i) * (f (φ t) σP qP - f (φ t) σM qP))) *
            Real.exp (-U (φ t)) := by
    rw [← intervalIntegral.integral_add
      (hPVol.integrableOn.intervalIntegrable) (hMVol.integrableOn.intervalIntegrable)]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun t hmem => ?_)
    rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at hmem
    exact hPosEval t hmem.1
  -- Assemble into `stickyZigZag1DGenIntegral` and invoke `stickyZigZag1DGeneratorInvariant`
  have hSumEq :
      ((∫ t in (-R)..0, hP t) + (∫ t in (0 : ℝ)..R, hP t) + (κ i)⁻¹ * hP 0) +
      ((∫ t in (-R)..0, hM t) + (∫ t in (0 : ℝ)..R, hM t) + (κ i)⁻¹ * hM 0) =
      stickyZigZag1DGenIntegral (s i) (κ i) (s i * κ i) R
        (fun t => U (φ t)) (fun t => gradU (φ t) i)
        (fun t => f (φ t) σP qM) (fun t => df i (φ t) σP qM)
        (fun t => f (φ t) σP qP) (fun t => df i (φ t) σP qP)
        (fun t => f (φ t) σM qM) (fun t => df i (φ t) σM qM)
        (fun t => f (φ t) σM qP) (fun t => df i (φ t) σM qP) := by
    unfold stickyZigZag1DGenIntegral
    dsimp only
    rw [← hNegInt, ← hPosInt, ← hZeroEval]
    ring
  rw [hSumEq]
  have hDerivU : ∀ t : ℝ, HasDerivAt (fun u => U (φ u)) (gradU (φ t) i) t := by
    intro t
    have h1 := hU (φ t) i
    have hfun : (fun u => U (Function.update (φ t) i u)) = fun u => U (φ u) := by
      funext u; exact congrArg U (update_insertNth i t u xRest)
    rw [hfun, hφ_at t] at h1
    exact h1
  have hDerivF : ∀ (σ' q' : Fin (d + 1) → Bool) (t : ℝ),
      HasDerivAt (fun u => f (φ u) σ' q') (df i (φ t) σ' q') t := by
    intro σ' q' t
    have h1 := hf i (φ t) σ' q'
    have hfun : (fun u => f (Function.update (φ t) i u) σ' q') = fun u => f (φ u) σ' q' := by
      funext u; rw [update_insertNth i t u xRest]
    rw [hfun, hφ_at t] at h1
    exact h1
  have hBdryNeg : f (φ (-R)) σP qM = 0 ∧ f (φ (-R)) σM qM = 0 := by
    have hex : ∃ j : Fin (d + 1), R ≤ |(φ (-R)) j| := by
      refine ⟨i, ?_⟩
      simp [φ, abs_of_pos hR]
    exact ⟨(hSupp (φ (-R)) σP qM hex).1, (hSupp (φ (-R)) σM qM hex).1⟩
  have hBdryPos : f (φ R) σP qP = 0 ∧ f (φ R) σM qP = 0 := by
    have hex : ∃ j : Fin (d + 1), R ≤ |(φ R) j| := by
      refine ⟨i, ?_⟩
      simp [φ, abs_of_pos hR]
    exact ⟨(hSupp (φ R) σP qP hex).1, (hSupp (φ R) σM qP hex).1⟩
  exact Cascade.StickyZigZag.stickyZigZag1DGeneratorInvariant
    (s i) (κ i) R (hs i) (hκ i) hR
    (fun t => U (φ t)) (fun t => gradU (φ t) i)
    hDerivU ((hGradCont i).comp hφCont)
    (fun t => f (φ t) σP qM) (fun t => df i (φ t) σP qM)
    (fun t => f (φ t) σP qP) (fun t => df i (φ t) σP qP)
    (fun t => f (φ t) σM qM) (fun t => df i (φ t) σM qM)
    (fun t => f (φ t) σM qP) (fun t => df i (φ t) σM qP)
    (hDerivF σP qM) ((hdfCont i σP qM).comp hφCont)
    (hDerivF σP qP) ((hdfCont i σP qP).comp hφCont)
    (hDerivF σM qM) ((hdfCont i σM qM).comp hφCont)
    (hDerivF σM qP) ((hdfCont i σM qP).comp hφCont)
    hBdryNeg hBdryPos

/-! ### Target 5: `coupledStickyZigZagGeneratorInvariant` -/

theorem coupledStickyZigZagGeneratorInvariant : Cascade.coupledStickyZigZagGeneratorInvariant := by
  intro d s κ R hs hκ hR U gradU hUCont hU hGradCont f df hfCont hf hdfCont hSupp
  have : ∀ j : Fin (d + 1), SigmaFinite (spikeSlab1D (κ j)) :=
    fun j => spikeSlab1D_sigmaFinite (κ j)
  apply Finset.sum_eq_zero
  intro i _
  -- Product measure on the remaining `d` coordinates
  let μRest : Measure (Vec d) := Measure.pi (fun j : Fin d => spikeSlab1D (κ (i.succAbove j)))
  have hMP := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun j : Fin (d + 1) => spikeSlab1D (κ j)) i
  -- Disintegrate each `σ`-integral along coordinate `i` via Fubini
  have hDisint : ∀ σ : Fin (d + 1) → Bool,
      (∫ x : Vec (d + 1), coupledIntegrand s κ U gradU f df i σ x ∂(spikeSlabProd κ)) =
        ∫ xRest : Vec d,
          (∫ t : ℝ, coupledIntegrand s κ U gradU f df i σ
              (Fin.insertNth (α := fun _ => ℝ) i t xRest)
            ∂(spikeSlab1D (κ i)))
          ∂μRest := by
    intro σ
    have hInt : Integrable (coupledIntegrand s κ U gradU f df i σ) (spikeSlabProd κ) :=
      coupledIntegrand_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp i σ
    have hEqProd :
        (∫ x : Vec (d + 1), coupledIntegrand s κ U gradU f df i σ x ∂(spikeSlabProd κ)) =
          ∫ p : ℝ × Vec d,
            coupledIntegrand s κ U gradU f df i σ
              (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2)
            ∂((spikeSlab1D (κ i)).prod μRest) := by
      unfold spikeSlabProd
      have hsymm := hMP.symm
      rw [← hsymm.integral_comp']
      rfl
    have hIntProd :
        Integrable (fun p : ℝ × Vec d =>
          coupledIntegrand s κ U gradU f df i σ
            (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2))
          ((spikeSlab1D (κ i)).prod μRest) := by
      have hsymm := hMP.symm
      exact (hsymm.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.measurableEmbedding).mpr
        hInt
    rw [hEqProd, MeasureTheory.integral_prod_symm _ hIntProd]
  have hOuterInt : ∀ σ : Fin (d + 1) → Bool,
      Integrable (fun xRest : Vec d =>
        ∫ t : ℝ, coupledIntegrand s κ U gradU f df i σ
            (Fin.insertNth (α := fun _ => ℝ) i t xRest)
          ∂(spikeSlab1D (κ i))) μRest := by
    intro σ
    have hInt : Integrable (coupledIntegrand s κ U gradU f df i σ) (spikeSlabProd κ) :=
      coupledIntegrand_integrable s κ R U gradU hUCont hGradCont f df hfCont hdfCont hSupp i σ
    have hsymm := hMP.symm
    have hIntProd :
        Integrable (fun p : ℝ × Vec d =>
          coupledIntegrand s κ U gradU f df i σ
            (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2))
          ((spikeSlab1D (κ i)).prod μRest) :=
      (hsymm.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.measurableEmbedding).mpr
        hInt
    exact hIntProd.integral_prod_right
  -- Re-index `∑ σ : Fin (d + 1) → Bool` by splitting off coordinate `i`
  have hReindex :
      (∑ σ : Fin (d + 1) → Bool,
        ∫ x : Vec (d + 1),
          coupledStickyCoordAction s κ gradU f df i x σ * Real.exp (-U x)
          ∂(spikeSlabProd κ)) =
      ∑ σRest : Fin d → Bool,
        ((∫ xRest : Vec d,
            (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
                (Fin.insertNth (α := fun _ => Bool) i true σRest)
                (Fin.insertNth (α := fun _ => ℝ) i t xRest)
              ∂(spikeSlab1D (κ i))) ∂μRest) +
         (∫ xRest : Vec d,
            (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
                (Fin.insertNth (α := fun _ => Bool) i false σRest)
                (Fin.insertNth (α := fun _ => ℝ) i t xRest)
              ∂(spikeSlab1D (κ i))) ∂μRest)) := by
    let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Bool) i).toEquiv.symm
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun σRest _ => ?_)
    rw [Fintype.sum_bool]
    have hT : e (true, σRest) = Fin.insertNth (α := fun _ => Bool) i true σRest := rfl
    have hF : e (false, σRest) = Fin.insertNth (α := fun _ => Bool) i false σRest := rfl
    rw [hT, hF]
    exact congrArg₂ (· + ·)
      (hDisint (Fin.insertNth (α := fun _ => Bool) i true σRest))
      (hDisint (Fin.insertNth (α := fun _ => Bool) i false σRest))
  rw [hReindex]
  apply Finset.sum_eq_zero
  intro σRest _
  rw [← MeasureTheory.integral_add
    (hOuterInt (Fin.insertNth (α := fun _ => Bool) i true σRest))
    (hOuterInt (Fin.insertNth (α := fun _ => Bool) i false σRest))]
  have hPointwiseZero :
      (fun xRest : Vec d =>
        (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
            (Fin.insertNth (α := fun _ => Bool) i true σRest)
            (Fin.insertNth (α := fun _ => ℝ) i t xRest)
            ∂(spikeSlab1D (κ i))) +
        (∫ t : ℝ, coupledIntegrand s κ U gradU f df i
            (Fin.insertNth (α := fun _ => Bool) i false σRest)
            (Fin.insertNth (α := fun _ => ℝ) i t xRest)
            ∂(spikeSlab1D (κ i)))) = fun _ => 0 := by
    funext xRest
    exact inner_spikeSlab_sum_eq_zero s κ R hs hκ hR U gradU hUCont hU hGradCont
      f df hfCont hf hdfCont hSupp i σRest xRest
  rw [hPointwiseZero, MeasureTheory.integral_zero]

/-! ### Consistent octant evaluation witness on `{x_1 = 0}` in `d = 2` -/

/-- Consistent octant evaluation on the positive-measure sticky hyperplane `{x_1 = 0}` in `d = 2`
at `x = (1, 0)`: for every velocity state `σ : Fin 2 → Bool`, both the active coordinate action
`i = 0` (`x 0 = 1 ≠ 0`) and the sticky coordinate action `i = 1` (`x 1 = 0`) evaluate the current
state at the exact same canonical incoming-sticky octant `q = ![true, !(σ 1)]`. -/
theorem coupledStickyCoordAction_consistent_octant_d2_hyperplane
    (s κ : Fin 2 → ℝ) (gradU : Vec 2 → Vec 2)
    (f : Vec 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ)
    (df : Fin 2 → Vec 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ)
    (σ : Fin 2 → Bool) :
    let x : Vec 2 := ![(1 : ℝ), 0]
    let q : Fin 2 → Bool := ![true, !(σ 1)]
    let v0 : ℝ := if σ 0 then s 0 else -(s 0)
    coupledStickyCoordAction s κ gradU f df 0 x σ =
      v0 * df 0 x σ q +
        max 0 (v0 * gradU x 0) * (f x (Function.update σ 0 (!(σ 0))) q - f x σ q) ∧
    coupledStickyCoordAction s κ gradU f df 1 x σ =
      s 1 * κ 1 * (f x σ ![true, σ 1] - f x σ q) := by
  dsimp only
  have hq : (fun j : Fin 2 =>
      if (![(1 : ℝ), 0] : Vec 2) j = 0 then !(σ j) else decide (0 ≤ (![(1 : ℝ), 0] : Vec 2) j)) =
      ![true, !(σ 1)] := by
    funext j
    fin_cases j <;> simp
  have hqOut : Function.update (![true, !(σ 1)] : Fin 2 → Bool) 1 (σ 1) = ![true, σ 1] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have hqIn : Function.update (![true, !(σ 1)] : Fin 2 → Bool) 1 (!(σ 1)) = ![true, !(σ 1)] := by
    funext j
    fin_cases j <;> simp [Function.update]
  constructor
  · unfold coupledStickyCoordAction
    dsimp only
    rw [hq]
    simp
  · unfold coupledStickyCoordAction
    dsimp only
    rw [hq]
    simp [hqOut, hqIn]

end Cascade.StickyZigZagCoupled

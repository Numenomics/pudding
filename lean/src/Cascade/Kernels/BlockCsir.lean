import Cascade.Specs.EnginePhase2Spec

/-!
# Block CSIR: frozen-`K` invariance (S14) and fresh-slot evidence (S19)

`block_csir_step` (`numenomics-sbi/src/cap.rs`) keeps the incumbent in slot `0`, draws
`K - 1` fresh candidates from the proposal `Q`, and selects one of the `K` candidates with
probability proportional to its weight. This file proves that the kernel leaves `w · Q`
invariant for every frozen `K` and every test function, that a candidate count that
depends on the incumbent breaks this, that the evidence estimate over the fresh slots is
unbiased, and that including a stationary incumbent biases it upwards by exactly the
`χ²` term.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Csir

/-- The self-normalised expectation as one quotient. -/
theorem expect_eq {Θ : Type} {K : ℕ} (w g : Θ → ℝ≥0∞) (c : Fin K → Θ) :
    expect w g c = (∑ k, w (c k) * g (c k)) / (∑ j, w (c j)) := by
  simp only [expect, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_right_comm]

/-- The expectation does not depend on the slot the incumbent sits in. -/
theorem expect_insertNth {Θ : Type} {n : ℕ} (w g : Θ → ℝ≥0∞) (i : Fin (n + 1)) (x : Θ)
    (fresh : Fin n → Θ) :
    expect w g (i.insertNth x fresh : Fin (n + 1) → Θ)
      = expect w g (Fin.cons x fresh : Fin (n + 1) → Θ) := by
  rw [expect_eq, expect_eq, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succ, Fin.sum_univ_succ (fun j => w ((Fin.cons x fresh : Fin (n + 1) → Θ) j))]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero,
    Fin.cons_succ]

/-- Weight sum times self-normalised expectation is the plain weighted sum. -/
theorem sum_mul_expect {Θ : Type} {K : ℕ} (w g : Θ → ℝ≥0∞) (hw : ∀ x, w x ≠ ⊤)
    (c : Fin K → Θ) :
    (∑ i, w (c i)) * expect w g c = ∑ k, w (c k) * g (c k) := by
  rw [expect_eq]
  by_cases h0 : (∑ j, w (c j)) = 0
  · have hz : ∀ k, w (c k) = 0 := fun k =>
      (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k)
    simp [hz]
  · exact ENNReal.mul_div_cancel h0 (ENNReal.sum_ne_top.mpr fun k _ => hw (c k))

variable {Θ : Type} [MeasurableSpace Θ]

theorem measurable_expect {K : ℕ} {w g : Θ → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    Measurable fun c : Fin K → Θ => expect w g c := by
  simp only [expect]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((hw.comp (measurable_pi_apply k)).div
    (Finset.measurable_sum _ fun j _ => hw.comp (measurable_pi_apply j))).mul
    (hg.comp (measurable_pi_apply k)))

/-- Integrating a function of one coordinate against the product measure. -/
theorem lintegral_pi_eval {n : ℕ} (Q : Measure Θ) [IsProbabilityMeasure Q] (f : Θ → ℝ≥0∞)
    (hf : Measurable f) (k : Fin n) :
    ∫⁻ c, f (c k) ∂(Measure.pi fun _ : Fin n => Q) = ∫⁻ x, f x ∂Q :=
  (measurePreserving_eval (fun _ : Fin n => Q) k).lintegral_comp hf

/-- Disintegration of the `n + 1`-fold product at slot `i`. -/
theorem lintegral_pi_insertNth {n : ℕ} (Q : Measure Θ) [IsProbabilityMeasure Q]
    (i : Fin (n + 1)) (F : (Fin (n + 1) → Θ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c, F c ∂(Measure.pi fun _ : Fin (n + 1) => Q)
      = ∫⁻ x, ∫⁻ fresh, F (i.insertNth x fresh) ∂(Measure.pi fun _ : Fin n => Q) ∂Q := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Q) i
  have h1 := hmp.symm.lintegral_comp hF
  rw [← h1]
  have hmeas : Measurable fun p : Θ × (Fin n → Θ) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Θ) i).symm p) :=
    hF.comp (MeasurableEquiv.measurable _)
  rw [lintegral_prod _ hmeas.aemeasurable]
  rfl

end Csir

/-! ### Target statements -/

theorem block_csir_invariant : Spec2.block_csir_invariant := by
  intro Θ _ Q _ w g n hw hg hfin
  set μ : Measure (Fin (n + 1) → Θ) := Measure.pi fun _ : Fin (n + 1) => Q with hμ
  set LHS : ℝ≥0∞ := ∫⁻ x, w x * ∫⁻ fresh, Csir.expect w g (Fin.cons x fresh : Fin (n + 1) → Θ)
      ∂(Measure.pi fun _ : Fin n => Q) ∂Q with hLHS
  have hE : Measurable fun c : Fin (n + 1) → Θ => Csir.expect w g c :=
    Csir.measurable_expect hw hg
  have hwi : ∀ i : Fin (n + 1), Measurable fun c : Fin (n + 1) → Θ => w (c i) :=
    fun i => hw.comp (measurable_pi_apply i)
  have hgi : ∀ i : Fin (n + 1), Measurable fun c : Fin (n + 1) → Θ => g (c i) :=
    fun i => hg.comp (measurable_pi_apply i)
  have hwE : ∀ i : Fin (n + 1),
      Measurable fun c : Fin (n + 1) → Θ => w (c i) * Csir.expect w g c :=
    fun i => (hwi i).mul hE
  have hwg : ∀ k : Fin (n + 1), Measurable fun c : Fin (n + 1) → Θ => w (c k) * g (c k) :=
    fun k => (hwi k).mul (hgi k)
  -- every slot gives the same integral
  have hslot : ∀ i : Fin (n + 1), ∫⁻ c, w (c i) * Csir.expect w g c ∂μ = LHS := by
    intro i
    have h := Csir.lintegral_pi_insertNth Q i (fun c => w (c i) * Csir.expect w g c) (hwE i)
    rw [hμ, h]
    refine lintegral_congr fun x => ?_
    simp only [Fin.insertNth_apply_same, Csir.expect_insertNth]
    have hc : Measurable fun fresh : Fin n → Θ =>
        Csir.expect w g (Fin.cons x fresh : Fin (n + 1) → Θ) :=
      hE.comp (measurable_pi_iff.mpr fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [Fin.cons_zero]; exact measurable_const
        · simp only [Fin.cons_succ]; exact measurable_pi_apply j)
    exact lintegral_const_mul _ hc
  -- summing over the slots
  have hsum : ∑ _i : Fin (n + 1), LHS = ∑ _k : Fin (n + 1), ∫⁻ x, w x * g x ∂Q := by
    calc ∑ _i : Fin (n + 1), LHS
        = ∑ i : Fin (n + 1), ∫⁻ c, w (c i) * Csir.expect w g c ∂μ :=
          (Finset.sum_congr rfl fun i _ => (hslot i).symm)
      _ = ∫⁻ c, ∑ i : Fin (n + 1), w (c i) * Csir.expect w g c ∂μ :=
          (lintegral_finsetSum _ fun i _ => hwE i).symm
      _ = ∫⁻ c, ∑ k : Fin (n + 1), w (c k) * g (c k) ∂μ := by
          refine lintegral_congr fun c => ?_
          rw [← Finset.sum_mul, Csir.sum_mul_expect w g hfin c]
      _ = ∑ k : Fin (n + 1), ∫⁻ c, w (c k) * g (c k) ∂μ :=
          lintegral_finsetSum _ fun k _ => hwg k
      _ = ∑ _k : Fin (n + 1), ∫⁻ x, w x * g x ∂Q :=
          Finset.sum_congr rfl fun k _ =>
            Csir.lintegral_pi_eval Q (fun x => w x * g x) (hw.mul hg) k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hneT : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_right_inj hne0 hneT).mp hsum

namespace Csir

/-- The expected weight sum of `n` fresh candidates. -/
theorem lintegral_sum_fresh {Θ : Type} [MeasurableSpace Θ] (Q : Measure Θ)
    [IsProbabilityMeasure Q] (w : Θ → ℝ≥0∞) (hw : Measurable w) (n : ℕ) :
    ∫⁻ fresh, ∑ k, w (fresh k) ∂(Measure.pi fun _ : Fin n => Q)
      = (n : ℝ≥0∞) * ∫⁻ x, w x ∂Q := by
  have hwk : ∀ k : Fin n, Measurable fun fresh : Fin n → Θ => w (fresh k) :=
    fun k => hw.comp (measurable_pi_apply k)
  rw [lintegral_finsetSum _ fun k _ => hwk k]
  simp only [lintegral_pi_eval Q w hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end Csir

theorem block_csir_fresh_evidence_unbiased : Spec2.block_csir_fresh_evidence_unbiased := by
  intro Θ _ Q _ w n hw hn
  have hmeas : Measurable fun fresh : Fin n → Θ => ∑ k, w (fresh k) :=
    Finset.measurable_sum _ fun k _ => hw.comp (measurable_pi_apply k)
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hmeas, Csir.lintegral_sum_fresh Q w hw n, mul_right_comm,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top n), one_mul]

theorem block_csir_incumbent_bias : Spec2.block_csir_incumbent_bias := by
  intro Θ _ Q _ w n hw
  have hmeas : Measurable fun fresh : Fin n → Θ => ∑ k, w (fresh k) :=
    Finset.measurable_sum _ fun k _ => hw.comp (measurable_pi_apply k)
  have hinner : ∀ x, ∫⁻ fresh, (w x + ∑ k, w (fresh k)) / ((n : ℝ≥0∞) + 1)
        ∂(Measure.pi fun _ : Fin n => Q)
      = (w x + (n : ℝ≥0∞) * ∫⁻ y, w y ∂Q) / ((n : ℝ≥0∞) + 1) := by
    intro x
    have hc : Measurable fun _ : Fin n → Θ => w x := measurable_const
    have hadd : Measurable fun fresh : Fin n → Θ => w x + ∑ k, w (fresh k) := hc.add hmeas
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hadd, lintegral_add_left hc, Csir.lintegral_sum_fresh Q w hw n,
      lintegral_const, measure_univ, mul_one]
  simp only [hinner]
  simp only [div_eq_mul_inv]
  have hpt : ∀ x, w x * ((w x + (n : ℝ≥0∞) * ∫⁻ y, w y ∂Q) * ((n : ℝ≥0∞) + 1)⁻¹)
      = (w x ^ 2 + w x * ((n : ℝ≥0∞) * ∫⁻ y, w y ∂Q)) * ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro x
    rw [← mul_assoc, mul_add, sq]
  simp only [hpt]
  have hsq : Measurable fun x => w x ^ 2 := hw.pow_const 2
  have hlin : Measurable fun x => w x * ((n : ℝ≥0∞) * ∫⁻ y, w y ∂Q) := hw.mul_const _
  have hboth : Measurable fun x => w x ^ 2 + w x * ((n : ℝ≥0∞) * ∫⁻ y, w y ∂Q) :=
    hsq.add hlin
  rw [lintegral_mul_const _ hboth, lintegral_add_left hsq, lintegral_mul_const _ hw]
  congr 2
  rw [sq, mul_comm, mul_assoc]

theorem block_csir_state_dependent_k_breaks : Spec2.block_csir_state_dependent_k_breaks := by
  classical
  let Q : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    show ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let g : Bool → ℝ≥0∞ := fun b => if b then 1 else 0
  let w : Bool → ℝ≥0∞ := fun _ => 1
  refine ⟨Q, hQ, w, g, fun b => bif b then 0 else 1, fun _ => ENNReal.one_ne_top, ?_⟩
  have hint : ∀ f : Bool → ℝ≥0∞, ∫⁻ x, f x ∂Q = 2⁻¹ * f true + 2⁻¹ * f false := by
    intro f
    simp only [Q, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hint, hint]
  -- incumbent `true`: no fresh candidate, the chain stays
  have htrue : ∫⁻ fresh, Csir.expect w g (Fin.cons true fresh : Fin (0 + 1) → Bool)
      ∂(Measure.pi fun _ : Fin 0 => Q) = 1 := by
    rw [Measure.pi_of_empty, lintegral_dirac]
    simp only [Csir.expect, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, add_zero]
    simp [w, g]
  -- incumbent `false`: one fresh candidate
  have hfalse : ∫⁻ fresh, Csir.expect w g (Fin.cons false fresh : Fin (1 + 1) → Bool)
      ∂(Measure.pi fun _ : Fin 1 => Q) = 2⁻¹ * 2⁻¹ := by
    have hpt : ∀ fresh : Fin 1 → Bool,
        Csir.expect w g (Fin.cons false fresh : Fin (1 + 1) → Bool) = 2⁻¹ * g (fresh 0) := by
      intro fresh
      simp only [Csir.expect, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, add_zero]
      simp [w, g, one_add_one_eq_two]
    simp only [hpt]
    rw [Csir.lintegral_pi_eval Q (fun y => 2⁻¹ * g y) (measurable_of_countable _) (0 : Fin 1),
      hint]
    simp [g]
  have e1 : (w true * ∫⁻ fresh,
      Csir.expect w g (Fin.cons true fresh : Fin ((bif true then 0 else 1) + 1) → Bool)
        ∂(Measure.pi fun _ : Fin (bif true then 0 else 1) => Q)) = 1 := by
    change w true * ∫⁻ fresh, Csir.expect w g (Fin.cons true fresh : Fin (0 + 1) → Bool)
        ∂(Measure.pi fun _ : Fin 0 => Q) = 1
    rw [htrue]
    simp [w]
  have e2 : (w false * ∫⁻ fresh,
      Csir.expect w g (Fin.cons false fresh : Fin ((bif false then 0 else 1) + 1) → Bool)
        ∂(Measure.pi fun _ : Fin (bif false then 0 else 1) => Q)) = 2⁻¹ * 2⁻¹ := by
    change w false * ∫⁻ fresh, Csir.expect w g (Fin.cons false fresh : Fin (1 + 1) → Bool)
        ∂(Measure.pi fun _ : Fin 1 => Q) = 2⁻¹ * 2⁻¹
    rw [hfalse]
    simp [w]
  have hR : (2⁻¹ : ℝ≥0∞) * (w true * g true) + 2⁻¹ * (w false * g false) = 2⁻¹ := by
    simp [w, g]
  rw [e1, e2, hR, mul_one]
  intro h
  have h2 : (2⁻¹ : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = 0 :=
    (ENNReal.add_right_inj (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)).mp (h.trans (add_zero _).symm)
  simp at h2

end CascadeVNext

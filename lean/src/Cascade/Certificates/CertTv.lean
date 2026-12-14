import Cascade.Specs.EnginePhase1Spec

/-!
# Cascade vNext, `CertifiedCore`: mass enclosure and the TV certificate

Proofs of the `CertifiedCore` total-variation targets of `CascadeVNext.Phase1Spec`:

* `cell_mass_enclosure`: `Q e^{lo} ≤ ∫_cell e^{r} ≤ Q e^{hi}`;
* `tv_test_functions`: for a minorant `0 ≤ g ≤ f` with `0 < M ≤ ∫ g` and `∫ (f - g) ≤ U`,
  the normalised laws differ by at most `U / (M + U)` on every `[0, 1]`-valued test function;
* `tv_all_events`, `tv_cells`: the event form and the per-cell form reported by
  `run_certified_core`;
* `tv_restoration`: the certificate survives extension of both laws by the same Markov kernel;
* `tv_bound_range`: the reported `tv_bound` is `U / (M + U) ∈ [0, 1)` and monotone in `U`.

The core inequality: with `F = ∫ f`, `G = ∫ g`, `a = ∫ φ f`, `b = ∫ φ g` one has
`0 ≤ b ≤ G`, `0 ≤ a - b ≤ F - G`, hence `|a/F - b/G| ≤ (F - G)/F ≤ U/(M + U)`.
-/

namespace CascadeVNext.CertTv

open CascadeVNext
open Real MeasureTheory ProbabilityTheory

theorem cell_mass_enclosure : Spec.cell_mass_enclosure := by
  unfold Spec.cell_mass_enclosure
  intro Ω _ ν A r lo hi hA hνA hr hb
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hνA
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (r x)) (ν.restrict A) :=
    Real.continuous_exp.comp_aestronglyMeasurable hr
  have hint : Integrable (fun x => Real.exp (r x)) (ν.restrict A) := by
    refine Integrable.mono' (integrable_const (Real.exp hi)) hmeas ?_
    refine ae_restrict_of_forall_mem hA fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hb x hx).2
  have hlo : ∫ x in A, Real.exp lo ∂ν = ν.real A * Real.exp lo := by
    rw [setIntegral_const, smul_eq_mul]
  have hhi : ∫ x in A, Real.exp hi ∂ν = ν.real A * Real.exp hi := by
    rw [setIntegral_const, smul_eq_mul]
  constructor
  · rw [← hlo]
    exact integral_mono_ae (integrable_const _) hint
      (ae_restrict_of_forall_mem hA fun x hx => Real.exp_le_exp.mpr (hb x hx).1)
  · rw [← hhi]
    exact integral_mono_ae hint (integrable_const _)
      (ae_restrict_of_forall_mem hA fun x hx => Real.exp_le_exp.mpr (hb x hx).2)

theorem tv_test_functions : Spec.tv_test_functions := by
  unfold Spec.tv_test_functions
  intro Ω _ μ f g φ M U hf hg hg0 hgf hM hMg hU hφm hφ0 hφ1
  have hφb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]; exact hφ1 x
  have hφf : Integrable (fun x => φ x * f x) μ := hf.bdd_mul hφm hφb
  have hφg : Integrable (fun x => φ x * g x) μ := hg.bdd_mul hφm hφb
  have hD : ∫ x, (f x - g x) ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub hf hg
  have hab : ∫ x, φ x * f x ∂μ - ∫ x, φ x * g x ∂μ ≤ ∫ x, f x ∂μ - ∫ x, g x ∂μ := by
    rw [← integral_sub hφf hφg, ← hD]
    refine integral_mono (hφf.sub hφg) (hf.sub hg) fun x => ?_
    have h1 : 0 ≤ f x - g x := sub_nonneg.2 (hgf x)
    have := mul_le_mul_of_nonneg_right (hφ1 x) h1
    simp only
    nlinarith
  have hba : ∫ x, φ x * g x ∂μ ≤ ∫ x, φ x * f x ∂μ :=
    integral_mono hφg hφf fun x => mul_le_mul_of_nonneg_left (hgf x) (hφ0 x)
  have hb0 : 0 ≤ ∫ x, φ x * g x ∂μ := integral_nonneg fun x => mul_nonneg (hφ0 x) (hg0 x)
  have hbG : ∫ x, φ x * g x ∂μ ≤ ∫ x, g x ∂μ := integral_mono hφg hg fun x => by
    have := mul_le_mul_of_nonneg_right (hφ1 x) (hg0 x)
    simpa using this
  have hGF : ∫ x, g x ∂μ ≤ ∫ x, f x ∂μ := integral_mono hg hf hgf
  rw [hD] at hU
  generalize ∫ x, φ x * f x ∂μ = a at *
  generalize ∫ x, φ x * g x ∂μ = b at *
  generalize ∫ x, f x ∂μ = F at *
  generalize ∫ x, g x ∂μ = G at *
  have hG : 0 < G := lt_of_lt_of_le hM hMg
  have hF : 0 < F := hG.trans_le hGF
  have hFG : 0 < F * G := mul_pos hF hG
  have key : |a / F - b / G| ≤ (F - G) / F := by
    rw [div_sub_div _ _ hF.ne' hG.ne', ← mul_div_mul_right (F - G) F hG.ne', abs_div,
      abs_of_pos hFG]
    refine div_le_div_of_nonneg_right ?_ hFG.le
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hab hG.le, mul_le_mul_of_nonneg_left hGF hb0]
    · nlinarith [mul_le_mul_of_nonneg_left hba hG.le, mul_le_mul_of_nonneg_right hbG
        (sub_nonneg.2 hGF)]
  refine key.trans ?_
  have hU0 : 0 ≤ U := (sub_nonneg.2 hGF).trans hU
  rw [div_le_div_iff₀ hF (by linarith)]
  nlinarith [mul_le_mul hU hMg hM.le hU0]

theorem tv_all_events : Spec.tv_all_events := by
  unfold Spec.tv_all_events
  intro Ω _ μ f g M U hf hg hg0 hgf hM hMg hU A hA
  have T : Spec.tv_test_functions := tv_test_functions
  unfold Spec.tv_test_functions at T
  have e : ∀ h : Ω → ℝ, ∫ x, A.indicator 1 x * h x ∂μ = ∫ x in A, h x ∂μ := by
    intro h
    rw [← integral_indicator hA]
    congr 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have h := T μ f g (A.indicator 1) M U hf hg hg0 hgf hM hMg hU
    (measurable_const.indicator hA).aestronglyMeasurable
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  rwa [e f, e g] at h

theorem tv_cells : Spec.tv_cells := by
  unfold Spec.tv_cells
  intro Ω _ μ K _ cell f g a b uExt hcell hdisj hf hg hg0 hgf hsupp ha hb hext hpos A hA
  have T : Spec.tv_all_events := tv_all_events
  unfold Spec.tv_all_events at T
  have hS : MeasurableSet (⋃ k, cell k) := MeasurableSet.iUnion hcell
  have hsplit : ∀ h : Ω → ℝ, Integrable h μ →
      ∫ x in ⋃ k, cell k, h x ∂μ = ∑ k, ∫ x in cell k, h x ∂μ :=
    fun h hh => integral_iUnion_fintype hcell hdisj fun _ => hh.integrableOn
  have hgS : ∫ x in ⋃ k, cell k, g x ∂μ = ∫ x, g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hsupp x hx
  have hfS : ∫ x in ⋃ k, cell k, f x ∂μ + ∫ x in (⋃ k, cell k)ᶜ, f x ∂μ = ∫ x, f x ∂μ :=
    integral_add_compl hS hf
  have sa : ∑ k, a k ≤ ∑ k, ∫ x in cell k, g x ∂μ := Finset.sum_le_sum fun k _ => ha k
  have sb : ∑ k, ∫ x in cell k, f x ∂μ ≤ ∑ k, b k := Finset.sum_le_sum fun k _ => hb k
  rw [hsplit g hg] at hgS
  rw [hsplit f hf] at hfS
  refine T μ f g (∑ k, a k) (uExt + ∑ k, (b k - a k)) hf hg hg0 hgf hpos ?_ ?_ A hA
  · rw [← hgS]; exact sa
  · rw [integral_sub hf hg, Finset.sum_sub_distrib]
    linarith

/-- The `B`-mass of a kernel extension of a normalised density, as a test-function
integral. -/
private lemma compProd_real_eq {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (ρ : Ω → ℝ) (c : ℝ) (κ : Kernel Ω Y) [IsMarkovKernel κ]
    (hρm : Measurable ρ) (hρ : Integrable ρ μ) (hρ0 : ∀ x, 0 ≤ ρ x) (hc : 0 < c)
    {B : Set (Ω × Y)} (hB : MeasurableSet B) :
    ((μ.withDensity fun x => ENNReal.ofReal (ρ x / c)) ⊗ₘ κ).real B
      = (∫ x, (κ x (Prod.mk x ⁻¹' B)).toReal * ρ x ∂μ) / c := by
  have hρc : Integrable (fun x => ρ x / c) μ := hρ.div_const c
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (ρ x / c)) :=
    isFiniteMeasure_withDensity_ofReal hρc.hasFiniteIntegral
  have hφm : Measurable fun x => κ x (Prod.mk x ⁻¹' B) :=
    Kernel.measurable_kernel_prodMk_left hB
  have hφb : ∀ᵐ x ∂μ, ‖(κ x (Prod.mk x ⁻¹' B)).toReal‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hint : Integrable (fun x => (κ x (Prod.mk x ⁻¹' B)).toReal * (ρ x / c)) μ :=
    hρc.bdd_mul hφm.ennreal_toReal.aestronglyMeasurable hφb
  rw [Measure.real, Measure.compProd_apply hB,
    lintegral_withDensity_eq_lintegral_mul _ ((hρm.div_const c).ennreal_ofReal) hφm]
  have hpt : ∀ x, ((fun x => ENNReal.ofReal (ρ x / c)) * fun x => κ x (Prod.mk x ⁻¹' B)) x
      = ENNReal.ofReal ((κ x (Prod.mk x ⁻¹' B)).toReal * (ρ x / c)) := by
    intro x
    rw [Pi.mul_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  rw [lintegral_congr fun x => hpt x, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg (hρ0 x) hc.le)),
    ENNReal.toReal_ofReal (integral_nonneg fun x =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg (hρ0 x) hc.le)), ← integral_div]
  simp_rw [mul_div_assoc]

theorem tv_restoration : Spec.tv_restoration := by
  unfold Spec.tv_restoration
  intro Ω Y _ _ μ f g M U κ _ hfm hgm hf hg hg0 hgf hM hMg hU B hB
  have T : Spec.tv_test_functions := tv_test_functions
  unfold Spec.tv_test_functions at T
  have hG : 0 < ∫ x, g x ∂μ := lt_of_lt_of_le hM hMg
  have hF : 0 < ∫ x, f x ∂μ := hG.trans_le (integral_mono hg hf hgf)
  have hφm : Measurable fun x => κ x (Prod.mk x ⁻¹' B) :=
    Kernel.measurable_kernel_prodMk_left hB
  rw [compProd_real_eq μ f _ κ hfm hf (fun x => (hg0 x).trans (hgf x)) hF hB,
    compProd_real_eq μ g _ κ hgm hg hg0 hG hB]
  exact T μ f g (fun x => (κ x (Prod.mk x ⁻¹' B)).toReal) M U hf hg hg0 hgf hM hMg hU
    hφm.ennreal_toReal.aestronglyMeasurable (fun _ => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))

theorem tv_bound_range : Spec.tv_bound_range := by
  unfold Spec.tv_bound_range
  intro M U U' hM hU hUU'
  have h1 : 0 < M + U := by linarith
  have h2 : 0 < M + U' := by linarith
  unfold Cert.tvBound
  simp only [h1, h2, ↓reduceIte]
  refine ⟨trivial, div_nonneg hU h1.le, (div_lt_one h1).2 (by linarith), ?_⟩
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_left hUU' hM.le]

end CascadeVNext.CertTv

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.SoundRewrite

/-!
# Pass Exhaustiveness (Dependent Support Bounds) and Support-Matched Normalization Provenance

Formalizes Items 2 and 4 of `Numenomics/pudding#132`:

* **Part 1 — Dependent Support-Bound Exhaustiveness (`support_bounds_ref_var`):**
  * `SoundRewrite.restrictSupport_of_fst` — if a support predicate on `Θ × Z` depends only on the
    uneliminated coordinates `Θ` (i.e. `support_bounds_ref_var` is false for `z : Z`), and a
    `SoundRewrite (Θ × Z) Θ μ` has a first-coordinate-preserving Markov kernel `K`, then
    restricting `μ` to the support commutes with the rewrite and yields a `SoundRewrite` with
    reduced measure `r.ν.restrict S`.
  * `SoundRewrite.restrictSupport_deterministic_fst` — corresponding theorem for deterministic
    reparameterizations `(θ, z) ↦ (θ, f θ z)` (Pass 5 `NonCenter`).
  * `dependent_support_couples_marginal` — explicit counterexample showing that when `β ∈ (0, 1 - α)`
    references `α`, integrating out `α` over `(0, 1)` yields `1 - β` (not `1`), so a pass that
    eliminates `α` without respecting `support_bounds_ref_var` is unsound.

* **Part 2 — Support-Matched Normalization Admission Predicate (`NormalizationProvenance::Exact`):**
  * `ExactNormalizedPrior` — a measurable log-density whose integral over its declared support `S`
    equals `1`.
  * `exact_normalization_single` — single-variable exact normalization (`μ Set.univ = 1`).
  * `exact_normalization_dag_step` — inductive hierarchical DAG step: composing a normalized
    parent measure `μΘ` (`μΘ Set.univ = 1`) with a Markov conditional prior kernel yields exact
    total mass `1`.
  * `exact_normalization_plate` — product plate of `G` independent support-matched normalized
    priors has exact total mass `1`.
  * `truncated_normal_positive_mass_eq_half` — explicit counterexample showing `x : positive ~ N(0, 1)`
    integrates to `1 / 2 ≠ 1` over `(0, ∞)`, justifying the rejection of support-mismatched priors
    in `audit_normalization_provenance`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumenomicsPPL

/-! ## Part 1: Dependent Support-Bound Exhaustiveness -/

/-- A support predicate `inSupport : Θ × Z → Prop` is independent of the eliminated/reparameterized
coordinate `Z` when it factors through the first projection `Prod.fst`. -/
def SupportIndependentOfSnd {Θ Z : Type*} (inSupport : Θ × Z → Prop) : Prop :=
  ∀ θ z₁ z₂, inSupport (θ, z₁) ↔ inSupport (θ, z₂)

/-- A Markov kernel `K : Kernel Θ (Θ × Z)` is fiberwise over `Θ` when for every `θ` and every
measurable base set `S ⊆ Θ`, `K θ (S ×ˢ Set.univ) = S.indicator 1 θ`.
Both Pass 3 (`discretePosteriorKernel`) and Pass 4 (`gaussBlockKernel` / `mvGaussBlockKernel`)
produce fiberwise kernels centered at `θ`. -/
def IsFiberwiseKernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : Kernel Θ (Θ × Z)) : Prop :=
  ∀ (θ : Θ) (S : Set Θ), MeasurableSet S →
    K θ (S ×ˢ Set.univ) = S.indicator 1 θ

/-- Restricting a fiberwise kernel `K θ` to `s ∩ (S ×ˢ Set.univ)` multiplies `K θ s` by
`S.indicator 1 θ`. -/
lemma fiberwise_apply_inter_prod_univ {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {K : Kernel Θ (Θ × Z)} (hK : IsMarkovKernel K) (hfib : IsFiberwiseKernel K)
    (θ : Θ) {S : Set Θ} (hS : MeasurableSet S) {s : Set (Θ × Z)} (hs : MeasurableSet s) :
    K θ (s ∩ (S ×ˢ Set.univ)) = S.indicator 1 θ * K θ s := by
  by_cases hθ : θ ∈ S
  · simp only [Set.indicator_of_mem hθ, Pi.one_apply, one_mul]
    have hcompl : K θ ((S ×ˢ Set.univ)ᶜ) = 0 := by
      have h1 : K θ (S ×ˢ Set.univ) = 1 := by
        rw [hfib θ S hS, Set.indicator_of_mem hθ, Pi.one_apply]
      have htot : K θ (S ×ˢ Set.univ) + K θ ((S ×ˢ Set.univ)ᶜ) = K θ Set.univ := by
        rw [← measure_union disjoint_compl_right (hS.prod MeasurableSet.univ).compl,
          Set.union_compl_self]
      have huniv : K θ Set.univ = 1 := IsProbabilityMeasure.measure_univ
      rw [h1, huniv] at htot
      exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using htot)
    have hsub : K θ (s \ (S ×ˢ Set.univ)) = 0 :=
      measure_mono_null (fun x hx => hx.2) hcompl
    have hunion : s = (s ∩ (S ×ˢ Set.univ)) ∪ (s \ (S ×ˢ Set.univ)) :=
      (Set.inter_union_sdiff s (S ×ˢ Set.univ)).symm
    have hdisj : Disjoint (s ∩ (S ×ˢ Set.univ)) (s \ (S ×ˢ Set.univ)) :=
      Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    calc
      K θ (s ∩ (S ×ˢ Set.univ))
          = K θ (s ∩ (S ×ˢ Set.univ)) + K θ (s \ (S ×ˢ Set.univ)) := by rw [hsub, add_zero]
      _ = K θ ((s ∩ (S ×ˢ Set.univ)) ∪ (s \ (S ×ˢ Set.univ))) :=
          (measure_union hdisj (hs.diff (hS.prod MeasurableSet.univ))).symm
      _ = K θ s := by rw [← hunion]
  · simp only [Set.indicator_of_notMem hθ, zero_mul]
    have h0 : K θ (S ×ˢ Set.univ) = 0 := by
      rw [hfib θ S hS, Set.indicator_of_notMem hθ]
    exact measure_mono_null Set.inter_subset_right h0

/-- Exhaustiveness soundness for Pass 3 (`HmmMarginal`) and Pass 4 (`LogQuadBlockDiag`,
`LogQuadBlockDiagMv`): when the declared support of all remaining variables depends only on `Θ`
(i.e. `support_bounds_ref_var` is false for the eliminated variable `Z`), restricting the joint
measure to `S ×ˢ Set.univ` commutes with any fiberwise `SoundRewrite (Θ × Z) Θ μ`. -/
def SoundRewrite.restrictSupport_of_fst {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {μ : Measure (Θ × Z)} (r : SoundRewrite (Θ × Z) Θ μ)
    (hfib : IsFiberwiseKernel r.K)
    (S : Set Θ) (hS : MeasurableSet S) :
    SoundRewrite (Θ × Z) Θ (μ.restrict (S ×ˢ Set.univ)) where
  ν := r.ν.restrict S
  K := r.K
  markov := r.markov
  sound := by
    ext s hs
    have hsound := congrArg (fun m : Measure (Θ × Z) => m (s ∩ (S ×ˢ Set.univ))) r.sound
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.restrict_apply hs, ← hsound,
      Measure.bind_apply (hs.inter (hS.prod MeasurableSet.univ)) (Kernel.aemeasurable _),
      ← lintegral_indicator hS]
    refine lintegral_congr fun θ => ?_
    rw [fiberwise_apply_inter_prod_univ r.markov hfib θ hS hs]
    by_cases hθ : θ ∈ S <;> simp [hθ]

/-- Exhaustiveness soundness for Pass 5 (`NonCenter`) and any deterministic fiberwise
reparameterization `(θ, z) ↦ (θ, f θ z)`: restricting to a support `S ×ˢ Set.univ` that does not
reference `z` commutes with the reparameterization. -/
def SoundRewrite.restrictSupport_deterministic_fst
    {Θ Z₁ Z₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {μ : Measure (Θ × Z₁)} {ν : Measure (Θ × Z₂)}
    (f : Θ → Z₂ → Z₁)
    (hf : Measurable (fun p : Θ × Z₂ => (p.1, f p.1 p.2)))
    (hmap : ν.map (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) = μ)
    (S : Set Θ) (hS : MeasurableSet S) :
    SoundRewrite (Θ × Z₁) (Θ × Z₂) (μ.restrict (S ×ˢ Set.univ)) :=
  SoundRewrite.ofDeterministic
    (ν := ν.restrict (S ×ˢ Set.univ))
    (fun p : Θ × Z₂ => (p.1, f p.1 p.2))
    hf
    (by
      ext s hs
      rw [Measure.map_apply hf hs, Measure.restrict_apply hs, ← hmap,
        Measure.map_apply hf (hs.inter (hS.prod MeasurableSet.univ)),
        Measure.restrict_apply (hf hs)]
      congr 1)

/-- Necessity counterexample for `support_bounds_ref_var`: for dependent support
`α ∈ (0, 1)`, `β ∈ (0, 1 - α)` (as in GARCH(1,1) `α + β < 1`), integrating the indicator
`1_{α ∈ (0, 1), β ∈ (0, 1 - α)}` over `α` yields `1 - β`, which varies with `β` and does NOT equal
the naive independent integral `1`. Eliminating `α` while ignoring `β`'s dependent support bound
is therefore unsound. -/
theorem dependent_support_couples_marginal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ α in Set.Ioo (0 : ℝ) 1, (if β < 1 - α then (1 : ℝ) else 0) = 1 - β := by
  have hrewrite :
      (fun α : ℝ => if β < 1 - α then (1 : ℝ) else 0) =
        (Set.Iio (1 - β)).indicator (fun _ => (1 : ℝ)) := by
    funext α
    by_cases h : β < 1 - α
    · have h' : α < 1 - β := by linarith
      simp [h, Set.indicator_of_mem, h']
    · have h' : ¬ α < 1 - β := by linarith
      simp [h, Set.indicator_of_notMem, h']
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (1 - β) = Set.Ioo (0 : ℝ) (1 - β) := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · intro ⟨⟨h0, _⟩, hlt⟩
      exact ⟨h0, hlt⟩
    · intro ⟨h0, hlt⟩
      exact ⟨⟨h0, by linarith⟩, hlt⟩
  rw [hrewrite, setIntegral_indicator measurableSet_Iio, hinter,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
  ring

/-! ## Part 2: Support-Matched Normalization Admission Predicate -/

/-- A prior factor `logp` on a declared measurable support `S` with base measure `base` is
*support-matched normalized* when `∫_{x ∈ S} exp(logp x) d(base) = 1`. -/
structure ExactNormalizedPrior {X : Type*} [MeasurableSpace X]
    (base : Measure X) (S : Set X) where
  /-- Measurable log-density function. -/
  logp : X → ℝ
  /-- Measurability of `logp`. -/
  measurable_logp : Measurable logp
  /-- Measurability of the declared support `S`. -/
  measurable_support : MeasurableSet S
  /-- Exact normalization on the declared support `S`. -/
  integral_eq_one :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp x)) ∂base = 1

/-- The measure denoted by a single `ExactNormalizedPrior` over its declared support `S`. -/
def ExactNormalizedPrior.measure {X : Type*} [MeasurableSpace X]
    {base : Measure X} {S : Set X} (p : ExactNormalizedPrior base S) : Measure X :=
  (base.restrict S).withDensity (fun x => ENNReal.ofReal (Real.exp (p.logp x)))

/-- A single support-matched normalized prior has exact total mass `1` (`NormalizationProvenance::Exact`). -/
theorem exact_normalization_single {X : Type*} [MeasurableSpace X]
    {base : Measure X} {S : Set X} (p : ExactNormalizedPrior base S) :
    p.measure Set.univ = 1 := by
  unfold ExactNormalizedPrior.measure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact p.integral_eq_one

/-- `ExactNormalizedPrior.measure` is a probability measure. -/
instance exact_normalization_single_isProb {X : Type*} [MeasurableSpace X]
    {base : Measure X} {S : Set X} (p : ExactNormalizedPrior base S) :
    IsProbabilityMeasure p.measure :=
  ⟨exact_normalization_single p⟩

/-- Inductive DAG admission theorem for `audit_normalization_provenance`:
if the already-admitted parent variables define a probability measure `μΘ` (`μΘ Set.univ = 1`),
and the next topologically ordered variable has a single normalized conditional prior kernel `κ`
matching its declared support (`IsMarkovKernel κ`) with no modifiers or unnormalized `Potential`
factors, then the extended joint measure `μΘ ⊗ₘ κ` has exact normalizing constant `1`. -/
theorem exact_normalization_dag_step {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (μΘ : Measure Θ) [IsProbabilityMeasure μΘ]
    (κ : Kernel Θ X) [IsMarkovKernel κ] :
    (μΘ ⊗ₘ κ) Set.univ = 1 := by
  exact IsProbabilityMeasure.measure_univ

/-- Plate admission theorem: an independent plate of `G` support-matched normalized priors has
exact total mass `1`. -/
theorem exact_normalization_plate {X : Type*} [MeasurableSpace X] {G : ℕ}
    (base : Fin G → Measure X) (S : Fin G → Set X)
    (p : ∀ g : Fin G, ExactNormalizedPrior (base g) (S g)) :
    (Measure.pi fun g => (p g).measure) Set.univ = 1 := by
  have : ∀ g, IsProbabilityMeasure (p g).measure := fun g => exact_normalization_single_isProb (p g)
  exact IsProbabilityMeasure.measure_univ

/-- Counterexample justifying support-matching in `audit_normalization_provenance`:
declaring `x : positive ~ normal(0, 1)` restricts the standard normal density to `(0, ∞)`, whose
total mass is `1 / 2 ≠ 1` (missing the `log 2` truncation normalizer), so it must NOT receive
`NormalizationProvenance::Exact`. -/
theorem truncated_normal_positive_mass_eq_half :
    ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x = 1 / 2 := by
  have hsymm : ∀ x : ℝ, gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
    intro x
    simp [gaussianPDF, gaussianPDFReal]
  have hneg :
      ∫⁻ x in Set.Iio (0 : ℝ), gaussianPDF 0 1 x =
        ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x := by
    have hmap :
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).map (fun x : ℝ => -x) =
          (volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)) := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : (fun x : ℝ => -x) ⁻¹' s ∩ Set.Ioi (0 : ℝ) =
          (fun x : ℝ => -x) ⁻¹' (s ∩ Set.Iio (0 : ℝ)) := by
        ext x
        simp
      rw [hpre]
      exact hmp.measure_preimage (hs.inter measurableSet_Iio).nullMeasurableSet
    rw [← hmap, lintegral_map (measurable_gaussianPDF 0 1) measurable_neg]
    exact lintegral_congr fun x => hsymm x
  have htot :
      (∫⁻ x in Set.Iio (0 : ℝ), gaussianPDF 0 1 x) +
        (∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) = 1 := by
    rw [← lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun x hx1 hx2 =>
        not_lt.mpr (le_of_lt hx1) hx2)]
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [ae_eq_set]
      have h1 : ((Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) \ Set.univ : Set ℝ) = ∅ := by simp
      have h2 : (Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) : Set ℝ) = {0} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, true_and, not_or, not_lt]
        exact ⟨fun ⟨a, b⟩ => le_antisymm b a, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [h1, h2]
      exact ⟨by simp, Real.volume_singleton⟩
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
    exact lintegral_gaussianPDF_eq_one 0 one_ne_zero
  rw [hneg] at htot
  have h2 : (2 : ℝ≥0∞) * (∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) = 1 := by
    rw [two_mul]
    exact htot
  calc
    ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by rw [mul_one, one_div]

theorem truncated_normal_positive_mass_ne_one :
    ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x ≠ 1 := by
  rw [truncated_normal_positive_mass_eq_half]
  intro h
  have h2 : (1 : ℝ≥0∞) = 2 := by
    calc
      (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * 2 := by
        rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ = 1 * 2 := by rw [h]
      _ = 2 := one_mul 2
  norm_num at h2

end NumenomicsPPL

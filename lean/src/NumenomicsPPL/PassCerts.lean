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
  * `SupportSpec` / `SupportSpec.passAdmissionFree` — models the syntactic pass admission check
    `!support_bounds_ref_var(pre, eliminated_var)`.
  * `supportIndependent_of_passAdmission` & `jointSupport_eq_base_prod_univ` — derives
    `SupportIndependentOfSnd` and cylindrical factorization `jointSupport = baseSupport ×ˢ Set.univ`
    directly from the pass admission predicate.
  * `SoundRewrite.restrictSupport_of_passAdmission` &
    `SoundRewrite.restrictSupport_deterministic_of_passAdmission` — end-to-end Pass 3/4 and Pass 5
    soundness theorems taking `passAdmissionFree` directly.
  * `dependent_support_couples_marginal` — explicit counterexample showing that when `β ∈ (0, 1 - α)`
    references `α`, integrating out `α` over `(0, 1)` yields `1 - β ≠ 1`.

* **Part 2 — Support-Matched Normalization Admission Predicate (`NormalizationProvenance::Exact`):**
  * `DistFamily`, `SupportKind`, `FactorModifier`, `familyMatchesSupport`, `PriorFactor`,
    `PriorModel`, and `AdmittedExactNormalization` — explicitly model all structural admission
    conditions checked by `audit_normalization_provenance` (no raw potentials, no factor modifiers,
    unique prior per variable, family/support match, and DAG topological order).
  * `admittedJointMeasure` & `exact_normalization_of_admitted_model` — constructs the iterated
    joint prior measure from atomic factor densities and derives total mass `= 1` by induction
    from `AdmittedExactNormalization`.
  * Necessity counterexamples for every rejected condition: support mismatch
    (`truncated_normal_positive_mass_eq_half`), duplicate prior
    (`duplicate_standard_normal_mass_ne_one`), and unnormalized raw potential
    (`raw_potential_shift_mass_ne_one`).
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

/-- Structural specification of variable support declarations on `Θ × Z`, pairing each variable's
semantic support predicate with the syntactic AST predicate `boundsRefSnd`
(`support_bounds_ref_var` in `numenomics-cert`). -/
structure SupportSpec (ι Θ Z : Type*) where
  /-- Semantic support constraint for variable `i`. -/
  inVarSupport : ι → Θ × Z → Prop
  /-- Syntactic pass check: `true` if variable `i`'s support bounds reference `Z`. -/
  boundsRefSnd : ι → Bool
  /-- Soundness of the syntactic dependency check: if `boundsRefSnd i = false`, variable `i`'s
  support predicate is invariant under changing `Z`. -/
  boundsRefSnd_sound :
    ∀ i, boundsRefSnd i = false → ∀ θ z₁ z₂, inVarSupport i (θ, z₁) ↔ inVarSupport i (θ, z₂)

/-- The pass admission predicate `!support_bounds_ref_var(pre, eliminated_var)`:
no variable's declared support bounds reference the eliminated/reparameterized coordinate `Z`. -/
def SupportSpec.passAdmissionFree {ι Θ Z : Type*} (spec : SupportSpec ι Θ Z) : Prop :=
  ∀ i, spec.boundsRefSnd i = false

/-- Joint declared support set `{ p : Θ × Z | ∀ i, spec.inVarSupport i p }`. -/
def SupportSpec.jointSupport {ι Θ Z : Type*} (spec : SupportSpec ι Θ Z) : Set (Θ × Z) :=
  { p | ∀ i, spec.inVarSupport i p }

/-- Base support projection `{ θ : Θ | ∃ z, (θ, z) ∈ spec.jointSupport }`. -/
def SupportSpec.baseSupport {ι Θ Z : Type*} (spec : SupportSpec ι Θ Z) : Set Θ :=
  { θ | ∃ z, (θ, z) ∈ spec.jointSupport }

/-- The pass admission predicate `passAdmissionFree` implies semantic support independence
`SupportIndependentOfSnd` on the joint support set. -/
theorem supportIndependent_of_passAdmission {ι Θ Z : Type*} (spec : SupportSpec ι Θ Z)
    (hadmit : spec.passAdmissionFree) :
    SupportIndependentOfSnd (fun p => p ∈ spec.jointSupport) := by
  intro θ z₁ z₂
  simp only [SupportSpec.jointSupport, Set.mem_ofPred_eq]
  constructor
  · intro h i
    exact (spec.boundsRefSnd_sound i (hadmit i) θ z₁ z₂).mp (h i)
  · intro h i
    exact (spec.boundsRefSnd_sound i (hadmit i) θ z₁ z₂).mpr (h i)

/-- Any support-independent subset of `Θ × Z` (for nonempty `Z`) is cylindrical:
`A = { θ | ∃ z, (θ, z) ∈ A } ×ˢ Set.univ`. -/
theorem set_eq_prod_univ_of_supportIndependent {Θ Z : Type*} [Nonempty Z]
    (A : Set (Θ × Z)) (hind : SupportIndependentOfSnd (fun p => p ∈ A)) :
    A = { θ | ∃ z, (θ, z) ∈ A } ×ˢ Set.univ := by
  ext ⟨θ, z⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  constructor
  · intro h
    exact ⟨z, h⟩
  · rintro ⟨z', hz'⟩
    exact (hind θ z' z).mp hz'

/-- Derived cylindrical factorization of `spec.jointSupport` directly from the pass admission
predicate `spec.passAdmissionFree`. -/
theorem jointSupport_eq_base_prod_univ {ι Θ Z : Type*} [Nonempty Z]
    (spec : SupportSpec ι Θ Z) (hadmit : spec.passAdmissionFree) :
    spec.jointSupport = spec.baseSupport ×ˢ Set.univ :=
  set_eq_prod_univ_of_supportIndependent spec.jointSupport
    (supportIndependent_of_passAdmission spec hadmit)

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
`LogQuadBlockDiagMv`) on a cylindrical support `S ×ˢ Set.univ`. -/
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

/-- End-to-end Pass 3/4 exhaustiveness soundness derived directly from the syntactic pass admission
predicate `spec.passAdmissionFree` (`!support_bounds_ref_var`): derives cylindrical support and
produces a `SoundRewrite` for `μ.restrict spec.jointSupport`. -/
def SoundRewrite.restrictSupport_of_passAdmission
    {ι Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] [Nonempty Z]
    {μ : Measure (Θ × Z)} (r : SoundRewrite (Θ × Z) Θ μ)
    (hfib : IsFiberwiseKernel r.K)
    (spec : SupportSpec ι Θ Z)
    (hadmit : spec.passAdmissionFree)
    (hS : MeasurableSet spec.baseSupport) :
    SoundRewrite (Θ × Z) Θ (μ.restrict spec.jointSupport) :=
  (jointSupport_eq_base_prod_univ spec hadmit).symm ▸
    r.restrictSupport_of_fst hfib spec.baseSupport hS

/-- Exhaustiveness soundness for Pass 5 (`NonCenter`) and any deterministic fiberwise
reparameterization `(θ, z) ↦ (θ, f θ z)` on a cylindrical support `S ×ˢ Set.univ`. -/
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

/-- End-to-end Pass 5 (`NonCenter`) exhaustiveness soundness derived directly from the syntactic
pass admission predicate `spec.passAdmissionFree`. -/
def SoundRewrite.restrictSupport_deterministic_of_passAdmission
    {ι Θ Z₁ Z₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [Nonempty Z₁]
    {μ : Measure (Θ × Z₁)} {ν : Measure (Θ × Z₂)}
    (f : Θ → Z₂ → Z₁)
    (hf : Measurable (fun p : Θ × Z₂ => (p.1, f p.1 p.2)))
    (hmap : ν.map (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) = μ)
    (spec : SupportSpec ι Θ Z₁)
    (hadmit : spec.passAdmissionFree)
    (hS : MeasurableSet spec.baseSupport) :
    SoundRewrite (Θ × Z₁) (Θ × Z₂) (μ.restrict spec.jointSupport) :=
  (jointSupport_eq_base_prod_univ spec hadmit).symm ▸
    SoundRewrite.restrictSupport_deterministic_fst f hf hmap spec.baseSupport hS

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

/-- A single support-matched normalized prior has exact total mass `1`. -/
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

/-- Distribution families checked by `audit_normalization_provenance`. -/
inductive DistFamily where
  | normal
  | halfNormal
  | exponential
  | gamma
  | beta
  deriving DecidableEq, Repr

/-- Declared scalar variable supports checked by `audit_normalization_provenance`. -/
inductive SupportKind where
  | real
  | positive
  | unit
  deriving DecidableEq, Repr

/-- Factor modifiers checked by `audit_normalization_provenance`. -/
inductive FactorModifier where
  | none
  | trunc
  | cens
  | weight
  | mi
  deriving DecidableEq, Repr

/-- Exact family-to-support compatibility table mirroring `audit_normalization_provenance`.
In particular, `normal` on `positive` returns `false` (truncated support drops `log 2`). -/
def familyMatchesSupport : DistFamily → SupportKind → Bool
  | .normal, .real => true
  | .halfNormal, .positive => true
  | .exponential, .positive => true
  | .gamma, .positive => true
  | .beta, .unit => true
  | _, _ => false

/-- Measurable subset of `ℝ` denoted by each `SupportKind`. -/
def supportSet : SupportKind → Set ℝ
  | .real => Set.univ
  | .positive => Set.Ioi 0
  | .unit => Set.Ioo 0 1

theorem measurableSet_supportSet (s : SupportKind) : MeasurableSet (supportSet s) := by
  cases s with
  | real => exact MeasurableSet.univ
  | positive => exact measurableSet_Ioi
  | unit => exact measurableSet_Ioo

/-- Structural factor in a prior-only hierarchical model over `n` topologically ordered
variables `0, …, n - 1`. Each `priorDist` targeting variable `target` depends only on
strictly earlier parent coordinates `Fin target.val → ℝ`. -/
inductive PriorFactor (n : ℕ) where
  | priorDist (target : Fin n) (family : DistFamily) (modifier : FactorModifier)
      (logp : (Fin target.val → ℝ) → ℝ → ℝ)
  | rawPotential (logp : (Fin n → ℝ) → ℝ)

/-- Whether factor `f` is a `priorDist` targeting variable `i`. -/
def PriorFactor.targets {n : ℕ} (i : Fin n) : PriorFactor n → Prop
  | .priorDist t _ _ _ => t = i
  | .rawPotential _ => False

/-- A prior-only hierarchical model over `n` topologically ordered variables, together with the
library soundness contract that every unmodified support-matched distribution family integrates
to `1` over its matching support. -/
structure PriorModel (n : ℕ) where
  /-- Declared support of each variable `i : Fin n`. -/
  varSupport : Fin n → SupportKind
  /-- List of factors in the model IR. -/
  factors : List (PriorFactor n)
  /-- Library normalization soundness for unmodified, support-matched built-in distributions. -/
  dist_measurable :
    ∀ (t : Fin n) (fam : DistFamily) (logp : (Fin t.val → ℝ) → ℝ → ℝ),
      PriorFactor.priorDist t fam .none logp ∈ factors →
      familyMatchesSupport fam (varSupport t) = true →
      Measurable (fun p : (Fin t.val → ℝ) × ℝ => logp p.1 p.2)
  dist_normalized :
    ∀ (t : Fin n) (fam : DistFamily) (logp : (Fin t.val → ℝ) → ℝ → ℝ),
      PriorFactor.priorDist t fam .none logp ∈ factors →
      familyMatchesSupport fam (varSupport t) = true →
      ∀ parents : Fin t.val → ℝ,
        ∫⁻ x in supportSet (varSupport t),
          ENNReal.ofReal (Real.exp (logp parents x)) ∂(volume : Measure ℝ) = 1

/-- Explicit structural admission predicate for `NormalizationProvenance::Exact`:
1. No raw `potential(...)` factors.
2. No factor modifiers (`trunc`, `cens`, `weight`, `mi`).
3. Every variable `i : Fin n` has a **unique** `priorDist` factor targeting `i` (no flat/missing
   priors and no duplicate double-priors).
4. Every variable's prior family matches its declared support (`familyMatchesSupport = true`). -/
structure AdmittedExactNormalization {n : ℕ} (M : PriorModel n) : Prop where
  /-- No unnormalized raw `potential` factors. -/
  no_raw_potentials : ∀ f ∈ M.factors, ∀ lp, f ≠ PriorFactor.rawPotential lp
  /-- No factor modifiers (`trunc`, `cens`, `weight`, `mi`). -/
  no_modifiers :
    ∀ f ∈ M.factors, ∀ t fam mod lp,
      f = PriorFactor.priorDist t fam mod lp → mod = FactorModifier.none
  /-- Every variable `i : Fin n` is targeted by a unique factor in `M.factors`. -/
  unique_prior : ∀ i : Fin n, ∃! f, f ∈ M.factors ∧ f.targets i
  /-- Every distribution factor matches the declared support of its target variable. -/
  support_matched :
    ∀ t fam mod lp,
      PriorFactor.priorDist t fam mod lp ∈ M.factors →
      familyMatchesSupport fam (M.varSupport t) = true

/-- Helper: given a measurable conditional log-density `logp : Θ → ℝ → ℝ` that integrates to `1`
over `S ⊆ ℝ` for every parent `θ : Θ`, build the conditional probability kernel on `ℝ` via
`withDensity` on `volume.restrict S` and prove it is a Markov kernel. -/
def conditionalPriorKernel {Θ : Type*} [MeasurableSpace Θ]
    (S : Set ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2)) :
    Kernel Θ ℝ where
  toFun θ := ((volume : Measure ℝ).restrict S).withDensity
    (fun x => ENNReal.ofReal (Real.exp (logp θ x)))
  measurable' := by
    have hfm : Measurable (fun p : Θ × ℝ => ENNReal.ofReal (Real.exp (logp p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hmeas)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have heq :
        (fun θ : Θ => (((volume : Measure ℝ).restrict S).withDensity
          (fun x => ENNReal.ofReal (Real.exp (logp θ x)))) A) =
        (fun θ : Θ => ∫⁻ x, ENNReal.ofReal (Real.exp (logp θ x))
          ∂(((volume : Measure ℝ).restrict S).restrict A)) := by
      funext θ
      exact withDensity_apply _ hA
    rw [heq]
    exact hfm.lintegral_prod_right'

theorem conditionalPriorKernel_apply {Θ : Type*} [MeasurableSpace Θ]
    (S : Set ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2))
    (θ : Θ) {A : Set ℝ} (hA : MeasurableSet A) :
    conditionalPriorKernel S logp hmeas θ A =
      ∫⁻ x in A ∩ S, ENNReal.ofReal (Real.exp (logp θ x)) ∂(volume : Measure ℝ) := by
  change (((volume : Measure ℝ).restrict S).withDensity
    (fun x => ENNReal.ofReal (Real.exp (logp θ x)))) A = _
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- The `withDensity` kernel constructed from an admitted support-matched conditional log-density
is provably a Markov kernel (`IsMarkovKernel`). -/
theorem conditionalPriorKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (S : Set ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2))
    (hnorm : ∀ θ : Θ, ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp θ x)) ∂(volume : Measure ℝ) = 1) :
    IsMarkovKernel (conditionalPriorKernel S logp hmeas) := by
  refine ⟨fun θ => ⟨?_⟩⟩
  rw [conditionalPriorKernel_apply S logp hmeas θ MeasurableSet.univ, Set.univ_inter]
  exact hnorm θ

/-- Extract the unique admitted conditional density `(fam, logp)` for variable `i : Fin n` from
`AdmittedExactNormalization M`, deriving measurability and support-matched normalization directly
from the structural admission predicates. -/
theorem admitted_step_spec {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) :
    ∃ (logp : (Fin i.val → ℝ) → ℝ → ℝ),
      Measurable (fun p : (Fin i.val → ℝ) × ℝ => logp p.1 p.2) ∧
      ∀ parents : Fin i.val → ℝ,
        ∫⁻ x in supportSet (M.varSupport i),
          ENNReal.ofReal (Real.exp (logp parents x)) ∂(volume : Measure ℝ) = 1 := by
  obtain ⟨f, ⟨hf_mem, hf_tgt⟩, _⟩ := hadmit.unique_prior i
  cases f with
  | rawPotential lp =>
    exact absurd rfl (hadmit.no_raw_potentials _ hf_mem lp)
  | priorDist t fam mod lp =>
    simp only [PriorFactor.targets] at hf_tgt
    subst hf_tgt
    have hmod : mod = FactorModifier.none := hadmit.no_modifiers _ hf_mem t fam mod lp rfl
    subst hmod
    have hmatch : familyMatchesSupport fam (M.varSupport t) = true :=
      hadmit.support_matched t fam .none lp hf_mem
    exact ⟨lp, M.dist_measurable t fam lp hf_mem hmatch, M.dist_normalized t fam lp hf_mem hmatch⟩

/-- Extend a `(k)`-dimensional prefix vector with a new coordinate `x : ℝ` to get a
`(k + 1)`-dimensional vector `Fin (k + 1) → ℝ`. -/
def snocCoord {k : ℕ} (p : (Fin k → ℝ) × ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc p.1 p.2

theorem measurable_snocCoord {k : ℕ} : Measurable (snocCoord (k := k)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simpa [snocCoord] using measurable_snd
  · intro i
    simpa [snocCoord, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- Iterated joint prior measure of an admitted `PriorModel n` over its first `k ≤ n` variables,
built directly from the atomic `withDensity` conditional factors (not assuming a Markov kernel). -/
def admittedPrefixMeasure {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M) :
    ∀ (k : ℕ), k ≤ n → Measure (Fin k → ℝ)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, hk =>
    let prev := admittedPrefixMeasure M hadmit k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    let hspec := admitted_step_spec M hadmit i
    let κ := conditionalPriorKernel (supportSet (M.varSupport i))
      hspec.choose hspec.choose_spec.1
    (prev ⊗ₘ κ).map snocCoord

/-- Inductive normalization theorem derived directly from the structural admission predicate
`AdmittedExactNormalization M`: for every prefix `k ≤ n`, the joint prior measure built from the
atomic factor densities is a probability measure with exact total mass `1`. -/
theorem exact_normalization_prefix_of_admitted {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    ∀ (k : ℕ) (hk : k ≤ n), IsProbabilityMeasure (admittedPrefixMeasure M hadmit k hk)
  | 0, _ => by
    unfold admittedPrefixMeasure
    infer_instance
  | k + 1, hk => by
    have hprev : IsProbabilityMeasure (admittedPrefixMeasure M hadmit k (Nat.le_of_succ_le hk)) :=
      exact_normalization_prefix_of_admitted M hadmit k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    let hspec := admitted_step_spec M hadmit i
    have hmarkov : IsMarkovKernel (conditionalPriorKernel (supportSet (M.varSupport i))
        hspec.choose hspec.choose_spec.1) :=
      conditionalPriorKernel_isMarkov _ _ hspec.choose_spec.1 hspec.choose_spec.2
    have hcomp : IsProbabilityMeasure
        (admittedPrefixMeasure M hadmit k (Nat.le_of_succ_le hk) ⊗ₘ
          conditionalPriorKernel (supportSet (M.varSupport i))
            hspec.choose hspec.choose_spec.1) := inferInstance
    unfold admittedPrefixMeasure
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_snocCoord MeasurableSet.univ, Set.preimage_univ]
    exact hcomp.measure_univ

/-- Full-model normalization theorem: every `PriorModel n` satisfying the structural admission
predicate `AdmittedExactNormalization M` (no raw potentials, no modifiers, unique prior per
variable, family/support match, DAG topological order) has exact total prior mass `1`
(`NormalizationProvenance::Exact`). -/
theorem exact_normalization_of_admitted_model {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    admittedPrefixMeasure M hadmit n le_rfl Set.univ = 1 :=
  @IsProbabilityMeasure.measure_univ _ _ _
    (exact_normalization_prefix_of_admitted M hadmit n le_rfl)

/-- Inductive DAG step (composing a normalized parent measure with a Markov conditional prior). -/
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

/-! ## Necessity Counterexamples for Normalization Admission Conditions -/

/-- Support mismatch is rejected syntactically (`normal` on `positive`). -/
theorem normal_on_positive_rejected :
    familyMatchesSupport .normal .positive = false := rfl

/-- Counterexample 1 (support mismatch): declaring `x : positive ~ normal(0, 1)` restricts the
standard normal density to `(0, ∞)`, whose total mass is `1 / 2 ≠ 1` (missing `log 2`). -/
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

/-- Counterexample 2 (duplicate prior): placing two `normal(0, 1)` priors on the same variable
multiplies the density by itself, yielding total mass strictly less than `1` (`≤ 1 / √(2π) < 1`),
justifying the `unique_prior` admission requirement. -/
theorem duplicate_standard_normal_mass_ne_one :
    ∫⁻ x : ℝ, gaussianPDF 0 1 x * gaussianPDF 0 1 x ≠ 1 := by
  have hbound : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    intro x
    unfold gaussianPDF gaussianPDFReal
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
      norm_num at hsq ⊢
      linarith
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      norm_num
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hsqrt
    have hexp_nn : 0 ≤ Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := (Real.exp_pos _).le
    calc
      (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0)))
          ≤ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := mul_one _
      _ ≤ 1 / 2 := hinv
  have hle :
      ∫⁻ x : ℝ, gaussianPDF 0 1 x * gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      ∫⁻ x : ℝ, gaussianPDF 0 1 x * gaussianPDF 0 1 x
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal (1 / 2 : ℝ) * gaussianPDF 0 1 x :=
            lintegral_mono fun x => mul_le_mul_of_nonneg_right (hbound x) bot_le
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x : ℝ, gaussianPDF 0 1 x :=
            lintegral_const_mul _ (measurable_gaussianPDF 0 1)
      _ = ENNReal.ofReal (1 / 2 : ℝ) * 1 := by rw [lintegral_gaussianPDF_eq_one 0 one_ne_zero]
      _ = ENNReal.ofReal (1 / 2 : ℝ) := mul_one _
  intro heq
  rw [heq] at hle
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) := by simp
  rw [h1, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle

/-- Counterexample 3 (raw potential): adding a non-zero constant `potential += c` (`c ≠ 0`) to a
normalized prior scales total mass to `exp(c) ≠ 1`, justifying `no_raw_potentials`. -/
theorem raw_potential_shift_mass_ne_one {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp c) * gaussianPDF 0 1 x ≠ 1 := by
  rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1),
    lintegral_gaussianPDF_eq_one 0 one_ne_zero, mul_one]
  intro h
  have h1 : ENNReal.ofReal (Real.exp c) = ENNReal.ofReal (1 : ℝ) := by simpa using h
  have hexp : Real.exp c = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos c).le (by norm_num)).mp h1
  exact hc (Real.exp_injective (by simpa using hexp))

end NumenomicsPPL

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
    `PriorFactor.eval`, `PriorModel`, `PriorModel.factorProductMeasure`, and
    `AdmittedExactNormalization` — explicitly model all structural admission conditions checked by
    `audit_normalization_provenance` (no raw potentials, no factor modifiers, index-unique prior
    per variable ruling out duplicate `[f, f]`, family/support match, and DAG topological order).
  * `factorIndexEquiv` — constructs a bijection `Fin n ≃ Fin M.factors.length` directly from
    `no_raw_potentials` and index-unique `unique_prior`.
  * `factorProductMeasure_eq_admittedPrefixMeasure` & `exact_normalization_of_admitted_model` —
    proves by induction on `k ≤ n` that the unnormalized factor-product model measure over all
    `f ∈ M.factors` equals the iterated `withDensity` conditional measure and has exact total mass
    `1`.
  * Necessity counterexamples for every rejected condition: support mismatch
    (`normal_on_positive_rejected`, `truncated_normal_positive_mass_eq_half`), duplicate identical
    factor list (`duplicate_factor_list_rejected`, `duplicate_standard_normal_mass_ne_one`), and
    unnormalized raw potential (`raw_potential_shift_mass_ne_one`).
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
theorem SoundRewrite.restrictSupport_of_fst {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {μ : Measure (Θ × Z)} {ν : Measure Θ} {K : Kernel Θ (Θ × Z)}
    (r : SoundRewrite μ ν K) (hfib : IsFiberwiseKernel K)
    (S : Set Θ) (hS : MeasurableSet S) :
    FiberwiseSoundRewrite (μ.restrict (S ×ˢ Set.univ)) (ν.restrict S) K where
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
  fiberwise := hfib

/-- End-to-end Pass 3/4 exhaustiveness soundness derived directly from the syntactic pass admission
predicate `spec.passAdmissionFree` (`!support_bounds_ref_var`): derives cylindrical support and
produces a `FiberwiseSoundRewrite` for `μ.restrict spec.jointSupport`. -/
theorem SoundRewrite.restrictSupport_of_passAdmission
    {ι Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] [Nonempty Z]
    {μ : Measure (Θ × Z)} {ν : Measure Θ} {K : Kernel Θ (Θ × Z)}
    (r : SoundRewrite μ ν K) (hfib : IsFiberwiseKernel K)
    (spec : SupportSpec ι Θ Z)
    (hadmit : spec.passAdmissionFree)
    (hS : MeasurableSet spec.baseSupport) :
    FiberwiseSoundRewrite (μ.restrict spec.jointSupport) (ν.restrict spec.baseSupport) K :=
  (jointSupport_eq_base_prod_univ spec hadmit).symm ▸
    r.restrictSupport_of_fst hfib spec.baseSupport hS

/-- Exhaustiveness soundness for Pass 5 (`NonCenter`) and any deterministic fiberwise
reparameterization `(θ, z) ↦ (θ, f θ z)` on a cylindrical support `S ×ˢ Set.univ`. -/
theorem SoundRewrite.restrictSupport_deterministic_fst
    {Θ Z₁ Z₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {μ : Measure (Θ × Z₁)} {ν : Measure (Θ × Z₂)}
    (f : Θ → Z₂ → Z₁)
    (hf : Measurable (fun p : Θ × Z₂ => (p.1, f p.1 p.2)))
    (hmap : ν.map (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) = μ)
    (S : Set Θ) (hS : MeasurableSet S) :
    SoundRewrite (μ.restrict (S ×ˢ Set.univ)) (ν.restrict (S ×ˢ Set.univ))
      (Kernel.deterministic (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) hf) :=
  SoundRewrite.ofDeterministic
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
theorem SoundRewrite.restrictSupport_deterministic_of_passAdmission
    {ι Θ Z₁ Z₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [Nonempty Z₁]
    {μ : Measure (Θ × Z₁)} {ν : Measure (Θ × Z₂)}
    (f : Θ → Z₂ → Z₁)
    (hf : Measurable (fun p : Θ × Z₂ => (p.1, f p.1 p.2)))
    (hmap : ν.map (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) = μ)
    (spec : SupportSpec ι Θ Z₁)
    (hadmit : spec.passAdmissionFree)
    (hS : MeasurableSet spec.baseSupport) :
    SoundRewrite (μ.restrict spec.jointSupport) (ν.restrict (spec.baseSupport ×ˢ Set.univ))
      (Kernel.deterministic (fun p : Θ × Z₂ => (p.1, f p.1 p.2)) hf) :=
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

/-- Log-density contribution of a single factor `f` evaluated at joint state `x : Fin n → ℝ`. -/
def PriorFactor.eval {n : ℕ} : PriorFactor n → (Fin n → ℝ) → ℝ
  | .priorDist t _ _ logp, x =>
    logp (fun k : Fin t.val => x ⟨k.val, lt_trans k.isLt t.isLt⟩) (x t)
  | .rawPotential logp, x => logp x

/-- Set of prefix states `y : Fin k → ℝ` lying inside the declared support of every
variable `j < k`. -/
def prefixSupportSet {n : ℕ} (varSupport : Fin n → SupportKind) (k : ℕ) (hk : k ≤ n) :
    Set (Fin k → ℝ) :=
  Set.univ.pi fun j : Fin k => supportSet (varSupport ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)

theorem measurableSet_prefixSupportSet {n : ℕ} (varSupport : Fin n → SupportKind)
    (k : ℕ) (hk : k ≤ n) :
    MeasurableSet (prefixSupportSet varSupport k hk) :=
  MeasurableSet.univ_pi fun _ => measurableSet_supportSet _

/-- A prior-only hierarchical model over `n` topologically ordered variables, together with the
library soundness contract that every unmodified support-matched distribution family integrates
to `1` over its matching support whenever its parent coordinates lie in their declared supports. -/
structure PriorModel (n : ℕ) where
  /-- Declared support of each variable `i : Fin n`. -/
  varSupport : Fin n → SupportKind
  /-- List of factors in the model IR (with multiplicity). -/
  factors : List (PriorFactor n)
  /-- Library measurability contract for unmodified, support-matched built-in distributions. -/
  dist_measurable :
    ∀ (t : Fin n) (fam : DistFamily) (logp : (Fin t.val → ℝ) → ℝ → ℝ),
      PriorFactor.priorDist t fam .none logp ∈ factors →
      familyMatchesSupport fam (varSupport t) = true →
      Measurable (fun p : (Fin t.val → ℝ) × ℝ => logp p.1 p.2)
  /-- Library normalization soundness for unmodified, support-matched built-in distributions,
  quantified ONLY over parent coordinates inside their declared supports (e.g. `σ > 0` for
  `θ ~ Normal(0, σ)` with `σ : positive`). -/
  dist_normalized :
    ∀ (t : Fin n) (fam : DistFamily) (logp : (Fin t.val → ℝ) → ℝ → ℝ),
      PriorFactor.priorDist t fam .none logp ∈ factors →
      familyMatchesSupport fam (varSupport t) = true →
      ∀ parents : Fin t.val → ℝ,
        (∀ j : Fin t.val,
          parents j ∈ supportSet (varSupport ⟨j.val, lt_trans j.isLt t.isLt⟩)) →
        ∫⁻ x in supportSet (varSupport t),
          ENNReal.ofReal (Real.exp (logp parents x)) ∂(volume : Measure ℝ) = 1

/-- Declared joint support base measure `∏ i, volume.restrict (supportSet (M.varSupport i))`. -/
def PriorModel.baseMeasure {n : ℕ} (M : PriorModel n) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n => (volume : Measure ℝ).restrict (supportSet (M.varSupport i))

/-- Sum of log-densities over all factors in `M.factors` (counting multiplicity). -/
def PriorModel.jointLogDensity {n : ℕ} (M : PriorModel n) (x : Fin n → ℝ) : ℝ :=
  ∑ idx : Fin M.factors.length, (M.factors.get idx).eval x

/-- Unnormalized factor-product density `∏ idx, exp((M.factors.get idx).eval x)` over all factors
in `M.factors` (counting multiplicity). -/
def PriorModel.jointDensity {n : ℕ} (M : PriorModel n) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ idx : Fin M.factors.length, ENNReal.ofReal (Real.exp ((M.factors.get idx).eval x))

theorem PriorModel.jointDensity_eq_exp_sum {n : ℕ} (M : PriorModel n) (x : Fin n → ℝ) :
    M.jointDensity x = ENNReal.ofReal (Real.exp (M.jointLogDensity x)) := by
  unfold PriorModel.jointDensity PriorModel.jointLogDensity
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- Unnormalized factor-product model measure defined directly over all `f ∈ M.factors`
with respect to the declared support product measure `M.baseMeasure`. -/
def PriorModel.factorProductMeasure {n : ℕ} (M : PriorModel n) : Measure (Fin n → ℝ) :=
  M.baseMeasure.withDensity M.jointDensity

/-- Explicit structural admission predicate for `NormalizationProvenance::Exact`:
1. No raw `potential(...)` factors.
2. No factor modifiers (`trunc`, `cens`, `weight`, `mi`).
3. Every variable `i : Fin n` is targeted by a **unique factor index** `idx : Fin M.factors.length`
   (ruling out both missing priors and duplicate identical factors `[f, f]`).
4. Every distribution factor matches the declared support of its target variable. -/
structure AdmittedExactNormalization {n : ℕ} (M : PriorModel n) : Prop where
  /-- No unnormalized raw `potential` factors. -/
  no_raw_potentials :
    ∀ idx : Fin M.factors.length, ∀ lp, M.factors.get idx ≠ PriorFactor.rawPotential lp
  /-- No factor modifiers (`trunc`, `cens`, `weight`, `mi`). -/
  no_modifiers :
    ∀ idx : Fin M.factors.length, ∀ t fam mod lp,
      M.factors.get idx = PriorFactor.priorDist t fam mod lp → mod = FactorModifier.none
  /-- Every variable `i : Fin n` is targeted by a unique factor index in `M.factors`. -/
  unique_prior : ∀ i : Fin n, ∃! idx : Fin M.factors.length, (M.factors.get idx).targets i
  /-- Every distribution factor matches the declared support of its target variable. -/
  support_matched :
    ∀ idx : Fin M.factors.length, ∀ t fam mod lp,
      M.factors.get idx = PriorFactor.priorDist t fam mod lp →
      familyMatchesSupport fam (M.varSupport t) = true

/-- Helper: given a measurable conditional log-density `logp : Θ → ℝ → ℝ` on support `S ⊆ ℝ`,
build the conditional kernel on `ℝ` via `withDensity` on `volume.restrict S`. -/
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

/-- Support-guarded conditional prior kernel: equals `withDensity (exp ∘ logp θ)` on
`volume.restrict S` whenever parent state `θ ∈ P`, and falls back to `Measure.dirac x₀` outside
`P`, guaranteeing `IsMarkovKernel` everywhere even when `logp θ` is only normalized for parent
coordinates inside their declared support `P`. -/
def supportedConditionalPriorKernel {Θ : Type*} [MeasurableSpace Θ]
    (P : Set Θ) (hP : MeasurableSet P) (S : Set ℝ) (x₀ : ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2)) :
    Kernel Θ ℝ where
  toFun θ :=
    let := Classical.decPred (· ∈ P)
    if θ ∈ P then
      ((volume : Measure ℝ).restrict S).withDensity
        (fun x => ENNReal.ofReal (Real.exp (logp θ x)))
    else
      Measure.dirac x₀
  measurable' := by
    have hfm : Measurable (fun p : Θ × ℝ => ENNReal.ofReal (Real.exp (logp p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hmeas)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    let := Classical.decPred (· ∈ P)
    have heq :
        (fun θ : Θ =>
          (if θ ∈ P then
              ((volume : Measure ℝ).restrict S).withDensity
                (fun x => ENNReal.ofReal (Real.exp (logp θ x)))
            else Measure.dirac x₀) A) =
        fun θ : Θ =>
          if θ ∈ P then
            ∫⁻ x, ENNReal.ofReal (Real.exp (logp θ x))
              ∂(((volume : Measure ℝ).restrict S).restrict A)
          else
            Measure.dirac x₀ A := by
      funext θ
      by_cases hθ : θ ∈ P
      · simp [hθ, withDensity_apply _ hA]
      · simp [hθ]
    rw [heq]
    exact Measurable.ite hP hfm.lintegral_prod_right' measurable_const

theorem supportedConditionalPriorKernel_apply_of_mem {Θ : Type*} [MeasurableSpace Θ]
    (P : Set Θ) (hP : MeasurableSet P) (S : Set ℝ) (x₀ : ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2))
    {θ : Θ} (hθ : θ ∈ P) {A : Set ℝ} (hA : MeasurableSet A) :
    supportedConditionalPriorKernel P hP S x₀ logp hmeas θ A =
      ∫⁻ x in A ∩ S, ENNReal.ofReal (Real.exp (logp θ x)) ∂(volume : Measure ℝ) := by
  change (letI := Classical.decPred (· ∈ P);
    if θ ∈ P then
      ((volume : Measure ℝ).restrict S).withDensity
        (fun x => ENNReal.ofReal (Real.exp (logp θ x)))
    else Measure.dirac x₀) A = _
  simp only [hθ, ↓reduceIte, withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- The support-guarded conditional kernel is Markov everywhere when `logp θ` integrates to `1`
over `S` for all `θ ∈ P`. -/
theorem supportedConditionalPriorKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (P : Set Θ) (hP : MeasurableSet P) (S : Set ℝ) (x₀ : ℝ)
    (logp : Θ → ℝ → ℝ)
    (hmeas : Measurable (fun p : Θ × ℝ => logp p.1 p.2))
    (hnorm : ∀ θ ∈ P, ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp θ x)) ∂(volume : Measure ℝ) = 1) :
    IsMarkovKernel (supportedConditionalPriorKernel P hP S x₀ logp hmeas) := by
  refine ⟨fun θ => ⟨?_⟩⟩
  by_cases hθ : θ ∈ P
  · rw [supportedConditionalPriorKernel_apply_of_mem P hP S x₀ logp hmeas hθ MeasurableSet.univ,
      Set.univ_inter]
    exact hnorm θ hθ
  · change (letI := Classical.decPred (· ∈ P);
      if θ ∈ P then
        ((volume : Measure ℝ).restrict S).withDensity
          (fun x => ENNReal.ofReal (Real.exp (logp θ x)))
      else Measure.dirac x₀) Set.univ = 1
    simp [hθ]

/-- Target variable of factor slot `idx` in an admitted model (load-bearing use of
`no_raw_potentials`). -/
def factorTarget {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (idx : Fin M.factors.length) : Fin n :=
  match hf : M.factors.get idx with
  | .priorDist t _ _ _ => t
  | .rawPotential lp => absurd hf (hadmit.no_raw_potentials idx lp)

lemma factorTarget_targets {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (idx : Fin M.factors.length) :
    (M.factors.get idx).targets (factorTarget M hadmit idx) := by
  unfold factorTarget
  split
  · rename_i t fam mod lp hf
    rw [hf]
    rfl
  · rename_i lp hf
    exact absurd hf (hadmit.no_raw_potentials idx lp)

lemma factorTarget_eq_of_targets {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    {idx : Fin M.factors.length} {i : Fin n} (h : (M.factors.get idx).targets i) :
    factorTarget M hadmit idx = i := by
  unfold factorTarget
  split
  · rename_i t fam mod lp hf
    rw [hf] at h
    exact h
  · rename_i lp hf
    exact absurd hf (hadmit.no_raw_potentials idx lp)

/-- Exact bijection `Fin n ≃ Fin M.factors.length` between model variables and factor list
positions, derived directly from `no_raw_potentials` and index-unique `unique_prior`. -/
def factorIndexEquiv {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M) :
    Fin n ≃ Fin M.factors.length where
  toFun i := (hadmit.unique_prior i).choose
  invFun idx := factorTarget M hadmit idx
  left_inv i := factorTarget_eq_of_targets M hadmit (hadmit.unique_prior i).choose_spec.1
  right_inv idx := by
    have htgt := factorTarget_targets M hadmit idx
    exact ((hadmit.unique_prior (factorTarget M hadmit idx)).choose_spec.2 idx htgt).symm

lemma factorIndexEquiv_targets {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) :
    (M.factors.get (factorIndexEquiv M hadmit i)).targets i :=
  (hadmit.unique_prior i).choose_spec.1

/-- Extract the unique admitted conditional density `logp` for variable `i : Fin n` from
`AdmittedExactNormalization M`, linking it directly to factor slot `factorIndexEquiv M hadmit i`
and deriving measurability and support-matched normalization (for parents inside their declared
supports) from `no_modifiers` and `support_matched`. -/
theorem admitted_step_spec {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) :
    ∃ (logp : (Fin i.val → ℝ) → ℝ → ℝ),
      (∀ x : Fin n → ℝ,
        (M.factors.get (factorIndexEquiv M hadmit i)).eval x =
          logp (fun k : Fin i.val => x ⟨k.val, lt_trans k.isLt i.isLt⟩) (x i)) ∧
      Measurable (fun p : (Fin i.val → ℝ) × ℝ => logp p.1 p.2) ∧
      ∀ parents : Fin i.val → ℝ,
        (∀ j : Fin i.val,
          parents j ∈ supportSet (M.varSupport ⟨j.val, lt_trans j.isLt i.isLt⟩)) →
        ∫⁻ x in supportSet (M.varSupport i),
          ENNReal.ofReal (Real.exp (logp parents x)) ∂(volume : Measure ℝ) = 1 := by
  have hmem : M.factors.get (factorIndexEquiv M hadmit i) ∈ M.factors := List.get_mem _ _
  have htgt : (M.factors.get (factorIndexEquiv M hadmit i)).targets i :=
    factorIndexEquiv_targets M hadmit i
  cases hf : M.factors.get (factorIndexEquiv M hadmit i) with
  | rawPotential lp =>
    exact absurd hf (hadmit.no_raw_potentials (factorIndexEquiv M hadmit i) lp)
  | priorDist t fam mod lp =>
    rw [hf] at htgt hmem
    simp only [PriorFactor.targets] at htgt
    subst htgt
    have hmod : mod = FactorModifier.none :=
      hadmit.no_modifiers (factorIndexEquiv M hadmit t) t fam mod lp hf
    subst hmod
    have hmatch : familyMatchesSupport fam (M.varSupport t) = true :=
      hadmit.support_matched (factorIndexEquiv M hadmit t) t fam .none lp hf
    refine ⟨lp, ?_, M.dist_measurable t fam lp hmem hmatch, M.dist_normalized t fam lp hmem hmatch⟩
    intro x
    simp [PriorFactor.eval]

/-- Conditional log-density for variable `i` in an admitted model. -/
def stepLogp {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M) (i : Fin n) :
    (Fin i.val → ℝ) → ℝ → ℝ :=
  (admitted_step_spec M hadmit i).choose

lemma stepLogp_eval {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) (x : Fin n → ℝ) :
    (M.factors.get (factorIndexEquiv M hadmit i)).eval x =
      stepLogp M hadmit i (fun k : Fin i.val => x ⟨k.val, lt_trans k.isLt i.isLt⟩) (x i) :=
  (admitted_step_spec M hadmit i).choose_spec.1 x

lemma stepLogp_measurable {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) :
    Measurable (fun p : (Fin i.val → ℝ) × ℝ => stepLogp M hadmit i p.1 p.2) :=
  (admitted_step_spec M hadmit i).choose_spec.2.1

lemma stepLogp_normalized {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (i : Fin n) (parents : Fin i.val → ℝ)
    (hparents : ∀ j : Fin i.val,
      parents j ∈ supportSet (M.varSupport ⟨j.val, lt_trans j.isLt i.isLt⟩)) :
    ∫⁻ x in supportSet (M.varSupport i),
      ENNReal.ofReal (Real.exp (stepLogp M hadmit i parents x)) ∂(volume : Measure ℝ) = 1 :=
  (admitted_step_spec M hadmit i).choose_spec.2.2 parents hparents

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

/-- Pushing the product measure `(Measure.pi (fun j => μ j.castSucc)).prod (μ (Fin.last k))`
forward along `snocCoord` recovers `Measure.pi μ`. -/
theorem snocCoord_map_prod {k : ℕ} (μ : Fin (k + 1) → Measure ℝ) [∀ j, SigmaFinite (μ j)] :
    ((Measure.pi (fun j : Fin k => μ j.castSucc)).prod (μ (Fin.last k))).map snocCoord =
      Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_snocCoord (MeasurableSet.univ_pi hs)]
  have hpre : snocCoord ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j : Fin k => s j.castSucc) ×ˢ s (Fin.last k) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, snocCoord]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · simpa using h j.castSucc
      · simpa using h (Fin.last k)
    · rintro ⟨hy, hz⟩ j
      refine Fin.lastCases ?_ ?_ j
      · simpa using hz
      · intro i
        simpa using hy i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

/-- On `Fin 0 → ℝ`, the product measure equals `Measure.dirac Fin.elim0`. -/
theorem pi_fin_zero_eq_dirac (μ : Fin 0 → Measure ℝ) :
    Measure.pi μ = Measure.dirac Fin.elim0 := by
  have : ∀ i : Fin 0, SigmaFinite (μ i) := fun i => Fin.elim0 i
  ext A _
  by_cases h : Fin.elim0 ∈ A
  · have hA : A = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      rwa [Subsingleton.elim x Fin.elim0]
    rw [hA, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  · have hA : A = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim x Fin.elim0]
    rw [hA]
    simp

/-- Prefix support base measure over the first `k ≤ n` variables. -/
def prefixBaseMeasure {n : ℕ} (M : PriorModel n) (k : ℕ) (hk : k ≤ n) : Measure (Fin k → ℝ) :=
  Measure.pi fun j : Fin k =>
    (volume : Measure ℝ).restrict (supportSet (M.varSupport ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))

instance prefixBaseMeasure_sigmaFinite {n : ℕ} (M : PriorModel n) (k : ℕ) (hk : k ≤ n) :
    SigmaFinite (prefixBaseMeasure M k hk) := by
  unfold prefixBaseMeasure
  infer_instance

/-- Prefix factor-product density over the first `k ≤ n` variables. -/
def prefixDensity {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (k : ℕ) (hk : k ≤ n) (x : Fin k → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin k,
    ENNReal.ofReal (Real.exp (stepLogp M hadmit ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      (fun m : Fin j.val => x ⟨m.val, lt_trans m.isLt j.isLt⟩) (x j)))

theorem measurable_prefixDensity {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (k : ℕ) (hk : k ≤ n) :
    Measurable (prefixDensity M hadmit k hk) := by
  unfold prefixDensity
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  have harg :
      Measurable (fun x : Fin k → ℝ =>
        ((fun m : Fin j.val => x ⟨m.val, lt_trans m.isLt j.isLt⟩), x j)) :=
    (measurable_pi_iff.mpr fun m => measurable_pi_apply _).prodMk (measurable_pi_apply j)
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp
      ((stepLogp_measurable M hadmit ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).comp harg))

/-- Prefix factor-product measure `(prefixBaseMeasure M k hk).withDensity (prefixDensity M hadmit k hk)`. -/
def prefixProductMeasure {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    (k : ℕ) (hk : k ≤ n) : Measure (Fin k → ℝ) :=
  (prefixBaseMeasure M k hk).withDensity (prefixDensity M hadmit k hk)

/-- Prefix base measure is concentrated almost everywhere on `prefixSupportSet`. -/
theorem ae_mem_prefixSupportSet {n : ℕ} (M : PriorModel n) (k : ℕ) (hk : k ≤ n) :
    ∀ᵐ y ∂(prefixBaseMeasure M k hk), y ∈ prefixSupportSet M.varSupport k hk := by
  rw [ae_iff]
  have hsub :
      { y : Fin k → ℝ | ¬ y ∈ prefixSupportSet M.varSupport k hk } ⊆
        ⋃ j : Fin k,
          Set.univ.pi (Function.update (fun _ : Fin k => (Set.univ : Set ℝ)) j
            (supportSet (M.varSupport ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))ᶜ) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, prefixSupportSet, Set.mem_univ_pi, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i _
    by_cases hij : i = j
    · subst hij
      simpa using hj
    · simp [hij]
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  unfold prefixBaseMeasure
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [Function.update_self]
  rw [Measure.restrict_apply (measurableSet_supportSet _).compl, Set.compl_inter_self,
    measure_empty]

/-- Iterated joint prior measure of an admitted `PriorModel n` over its first `k ≤ n` variables,
built directly from the support-guarded `withDensity` conditional factors. -/
def admittedPrefixMeasure {n : ℕ} (M : PriorModel n) (hadmit : AdmittedExactNormalization M) :
    ∀ (k : ℕ), k ≤ n → Measure (Fin k → ℝ)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, hk =>
    let hk' := Nat.le_of_succ_le hk
    let prev := admittedPrefixMeasure M hadmit k hk'
    let i : Fin n := ⟨k, hk⟩
    let κ := supportedConditionalPriorKernel
      (prefixSupportSet M.varSupport k hk')
      (measurableSet_prefixSupportSet M.varSupport k hk')
      (supportSet (M.varSupport i)) 0
      (stepLogp M hadmit i) (stepLogp_measurable M hadmit i)
    (prev ⊗ₘ κ).map snocCoord

/-- Inductive normalization theorem derived directly from the structural admission predicate
`AdmittedExactNormalization M`: for every prefix `k ≤ n`, the iterated conditional prior measure
is a probability measure with exact total mass `1`. -/
theorem exact_normalization_prefix_of_admitted {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    ∀ (k : ℕ) (hk : k ≤ n), IsProbabilityMeasure (admittedPrefixMeasure M hadmit k hk)
  | 0, _ => by
    unfold admittedPrefixMeasure
    infer_instance
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hprev : IsProbabilityMeasure (admittedPrefixMeasure M hadmit k hk') :=
      exact_normalization_prefix_of_admitted M hadmit k hk'
    let i : Fin n := ⟨k, hk⟩
    have hmarkov : IsMarkovKernel (supportedConditionalPriorKernel
        (prefixSupportSet M.varSupport k hk')
        (measurableSet_prefixSupportSet M.varSupport k hk')
        (supportSet (M.varSupport i)) 0
        (stepLogp M hadmit i) (stepLogp_measurable M hadmit i)) :=
      supportedConditionalPriorKernel_isMarkov _ _ _ _ _ (stepLogp_measurable M hadmit i)
        (fun parents hparents => stepLogp_normalized M hadmit i parents (fun j => hparents j trivial))
    have hcomp : IsProbabilityMeasure
        (admittedPrefixMeasure M hadmit k hk' ⊗ₘ
          supportedConditionalPriorKernel
            (prefixSupportSet M.varSupport k hk')
            (measurableSet_prefixSupportSet M.varSupport k hk')
            (supportSet (M.varSupport i)) 0
            (stepLogp M hadmit i) (stepLogp_measurable M hadmit i)) := inferInstance
    unfold admittedPrefixMeasure
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_snocCoord MeasurableSet.univ, Set.preimage_univ]
    exact hcomp.measure_univ

/-- Abstract single-step Tonelli / `withDensity` identity for pushing forward `(μα.withDensity fα) ⊗ₘ κ`
along any measurable map `φ : α × β → γ` when `κ` agrees with the `g`-tilted density `μα`-a.e. -/
private lemma withDensity_map_eq_compProd_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μα : Measure α) [SigmaFinite μα]
    (μβ : Measure β) [SigmaFinite μβ]
    (fα : α → ℝ≥0∞) (hfα : Measurable fα)
    [SFinite (μα.withDensity fα)]
    (g : α → β → ℝ≥0∞) (hg : Measurable (fun p : α × β => g p.1 p.2))
    (κ : Kernel α β) [IsSFiniteKernel κ]
    (hκ : ∀ᵐ a ∂μα, ∀ {B : Set β}, MeasurableSet B → κ a B = ∫⁻ b in B, g a b ∂μβ)
    (φ : α × β → γ) (hφ : Measurable φ)
    (μγ : Measure γ) (hmap : (μα.prod μβ).map φ = μγ)
    (fγ : γ → ℝ≥0∞) (hfγ : Measurable fγ)
    (hsplit : ∀ p : α × β, fγ (φ p) = fα p.1 * g p.1 p.2) :
    μγ.withDensity fγ = ((μα.withDensity fα) ⊗ₘ κ).map φ := by
  ext A hA
  have hpreA : MeasurableSet (φ ⁻¹' A) := hφ hA
  have hprod_meas : Measurable (fun p : α × β => fα p.1 * g p.1 p.2) :=
    (hfα.comp measurable_fst).mul hg
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, ← hmap,
    lintegral_map (hfγ.indicator hA) hφ,
    Measure.map_apply hφ hA, Measure.compProd_apply hpreA,
    lintegral_withDensity_eq_lintegral_mul _ hfα (Kernel.measurable_kernel_prodMk_left hpreA)]
  have hstep1 :
      (∫⁻ p, A.indicator fγ (φ p) ∂(μα.prod μβ)) =
      ∫⁻ p, (φ ⁻¹' A).indicator (fun p => fα p.1 * g p.1 p.2) p ∂(μα.prod μβ) := by
    refine lintegral_congr fun p => ?_
    by_cases hp : φ p ∈ A
    · have hp' : p ∈ φ ⁻¹' A := hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp', hsplit p]
    · have hp' : p ∉ φ ⁻¹' A := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [hstep1, lintegral_prod _ (hprod_meas.indicator hpreA).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ] with y hy
  have hyA : MeasurableSet (Prod.mk y ⁻¹' (φ ⁻¹' A)) := measurable_prodMk_left hpreA
  have hky :
      κ y (Prod.mk y ⁻¹' (φ ⁻¹' A)) =
      ∫⁻ z, (Prod.mk y ⁻¹' (φ ⁻¹' A)).indicator (fun z => g y z) z ∂μβ := by
    rw [hy hyA, lintegral_indicator hyA]
  have hgy : Measurable (fun z : β => g y z) :=
    hg.comp (measurable_const.prodMk measurable_id)
  simp only [Pi.mul_apply]
  rw [hky, ← lintegral_const_mul _ (hgy.indicator hyA)]
  refine lintegral_congr fun z => ?_
  by_cases hmem : (y, z) ∈ φ ⁻¹' A
  · have hmem' : z ∈ Prod.mk y ⁻¹' (φ ⁻¹' A) := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
  · have hmem' : z ∉ Prod.mk y ⁻¹' (φ ⁻¹' A) := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]

/-- Inductive identity: for every prefix `k ≤ n`, the unnormalized factor-product measure over
the first `k` admitted factors equals the iterated conditional Markov measure
`admittedPrefixMeasure M hadmit k hk`. -/
theorem prefixProductMeasure_eq_admittedPrefixMeasure {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    ∀ (k : ℕ) (hk : k ≤ n),
      prefixProductMeasure M hadmit k hk = admittedPrefixMeasure M hadmit k hk
  | 0, hk => by
    unfold prefixProductMeasure prefixBaseMeasure prefixDensity admittedPrefixMeasure
    rw [pi_fin_zero_eq_dirac]
    ext A hA
    simp
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ih := prefixProductMeasure_eq_admittedPrefixMeasure M hadmit k hk'
    have hprev_prob : IsProbabilityMeasure (admittedPrefixMeasure M hadmit k hk') :=
      exact_normalization_prefix_of_admitted M hadmit k hk'
    have hfk_prob :
        IsProbabilityMeasure
          ((prefixBaseMeasure M k hk').withDensity (prefixDensity M hadmit k hk')) := by
      rwa [show (prefixBaseMeasure M k hk').withDensity (prefixDensity M hadmit k hk') =
        admittedPrefixMeasure M hadmit k hk' from ih]
    let κ := supportedConditionalPriorKernel
      (prefixSupportSet M.varSupport k hk')
      (measurableSet_prefixSupportSet M.varSupport k hk')
      (supportSet (M.varSupport ⟨k, hk⟩)) 0
      (stepLogp M hadmit ⟨k, hk⟩) (stepLogp_measurable M hadmit ⟨k, hk⟩)
    have hmarkov : IsMarkovKernel κ :=
      supportedConditionalPriorKernel_isMarkov _ _ _ _ _ (stepLogp_measurable M hadmit ⟨k, hk⟩)
        (fun parents hparents =>
          stepLogp_normalized M hadmit ⟨k, hk⟩ parents (fun j => hparents j trivial))
    have hκ_apply :
        ∀ᵐ (y : Fin k → ℝ) ∂(prefixBaseMeasure M k hk'),
          ∀ {B : Set ℝ}, MeasurableSet B →
            κ y B =
              ∫⁻ z in B, ENNReal.ofReal (Real.exp (stepLogp M hadmit ⟨k, hk⟩ y z))
                ∂((volume : Measure ℝ).restrict (supportSet (M.varSupport ⟨k, hk⟩))) := by
      filter_upwards [ae_mem_prefixSupportSet M k hk'] with y hy B hB
      rw [supportedConditionalPriorKernel_apply_of_mem _ _ _ _ _ _ hy hB,
        Measure.restrict_restrict hB]
    have hmap :
        ((prefixBaseMeasure M k hk').prod
          ((volume : Measure ℝ).restrict (supportSet (M.varSupport ⟨k, hk⟩)))).map snocCoord =
        prefixBaseMeasure M (k + 1) hk := by
      simpa [prefixBaseMeasure] using
        snocCoord_map_prod (fun j : Fin (k + 1) =>
          (volume : Measure ℝ).restrict (supportSet (M.varSupport ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)))
    have hsplit : ∀ p : (Fin k → ℝ) × ℝ,
        prefixDensity M hadmit (k + 1) hk (snocCoord p) =
          prefixDensity M hadmit k hk' p.1 *
            ENNReal.ofReal (Real.exp (stepLogp M hadmit ⟨k, hk⟩ p.1 p.2)) := by
      intro ⟨y, z⟩
      unfold prefixDensity
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (fun m : Fin j.val => snocCoord (y, z) ⟨m.val, lt_trans m.isLt j.castSucc.isLt⟩) =
            (fun m : Fin j.val => y ⟨m.val, lt_trans m.isLt j.isLt⟩) := by
          funext m
          simp [snocCoord, Fin.snoc, lt_trans m.isLt j.isLt]
        have h2 : snocCoord (y, z) j.castSucc = y j := by simp [snocCoord]
        simp only [Fin.val_castSucc, h1, h2]
      · have h1 : (fun m : Fin k => snocCoord (y, z) ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) = y := by
          funext m
          simp [snocCoord, Fin.snoc, m.isLt]
        have h2 : snocCoord (y, z) (Fin.last k) = z := by simp [snocCoord]
        simp only [Fin.val_last, h1, h2]
    have hmain := withDensity_map_eq_compProd_map
      (prefixBaseMeasure M k hk')
      ((volume : Measure ℝ).restrict (supportSet (M.varSupport ⟨k, hk⟩)))
      (prefixDensity M hadmit k hk')
      (measurable_prefixDensity M hadmit k hk')
      (fun y z => ENNReal.ofReal (Real.exp (stepLogp M hadmit ⟨k, hk⟩ y z)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (stepLogp_measurable M hadmit ⟨k, hk⟩)))
      κ
      hκ_apply
      snocCoord
      measurable_snocCoord
      (prefixBaseMeasure M (k + 1) hk)
      hmap
      (prefixDensity M hadmit (k + 1) hk)
      (measurable_prefixDensity M hadmit (k + 1) hk)
      hsplit
    simpa [prefixProductMeasure, admittedPrefixMeasure, κ, ← ih] using hmain

/-- **Factor-product equality theorem:** for any model `M` satisfying
`AdmittedExactNormalization M`, the unnormalized factor-product model measure over ALL factors in
`M.factors` (counting multiplicity) equals the iterated Markov prior measure
`admittedPrefixMeasure M hadmit n le_rfl`. Every structural admission condition
(`no_raw_potentials`, `no_modifiers`, index-unique `unique_prior`, `support_matched`) is
load-bearing in this identity. -/
theorem factorProductMeasure_eq_admittedPrefixMeasure {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    M.factorProductMeasure = admittedPrefixMeasure M hadmit n le_rfl := by
  have hdens : M.jointDensity = prefixDensity M hadmit n le_rfl := by
    funext x
    unfold PriorModel.jointDensity prefixDensity
    rw [← Fintype.prod_equiv (factorIndexEquiv M hadmit)
      (fun i => ENNReal.ofReal (Real.exp ((M.factors.get (factorIndexEquiv M hadmit i)).eval x)))
      (fun idx => ENNReal.ofReal (Real.exp ((M.factors.get idx).eval x)))
      (fun _ => rfl)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [stepLogp_eval M hadmit i x]
  have hbase : M.baseMeasure = prefixBaseMeasure M n le_rfl := rfl
  calc
    M.factorProductMeasure = M.baseMeasure.withDensity M.jointDensity := rfl
    _ = prefixProductMeasure M hadmit n le_rfl := by
      unfold prefixProductMeasure
      rw [hbase, hdens]
    _ = admittedPrefixMeasure M hadmit n le_rfl :=
      prefixProductMeasure_eq_admittedPrefixMeasure M hadmit n le_rfl

/-- Full-model normalization theorem: for every `PriorModel n` satisfying the structural admission
predicate `AdmittedExactNormalization M` (no raw potentials, no modifiers, index-unique prior per
variable, family/support match, DAG topological order), the **actual factor-product model measure**
`M.factorProductMeasure` has exact total mass `1` (`NormalizationProvenance::Exact`). -/
theorem exact_normalization_of_admitted_model {n : ℕ} (M : PriorModel n)
    (hadmit : AdmittedExactNormalization M) :
    M.factorProductMeasure Set.univ = 1 := by
  rw [factorProductMeasure_eq_admittedPrefixMeasure M hadmit]
  exact @IsProbabilityMeasure.measure_univ _ _ _
    (exact_normalization_prefix_of_admitted M hadmit n le_rfl)

/-- Index-uniqueness rejects duplicate identical priors `M.factors = [f, f]`. -/
theorem duplicate_factor_list_rejected (f : PriorFactor 1) (hf : f.targets 0)
    (M : PriorModel 1) (hfac : M.factors = [f, f]) :
    ¬ AdmittedExactNormalization M := by
  intro hadmit
  obtain ⟨idx, _, huniq⟩ := hadmit.unique_prior 0
  let i0 : Fin M.factors.length := ⟨0, by simp [hfac]⟩
  let i1 : Fin M.factors.length := ⟨1, by simp [hfac]⟩
  have h0 : (M.factors.get i0).targets 0 := by
    have : M.factors.get i0 = f := by simp [i0, hfac]
    rwa [this]
  have h1 : (M.factors.get i1).targets 0 := by
    have : M.factors.get i1 = f := by simp [i1, hfac]
    rwa [this]
  have heq : i0 = i1 := (huniq i0 h0).trans (huniq i1 h1).symm
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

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

/-! ## Concrete Hierarchical Witness: `σ ~ Exp(rate), θ ~ Normal(0, σ)` -/

/-- Exact Lebesgue normalization of `Exp(rate)` on `(0, ∞)` for any `rate > 0`. -/
theorem lintegral_exponential_eq_one {rate : ℝ} (hrate : 0 < rate) :
    ∫⁻ σ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (Real.log rate - rate * σ)) ∂(volume : Measure ℝ) = 1 := by
  have hdens :
      (fun σ : ℝ => Real.exp (Real.log rate - rate * σ)) =
        fun σ : ℝ => rate * Real.exp (-(rate * σ)) := by
    funext σ
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hrate]
  have hint_exp : IntegrableOn (fun σ : ℝ => Real.exp (-(rate * σ))) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0 |> fun h => by
      simpa [neg_mul] using h
  have hint : IntegrableOn (fun σ : ℝ => Real.exp (Real.log rate - rate * σ)) (Set.Ioi 0) volume := by
    rw [hdens]
    exact hint_exp.const_mul rate
  have hbochner :
      ∫ σ in Set.Ioi (0 : ℝ), Real.exp (Real.log rate - rate * σ) = 1 := by
    rw [hdens, integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u)) 0 hrate
    rw [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hsub
    rw [hsub]
    field_simp [hrate.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ _ => (Real.exp_pos _).le)),
    hbochner, ENNReal.ofReal_one]

/-- Exact Lebesgue normalization of `θ ~ Normal(0, σ)` on `ℝ` for any strictly positive parent
scale `σ > 0`. Note that at `σ = 0` this log-density does NOT integrate to `1`, which is why
restricting `PriorModel.dist_normalized` to parents in their declared support is essential. -/
theorem lintegral_normal_zero_scale_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ θ in (Set.univ : Set ℝ),
      ENNReal.ofReal (Real.exp
        (-(θ ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)))
      ∂(volume : Measure ℝ) = 1 := by
  have hvar_ne : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    exact (pow_pos hσ 2).ne' h0
  have hpdf : ∀ θ : ℝ,
      Real.exp (-(θ ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) =
        gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ θ := by
    intro θ
    unfold gaussianPDFReal
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    simp only [sub_zero]
    change Real.exp (-(θ ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(θ ^ 2) / (2 * σ ^ 2))
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
      Real.exp_neg, Real.exp_log hσ, Real.exp_neg,
      show (1 / 2 : ℝ) * Real.log (2 * Real.pi) = Real.log (Real.sqrt (2 * Real.pi)) by
        rw [Real.log_sqrt h2pi_pos.le]; ring,
      Real.exp_log (Real.sqrt_pos.mpr h2pi_pos),
      Real.sqrt_mul h2pi_pos.le (σ ^ 2), Real.sqrt_sq hσ.le, mul_inv]
    ring
  rw [Measure.restrict_univ]
  simp_rw [hpdf]
  exact lintegral_gaussianPDFReal_eq_one 0 hvar_ne

/-- Concrete textbook hierarchical model `σ : positive ~ Exp(rate), θ : real ~ Normal(0, σ)`
inhabiting `PriorModel 2` (impossible under the old all-`ℝ` parent quantification because
`Normal(0, σ)` degenerates at `σ = 0`). -/
def expNormalModel (rate : ℝ) (hrate : 0 < rate) : PriorModel 2 where
  varSupport := ![.positive, .real]
  factors :=
    [ PriorFactor.priorDist (0 : Fin 2) .exponential .none
        (fun _ σ => Real.log rate - rate * σ),
      PriorFactor.priorDist (1 : Fin 2) .normal .none
        (fun parents θ =>
          -(θ ^ 2) / (2 * (parents ⟨0, Nat.zero_lt_one⟩) ^ 2) -
            Real.log (parents ⟨0, Nat.zero_lt_one⟩) -
            (1 / 2) * Real.log (2 * Real.pi)) ]
  dist_measurable := by
    intro t fam logp hmem _
    simp only [List.mem_cons, List.not_mem_nil, or_false, PriorFactor.priorDist.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, _, hlogp⟩ | ⟨rfl, rfl, _, hlogp⟩
    · cases hlogp
      fun_prop
    · cases hlogp
      have hp0 : Measurable (fun p : (Fin (1 : Fin 2).val → ℝ) × ℝ => p.1 ⟨0, Nat.zero_lt_one⟩) :=
        (measurable_pi_apply (⟨0, Nat.zero_lt_one⟩ : Fin (1 : Fin 2).val)).comp measurable_fst
      fun_prop
  dist_normalized := by
    intro t fam logp hmem _ parents hparents
    simp only [List.mem_cons, List.not_mem_nil, or_false, PriorFactor.priorDist.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, _, hlogp⟩ | ⟨rfl, rfl, _, hlogp⟩
    · cases hlogp
      simpa [supportSet] using lintegral_exponential_eq_one hrate
    · cases hlogp
      have hσ : 0 < parents ⟨0, Nat.zero_lt_one⟩ := by
        simpa [supportSet] using hparents ⟨0, Nat.zero_lt_one⟩
      simpa [supportSet] using lintegral_normal_zero_scale_eq_one hσ

/-- `expNormalModel` satisfies every structural admission condition of
`AdmittedExactNormalization`. -/
theorem expNormalModel_admitted (rate : ℝ) (hrate : 0 < rate) :
    AdmittedExactNormalization (expNormalModel rate hrate) where
  no_raw_potentials := by
    intro idx lp h
    fin_cases idx <;> simp [expNormalModel] at h
  no_modifiers := by
    intro idx t fam mod lp h
    fin_cases idx <;> simp [expNormalModel] at h <;> exact h.2.2.1.symm
  unique_prior := by
    intro i
    fin_cases i
    · refine ⟨⟨0, by simp [expNormalModel]⟩, rfl, ?_⟩
      intro idx hidx
      fin_cases idx
      · rfl
      · simp [expNormalModel, PriorFactor.targets] at hidx
    · refine ⟨⟨1, by simp [expNormalModel]⟩, rfl, ?_⟩
      intro idx hidx
      fin_cases idx
      · simp [expNormalModel, PriorFactor.targets] at hidx
      · rfl
  support_matched := by
    intro idx t fam mod lp h
    fin_cases idx
    · simp only [expNormalModel, List.get_eq_getElem, List.getElem_cons_zero,
        PriorFactor.priorDist.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩
      rfl
    · simp only [expNormalModel, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_cons_zero, PriorFactor.priorDist.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩
      rfl

/-- Concrete end-to-end normalization witness for `σ ~ Exp(rate), θ ~ Normal(0, σ)`:
the unnormalized factor-product measure has exact total mass `1`. -/
theorem expNormalModel_normalized (rate : ℝ) (hrate : 0 < rate) :
    (expNormalModel rate hrate).factorProductMeasure Set.univ = 1 :=
  exact_normalization_of_admitted_model (expNormalModel rate hrate)
    (expNormalModel_admitted rate hrate)

/-- Unit-rate specialization (`σ ~ Exp(1), θ ~ Normal(0, σ)`). -/
theorem witness_exp_normal_priorModel :
    AdmittedExactNormalization (expNormalModel 1 (by norm_num)) ∧
      (expNormalModel 1 (by norm_num)).factorProductMeasure Set.univ = 1 :=
  ⟨expNormalModel_admitted 1 (by norm_num), expNormalModel_normalized 1 (by norm_num)⟩

end NumenomicsPPL

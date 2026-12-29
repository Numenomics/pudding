import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.IR
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.ResidualComposition
import NumenomicsPPL.LogQuad
import NumenomicsPPL.NonCenter

/-!
# Proof-Carrying EqSat (`egg`/`egglog`) & Structural Invariant Code Motion (SICM) Soundness

Formalizes exact real-arithmetic (`ℝ`) algebraic and structural log-density rewrites for
Numenomics PPL and lifts them directly onto the certified `SoundRewrite` and
`SoundRewritePipeline` infrastructure.

**Modeling boundary:** No `egg`/`egglog` dependency yet exists in `numenomics`; this module
formalizes exact real-arithmetic (`ℝ`) proof-carrying rewrite certificates and measure-level
soundness, while Rust `egg`/`egglog` pattern matching, e-graph extraction, and IEEE-754 `f64`
floating-point execution of the rewritten expressions remain outside the Lean proof boundary.

## Sections

1. **Proof-Carrying Equational Rewrite Certificates (`AlgStep`, `AlgCert`, `AlgShiftCert`):**
   Finite proof-carrying equational rewrite trees for pointwise-a.e. log-density equalities
   (`f =ᵐ[base] g`), closed under reflexivity, symmetry, transitivity, additive congruence,
   and finite-sum congruence, together with constant-shift evidence tracking (`f =ᵐ[base] g + c`).
   Every `AlgCert` lifts via `Kernel.id` to a `SoundRewrite` preserving unnormalized density
   measures, total mass, and `ENNReal.log` evidence, and composes seamlessly before or after
   any `SoundRewritePipeline`.
2. **Distributive Quadratic-Sum SICM Rewrite (algebraic core of `gdsem`):**
   Exact algebraic and measure-level hoisting of heteroscedastic weighted quadratic sums
   `∑ i, -(1/2) * w i * (y i - (a i + b (g i)))^2` into observation-level residuals plus
   `G` group-level `LogQuad` sufficient statistics `(W_k, B_k)`, lifted into
   `sicm_weighted_quadratic_group_sound`. Scope limits: precision weights `w` and offsets `a`
   depend only on kept parameters `θ` (not on the group effect `b` itself), and `W_k`/`B_k`
   remain `θ`-parameterized sums over `Fin N` rather than precomputed `N`-free constants.
3. **Hoisted Gram Sufficient Statistics & `σ`-Cancellation Rewrite (algebraic core of `r2d2m2`):**
   - `hoisted_gram_quadratic_sound`: exact hoisting of `O(N·P)` Gaussian regression
     log-likelihoods into precomputable `O(P²)` Gram sufficient statistics `(yᵀy, Xᵀy, XᵀX)`.
   - `scale_reparam_sound` & `scale_cancellation_sound`: exact algebraic cancellation
     `((y - σ · X z) / σ)^2 = (y / σ - X z)^2` and exact Jacobian-corrected measure-level
     `SoundRewrite` for `(θ, σ, z) ↦ (θ, σ, σ • z)` with log-Jacobian `+P * Real.log σ`.
   Scope limits: isotropic scalar scale `σ`, fixed response `y` and design matrix `X`, with
   no observation-level offset or per-coordinate `sqrt(w * φ_k)` scaling inside the
   reparameterization map.
4. **Concrete Non-Vacuity Witnesses:**
   - `witness_sicm_group_quadratic` (4 observations, 2 heteroscedastic groups).
   - `witness_hoisted_gram_and_scale_cancel` (`N = 3, P = 2`, `σ = 2`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace NumenomicsPPL

universe u

/-! ## Section 1: Proof-Carrying Equational Rewrite Certificates for EqSat (`egg`/`egglog`) -/

/-- The unnormalized measure obtained by tilting `base` by `exp ∘ logp`. -/
def expTiltMeasure {X : Type*} [MeasurableSpace X]
    (base : Measure X) (logp : X → ℝ) : Measure X :=
  base.withDensity fun x => ENNReal.ofReal (Real.exp (logp x))

/-- A single certified primitive equational rewrite step witnessing `f =ᵐ[base] g`. -/
structure AlgStep {X : Type*} [MeasurableSpace X]
    (base : Measure X) (f g : X → ℝ) where
  /-- Pointwise `base`-a.e. equality of log-densities. -/
  ae_eq : f =ᵐ[base] g

namespace AlgStep

/-- Construct a primitive rewrite step from a pointwise equality `∀ x, f x = g x`. -/
theorem ofEq {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : ∀ x, f x = g x) : AlgStep base f g :=
  ⟨Filter.Eventually.of_forall h⟩

/-- Construct a primitive rewrite step directly from an a.e. equality `f =ᵐ[base] g`. -/
theorem ofAeEq {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : f =ᵐ[base] g) : AlgStep base f g :=
  ⟨h⟩

end AlgStep

/-- Finite proof-carrying certificate / trace of `base`-a.e. log-density equalities suitable
for certifying traces from an equality-saturation (`egg`/`egglog`) rewrite pass. Closed under
reflexivity, symmetry, transitivity, additive congruence, and finite-sum congruence. -/
inductive AlgCert {X : Type u} [MeasurableSpace X] (base : Measure X) :
    (X → ℝ) → (X → ℝ) → Type (max u 1)
  | refl (f : X → ℝ) : AlgCert base f f
  | step {f g : X → ℝ} (s : AlgStep base f g) : AlgCert base f g
  | symm {f g : X → ℝ} (c : AlgCert base f g) : AlgCert base g f
  | trans {f g h : X → ℝ} (c₁ : AlgCert base f g) (c₂ : AlgCert base g h) :
      AlgCert base f h
  | addCongr {f₁ g₁ f₂ g₂ : X → ℝ}
      (c₁ : AlgCert base f₁ g₁) (c₂ : AlgCert base f₂ g₂) :
      AlgCert base (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x)
  | sumCongr {ι : Type} (s : Finset ι) {f g : ι → X → ℝ}
      (cs : ∀ i ∈ s, AlgCert base (f i) (g i)) :
      AlgCert base (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x)

namespace AlgCert

/-- Construct a single-step `AlgCert` from a pointwise equality `∀ x, f x = g x`. -/
def ofEq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : ∀ x, f x = g x) : AlgCert base f g :=
  AlgCert.step (AlgStep.ofEq h)

/-- Construct a single-step `AlgCert` from an a.e. equality `f =ᵐ[base] g`. -/
def ofAeEq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : f =ᵐ[base] g) : AlgCert base f g :=
  AlgCert.step (AlgStep.ofAeEq h)

private lemma ae_eq_finset_sum {X : Type*} [MeasurableSpace X] {base : Measure X}
    {ι : Type*} (s : Finset ι) {f g : ι → X → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[base] g i) :
    (fun x => ∑ i ∈ s, f i x) =ᵐ[base] (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.rfl
  | @insert a t ha ih =>
    have ha' : f a =ᵐ[base] g a := h a (Finset.mem_insert_self a t)
    have ht' : (fun x => ∑ i ∈ t, f i x) =ᵐ[base] (fun x => ∑ i ∈ t, g i x) :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha', ht'] with x hxa hxt
    simp only [Finset.sum_insert ha, hxa, hxt]

/-- Soundness of proof-carrying equational rewrite traces: every `AlgCert base f g`
certifies `f =ᵐ[base] g`. -/
theorem ae_eq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) : f =ᵐ[base] g := by
  induction c with
  | refl _ => exact Filter.EventuallyEq.rfl
  | step s => exact s.ae_eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | addCongr _ _ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with x h₁ h₂
    rw [h₁, h₂]
  | sumCongr s _ ih =>
    exact ae_eq_finset_sum s ih

/-- Every certified `AlgCert base f g` preserves the exact unnormalized `withDensity` measure. -/
theorem withDensity_eq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    expTiltMeasure base f = expTiltMeasure base g := by
  unfold expTiltMeasure
  refine withDensity_congr_ae ?_
  filter_upwards [c.ae_eq] with x hx
  rw [hx]

/-- Lift any certified `AlgCert base f g` directly into a `SoundRewrite` using `Kernel.id`. -/
theorem toSoundRewrite {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    SoundRewrite (expTiltMeasure base f) (expTiltMeasure base g) Kernel.id where
  markov := inferInstance
  sound := by
    rw [← c.withDensity_eq]
    exact (SoundRewrite.refl (expTiltMeasure base f)).sound

/-- Exact total-mass preservation for any certified `AlgCert`. -/
theorem preserves_totalMass {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    (expTiltMeasure base g) Set.univ = (expTiltMeasure base f) Set.univ :=
  soundRewrite_totalMass_eq c.toSoundRewrite

/-- Exact `ENNReal.log` model-evidence preservation for any certified `AlgCert`. -/
theorem preserves_logEvidence_ennreal {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (c : AlgCert base f g) :
    ENNReal.log ((expTiltMeasure base g) Set.univ) =
      ENNReal.log ((expTiltMeasure base f) Set.univ) :=
  soundRewrite_logEvidence_ennreal_eq c.toSoundRewrite

/-- Exact real-valued `Real.log Z` preservation for any certified `AlgCert`.
Note: `Real.log (Z.toReal)` is meaningful only when `0 < Z < ⊤`, since
`Real.log 0 = Real.log (1 : ℝ≥0∞).toReal = Real.log (⊤ : ℝ≥0∞).toReal = 0`; use
`preserves_totalMass` or `preserves_logEvidence_ennreal` to distinguish `0`, `1`, and `⊤`. -/
theorem preserves_logEvidence_real {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (c : AlgCert base f g) :
    Real.log ((expTiltMeasure base g) Set.univ).toReal =
      Real.log ((expTiltMeasure base f) Set.univ).toReal :=
  soundRewrite_logEvidence_real_eq c.toSoundRewrite

/-- Compose an `AlgCert` algebraic rewrite pass BEFORE any `SoundRewritePipeline`
(e.g., EqSat/SICM hoisting feeding into `LogQuad`, `DenseGp`, or `ResidualComposition`). -/
def prependPipeline {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {base : Measure X} {f g : X → ℝ} {ν : Measure Y}
    (c : AlgCert base f g)
    (p : SoundRewritePipeline (expTiltMeasure base g) ν) :
    SoundRewritePipeline (expTiltMeasure base f) ν :=
  SoundRewritePipeline.cons c.toSoundRewrite p

/-- Append a single certified `SoundRewrite` step at the end of a `SoundRewritePipeline`. -/
def _root_.NumenomicsPPL.SoundRewritePipeline.snoc {X Y Z : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} {K : Kernel Z Y}
    (p : SoundRewritePipeline μ ν) (step : SoundRewrite ν ξ K) :
    SoundRewritePipeline μ ξ := by
  induction p with
  | nil _ =>
    exact SoundRewritePipeline.cons step (SoundRewritePipeline.nil _)
  | cons first _ ih =>
    exact SoundRewritePipeline.cons first (ih step)

/-- Compose an `AlgCert` algebraic rewrite pass AFTER any `SoundRewritePipeline`. -/
def appendPipeline {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {base : Measure Y} {f g : Y → ℝ}
    (p : SoundRewritePipeline μ (expTiltMeasure base f))
    (c : AlgCert base f g) :
    SoundRewritePipeline μ (expTiltMeasure base g) :=
  SoundRewritePipeline.snoc p c.toSoundRewrite

/-- Prepending a certified `AlgCert` pass before any `SoundRewritePipeline` preserves
total mass and `ENNReal.log` evidence identically. -/
theorem prependPipeline_preserves_evidence {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {base : Measure X} {f g : X → ℝ} {ν : Measure Y}
    (c : AlgCert base f g)
    (p : SoundRewritePipeline (expTiltMeasure base g) ν) :
    ν Set.univ = (expTiltMeasure base f) Set.univ ∧
      ENNReal.log (ν Set.univ) = ENNReal.log ((expTiltMeasure base f) Set.univ) :=
  ⟨soundRewritePipeline_totalMass_eq (c.prependPipeline p),
    soundRewritePipeline_logEvidence_ennreal_eq (c.prependPipeline p)⟩

/-- Appending a certified `AlgCert` pass after any `SoundRewritePipeline` preserves
total mass and `ENNReal.log` evidence identically. -/
theorem appendPipeline_preserves_evidence {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {base : Measure Y} {f g : Y → ℝ}
    (p : SoundRewritePipeline μ (expTiltMeasure base f))
    (c : AlgCert base f g) :
    (expTiltMeasure base g) Set.univ = μ Set.univ ∧
      ENNReal.log ((expTiltMeasure base g) Set.univ) = ENNReal.log (μ Set.univ) :=
  ⟨soundRewritePipeline_totalMass_eq (appendPipeline p c),
    soundRewritePipeline_logEvidence_ennreal_eq (appendPipeline p c)⟩

/-- Replacing one factor inside a `DensitySpec` using an `AlgCert` preserves the denoted
measure and yields a `SoundRewrite` (generalizing pointwise `soundRewrite_expr_congr` to
`base`-a.e. equational rewrite certificates). -/
theorem densitySpec_toSoundRewrite {X : Type u} [MeasurableSpace X]
    (base : Measure X) (before after : List (LogFactor X)) {f g : LogFactor X}
    (c : AlgCert base f.fn g.fn) :
    SoundRewrite (DensitySpec.mk base (before ++ f :: after)).denote
      (DensitySpec.mk base (before ++ g :: after)).denote Kernel.id := by
  have hae :
      (DensitySpec.mk base (before ++ f :: after)).totalLogDensity =ᵐ[base]
        (DensitySpec.mk base (before ++ g :: after)).totalLogDensity := by
    filter_upwards [c.ae_eq] with x hx
    simp only [DensitySpec.totalLogDensity, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, hx]
  exact (AlgCert.ofAeEq hae).toSoundRewrite

end AlgCert

/-- Constant-shift equational rewrite certificate witnessing `f =ᵐ[base] g + c`, tracking
dropped or hoisted log-normalizing constants explicitly. -/
structure AlgShiftCert {X : Type*} [MeasurableSpace X]
    (base : Measure X) (f g : X → ℝ) (c : ℝ) where
  /-- Pointwise `base`-a.e. shifted equality `f x = g x + c`. -/
  ae_shift : f =ᵐ[base] fun x => g x + c

namespace AlgShiftCert

/-- Any exact `AlgCert` is an `AlgShiftCert` with zero constant shift `c = 0`. -/
theorem ofAlgCert {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (cert : AlgCert base f g) : AlgShiftCert base f g 0 where
  ae_shift := by
    filter_upwards [cert.ae_eq] with x hx
    simp [hx]

/-- Transitive composition of shifted certificates accumulates constant shifts additively. -/
theorem trans {X : Type*} [MeasurableSpace X] {base : Measure X} {f g h : X → ℝ} {c₁ c₂ : ℝ}
    (s₁ : AlgShiftCert base f g c₁) (s₂ : AlgShiftCert base g h c₂) :
    AlgShiftCert base f h (c₁ + c₂) where
  ae_shift := by
    filter_upwards [s₁.ae_shift, s₂.ae_shift] with x h₁ h₂
    linarith

/-- Additive congruence of shifted certificates sums the two tracked constant shifts. -/
theorem addCongr {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f₁ g₁ f₂ g₂ : X → ℝ} {c₁ c₂ : ℝ}
    (s₁ : AlgShiftCert base f₁ g₁ c₁) (s₂ : AlgShiftCert base f₂ g₂ c₂) :
    AlgShiftCert base (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) (c₁ + c₂) where
  ae_shift := by
    filter_upwards [s₁.ae_shift, s₂.ae_shift] with x h₁ h₂
    linarith

/-- Symmetric reversal negates the tracked constant shift. -/
theorem symm {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ} {c : ℝ}
    (s : AlgShiftCert base f g c) : AlgShiftCert base g f (-c) where
  ae_shift := by
    filter_upwards [s.ae_shift] with x hx
    linarith

/-- A zero-shift `AlgShiftCert` collapses to an exact `AlgCert`. -/
def toAlgCert {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (s : AlgShiftCert base f g 0) : AlgCert base f g :=
  AlgCert.ofAeEq (by filter_upwards [s.ae_shift] with x hx; simpa using hx)

/-- Shifting a log-density by `+c` scales the unnormalized `withDensity` measure by `exp c`. -/
theorem withDensity_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    expTiltMeasure base f =
      ENNReal.ofReal (Real.exp c) • expTiltMeasure base g := by
  ext A hA
  unfold expTiltMeasure
  rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, withDensity_apply _ hA,
    ← lintegral_const_mul' (ENNReal.ofReal (Real.exp c)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have hrestr : f =ᵐ[base.restrict A] fun x => g x + c :=
    ae_restrict_of_ae s.ae_shift
  filter_upwards [hrestr] with x hx
  rw [hx, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

/-- Shifting a log-density by `+c` multiplies total mass by `exp c`. -/
theorem totalMass_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    (expTiltMeasure base f) Set.univ =
      ENNReal.ofReal (Real.exp c) * (expTiltMeasure base g) Set.univ := by
  rw [s.withDensity_eq, smul_apply, smul_eq_mul]

/-- Shifting a log-density by `+c` shifts `ENNReal.log Z` by `+(c : EReal)`, uniformly
handling `Z = 0` (`⊥`), finite positive `Z`, and `Z = ⊤` (`⊤`). -/
theorem logEvidence_ennreal_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    ENNReal.log ((expTiltMeasure base f) Set.univ) =
      (c : EReal) + ENNReal.log ((expTiltMeasure base g) Set.univ) := by
  rw [s.totalMass_eq]
  have hlogc : ENNReal.log (ENNReal.ofReal (Real.exp c)) = (c : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos c), Real.log_exp]
  rw [ENNReal.log_mul_add, hlogc]

/-- When `c = 0`, an `AlgShiftCert` preserves exact unnormalized density, exact `SoundRewrite`,
and exact `ENNReal.log` model evidence. -/
theorem zero_shift_exact {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (s : AlgShiftCert base f g 0) :
    expTiltMeasure base f = expTiltMeasure base g ∧
      (expTiltMeasure base f) Set.univ = (expTiltMeasure base g) Set.univ ∧
      ENNReal.log ((expTiltMeasure base f) Set.univ) =
        ENNReal.log ((expTiltMeasure base g) Set.univ) := by
  have hc := s.toAlgCert
  exact ⟨hc.withDensity_eq, hc.preserves_totalMass.symm, hc.preserves_logEvidence_ennreal.symm⟩

end AlgShiftCert

/-! ## Section 2: Distributive Quadratic-Sum SICM Rewrite (Algebraic Core of `gdsem`) -/

/-- Hoisted per-group precision sufficient statistic `W_k = ∑_{i : g i = k} w i`. -/
def sicmGroupPrec {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ) (k : Fin G) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = k), w i

/-- Hoisted per-group linear sufficient statistic `B_k = ∑_{i : g i = k} w i * (y i - a i)`. -/
def sicmGroupLinear {N G : ℕ} (g : Fin N → Fin G) (w y a : Fin N → ℝ) (k : Fin G) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = k), w i * (y i - a i)

/-- Observation-level residual quadratic term `∑ i, -(1/2) * w i * (y i - a i)^2`. -/
def sicmResidualQuad {N : ℕ} (w y a : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - a i) ^ 2

/-- Per-group canonical `LogQuad` formed by the hoisted sufficient statistics `(W_k, B_k, 0)`. -/
def sicmGroupLogQuad {N G : ℕ} (g : Fin N → Fin G) (w y a : Fin N → ℝ) (k : Fin G) : LogQuad :=
  ⟨sicmGroupPrec g w k, sicmGroupLinear g w y a k, 0⟩

/-- Nonnegative per-observation precision weights yield nonnegative hoisted group precisions. -/
theorem sicmGroupPrec_nonneg {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : Fin G) :
    0 ≤ sicmGroupPrec g w k :=
  Finset.sum_nonneg fun i _ => hw i

/-- Strictly positive precision weights yield strictly positive hoisted precision `W_k > 0`
for every nonempty group `k`. -/
theorem sicmGroupPrec_pos {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (k : Fin G) (hne : ∃ i, g i = k) :
    0 < sicmGroupPrec g w k := by
  rcases hne with ⟨i₀, hi₀⟩
  unfold sicmGroupPrec
  refine Finset.sum_pos (fun i _ => hw i) ⟨i₀, ?_⟩
  simp [hi₀]

/-- Exact distributive weighted-quadratic hoisting / group sufficient-statistic identity:
`∑ i, -(1/2) * w i * (y i - (a i + b (g i)))^2 =
  (∑ i, -(1/2) * w i * (y i - a i)^2) + ∑ k, (-(1/2) * W_k * (b k)^2 + B_k * b k)`. -/
theorem sicm_weighted_quadratic_group_eq {N G : ℕ}
    (g : Fin N → Fin G) (w y a : Fin N → ℝ) (b : Fin G → ℝ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 =
      sicmResidualQuad w y a +
        ∑ k : Fin G,
          (-(1 / 2 : ℝ) * sicmGroupPrec g w k * (b k) ^ 2 +
            sicmGroupLinear g w y a k * b k) := by
  have hexpand : ∀ i : Fin N,
      -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 =
        -(1 / 2 : ℝ) * w i * (y i - a i) ^ 2 +
          (-(1 / 2 : ℝ) * w i * (b (g i)) ^ 2 + w i * (y i - a i) * b (g i)) := fun i => by
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib]
  unfold sicmResidualQuad sicmGroupPrec sicmGroupLinear
  congr 1
  have hpart :
      ∑ i : Fin N, (-(1 / 2 : ℝ) * w i * (b (g i)) ^ 2 + w i * (y i - a i) * b (g i)) =
        ∑ k : Fin G, ∑ i ∈ Finset.univ.filter (fun i => g i = k),
          (-(1 / 2 : ℝ) * w i * (b k) ^ 2 + w i * (y i - a i) * b k) := by
    have h := grouped_observation_sum g (fun i => i)
      (fun k i => -(1 / 2 : ℝ) * w i * (b k) ^ 2 + w i * (y i - a i) * b k)
    exact h
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- `LogQuad` form of `sicm_weighted_quadratic_group_eq`, exposing each group term as
`(sicmGroupLogQuad g w y a k).eval (b k)` for downstream `O(G)` `LogQuad` elimination. -/
theorem sicm_weighted_quadratic_group_logQuad_eq {N G : ℕ}
    (g : Fin N → Fin G) (w y a : Fin N → ℝ) (b : Fin G → ℝ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 =
      sicmResidualQuad w y a +
        ∑ k : Fin G, (sicmGroupLogQuad g w y a k).eval (b k) := by
  rw [sicm_weighted_quadratic_group_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sicmGroupLogQuad, LogQuad.eval]

/-- Proof-carrying `AlgCert` for distributive weighted-quadratic group hoisting on
`Θ × (Fin G → ℝ)` with parameterized precision weights `w : Θ → Fin N → ℝ`, offsets
`a : Θ → Fin N → ℝ`, and arbitrary additional log-density `rest`. -/
def sicm_weighted_quadratic_group_cert {Θ : Type u} [MeasurableSpace Θ]
    {N G : ℕ} (base : Measure (Θ × (Fin G → ℝ)))
    (g : Fin N → Fin G) (y : Fin N → ℝ)
    (w a : Θ → Fin N → ℝ) (rest : Θ × (Fin G → ℝ) → ℝ) :
    AlgCert base
      (fun p => rest p +
        ∑ i : Fin N, -(1 / 2 : ℝ) * w p.1 i * (y i - (a p.1 i + p.2 (g i))) ^ 2)
      (fun p => rest p +
        (sicmResidualQuad (w p.1) y (a p.1) +
          ∑ k : Fin G,
            (-(1 / 2 : ℝ) * sicmGroupPrec g (w p.1) k * (p.2 k) ^ 2 +
              sicmGroupLinear g (w p.1) y (a p.1) k * p.2 k))) :=
  AlgCert.addCongr (AlgCert.refl rest)
    (AlgCert.ofEq fun p => sicm_weighted_quadratic_group_eq g (w p.1) y (a p.1) p.2)

/-- Certified `SoundRewrite` for distributive weighted-quadratic group SICM hoisting
(algebraic core of `gdsem`), preserving exact unnormalized joint measure and exact `log Z`
while isolating the `b`-dependent likelihood into `G` group-level `LogQuad` sufficient
statistics `(W_k(θ), B_k(θ))`. Here `w` and `a` depend only on kept parameters `θ` (not on
`b`), and `W_k`/`B_k` remain `θ`-parameterized sums over `Fin N` rather than precomputed
`N`-free constants. -/
theorem sicm_weighted_quadratic_group_sound {Θ : Type u} [MeasurableSpace Θ]
    {N G : ℕ} (base : Measure (Θ × (Fin G → ℝ)))
    (g : Fin N → Fin G) (y : Fin N → ℝ)
    (w a : Θ → Fin N → ℝ) (rest : Θ × (Fin G → ℝ) → ℝ) :
    SoundRewrite
      (expTiltMeasure base fun p => rest p +
        ∑ i : Fin N, -(1 / 2 : ℝ) * w p.1 i * (y i - (a p.1 i + p.2 (g i))) ^ 2)
      (expTiltMeasure base fun p => rest p +
        (sicmResidualQuad (w p.1) y (a p.1) +
          ∑ k : Fin G,
            (-(1 / 2 : ℝ) * sicmGroupPrec g (w p.1) k * (p.2 k) ^ 2 +
              sicmGroupLinear g (w p.1) y (a p.1) k * p.2 k)))
      Kernel.id :=
  (sicm_weighted_quadratic_group_cert base g y w a rest).toSoundRewrite

/-- Exact unnormalized joint measure equality and `ENNReal.log` evidence preservation for
`sicm_weighted_quadratic_group_sound`. -/
theorem sicm_weighted_quadratic_group_evidence {Θ : Type u} [MeasurableSpace Θ]
    {N G : ℕ} (base : Measure (Θ × (Fin G → ℝ)))
    (g : Fin N → Fin G) (y : Fin N → ℝ)
    (w a : Θ → Fin N → ℝ) (rest : Θ × (Fin G → ℝ) → ℝ) :
    let μ_orig := expTiltMeasure base fun p => rest p +
      ∑ i : Fin N, -(1 / 2 : ℝ) * w p.1 i * (y i - (a p.1 i + p.2 (g i))) ^ 2
    let μ_hoisted := expTiltMeasure base fun p => rest p +
      (sicmResidualQuad (w p.1) y (a p.1) +
        ∑ k : Fin G,
          (-(1 / 2 : ℝ) * sicmGroupPrec g (w p.1) k * (p.2 k) ^ 2 +
            sicmGroupLinear g (w p.1) y (a p.1) k * p.2 k))
    μ_hoisted.bind Kernel.id = μ_orig ∧
      μ_hoisted = μ_orig ∧
      μ_hoisted Set.univ = μ_orig Set.univ ∧
      ENNReal.log (μ_hoisted Set.univ) = ENNReal.log (μ_orig Set.univ) := by
  dsimp only
  have hr := sicm_weighted_quadratic_group_sound base g y w a rest
  have hc := sicm_weighted_quadratic_group_cert base g y w a rest
  exact ⟨hr.sound, hc.withDensity_eq.symm, hc.preserves_totalMass, hc.preserves_logEvidence_ennreal⟩

/-! ## Section 3: Hoisted Gram Sufficient Statistics & Scale-Cancellation Rewrite (Algebraic Core of `r2d2m2`)

Covers the isotropic scalar-scale (`σ`), fixed-`(X, y)` regression core without observation
offsets or per-coordinate `sqrt(w * φ_k)` scaling inside the reparameterization map. -/

/-- Exact Gram sufficient-statistic expansion of the squared residual norm
`∑ i, (y i - (X *ᵥ β) i)^2 = yᵀy - 2 (Xᵀy)ᵀβ + βᵀ(XᵀX)β`. -/
theorem gram_residual_sq_sum_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (β : Fin P → ℝ) :
    ∑ i : Fin N, (y i - (X.mulVec β) i) ^ 2 =
      dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) β +
        dotProduct β ((Xᵀ * X).mulVec β) := by
  have hsq : ∑ i : Fin N, (y i - (X.mulVec β) i) ^ 2 =
      dotProduct (y - X.mulVec β) (y - X.mulVec β) := by
    simp only [dotProduct, Pi.sub_apply, sq]
  have hvecMul_eq : ∀ u : Fin N → ℝ, u ᵥ* X = Xᵀ.mulVec u := fun u => by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hcross1 : dotProduct y (X.mulVec β) = dotProduct (Xᵀ.mulVec y) β := by
    rw [Matrix.dotProduct_mulVec, hvecMul_eq]
  have hcross2 : dotProduct (X.mulVec β) y = dotProduct (Xᵀ.mulVec y) β := by
    rw [dotProduct_comm, hcross1]
  have hquad : dotProduct (X.mulVec β) (X.mulVec β) =
      dotProduct β ((Xᵀ * X).mulVec β) := by
    calc
      dotProduct (X.mulVec β) (X.mulVec β)
          = dotProduct (Xᵀ.mulVec (X.mulVec β)) β := by
            rw [Matrix.dotProduct_mulVec, hvecMul_eq]
      _ = dotProduct β (Xᵀ.mulVec (X.mulVec β)) := dotProduct_comm _ _
      _ = dotProduct β ((Xᵀ * X).mulVec β) := by rw [Matrix.mulVec_mulVec]
  rw [hsq, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2, hquad]
  ring

/-- Exact hoisted Gram quadratic Gaussian log-likelihood identity for `σ > 0`, turning
`O(N·P)` observation-loop evaluation into `O(P²)` evaluation using precomputed
`(yᵀy, Xᵀy, XᵀX)`. -/
theorem hoisted_gram_quadratic_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (β : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec β) i) / σ) ^ 2 =
      (-1 / (2 * σ ^ 2)) *
        (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) β +
          dotProduct β ((Xᵀ * X).mulVec β)) := by
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  have hterm : ∀ i : Fin N,
      -(1 / 2 : ℝ) * ((y i - (X.mulVec β) i) / σ) ^ 2 =
        (-1 / (2 * σ ^ 2)) * (y i - (X.mulVec β) i) ^ 2 := fun i => by
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, gram_residual_sq_sum_eq]

/-- Proof-carrying `AlgCert` for hoisting a Gaussian regression log-likelihood into
precomputable Gram sufficient statistics `(yᵀy, Xᵀy, XᵀX)` on `Θ × (Fin P → ℝ)` whenever
`0 < σ p.1` holds `base`-a.e. -/
def hoisted_gram_quadratic_cert {Θ : Type u} [MeasurableSpace Θ]
    {N P : ℕ} (base : Measure (Θ × (Fin P → ℝ)))
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (σ : Θ → ℝ) (hσ : ∀ᵐ p ∂base, 0 < σ p.1)
    (rest : Θ × (Fin P → ℝ) → ℝ) :
    AlgCert base
      (fun p => rest p +
        ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2) i) / σ p.1) ^ 2)
      (fun p => rest p +
        (-1 / (2 * (σ p.1) ^ 2)) *
          (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) p.2 +
            dotProduct p.2 ((Xᵀ * X).mulVec p.2))) :=
  AlgCert.addCongr (AlgCert.refl rest)
    (AlgCert.ofAeEq (by
      filter_upwards [hσ] with p hp
      exact hoisted_gram_quadratic_eq X y p.2 hp))

/-- Certified `SoundRewrite` lifting hoisted Gram sufficient statistics `(yᵀy, Xᵀy, XᵀX)`
to exact joint measure and `log Z` preservation. -/
theorem hoisted_gram_quadratic_sound {Θ : Type u} [MeasurableSpace Θ]
    {N P : ℕ} (base : Measure (Θ × (Fin P → ℝ)))
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (σ : Θ → ℝ) (hσ : ∀ᵐ p ∂base, 0 < σ p.1)
    (rest : Θ × (Fin P → ℝ) → ℝ) :
    SoundRewrite
      (expTiltMeasure base fun p => rest p +
        ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2) i) / σ p.1) ^ 2)
      (expTiltMeasure base fun p => rest p +
        (-1 / (2 * (σ p.1) ^ 2)) *
          (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) p.2 +
            dotProduct p.2 ((Xᵀ * X).mulVec p.2)))
      Kernel.id :=
  (hoisted_gram_quadratic_cert base X y σ hσ rest).toSoundRewrite

/-- Exact measure equality and `ENNReal.log` evidence preservation for
`hoisted_gram_quadratic_sound`. -/
theorem hoisted_gram_quadratic_evidence {Θ : Type u} [MeasurableSpace Θ]
    {N P : ℕ} (base : Measure (Θ × (Fin P → ℝ)))
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (σ : Θ → ℝ) (hσ : ∀ᵐ p ∂base, 0 < σ p.1)
    (rest : Θ × (Fin P → ℝ) → ℝ) :
    let μ_orig := expTiltMeasure base fun p => rest p +
      ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2) i) / σ p.1) ^ 2
    let μ_gram := expTiltMeasure base fun p => rest p +
      (-1 / (2 * (σ p.1) ^ 2)) *
        (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) p.2 +
          dotProduct p.2 ((Xᵀ * X).mulVec p.2))
    μ_gram.bind Kernel.id = μ_orig ∧
      μ_gram = μ_orig ∧
      μ_gram Set.univ = μ_orig Set.univ ∧
      ENNReal.log (μ_gram Set.univ) = ENNReal.log (μ_orig Set.univ) := by
  dsimp only
  have hr := hoisted_gram_quadratic_sound base X y σ hσ rest
  have hc := hoisted_gram_quadratic_cert base X y σ hσ rest
  exact ⟨hr.sound, hc.withDensity_eq.symm, hc.preserves_totalMass, hc.preserves_logEvidence_ennreal⟩

/-! ### Exact `σ`-cancellation reparameterization (`β = σ • z`, log-Jacobian `+P * log σ`) -/

/-- Exact scalar algebraic `σ`-cancellation: `((y - σ * η) / σ)^2 = (y / σ - η)^2` for `σ > 0`. -/
theorem scale_cancellation_sq_eq (y η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((y - σ * η) / σ) ^ 2 = (y / σ - η) ^ 2 := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp

/-- Exact vector/matrix `σ`-cancellation under `β = σ • z` (`σ > 0`):
`∑ i, -(1/2) * ((y i - (X *ᵥ (σ • z)) i) / σ)^2 = ∑ i, -(1/2) * (y i / σ - (X *ᵥ z) i)^2`. -/
theorem scale_cancellation_loglik_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (z : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec (σ • z)) i) / σ) ^ 2 =
      ∑ i : Fin N, -(1 / 2 : ℝ) * (y i / σ - (X.mulVec z) i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, scale_cancellation_sq_eq _ _ hσ]

/-- Combined `σ`-cancellation and hoisted Gram quadratic form under `β = σ • z` (`σ > 0`). -/
theorem scale_cancellation_gram_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (z : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec (σ • z)) i) / σ) ^ 2 =
      -(1 / 2 : ℝ) *
        (dotProduct y y / σ ^ 2 - 2 * (dotProduct (Xᵀ.mulVec y) z / σ) +
          dotProduct z ((Xᵀ * X).mulVec z)) := by
  rw [hoisted_gram_quadratic_eq X y (σ • z) hσ]
  have h1 : dotProduct (Xᵀ.mulVec y) (σ • z) = σ * dotProduct (Xᵀ.mulVec y) z := by
    rw [dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (σ • z) ((Xᵀ * X).mulVec (σ • z)) =
      σ ^ 2 * dotProduct z ((Xᵀ * X).mulVec z) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, h2]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp

/-- Haar change-of-variables lemma for isotropic scaling `z ↦ σ • z` (`σ > 0`) on
`Fin P → ℝ` with exact Jacobian `exp(P * log σ) = σ ^ P`. -/
private lemma lintegral_scale_smul_volume {P : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {h : (Fin P → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : Fin P → ℝ,
        h (σ • z) * ENNReal.ofReal (Real.exp ((P : ℝ) * Real.log σ))
        ∂(volume : Measure (Fin P → ℝ)) =
      ∫⁻ β : Fin P → ℝ, h β ∂(volume : Measure (Fin P → ℝ)) := by
  let A : Matrix (Fin P) (Fin P) ℝ := Matrix.diagonal fun _ => σ
  let g : (Fin P → ℝ) →ₗ[ℝ] (Fin P → ℝ) := A.mulVecLin
  have hg_apply : ∀ z : Fin P → ℝ, g z = σ • z := fun z => by
    ext i
    simp [g, A, Matrix.mulVec_diagonal]
  have hdet_eq : A.det = σ ^ P := by
    simp [A, Matrix.det_diagonal]
  have hdet_pos : 0 < A.det := by
    rw [hdet_eq]
    exact pow_pos hσ P
  have hdet_ne : A.det ≠ 0 := hdet_pos.ne'
  have hg_det : LinearMap.det g ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    exact hdet_ne
  have hg_meas : Measurable g := by
    have : (g : (Fin P → ℝ) → (Fin P → ℝ)) = fun z => σ • z := funext hg_apply
    rw [this]
    exact measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
  have hmap : Measure.map g (volume : Measure (Fin P → ℝ)) =
      ENNReal.ofReal |(A.det)⁻¹| • (volume : Measure (Fin P → ℝ)) := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Fin P → ℝ)) hg_det
    rwa [Matrix.det_mulVecLin] at hm
  have hexp_eq : Real.exp ((P : ℝ) * Real.log σ) = |A.det| := by
    rw [hdet_eq, abs_of_pos (pow_pos hσ P), mul_comm, Real.exp_mul, Real.exp_log hσ,
      Real.rpow_natCast]
  rw [hexp_eq, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hchg :
      ∫⁻ z : Fin P → ℝ, h (σ • z) ∂(volume : Measure (Fin P → ℝ)) =
        ENNReal.ofReal |(A.det)⁻¹| * ∫⁻ β : Fin P → ℝ, h β ∂(volume : Measure (Fin P → ℝ)) := by
    have hl := lintegral_map (μ := (volume : Measure (Fin P → ℝ))) hh hg_meas
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hl
    simpa only [hg_apply] using hl.symm
  rw [hchg, mul_comm (ENNReal.ofReal |(A.det)⁻¹| * _), ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), ENNReal.ofReal_one, one_mul]

/-- The scale reparameterization map `(θ, σ, z) ↦ (θ, σ, σ • z)` on `Θ × ℝ × (Fin P → ℝ)`. -/
def scaleReparamMap (Θ : Type*) (P : ℕ) :
    Θ × ℝ × (Fin P → ℝ) → Θ × ℝ × (Fin P → ℝ) :=
  fun p => (p.1, p.2.1, p.2.1 • p.2.2)

/-- Measurability of `scaleReparamMap Θ P`. -/
lemma measurable_scaleReparamMap (Θ : Type*) [MeasurableSpace Θ] (P : ℕ) :
    Measurable (scaleReparamMap Θ P) := by
  unfold scaleReparamMap
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_fst.comp measurable_snd).mul
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))

/-- Exact Jacobian-corrected pushforward identity for `(θ, σ, z) ↦ (θ, σ, σ • z)`:
for any `SFinite` measures `μΘ` on `Θ` and `μσ` on `ℝ` with `0 < σ` holding `μσ`-a.e.,
and any measurable log-density `logp : Θ × ℝ × (Fin P → ℝ) → ℝ`, pushing forward the
Jacobian-adjusted measure with log-density `logp (θ, σ, σ • z) + P * log σ` along
`(θ, σ, z) ↦ (θ, σ, σ • z)` recovers `expTiltMeasure (μΘ × μσ × volume) logp` identically. -/
theorem scale_reparam_pushforward {Θ : Type*} [MeasurableSpace Θ] {P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (logp : Θ × ℝ × (Fin P → ℝ) → ℝ) (hlogp : Measurable logp) :
    let base : Measure (Θ × ℝ × (Fin P → ℝ)) :=
      μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))
    (expTiltMeasure base fun p =>
        logp (scaleReparamMap Θ P p) + (P : ℝ) * Real.log p.2.1).map (scaleReparamMap Θ P) =
      expTiltMeasure base logp := by
  intro base
  let T := scaleReparamMap Θ P
  have hT : Measurable T := measurable_scaleReparamMap Θ P
  have hmeas_lhs : Measurable fun p : Θ × ℝ × (Fin P → ℝ) =>
      ENNReal.ofReal (Real.exp (logp (T p) + (P : ℝ) * Real.log p.2.1)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((hlogp.comp hT).add
          (measurable_const.mul (Real.measurable_log.comp (measurable_fst.comp measurable_snd)))))
  have hmeas_rhs : Measurable fun p : Θ × ℝ × (Fin P → ℝ) =>
      ENNReal.ofReal (Real.exp (logp p)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hlogp)
  ext s hs
  unfold expTiltMeasure
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs]
  have hind_lhs : Measurable
      ((T ⁻¹' s).indicator fun p =>
        ENNReal.ofReal (Real.exp (logp (T p) + (P : ℝ) * Real.log p.2.1))) :=
    hmeas_lhs.indicator (hT hs)
  have hind_rhs : Measurable
      (s.indicator fun p => ENNReal.ofReal (Real.exp (logp p))) :=
    hmeas_rhs.indicator hs
  rw [MeasureTheory.lintegral_prod _ hind_lhs.aemeasurable,
    MeasureTheory.lintegral_prod _ hind_rhs.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hind_lhs_θ : Measurable (fun q : ℝ × (Fin P → ℝ) =>
      (T ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (Real.exp (logp (T p) + (P : ℝ) * Real.log p.2.1)))
        (θ, q)) :=
    hind_lhs.comp measurable_prodMk_left
  have hind_rhs_θ : Measurable (fun q : ℝ × (Fin P → ℝ) =>
      s.indicator (fun p => ENNReal.ofReal (Real.exp (logp p))) (θ, q)) :=
    hind_rhs.comp measurable_prodMk_left
  rw [MeasureTheory.lintegral_prod _ hind_lhs_θ.aemeasurable,
    MeasureTheory.lintegral_prod _ hind_rhs_θ.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hσ] with σ hσpos
  let h : (Fin P → ℝ) → ℝ≥0∞ :=
    fun β => s.indicator (fun p => ENNReal.ofReal (Real.exp (logp p))) (θ, σ, β)
  have hh : Measurable h :=
    (hind_rhs_θ.comp measurable_prodMk_left)
  have hpoint : ∀ z : Fin P → ℝ,
      (T ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (Real.exp (logp (T p) + (P : ℝ) * Real.log p.2.1)))
        (θ, σ, z) =
        h (σ • z) * ENNReal.ofReal (Real.exp ((P : ℝ) * Real.log σ)) := fun z => by
    by_cases hz : (θ, σ, σ • z) ∈ s
    · have hmem : (θ, σ, z) ∈ T ⁻¹' s := hz
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hz, h, T, scaleReparamMap,
        Real.exp_add]
      exact ENNReal.ofReal_mul (Real.exp_nonneg _)
    · have hnot : (θ, σ, z) ∉ T ⁻¹' s := hz
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, h, zero_mul]
  simp_rw [hpoint]
  exact lintegral_scale_smul_volume hσpos hh

/-- General Jacobian-corrected `SoundRewrite` for `(θ, σ, z) ↦ (θ, σ, σ • z)` with exact
log-Jacobian `+P * Real.log σ` on `Θ × ℝ × (Fin P → ℝ)`. -/
theorem scale_reparam_sound {Θ : Type*} [MeasurableSpace Θ] {P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (logp : Θ × ℝ × (Fin P → ℝ) → ℝ) (hlogp : Measurable logp) :
    SoundRewrite
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))) logp)
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ))))
        fun p => logp (scaleReparamMap Θ P p) + (P : ℝ) * Real.log p.2.1)
      (Kernel.deterministic (scaleReparamMap Θ P) (measurable_scaleReparamMap Θ P)) :=
  SoundRewrite.ofDeterministic
    (scaleReparamMap Θ P)
    (measurable_scaleReparamMap Θ P)
    (scale_reparam_pushforward μΘ μσ hσ logp hlogp)

private lemma measurable_gaussian_regression_loglik {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) :
    Measurable fun p : Θ × ℝ × (Fin P → ℝ) =>
      ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2.2) i) / p.2.1) ^ 2 := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have hXβ : Measurable fun p : Θ × ℝ × (Fin P → ℝ) => (X.mulVec p.2.2) i := by
    change Measurable fun p : Θ × ℝ × (Fin P → ℝ) => ∑ j : Fin P, X i j * p.2.2 j
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hσ : Measurable fun p : Θ × ℝ × (Fin P → ℝ) => p.2.1 :=
    measurable_fst.comp measurable_snd
  exact measurable_const.mul (((measurable_const.sub hXβ).div hσ).pow_const 2)

private lemma ae_pos_sigma_prod {Θ : Type*} [MeasurableSpace Θ] {P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ) :
    ∀ᵐ p ∂(μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))), 0 < p.2.1 := by
  have h1 : ∀ᵐ q ∂(μσ.prod (volume : Measure (Fin P → ℝ))), 0 < q.1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hσ
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1

/-- Exact `σ`-cancellation reparameterization `SoundRewrite` for Gaussian regression under
`β = σ • z` (`σ > 0` `μσ`-a.e.): composes the Jacobian-corrected `(θ, σ, z) ↦ (θ, σ, σ • z)`
transport (`+P * Real.log σ`) with the proof-carrying algebraic cancellation
`((y - X (σ • z)) / σ)^2 = (y / σ - X z)^2`, preserving `ν.bind K = μ` and exact `log Z`. -/
theorem scale_cancellation_sound {Θ : Type u} [MeasurableSpace Θ] {N P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (rest : Θ × ℝ × (Fin P → ℝ) → ℝ) (hrest : Measurable rest) :
    SoundRewrite
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ))))
        fun p => rest p +
          ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2.2) i) / p.2.1) ^ 2)
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ))))
        fun p => rest (scaleReparamMap Θ P p) +
          (∑ i : Fin N, -(1 / 2 : ℝ) * (y i / p.2.1 - (X.mulVec p.2.2) i) ^ 2) +
          (P : ℝ) * Real.log p.2.1)
      (Kernel.deterministic (scaleReparamMap Θ P) (measurable_scaleReparamMap Θ P)) := by
  let base : Measure (Θ × ℝ × (Fin P → ℝ)) :=
    μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))
  let logp : Θ × ℝ × (Fin P → ℝ) → ℝ := fun p =>
    rest p + ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2.2) i) / p.2.1) ^ 2
  have hlogp : Measurable logp := hrest.add (measurable_gaussian_regression_loglik X y)
  have r_jac := scale_reparam_sound μΘ μσ hσ logp hlogp
  have hae_pos : ∀ᵐ p ∂base, 0 < p.2.1 := ae_pos_sigma_prod μΘ μσ hσ
  let c_cancel :
      AlgCert base
        (fun p => logp (scaleReparamMap Θ P p) + (P : ℝ) * Real.log p.2.1)
        (fun p => rest (scaleReparamMap Θ P p) +
          (∑ i : Fin N, -(1 / 2 : ℝ) * (y i / p.2.1 - (X.mulVec p.2.2) i) ^ 2) +
          (P : ℝ) * Real.log p.2.1) :=
    AlgCert.addCongr
      (AlgCert.addCongr (AlgCert.refl _)
        (AlgCert.ofAeEq (by
          filter_upwards [hae_pos] with p hp
          exact scale_cancellation_loglik_eq X y p.2.2 hp)))
      (AlgCert.refl _)
  have hcomp := r_jac.comp c_cancel.toSoundRewrite
  simpa only [Kernel.comp_id] using hcomp

/-- Exact `ν.bind K = μ`, total-mass preservation, and `ENNReal.log`
evidence preservation for `scale_cancellation_sound`. -/
theorem scale_cancellation_evidence {Θ : Type u} [MeasurableSpace Θ] {N P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (rest : Θ × ℝ × (Fin P → ℝ) → ℝ) (hrest : Measurable rest) :
    let base : Measure (Θ × ℝ × (Fin P → ℝ)) :=
      μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))
    let μ_orig := expTiltMeasure base fun p =>
      rest p + ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2.2) i) / p.2.1) ^ 2
    let ν_cancel := expTiltMeasure base fun p =>
      rest (scaleReparamMap Θ P p) +
        (∑ i : Fin N, -(1 / 2 : ℝ) * (y i / p.2.1 - (X.mulVec p.2.2) i) ^ 2) +
        (P : ℝ) * Real.log p.2.1
    let K := Kernel.deterministic (scaleReparamMap Θ P) (measurable_scaleReparamMap Θ P)
    ν_cancel.bind K = μ_orig ∧
      ν_cancel Set.univ = μ_orig Set.univ ∧
      ENNReal.log (ν_cancel Set.univ) = ENNReal.log (μ_orig Set.univ) := by
  dsimp only
  have r := scale_cancellation_sound μΘ μσ hσ X y rest hrest
  exact ⟨r.sound, soundRewrite_totalMass_eq r, soundRewrite_logEvidence_ennreal_eq r⟩

/-! ## Section 4: Concrete Non-Vacuity Witnesses -/

/-- Concrete 4-observation, 2-group heteroscedastic weighted quadratic witness verifying the
hoisted group sufficient statistics `(W_k, B_k)`, the exact algebraic identity, and the
lifted `SoundRewrite` measure & `ENNReal.log` evidence equality. -/
theorem witness_sicm_group_quadratic :
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let w : Fin 4 → ℝ := ![1, 3, 2, 4]
    let y : Fin 4 → ℝ := ![2, 4, 1, 5]
    let a : Fin 4 → ℝ := ![1, 1, 0, 2]
    let b : Fin 2 → ℝ := ![1, 2]
    let base : Measure (Unit × (Fin 2 → ℝ)) :=
      (Measure.dirac ()).prod (volume : Measure (Fin 2 → ℝ))
    let μ_orig := expTiltMeasure base fun p =>
      (0 : ℝ) + ∑ i : Fin 4, -(1 / 2 : ℝ) * w i * (y i - (a i + p.2 (g i))) ^ 2
    let μ_hoisted := expTiltMeasure base fun p =>
      (0 : ℝ) + (sicmResidualQuad w y a +
        ∑ k : Fin 2,
          (-(1 / 2 : ℝ) * sicmGroupPrec g w k * (p.2 k) ^ 2 +
            sicmGroupLinear g w y a k * p.2 k))
    (sicmGroupPrec g w 0 = 4 ∧ sicmGroupPrec g w 1 = 6) ∧
      (sicmGroupLinear g w y a 0 = 10 ∧ sicmGroupLinear g w y a 1 = 14) ∧
      sicmResidualQuad w y a = -33 ∧
      (∑ i : Fin 4, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 = -9) ∧
      (μ_hoisted.bind Kernel.id = μ_orig ∧
        μ_hoisted = μ_orig ∧
        μ_hoisted Set.univ = μ_orig Set.univ ∧
        ENNReal.log (μ_hoisted Set.univ) = ENNReal.log (μ_orig Set.univ)) := by
  intro g w y a b base μ_orig μ_hoisted
  have hW0 : sicmGroupPrec g w 0 = 4 := by
    unfold sicmGroupPrec
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [g, w]
  have hW1 : sicmGroupPrec g w 1 = 6 := by
    unfold sicmGroupPrec
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [g, w]
  have hB0 : sicmGroupLinear g w y a 0 = 10 := by
    unfold sicmGroupLinear
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [g, w, y, a]
  have hB1 : sicmGroupLinear g w y a 1 = 14 := by
    unfold sicmGroupLinear
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [g, w, y, a]
  have hR : sicmResidualQuad w y a = -33 := by
    unfold sicmResidualQuad
    rw [Fin.sum_univ_four]
    norm_num [w, y, a]
  have hval : ∑ i : Fin 4, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 = -9 := by
    rw [sicm_weighted_quadratic_group_eq, hR, Fin.sum_univ_two, hW0, hW1, hB0, hB1]
    norm_num [b]
  have r := sicm_weighted_quadratic_group_sound base g y (fun _ => w) (fun _ => a) (fun _ => 0)
  have hc := sicm_weighted_quadratic_group_cert base g y (fun _ => w) (fun _ => a) (fun _ => 0)
  have hν_eq : μ_hoisted = μ_orig := hc.withDensity_eq.symm
  exact ⟨⟨hW0, hW1⟩, ⟨hB0, hB1⟩, hR, hval,
    ⟨r.sound, hν_eq, soundRewrite_totalMass_eq r, soundRewrite_logEvidence_ennreal_eq r⟩⟩

/-- Concrete `N = 3, P = 2, σ = 2` witness verifying exact hoisted Gram sufficient statistics
`(yᵀy, Xᵀy, XᵀX)`, exact `σ`-cancellation under `β = σ • z`, and exact `SoundRewrite` +
`EvidencePreservation` for both rewrites. -/
theorem witness_hoisted_gram_and_scale_cancel :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]
    let y : Fin 3 → ℝ := ![1, 3, 5]
    let σ : ℝ := 2
    let z : Fin 2 → ℝ := ![1, 1 / 2]
    let β : Fin 2 → ℝ := σ • z
    let baseG : Measure (Unit × (Fin 2 → ℝ)) :=
      (Measure.dirac ()).prod (volume : Measure (Fin 2 → ℝ))
    let μ_gram_orig := expTiltMeasure baseG fun p =>
      (0 : ℝ) + ∑ i : Fin 3, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2) i) / σ) ^ 2
    let μ_gram_hoisted := expTiltMeasure baseG fun p =>
      (0 : ℝ) + (-1 / (2 * σ ^ 2)) *
        (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) p.2 +
          dotProduct p.2 ((Xᵀ * X).mulVec p.2))
    let μΘ : Measure Unit := Measure.dirac ()
    let μσ : Measure ℝ := Measure.dirac σ
    let baseSC : Measure (Unit × ℝ × (Fin 2 → ℝ)) :=
      μΘ.prod (μσ.prod (volume : Measure (Fin 2 → ℝ)))
    let μ_sc_orig := expTiltMeasure baseSC fun p =>
      (0 : ℝ) + ∑ i : Fin 3, -(1 / 2 : ℝ) * ((y i - (X.mulVec p.2.2) i) / p.2.1) ^ 2
    let ν_sc_cancel := expTiltMeasure baseSC fun p =>
      (0 : ℝ) + (∑ i : Fin 3, -(1 / 2 : ℝ) * (y i / p.2.1 - (X.mulVec p.2.2) i) ^ 2) +
        (2 : ℝ) * Real.log p.2.1
    let K_sc := Kernel.deterministic (scaleReparamMap Unit 2) (measurable_scaleReparamMap Unit 2)
    (dotProduct y y = 35 ∧
      Xᵀ.mulVec y = ![9, 13] ∧
      Xᵀ * X = !![3, 3; 3, 5]) ∧
      (∑ i : Fin 3, -(1 / 2 : ℝ) * ((y i - (X.mulVec β) i) / σ) ^ 2 = -(1 / 4 : ℝ) ∧
        ∑ i : Fin 3, -(1 / 2 : ℝ) * (y i / σ - (X.mulVec z) i) ^ 2 = -(1 / 4 : ℝ)) ∧
      (μ_gram_hoisted.bind Kernel.id = μ_gram_orig ∧
        μ_gram_hoisted = μ_gram_orig ∧
        μ_gram_hoisted Set.univ = μ_gram_orig Set.univ ∧
        ENNReal.log (μ_gram_hoisted Set.univ) = ENNReal.log (μ_gram_orig Set.univ)) ∧
      (ν_sc_cancel.bind K_sc = μ_sc_orig ∧
        ν_sc_cancel Set.univ = μ_sc_orig Set.univ ∧
        ENNReal.log (ν_sc_cancel Set.univ) = ENNReal.log (μ_sc_orig Set.univ)) := by
  intro X y σ z β baseG μ_gram_orig μ_gram_hoisted μΘ μσ baseSC μ_sc_orig ν_sc_cancel K_sc
  have hσ_ae : ∀ᵐ s ∂μσ, 0 < s := by
    simp [μσ, σ]
  have hyy : dotProduct y y = 35 := by
    simp only [dotProduct, Fin.sum_univ_three]
    norm_num [y]
  have hXty : Xᵀ.mulVec y = ![9, 13] := by
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X, y] <;> norm_num
  have hXtX : Xᵀ * X = !![3, 3; 3, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, X] <;> norm_num
  have hσpos : 0 < σ := by norm_num [σ]
  have hgram_val :
      ∑ i : Fin 3, -(1 / 2 : ℝ) * ((y i - (X.mulVec β) i) / σ) ^ 2 = -(1 / 4 : ℝ) := by
    rw [hoisted_gram_quadratic_eq X y β hσpos, hyy, hXty, hXtX]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, β, z, σ]
    norm_num
  have hsc_val :
      ∑ i : Fin 3, -(1 / 2 : ℝ) * (y i / σ - (X.mulVec z) i) ^ 2 = -(1 / 4 : ℝ) := by
    rw [← scale_cancellation_loglik_eq X y z hσpos]
    exact hgram_val
  have r_gram := hoisted_gram_quadratic_sound baseG X y (fun _ => σ)
    (Filter.Eventually.of_forall fun _ => by norm_num [σ]) (fun _ => 0)
  have r_sc := scale_cancellation_sound μΘ μσ hσ_ae X y (fun _ => 0) measurable_const
  have hc_g := hoisted_gram_quadratic_cert baseG X y (fun _ => σ)
    (Filter.Eventually.of_forall fun _ => hσpos) (fun _ => 0)
  have hν_g : μ_gram_hoisted = μ_gram_orig := hc_g.withDensity_eq.symm
  exact ⟨⟨hyy, hXty, hXtX⟩, ⟨hgram_val, hsc_val⟩,
    ⟨r_gram.sound, hν_g, soundRewrite_totalMass_eq r_gram,
      soundRewrite_logEvidence_ennreal_eq r_gram⟩,
    ⟨r_sc.sound, soundRewrite_totalMass_eq r_sc,
      soundRewrite_logEvidence_ennreal_eq r_sc⟩⟩

end NumenomicsPPL

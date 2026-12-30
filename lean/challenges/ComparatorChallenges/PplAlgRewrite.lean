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
Statement-only comparator challenge for `NumenomicsPPL.AlgRewrite`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace NumenomicsPPL

universe u

/-! ## Section 1: Proof-Carrying Equational Rewrite Certificates for EqSat (`egg`/`egglog`) -/

def expTiltMeasure {X : Type*} [MeasurableSpace X]
    (base : Measure X) (logp : X → ℝ) : Measure X :=
  base.withDensity fun x => ENNReal.ofReal (Real.exp (logp x))

structure AlgStep {X : Type*} [MeasurableSpace X]
    (base : Measure X) (f g : X → ℝ) where
  ae_eq : f =ᵐ[base] g

namespace AlgStep

theorem ofEq {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : ∀ x, f x = g x) : AlgStep base f g := by
  sorry

theorem ofAeEq {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : f =ᵐ[base] g) : AlgStep base f g := by
  sorry

end AlgStep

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

def ofEq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : ∀ x, f x = g x) : AlgCert base f g :=
  AlgCert.step (AlgStep.ofEq h)

def ofAeEq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (h : f =ᵐ[base] g) : AlgCert base f g :=
  AlgCert.step (AlgStep.ofAeEq h)

theorem ae_eq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) : f =ᵐ[base] g := by
  sorry

theorem withDensity_eq {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    expTiltMeasure base f = expTiltMeasure base g := by
  sorry

theorem toSoundRewrite {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    SoundRewrite (expTiltMeasure base f) (expTiltMeasure base g) Kernel.id := by
  sorry

theorem preserves_totalMass {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (c : AlgCert base f g) :
    (expTiltMeasure base g) Set.univ = (expTiltMeasure base f) Set.univ := by
  sorry

theorem preserves_logEvidence_ennreal {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (c : AlgCert base f g) :
    ENNReal.log ((expTiltMeasure base g) Set.univ) =
      ENNReal.log ((expTiltMeasure base f) Set.univ) := by
  sorry

theorem preserves_logEvidence_real {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (c : AlgCert base f g) :
    Real.log ((expTiltMeasure base g) Set.univ).toReal =
      Real.log ((expTiltMeasure base f) Set.univ).toReal := by
  sorry

def prependPipeline {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {base : Measure X} {f g : X → ℝ} {ν : Measure Y}
    (c : AlgCert base f g)
    (p : SoundRewritePipeline (expTiltMeasure base g) ν) :
    SoundRewritePipeline (expTiltMeasure base f) ν :=
  SoundRewritePipeline.cons c.toSoundRewrite p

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

def appendPipeline {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {base : Measure Y} {f g : Y → ℝ}
    (p : SoundRewritePipeline μ (expTiltMeasure base f))
    (c : AlgCert base f g) :
    SoundRewritePipeline μ (expTiltMeasure base g) :=
  SoundRewritePipeline.snoc p c.toSoundRewrite

theorem prependPipeline_preserves_evidence {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {base : Measure X} {f g : X → ℝ} {ν : Measure Y}
    (c : AlgCert base f g)
    (p : SoundRewritePipeline (expTiltMeasure base g) ν) :
    ν Set.univ = (expTiltMeasure base f) Set.univ ∧
      ENNReal.log (ν Set.univ) = ENNReal.log ((expTiltMeasure base f) Set.univ) := by
  sorry

theorem appendPipeline_preserves_evidence {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {base : Measure Y} {f g : Y → ℝ}
    (p : SoundRewritePipeline μ (expTiltMeasure base f))
    (c : AlgCert base f g) :
    (expTiltMeasure base g) Set.univ = μ Set.univ ∧
      ENNReal.log ((expTiltMeasure base g) Set.univ) = ENNReal.log (μ Set.univ) := by
  sorry

theorem densitySpec_toSoundRewrite {X : Type u} [MeasurableSpace X]
    (base : Measure X) (before after : List (LogFactor X)) {f g : LogFactor X}
    (c : AlgCert base f.fn g.fn) :
    SoundRewrite (DensitySpec.mk base (before ++ f :: after)).denote
      (DensitySpec.mk base (before ++ g :: after)).denote Kernel.id := by
  sorry

end AlgCert

structure AlgShiftCert {X : Type*} [MeasurableSpace X]
    (base : Measure X) (f g : X → ℝ) (c : ℝ) where
  ae_shift : f =ᵐ[base] fun x => g x + c

namespace AlgShiftCert

theorem ofAlgCert {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (cert : AlgCert base f g) : AlgShiftCert base f g 0 := by
  sorry

theorem trans {X : Type*} [MeasurableSpace X] {base : Measure X} {f g h : X → ℝ} {c₁ c₂ : ℝ}
    (s₁ : AlgShiftCert base f g c₁) (s₂ : AlgShiftCert base g h c₂) :
    AlgShiftCert base f h (c₁ + c₂) := by
  sorry

theorem addCongr {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f₁ g₁ f₂ g₂ : X → ℝ} {c₁ c₂ : ℝ}
    (s₁ : AlgShiftCert base f₁ g₁ c₁) (s₂ : AlgShiftCert base f₂ g₂ c₂) :
    AlgShiftCert base (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) (c₁ + c₂) := by
  sorry

theorem symm {X : Type*} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ} {c : ℝ}
    (s : AlgShiftCert base f g c) : AlgShiftCert base g f (-c) := by
  sorry

def toAlgCert {X : Type u} [MeasurableSpace X] {base : Measure X} {f g : X → ℝ}
    (s : AlgShiftCert base f g 0) : AlgCert base f g :=
  AlgCert.ofAeEq (by filter_upwards [s.ae_shift] with x hx; simpa using hx)

theorem withDensity_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    expTiltMeasure base f =
      ENNReal.ofReal (Real.exp c) • expTiltMeasure base g := by
  sorry

theorem totalMass_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    (expTiltMeasure base f) Set.univ =
      ENNReal.ofReal (Real.exp c) * (expTiltMeasure base g) Set.univ := by
  sorry

theorem logEvidence_ennreal_eq {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} {c : ℝ} (s : AlgShiftCert base f g c) :
    ENNReal.log ((expTiltMeasure base f) Set.univ) =
      (c : EReal) + ENNReal.log ((expTiltMeasure base g) Set.univ) := by
  sorry

theorem zero_shift_exact {X : Type u} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ} (s : AlgShiftCert base f g 0) :
    expTiltMeasure base f = expTiltMeasure base g ∧
      (expTiltMeasure base f) Set.univ = (expTiltMeasure base g) Set.univ ∧
      ENNReal.log ((expTiltMeasure base f) Set.univ) =
        ENNReal.log ((expTiltMeasure base g) Set.univ) := by
  sorry

end AlgShiftCert

/-! ## Section 2: Distributive Quadratic-Sum SICM Rewrite (Algebraic Core of `gdsem`) -/

def sicmGroupPrec {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ) (k : Fin G) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = k), w i

def sicmGroupLinear {N G : ℕ} (g : Fin N → Fin G) (w y a : Fin N → ℝ) (k : Fin G) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = k), w i * (y i - a i)

def sicmResidualQuad {N : ℕ} (w y a : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - a i) ^ 2

def sicmGroupLogQuad {N G : ℕ} (g : Fin N → Fin G) (w y a : Fin N → ℝ) (k : Fin G) : LogQuad :=
  ⟨sicmGroupPrec g w k, sicmGroupLinear g w y a k, 0⟩

theorem sicmGroupPrec_nonneg {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : Fin G) :
    0 ≤ sicmGroupPrec g w k := by
  sorry

theorem sicmGroupPrec_pos {N G : ℕ} (g : Fin N → Fin G) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (k : Fin G) (hne : ∃ i, g i = k) :
    0 < sicmGroupPrec g w k := by
  sorry

theorem sicm_weighted_quadratic_group_eq {N G : ℕ}
    (g : Fin N → Fin G) (w y a : Fin N → ℝ) (b : Fin G → ℝ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 =
      sicmResidualQuad w y a +
        ∑ k : Fin G,
          (-(1 / 2 : ℝ) * sicmGroupPrec g w k * (b k) ^ 2 +
            sicmGroupLinear g w y a k * b k) := by
  sorry

theorem sicm_weighted_quadratic_group_logQuad_eq {N G : ℕ}
    (g : Fin N → Fin G) (w y a : Fin N → ℝ) (b : Fin G → ℝ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * w i * (y i - (a i + b (g i))) ^ 2 =
      sicmResidualQuad w y a +
        ∑ k : Fin G, (sicmGroupLogQuad g w y a k).eval (b k) := by
  sorry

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
      Kernel.id := by
  sorry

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
  sorry

/-! ## Section 3: Hoisted Gram Sufficient Statistics & Scale-Cancellation Rewrite -/

theorem gram_residual_sq_sum_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (β : Fin P → ℝ) :
    ∑ i : Fin N, (y i - (X.mulVec β) i) ^ 2 =
      dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) β +
        dotProduct β ((Xᵀ * X).mulVec β) := by
  sorry

theorem hoisted_gram_quadratic_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (β : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec β) i) / σ) ^ 2 =
      (-1 / (2 * σ ^ 2)) *
        (dotProduct y y - 2 * dotProduct (Xᵀ.mulVec y) β +
          dotProduct β ((Xᵀ * X).mulVec β)) := by
  sorry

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
      Kernel.id := by
  sorry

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
  sorry

theorem scale_cancellation_sq_eq (y η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((y - σ * η) / σ) ^ 2 = (y / σ - η) ^ 2 := by
  sorry

theorem scale_cancellation_loglik_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (z : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec (σ • z)) i) / σ) ^ 2 =
      ∑ i : Fin N, -(1 / 2 : ℝ) * (y i / σ - (X.mulVec z) i) ^ 2 := by
  sorry

theorem scale_cancellation_gram_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ) (z : Fin P → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin N, -(1 / 2 : ℝ) * ((y i - (X.mulVec (σ • z)) i) / σ) ^ 2 =
      -(1 / 2 : ℝ) *
        (dotProduct y y / σ ^ 2 - 2 * (dotProduct (Xᵀ.mulVec y) z / σ) +
          dotProduct z ((Xᵀ * X).mulVec z)) := by
  sorry

def scaleReparamMap (Θ : Type*) (P : ℕ) :
    Θ × ℝ × (Fin P → ℝ) → Θ × ℝ × (Fin P → ℝ) :=
  fun p => (p.1, p.2.1, p.2.1 • p.2.2)

lemma measurable_scaleReparamMap (Θ : Type*) [MeasurableSpace Θ] (P : ℕ) :
    Measurable (scaleReparamMap Θ P) := by
  sorry

theorem scale_reparam_pushforward {Θ : Type*} [MeasurableSpace Θ] {P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (logp : Θ × ℝ × (Fin P → ℝ) → ℝ) (hlogp : Measurable logp) :
    let base : Measure (Θ × ℝ × (Fin P → ℝ)) :=
      μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))
    (expTiltMeasure base fun p =>
        logp (scaleReparamMap Θ P p) + (P : ℝ) * Real.log p.2.1).map (scaleReparamMap Θ P) =
      expTiltMeasure base logp := by
  sorry

theorem scale_reparam_sound {Θ : Type*} [MeasurableSpace Θ] {P : ℕ}
    (μΘ : Measure Θ) [SFinite μΘ]
    (μσ : Measure ℝ) [SFinite μσ] (hσ : ∀ᵐ σ ∂μσ, 0 < σ)
    (logp : Θ × ℝ × (Fin P → ℝ) → ℝ) (hlogp : Measurable logp) :
    SoundRewrite
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ)))) logp)
      (expTiltMeasure (μΘ.prod (μσ.prod (volume : Measure (Fin P → ℝ))))
        fun p => logp (scaleReparamMap Θ P p) + (P : ℝ) * Real.log p.2.1)
      (Kernel.deterministic (scaleReparamMap Θ P) (measurable_scaleReparamMap Θ P)) := by
  sorry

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
  sorry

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
  sorry

/-! ## Section 4: Concrete Non-Vacuity Witnesses -/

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
  sorry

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
  sorry

end NumenomicsPPL

import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Sound rewrites for Numenomics PPL v2

A `SoundRewrite X Y μ` packages a target measure `ν` on `Y` together with a Markov kernel
`K : Kernel Y X` whose pushforward (`ν.bind K`) equals the original measure `μ` on `X`.

* `SoundRewrite.refl` — identity rewrite via `Kernel.id`.
* `SoundRewrite.comp` — sequential composition via `Kernel.comp` and associativity of `Measure.bind`.
* `SoundRewrite.preserves_univ` — total mass (normalizing constant / model evidence) preservation.
* `SoundRewrite.ofDeterministic` — pushforward rewrite for a measurable map `f : Y → X`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-- A sound measure rewrite from `μ` on `X` to `ν` on `Y`, witnessed by a Markov kernel
`K : Kernel Y X` such that `ν.bind K = μ`. -/
structure SoundRewrite (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) where
  /-- Rewritten measure on `Y`. -/
  ν : Measure Y
  /-- Markov kernel transporting `Y` back to `X`. -/
  K : Kernel Y X
  /-- `K` is a Markov kernel (`K y Set.univ = 1` for all `y`). -/
  markov : IsMarkovKernel K
  /-- Pushing `ν` through `K` recovers `μ`. -/
  sound : ν.bind K = μ

namespace SoundRewrite

/-- Identity rewrite via the identity Markov kernel `Kernel.id`. -/
def refl {X : Type*} [MeasurableSpace X] (μ : Measure X) : SoundRewrite X X μ where
  ν := μ
  K := Kernel.id
  markov := inferInstance
  sound := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [Kernel.id_apply, Measure.dirac_apply' _ hs, lintegral_indicator_one hs]

/-- Sequential composition of sound rewrites: rewriting `μ` on `X` to `r₁.ν` on `Y`,
then rewriting `r₁.ν` on `Y` to `r₂.ν` on `Z`, yields a sound rewrite from `μ` to `r₂.ν`
witnessed by `r₁.K ∘ₖ r₂.K`. -/
def comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} (r₁ : SoundRewrite X Y μ) (r₂ : SoundRewrite Y Z r₁.ν) :
    SoundRewrite X Z μ where
  ν := r₂.ν
  K := r₁.K ∘ₖ r₂.K
  markov := by
    have := r₁.markov
    have := r₂.markov
    infer_instance
  sound := by
    have hcomp : r₂.ν.bind (r₁.K ∘ₖ r₂.K) = (r₂.ν.bind r₂.K).bind r₁.K := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (r₁.K.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [Kernel.comp_apply' _ _ _ hs]
    rw [hcomp, r₂.sound, r₁.sound]

/-- Every sound rewrite preserves total mass (normalizing constant / model evidence). -/
theorem preserves_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (r : SoundRewrite X Y μ) :
    r.ν Set.univ = μ Set.univ := by
  have := r.markov
  calc
    r.ν Set.univ = (r.ν.bind r.K) Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
      simp [IsProbabilityMeasure.measure_univ]
    _ = μ Set.univ := by rw [r.sound]

/-- Pushforward rewrite for a measurable map `f : Y → X` satisfying `ν.map f = μ`. -/
def ofDeterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (f : Y → X) (hf : Measurable f)
    (hmap : ν.map f = μ) : SoundRewrite X Y μ where
  ν := ν
  K := Kernel.deterministic f hf
  markov := inferInstance
  sound := by
    rw [← hmap]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hf hs]
    simp [Kernel.deterministic_apply hf, Measure.dirac_apply' _ hs,
      ← lintegral_indicator_one (hf hs)]
    refine lintegral_congr fun y => ?_
    by_cases hy : f y ∈ s <;> simp [hy]

end SoundRewrite

end NumenomicsPPL

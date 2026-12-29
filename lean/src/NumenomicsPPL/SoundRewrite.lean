import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Sound rewrites for Numenomics PPL

A `SoundRewrite μ ν K` certifies that pushing the explicitly exposed target measure `ν` on `Y`
through the explicitly exposed Markov kernel `K : Kernel Y X` recovers the original measure `μ`
on `X` (`ν.bind K = μ`).

Exposing `ν` and `K` directly in the type makes the target measure and reconstruction kernel
explicit (rather than existentially hidden), though plain `SoundRewrite μ ν K` by itself still
admits constant kernels `Kernel.const Y ρ` whenever `ρ` is a probability measure with
`ν Set.univ • ρ = μ` (see `const_kernel_soundRewrite_iff`).

For elimination passes (`Θ × Z → Θ`), `FiberwiseSoundRewrite μ ν K` additionally requires
`IsFiberwiseKernel K` (`K θ (S ×ˢ Set.univ) = S.indicator 1 θ`, equivalently
`(K θ).map Prod.fst = Measure.dirac θ`), which yields the exact pushforward-marginal identity
`μ.map Prod.fst = ν` and **excludes every constant kernel** `Kernel.const Θ ρ` on any space `Θ`
admitting a measurable set separating two points.

* `SoundRewrite.refl` — identity rewrite via `Kernel.id`.
* `SoundRewrite.comp` — sequential composition via `Kernel.comp` and associativity of `Measure.bind`.
* `SoundRewrite.preserves_univ` — total mass (normalizing constant / model evidence) preservation.
* `SoundRewrite.ofDeterministic` — pushforward rewrite for a measurable map `f : Y → X`.
* `IsFiberwiseKernel` / `FiberwiseSoundRewrite` / `SoundRewrite.fst_eq_target` — fiberwise
  reconstruction and exact pushforward-marginal identity `μ.map Prod.fst = ν`.
* `const_kernel_not_fiberwise` / `const_kernel_not_fiberwiseSoundRewrite` /
  `const_kernel_soundRewrite_iff` / `const_kernel_fails_on_real` — negative-control theorems
  showing constant kernels fail the strengthened specification.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-- A certified sound measure rewrite from `μ` on `X` to the explicitly exposed target measure `ν`
on `Y`, witnessed by the explicitly exposed Markov kernel `K : Kernel Y X` such that
`ν.bind K = μ`.

Exposing `ν` and `K` makes the rewritten measure and reconstruction kernel visible in the type
(plain `SoundRewrite` itself still permits constant kernels per `const_kernel_soundRewrite_iff`;
elimination passes use `FiberwiseSoundRewrite`, which requires `IsFiberwiseKernel K` and excludes
all constant-kernel inhabitants). -/
structure SoundRewrite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (K : Kernel Y X) : Prop where
  /-- `K` is a Markov kernel (`K y Set.univ = 1` for all `y`). -/
  markov : IsMarkovKernel K
  /-- Pushing `ν` through `K` recovers `μ`. -/
  sound : ν.bind K = μ

/-- A Markov kernel `K : Kernel Θ (Θ × Z)` is fiberwise over `Θ` when for every `θ` and every
measurable base set `S ⊆ Θ`, `K θ (S ×ˢ Set.univ) = S.indicator 1 θ`.
Equivalently (`isFiberwiseKernel_iff_map_fst`), `(K θ).map Prod.fst = Measure.dirac θ`. -/
def IsFiberwiseKernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : Kernel Θ (Θ × Z)) : Prop :=
  ∀ (θ : Θ) (S : Set Θ), MeasurableSet S →
    K θ (S ×ˢ Set.univ) = S.indicator 1 θ

/-- A certified fiberwise sound rewrite eliminating `Z` from `μ` on `Θ × Z` to the exact marginal
`ν` on `Θ` via the explicitly exposed fiberwise Markov kernel `K : Kernel Θ (Θ × Z)`.
Bundles `SoundRewrite μ ν K` together with `IsFiberwiseKernel K`, implying the exact
pushforward-marginal identity `μ.map Prod.fst = ν` and excluding every constant kernel on any
space `Θ` with a measurable separating set. -/
structure FiberwiseSoundRewrite {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (μ : Measure (Θ × Z)) (ν : Measure Θ) (K : Kernel Θ (Θ × Z)) : Prop extends
    SoundRewrite μ ν K where
  /-- `K θ` is concentrated on the fiber `{θ} × Z`. -/
  fiberwise : IsFiberwiseKernel K

namespace SoundRewrite

/-- Identity rewrite via the identity Markov kernel `Kernel.id`. -/
theorem refl {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    SoundRewrite μ μ Kernel.id where
  markov := inferInstance
  sound := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [Kernel.id_apply, Measure.dirac_apply' _ hs, lintegral_indicator_one hs]

/-- Sequential composition of sound rewrites: rewriting `μ` on `X` to `ν` on `Y` via `K₁`,
then rewriting `ν` on `Y` to `ξ` on `Z` via `K₂`, yields a sound rewrite from `μ` to `ξ`
witnessed by `K₁ ∘ₖ K₂`. -/
theorem comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {K₁ : Kernel Y X} {K₂ : Kernel Z Y}
    (r₁ : SoundRewrite μ ν K₁) (r₂ : SoundRewrite ν ξ K₂) :
    SoundRewrite μ ξ (K₁ ∘ₖ K₂) where
  markov := by
    have := r₁.markov
    have := r₂.markov
    infer_instance
  sound := by
    have hcomp : ξ.bind (K₁ ∘ₖ K₂) = (ξ.bind K₂).bind K₁ := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (K₁.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [Kernel.comp_apply' _ _ _ hs]
    rw [hcomp, r₂.sound, r₁.sound]

/-- Every sound rewrite preserves total mass (normalizing constant / model evidence). -/
theorem preserves_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : Kernel Y X}
    (r : SoundRewrite μ ν K) :
    ν Set.univ = μ Set.univ := by
  have := r.markov
  calc
    ν Set.univ = (ν.bind K) Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
      simp [IsProbabilityMeasure.measure_univ]
    _ = μ Set.univ := by rw [r.sound]

/-- Pushforward rewrite for a measurable map `f : Y → X` satisfying `ν.map f = μ`. -/
theorem ofDeterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (f : Y → X) (hf : Measurable f)
    (hmap : ν.map f = μ) : SoundRewrite μ ν (Kernel.deterministic f hf) where
  markov := inferInstance
  sound := by
    rw [← hmap]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hf hs]
    simp [Kernel.deterministic_apply hf, Measure.dirac_apply' _ hs,
      ← lintegral_indicator_one (hf hs)]
    refine lintegral_congr fun y => ?_
    by_cases hy : f y ∈ s <;> simp [hy]

/-- A reconstruction which keeps its input coordinates has the true marginal as target:
for any `SoundRewrite μ ν K` with `IsFiberwiseKernel K`, `μ.map Prod.fst = ν`. -/
theorem fst_eq_target {Θ U : Type*} [MeasurableSpace Θ] [MeasurableSpace U]
    {μ : Measure (Θ × U)} {ν : Measure Θ} {K : Kernel Θ (Θ × U)}
    (r : SoundRewrite μ ν K) (hr : IsFiberwiseKernel K) :
    μ.map Prod.fst = ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  conv_lhs => rw [← r.sound]
  rw [Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
  have he : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set U) := by ext; simp
  rw [he]
  simp_rw [fun θ => hr θ s hs]
  exact lintegral_indicator_one hs

end SoundRewrite

namespace FiberwiseSoundRewrite

/-- Every `FiberwiseSoundRewrite` preserves total mass (normalizing constant / model evidence). -/
theorem preserves_univ {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {μ : Measure (Θ × Z)} {ν : Measure Θ} {K : Kernel Θ (Θ × Z)}
    (r : FiberwiseSoundRewrite μ ν K) :
    ν Set.univ = μ Set.univ :=
  r.toSoundRewrite.preserves_univ

/-- Every `FiberwiseSoundRewrite` has the exact pushforward marginal `μ.map Prod.fst = ν`. -/
theorem marginal_eq {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {μ : Measure (Θ × Z)} {ν : Measure Θ} {K : Kernel Θ (Θ × Z)}
    (r : FiberwiseSoundRewrite μ ν K) :
    μ.map Prod.fst = ν :=
  r.toSoundRewrite.fst_eq_target r.fiberwise

end FiberwiseSoundRewrite

/-- Characterization of `IsFiberwiseKernel`: `K` is fiberwise over `Θ` iff for every `θ`,
pushing `K θ` forward along `Prod.fst` recovers `Measure.dirac θ`. -/
theorem isFiberwiseKernel_iff_map_fst {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : Kernel Θ (Θ × Z)) :
    IsFiberwiseKernel K ↔ ∀ θ, (K θ).map Prod.fst = Measure.dirac θ := by
  constructor
  · intro h θ
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Measure.dirac_apply' _ hS]
    have he : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set Z) := by ext; simp
    rw [he]
    exact h θ S hS
  · intro h θ S hS
    have happly := congrArg (fun m : Measure Θ => m S) (h θ)
    rw [Measure.map_apply measurable_fst hS, Measure.dirac_apply' _ hS] at happly
    have he : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set Z) := by ext; simp
    rwa [he] at happly

/-- Any product kernel `Kernel.id ×ₖ κ` with a Markov conditional kernel `κ : Kernel Θ Z`
is fiberwise over `Θ`. -/
theorem isFiberwiseKernel_id_prod {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (κ : Kernel Θ Z) [IsMarkovKernel κ] :
    IsFiberwiseKernel (Kernel.id ×ₖ κ) := by
  intro θ S hS
  rw [Kernel.id_prod_apply' κ θ (hS.prod MeasurableSet.univ)]
  by_cases h : θ ∈ S <;> simp [h, Set.preimage, Set.indicator]

/-! ## Negative-Control Theorems: Constant Kernels and Wrong Targets Fail -/

/-- Exact characterization of when a constant kernel `Kernel.const Y ρ` satisfies
`SoundRewrite μ ν (Kernel.const Y ρ)` on nonempty `Y`: `ρ` must be a probability measure and
`(ν Set.univ) • ρ = μ`, so `ν` carries zero positional information beyond its total mass. -/
theorem const_kernel_soundRewrite_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] (μ : Measure X) (ν : Measure Y) (ρ : Measure X) :
    SoundRewrite μ ν (Kernel.const Y ρ) ↔
      (IsProbabilityMeasure ρ ∧ (ν Set.univ) • ρ = μ) := by
  have hbind : ν.bind (Kernel.const Y ρ) = (ν Set.univ) • ρ := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), smul_apply, smul_eq_mul]
    simp [Kernel.const_apply, mul_comm]
  constructor
  · intro h
    have := h.markov
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hprob : IsProbabilityMeasure ρ :=
      ⟨by simpa using (IsProbabilityMeasure.measure_univ (μ := Kernel.const Y ρ y₀))⟩
    exact ⟨hprob, hbind.symm.trans h.sound⟩
  · rintro ⟨hprob, heq⟩
    exact ⟨⟨fun _ => by simpa using hprob⟩, hbind.trans heq⟩

/-- No constant kernel `Kernel.const Θ ρ` can be fiberwise over any measurable space `Θ`
admitting a measurable set `S` separating two points `θ₁ ∈ S` and `θ₂ ∉ S`. -/
theorem const_kernel_not_fiberwise {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (ρ : Measure (Θ × Z)) {S : Set Θ} (hS : MeasurableSet S)
    {θ₁ θ₂ : Θ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∉ S) :
    ¬ IsFiberwiseKernel (Kernel.const Θ ρ) := by
  intro hfib
  have h1 := hfib θ₁ S hS
  have h2 := hfib θ₂ S hS
  simp only [Kernel.const_apply, Set.indicator_of_mem h₁, Set.indicator_of_notMem h₂,
    Pi.one_apply] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

/-- No constant kernel `Kernel.const Θ ρ` can inhabit `FiberwiseSoundRewrite μ ν (Kernel.const Θ ρ)`
on any measurable space `Θ` with a measurable separating set. -/
theorem const_kernel_not_fiberwiseSoundRewrite {Θ Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z]
    (μ : Measure (Θ × Z)) (ν : Measure Θ) (ρ : Measure (Θ × Z))
    {S : Set Θ} (hS : MeasurableSet S) {θ₁ θ₂ : Θ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∉ S) :
    ¬ FiberwiseSoundRewrite μ ν (Kernel.const Θ ρ) := fun h =>
  const_kernel_not_fiberwise ρ hS h₁ h₂ h.fiberwise

/-- No kernel `K` (constant or non-constant) can inhabit `FiberwiseSoundRewrite μ ν K` when the
exposed target measure `ν` disagrees with the true marginal `μ.map Prod.fst`. -/
theorem wrong_target_not_fiberwiseSoundRewrite {Θ Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z]
    (μ : Measure (Θ × Z)) (ν : Measure Θ) (K : Kernel Θ (Θ × Z))
    (hne : μ.map Prod.fst ≠ ν) :
    ¬ FiberwiseSoundRewrite μ ν K := fun h =>
  hne h.marginal_eq

/-- Concrete negative-control witness on `Θ = ℝ`, `Z = ℝ`:
1. No constant kernel `Kernel.const ℝ ρ` satisfies `FiberwiseSoundRewrite μ ν (Kernel.const ℝ ρ)`
   for ANY `μ`, `ν`, `ρ`.
2. Even for a unit-mass bogus target `ν = Measure.dirac 1` and `μ = Measure.dirac (0, 0)` (which
   formerly satisfied the existential `SoundRewrite` via a constant kernel), NO kernel `K` can
   satisfy `FiberwiseSoundRewrite μ ν K`. -/
theorem const_kernel_fails_on_real :
    (∀ (μ : Measure (ℝ × ℝ)) (ν : Measure ℝ) (ρ : Measure (ℝ × ℝ)),
        ¬ FiberwiseSoundRewrite μ ν (Kernel.const ℝ ρ)) ∧
      (∀ (K : Kernel ℝ (ℝ × ℝ)),
        ¬ FiberwiseSoundRewrite (Measure.dirac ((0 : ℝ), (0 : ℝ))) (Measure.dirac (1 : ℝ)) K) := by
  refine ⟨fun μ ν ρ => ?_, fun K => ?_⟩
  · exact const_kernel_not_fiberwiseSoundRewrite μ ν ρ measurableSet_Ioi
      (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show (0 : ℝ) ∉ Set.Ioi (0 : ℝ) by norm_num)
  · refine wrong_target_not_fiberwiseSoundRewrite _ _ K ?_
    intro hmap
    have h0 : ((Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.fst) (Set.Ioi (0 : ℝ)) = 0 := by
      rw [Measure.map_apply measurable_fst measurableSet_Ioi,
        Measure.dirac_apply' _ (measurable_fst measurableSet_Ioi)]
      simp
    have h1 : (Measure.dirac (1 : ℝ)) (Set.Ioi (0 : ℝ)) = 1 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      simp
    rw [hmap] at h0
    exact one_ne_zero (h1.symm.trans h0)

end NumenomicsPPL

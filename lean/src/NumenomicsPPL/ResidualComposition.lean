import NumenomicsPPL.PassCerts

/-!
# Sequential elimination

Keep the original coordinates in disjoint product slots. The intermediate
measure includes every retained factor (in particular any change-of-variables
density). The second certificate must start from exactly that measure.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumenomicsPPL

variable {Θ U V : Type*} [MeasurableSpace Θ] [MeasurableSpace U] [MeasurableSpace V]

/-- Eliminate V, then U. Draw U first and use that very draw when restoring V.
The composed kernel fixes Θ pointwise in law, even off the outer support. -/
theorem residualComposition_sound {μ : Measure ((Θ × U) × V)}
    {ν₁ : Measure (Θ × U)} {K₁ : Kernel (Θ × U) ((Θ × U) × V)}
    {ν₂ : Measure Θ} {K₂ : Kernel Θ (Θ × U)}
    (first : SoundRewrite μ ν₁ K₁)
    (second : SoundRewrite ν₁ ν₂ K₂)
    (h₁ : IsFiberwiseKernel K₁) (h₂ : IsFiberwiseKernel K₂) :
    μ.map (fun x => x.1.1) = ν₂ ∧
    ν₂.bind (K₁ ∘ₖ K₂) = μ ∧
    ∀ θ, ((K₁ ∘ₖ K₂) θ).map (fun x => x.1.1) = Measure.dirac θ := by
  refine ⟨?_, (first.comp second).sound, ?_⟩
  · rw [← second.fst_eq_target h₂, ← first.fst_eq_target h₁,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · intro θ
    ext s hs
    have hm : Measurable (fun x : (Θ × U) × V => x.1.1) := measurable_fst.fst
    rw [Measure.map_apply hm hs,
      Kernel.comp_apply' _ _ _ (hm hs)]
    have he : (fun x : (Θ × U) × V => x.1.1) ⁻¹' s =
        (s ×ˢ (Set.univ : Set U)) ×ˢ (Set.univ : Set V) := by ext; simp
    rw [he]
    simp_rw [fun x => h₁ x _ (hs.prod MeasurableSet.univ)]
    rw [lintegral_indicator_one (hs.prod MeasurableSet.univ), h₂ θ s hs,
      Measure.dirac_apply' _ hs]

end NumenomicsPPL

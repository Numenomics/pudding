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

/-- A reconstruction which keeps its input coordinates has the true marginal as target. -/
theorem SoundRewrite.fst_eq_target {μ : Measure (Θ × U)}
    (r : SoundRewrite (Θ × U) Θ μ) (hr : IsFiberwiseKernel r.K) :
    μ.map Prod.fst = r.ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  conv_lhs => rw [← r.sound]
  rw [Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
  have he : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set U) := by ext; simp
  rw [he]
  simp_rw [fun θ => hr θ s hs]
  exact lintegral_indicator_one hs

/-- Eliminate V, then U. Draw U first and use that very draw when restoring V.
The composed kernel fixes Θ pointwise in law, even off the outer support. -/
theorem residualComposition_sound {μ : Measure ((Θ × U) × V)}
    (first : SoundRewrite ((Θ × U) × V) (Θ × U) μ)
    (second : SoundRewrite (Θ × U) Θ first.ν)
    (h₁ : IsFiberwiseKernel first.K) (h₂ : IsFiberwiseKernel second.K) :
    μ.map (fun x => x.1.1) = second.ν ∧
    second.ν.bind (first.K ∘ₖ second.K) = μ ∧
    ∀ θ, ((first.K ∘ₖ second.K) θ).map (fun x => x.1.1) = Measure.dirac θ := by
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

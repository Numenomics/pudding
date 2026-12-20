import Cascade.Specs.Milestone5Spec

/-!
Statement-only comparator challenge for `Cascade.Kernels.WalnutsNutsBridge`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because `Cascade.Specs.Milestone5Spec` is not yet a Lean `module` file.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.WalnutsNutsBridge

open Cascade

theorem walnutsPartialInvolutionBijection : Cascade.walnutsPartialInvolutionBijection := by
  sorry

theorem partialOrbitStochastic : Cascade.partialOrbitStochastic := by
  sorry

theorem partialNutsOrbitInvariant : Cascade.partialNutsOrbitInvariant := by
  sorry

theorem walnutsNutsCombinedInvariant : Cascade.walnutsNutsCombinedInvariant := by
  sorry

theorem rustOrderWalnutsNuts_arbitrary_depth {α : Type*}
    (diamOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (turnOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (leafOk : α → Prop) :
    let valid : ∀ d : ℕ, (Fin (2 ^ d) → α) → Prop :=
      Nat.rec (fun f => leafOk (f 0)) fun d prev f =>
        let fL : Fin (2 ^ d) → α := fun k => f ⟨k.1, by omega⟩
        let fR : Fin (2 ^ d) → α := fun k => f ⟨2 ^ d + k.1, by omega⟩
        prev fL ∧ prev fR ∧ diamOk d fL fR ∧ turnOk d fL fR
    ∀ (D : ℕ) (totL totR : Fin (2 ^ D) → α) (weight : α → ℝ),
      valid D totL → valid D totR →
      diamOk D totL totR → ¬ turnOk D totL totR →
      let orb : Fin (2 ^ (D + 1)) → Option α := fun k =>
        if hk : k.1 < 2 ^ D then some (totL ⟨k.1, hk⟩) else some (totR ⟨k.1 - 2 ^ D, by omega⟩)
      let sumL : ℝ := ∑ k : Fin (2 ^ D), weight (totL k)
      let sumR : ℝ := ∑ k : Fin (2 ^ D), weight (totR k)
      ((∀ (i j : Fin (2 ^ (D + 1))), i.1 < 2 ^ D → ¬ j.1 < 2 ^ D →
          partialNutsDoublingKernel valid diamOk (D + 1) orb weight i j =
            min 1 (sumR / sumL) * (weight (totR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)) ∧
       (∀ (i j : Fin (2 ^ (D + 1))) (_ : ¬ i.1 < 2 ^ D) (hj : j.1 < 2 ^ D),
          partialNutsDoublingKernel valid diamOk (D + 1) orb weight i j =
            min 1 (sumL / sumR) * (weight (totL ⟨j.1, hj⟩) / sumL))) ∧
      (∀ (orb2 : Fin (2 ^ (D + 2)) → Option α),
        ((∀ k : Fin (2 ^ (D + 1)),
            orb2 ⟨k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = orb k) ∨
         (∀ k : Fin (2 ^ (D + 1)),
            orb2 ⟨2 ^ (D + 1) + k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = orb k)) →
        (∀ (i j : Fin (2 ^ (D + 2))), i.1 < 2 ^ (D + 1) → ¬ j.1 < 2 ^ (D + 1) →
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j = 0) ∧
        (∀ (i j : Fin (2 ^ (D + 2))), ¬ i.1 < 2 ^ (D + 1) → j.1 < 2 ^ (D + 1) →
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j = 0) ∧
        (∀ (i j : Fin (2 ^ (D + 2))) (hi : i.1 < 2 ^ (D + 1)) (hj : j.1 < 2 ^ (D + 1)),
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j =
            partialNutsDoublingKernel valid diamOk (D + 1)
              (fun k => orb2 ⟨k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)
              weight ⟨i.1, hi⟩ ⟨j.1, hj⟩) ∧
        (∀ (i j : Fin (2 ^ (D + 2))) (hi : ¬ i.1 < 2 ^ (D + 1)) (hj : ¬ j.1 < 2 ^ (D + 1)),
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j =
            partialNutsDoublingKernel valid diamOk (D + 1)
              (fun k => orb2 ⟨2 ^ (D + 1) + k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)
              weight ⟨i.1 - 2 ^ (D + 1), by have := i.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩
              ⟨j.1 - 2 ^ (D + 1), by have := j.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)) := by
  sorry

theorem rustOrderWalnutsNuts_selects_on_merged_turn {α : Type*}
    (diamOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (turnOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (leafOk : α → Prop) :
    let valid : ∀ d : ℕ, (Fin (2 ^ d) → α) → Prop :=
      Nat.rec (fun f => leafOk (f 0)) fun d prev f =>
        let fL : Fin (2 ^ d) → α := fun k => f ⟨k.1, by omega⟩
        let fR : Fin (2 ^ d) → α := fun k => f ⟨2 ^ d + k.1, by omega⟩
        prev fL ∧ prev fR ∧ diamOk d fL fR ∧ turnOk d fL fR
    ∀ (x y : α) (weight : α → ℝ),
      0 < weight x → weight y = weight x →
      leafOk x → leafOk y →
      diamOk 0 (fun _ => x) (fun _ => y) →
      ¬ turnOk 0 (fun _ => x) (fun _ => y) →
      let orb1 : Fin (2 ^ 1) → Option α := fun k => if k.1 = 0 then some x else some y
      partialNutsDoublingKernel valid diamOk 1 orb1 weight ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
        ¬ valid 1 (fun k => if k.1 = 0 then x else y) := by
  sorry

theorem lowRankMetric_kinetic_even {d k : ℕ} (M : LowRankMetric d k) (p : Vec d) :
    M.kineticEnergy (-p) = M.kineticEnergy p := by
  sorry

theorem walnutsNutsTargetMarginalInvariant {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (hMeas : ∀ r, Measurable (step r))
    (hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (U K : Vec d → ℝ) (hUMeas : Measurable U) (hKMeas : Measurable K)
    (hKeven : ∀ p, K (-p) = K p)
    (Zp : ℝ) (hZp : 0 < Zp)
    (hProbP : IsProbabilityMeasure
      ((volume : Measure (Vec d)).withDensity fun p =>
        ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p))))
    (tol h : ℝ) (kMax : ℕ)
    (valid : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (bridgeOk : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : Vec d × Vec d =>
        let orb := fun k : Fin (2 ^ D) =>
          partialIter (walnutsFwd step (fun qp => U qp.1 + K qp.2) tol h kMax)
            (walnutsBwd step (fun qp => U qp.1 + K qp.2) tol h kMax)
            ((k.1 : ℤ) - (i.1 : ℤ)) z
        partialNutsDoublingKernel valid bridgeOk D orb
          (fun x => Real.exp (-(U x.1 + K x.2))) i j)
    (D : ℕ) :
    let H : Vec d × Vec d → ℝ := fun qp => U qp.1 + K qp.2
    let μθ : Measure (Vec d) :=
      (volume : Measure (Vec d)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q))
    let μp : Measure (Vec d) :=
      (volume : Measure (Vec d)).withDensity fun p => ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p))
    IsInvariantOp μθ
      (nutsMarginalExpect μp
        (partialNutsOrbitExpect (walnutsFwd step H tol h kMax) (walnutsBwd step H tol h kMax)
          H valid bridgeOk D)) := by
  sorry

end Cascade.WalnutsNutsBridge

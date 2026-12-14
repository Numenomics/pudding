import Cascade.Specs.EnginePhase2Spec

/-!
# Velocity-Verlet with a position-only force: reversibility, volume and MH exactness (S32)

The mixed-precision host HMC of `numenomics-gpu/src/vnext_soa.rs` evaluates the force in
`f32` and substitutes an `f64` force on overflow. Whatever that rule returns, it is a
function of the position alone. This file proves that this is all reversibility needs:
`R ∘ Φ ∘ R ∘ Φ = id` for the whole rollout and **every** position-only force, the rollout
preserves phase volume for every measurable one, and Metropolis–Hastings with the
involution `R ∘ Φ` is exact. A force that reads the momentum direction breaks it.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

namespace Verlet

variable {ι : Type*}

theorem kick_kick (F : (ι → ℝ) → ι → ℝ) (a b : ℝ) (z : Phase ι) :
    kick F a (kick F b z) = kick F (a + b) z := by
  simp only [kick, add_smul]
  refine Prod.ext rfl ?_
  funext i
  simp only [Pi.add_apply]
  ring

theorem kick_zero (F : (ι → ℝ) → ι → ℝ) (z : Phase ι) : kick F 0 z = z := by
  simp [kick]

theorem drift_drift (im : ι → ℝ) (a b : ℝ) (z : Phase ι) :
    drift im a (drift im b z) = drift im (a + b) z := by
  simp only [drift, add_smul]
  refine Prod.ext ?_ rfl
  funext i
  simp only [Pi.add_apply]
  ring

theorem drift_zero (im : ι → ℝ) (z : Phase ι) : drift im 0 z = z := by
  simp [drift]

theorem flip_flip (z : Phase ι) : flip (flip z) = z := by
  simp [flip]

theorem kick_flip (F : (ι → ℝ) → ι → ℝ) (c : ℝ) (z : Phase ι) :
    kick F c (flip z) = flip (kick F (-c) z) := by
  simp only [kick, flip, neg_smul]
  refine Prod.ext rfl ?_
  funext i
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

theorem drift_flip (im : ι → ℝ) (eps : ℝ) (z : Phase ι) :
    drift im eps (flip z) = flip (drift im (-eps) z) := by
  simp only [drift, flip, neg_smul]
  refine Prod.ext ?_ rfl
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Conjugating a step by the momentum flip gives the inverse step. -/
theorem flip_leapfrog_flip (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (w : Phase ι) :
    flip (leapfrog F im eps (flip w))
      = kick F (-(eps / 2)) (drift im (-eps) (kick F (-(eps / 2)) w)) := by
  simp only [leapfrog, kick_flip, drift_flip, flip_flip]

theorem step_reversible (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (z : Phase ι) :
    flip (leapfrog F im eps (flip (leapfrog F im eps z))) = z := by
  rw [flip_leapfrog_flip]
  simp only [leapfrog, kick_kick, drift_drift, neg_add_cancel, kick_zero, drift_zero]

theorem iterate_reversible (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ) :
    ∀ z : Phase ι,
      flip ((leapfrog F im eps)^[L] (flip ((leapfrog F im eps)^[L] z))) = z := by
  induction L with
  | zero => intro z; simp [flip_flip]
  | succ L ih =>
    intro z
    have hs : ∀ y : Phase ι,
        leapfrog F im eps (flip (leapfrog F im eps y)) = flip y := by
      intro y
      rw [← flip_flip (leapfrog F im eps (flip (leapfrog F im eps y))),
        step_reversible]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hs, ih]

/-- The first `n < L` rounds of the rollout loop are `n` full steps followed by the
pending half kick. -/
theorem rollout_prefix (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ) (z : Phase ι) :
    ∀ n, n < L →
      (List.range n).foldl
          (fun z lf => kick F (if lf + 1 = L then eps / 2 else eps) (drift im eps z))
          (kick F (eps / 2) z)
        = kick F (eps / 2) ((leapfrog F im eps)^[n] z) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hne : n + 1 ≠ L := by omega
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, hne, ↓reduceIte]
    rw [Function.iterate_succ_apply', leapfrog, kick_kick]
    congr 1
    ring

theorem rollout_eq_iterate (F : (ι → ℝ) → ι → ℝ) (im : ι → ℝ) (eps : ℝ) (L : ℕ)
    (z : Phase ι) (hL : 1 ≤ L) :
    rollout F im eps L z = (leapfrog F im eps)^[L] z := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  unfold rollout
  rw [List.range_succ, List.foldl_append, rollout_prefix F im eps (n + 1) z n (by omega)]
  simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
  rw [Function.iterate_succ_apply', leapfrog]

/-! ### Volume preservation -/

section Volume

variable {d : ℕ}

theorem measurePreserving_kick (F : (Fin d → ℝ) → Fin d → ℝ) (hF : Measurable F) (c : ℝ) :
    MeasurePreserving (kick F c) (volume : Measure (Phase (Fin d))) volume := by
  have hg : Measurable (Function.uncurry fun (q p : Fin d → ℝ) => p + c • F q) :=
    measurable_snd.add ((hF.comp measurable_fst).const_smul c)
  have h := (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
    (μc := (volume : Measure (Fin d → ℝ))) (μd := (volume : Measure (Fin d → ℝ))) hg
    (Filter.Eventually.of_forall fun q => by
      simpa [add_comm] using (measurePreserving_add_right
        (volume : Measure (Fin d → ℝ)) (c • F q)).map_eq)
  exact h

theorem measurePreserving_drift (im : Fin d → ℝ) (eps : ℝ) :
    MeasurePreserving (drift im eps) (volume : Measure (Phase (Fin d))) volume := by
  have hg : Measurable (Function.uncurry fun (p q : Fin d → ℝ) => q + eps • (im * p)) :=
    measurable_snd.add ((measurable_const.mul measurable_fst).const_smul eps)
  have h := (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
    (μc := (volume : Measure (Fin d → ℝ))) (μd := (volume : Measure (Fin d → ℝ))) hg
    (Filter.Eventually.of_forall fun p => by
      simpa [add_comm] using (measurePreserving_add_right
        (volume : Measure (Fin d → ℝ)) (eps • (im * p))).map_eq)
  have hs : MeasurePreserving (Prod.swap : Phase (Fin d) → Phase (Fin d)) volume volume :=
    Measure.measurePreserving_swap
  have hfun : drift im eps = Prod.swap ∘
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (id p.1, p.2 + eps • (im * p.1))) ∘ Prod.swap := by
    funext z
    rfl
  rw [hfun]
  exact hs.comp (h.comp hs)

theorem measurePreserving_flip :
    MeasurePreserving (flip : Phase (Fin d) → Phase (Fin d)) volume volume := by
  have hg : Measurable (Function.uncurry fun (_ p : Fin d → ℝ) => -p) := measurable_snd.neg
  have h := (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
    (μc := (volume : Measure (Fin d → ℝ))) (μd := (volume : Measure (Fin d → ℝ))) hg
    (Filter.Eventually.of_forall fun _ =>
      (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).map_eq)
  exact h

theorem measurePreserving_foldl (F : (Fin d → ℝ) → Fin d → ℝ) (hF : Measurable F)
    (im : Fin d → ℝ) (eps : ℝ) (c : ℕ → ℝ) (l : List ℕ) :
    ∀ f : Phase (Fin d) → Phase (Fin d), MeasurePreserving f volume volume →
      MeasurePreserving
        (fun z => l.foldl (fun z lf => kick F (c lf) (drift im eps z)) (f z))
        volume volume := by
  induction l with
  | nil => intro f hf; simpa using hf
  | cons a l ih =>
    intro f hf
    simp only [List.foldl_cons]
    exact ih (fun z => kick F (c a) (drift im eps (f z)))
      ((measurePreserving_kick F hF (c a)).comp ((measurePreserving_drift im eps).comp hf))

end Volume

end Verlet

/-! ### Target statements -/

theorem verlet_rollout_eq_iterate : Spec2.verlet_rollout_eq_iterate := by
  intro ι F im eps L z hL
  exact Verlet.rollout_eq_iterate F im eps L z hL

theorem verlet_step_reversible : Spec2.verlet_step_reversible := by
  intro ι F im eps z
  exact Verlet.step_reversible F im eps z

theorem verlet_rollout_reversible : Spec2.verlet_rollout_reversible := by
  intro ι F im eps L z hL
  rw [Verlet.rollout_eq_iterate F im eps L z hL,
    Verlet.rollout_eq_iterate F im eps L _ hL]
  exact Verlet.iterate_reversible F im eps L z

theorem verlet_volume_preserving : Spec2.verlet_volume_preserving := by
  intro d F im eps L hF
  exact Verlet.measurePreserving_foldl F hF im eps _ (List.range L) _
    (Verlet.measurePreserving_kick F hF (eps / 2))

theorem verlet_direction_dependent_not_reversible :
    Spec2.verlet_direction_dependent_not_reversible := by
  refine ⟨fun y => if 0 ≤ y.2 then 1 else 0, (0, 1), ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  norm_num at h1

theorem mh_involution_invariant : Spec2.mh_involution_invariant := by
  intro X _ μ Ψ ρ g hΨ hinv hρ hg
  have hΨm : Measurable Ψ := hΨ.measurable
  have hm : Measurable fun z => min (ρ z) (ρ (Ψ z)) := hρ.min (hρ.comp hΨm)
  have h1 : ∫⁻ z, min (ρ z) (ρ (Ψ z)) * g (Ψ z) ∂μ
      = ∫⁻ z, min (ρ z) (ρ (Ψ z)) * g z ∂μ := by
    have hcomp := hΨ.lintegral_comp (f := fun w => min (ρ (Ψ w)) (ρ w) * g w)
      (((hρ.comp hΨm).min hρ).mul hg)
    simp only [hinv] at hcomp
    rw [hcomp]
    refine lintegral_congr fun z => ?_
    rw [min_comm]
  calc ∫⁻ z, (min (ρ z) (ρ (Ψ z)) * g (Ψ z)
          + (ρ z - min (ρ z) (ρ (Ψ z))) * g z) ∂μ
      = ∫⁻ z, min (ρ z) (ρ (Ψ z)) * g (Ψ z) ∂μ
          + ∫⁻ z, (ρ z - min (ρ z) (ρ (Ψ z))) * g z ∂μ :=
        lintegral_add_left (hm.mul (hg.comp hΨm)) _
    _ = ∫⁻ z, (min (ρ z) (ρ (Ψ z)) * g z
          + (ρ z - min (ρ z) (ρ (Ψ z))) * g z) ∂μ := by
        rw [h1]
        exact (lintegral_add_left (hm.mul hg) _).symm
    _ = ∫⁻ z, ρ z * g z ∂μ := by
        refine lintegral_congr fun z => ?_
        rw [← add_mul, add_tsub_cancel_of_le (min_le_left _ _)]

theorem verlet_mh_exact : Spec2.verlet_mh_exact := by
  intro d F im eps L ρ g hL hF hρ hg
  have hroll : MeasurePreserving (Verlet.rollout F im eps L)
      (volume : Measure (Verlet.Phase (Fin d))) volume :=
    verlet_volume_preserving F im eps L hF
  have hΨ : MeasurePreserving (fun z => Verlet.flip (Verlet.rollout F im eps L z))
      (volume : Measure (Verlet.Phase (Fin d))) volume :=
    Verlet.measurePreserving_flip.comp hroll
  exact mh_involution_invariant volume _ ρ g hΨ
    (fun z => verlet_rollout_reversible F im eps L z hL) hρ hg

end CascadeVNext

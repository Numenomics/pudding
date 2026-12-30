import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.DenseGpDerivative
import NumenomicsPPL.ResidualComposition

/-!
Statement-only comparator challenge for `NumenomicsPPL.DenseGp`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace NumenomicsPPL

namespace DenseGp

variable {Θ : Type*} [MeasurableSpace Θ] {n d : ℕ}

structure Model (Θ : Type*) [MeasurableSpace Θ] (n d : ℕ) where
  X : Fin n → Vec d
  y : Vec n
  jitter : ℝ
  α : Θ → ℝ
  ℓ : Θ → ℝ
  σ : Θ → ℝ
  m : Θ → Vec n
  hj : 0 < jitter
  ha : Measurable α
  hl : Measurable ℓ
  hs : Measurable σ
  hm : Measurable m
  length_pos : ∀ θ, 0 < ℓ θ
  noise_pos : ∀ θ, 0 < σ θ

private lemma log_meas {A : Θ → Mat n} {x : Θ → Vec n}
    (hA : ∀ i j, Measurable (fun θ => A θ i j)) (hx : Measurable x) :
    Measurable (fun θ => logPdf (A θ) (x θ)) := by
  sorry

namespace Model

variable (M : Model Θ n d)

def K (θ : Θ) := prior M.X (M.α θ) (M.ℓ θ) M.jitter
def S (θ : Θ) := M.σ θ ^ 2 • (1 : Mat n)

theorem prior_spd (θ : Θ) : (M.K θ).PosDef := by
  sorry

theorem noise_spd (θ : Θ) : (M.S θ).PosDef := by
  sorry

private lemma hK (i j : Fin n) : Measurable (fun θ => M.K θ i j) := by
  sorry

private lemma hS (i j : Fin n) : Measurable (fun θ => M.S θ i j) := by
  sorry

def joint (p : Θ × Vec n) := pdf (M.K p.1) (p.2 - M.m p.1) * pdf (M.S p.1) (M.y - p.2)

def evidence (θ : Θ) := pdf (M.K θ + M.S θ) (M.y - M.m θ)

def conditional (θ : Θ) (f : Vec n) :=
  pdf (post (M.K θ) (M.S θ)) (f - (M.m θ + gain (M.K θ) (M.S θ) *ᵥ (M.y - M.m θ)))

theorem joint_eq (θ : Θ) (f : Vec n) :
    M.joint (θ, f) = M.evidence θ * M.conditional θ f := by
  sorry

theorem log_marginal (θ : Θ) :
    Real.log (∫⁻ f, M.joint (θ, f)).toReal =
      logPdf (M.K θ + M.S θ) (M.y - M.m θ) := by
  sorry

theorem log_marginal_deriv (P : Model ℝ n d) {t dα dℓ dσ : ℝ} {dm : Vec n}
    (ha : HasDerivAt P.α dα t) (hl : HasDerivAt P.ℓ dℓ t) (hs : HasDerivAt P.σ dσ t)
    (hm : ∀ i, HasDerivAt (fun s => P.m s i) (dm i) t) :
    let C := P.K t + P.S t
    let a := C⁻¹ *ᵥ (P.y - P.m t)
    let D := tangent P.X (P.α t) (P.ℓ t) (P.σ t) dα dℓ dσ
    HasDerivAt (fun s => Real.log (∫⁻ f, P.joint (s, f)).toReal)
      ((a ⬝ᵥ D *ᵥ a - trace (C⁻¹ * D)) / 2 + dm ⬝ᵥ a) t := by
  sorry

private lemma joint_meas : Measurable M.joint := by
  sorry

private lemma evidence_meas : Measurable M.evidence := by
  sorry

private lemma conditional_meas : Measurable (fun p : Θ × Vec n => M.conditional p.1 p.2) := by
  sorry

def reconstruct : Kernel Θ (Vec n) where
  toFun θ := ((volume.withDensity (pdf (M.K θ))).prod (volume.withDensity (pdf (M.S θ)))).map
    (matheron (M.K θ) (M.S θ) (M.m θ) M.y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have he (θ : Θ) :
        (((volume.withDensity (pdf (M.K θ))).prod (volume.withDensity (pdf (M.S θ)))).map
          (matheron (M.K θ) (M.S θ) (M.m θ) M.y)) s = ∫⁻ f in s, M.conditional θ f := by
      rw [matheron_map (M.prior_spd θ) (M.noise_spd θ), withDensity_apply _ hs]
      rfl
    simp_rw [he]
    exact M.conditional_meas.lintegral_prod_right'

theorem reconstruct_apply (θ : Θ) :
    M.reconstruct θ = volume.withDensity (M.conditional θ) := by
  sorry

instance : IsMarkovKernel M.reconstruct := by
  refine ⟨fun θ => ⟨?_⟩⟩
  rw [M.reconstruct_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact shift_normalized (post_posDef (M.prior_spd θ) (M.noise_spd θ)) _

end Model
end DenseGp

open DenseGp

variable {Θ : Type*} [MeasurableSpace Θ] {n d : ℕ}

theorem denseGp_sound (μ : Measure Θ) (M : Model Θ n d) :
    FiberwiseSoundRewrite ((μ.prod volume).withDensity M.joint)
      (μ.withDensity M.evidence) (Kernel.id ×ₖ M.reconstruct) := by
  sorry

theorem denseGp_fiberwise (M : Model Θ n d) :
    IsFiberwiseKernel (Kernel.id ×ₖ M.reconstruct) := by
  sorry

end NumenomicsPPL

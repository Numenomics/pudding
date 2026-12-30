import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import NumenomicsPPL.SoaReversibility
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.V010MamsGuard

/-!
# `NumenomicsPPL.V010OmelyanSymplectic` — Omelyan-MN2 Symplectic Invariance & Sharpness Gate (`v0.10.0`)

Formalizes exact geometric and probabilistic invariance for the palindromic 5-stage
Omelyan–Mryglod–Folk (`MN2`) Hamiltonian integrator and the warmup-only `ESS + ASIS`
sharpness gate (`C3-A3`):

## Section 1 — Palindromic 5-Stage Omelyan–Mryglod–Folk (`MN2`) Integrator
* `omelyanLambdaC` (`0.1931833275037836`), `kickStep`, `driftStep`, `omelyanMn2Step`,
  `omelyanMn2Rollout`, and `omelyanMn2_stage_weights`.
* **Exact Momentum-Flip Time-Reversibility:**
  * `kickStep_momFlip_conj`, `driftStep_momFlip_conj`, `omelyanMn2Step_reversible`,
    `omelyanMn2Rollout_reversible`, `omelyanMn2Rollout_lambdaC_reversible` —
    `R ∘ Φ^L ∘ R ∘ Φ^L = id` for arbitrary deterministic `gradU : (Fin d → ℝ) → (Fin d → ℝ)`
    and arbitrary inverse mass matrix `M_inv : Matrix (Fin d) (Fin d) ℝ` (zero differentiability
    or symmetry assumptions needed for reversibility!).
* **Exact Lebesgue Volume Preservation:**
  * `kickStep_measurePreserving` (for any measurable `gradU`), `driftStep_measurePreserving`,
    `omelyanMn2Step_measurePreserving`, `omelyanMn2Rollout_measurePreserving` — exact
    `MeasurePreserving` w.r.t. `volume.prod volume` on `(Fin d → ℝ) × (Fin d → ℝ)`.
* **Exact Canonical Symplectic 2-Form Preservation:**
  * `symplecticForm`, `kickTangent_symplectic` (when `Hᵀ = H`), `driftTangent_symplectic`
    (when `M_invᵀ = M_inv`), `kickStep_hasFDerivAt`, `driftStep_hasFDerivAt`,
    `omelyanMn2Step_hasFDerivAt_symplectic`, `omelyanMn2Rollout_hasFDerivAt_symplectic` —
    when `M_invᵀ = M_inv` and `gradU` has symmetric Fréchet derivative `H q` at every `q`,
    the Fréchet derivative `d(Φ^L)` preserves `ω(v, w) = v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1`.
* **Exact Hamiltonian MH Accepted-Move Detailed Balance with Symmetric `|ΔH| ≤ B` Divergence Guard:**
  * `hamiltonian_momFlip`, `omelyanDeltaH_rev`, `omelyanMn2Rollout_mh_detailed_balance`,
    `omelyanMn2Rollout_symGuard_detailed_balance` — combining `omelyanMn2Rollout` with
    `V010MamsGuard.symGuardAccept B` preserves exact pointwise Boltzmann detailed balance.
  * `omelyanMn2Rollout_symGuard_integral_balance` — full phase-space Lebesgue-integral
    accepted-move skew-detailed-balance identity for any measurable two-argument test function
    `f : Phase → Phase → ℝ≥0∞` whenever `U` and `gradU` are measurable (note: proves the
    accepted-move flux balance, not a full rejection-inclusive transition kernel).

## Section 2 — Warmup-Only Sharpness Gate Invariance (`C3-A3`: `ESS + ASIS` vs `WALNUTS`)
* `sharpnessGateThreshold` (`7.5 = 15 / 2`), `sharpnessGate`, `warmupSelectedKernel`.
* `warmupSelectedKernel_isMarkov`, `warmupSelectedKernel_invariant`,
  `warmupSelectedKernel_iter_invariant`, `warmupSelectedKernel_soundRewrite`,
  `essAsisSharpnessGate_invariant` — freezing the binary kernel choice strictly from warmup
  pilot state `w` preserves exact `π`-stationarity and `SoundRewrite` soundness in production.
* `stateDependentKernelSwitch_breaks_invariance` — explicit 2-state counterexample proving
  that switching between two `π`-invariant kernels based on the *current production state*
  breaks stationarity.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Palindromic 5-Stage Omelyan–Mryglod–Folk (`MN2`) Integrator -/

/-- Optimal second-order minimum-norm parameter `λ_c = 0.1931833275037836` from
Omelyan, Mryglod & Folk (2002). -/
def omelyanLambdaC : ℝ :=
  1931833275037836 / 10000000000000000

/-- Momentum kick shear `(q, p) ↦ (q, p - δ • gradU q)`. -/
def kickStep {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, s.2 - δ • gradU s.1)

/-- Position drift shear `(q, p) ↦ (q + δ • (M_inv *ᵥ p), p)`. -/
def driftStep {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1 + δ • (M_inv *ᵥ s.2), s.2)

/-- Single palindromic 5-stage Omelyan–Mryglod–Folk (`MN2`) step:
`K(λ ε) ∘ D(ε / 2) ∘ K((1 - 2 λ) ε) ∘ D(ε / 2) ∘ K(λ ε)`. -/
def omelyanMn2Step {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  kickStep gradU (lam * ε)
    (driftStep M_inv (ε / 2)
      (kickStep gradU ((1 - 2 * lam) * ε)
        (driftStep M_inv (ε / 2)
          (kickStep gradU (lam * ε) s))))

/-- `L`-step Omelyan–MN2 rollout `Φ^L`. -/
def omelyanMn2Rollout {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => omelyanMn2Step gradU M_inv ε lam (omelyanMn2Rollout gradU M_inv ε lam L s)

/-- Total kick and drift step weights of `omelyanMn2Step` each sum to `ε`. -/
theorem omelyanMn2_stage_weights (ε lam : ℝ) :
    lam * ε + (1 - 2 * lam) * ε + lam * ε = ε ∧ ε / 2 + ε / 2 = ε := by
  constructor <;> ring

/-! ### 1.1 Exact Momentum-Flip Time-Reversibility -/

theorem kickStep_add {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ₁ δ₂ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    kickStep gradU δ₁ (kickStep gradU δ₂ s) = kickStep gradU (δ₁ + δ₂) s := by
  rcases s with ⟨q, p⟩
  ext i
  · simp [kickStep]
  · simp [kickStep]; ring

theorem kickStep_neg_cancel {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    kickStep gradU (-δ) (kickStep gradU δ s) = s := by
  rw [kickStep_add, neg_add_cancel]
  rcases s with ⟨q, p⟩
  simp [kickStep]

theorem kickStep_momFlip_conj {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (kickStep gradU δ (momFlip s)) = kickStep gradU (-δ) s := by
  rcases s with ⟨q, p⟩
  ext i
  · simp [momFlip, kickStep]
  · simp [momFlip, kickStep]; ring

theorem driftStep_add {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ₁ δ₂ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    driftStep M_inv δ₁ (driftStep M_inv δ₂ s) = driftStep M_inv (δ₁ + δ₂) s := by
  rcases s with ⟨q, p⟩
  ext i
  · simp [driftStep]; ring
  · simp [driftStep]

theorem driftStep_neg_cancel {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    driftStep M_inv (-δ) (driftStep M_inv δ s) = s := by
  rw [driftStep_add, neg_add_cancel]
  rcases s with ⟨q, p⟩
  simp [driftStep]

theorem driftStep_momFlip_conj {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (driftStep M_inv δ (momFlip s)) = driftStep M_inv (-δ) s := by
  rcases s with ⟨q, p⟩
  ext i
  · simp [momFlip, driftStep, mulVec_neg]
  · simp [momFlip, driftStep]

/-- **Exact Momentum-Flip Time-Reversibility of One Omelyan-MN2 Step:**
`R ∘ Φ ∘ R ∘ Φ = id` for EVERY deterministic `gradU`, EVERY `M_inv`, EVERY `ε`, and EVERY `lam`. -/
theorem omelyanMn2Step_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (omelyanMn2Step gradU M_inv ε lam
      (momFlip (omelyanMn2Step gradU M_inv ε lam s))) = s := by
  have hconj : ∀ x : (Fin d → ℝ) × (Fin d → ℝ),
      momFlip (omelyanMn2Step gradU M_inv ε lam (momFlip x)) =
        kickStep gradU (-(lam * ε))
          (driftStep M_inv (-(ε / 2))
            (kickStep gradU (-((1 - 2 * lam) * ε))
              (driftStep M_inv (-(ε / 2))
                (kickStep gradU (-(lam * ε)) x)))) := by
    intro x
    unfold omelyanMn2Step
    have hK : ∀ (δ : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)),
        momFlip (kickStep gradU δ y) = kickStep gradU (-δ) (momFlip y) := fun δ y => by
      have := kickStep_momFlip_conj gradU δ (momFlip y)
      rwa [momFlip_involutive] at this
    have hD : ∀ (δ : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)),
        momFlip (driftStep M_inv δ y) = driftStep M_inv (-δ) (momFlip y) := fun δ y => by
      have := driftStep_momFlip_conj M_inv δ (momFlip y)
      rwa [momFlip_involutive] at this
    rw [hK, hD, hK, hD, hK, momFlip_involutive]
  rw [hconj]
  unfold omelyanMn2Step
  rw [kickStep_neg_cancel, driftStep_neg_cancel, kickStep_neg_cancel,
    driftStep_neg_cancel, kickStep_neg_cancel]

/-- **Exact Momentum-Flip Time-Reversibility of an `L`-Step Omelyan-MN2 Rollout:**
`R ∘ Φ^L ∘ R ∘ Φ^L = id`. -/
theorem omelyanMn2Rollout_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      momFlip (omelyanMn2Rollout gradU M_inv ε lam L
        (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s))) = s
  | 0, s => by simp [omelyanMn2Rollout]
  | L + 1, s => by
    have hcomm : ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
        omelyanMn2Rollout gradU M_inv ε lam (k + 1) x =
          omelyanMn2Rollout gradU M_inv ε lam k (omelyanMn2Step gradU M_inv ε lam x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        change omelyanMn2Step gradU M_inv ε lam
          (omelyanMn2Rollout gradU M_inv ε lam (k + 1) x) = _
        rw [ih x]
        rfl
    change momFlip (omelyanMn2Rollout gradU M_inv ε lam (L + 1)
      (momFlip (omelyanMn2Step gradU M_inv ε lam (omelyanMn2Rollout gradU M_inv ε lam L s)))) = s
    rw [hcomm L]
    have hstep := omelyanMn2Step_reversible gradU M_inv ε lam
      (omelyanMn2Rollout gradU M_inv ε lam L s)
    have hinner :
        omelyanMn2Step gradU M_inv ε lam
          (momFlip (omelyanMn2Step gradU M_inv ε lam (omelyanMn2Rollout gradU M_inv ε lam L s))) =
        momFlip (omelyanMn2Rollout gradU M_inv ε lam L s) := by
      calc
        _ = momFlip (momFlip (omelyanMn2Step gradU M_inv ε lam
              (momFlip (omelyanMn2Step gradU M_inv ε lam
                (omelyanMn2Rollout gradU M_inv ε lam L s))))) :=
              (momFlip_involutive _).symm
        _ = momFlip (omelyanMn2Rollout gradU M_inv ε lam L s) := by rw [hstep]
    rw [hinner]
    exact omelyanMn2Rollout_reversible gradU M_inv ε lam L s

theorem omelyanMn2Rollout_lambdaC_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (omelyanMn2Rollout gradU M_inv ε omelyanLambdaC L
      (momFlip (omelyanMn2Rollout gradU M_inv ε omelyanLambdaC L s))) = s :=
  omelyanMn2Rollout_reversible gradU M_inv ε omelyanLambdaC L s

/-! ### 1.2 Exact Lebesgue Volume Preservation -/

/-- Momentum negation `R(q, p) = (q, -p)` preserves Lebesgue measure on phase space. -/
theorem momFlip_measurePreserving {d : ℕ} :
    MeasurePreserving (momFlip (d := d))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  have hneg_mp : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) := by
    refine ⟨measurable_neg, ?_⟩
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin (-(1 : Matrix (Fin d) (Fin d) ℝ))
    have hL_eq : (L : (Fin d → ℝ) → (Fin d → ℝ)) = Neg.neg := by
      funext p
      change -(1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ p = -p
      rw [neg_mulVec, one_mulVec]
    have hL_det : LinearMap.det L = (-1 : ℝ) ^ d := by
      dsimp only [L]
      rw [Matrix.det_mulVecLin, Matrix.det_neg, Fintype.card_fin, Matrix.det_one, mul_one]
    have hL_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; positivity
    have hmap := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hL_ne
      (volume : Measure (Fin d → ℝ))
    rw [hL_eq, hL_det, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul] at hmap
    exact hmap
  have heq : momFlip (d := d) = Prod.map id Neg.neg := rfl
  rw [heq]
  exact (MeasurePreserving.id _).prod hneg_mp

/-- Every kick shear `(q, p) ↦ (q, p - δ • gradU q)` with measurable `gradU` preserves
Lebesgue measure on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem kickStep_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU) (δ : ℝ) :
    MeasurePreserving (kickStep gradU δ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  have hmeas : Measurable (kickStep gradU δ) :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_snd).sub
          (measurable_const.mul ((measurable_pi_apply i).comp (hgrad.comp measurable_fst))))
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.prod_apply hs]
  refine lintegral_congr fun q => ?_
  have hpre : Prod.mk q ⁻¹' (kickStep gradU δ ⁻¹' s) =
      (fun p : Fin d → ℝ => p + -(δ • gradU q)) ⁻¹' (Prod.mk q ⁻¹' s) := by
    ext p
    simp [kickStep, sub_eq_add_neg]
  rw [hpre]
  exact (measurePreserving_add_right volume (-(δ • gradU q))).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- Every drift shear `(q, p) ↦ (q + δ • (M_inv *ᵥ p), p)` preserves Lebesgue measure on
`(Fin d → ℝ) × (Fin d → ℝ)` for any matrix `M_inv`. -/
theorem driftStep_measurePreserving {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    MeasurePreserving (driftStep M_inv δ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  have hmul_meas : Measurable (fun p : Fin d → ℝ => M_inv *ᵥ p) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin M_inv)).measurable
  have hmeas : Measurable (driftStep M_inv δ) :=
    (measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp (hmul_meas.comp measurable_snd)))).prodMk
      measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun p => ?_
  have hpre : (fun q => (q, p)) ⁻¹' (driftStep M_inv δ ⁻¹' s) =
      (fun q : Fin d → ℝ => q + δ • (M_inv *ᵥ p)) ⁻¹' ((fun q => (q, p)) ⁻¹' s) := by
    ext q; rfl
  rw [hpre]
  exact (measurePreserving_add_right volume (δ • (M_inv *ᵥ p))).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- One Omelyan-MN2 step preserves Lebesgue measure for any measurable `gradU`. -/
theorem omelyanMn2Step_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    MeasurePreserving (omelyanMn2Step gradU M_inv ε lam)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) :=
  ((((kickStep_measurePreserving gradU hgrad (lam * ε)).comp
      (driftStep_measurePreserving M_inv (ε / 2))).comp
      (kickStep_measurePreserving gradU hgrad ((1 - 2 * lam) * ε))).comp
      (driftStep_measurePreserving M_inv (ε / 2))).comp
      (kickStep_measurePreserving gradU hgrad (lam * ε))

/-- An `L`-step Omelyan-MN2 rollout preserves Lebesgue measure for any measurable `gradU`. -/
theorem omelyanMn2Rollout_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ∀ L : ℕ,
      MeasurePreserving (omelyanMn2Rollout gradU M_inv ε lam L)
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
  | 0 => MeasurePreserving.id _
  | L + 1 =>
    (omelyanMn2Step_measurePreserving gradU hgrad M_inv ε lam).comp
      (omelyanMn2Rollout_measurePreserving gradU hgrad M_inv ε lam L)

/-! ### 1.3 Exact Canonical Symplectic 2-Form Preservation -/

/-- Canonical symplectic 2-form on phase space `ℝ^d × ℝ^d`:
`ω((dq₁, dp₁), (dq₂, dp₂)) = dq₁ ⬝ᵥ dp₂ - dp₁ ⬝ᵥ dq₂`. -/
def symplecticForm {d : ℕ} (v w : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1

/-- Tangent linear map of `kickStep gradU δ` when `D(gradU) = H`:
`(dq, dp) ↦ (dq, dp - δ • (H *ᵥ dq))`. -/
def kickTangent {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) -
      δ • ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))))

/-- Tangent linear map of `driftStep M_inv δ`:
`(dq, dp) ↦ (dq + δ • (M_inv *ᵥ dp), dp)`. -/
def driftTangent {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
      δ • ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M_inv)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))).prod
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))

/-- A kick tangent map `kickTangent H δ` preserves the canonical symplectic 2-form whenever
the Hessian `H` is symmetric (`Hᵀ = H`). -/
theorem kickTangent_symplectic {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ = H) (δ : ℝ)
    (v w : (Fin d → ℝ) × (Fin d → ℝ)) :
    symplecticForm (kickTangent H δ v) (kickTangent H δ w) = symplecticForm v w := by
  have hsym : v.1 ⬝ᵥ (H *ᵥ w.1) = w.1 ⬝ᵥ (H *ᵥ v.1) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  change v.1 ⬝ᵥ (w.2 - δ • (H *ᵥ w.1)) - (v.2 - δ • (H *ᵥ v.1)) ⬝ᵥ w.1 =
    v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1
  rw [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hcomm : (H *ᵥ v.1) ⬝ᵥ w.1 = w.1 ⬝ᵥ (H *ᵥ v.1) := dotProduct_comm _ _
  rw [hcomm, hsym]
  ring

/-- A drift tangent map `driftTangent M_inv δ` preserves the canonical symplectic 2-form whenever
the inverse mass matrix `M_inv` is symmetric (`M_invᵀ = M_inv`). -/
theorem driftTangent_symplectic {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (hM : M_invᵀ = M_inv)
    (δ : ℝ) (v w : (Fin d → ℝ) × (Fin d → ℝ)) :
    symplecticForm (driftTangent M_inv δ v) (driftTangent M_inv δ w) = symplecticForm v w := by
  have hsym : w.2 ⬝ᵥ (M_inv *ᵥ v.2) = v.2 ⬝ᵥ (M_inv *ᵥ w.2) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  change (v.1 + δ • (M_inv *ᵥ v.2)) ⬝ᵥ w.2 - v.2 ⬝ᵥ (w.1 + δ • (M_inv *ᵥ w.2)) =
    v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1
  rw [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hcomm : (M_inv *ᵥ v.2) ⬝ᵥ w.2 = w.2 ⬝ᵥ (M_inv *ᵥ v.2) := dotProduct_comm _ _
  rw [hcomm, hsym]
  ring

/-- Exact Fréchet derivative of `kickStep gradU δ` at `s` when `gradU` has Fréchet derivative
`H` at `s.1`. -/
theorem kickStep_hasFDerivAt {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ))
    (hgrad : HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)) s.1) :
    HasFDerivAt (kickStep gradU δ) (kickTangent H δ) s := by
  have hf1 : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => x.1)
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) s := hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => x.2)
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) s := hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => gradU x.1)
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))) s :=
    hgrad.comp s hf1
  exact hf1.prodMk (hf2.sub (hcomp.const_smul δ))

/-- Exact Fréchet derivative of `driftStep M_inv δ` at every `s`. -/
theorem driftStep_hasFDerivAt {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasFDerivAt (driftStep M_inv δ) (driftTangent M_inv δ) s := by
  have hf1 : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => x.1)
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) s := hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => x.2)
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) s := hasFDerivAt_snd
  have hmul : HasFDerivAt (fun x : (Fin d → ℝ) × (Fin d → ℝ) => M_inv *ᵥ x.2)
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M_inv)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) s :=
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M_inv)).hasFDerivAt).comp s hf2
  exact (hf1.add (hmul.const_smul δ)).prodMk hf2

/-- **Symplecticity of One Omelyan-MN2 Step:**
Whenever `M_invᵀ = M_inv` and `gradU` has a symmetric Hessian `H q` (`(H q)ᵀ = H q`) at every
`q : Fin d → ℝ`, `omelyanMn2Step gradU M_inv ε lam` is Fréchet differentiable at every `s`
with symplectic derivative `dΦ` satisfying `ω(dΦ v, dΦ w) = ω(v, w)` for all tangent vectors `v, w`. -/
theorem omelyanMn2Step_hasFDerivAt_symplectic {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (hMsym : M_invᵀ = M_inv)
    (ε lam : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    ∃ dΦ : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)),
      HasFDerivAt (omelyanMn2Step gradU M_inv ε lam) dΦ s ∧
      ∀ v w, symplecticForm (dΦ v) (dΦ w) = symplecticForm v w := by
  let s₁ := kickStep gradU (lam * ε) s
  let s₂ := driftStep M_inv (ε / 2) s₁
  let s₃ := kickStep gradU ((1 - 2 * lam) * ε) s₂
  let s₄ := driftStep M_inv (ε / 2) s₃
  let d1 := kickTangent (H s.1) (lam * ε)
  let d2 := driftTangent M_inv (ε / 2)
  let d3 := kickTangent (H s₂.1) ((1 - 2 * lam) * ε)
  let d4 := driftTangent M_inv (ε / 2)
  let d5 := kickTangent (H s₄.1) (lam * ε)
  have hf1 : HasFDerivAt (kickStep gradU (lam * ε)) d1 s :=
    kickStep_hasFDerivAt gradU (H s.1) (lam * ε) s (hgrad s.1)
  have hf2 : HasFDerivAt (driftStep M_inv (ε / 2)) d2 s₁ :=
    driftStep_hasFDerivAt M_inv (ε / 2) s₁
  have hf3 : HasFDerivAt (kickStep gradU ((1 - 2 * lam) * ε)) d3 s₂ :=
    kickStep_hasFDerivAt gradU (H s₂.1) ((1 - 2 * lam) * ε) s₂ (hgrad s₂.1)
  have hf4 : HasFDerivAt (driftStep M_inv (ε / 2)) d4 s₃ :=
    driftStep_hasFDerivAt M_inv (ε / 2) s₃
  have hf5 : HasFDerivAt (kickStep gradU (lam * ε)) d5 s₄ :=
    kickStep_hasFDerivAt gradU (H s₄.1) (lam * ε) s₄ (hgrad s₄.1)
  have h12 := hf2.comp s hf1
  have h123 := hf3.comp s h12
  have h1234 := hf4.comp s h123
  have hcomp : HasFDerivAt (omelyanMn2Step gradU M_inv ε lam)
      (d5.comp (d4.comp (d3.comp (d2.comp d1)))) s := hf5.comp s h1234
  refine ⟨d5.comp (d4.comp (d3.comp (d2.comp d1))), hcomp, fun v w => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [kickTangent_symplectic _ (hHsym s₄.1),
    driftTangent_symplectic _ hMsym,
    kickTangent_symplectic _ (hHsym s₂.1),
    driftTangent_symplectic _ hMsym,
    kickTangent_symplectic _ (hHsym s.1)]

/-- **Symplecticity of an `L`-Step Omelyan-MN2 Rollout (`Φ^L`):**
By induction on `L`, every `L`-step rollout `omelyanMn2Rollout gradU M_inv ε lam L` is
Fréchet differentiable with a symplectic Jacobian preserving `ω`. -/
theorem omelyanMn2Rollout_hasFDerivAt_symplectic {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (hMsym : M_invᵀ = M_inv)
    (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      ∃ dΦ : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)),
        HasFDerivAt (omelyanMn2Rollout gradU M_inv ε lam L) dΦ s ∧
        ∀ v w, symplecticForm (dΦ v) (dΦ w) = symplecticForm v w
  | 0, s => ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id s, fun _ _ => rfl⟩
  | L + 1, s => by
    obtain ⟨dL, hdL, hsymL⟩ :=
      omelyanMn2Rollout_hasFDerivAt_symplectic gradU H hgrad hHsym M_inv hMsym ε lam L s
    obtain ⟨dStep, hdStep, hsymStep⟩ :=
      omelyanMn2Step_hasFDerivAt_symplectic gradU H hgrad hHsym M_inv hMsym ε lam
        (omelyanMn2Rollout gradU M_inv ε lam L s)
    refine ⟨dStep.comp dL, hdStep.comp s hdL, fun v w => ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [hsymStep, hsymL]

/-! ### 1.4 Hamiltonian MH Detailed Balance with Symmetric `|ΔH| ≤ B` Divergence Guard -/

/-- Separable Hamiltonian `H(q, p) = U(q) + (1 / 2) * pᵀ M⁻¹ p`. -/
def hamiltonian {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  U s.1 + (1 / 2 : ℝ) * (s.2 ⬝ᵥ (M_inv *ᵥ s.2))

theorem hamiltonian_momFlip {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    hamiltonian U M_inv (momFlip s) = hamiltonian U M_inv s := by
  rcases s with ⟨q, p⟩
  simp [hamiltonian, momFlip, mulVec_neg, neg_dotProduct, dotProduct_neg]

/-- Energy change `ΔH(s) = H(Φ^L s) - H(s)` along an `L`-step Omelyan-MN2 rollout. -/
def omelyanDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  hamiltonian U M_inv (omelyanMn2Rollout gradU M_inv ε lam L s) - hamiltonian U M_inv s

/-- **Exact Energy-Change Antisymmetry of an `L`-Step Omelyan-MN2 Rollout:**
`ΔH(R (Φ^L s)) = -ΔH(s)`. -/
theorem omelyanDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    omelyanDeltaH U M_inv gradU ε lam L (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s)) =
      -omelyanDeltaH U M_inv gradU ε lam L s := by
  unfold omelyanDeltaH
  have hrev := omelyanMn2Rollout_reversible gradU M_inv ε lam L s
  have hflip :
      omelyanMn2Rollout gradU M_inv ε lam L (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s)) =
        momFlip s := by
    calc
      _ = momFlip (momFlip (omelyanMn2Rollout gradU M_inv ε lam L
            (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s)))) := (momFlip_involutive _).symm
      _ = momFlip s := by rw [hrev]
  rw [hflip, hamiltonian_momFlip, hamiltonian_momFlip]
  ring

/-- **Pointwise Hamiltonian MH Detailed Balance for `omelyanMn2Rollout`:** -/
theorem omelyanMn2Rollout_mh_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    let s' := omelyanMn2Rollout gradU M_inv ε lam L s
    let dH := omelyanDeltaH U M_inv gradU ε lam L s
    let dHrev := omelyanDeltaH U M_inv gradU ε lam L (momFlip s')
    Real.exp (-hamiltonian U M_inv s) * min 1 (Real.exp (-dH)) =
      Real.exp (-hamiltonian U M_inv (momFlip s')) * min 1 (Real.exp (-dHrev)) := by
  intro s' dH dHrev
  rw [show dHrev = -dH from omelyanDeltaH_rev U M_inv gradU ε lam L s, neg_neg,
    hamiltonian_momFlip, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add, ← Real.exp_add]
  have h1 : -hamiltonian U M_inv s + -dH = -hamiltonian U M_inv s' := by
    dsimp only [dH, omelyanDeltaH, s']; ring
  have h2 : -hamiltonian U M_inv s' + dH = -hamiltonian U M_inv s := by
    dsimp only [dH, omelyanDeltaH, s']; ring
  rw [h1, h2, min_comm]

/-- **Pointwise Hamiltonian MH Detailed Balance under Symmetric Divergence Guard `|ΔH| ≤ B`:**
Combining `omelyanMn2Rollout` (with frozen `lam`, e.g. `omelyanLambdaC`) with
`V010MamsGuard.symGuardAccept B` satisfies exact Boltzmann skew detailed balance. -/
theorem omelyanMn2Rollout_symGuard_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam B : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    let s' := omelyanMn2Rollout gradU M_inv ε lam L s
    let dH := omelyanDeltaH U M_inv gradU ε lam L s
    let dHrev := omelyanDeltaH U M_inv gradU ε lam L (momFlip s')
    Real.exp (-hamiltonian U M_inv s) * symGuardAccept B dH =
      Real.exp (-hamiltonian U M_inv (momFlip s')) * symGuardAccept B dHrev := by
  intro s' dH dHrev
  rw [show dHrev = -dH from omelyanDeltaH_rev U M_inv gradU ε lam L s,
    hamiltonian_momFlip, symGuardAccept_balance_ratio B dH, ← mul_assoc, ← Real.exp_add]
  have h1 : -hamiltonian U M_inv s + -dH = -hamiltonian U M_inv s' := by
    dsimp only [dH, omelyanDeltaH, s']; ring
  rw [h1]

/-- **Phase-Space Integral Skew Detailed Balance for Symmetrically-Guarded Omelyan-MN2:**
Combining volume preservation (`omelyanMn2Rollout_measurePreserving`), momentum-flip
time-reversibility (`omelyanMn2Rollout_reversible`), and `symGuardAccept_balance_ratio`, for
any measurable `U`, `gradU`, and test function `f : Phase × Phase → ℝ≥0∞`:
`∫⁻ s, exp(-H s) * α_sym(ΔH s) * f(s, Φ^L s) = ∫⁻ s, exp(-H s) * α_sym(ΔH s) * f(R (Φ^L s), R s)`.
Hence the accepted-move transition operator is exactly skew-reversible w.r.t. the canonical
Boltzmann measure `exp(-H(q, p)) dq dp`. -/
theorem omelyanMn2Rollout_symGuard_integral_balance {d : ℕ}
    (U : (Fin d → ℝ) → ℝ) (hU : Measurable U)
    (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU)
    (ε lam B : ℝ) (L : ℕ)
    (f : ((Fin d → ℝ) × (Fin d → ℝ)) → ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    let Φ := omelyanMn2Rollout gradU M_inv ε lam L
    let μ := (volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))
    let w : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.exp (-hamiltonian U M_inv s) *
        symGuardAccept B (omelyanDeltaH U M_inv gradU ε lam L s))
    ∫⁻ s, w s * f s (Φ s) ∂μ = ∫⁻ s, w s * f (momFlip (Φ s)) (momFlip s) ∂μ := by
  intro Φ μ w
  have hΦ_mp : MeasurePreserving Φ μ μ :=
    omelyanMn2Rollout_measurePreserving gradU hgrad M_inv ε lam L
  have hR_mp : MeasurePreserving (momFlip (d := d)) μ μ := momFlip_measurePreserving
  have hT_mp : MeasurePreserving (momFlip ∘ Φ) μ μ := hR_mp.comp hΦ_mp
  have hH_meas : Measurable (hamiltonian U M_inv) := by
    unfold hamiltonian
    have hM : Measurable (fun p : Fin d → ℝ => M_inv *ᵥ p) :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin M_inv)).measurable
    have hquad : Measurable (fun p : Fin d → ℝ => p ⬝ᵥ (M_inv *ᵥ p)) := by
      unfold dotProduct
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hM)
    exact (hU.comp measurable_fst).add (measurable_const.mul (hquad.comp measurable_snd))
  have hdH_meas : Measurable (omelyanDeltaH U M_inv gradU ε lam L) :=
    (hH_meas.comp hΦ_mp.measurable).sub hH_meas
  have hsym_meas : Measurable (symGuardAccept B) := by
    unfold symGuardAccept
    have hset : MeasurableSet {x : ℝ | |x| ≤ B} :=
      measurableSet_Iic.preimage continuous_abs.measurable
    exact Measurable.ite hset (measurable_const.min (Real.continuous_exp.measurable.comp measurable_neg))
      measurable_const
  have hw_meas : Measurable w :=
    ((Real.continuous_exp.measurable.comp hH_meas.neg).mul (hsym_meas.comp hdH_meas)).ennreal_ofReal
  have hg_meas : Measurable (fun s => w s * f (momFlip (Φ s)) (momFlip s)) :=
    hw_meas.mul (hf.comp ((hR_mp.measurable.comp hΦ_mp.measurable).prodMk hR_mp.measurable))
  rw [← hT_mp.lintegral_comp_emb ?_ (fun s => w s * f (momFlip (Φ s)) (momFlip s))]
  · refine lintegral_congr fun s => ?_
    simp only [Function.comp_apply]
    have hrev : Φ (momFlip (Φ s)) = momFlip s := by
      have h := omelyanMn2Rollout_reversible gradU M_inv ε lam L s
      calc
        Φ (momFlip (Φ s)) = momFlip (momFlip (Φ (momFlip (Φ s)))) := (momFlip_involutive _).symm
        _ = momFlip s := by rw [h]
    have hw_eq : w (momFlip (Φ s)) = w s := by
      dsimp only [w]
      congr 1
      exact (omelyanMn2Rollout_symGuard_detailed_balance U M_inv gradU ε lam B L s).symm
    rw [hw_eq, hrev, momFlip_involutive, momFlip_involutive]
  · -- `momFlip ∘ Φ` is a measurable involution, hence a `MeasurableEmbedding`
    have hinv : Function.LeftInverse (momFlip ∘ Φ) (momFlip ∘ Φ) := fun s =>
      omelyanMn2Rollout_reversible gradU M_inv ε lam L s
    exact (MeasurableEquiv.mk ⟨momFlip ∘ Φ, momFlip ∘ Φ, hinv, hinv⟩
      hT_mp.measurable hT_mp.measurable).measurableEmbedding

/-! ## Section 2: Warmup-Only Sharpness Gate Invariance (`C3-A3`: `ESS + ASIS` vs `WALNUTS`) -/

/-- Default production sharpness-gate threshold `7.5 = 15 / 2` on warmup `mean_f_lik_evals`. -/
def sharpnessGateThreshold : ℝ := 15 / 2

/-- Binary warmup-only sharpness gate: selects `ESS + ASIS` when `mean_f_lik_evals ≤ 7.5`,
otherwise selects `WALNUTS`. -/
def sharpnessGate (meanFLikEvals : ℝ) : Prop :=
  meanFLikEvals ≤ sharpnessGateThreshold

/-- Production kernel chosen strictly from frozen warmup pilot state `w : W` before
production sampling begins (zero dependence on production chain state `x : X`). -/
def warmupSelectedKernel {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (K_true K_false : Kernel X X) : Kernel X X :=
  if gate w then K_true else K_false

theorem warmupSelectedKernel_isMarkov {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (K_true K_false : Kernel X X) [IsMarkovKernel K_true] [IsMarkovKernel K_false] :
    IsMarkovKernel (warmupSelectedKernel gate w K_true K_false) := by
  unfold warmupSelectedKernel
  split_ifs <;> infer_instance

/-- **Warmup-Only Gate Stationarity Preservation:**
If both candidate kernels `K_true` and `K_false` leave `π` invariant, then freezing the choice
strictly from any warmup pilot summary `w : W` preserves exact `π`-stationarity in production. -/
theorem warmupSelectedKernel_invariant {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    π.bind (warmupSelectedKernel gate w K_true K_false) = π := by
  unfold warmupSelectedKernel
  split_ifs <;> assumption

/-- **`n`-Step Production Chain Invariance under Warmup-Only Kernel Selection:** -/
theorem warmupSelectedKernel_iter_invariant {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    ∀ n : ℕ, π.bind (iterKernel (warmupSelectedKernel gate w K_true K_false) n) = π
  | 0 => (SoundRewrite.refl π).sound
  | n + 1 => by
    change π.bind (warmupSelectedKernel gate w K_true K_false ∘ₖ
      iterKernel (warmupSelectedKernel gate w K_true K_false) n) = π
    have hcomp : ∀ (μ : Measure X) (K₂ K₁ : Kernel X X),
        μ.bind (K₂ ∘ₖ K₁) = (μ.bind K₁).bind K₂ := by
      intro μ K₂ K₁
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (K₂.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun x => Kernel.comp_apply' _ _ _ hs
    rw [hcomp, warmupSelectedKernel_iter_invariant gate w π K_true K_false hTrue hFalse n,
      warmupSelectedKernel_invariant gate w π K_true K_false hTrue hFalse]

theorem warmupSelectedKernel_soundRewrite {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    [IsMarkovKernel K_true] [IsMarkovKernel K_false]
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    SoundRewrite π π (warmupSelectedKernel gate w K_true K_false) where
  markov := warmupSelectedKernel_isMarkov gate w K_true K_false
  sound := warmupSelectedKernel_invariant gate w π K_true K_false hTrue hFalse

/-- **Concrete `C3-A3` Sharpness-Gate Invariance (`ESS + ASIS` vs `WALNUTS`):**
For any warmup pilot statistic `meanFLikEvals : ℝ`, selecting `asisInterweaveKernel T K_C K_NC`
when `meanFLikEvals ≤ 7.5` and `K_walnuts` otherwise preserves exact `πC`-stationarity for
every `n`-step production rollout whenever `K_C`, `K_NC` (via `T`), and `K_walnuts` are
invariant. -/
theorem essAsisSharpnessGate_invariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ X) (πC : Measure X) (πNC : Measure Y)
    (K_C K_walnuts : Kernel X X) (K_NC : Kernel Y Y)
    (hmap : πNC.map T = πC)
    (hinvC : πC.bind K_C = πC)
    (hinvNC : πNC.bind K_NC = πNC)
    (hinvW : πC.bind K_walnuts = πC)
    (meanFLikEvals : ℝ) [Decidable (sharpnessGate meanFLikEvals)] (n : ℕ) :
    let K_prod := if sharpnessGate meanFLikEvals
      then asisInterweaveKernel T K_C K_NC
      else K_walnuts
    πC.bind (iterKernel K_prod n) = πC := by
  intro K_prod
  have hinv_ess : πC.bind (asisInterweaveKernel T K_C K_NC) = πC :=
    asisInterweaveKernel_invariant T πC πNC K_C K_NC hmap hinvC hinvNC
  have hstep : πC.bind K_prod = πC := by
    dsimp only [K_prod]
    split_ifs <;> assumption
  induction n with
  | zero => exact (SoundRewrite.refl πC).sound
  | succ k ih =>
    change πC.bind (K_prod ∘ₖ iterKernel K_prod k) = πC
    have hcomp : πC.bind (K_prod ∘ₖ iterKernel K_prod k) =
        (πC.bind (iterKernel K_prod k)).bind K_prod := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (K_prod.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun x => Kernel.comp_apply' _ _ _ hs
    rw [hcomp, ih, hstep]

/-- **Negative Control — State-Dependent Kernel Switching Breaks Stationarity:**
Even when two transition matrices `K₁` (identity) and `K₂` (swap) on `Fin 2` are BOTH
strictly invariant for the uniform distribution `π = (1/2, 1/2)`, switching between `K₁`
and `K₂` based on the *current production state* (`K_switch 0 = K₁ 0`, `K_switch 1 = K₂ 1`)
destroys stationarity (`(π K_switch)(0) = 1 ≠ 1/2 = π(0)`). Thus state-dependent switching
can destroy stationarity even when both component kernels are `π`-invariant, whereas freezing
the `C3-A3` sharpness gate strictly from warmup pilot state before production is sufficient
to preserve `π`-stationarity under the stated invariance assumptions. -/
theorem stateDependentKernelSwitch_breaks_invariance :
    let π : Fin 2 → ℝ := fun _ => 1 / 2
    let K₁ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let K₂ : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
    let K_switch : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 then K₁ i j else K₂ i j
    (∀ j, ∑ i : Fin 2, π i * K₁ i j = π j) ∧
    (∀ j, ∑ i : Fin 2, π i * K₂ i j = π j) ∧
    (∑ i : Fin 2, π i * K_switch i 0 ≠ π 0) := by
  intro π K₁ K₂ K_switch
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [π, K₁, Fin.sum_univ_two]
  · intro j; fin_cases j <;> norm_num [π, K₂, Fin.sum_univ_two]
  · norm_num [π, K₁, K₂, K_switch, Fin.sum_univ_two]

end NumenomicsPPL

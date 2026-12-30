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
Statement-only comparator challenge for `NumenomicsPPL.V010OmelyanSymplectic`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Palindromic 5-Stage Omelyan–Mryglod–Folk (`MN2`) Integrator -/

def omelyanLambdaC : ℝ :=
  1931833275037836 / 10000000000000000

def kickStep {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1, s.2 - δ • gradU s.1)

def driftStep {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (s.1 + δ • (M_inv *ᵥ s.2), s.2)

def omelyanMn2Step {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  kickStep gradU (lam * ε)
    (driftStep M_inv (ε / 2)
      (kickStep gradU ((1 - 2 * lam) * ε)
        (driftStep M_inv (ε / 2)
          (kickStep gradU (lam * ε) s))))

def omelyanMn2Rollout {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => omelyanMn2Step gradU M_inv ε lam (omelyanMn2Rollout gradU M_inv ε lam L s)

theorem omelyanMn2_stage_weights (ε lam : ℝ) :
    lam * ε + (1 - 2 * lam) * ε + lam * ε = ε ∧ ε / 2 + ε / 2 = ε := by
  sorry

/-! ### 1.1 Exact Momentum-Flip Time-Reversibility -/

theorem kickStep_add {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ₁ δ₂ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    kickStep gradU δ₁ (kickStep gradU δ₂ s) = kickStep gradU (δ₁ + δ₂) s := by
  sorry

theorem kickStep_neg_cancel {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    kickStep gradU (-δ) (kickStep gradU δ s) = s := by
  sorry

theorem kickStep_momFlip_conj {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (kickStep gradU δ (momFlip s)) = kickStep gradU (-δ) s := by
  sorry

theorem driftStep_add {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ₁ δ₂ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    driftStep M_inv δ₁ (driftStep M_inv δ₂ s) = driftStep M_inv (δ₁ + δ₂) s := by
  sorry

theorem driftStep_neg_cancel {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    driftStep M_inv (-δ) (driftStep M_inv δ s) = s := by
  sorry

theorem driftStep_momFlip_conj {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (driftStep M_inv δ (momFlip s)) = driftStep M_inv (-δ) s := by
  sorry

theorem omelyanMn2Step_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (omelyanMn2Step gradU M_inv ε lam
      (momFlip (omelyanMn2Step gradU M_inv ε lam s))) = s := by
  sorry

theorem omelyanMn2Rollout_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      momFlip (omelyanMn2Rollout gradU M_inv ε lam L
        (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s))) = s := by
  sorry

theorem omelyanMn2Rollout_lambdaC_reversible {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    momFlip (omelyanMn2Rollout gradU M_inv ε omelyanLambdaC L
      (momFlip (omelyanMn2Rollout gradU M_inv ε omelyanLambdaC L s))) = s := by
  sorry

/-! ### 1.2 Exact Lebesgue Volume Preservation -/

theorem momFlip_measurePreserving {d : ℕ} :
    MeasurePreserving (momFlip (d := d))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

theorem kickStep_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU) (δ : ℝ) :
    MeasurePreserving (kickStep gradU δ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

theorem driftStep_measurePreserving {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    MeasurePreserving (driftStep M_inv δ)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

theorem omelyanMn2Step_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    MeasurePreserving (omelyanMn2Step gradU M_inv ε lam)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

theorem omelyanMn2Rollout_measurePreserving {d : ℕ}
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (hgrad : Measurable gradU)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (ε lam : ℝ) :
    ∀ L : ℕ,
      MeasurePreserving (omelyanMn2Rollout gradU M_inv ε lam L)
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
        ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))) := by
  sorry

/-! ### 1.3 Exact Canonical Symplectic 2-Form Preservation -/

def symplecticForm {d : ℕ} (v w : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1

def kickTangent {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)) -
      δ • ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))))

def driftTangent {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
      δ • ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M_inv)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))).prod
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))

theorem kickTangent_symplectic {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ = H) (δ : ℝ)
    (v w : (Fin d → ℝ) × (Fin d → ℝ)) :
    symplecticForm (kickTangent H δ v) (kickTangent H δ w) = symplecticForm v w := by
  sorry

theorem driftTangent_symplectic {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (hM : M_invᵀ = M_inv)
    (δ : ℝ) (v w : (Fin d → ℝ) × (Fin d → ℝ)) :
    symplecticForm (driftTangent M_inv δ v) (driftTangent M_inv δ w) = symplecticForm v w := by
  sorry

theorem kickStep_hasFDerivAt {d : ℕ} (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ))
    (hgrad : HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)) s.1) :
    HasFDerivAt (kickStep gradU δ) (kickTangent H δ) s := by
  sorry

theorem driftStep_hasFDerivAt {d : ℕ} (M_inv : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasFDerivAt (driftStep M_inv δ) (driftTangent M_inv δ) s := by
  sorry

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
  sorry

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
        ∀ v w, symplecticForm (dΦ v) (dΦ w) = symplecticForm v w := by
  sorry

/-! ### 1.4 Hamiltonian MH Detailed Balance with Symmetric `|ΔH| ≤ B` Divergence Guard -/

def hamiltonian {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  U s.1 + (1 / 2 : ℝ) * (s.2 ⬝ᵥ (M_inv *ᵥ s.2))

theorem hamiltonian_momFlip {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    hamiltonian U M_inv (momFlip s) = hamiltonian U M_inv s := by
  sorry

def omelyanDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  hamiltonian U M_inv (omelyanMn2Rollout gradU M_inv ε lam L s) - hamiltonian U M_inv s

theorem omelyanDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ) (M_inv : Matrix (Fin d) (Fin d) ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    omelyanDeltaH U M_inv gradU ε lam L (momFlip (omelyanMn2Rollout gradU M_inv ε lam L s)) =
      -omelyanDeltaH U M_inv gradU ε lam L s := by
  sorry

theorem omelyanMn2Rollout_mh_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    let s' := omelyanMn2Rollout gradU M_inv ε lam L s
    let dH := omelyanDeltaH U M_inv gradU ε lam L s
    let dHrev := omelyanDeltaH U M_inv gradU ε lam L (momFlip s')
    Real.exp (-hamiltonian U M_inv s) * min 1 (Real.exp (-dH)) =
      Real.exp (-hamiltonian U M_inv (momFlip s')) * min 1 (Real.exp (-dHrev)) := by
  sorry

theorem omelyanMn2Rollout_symGuard_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam B : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    let s' := omelyanMn2Rollout gradU M_inv ε lam L s
    let dH := omelyanDeltaH U M_inv gradU ε lam L s
    let dHrev := omelyanDeltaH U M_inv gradU ε lam L (momFlip s')
    Real.exp (-hamiltonian U M_inv s) * symGuardAccept B dH =
      Real.exp (-hamiltonian U M_inv (momFlip s')) * symGuardAccept B dHrev := by
  sorry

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
  sorry

/-! ## Section 2: Warmup-Only Sharpness Gate Invariance (`C3-A3`: `ESS + ASIS` vs `WALNUTS`) -/

def sharpnessGateThreshold : ℝ := 15 / 2

def sharpnessGate (meanFLikEvals : ℝ) : Prop :=
  meanFLikEvals ≤ sharpnessGateThreshold

def warmupSelectedKernel {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (K_true K_false : Kernel X X) : Kernel X X :=
  if gate w then K_true else K_false

theorem warmupSelectedKernel_isMarkov {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (K_true K_false : Kernel X X) [IsMarkovKernel K_true] [IsMarkovKernel K_false] :
    IsMarkovKernel (warmupSelectedKernel gate w K_true K_false) := by
  sorry

theorem warmupSelectedKernel_invariant {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    π.bind (warmupSelectedKernel gate w K_true K_false) = π := by
  sorry

theorem warmupSelectedKernel_iter_invariant {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    ∀ n : ℕ, π.bind (iterKernel (warmupSelectedKernel gate w K_true K_false) n) = π := by
  sorry

theorem warmupSelectedKernel_soundRewrite {W X : Type*} [MeasurableSpace X]
    (gate : W → Prop) [DecidablePred gate] (w : W)
    (π : Measure X) (K_true K_false : Kernel X X)
    [IsMarkovKernel K_true] [IsMarkovKernel K_false]
    (hTrue : π.bind K_true = π) (hFalse : π.bind K_false = π) :
    SoundRewrite π π (warmupSelectedKernel gate w K_true K_false) := by
  sorry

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
  sorry

theorem stateDependentKernelSwitch_breaks_invariance :
    let π : Fin 2 → ℝ := fun _ => 1 / 2
    let K₁ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let K₂ : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
    let K_switch : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 then K₁ i j else K₂ i j
    (∀ j, ∑ i : Fin 2, π i * K₁ i j = π j) ∧
    (∀ j, ∑ i : Fin 2, π i * K₂ i j = π j) ∧
    (∑ i : Fin 2, π i * K_switch i 0 ≠ π 0) := by
  sorry

end NumenomicsPPL

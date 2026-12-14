/-
  Cascade vNext — Phase 3 Wave 8 Batch U Frozen Specification
  ============================================================

  Langevin dynamics, HMC leapfrog, symplectic geometry & diffusion (U1–U8):
    U1: 1D Störmer–Verlet / leapfrog symplectic area preservation (det J = 1)
    U2: 1D leapfrog exact time-reversibility under momentum flip
    U3: 1D harmonic oscillator leapfrog exact modified Hamiltonian conservation
    U4: 1D Ornstein–Uhlenbeck exact stationary variance & geometric contraction
    U5: Unadjusted Langevin Algorithm (ULA) Gaussian asymptotic variance bias
    U6: MALA Gaussian log-acceptance ratio exact O(h) cancellation identity
    U7: 1D Gaussian Fisher (Hyvärinen) divergence nonnegativity & zero-iff-equal
    U8: 1D Gaussian Log-Sobolev Inequality exact equality for shifted Gaussians

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CascadeVNext.Phase3LangevinDiffusionSpec

/-- U1: 1D Störmer–Verlet / leapfrog symplectic area preservation.
The Jacobian of one leapfrog step factors into three unit-determinant shear matrices,
so its determinant is identically 1. -/
def LeapfrogSymplecticAreaPreservingProp : Prop :=
  ∀ (h g1 g2 : ℝ),
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(h / 2) * g1, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, h; 0, 1]
    let S2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(h / 2) * g2, 1]
    Matrix.det (S2 * D * S1) = 1

/-- U2: 1D leapfrog exact time-reversibility under momentum flip.
Applying momentum flip, one leapfrog step, and momentum flip is the exact inverse
of one leapfrog step. -/
def LeapfrogTimeReversibility1DProp : Prop :=
  ∀ (g : ℝ → ℝ) (h q p : ℝ),
    let step : ℝ × ℝ → ℝ × ℝ := fun ⟨q0, p0⟩ =>
      let ph := p0 - (h / 2) * g q0
      let q1 := q0 + h * ph
      (q1, ph - (h / 2) * g q1)
    let flip : ℝ × ℝ → ℝ × ℝ := fun ⟨q0, p0⟩ => (q0, -p0)
    flip (step (flip (step (q, p)))) = (q, p)

/-- U3: 1D harmonic oscillator leapfrog exact modified Hamiltonian conservation.
For `g(q) = ω² q`, the shadow Hamiltonian `H_mod(q, p) = (1/2) p² + (1/2) ω² (1 - h² ω²/4) q²`
is conserved identically by every leapfrog step. -/
def HarmonicOscillatorLeapfrogModifiedHamiltonianProp : Prop :=
  ∀ (ω h q p : ℝ),
    let ph : ℝ := p - (h / 2) * (ω ^ 2 * q)
    let q' : ℝ := q + h * ph
    let p' : ℝ := ph - (h / 2) * (ω ^ 2 * q')
    let hMod : ℝ → ℝ → ℝ := fun q0 p0 =>
      (1 / 2) * p0 ^ 2 + (1 / 2) * ω ^ 2 * (1 - h ^ 2 * ω ^ 2 / 4) * q0 ^ 2
    hMod q' p' = hMod q p

/-- U4: 1D Ornstein–Uhlenbeck exact stationary variance and geometric contraction. -/
def OuProcessStationaryVarianceExactProp : Prop :=
  ∀ (θ σ dt v0 : ℝ),
    0 < θ →
    0 < σ →
    0 < dt →
    let a : ℝ := Real.exp (-θ * dt)
    let vInf : ℝ := σ ^ 2 / (2 * θ)
    (0 < a ∧ a < 1) ∧
    (a ^ 2 * vInf + vInf * (1 - a ^ 2) = vInf) ∧
    (v0 ≠ vInf → |a ^ 2 * v0 + (1 - a ^ 2) * vInf - vInf| < |v0 - vInf|)

/-- U5: Unadjusted Langevin Algorithm (ULA) asymptotic variance bias on 1D Gaussian.
For target `N(0, 1/τ)` and step size `0 < h < 2/τ`, the stationary ULA variance is
`1 / (τ (1 - h τ / 2))`, strictly exceeding the true variance `1 / τ`. -/
def UlaGaussianAsymptoticBiasProp : Prop :=
  ∀ (τ h : ℝ),
    0 < τ →
    0 < h →
    h * τ < 2 →
    let a : ℝ := 1 - h * τ
    let vUla : ℝ := 2 * h / (1 - a ^ 2)
    vUla = 1 / (τ * (1 - h * τ / 2)) ∧
    1 / τ < vUla

/-- U6: MALA Gaussian log-acceptance ratio exact cancellation identity.
For `U(x) = (τ/2) x²`, the leading `O(1)` potential difference cancels exactly against
the MALA proposal ratio, leaving `-(h τ² / 4) (y² - x²)`. -/
def MalaGaussianLogAcceptanceErrorProp : Prop :=
  ∀ (τ h x y : ℝ),
    0 < h →
    let U : ℝ → ℝ := fun z => (τ / 2) * z ^ 2
    (-U y + U x) +
        (-(x - (1 - h * τ) * y) ^ 2 / (4 * h) + (y - (1 - h * τ) * x) ^ 2 / (4 * h)) =
      -(h * τ ^ 2 / 4) * (y ^ 2 - x ^ 2)

/-- U7: 1D Gaussian Fisher (Hyvärinen) divergence nonnegativity and zero-iff-equal. -/
def GaussianFisherDivergenceClosedFormProp : Prop :=
  ∀ (μ₁ μ₂ σ1Sq σ2Sq : ℝ),
    0 < σ1Sq →
    0 < σ2Sq →
    let fDiv : ℝ := ((μ₁ - μ₂) / σ2Sq) ^ 2 + (1 / σ1Sq - 1 / σ2Sq) ^ 2 * σ1Sq
    0 ≤ fDiv ∧ (fDiv = 0 ↔ μ₁ = μ₂ ∧ σ1Sq = σ2Sq)

/-- U8: 1D Gaussian Log-Sobolev Inequality exact equality for shifted Gaussians. -/
def GaussianLogSobolevShiftEqualityProp : Prop :=
  ∀ (μ σSq : ℝ),
    0 < σSq →
    let kl : ℝ := μ ^ 2 / (2 * σSq)
    let fisher : ℝ := (μ / σSq) ^ 2
    kl = (σSq / 2) * fisher ∧ 0 ≤ kl

end CascadeVNext.Phase3LangevinDiffusionSpec

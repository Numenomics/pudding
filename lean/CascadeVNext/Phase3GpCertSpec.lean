/-
  Cascade vNext — Phase 3 GP Marginalization & CertifiedCore Exterior Ceilings Spec
  ================================================================================

  FROZEN SPEC: Prover agents MUST NOT edit this file once audited.

  G1: Exact hyperparameter-dependent latent-Gaussian marginalization identity
      `Z(theta) = N(y; m(theta), k(theta) + sigma^2)`.
  G2: Exact 1-D Matérn-1/2 (Ornstein–Uhlenbeck) Markov / Kalman precision &
      stationary-covariance factorization.
  G3: Soundness of 1-D geometric-slab + exponential-tail exterior upper bound
      for T1 CertifiedCore evidence certification.
  G4: Soundness of 2-D quadrant exponential-tail majorization for T1 CertifiedCore.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3GpCertSpec

open MeasureTheory
open scoped BigOperators ENNReal

/-- G1: Exact marginalization identity for a hyperparameter-dependent latent-Gaussian
model `f ~ N(m, k)`, `y | f ~ N(f, sigma^2)` giving `Z = N(y; m, k + sigma^2)`. -/
def LatentGaussianMarginalIdentityProp : Prop :=
  ∀ (m k sigma y : ℝ),
    0 < k → 0 < sigma →
    (∫ f : ℝ,
      (Real.sqrt (2 * Real.pi * k))⁻¹ * Real.exp (-((f - m) ^ 2) / (2 * k)) *
      ((Real.sqrt (2 * Real.pi * sigma ^ 2))⁻¹ * Real.exp (-((y - f) ^ 2) / (2 * sigma ^ 2))))
    = (Real.sqrt (2 * Real.pi * (k + sigma ^ 2)))⁻¹ *
      Real.exp (-((y - m) ^ 2) / (2 * (k + sigma ^ 2)))

/-- G2: Exact 1-D Matérn-1/2 Markov / Kalman precision factorization and
stationary covariance invariance (`a = exp(-dt / ell)`, `q = alpha^2 * (1 - a^2)`). -/
def Matern12MarkovKalmanFactorizationProp : Prop :=
  ∀ (α ell dt f0 f1 : ℝ),
    0 < α → 0 < ell → 0 < dt →
    let a := Real.exp (-dt / ell)
    let q := α ^ 2 * (1 - a ^ 2)
    (0 < a ∧ a < 1 ∧ 0 < q) ∧
    (a ^ 2 * α ^ 2 + q = α ^ 2) ∧
    (f0 ^ 2 / α ^ 2 + (f1 - a * f0) ^ 2 / q =
      (f0 ^ 2 - 2 * a * f0 * f1 + f1 ^ 2) / q) ∧
    (α ^ 2 * q = α ^ 2 * α ^ 2 - (a * α ^ 2) ^ 2)

/-- G3: Soundness of 1-D geometric-slab + exponential-tail exterior upper bound. -/
def GeometricSlabExteriorTail1dProp : Prop :=
  ∀ (K : ℕ) (s : Fin (K + 1) → ℝ) (g : ℝ → ℝ) (U : Fin K → ℝ) (gK α : ℝ),
    (∀ i : Fin K, s i.castSucc ≤ s i.succ) →
    Measurable g →
    (∀ i : Fin K, ∀ x ∈ Set.Icc (s i.castSucc) (s i.succ), g x ≤ U i) →
    0 < α →
    (∀ x, s (Fin.last K) ≤ x → g x ≤ gK - α * (x - s (Fin.last K))) →
    (∫⁻ x in Set.Ici (s 0), ENNReal.ofReal (Real.exp (g x))) ≤
      ENNReal.ofReal ((∑ i : Fin K, (s i.succ - s i.castSucc) * Real.exp (U i)) +
        Real.exp gK / α)

/-- G4: Soundness of 2-D quadrant exponential-tail majorization. -/
def QuadrantExponentialTail2dProp : Prop :=
  ∀ (pi_tilde : ℝ × ℝ → ℝ) (C α β Rx Ry : ℝ),
    Measurable pi_tilde →
    0 ≤ C → 0 < α → 0 < β →
    (∀ x y, Rx ≤ x → Ry ≤ y → pi_tilde (x, y) ≤ C * Real.exp (-α * (x - Rx) - β * (y - Ry))) →
    (∫⁻ p in Set.Ici Rx ×ˢ Set.Ici Ry, ENNReal.ofReal (pi_tilde p)) ≤
      ENNReal.ofReal (C / (α * β))

end CascadeVNext.Phase3GpCertSpec

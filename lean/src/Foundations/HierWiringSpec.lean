/-
  Cascade vNext — Phase 3 Hierarchical Wiring & ASIS Composition Frozen Specification
  ==================================================================================

  Exact mathematical invariants of the wired hierarchical mechanisms (`hier.rs`, `target.rs`,
  `tce.rs`, `stationary.rs`):
    HW1: Two-parent location-scale `FunnelTransform` exact global bijection (arbitrary signed `a`)
    HW2: Composed `FunnelTransform ∘ FrozenTransform` exact additive log-Jacobian
    HW3: Composed diffeomorphism pushforward `π`-invariance and evidence invariance
    HW4: Finite-state `π`-invariance of ASIS-interwoven HMC/NUTS kernel composition
    HW5: `FunnelTransform`-mapped ASIS Jacobian-corrected MH detailed balance
    HW6: Helmert orthogonalization `Qᵀ * Q = 1` norm/variance preservation
    HW7: Zero-magic-number Bonferroni `F(1, N - 2)` statistic nonnegativity & monotonicity

  FROZEN SPEC: Prover agents MUST NOT edit this file once registered.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3HierWiringSpec

open Real MeasureTheory Matrix
open scoped BigOperators ENNReal

/-- HW1: Exact global bijection for the 2-parent location-scale `FunnelTransform`
`x_c = c + β_p * z_p + β_μ * (z_μ - m_μ) + exp(a * (z_p - m_p)) * z_c`
with arbitrary signed/unclipped `a : ℝ` (including `a < 0` and `|a| > 1`). -/
def TwoParentFunnelBijectionProp : Prop :=
  ∀ (c β_p β_μ a m_p m_μ z_p z_μ z_c x_c : ℝ),
    let fwd := c + β_p * z_p + β_μ * (z_μ - m_μ) + Real.exp (a * (z_p - m_p)) * z_c
    let inv := Real.exp (-(a * (z_p - m_p))) * (x_c - c - β_p * z_p - β_μ * (z_μ - m_μ))
    (Real.exp (-(a * (z_p - m_p))) * (fwd - c - β_p * z_p - β_μ * (z_μ - m_μ)) = z_c) ∧
    (c + β_p * z_p + β_μ * (z_μ - m_μ) + Real.exp (a * (z_p - m_p)) * inv = x_c)

/-- HW2: Exact additive log-Jacobian for composing `FunnelTransform` (`F`) with
`FrozenTransform` (`T`): `log (jF * jT) = log jF + log jT` whenever `0 < jF` and `0 < jT`. -/
def ComposedFunnelAffineLogJacobianProp : Prop :=
  ∀ (jF jT : ℝ), 0 < jF → 0 < jT →
    Real.log (jF * jT) = Real.log jF + Real.log jT

/-- HW3: Exact pushforward `π`-invariance and evidence invariance under the composition
`F ∘ T` of two `C¹` bijections `T, F : (Fin d → ℝ) → (Fin d → ℝ)`. -/
def ComposedFunnelEvidenceInvarianceProp : Prop :=
  ∀ {d : ℕ}
    (T F : (Fin d → ℝ) → (Fin d → ℝ))
    (DT DF : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)),
    Function.Injective T → Function.Surjective T →
    Function.Injective F → Function.Surjective F →
    (∀ u, HasFDerivWithinAt T (DT u) Set.univ u) →
    (∀ z, HasFDerivWithinAt F (DF z) Set.univ z) →
    ∀ (p : (Fin d → ℝ) → ℝ≥0∞),
      (∫⁻ u, ENNReal.ofReal |(LinearMap.det (DT u : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| *
          (ENNReal.ofReal |(LinearMap.det (DF (T u) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| *
            p (F (T u))) ∂volume)
        = ∫⁻ x, p x ∂volume

/-- HW4: Finite-state `π`-invariance of ASIS-interwoven HMC/NUTS kernel composition:
if `K_hmc` and `K_asis` are each `π`-invariant, then `(K_hmc ∘ K_asis)` is `π`-invariant. -/
def AsisKernelCompositionInvariantProp : Prop :=
  ∀ {n : ℕ} (pi : Fin n → ℝ) (K_hmc K_asis : Fin n → Fin n → ℝ),
    (∀ y, (∑ z, pi z * K_hmc z y) = pi y) →
    (∀ x, (∑ y, pi y * K_asis y x) = pi x) →
    ∀ x, (∑ z, pi z * (∑ y, K_hmc z y * K_asis y x)) = pi x

/-- HW5: Exact detailed balance of `FunnelTransform`-mapped ASIS MH move with positive
target densities `pi_z, pi_z' > 0`, positive transform Jacobians `j_z, j_z' > 0`, and
positive ASIS scale factors `τ_J, τ_J' > 0`. -/
def FunnelMappedAsisDetailedBalanceProp : Prop :=
  ∀ (pi_z pi_z' j_z j_z' τ_J τ_J' : ℝ),
    0 < pi_z → 0 < pi_z' → 0 < j_z → 0 < j_z' → 0 < τ_J → 0 < τ_J' →
    let p_x := pi_z / j_z
    let p_x' := pi_z' / j_z'
    p_x * min 1 ((p_x' * τ_J') / (p_x * τ_J)) * τ_J =
      p_x' * min 1 ((p_x * τ_J) / (p_x' * τ_J')) * τ_J'

/-- HW6: Helmert orthogonalization (`Qᵀ * Q = 1`) preserves Euclidean squared norm
`∑ i, (Q *ᵥ z) i ^ 2 = ∑ i, z i ^ 2`. -/
def HelmertOrthogonalNormPreservingProp : Prop :=
  ∀ {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ),
    Qᵀ * Q = 1 →
    (∑ i, (Q *ᵥ z) i ^ 2) = ∑ i, z i ^ 2

/-- HW7: Zero-magic-number `F(1, N - 2)` statistic nonnegativity and monotonicity in `R²`:
for `N ≥ 2` and `0 ≤ R₁² ≤ R₂² < 1`, `0 ≤ (N - 2) * R₁² / (1 - R₁²) ≤ (N - 2) * R₂² / (1 - R₂²)`. -/
def BonferroniFGateMonotoneProp : Prop :=
  ∀ (N : ℕ) (r1 r2 : ℝ),
    2 ≤ N → 0 ≤ r1 → r1 ≤ r2 → r2 < 1 →
    0 ≤ ((N : ℝ) - 2) * r1 / (1 - r1) ∧
    ((N : ℝ) - 2) * r1 / (1 - r1) ≤ ((N : ℝ) - 2) * r2 / (1 - r2)

end CascadeVNext.Phase3HierWiringSpec

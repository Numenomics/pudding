/-
  Cascade vNext — Phase 3 High-D BNN Optimization Spec
  ===================================================

  FROZEN SPEC: Prover agents MUST NOT edit this file once audited.

  H1: Pure `ℕ` parameter-count arithmetic comparing a count `N` against the
      `d*(d+1)/2` free entries of a symmetric `d x d` matrix (`2 <= d`).
  H2: Exact algebraic equivalence of centered-column sufficient-statistic funnel regression
      (residual variance identity and shift-invariant centered log-residual covariance).
  H3: Strict positive-definiteness of `LowRankDiagMetric` via orthogonal projection
      decomposition (Bessel/Pythagorean identity in `D`-whitened coordinates).
  H4: Exact `pi`-invariance of mixture / multi-basin parallel kernel (`PooledNuts`
      round-robin across `B` symmetric modes).
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Cascade.Phase3HighDBnnSpec

open scoped BigOperators

/-- H1: Pure `ℕ` parameter-count / DOF counting arithmetic for a symmetric `d × d` matrix
(`2 ≤ d`): `N < d * (d + 1) / 2 → 2 * N < d * (d + 1)` and `N ≤ d → N < d * (d + 1) / 2`.
(Pure `ℕ` DOF counting only; does not formalize sample covariance matrices or statistical
underdetermination.) -/
def DenseCovParamCountArithProp : Prop :=
  ∀ (d N : ℕ), 2 ≤ d →
    (N < d * (d + 1) / 2 → 2 * N < d * (d + 1)) ∧
    (N ≤ d → N < d * (d + 1) / 2)

/-- H2: Exact algebraic equivalence of centered-column sufficient-statistic funnel
regression (`sum c_s = 0` gives exact residual variance and shift-invariant covariance). -/
def CenteredFunnelSufficientStatsProp : Prop :=
  ∀ (N : ℕ) (c_j c_s y : Fin N → ℝ) (beta y0 y_bar : ℝ),
    (∑ k : Fin N, c_s k) = 0 →
    ((∑ k : Fin N, c_s k * c_j k) = beta * (∑ k : Fin N, c_s k ^ 2) →
      (∑ k : Fin N, (c_j k - beta * c_s k) ^ 2) =
        (∑ k : Fin N, c_j k ^ 2) - beta * (∑ k : Fin N, c_s k * c_j k)) ∧
    ((∑ k : Fin N, c_s k * ((y k - y0) - (y_bar - y0))) =
      ∑ k : Fin N, c_s k * y k)

/-- H3: Strict positive-definiteness of `LowRankDiagMetric` quadratic form
`p^T M^{-1} p = ||v||^2 + sum_m (lam_m - 1) <u_m, v>^2 > 0` for `v_i = sqrt(d_i) p_i`
when `d_i > 0`, `lam_m > 0`, and `{u_m}` is orthonormal. -/
def LowRankDiagSpdProp : Prop :=
  ∀ (d r : ℕ) (diag : Fin d → ℝ) (u : Fin r → Fin d → ℝ) (lam : Fin r → ℝ) (p : Fin d → ℝ),
    (∀ i : Fin d, 0 < diag i) →
    (∀ m : Fin r, 0 < lam m) →
    (∀ m : Fin r, (∑ i : Fin d, u m i ^ 2) = 1) →
    (∀ m₁ m₂ : Fin r, m₁ ≠ m₂ → (∑ i : Fin d, u m₁ i * u m₂ i) = 0) →
    (∃ i : Fin d, p i ≠ 0) →
    let v : Fin d → ℝ := fun i => Real.sqrt (diag i) * p i
    0 < (∑ i : Fin d, v i ^ 2) +
        ∑ m : Fin r, (lam m - 1) * (∑ i : Fin d, u m i * v i) ^ 2

/-- H4: Exact `pi`-invariance of a convex mixture of `B` `pi`-invariant kernels
(covering round-robin / multi-basin parallel `PooledNuts` chains). -/
def HighDSymT2MixtureInvarianceProp : Prop :=
  ∀ {α : Type} (B : ℕ) (w : Fin B → ℝ) (K : Fin B → (α → ℝ) → (α → ℝ))
    (π : (α → ℝ) → ℝ),
    (∑ b : Fin B, w b) = 1 →
    (∀ (g : Fin B → α → ℝ), π (fun x => ∑ b : Fin B, w b * g b x) = ∑ b : Fin B, w b * π (g b)) →
    (∀ b : Fin B, ∀ f : α → ℝ, π (K b f) = π f) →
    ∀ f : α → ℝ, π (fun x => ∑ b : Fin B, w b * K b f x) = π f

end Cascade.Phase3HighDBnnSpec

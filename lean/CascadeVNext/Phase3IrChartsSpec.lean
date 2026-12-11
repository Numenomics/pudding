/-
  Cascade vNext — Phase 3 IR Charts & Crossed Plates Frozen Specification
  =======================================================================

  Formalizes the exact mathematical invariants of `numenomics-ir/src/planner/charts.rs`
  and `numenomics-ir/src/graph/structure.rs::detect_plate_families`:

    IC1: Intercept-collapse chart d_k = c_k - b_0 (exact bijection & unit Jacobian log|det J| = 0)
    IC2: Prior-only marginalization of b_0 after intercept-collapse
    RC1: hmetad ratio chart (d', log M) -> (log d', log meta_d') (exact bijection & log|det J| = u_0)
    PNC1: Analytical partial non-centering chart lambda* (exact bijection & log|det J| = sum_j (lam_j s + beta_j))
    CP1: Conditional independence factorization of crossed plate families (subject block given item block)

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3IrChartsSpec

open scoped BigOperators
open MeasureTheory

/-- IC1: Intercept-collapse chart `(b0, c) ↦ (b0, fun k => c k - b0)` is an exact global
bijection on `ℝ × (Fin K → ℝ)` with unit lower-triangular Jacobian (`det J = 1`, `log |det J| = 0`). -/
def InterceptCollapseBijectionAndUnitJacobianProp : Prop :=
  ∀ {K : ℕ} (b0 : ℝ) (c d : Fin K → ℝ),
    let fwd : ℝ × (Fin K → ℝ) → ℝ × (Fin K → ℝ) := fun p => (p.1, fun k => p.2 k - p.1)
    let inv : ℝ × (Fin K → ℝ) → ℝ × (Fin K → ℝ) := fun p => (p.1, fun k => p.2 k + p.1)
    let J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = j then (1 : ℝ)
        else if (i : ℕ) > 0 ∧ (j : ℕ) = 0 then (1 : ℝ)
        else 0
    (inv (fwd (b0, c)) = (b0, c)) ∧
    (fwd (inv (b0, d)) = (b0, d)) ∧
    (J.det = 1 ∧ Real.log |J.det| = 0)

/-- IC2: When `b0` is prior-only (`p_prior b0 * p_lik d`) with a normalized prior
`∫ b0, p_prior b0 = 1`, `b0` marginalizes out exactly. -/
def InterceptCollapsePriorMarginalizationProp : Prop :=
  ∀ (p_prior : ℝ → ℝ) (p_lik_d : ℝ),
    Integrable p_prior volume →
    (∫ b0, p_prior b0 ∂volume = 1) →
    (∫ b0, p_prior b0 * p_lik_d ∂volume) = p_lik_d

/-- RC1: `hmetad` ratio chart `(d', logM) ↦ (log d', log d' + logM)` is an exact bijection
between `{ d' > 0 } × ℝ` and `ℝ × ℝ` with exact triangular Jacobian `det J = exp u0 > 0`
and `log |det J| = u0`. -/
def RatioChartBijectionAndJacobianProp : Prop :=
  ∀ (d' logM u0 u1 : ℝ),
    let fwd : ℝ × ℝ → ℝ × ℝ := fun p => (Real.log p.1, Real.log p.1 + p.2)
    let inv : ℝ × ℝ → ℝ × ℝ := fun u => (Real.exp u.1, u.2 - u.1)
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp u0, 0; -1, 1]
    (0 < d' → inv (fwd (d', logM)) = (d', logM)) ∧
    (0 < (inv (u0, u1)).1 ∧ fwd (inv (u0, u1)) = (u0, u1)) ∧
    (0 < J.det ∧ J.det = Real.exp u0 ∧ Real.log |J.det| = u0)

/-- PNC1: Analytical partial non-centering chart `lambda*` is an exact global bijection
with exact diagonal/triangular Jacobian `∏ j, exp (lam j * s + beta j) > 0` and
`log |det J| = ∑ j, (lam j * s + beta j)`. -/
def PartialNonCenterBijectionAndJacobianProp : Prop :=
  ∀ {J : ℕ} (loc_off loc_w s mu theta u : ℝ) (lam beta : Fin J → ℝ),
    (∀ j : Fin J,
      let fwd : ℝ → ℝ := fun th => Real.exp (-(lam j * s + beta j)) * (th - loc_off - loc_w * mu)
      let inv : ℝ → ℝ := fun uj => loc_off + loc_w * mu + Real.exp (lam j * s + beta j) * uj
      inv (fwd theta) = theta ∧ fwd (inv u) = u) ∧
    (0 < ∏ j : Fin J, Real.exp (lam j * s + beta j)) ∧
    Real.log |∏ j : Fin J, Real.exp (lam j * s + beta j)| = ∑ j : Fin J, (lam j * s + beta j)

/-- CP1: Conditional independence factorization of crossed plate families:
given globals `g` and item effects `v`, the joint density factors as a constant in `(g, v)`
times a product over subject instances `i : Fin I` (and symmetrically for items given subjects). -/
def CrossedPlateConditionalIndependenceProp : Prop :=
  ∀ {I J : ℕ} (logPriorG : ℝ) (logPriorU : Fin I → ℝ) (logPriorV : Fin J → ℝ)
    (logLik : Fin I → Fin J → ℝ),
    let logPi : ℝ :=
      logPriorG + (∑ i : Fin I, logPriorU i) + (∑ j : Fin J, logPriorV j) +
        (∑ i : Fin I, ∑ j : Fin J, logLik i j)
    (Real.exp logPi =
      Real.exp (logPriorG + ∑ j : Fin J, logPriorV j) *
        ∏ i : Fin I, Real.exp (logPriorU i + ∑ j : Fin J, logLik i j)) ∧
    (Real.exp logPi =
      Real.exp (logPriorG + ∑ i : Fin I, logPriorU i) *
        ∏ j : Fin J, Real.exp (logPriorV j + ∑ i : Fin I, logLik i j))

end CascadeVNext.Phase3IrChartsSpec

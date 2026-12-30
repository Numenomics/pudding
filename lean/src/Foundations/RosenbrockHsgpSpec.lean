import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cascade vNext Phase 3 — Rosenbrock 20D Quadratic Shear & HSGP Reverse Adjoint (Frozen Spec)

Four `Prop` targets formalizing the mathematical invariants of the
`rosenbrock_20d` and `motorcycle_hsgp` fixes in `numenomics-algo` and `numenomics-ir`:

1. `rosenbrock_shear_flattening_exact`:
   For any `b > 0` and whitening scale `s > 0` with `s^2 = 2 * b`, the mode-centered
   quadratic shear `w_o = z_o / s + z_e^2` maps the Rosenbrock valley log-density
   `-0.5 * z_e^2 - b * (w_o - z_e^2)^2` identically to the isotropic Gaussian
   `-0.5 * (z_e^2 + z_o^2)`.
2. `rosenbrock_multi_pair_kernel_dim_bound`:
   Rank-nullity lower bound on `ℝ^{2K}`: for any `r × (2K)` real matrix `M` with
   `r < 2 * K`, the kernel of `M.mulVecLin` has dimension at least `2 * K - r > 0`
   and contains a nonzero vector `v` with `M.mulVec v = 0`.
3. `rosenbrock_multi_pair_shear_bijection`:
   On `K` pairs `(Fin K → ℝ × ℝ)`, the componentwise quadratic shear
   `T c (z_e, z_o) = (z_e, z_o + c * z_e^2)` is a global bijection with explicit
   inverse `T_inv c (w_e, w_o) = (w_e, w_o - c * w_e^2)`.
4. `hsgp_per_row_log_var_deriv`:
   For the heteroscedastic per-row log-variance marginal term
   `f(lv) = -0.5 * lv - 0.5 * exp(-lv) * q`, its exact derivative is
   `f'(lv) = -0.5 + 0.5 * exp(-lv) * q`, matching `MarginalAdjoint::try_slot_grads`.
-/

noncomputable section

open Real

namespace Cascade.Phase3RosenbrockHsgpSpec

/-- 1. Exact Rosenbrock valley flattening under whitened quadratic shear. -/
def rosenbrock_shear_flattening_exact : Prop :=
  ∀ (b s z_e z_o : ℝ),
    0 < b → 0 < s → s ^ 2 = 2 * b →
    -(1 / 2 : ℝ) * z_e ^ 2 - b * ((z_o / s + z_e ^ 2) - z_e ^ 2) ^ 2 =
      -(1 / 2 : ℝ) * (z_e ^ 2 + z_o ^ 2)

/-- 2. Rank-nullity kernel dimension bound on `ℝ^{2K}`: any `r × (2K)` real matrix `M`
with `r < 2 * K` has `dim(ker M) ≥ 2 * K - r > 0` and admits a nonzero vector
`v : Fin (2 * K) → ℝ` satisfying `M.mulVec v = 0`. -/
def rosenbrock_multi_pair_kernel_dim_bound : Prop :=
  ∀ (K r : ℕ) (M : Matrix (Fin r) (Fin (2 * K)) ℝ),
    r < 2 * K →
    2 * K - r ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) ∧
    ∃ v : Fin (2 * K) → ℝ, v ≠ 0 ∧ M.mulVec v = 0

/-- 3. Multi-pair quadratic shear is a global bijection on `Fin K → ℝ × ℝ`. -/
def rosenbrock_multi_pair_shear_bijection : Prop :=
  ∀ (K : ℕ) (c : Fin K → ℝ),
    let T : (Fin K → ℝ × ℝ) → (Fin K → ℝ × ℝ) :=
      fun z k => ((z k).1, (z k).2 + c k * (z k).1 ^ 2)
    let T_inv : (Fin K → ℝ × ℝ) → (Fin K → ℝ × ℝ) :=
      fun w k => ((w k).1, (w k).2 - c k * (w k).1 ^ 2)
    (∀ z, T_inv (T z) = z) ∧ (∀ w, T (T_inv w) = w)

/-- 4. Exact derivative of the heteroscedastic per-row log-variance marginal term. -/
def hsgp_per_row_log_var_deriv : Prop :=
  ∀ (q lv : ℝ),
    HasDerivAt
      (fun x : ℝ => -(1 / 2 : ℝ) * x - (1 / 2 : ℝ) * Real.exp (-x) * q)
      (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-lv) * q)
      lv

end Cascade.Phase3RosenbrockHsgpSpec

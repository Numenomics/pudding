import CascadeVNext.Phase3RosenbrockHsgpSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Rosenbrock 20D Quadratic Shear & HSGP Reverse Adjoint (Proofs)

Proofs of the four frozen targets in `Phase3RosenbrockHsgpSpec`.
-/

noncomputable section

open Real

namespace CascadeVNext.Phase3RosenbrockHsgp

theorem rosenbrock_shear_flattening_exact :
    CascadeVNext.Phase3RosenbrockHsgpSpec.rosenbrock_shear_flattening_exact := by
  intro b s z_e z_o _hb hs hs2
  have hne : s ≠ 0 := ne_of_gt hs
  have hsub : z_o / s + z_e ^ 2 - z_e ^ 2 = z_o / s := by ring
  rw [hsub]
  have hsq : (z_o / s) ^ 2 = z_o ^ 2 / s ^ 2 := by ring
  rw [hsq, hs2]
  field_simp [hne]
  ring

theorem rosenbrock_multi_pair_rank_bound :
    CascadeVNext.Phase3RosenbrockHsgpSpec.rosenbrock_multi_pair_rank_bound := by
  intro K r hr
  omega

theorem rosenbrock_multi_pair_shear_bijection :
    CascadeVNext.Phase3RosenbrockHsgpSpec.rosenbrock_multi_pair_shear_bijection := by
  intro K c
  constructor
  · intro z
    funext k
    ext <;> simp [sub_eq_add_neg]
  · intro w
    funext k
    ext <;> simp

theorem hsgp_per_row_log_var_deriv :
    CascadeVNext.Phase3RosenbrockHsgpSpec.hsgp_per_row_log_var_deriv := by
  intro q lv
  have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) lv := by
    simpa using (hasDerivAt_id lv).const_mul (-(1 / 2 : ℝ))
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) lv := (hasDerivAt_id lv).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-lv) * (-1)) lv :=
    (Real.hasDerivAt_exp (-lv)).comp lv hneg
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x) * q)
      ((1 / 2 : ℝ) * (Real.exp (-lv) * (-1)) * q) lv :=
    (hexp.const_mul (1 / 2 : ℝ)).mul_const q
  have hcomb := h1.sub h2
  convert hcomb using 1
  ring

end CascadeVNext.Phase3RosenbrockHsgp

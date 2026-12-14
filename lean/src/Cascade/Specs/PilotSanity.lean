import Cascade.Specs.PilotSpec

/-!
# Anti-vacuity witnesses

The main theorems quantify over plans that satisfy `FunnelTransform.Valid`,
`QuadraticShear.Valid`, `FrozenTransform.Valid`, `Dplr.Pos` and `MixtureValid`.
This file shows that each of these preconditions holds for a non-trivial plan, so
none of the main theorems is vacuously true.

* `T_nc`: one funnel child (coordinate 2) with scale parent 1 in the `B > 0`
  branch, plus a location parent 0 in `R \ {p(i)}`.
* `T_qtm`: rank-2 shear with a non-zero coefficient `q₁₀`.
* `T_aff`: a non-identity dense `S`.
-/

noncomputable section

namespace Cascade.Sanity

open Cascade

/-- The funnel child `θ₂ = μ̂(θ₀) + σ(θ₁) u₂`, with `B = e⁰ > 0`. -/
def child : FunnelChild 3 :=
  { childIdx := 2, parentIdx := 1, alpha := 1, anchorC := 0, logA := 0, logB := some 0,
    locOffset := 0, locParents := [(0, 1 / 2, 0)] }

def funnel : FunnelTransform 3 := ⟨[0, 1, 2], [child]⟩

theorem funnel_valid : funnel.Valid where
  order_nodup := by decide
  order_complete := by decide
  children_nodup := by simp [FunnelTransform.childIdxs, funnel]
  parent_before := by
    intro ch hch
    simp only [funnel, List.mem_singleton] at hch
    subst hch
    decide
  loc_in_R := by
    intro ch hch e he
    simp only [funnel, List.mem_singleton] at hch
    subst hch
    simp only [child, List.mem_singleton] at he
    subst he
    simp [FunnelTransform.childIdxs, funnel, child]
  R_before_C := by
    intro i j hi hj
    simp only [FunnelTransform.childIdxs, funnel, child, List.map_cons, List.map_nil,
      List.mem_singleton] at hi hj
    subst hj
    fin_cases i <;> simp_all <;> decide

theorem funnel_nontrivial : funnel.children ≠ [] ∧ child.logB.isSome := by
  simp [funnel, child]

/-- Rank-2 shear on the first two coordinates of `ℝ³`, `S(v)₁ = v₁ + 3 v₀²`. -/
def Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

def shear : QuadraticShear 3 := ⟨2, Q, [(1, 0, 3)]⟩

theorem shear_valid : shear.Valid where
  orthonormal := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [shear, Q, Fin.sum_univ_three, Matrix.one_apply]
  strictly_lower := by
    intro e he
    rw [List.mem_singleton.mp he]
    decide

/-- A non-identity whitening `S = diag(2, 1, 1)`. -/
def S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]

def frozen : FrozenTransform 3 := ⟨funnel, 0, S, shear⟩

theorem frozen_valid : frozen.Valid where
  funnel := funnel_valid
  S_det_ne := by simp [frozen, S, Matrix.det_diagonal, Fin.prod_univ_three]
  shear := shear_valid

/-- A DPLR operator satisfying the builder's positivity preconditions, in every dimension `d`
and rank `k`. -/
theorem dplr_pos (d k : ℕ) (V : Matrix (Fin d) (Fin k) ℝ) :
    (⟨fun _ => 1, 2, fun _ => 3, V⟩ : Dplr d k).Pos where
  dInvSqrt_pos := fun _ => one_pos
  bulk_pos := by norm_num
  ritz_pos := fun _ => by norm_num

/-- Two charts with unequal weights: a mixture with `K = 2`, valid in every dimension `d`. -/
def charts (d : ℕ) : Fin 2 → Chart d := ![⟨0, 1, 1 / 4⟩, ⟨1, Matrix.diagonal fun _ => 2, 3 / 4⟩]

theorem charts_valid (d : ℕ) : MixtureValid (charts d) where
  weight_pos := by intro k; fin_cases k <;> norm_num [charts]
  weight_sum := by simp [charts, Fin.sum_univ_two]; norm_num
  det_ne := by intro k; fin_cases k <;> simp [charts, Matrix.det_diagonal]

end Cascade.Sanity

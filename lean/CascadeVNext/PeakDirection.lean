import Std

/-!
For two common-shape radial components, assume the whitened score at r u
has the form a u + b δ with u unit. Write c = ⟨u,δ⟩. The following
identities check the coordinate algebra over rationals, assuming the
dot products have already been expanded by bilinearity. They do not
establish this score model, convergence, or numerical stability.
-/
namespace CascadeVNext.PeakDirection

def tangent (a b c u δ : Rat) := a*u + b*δ - (a + b*c)*u

theorem transverse (a b c u δ : Rat) :
    tangent a b c u δ = b * (δ - c*u) := by
  unfold tangent
  grind

/-- D = ‖δ‖². The product of b and ⟨t,δ⟩ equals ‖t‖². -/
theorem dot_identity (b c D : Rat) :
    b * (b * (D - c*c)) = b^2 * (D - 2*c*c + c^2) := by
  grind

/-- One coordinate of (u uᵀ + t tᵀ/‖t‖²) δ. We only divide by
the squared tangent norm q, which must be nonzero. -/
theorem fixed (a b c u δ s q : Rat) (h : b*s = q) (hq : q ≠ 0) :
    c*u + tangent a b c u δ * s / q = δ := by
  rw [transverse, show b * (δ - c*u) * s = (δ - c*u) * q by grind]
  rw [Rat.mul_div_cancel hq]
  grind

/-- The implementation adds weighted projections before normalization.
A common fixed vector is scaled by the sum of the weights. -/
theorem weighted (planes : List (Rat × Rat)) (δ : Rat)
    (h : ∀ p ∈ planes, p.2 = δ) :
    (planes.map (fun p => p.1 * p.2)).sum =
      (planes.map Prod.fst).sum * δ := by
  induction planes with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h p (by simp), ih (by intro x hx; exact h x (by simp [hx]))]
    grind

/-- In dimension two the plane from u=e₁, t=e₂ fixes both coordinate
vectors. Even many such observations cannot give a unique top axis. -/
def project (x y : Rat) : Rat × Rat := (1*x + 0*y, 0*x + 1*y)

theorem nonunique :
    project 1 0 = (1,0) ∧ project 0 1 = (0,1) ∧ project 1 0 ≠ project 0 1 := by
  decide +kernel

end CascadeVNext.PeakDirection

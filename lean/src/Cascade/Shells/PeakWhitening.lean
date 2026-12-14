import Std

/-!
Post-study extension to PeakDirection.lean. Whiten at a stationary point
of two decreasing radial profiles with a common shape matrix.

A is that precision in the transformed coordinates, w the transformed
center separation, v = A w. At a stationary point the Hessian calculation
in the working note gives I = α A + β v vᵀ. This file checks the
consequences over rationals after that analytic step. Each lowercase
input for a vector denotes an arbitrary coordinate of that vector.
-/
namespace CascadeVNext.PeakWhitening

/-- The two offsets from a critical point are collinear. Here the
weighted offsets satisfy a x + b y = 0, with y - x = w. -/
theorem centers (a b x y w : Rat) (h : a*x + b*y = 0) (hw : y - x = w) :
    (a+b)*x = -b*w ∧ (a+b)*y = a*w := by
  constructor <;> grind

/-- Apply the whitened Hessian identity to w. Here s = ⟨v,w⟩. -/
theorem axis (α β s v w : Rat) (h : α*v + β*s*v = w) :
    w = (α + β*s)*v := by
  grind

/-- Write m = (A u)ᵢ and t = ⟨v,u⟩. The score is a combination of
A u and v. Multiplying by α avoids a field division. -/
theorem score (α β t m u v a b : Rat) (h : α*m + β*t*v = u) :
    α*(a*m + b*v) = a*u + (α*b - a*β*t)*v := by
  grind

/-- Example with distinct curvatures along and across the axis. The
identity holds even though A does not preserve every direction. -/
theorem anisotropic :
    let A : Rat → Rat → Rat × Rat := fun x y => (x/2, y)
    (A 1 1).1 ≠ (A 1 1).2 ∧
      (∀ x y : Rat, (A x y).1 + 2*(x/2)*(1/2) = x ∧ (A x y).2 = y) := by
  dsimp
  constructor
  · decide +kernel
  · intro x y
    constructor <;> grind

end CascadeVNext.PeakWhitening

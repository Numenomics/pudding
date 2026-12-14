import Std

/-!
Scalar algebra of the conditional HMC pullback (018). Repeat the transverse
term per coordinate. The real chain rule, exponentials and the log-volume
derivative are analytic premises. No numerical or mixing claim.
-/
namespace CascadeVNext.WarpForce

def warp (a z c s : Rat) := c * (a*a - 1) + s*z

theorem unshift (a z c s : Rat) :
    warp a z c s - c*(a*a - 1) = s*z := by
  unfold warp
  grind

/-- Assuming ds = g*s*da, verify the tangent and adjoint pair including
the slope g of the log scale, once per transverse coordinate. -/
theorem adjoint (a z c s g b da dz : Rat) :
    b * (2*c*a*da + g*s*da*z + s*dz) + g*da =
      (b*(2*c*a + g*s*z) + g)*da + (s*b)*dz := by
  grind

/-- Add one transverse contribution to the accumulated driver force.
The initial accumulator is the direct driver component of H Lᵀ ∇log p. -/
theorem accumulate (a z c s g b da dz acc work : Rat)
    (ih : work = acc * da) :
    work + b * (2*c*a*da + g*s*da*z + s*dz) + g*da =
      (acc + b*(2*c*a + g*s*z) + g)*da + s*b*dz := by
  grind

/-- Central symmetry can null the entire direction statistic even if
multiple transverse widths vary with the squared driver values. -/
theorem blind (coord radiusSq d : Rat) :
    coord*(radiusSq-d-2) + (-coord)*(radiusSq-d-2) = 0 := by
  grind

/-- On a standardized Gaussian latent target, forgetting the volume
would leave a nonzero constant driver force at the latent origin. -/
theorem missing_volume (width g grad : Rat) (h : grad + width*g = 0) :
    grad = -(width*g) := by
  grind

end CascadeVNext.WarpForce

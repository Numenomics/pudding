import Std

/-!
For a log density with Gaussian slices normal to a fixed covector a,
the gradient along a tangent line is affine plus a quadratic multiple
of a. This file begins after expanding the gradient. It tests a proposed
way to find a without scanning coordinate axes. No root search, sampling
or differentiability theorem is assumed to have been verified.
-/

namespace CascadeVNext.FiberNormal

/-- Component of the score at signed distance parameter s. The last
term is entirely normal to the slice. -/
def component (b c a k s : Rat) : Rat := b + c*s + a*k*s^2

def diff (g : Rat → Rat) (h : Rat) : Rat := g h + g (-h) - 2*g 0

theorem signal (b c a k h : Rat) :
    diff (component b c a k) h = 2*h^2*k*a := by
  unfold diff component
  grind

/-- At a true tangent, the same factor scales every coordinate of
the normal. This also covers a vanishing signal. -/
theorem parallel (b c a b' c' a' k h : Rat) :
    a' * diff (component b c a k) h = a * diff (component b' c' a' k) h := by
  rw [signal, signal]
  grind

/-- For log density −(t²+y²+t²y²)/2 − t⁴/4, the y slices at fixed t
are Gaussian. These are the two gradient coordinates. -/
def gt (t y : Rat) : Rat := -t * (1+y^2) - t^3
def gy (t y : Rat) : Rat := -y * (1+t^2)

def dt (t y u v : Rat) := diff (fun s => gt (t+s*u) (y+s*v)) 1
def dy (t y u v : Rat) := diff (fun s => gy (t+s*u) (y+s*v)) 1

/-- Odd directional test for the line with direction (u,v). -/
def test (t y u v : Rat) := u * dt t y u v + v * dy t y u v

theorem cubic (t y u v : Rat) :
    test t y u v = -6*u*(t*(u^2+v^2)+y*u*v) := by
  unfold test dt dy diff gt gy
  grind

/-- At this anchor the only roots for nonzero directions are tangent. -/
theorem good_anchor (u v : Rat) (positive : 0 < u^2 + v^2)
    (root : test 1 0 u v = 0) : u = 0 := by
  rw [cubic] at root
  have hn : u^2 + v^2 ≠ 0 := by grind
  have h : u * (u^2 + v^2) = 0 := by grind
  exact (Rat.mul_eq_zero.mp h).resolve_right hn

/-- At another anchor a non-tangent root yields the wrong nonzero
normal (6,3). One zero of the scalar test cannot certify a direction. -/
theorem false_normal :
    test 1 (5/2) 1 (-2) = 0 ∧ dt 1 (5/2) 1 (-2) = 6 ∧ dy 1 (5/2) 1 (-2) = 3 := by
  decide +kernel

/-- At the origin every direction is a root and none supplies a normal. -/
theorem flat_anchor (u v : Rat) : dt 0 0 u v = 0 ∧ dy 0 0 u v = 0 := by
  unfold dt dy diff gt gy
  constructor <;> grind

end CascadeVNext.FiberNormal

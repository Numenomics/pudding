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

/-- For this polynomial, checking the same proposed tangent at two
linearly independent anchors suffices. Subtract the equations to
eliminate the term in u*v. The surviving coefficient is a determinant. -/
theorem two_anchors (t y t' y' u v : Rat)
    (independent : t*y' - t'*y ≠ 0) (positive : 0 < u^2 + v^2)
    (first : test t y u v = 0) (second : test t' y' u v = 0) : u = 0 := by
  have eliminate :
      y'*test t y u v - y*test t' y' u v =
        -6*(t*y' - t'*y)*(u*(u^2+v^2)) := by
    rw [cubic, cubic]
    grind
  have zero : -6*(t*y' - t'*y)*(u*(u^2+v^2)) = 0 := by
    rw [← eliminate, first, second]
    grind
  have factor : -6*(t*y' - t'*y) ≠ 0 := by
    intro h
    exact independent ((Rat.mul_eq_zero.mp h).resolve_left (by decide +kernel))
  have rest := (Rat.mul_eq_zero.mp zero).resolve_left factor
  exact (Rat.mul_eq_zero.mp rest).resolve_right (by grind)

/-- Two distinct but collinear anchors can both supply the same false
direction. Repeating the test with just a different radius can fail. -/
theorem collinear_anchors :
    test 2 5 1 (-2) = 0 ∧ dt 2 5 1 (-2) = 12 ∧ dy 2 5 1 (-2) = 6 := by
  decide +kernel

/-- In a two-dimensional plane the directional contraction is odd
whenever the vector signal is even. This is the endpoint sign rule. -/
theorem opposite_sign (u v a b : Rat) :
    (-u)*a + (-v)*b = -(u*a + v*b) := by grind

theorem signal_even (g : Rat → Rat) (h : Rat) : diff g (-h) = diff g h := by
  unfold diff
  rw [Rat.neg_neg]
  grind

end CascadeVNext.FiberNormal

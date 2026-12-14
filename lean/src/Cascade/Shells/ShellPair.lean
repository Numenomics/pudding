import Std

/-!
Collapsing a base-measure-preserving pair. The two values on each orbit
are unnormalized target-to-base ratios. Compare one independent proposal
on the quotient to independent proposals on the original space.
-/
namespace CascadeVNext.ShellPair

/-- Four equally weighted orientations of two base pairs. -/
def ordinary (a b c d : Rat) :=
  (min a c + min a d + min b c + min b d)/4

def paired (a b c d : Rat) := min ((a+b)/2) ((c+d)/2)

/-- Summing out the pair sign cannot decrease stationary acceptance per
proposal. With two target calls it cannot improve acceptance per call. -/
theorem sandwich (a b c d : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ordinary a b c d ≤ paired a b c d ∧
    paired a b c d ≤ 2 * ordinary a b c d := by
  unfold ordinary paired
  simp only [Rat.min_def]
  grind

/-- A missing half of the support attains the upper factor of two. -/
theorem sharp (a : Rat) (ha : 0 ≤ a) :
    paired a 0 a 0 = 2 * ordinary a 0 a 0 := by
  unfold paired ordinary
  simp only [Rat.min_def]
  grind

/-- No improvement if both orientations have equal weight. -/
theorem invariant (a b : Rat) :
    paired a a b b = ordinary a a b b := by
  unfold paired ordinary
  simp only [Rat.min_def]
  grind

/-- Assume the current and proposed orbit acceptances a and b balance,
and the two conditional selectors p and q reproduce the corresponding
oriented masses x and y. Resampling the sign on an accepted move gives
the correct off-orbit fluxes for those two points. -/
theorem lift_balance (old new x y a b p q : Rat)
    (ox : old*p = x) (ny : new*q = y) (balance : old*a = new*b) :
    x*a*q = y*b*p := by
  rw [← ox, ← ny]
  grind

/-- Conditional expectation over the two signs gives the oriented
integral contribution. Avoids division at zero-mass orbits. -/
theorem integrate (x y p q f g : Rat) (hx : (x+y)*p = x) (hy : (x+y)*q = y) :
    (x+y)*(p*f+q*g) = x*f + y*g := by
  grind

/-- The variance discarded by integrating the sign is nonnegative. -/
theorem sign_variance (p q f g : Rat) (norm : p+q = 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ p*f^2 + q*g^2 - (p*f+q*g)^2 := by
  have sq : 0 ≤ (f-g)*(f-g) := by
    by_cases h : 0 ≤ f-g
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(f-g) := by grind
      have := Rat.mul_nonneg h' h'
      grind
  have nonneg := Rat.mul_nonneg (Rat.mul_nonneg hp hq) sq
  have h : q = 1-p := by grind
  subst q
  grind

end CascadeVNext.ShellPair

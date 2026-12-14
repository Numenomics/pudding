import Std

/-!
Exact algebra for the six gradient samples in cascade-next's
transport/conditional.rs (exponential_axis). The line model and the
orthogonality of the computed residual are hypotheses.
-/
namespace CascadeVNext.ExponentialAxis

/-- Coefficients of one gradient component along the sampled line. -/
structure Component where
  a : Rat
  b : Rat
  c : Rat
  e : Rat
  f : Rat

def sample (p : Component) (r : Rat) (k : Nat) : Rat :=
  p.a + k * p.b + r ^ k * (p.c + k * p.e + (k : Rat) ^ 2 * p.f)

def diff (p : Component) (r : Rat) (k : Nat) : Rat :=
  sample p r k - 2 * sample p r (k + 1) + sample p r (k + 2)

theorem recurrence (p : Component) (r : Rat) :
    diff p r 3 - 3 * r * diff p r 2 + 3 * r ^ 2 * diff p r 1 -
      r ^ 3 * diff p r 0 = 0 := by
  unfold diff sample
  grind

/-- The factor is common to every coordinate and vanishes at r = 0 or 1. -/
theorem recover (p : Component) (r : Rat) :
    diff p r 2 - 2 * r * diff p r 1 + r * r * diff p r 0 =
      2 * r ^ 2 * (r - 1) ^ 2 * p.f := by
  unfold diff sample
  grind

/-- Pair each gradient component with the corresponding entry of h. -/
def projected (xs : List (Component × Rat)) (r : Rat) (k : Nat) : Rat :=
  (xs.map fun (p, h) => diff p r k * h).sum

theorem projected_recurrence (xs : List (Component × Rat)) (r : Rat) :
    projected xs r 3 - 3 * r * projected xs r 2 + 3 * r ^ 2 * projected xs r 1 -
      r ^ 3 * projected xs r 0 = 0 := by
  induction xs with
  | nil => simp [projected]; grind
  | cons x xs ih =>
    obtain ⟨p, h⟩ := x
    simp only [projected, List.map_cons, List.sum_cons] at *
    have := recurrence p r
    grind

theorem projection_ratio (xs : List (Component × Rat)) (r : Rat)
    (h₀ : projected xs r 0 = 0) (h₁ : projected xs r 1 = 0)
    (hne : projected xs r 2 ≠ 0) :
    projected xs r 3 / (3 * projected xs r 2) = r := by
  have := projected_recurrence xs r
  rw [h₀, h₁] at this
  grind

/-- Substitute the estimated ratio into the final coordinate calculation. -/
theorem exponential_axis (xs : List (Component × Rat)) (r : Rat)
    (h₀ : projected xs r 0 = 0) (h₁ : projected xs r 1 = 0)
    (hne : projected xs r 2 ≠ 0) (p : Component) :
    let q := projected xs r 3 / (3 * projected xs r 2)
    diff p r 2 - 2 * q * diff p r 1 + q * q * diff p r 0 =
      2 * r ^ 2 * (r - 1) ^ 2 * p.f := by
  rw [projection_ratio xs r h₀ h₁ hne]
  exact recover p r

end CascadeVNext.ExponentialAxis

import Std

/-!
Finite algebra for subtracting the independent MH proposal average, round 017.
See CASCADE.md for the stationary Markov and integrability arguments. In the
lag theorem the caller supplies the covariance sequence and one-step identity.
-/

namespace CascadeVNext.ProposalLag

/-- Pair the two orientations of a move with the same accepted flux w.
The terms on the right integrate to ⟨f, (I-P)g⟩. -/
theorem flux (p q w fx fy gx gy : Rat) :
    fy * (w * gy + (p - w) * gx) + fx * (w * gx + (q - w) * gy) -
      (p * fy * gx + q * fx * gy) =
      w * fx * (gx - gy) + w * fy * (gy - gx) := by
  grind

/-- First n terms, indexed from zero. -/
def total (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total a n + a n

/-- Covariance with all proposals up to and including output t. -/
theorem output (c lag : Nat → Rat) (h : ∀ k, lag k = c k - c (k+1)) (t : Nat) :
    total lag t = c 0 - c t := by
  induction t with
  | zero => simp [total] <;> grind
  | succ t ih =>
    rw [total, ih, h]
    grind

/-- The covariance of two *sums* over the entire run. -/
theorem paired_sums (c lag : Nat → Rat) (h : ∀ k, lag k = c k - c (k+1)) (n : Nat) :
    total (fun t => total lag (t+1)) n =
      n * c 0 - total (fun k => c (k+1)) n := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih =>
    rw [total, ih, output c lag h, total]
    simp
    grind

/-- At fixed n the unit coefficient increases variance exactly when this
quantity is positive. Both sides are on the sum scale. -/
theorem unit_change (n vq vp tail : Rat) :
    n * vq - 2 * (n * vp - tail) = n * (vq - 2 * vp) + 2 * tail := by
  grind

/-- Stationary two-state example. Target mass 1/10 and proposal mass 9/10
on state one, so both variances are 9/100. The other eigenvalue is 8/9.
The unit coefficient hurts at n=1 but helps at n=16. -/
def covariance (k : Nat) : Rat := 9/100 * (8/9 : Rat)^k

def change (n : Nat) : Rat :=
  n * (9/100 : Rat) - 2 * (n * covariance 0 - total (fun k => covariance (k+1)) n)

theorem short_run : change 1 = 7/100 := by decide +kernel
theorem longer_run : change 16 < 0 := by decide +kernel

end CascadeVNext.ProposalLag

import Std

/-!
Experiment 007, one final independent Metropolis–Hastings move per lane.
See [ensemble.rs](../../../numenomics/crates/cascade-next/src/transport/ensemble.rs).

Use strictly positive Bernoulli target and proposal masses (0 < p, q < 1)
and a nonnegative proposal table of total mass one. The algebraic marginal
identity only needs freshness and the indicated row sums. The first coordinate
is the lane of interest (transpose the table for the other lane). Its fresh
acceptance uniform is independent of the incumbents and both proposals.

This exact rational model assumes the proposal marginal. It verifies neither
the Haar construction nor continuous MH nor floating-point behavior.
-/
namespace CascadeVNext.Ensemble

def mass (p : Rat) (x : Bool) : Rat := if x then p else 1 - p

def sum₂ (f : Bool → Rat) : Rat := f false + f true

/-- Probability of ending at z given incumbent x and proposal y. -/
def move (p q : Rat) (x y z : Bool) : Rat :=
  let a := min 1 ((mass p y * mass q x) / (mass p x * mass q y))
  (if y = z then a else 0) + (if x = z then 1 - a else 0)

def independentMH (p q : Rat) (x z : Bool) : Rat :=
  sum₂ fun y => mass q y * move p q x y z

abbrev Table := Bool → Bool → Rat

/-- The conditional proposal table given incumbents x and w is always J.
Summing out the other proposal v recovers every entry of the one-lane kernel. -/
theorem marginal (p q : Rat) (conditional : Bool → Bool → Table) (J : Table)
    (fresh : ∀ x w, conditional x w = J)
    (rows : ∀ y, sum₂ (J y) = mass q y) (x w z : Bool) :
    (sum₂ fun y => sum₂ fun v => conditional x w y v * move p q x y z) =
      independentMH p q x z := by
  rw [fresh]
  unfold independentMH
  simp only [sum₂, ← Rat.add_mul]
  simp only [sum₂] at rows
  rw [rows, rows]

/-- Both lanes receive the same fresh fair bit. -/
def shared (y v : Bool) : Rat := if y = v then 1 / 2 else 0

theorem shared_marginals (y : Bool) :
    sum₂ (shared y) = mass (1 / 2) y ∧
    sum₂ (fun v => shared v y) = mass (1 / 2) y := by
  cases y <;> decide +kernel

/-- Start with independent fair incumbents and use fair targets and proposals.
Both moves always accept, so (true, false) loses its entire product mass. -/
theorem product_not_stationary :
    (sum₂ fun x => sum₂ fun w => mass (1 / 2) x * mass (1 / 2) w *
      (sum₂ fun y => sum₂ fun v => shared y v *
        move (1 / 2) (1 / 2) x y true * move (1 / 2) (1 / 2) w v false)) ≠
      mass (1 / 2) true * mass (1 / 2) false := by
  decide +kernel

end CascadeVNext.Ensemble

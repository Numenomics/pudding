import Std

/-!
Stationary independence Metropolis flow for a frozen density tilt.
Relative to the base law, w denotes unnormalized target density and h
denotes normalized proposal density. The common base pair mass and target
normalization are omitted. These rational identities do not assert that a
pilot estimates a probability law accurately, or that a chain has mixed.
-/

namespace CascadeVNext.ShellFlow

private theorem pair_le {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := by grind

def accepted (f b : Rat) := min f b
def rejected (f b : Rat) := f - accepted f b
def discrepancy (f b : Rat) := max (f - b) (b - f)

theorem balance (f b : Rat) : accepted f b = accepted b f := by
  unfold accepted
  simp only [Rat.min_def]
  grind

/-- Adding both orientations converts the two rejected masses to a
single absolute difference. No division at a zero flow is required. -/
theorem symmetric_loss (f b : Rat) :
    rejected f b + rejected b f = discrepancy f b := by
  unfold rejected accepted discrepancy
  simp only [Rat.min_def, Rat.max_def]
  grind

/-- Only rejections contribute to the unit-coefficient correction.
The symmetric pair loss gives its uncentered second moment. -/
theorem correction_loss (wx wy hx hy fx fy : Rat) :
    rejected (wx*hy) (wy*hx) * (fx-fy)^2 +
    rejected (wy*hx) (wx*hy) * (fy-fx)^2 =
    discrepancy (wx*hy) (wy*hx) * (fx-fy)^2 := by
  rw [← symmetric_loss]
  grind

/-- A proposal retaining an ε fraction of the base density retains at
least that fraction of each accepted off-diagonal base flow. -/
theorem protected_flow (wx wy hx hy ε : Rat)
    (x : 0 ≤ wx) (y : 0 ≤ wy) (ax : ε ≤ hx) (ay : ε ≤ hy) (e : 0 ≤ ε) :
    ε * accepted wx wy ≤ accepted (wx*hy) (wy*hx) := by
  have p := Rat.mul_le_mul_of_nonneg_left ay x
  have q := Rat.mul_le_mul_of_nonneg_left ax y
  by_cases h : wx ≤ wy
  · have u := Rat.mul_le_mul_of_nonneg_left h e
    unfold accepted
    simp only [Rat.min_def]
    grind
  · have u := Rat.mul_le_mul_of_nonneg_left (show wy ≤ wx by grind) e
    unfold accepted
    simp only [Rat.min_def]
    grind

theorem upper_pos (a b : Rat) : a - b ≤ discrepancy a b := by
  unfold discrepancy
  simp only [Rat.max_def]
  grind

theorem upper_neg (a b : Rat) : b - a ≤ discrepancy a b := by
  unfold discrepancy
  simp only [Rat.max_def]
  grind

/-- Pairwise convexity in the forward and backward flows, which are
linear in the vector of mixture probabilities. -/
theorem convex (f b g c t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) :
    discrepancy (t*f + (1-t)*g) (t*b + (1-t)*c) ≤
      t * discrepancy f b + (1-t) * discrepancy g c := by
  have u : 0 ≤ 1-t := by grind
  have p := Rat.mul_le_mul_of_nonneg_left (upper_pos f b) lo
  have q := Rat.mul_le_mul_of_nonneg_left (upper_pos g c) u
  have p' := Rat.mul_le_mul_of_nonneg_left (upper_neg f b) lo
  have q' := Rat.mul_le_mul_of_nonneg_left (upper_neg g c) u
  have h := pair_le p q
  have h' := pair_le p' q'
  conv => lhs; unfold discrepancy
  simp only [Rat.max_def]
  grind

/-- Each pair of pilot points stores the two flows at each endpoint
of a proposed mixture update and a symmetric nonnegative loss weight. -/
structure Pair where
  f : Rat
  b : Rat
  g : Rat
  c : Rat
  weight : Rat
  valid : 0 ≤ weight

def cost (t : Rat) (p : Pair) :=
  p.weight * discrepancy (t*p.f+(1-t)*p.g) (t*p.b+(1-t)*p.c)

def loss (pairs : List Pair) (t : Rat) := (pairs.map (cost t)).sum

theorem pilot_convex (pairs : List Pair) (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) :
    loss pairs t ≤ t * loss pairs 1 + (1-t) * loss pairs 0 := by
  unfold loss
  induction pairs with
  | nil => simp <;> decide +kernel
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := Rat.mul_le_mul_of_nonneg_left (convex p.f p.b p.g p.c t lo hi) p.valid
    have both := pair_le h ih
    generalize (ps.map (cost t)).sum = middle at *
    generalize (ps.map (cost 1)).sum = left at *
    generalize (ps.map (cost 0)).sum = right at *
    unfold cost
    have sub : (1:Rat) - 0 = 1 := by decide +kernel
    simp only [Rat.one_mul, Rat.sub_self, Rat.zero_mul, Rat.add_zero, sub, Rat.zero_add]
    grind

/-- In a binary radius × direction example, every radius has one high
and one low angular weight. The orientation swaps between radii.
The mean of the two proposal tilts is one. Keeping only pairs going
from high to low already gives a lower bound on total rejection. -/
def cross (δ a b : Rat) := rejected ((1+δ)*b) ((1-δ)*a)

theorem angular_floor (a b δ : Rat) (norm : a+b = 2) :
    8*δ ≤ cross δ a a + cross δ a b + cross δ b a + cross δ b b := by
  have aux (x y : Rat) : (1+δ)*y - (1-δ)*x ≤ cross δ x y := by
    unfold cross rejected accepted
    simp only [Rat.min_def]
    grind
  have aa := aux a a
  have ab := aux a b
  have ba := aux b a
  have bb := aux b b
  have h : b = 2-a := by grind
  subst b
  grind

/-- For an untilted proposal the four high-to-low pairs each reject
mass 2δ. All remaining orientations reject zero. -/
theorem floor_attained (δ : Rat) (pos : 0 ≤ δ) :
    cross δ 1 1 = 2*δ ∧ cross (-δ) 1 1 = 0 ∧
    rejected (1+δ) (1+δ) = 0 ∧ rejected (1-δ) (1-δ) = 0 := by
  unfold cross rejected accepted
  simp only [Rat.min_def]
  grind

end CascadeVNext.ShellFlow

import Std

/-!
Interval decisions for a fixed Gaussian-reversible proposal in transformed
coordinates. All values are finite rational log scores. The true residual
includes the transport Jacobian and reference term. Enclosing it, enclosing
log U, and proving reversibility are separate obligations.
-/
namespace CascadeVNext.ResidualBounds

structure Enclosure where
  lo : Rat
  hi : Rat

def Enclosure.contains (i : Enclosure) (x : Rat) : Prop := i.lo ≤ x ∧ x ≤ i.hi

def decideMove (old next coin : Enclosure) : Option Bool :=
  if coin.hi < next.lo - old.hi then some true
  else if next.hi - old.lo ≤ coin.lo then some false
  else none

/-- A uniform in (0,1) has a negative log, so the log ratio need not be
clipped at zero. Equality uses the strict convention of the actual kernel. -/
theorem decided (old next coin : Enclosure) (r s u : Rat)
    (hr : old.contains r) (hs : next.contains s) (hu : coin.contains u)
    (neg : u < 0) (b : Bool) (h : decideMove old next coin = some b) :
    (b = true ↔ u < min 0 (s - r)) := by
  unfold Enclosure.contains at hr hs hu
  unfold decideMove at h
  simp only [Rat.min_def]
  grind

/-- If the intervals overlap, either decision can be consistent with them. -/
example :
    let old : Enclosure := ⟨0, 0⟩
    let next : Enclosure := ⟨-2, 0⟩
    let coin : Enclosure := ⟨-1, -1⟩
    decideMove old next coin = none ∧ next.contains (-2) ∧ next.contains 0 ∧
      (¬ (-1 : Rat) < -2 - 0) ∧ (-1 : Rat) < 0 - 0 := by
  dsimp only [Enclosure.contains, decideMove]
  grind

/-- A posterior truncated to a box with missing probability p has mean m
for the statistic inside it. The omitted integral t is on the full posterior
scale. The caller supplies absolute bounds on both m and t. -/
theorem truncation (p m t M A : Rat)
    (hp : 0 ≤ p) (inside : -M ≤ m ∧ m ≤ M) (outside : -A ≤ t ∧ t ≤ A) :
    let difference := (1-p)*m + t - m;
    -(A+p*M) ≤ difference ∧ difference ≤ A+p*M := by
  have lower : 0 ≤ p*(m+M) := by
    exact Rat.mul_nonneg hp (by grind)
  have upper : 0 ≤ p*(M-m) := by
    exact Rat.mul_nonneg hp (by grind)
  grind

/-- At one location under a nonnegative envelope H, a uniform height v
below the floor needs no target evaluation. The remaining accepted
heights have length p - L. This is a pointwise test, not a way to infer
the floor from an observed cell mass. -/
theorem split_height (L p H v : Rat) (_hL : 0 ≤ L) (hp : L ≤ p) (hH : p ≤ H)
    (_hv : 0 ≤ v) (_hvH : v ≤ H) :
    0 ≤ p - L ∧ p - L ≤ H - L ∧
      (v < p ↔ v < L ∨ (L ≤ v ∧ v - L < p - L)) := by
  grind

/-- For a fixed reference mean m, the unit-coefficient control is m
on accepted proposals. Only rejections contribute to the difference.
This needs a proposal with the specified mean on every step. -/
theorem rejection_correction (accept : Bool) (x y m : Rat) :
    (if accept then y else x) - (y - m) =
      m + (if accept then 0 else x - y) := by
  cases accept <;> simp <;> grind

end CascadeVNext.ResidualBounds

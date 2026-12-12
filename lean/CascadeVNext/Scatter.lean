import Std

/-!
For a centered n by d matrix X with XᵀX = λI, the matrix P = XXᵀ/λ
is a symmetric idempotent and kills the all-ones vector. Its i-th row p
sums to zero, with squared length pᵢ. Then ‖eᵢ − 1/n − p‖² ≥ 0 implies
pᵢ ≤ 1 − 1/n. The following finite proof uses expanded row identities.
It does not assume the numerical iteration converges to such a matrix.
-/
namespace CascadeVNext.Scatter

/-- (indicator for i, corresponding entry of the projector row). -/
abbrev Entry := Rat × Rat

def slack (q : Rat) (e : Entry) := (e.1 - q - e.2)^2

theorem expand (xs : List Entry) (q : Rat) :
    (xs.map (slack q)).sum =
    (xs.map (fun x => x.1^2)).sum - 2*q*(xs.map Prod.fst).sum +
    (xs.map (fun _ => q^2)).sum - 2*(xs.map (fun x => x.1*x.2)).sum +
    2*q*(xs.map Prod.snd).sum + (xs.map (fun x => x.2^2)).sum := by
  induction xs with
  | nil => simp <;> decide +kernel
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold slack
    grind

theorem nonnegative (xs : List Entry) (q : Rat) :
    0 ≤ (xs.map (slack q)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Rat.add_nonneg _ ih
    unfold slack
    generalize x.1 - q - x.2 = a
    by_cases h : 0 ≤ a
    · have hp := Rat.mul_nonneg h h
      grind
    · have hn : 0 ≤ -a := by grind
      have hp := Rat.mul_nonneg hn hn
      grind

/-- q is 1/n, h is the normalized squared radius of row i. -/
theorem leverage (xs : List Entry) (q h : Rat)
    (one : (xs.map Prod.fst).sum = 1)
    (unit : (xs.map (fun x => x.1^2)).sum = 1)
    (constant : (xs.map (fun _ => q^2)).sum = q)
    (centered : (xs.map Prod.snd).sum = 0)
    (diagonal : (xs.map (fun x => x.1*x.2)).sum = h)
    (projector : (xs.map (fun x => x.2^2)).sum = h) :
    h ≤ 1 - q := by
  have hn := nonnegative xs q
  rw [expand, one, unit, constant, centered, diagonal, projector] at hn
  grind

/-- With lengths 100,1,1,1,1 in three dimensions the large row violates
the necessary bound even before considering the implementation. -/
theorem outlier : (3 * 100^2 / (100^2 + 4) : Rat) > 1 - 1/5 := by
  decide +kernel

/-- Even a direction chosen from all radii has a fair marginal after an
independent common random reflection. This is the one-dimensional case. -/
theorem random_reflection (orientation : Bool) (f : Bool → Rat) :
    (f orientation + f (!orientation)) / 2 = (f true + f false) / 2 := by
  cases orientation <;> simp <;> grind

end CascadeVNext.Scatter

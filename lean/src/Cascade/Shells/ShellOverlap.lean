import Std

/-!
For finite probability tables the stationary acceptance of an independence
proposal is the overlap of two product laws. Prove a two-sided bound without
division, including zero atoms. Continuous integration is separate.
-/
namespace CascadeVNext.ShellOverlap

structure Atom where
  p : Rat
  q : Rat
  hp : 0 ≤ p
  hq : 0 ≤ q

def common (x : Atom) := min x.p x.q
def flow (x y : Atom) := min (x.p*y.q) (x.q*y.p)
def overlap (xs : List Atom) := (xs.map common).sum
def row (x : Atom) (ys : List Atom) := (ys.map (flow x)).sum
def accepted (xs ys : List Atom) := (xs.map (fun x => row x ys)).sum

private theorem combine {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := by grind

private theorem mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a*c ≤ b*d :=
  calc
    a*c ≤ b*c := Rat.mul_le_mul_of_nonneg_right hab hc
    _   ≤ b*d := Rat.mul_le_mul_of_nonneg_left hcd hb

theorem point_lower (x y : Atom) : common x * common y ≤ flow x y := by
  have hy : 0 ≤ common y := Std.le_min_iff.mpr ⟨y.hp, y.hq⟩
  exact Std.le_min_iff.mpr
    ⟨mul_le_mul Std.min_le_left Std.min_le_right hy x.hp,
     mul_le_mul Std.min_le_right Std.min_le_left hy x.hq⟩

theorem row_bounds (x : Atom) (ys : List Atom) :
    common x * overlap ys ≤ row x ys ∧
    row x ys ≤ x.p * (ys.map Atom.q).sum ∧
    row x ys ≤ x.q * (ys.map Atom.p).sum := by
  induction ys with
  | nil => simp [overlap,row] <;> decide +kernel
  | cons y ys ih =>
    simp only [row, overlap, List.map_cons, List.sum_cons, Rat.mul_add]
    exact ⟨combine (point_lower x y) ih.1,
           combine Std.min_le_left ih.2.1,
           combine Std.min_le_right ih.2.2⟩

theorem table_bounds (xs ys : List Atom)
    (hp : (ys.map Atom.p).sum = 1) (hq : (ys.map Atom.q).sum = 1) :
    overlap xs * overlap ys ≤ accepted xs ys ∧ accepted xs ys ≤ overlap xs := by
  induction xs with
  | nil => simp [overlap,accepted] <;> decide +kernel
  | cons x xs ih =>
    have h := row_bounds x ys
    simp only [hp, hq, Rat.mul_one] at h
    simp only [accepted, overlap, List.map_cons, List.sum_cons, Rat.add_mul]
    exact ⟨combine h.1 ih.1, combine (Std.le_min_iff.mpr h.2) ih.2⟩

def tv (xs : List Atom) := 1 - overlap xs
def rejection (xs : List Atom) := 1 - accepted xs xs

theorem tv_sandwich (xs : List Atom)
    (hp : (xs.map Atom.p).sum = 1) (hq : (xs.map Atom.q).sum = 1) :
    tv xs ≤ rejection xs ∧ rejection xs ≤ 2*tv xs - (tv xs)^2 := by
  have h := table_bounds xs xs hp hq
  unfold tv rejection
  grind

/-- Apply to any feasible competitor. η may represent optimization error
or a separately justified statistical error. -/
theorem oracle_comparison (best other : List Atom) (η : Rat)
    (bp : (best.map Atom.p).sum = 1) (bq : (best.map Atom.q).sum = 1)
    (op : (other.map Atom.p).sum = 1) (oq : (other.map Atom.q).sum = 1)
    (opt : rejection best ≤ rejection other + η) :
    tv best ≤ 2*tv other - (tv other)^2 + η := by
  have b := tv_sandwich best bp bq
  have o := tv_sandwich other op oq
  grind

theorem ceiling (a b x y C : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ C) (hy : y ≤ C) :
    min (a*y) (b*x) ≤ C * min a b := by
  have p := Rat.mul_le_mul_of_nonneg_left hy ha
  have q := Rat.mul_le_mul_of_nonneg_left hx hb
  simp only [Rat.min_def]
  grind

/-- If the weight difference is zero, a nonzero slope is penalized
in both directions. Midranks alone cannot represent this term. -/
theorem tied_pair (b t : Rat) (ht : 0 ≤ t) :
    max (t*b) (-(t*b)) = t * max b (-b) := by
  by_cases h : 0 < b
  · have := Rat.mul_nonneg ht (show 0 ≤ b by grind)
    simp only [Rat.max_def]
    grind
  · have := Rat.mul_nonneg ht (show 0 ≤ -b by grind)
    simp only [Rat.max_def]
    grind

/-- Opposite angular probes cancel the unknown affine part of a
projected gradient. R is the squared reference length in the precision. -/
theorem paired_score (bias scale R : Rat) :
    ((bias + scale*R) - (bias - scale*R))/2 = scale*R := by grind

/-- Pointwise step in the affinity bound on stationary acceptance. -/
theorem root_product (f b : Rat) (hf : 0 ≤ f) (hb : 0 ≤ b) :
    (min f b)^2 ≤ f*b := by
  rw [Rat.pow_succ _ 1, Rat.pow_one]
  exact mul_le_mul Std.min_le_left Std.min_le_right (Std.le_min_iff.mpr ⟨hf, hb⟩) hf

/-- The two orientations of the acceptance slope. The comparison sign
σ belongs to the first orientation. After exchange each term uses the
weight at the OTHER point, not the weight at the feature point. -/
theorem swapped_slope (wx wy sx sy σ : Rat) :
    -σ*(wx*sy-wy*sx) = σ*wy*sx + (-σ)*wx*sy := by grind

/-- A measure-preserving sign reversal gives equal endpoint losses.
Together with convexity at the midpoint this rules out improvement. -/
theorem symmetry_obstruction (zero plus minus : Rat)
    (convex : 2*zero ≤ plus+minus) (symm : plus = minus) :
    zero ≤ plus := by grind

/-- Known mixture weights can protect an entire reference mixture. -/
theorem mixture_guard (p q x y ε : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b : Rat) (ha : ε*p ≤ a) (hb : ε*q ≤ b) :
    ε*(p*x + q*y) ≤ a*x + b*y := by
  have onX := Rat.mul_le_mul_of_nonneg_right ha hx
  have onY := Rat.mul_le_mul_of_nonneg_right hb hy
  have := combine onX onY
  grind

end CascadeVNext.ShellOverlap

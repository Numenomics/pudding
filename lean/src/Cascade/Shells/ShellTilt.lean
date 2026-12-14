import Std

/-!
Sign tilt and a finite certificate for a one-parameter pilot fit.
The radius function, absolute coordinate magnitudes and any other coordinates
are fixed independently of the three base signs in the sign calculation.
-/
namespace CascadeVNext.ShellTilt

/-- In a two-point orbit of a base-measure-preserving involution, keep
the initial point with probability (1 + t*s)/2 and flip otherwise.
The score at its mate is -s. The base mass at either point is m. -/
theorem orbit_law (m t s : Rat) (lower : -1 ≤ t*s) (upper : t*s ≤ 1) :
    0 ≤ (1+t*s)/2 ∧ (1+t*s)/2 ≤ 1 ∧
    m*((1+t*s)/2) + m*(1-(1+t*(-s))/2) = m*(1+t*s) ∧
    m*(1+t*s) + m*(1+t*(-s)) = 2*m := by
  grind

/-- Include the protection floor in the feasible coefficient range. -/
theorem bounded_tilt (t s ε : Rat) (lo : -(1-ε) ≤ t) (hi : t ≤ 1-ε)
    (sl : -1 ≤ s) (su : s ≤ 1) :
    ε ≤ 1 + t*s ∧ 1 + t*s ≤ 2 - ε := by
  by_cases h : 0 ≤ t
  · have l := Rat.mul_le_mul_of_nonneg_left sl h
    have u := Rat.mul_le_mul_of_nonneg_left su h
    grind
  · have l := Rat.mul_le_mul_of_nonneg_left sl (show 0 ≤ -t by grind)
    have u := Rat.mul_le_mul_of_nonneg_left su (show 0 ≤ -t by grind)
    grind

/-- t includes the fixed radial factor. Flip only the third sign. -/
def branch (t i j k : Rat) := (1+t*i*j*k)/2

theorem conditional_law (t i j k : Rat) (unit : -1 ≤ t*i*j*k ∧ t*i*j*k ≤ 1) :
    0 ≤ branch t i j k ∧ branch t i j k ≤ 1 ∧
    branch t i j k + branch t i j (-k) = 1 ∧
    (1/4:Rat) * branch t i j k = (1+t*i*j*k)/8 := by
  unfold branch
  grind

/-- Every pair marginal remains uniform: summing the third sign
in any slot leaves mass 1/4. The single signs and all degree ≤ 2
monomials therefore retain their base expectations. -/
theorem marginal_pairs (t a b : Rat) :
    (branch t a b 1 + branch t a b (-1))/4 = 1/4 ∧
    (branch t a 1 b + branch t a (-1) b)/4 = 1/4 ∧
    (branch t 1 a b + branch t (-1) a b)/4 = 1/4 := by
  unfold branch
  grind

theorem parity_mean (t i j : Rat) (ii : i*i = 1) (jj : j*j = 1) :
    i*j * (branch t i j 1 - branch t i j (-1)) = t := by
  unfold branch
  grind

def magnitude (a : Rat) := max a (-a)

/-- A subgradient of the absolute value at x. At zero any value in
[-1,1] is admissible, including fractional weights at median ties. -/
def supports (x s : Rat) : Prop := -1 ≤ s ∧ s ≤ 1 ∧ s*x = magnitude x

theorem supporting_line (x y s : Rat) (cert : supports x s) :
    magnitude x + s*(y-x) ≤ magnitude y := by
  obtain ⟨hl,hu,eq⟩ := cert
  have sy : s*y ≤ magnitude y := by
    unfold magnitude
    simp only [Rat.max_def]
    by_cases h : 0 ≤ y
    · have h' := Rat.mul_le_mul_of_nonneg_right hu h
      grind
    · have h' := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ -y by grind)
      grind
  grind

/-- Include the nonnegative pair weight in both a and b. -/
structure Term where
  a : Rat
  b : Rat
  s : Rat

def objective (xs : List Term) (t : Rat) :=
  (xs.map (fun x => magnitude (x.a+t*x.b))).sum

def slope (xs : List Term) := (xs.map (fun x => x.s*x.b)).sum

theorem affine_bound (xs : List Term) (t u : Rat)
    (cert : ∀ x ∈ xs, supports (x.a+t*x.b) x.s) :
    objective xs t + (u-t)*slope xs ≤ objective xs u := by
  induction xs with
  | nil => simp [objective,slope] <;> decide +kernel
  | cons x xs ih =>
    have tail := ih (fun y hy => cert y (List.mem_cons_of_mem _ hy))
    have head := supporting_line _ (x.a+u*x.b) _ (cert x (by simp))
    have total : ∀ a b c d : Rat, a ≤ b → c ≤ d → a+c ≤ b+d := by grind
    have both := total _ _ _ _ head tail
    simp only [objective, slope, List.map_cons, List.sum_cons] at both ⊢
    grind

/-- Covers both interior zero slopes and a correctly signed slope at a
constraint boundary. The caller supplies a feasible candidate t. -/
theorem optimal (xs : List Term) (t u : Rat)
    (cert : ∀ x ∈ xs, supports (x.a+t*x.b) x.s)
    (sign : 0 ≤ (u-t)*slope xs) :
    objective xs t ≤ objective xs u := by
  have h := affine_bound xs t u cert
  grind

end CascadeVNext.ShellTilt

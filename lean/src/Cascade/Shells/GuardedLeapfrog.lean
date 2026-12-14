import Std

/-!
The HMC worker freezes a step size and a Cholesky factor per group.
Here F is the half kick ε Lᵀ ∇log π / 2 and D is the drift ε L.
We use rational vectors and require only oddness of D. The predicate
'admit' can reject large displacements but must be invariant under
negation. Paths include only completed steps.
-/
namespace CascadeVNext.Leapfrog

variable {ι : Type}
abbrev V (ι : Type) := ι → Rat

def neg (p : V ι) : V ι := fun i => -p i
def add (p q : V ι) : V ι := fun i => p i + q i

theorem undoKick (p f : V ι) : add (neg (add p f)) f = neg p := by
  funext i
  simp only [add, neg]
  grind

theorem undoDrift (x v : V ι) : add (add x v) (neg v) = x := by
  funext i
  simp only [add, neg]
  grind

def bounded (v : V ι) : Prop := ∀ i, -16 ≤ v i ∧ v i ≤ 16

theorem bounded_neg {v : V ι} (h : bounded v) : bounded (neg v) := by
  intro i
  have hi := h i
  simp only [neg]
  grind

variable (F D : V ι → V ι)

inductive Step : V ι → V ι → V ι → V ι → Prop where
  | make (x p : V ι) (safe : bounded (D (add p (F x)))) :
      Step x p (add x (D (add p (F x))))
        (add (add p (F x)) (F (add x (D (add p (F x))))))

variable (odd : ∀ p, D (neg p) = neg (D p))
include odd in
theorem reverse_step {x p y q : V ι} (h : Step F D x p y q) :
    Step F D y (neg q) x (neg p) := by
  cases h with
  | make safe =>
    let m := add p (F x)
    let y := add x (D m)
    have back : bounded (D (add (neg (add m (F y))) (F y))) := by
      rw [undoKick, odd]
      exact bounded_neg safe
    have r := Step.make (F := F) (D := D) y (neg (add m (F y))) back
    have pos : add y (neg (D m)) = x := undoDrift x (D m)
    rw [undoKick, odd, pos] at r
    change Step F D y (neg (add m (F y))) x (neg p)
    have mom : add (neg m) (F x) = neg p := undoKick p (F x)
    rw [mom] at r
    exact r

/-- Concatenation records the number of completed drifts. -/
inductive Path : Nat → V ι → V ι → V ι → V ι → Prop where
  | single {x p y q} : Step F D x p y q → Path 1 x p y q
  | join {n k x p y q z r} :
      Path n x p y q → Path k y q z r → Path (n+k) x p z r

include odd in
theorem reverse_path {n : Nat} {x p y q : V ι} (h : Path F D n x p y q) :
    Path F D n y (neg q) x (neg p) := by
  induction h with
  | single h => exact .single (reverse_step F D odd h)
  | join _ _ a b => rw [Nat.add_comm]; exact .join b a

/-- An asymmetric displacement guard would lose this property. -/
theorem one_sided : ∃ v : Rat, v ≤ 16 ∧ ¬ (-v ≤ 16) := by
  exact ⟨-17, by decide +kernel⟩

end CascadeVNext.Leapfrog

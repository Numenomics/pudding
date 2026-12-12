import Std

/-!
Experiment 009. Each frozen kernel has height one and positive integral V.
The integral includes the determinant and the radial volume. For log
quantities the code below uses rational inputs. It assumes the analytic
integral, the fitted coefficients and the log rules, and does not model
rounding, gamma functions or the random generator.
-/
namespace CascadeVNext.LocalTails

structure Peak where
  height : Rat  -- log peak coefficient
  volume : Rat  -- log integral of unit-height kernel
  shape : Rat   -- log kernel evaluated at one point

/-- S is the log of the sum of peak masses. -/
def selection (p : Peak) (S : Rat) : Rat := p.height + p.volume - S

def conditional (p : Peak) : Rat := p.shape - p.volume

theorem component (p : Peak) (S : Rat) :
    selection p S + conditional p = p.height + p.shape - S := by
  unfold selection conditional
  grind

/-- Componentwise identity before the final log-sum-exp. -/
theorem mixture (peaks : List Peak) (S : Rat) :
    peaks.map (fun p => selection p S + conditional p) =
      peaks.map (fun p => p.height + p.shape - S) := by
  simp only [component]

/-- Omitting the volume in the selection weights subtracts it from each
log coefficient. This cancels in a pair of components iff volumes agree. -/
theorem omit_iff (p q : Peak) :
    p.height + conditional p - (q.height + conditional q) =
      p.height + p.shape - (q.height + q.shape) ↔ p.volume = q.volume := by
  unfold conditional
  grind

/-- With equal heights and volumes 2 and 1, equal mass selection gives
a density ratio of 1/2 at two disjoint peaks instead of the intended 1. -/
theorem disjoint_peaks :
    ((1/2 : Rat) / 2) / ((1/2 : Rat) / 1) ≠
    ((2/3 : Rat) / 2) / ((1/3 : Rat) / 1) := by
  decide +kernel

/-- For a finite reference study, r is the component responsibility at
each point, m is the mixture law and f is the component law. The premise
is Bayes' identity on the common support. -/
theorem soft_assignment {X : Type} (xs : List X) (m r f g : X → Rat) (w : Rat)
    (bayes : ∀ x, m x * r x = w * f x) :
    (xs.map (fun x => m x * r x * g x)).sum =
      w * (xs.map (fun x => f x * g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, bayes, Rat.mul_add, Rat.mul_assoc]

end CascadeVNext.LocalTails

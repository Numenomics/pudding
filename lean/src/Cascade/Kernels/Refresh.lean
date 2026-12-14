import Std

/-!
Experiment 002. Algebra in exact rational log scores. The Gaussian normalizer
and the determinant of the frozen affine map cancel in the difference.
This file makes no assertion about floating point, mixing or pilot coverage.
-/
namespace CascadeVNext.Refresh

variable {X : Type}

def residual (lp halfNorm : X → Rat) (x : X) := lp x + halfNorm x

def logRatio (lp halfNorm : X → Rat) (x y : X) :=
  lp y - lp x + (halfNorm y - halfNorm x)

theorem ratio_eq (lp halfNorm : X → Rat) (x y : X) :
    logRatio lp halfNorm x y = residual lp halfNorm y - residual lp halfNorm x := by
  unfold logRatio residual
  grind

theorem accepts_all (lp halfNorm : X → Rat) (c : Rat)
    (h : ∀ x, residual lp halfNorm x = c) (x y : X) : logRatio lp halfNorm x y = 0 := by
  rw [ratio_eq, h x, h y]
  grind

/-- A global bound on every residual would bound every log acceptance ratio. -/
theorem global_error (lp halfNorm : X → Rat) (c ε : Rat)
    (h : ∀ x, c - ε ≤ residual lp halfNorm x ∧ residual lp halfNorm x ≤ c + ε)
    (x y : X) : -(2 * ε) ≤ logRatio lp halfNorm x y := by
  rw [ratio_eq]
  have hx := (h x).2
  have hy := (h y).1
  grind

/-- A pilot that checks a proper subset cannot establish the global premise.
An unseen location can require rejection when leaving it. -/
theorem missed_region (seen : X → Prop) [DecidablePred seen] (x y : X)
    (hx : ¬seen x) (hy : seen y) (halfNorm : X → Rat) :
    ∃ lp : X → Rat, (∀ z, seen z → residual lp halfNorm z = 0) ∧
        logRatio lp halfNorm x y = -10 := by
  refine ⟨fun z => (if seen z then 0 else 10) - halfNorm z, ?_, ?_⟩
  · intro z hz
    unfold residual
    simp only [ite_eq_left hz]
    grind
  · unfold logRatio
    simp only [ite_eq_left hy, ite_eq_right hx]
    grind

end CascadeVNext.Refresh

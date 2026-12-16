import Overlap.Problem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset Filter
noncomputable section
namespace ProductEvents

def edgeDensity (n k t : ℕ) : ℝ := (t:ℝ) / (n.choose k : ℝ)

def secondMoment (n k s : ℕ) : ℝ :=
  (s:ℝ) / ((n:ℝ) * (((n-1).choose (k-1):ℝ)^2))

def direct (k : ℕ) (p : ℝ) : ℝ := p ^ ((2:ℝ) - (k:ℝ)⁻¹)

def profile (k : ℕ) (p : ℝ) : ℝ :=
  max (direct k p) (2*p-1 + direct k (1-p))

def bound (k : ℕ) (p : ℝ) : ℝ :=
  let b := max p (1-p)
  direct k b - b^2

def DegreeControl (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ F : Overlap.Family,
    Overlap.uniform F n k →
    secondMoment n k (Overlap.score n F) ≤ profile k (edgeDensity n k F.card) + ε

end ProductEvents

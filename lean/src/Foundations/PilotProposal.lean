import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Evidence after fitting a proposal

For each pilot outcome p, the production draws have conditional marginals q p.
The batch size and the proposal may both depend on p. Production draws need
not be mutually independent for this first-moment calculation.

This finite identity models the unlogged weight mean in depth1_is. It does
not establish the conditional law of a pseudorandom implementation.
-/

namespace CascadeVNext

/-- On any event chosen by the pilot, the unnormalized expectation of the
production estimate equals the target mass times the probability of the event.
The marginal hypothesis is stated in test-function form. Only support coverage
is needed for cancellation, so proposals may omit zero-mass states. -/
theorem pilot_proposal_evidence
    {P Ω E : Type*} [Fintype Ω] [Fintype E]
    (event : Finset P) (pilot : P → ℝ) (law : P → Ω → ℝ)
    (target : E → ℝ) (q : P → E → ℝ) (n : P → ℕ)
    (draw : (p : P) → Fin (n p) → Ω → E)
    (positive : ∀ p, 0 < n p)
    (covers : ∀ p x, q p x = 0 → target x = 0)
    (marginal : ∀ p i (f : E → ℝ),
      ∑ ω, law p ω * f (draw p i ω) = ∑ x, q p x * f x) :
    (∑ p ∈ event, pilot p * ∑ ω, law p ω *
      ((∑ i, target (draw p i ω) / q p (draw p i ω)) / (n p : ℝ))) =
    (∑ p ∈ event, pilot p) * ∑ x, target x := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => congrArg (pilot p * ·) ?_
  have hn : (n p : ℝ) ≠ 0 := by exact_mod_cast (positive p).ne'
  have one (i : Fin (n p)) :
      (∑ ω, law p ω * (target (draw p i ω) / q p (draw p i ω))) = ∑ x, target x := by
    refine (marginal p i (fun x => target x / q p x)).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : q p x = 0
    · simp [covers p x h]
    · exact mul_div_cancel₀ _ h
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [one]
  simp [nsmul_eq_mul, hn]

end CascadeVNext

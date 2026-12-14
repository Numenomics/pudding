import Cascade.Specs.PilotSpec

/-! Scheduling invariants for completed DEO rounds and fixed-prefix sampling. -/

namespace Cascade.PlanSampling

/-- Zero-based edges alternate. An odd final round belongs to the starting parity. -/
def deoEdgeTries (rounds start edge : ℕ) : ℕ :=
  if edge % 2 = start % 2 then (rounds + 1) / 2 else rounds / 2

theorem deo_parity_compose (a b p : ℕ) :
    ((p + a) % 2 + b) % 2 = (p + (a + b)) % 2 := by omega

theorem deo_edge_tries_add (a b p e : ℕ) :
    deoEdgeTries a p e + deoEdgeTries b ((p + a) % 2) e = deoEdgeTries (a + b) p e := by
  unfold deoEdgeTries
  split_ifs <;> omega

/-- Connect the constant-time formula to the parity test in each round. -/
theorem deo_edge_tries_count (r p e : ℕ) :
    deoEdgeTries r p e = ∑ i ∈ Finset.range r, if (p + i) % 2 = e % 2 then 1 else 0 := by
  induction r with
  | zero => simp [deoEdgeTries]
  | succ r ih =>
    rw [← deo_edge_tries_add r 1, ih, Finset.sum_range_succ]
    simp [deoEdgeTries, eq_comm]

/-- A stationary initial law and a common marginal update fixing that law suffice.
This concerns unconditional indices, without conditioning on budget survival. -/
theorem fixed_stride_stationary {α : Type*} [MeasurableSpace α]
    (law : ℕ → MeasureTheory.Measure α) (step : MeasureTheory.Measure α → MeasureTheory.Measure α)
    (hstep : ∀ i, law (i + 1) = step (law i)) (hstat : step (law 0) = law 0)
    (stride k : ℕ) : law ((k + 1) * stride) = law 0 := by
  have hall : ∀ i, law i = law 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hstep, ih, hstat]
  exact hall _

/-- Cost is charged at the current state, before drawing its independent successor.
Two steps always fit in seven evaluations and four never do. -/
def cost (x : Bool) : ℕ := 2 + x.toNat

theorem budget_seven_bounds (x₀ x₁ x₂ x₃ : Bool) :
    cost x₀ + cost x₁ ≤ 7 ∧ 7 < cost x₀ + cost x₁ + cost x₂ + cost x₃ := by
  cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> decide

def postHocEndpoint (x₀ x₁ x₂ x₃ : Bool) : Bool :=
  if cost x₀ + cost x₁ + cost x₂ ≤ 7 then x₃ else x₂

/-- Number of successes among the 16 equiprobable IID fair-bit paths. -/
def successes (pick : Bool → Bool → Bool → Bool → Bool) : ℕ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, (pick a b c d).toNat

theorem stopping_time_bias :
    (successes postHocEndpoint : ℚ) / 16 = 5 / 8 ∧
    (successes (fun _ _ x₂ _ => x₂) : ℚ) / 16 = 1 / 2 ∧
    (5 : ℚ) / 8 ≠ 1 / 2 := by
  have hp : successes postHocEndpoint = 10 := by decide
  have hf : successes (fun _ _ x₂ _ => x₂) = 8 := by decide
  norm_num [hp, hf]

end Cascade.PlanSampling

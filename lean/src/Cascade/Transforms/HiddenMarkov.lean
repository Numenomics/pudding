import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward and backward sweeps of a hidden Markov chain

`numenomics_core::hmm` computes the likelihood of a hidden Markov chain, and its gradient, on
probabilities that it rescales at every step. The model writes the same likelihood as a recursion
on logarithms. This file proves that

* the recursion on logarithms, where a weight may be `-∞`, is the logarithm of the recursion on
  probabilities (`exp_logForward`), and is `-∞` when an observation is impossible;
* rescaling by any positive numbers changes the result only by their logarithms
  (`logLikelihood_eq_scaled`);
* the backward sweep, which leaves out states that cannot be reached, computes the posterior
  probabilities of states and transitions (`scaled_state`, `scaled_transition`), and these are the
  derivatives of the log-likelihood in the logarithms of the weights
  (`hasDerivAt_logLikelihood`);
* if the weights and forward variables pass the checks of the sweep, no product of a step
  underflows or overflows (`scaled_step_range`), so a computed zero is a true zero.

Exact real arithmetic is assumed except in the last point. Rounding errors are not bounded here.
Time is a natural number; `t` is the transition from time `t` to time `t + 1`.
-/

noncomputable section

namespace Cascade.Transforms.HiddenMarkov

open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

/-! ## The recursion on logarithms -/

/-- `log_sum_exp` on extended reals. -/
def lse (x : ι → EReal) : EReal := ENNReal.log (∑ i, EReal.exp (x i))

/-- Log forward variables, as the model defines them. -/
def logForward (init : ι → EReal) (a : ℕ → ι → ι → EReal) (e : ℕ → ι → EReal) :
    ℕ → ι → EReal
  | 0 => init
  | t + 1 => fun j => e t j + lse fun i => logForward init a e t i + a t i j

/-- Forward variables: joint weight of the data so far and the state. -/
def forward {R : Type*} [CommSemiring R] (π : ι → R) (A : ℕ → ι → ι → R) (b : ℕ → ι → R) :
    ℕ → ι → R
  | 0 => π
  | t + 1 => fun j => b t j * ∑ i, forward π A b t i * A t i j

/-- The recursion on logarithms is the logarithm of the one on weights, also where weights
vanish. -/
theorem exp_logForward (init : ι → EReal) (a : ℕ → ι → ι → EReal) (e : ℕ → ι → EReal)
    (t : ℕ) (j : ι) :
    EReal.exp (logForward init a e t j) =
      forward (fun i => EReal.exp (init i)) (fun t i j => EReal.exp (a t i j))
        (fun t j => EReal.exp (e t j)) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp only [logForward, forward, EReal.exp_add, lse, ENNReal.exp_log, ih]

/-- The log-likelihood is `-∞` iff every final forward variable vanishes. -/
theorem lse_eq_bot_iff (x : ι → EReal) : lse x = ⊥ ↔ ∀ i, x i = ⊥ := by
  simp [lse, ENNReal.log_eq_bot_iff, Finset.sum_eq_zero_iff]

/-- An observation that no state can produce makes the log-likelihood `-∞`, whatever follows. -/
theorem impossible_observation (init : ι → EReal) (a : ℕ → ι → ι → EReal) (e : ℕ → ι → EReal)
    {t : ℕ} (h : ∀ j, e t j = ⊥) (r : ℕ) :
    lse (logForward init a e (t + 1 + r)) = ⊥ := by
  rw [lse_eq_bot_iff]
  induction r with
  | zero => intro j; simp [logForward, h]
  | succ r ih =>
    intro j
    have : lse (fun i => logForward init a e (t + 1 + r) i + a (t + 1 + r) i j) = ⊥ := by
      rw [lse_eq_bot_iff]; intro i; simp [ih i]
    change e (t + 1 + r) j + lse (fun i => logForward init a e (t + 1 + r) i + a (t + 1 + r) i j) = ⊥
    simp [this]

/-! ## The scaled recursion -/

/-- The recursion that the sweep runs: every step is multiplied by `s t`. -/
def scaled (π : ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (s : ℕ → ℝ) : ℕ → ι → ℝ
  | 0 => π
  | t + 1 => fun j => b t j * s t * ∑ i, scaled π A b s t i * A t i j

/-- Taking `c₀` out of the first weights, `c t` out of the emissions, and multiplying by `s t`
changes the forward variables by one factor for all states. -/
theorem forward_eq_scaled {π : ι → ℝ} {A : ℕ → ι → ι → ℝ} {b : ℕ → ι → ℝ} {s : ℕ → ℝ}
    (hs : ∀ t, s t ≠ 0) (c₀ : ℝ) (c : ℕ → ℝ) (t : ℕ) (j : ι) :
    forward (fun i => c₀ * π i) A (fun t j => c t * b t j) t j =
      (c₀ * ∏ u ∈ Finset.range t, c u * (s u)⁻¹) * scaled π A b s t j := by
  induction t generalizing j with
  | zero => simp [forward, scaled]
  | succ t ih =>
    simp only [forward, scaled, ih, Finset.prod_range_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hs t]

/-- Reciprocal sums of the forward variables, the scales that the sweep uses. -/
def IsNormalizer (p : ℕ → ι → ℝ) (s : ℕ → ℝ) : Prop := ∀ t, s t = (∑ i, p t i)⁻¹

/-- The result of the sweep: the logarithms of what was taken out, plus those of the sums. -/
theorem log_forward_eq_scaled {π : ι → ℝ} {A : ℕ → ι → ι → ℝ} {b : ℕ → ι → ℝ} {s : ℕ → ℝ}
    (hs : IsNormalizer (scaled π A b s) s) (hn : ∀ t, 0 < ∑ i, scaled π A b s t i)
    (top₀ : ℝ) (top : ℕ → ℝ) (T : ℕ) :
    Real.log (∑ i, forward (fun i => Real.exp top₀ * π i) A
        (fun t j => Real.exp (top t) * b t j) T i) =
      top₀ + ∑ t ∈ Finset.range T, top t +
        ∑ t ∈ Finset.range (T + 1), Real.log (∑ i, scaled π A b s t i) := by
  have hs0 : ∀ t, s t ≠ 0 := fun t => by rw [hs t]; exact inv_ne_zero (hn t).ne'
  simp_rw [forward_eq_scaled hs0 (Real.exp top₀) (fun t => Real.exp (top t)), ← Finset.mul_sum]
  have hprod : (∏ u ∈ Finset.range T, Real.exp (top u) * (s u)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ =>
      mul_ne_zero (Real.exp_pos _).ne' (inv_ne_zero (hs0 u))
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hprod) (hn T).ne',
    Real.log_mul (Real.exp_pos _).ne' hprod, Real.log_exp,
    Real.log_prod (fun u _ => mul_ne_zero (Real.exp_pos _).ne' (inv_ne_zero (hs0 u))),
    Finset.sum_range_succ]
  have : ∀ u, Real.log (Real.exp (top u) * (s u)⁻¹) =
      top u + Real.log (∑ i, scaled π A b s u i) := fun u => by
    rw [hs u, inv_inv, Real.log_mul (Real.exp_pos _).ne' (hn u).ne', Real.log_exp]
  simp_rw [this, Finset.sum_add_distrib]
  ring

lemma toReal_forward {π : ι → ℝ≥0∞} {A : ℕ → ι → ι → ℝ≥0∞} {b : ℕ → ι → ℝ≥0∞}
    (hπ : ∀ i, π i ≠ ⊤) (hA : ∀ t i j, A t i j ≠ ⊤) (hb : ∀ t j, b t j ≠ ⊤) (t : ℕ) (j : ι) :
    forward π A b t j ≠ ⊤ ∧ (forward π A b t j).toReal =
      forward (fun i => (π i).toReal) (fun t i j => (A t i j).toReal)
        (fun t j => (b t j).toReal) t j := by
  induction t generalizing j with
  | zero => exact ⟨hπ j, rfl⟩
  | succ t ih =>
    have h : ∀ i ∈ Finset.univ, forward π A b t i * A t i j ≠ ⊤ :=
      fun i _ => ENNReal.mul_ne_top (ih i).1 (hA t i j)
    refine ⟨ENNReal.mul_ne_top (hb t j) (ENNReal.sum_ne_top.mpr h), ?_⟩
    simp only [forward, ENNReal.toReal_mul, ENNReal.toReal_sum h, (ih _).2]

/-- The value of the sweep is the value of the recursion on logarithms. The hypotheses say how the
sweep splits the weights: `exp init = exp top₀ * π` and so on, with `-∞` for a zero. -/
theorem logLikelihood_eq_scaled {init : ι → EReal} {a : ℕ → ι → ι → EReal} {e : ℕ → ι → EReal}
    {π : ι → ℝ} {A : ℕ → ι → ι → ℝ} {b : ℕ → ι → ℝ} {s : ℕ → ℝ} {top₀ : ℝ} {top : ℕ → ℝ}
    (hi : ∀ i, init i ≠ ⊤) (ha : ∀ t i j, a t i j ≠ ⊤) (he : ∀ t j, e t j ≠ ⊤)
    (hπ : ∀ i, (EReal.exp (init i)).toReal = Real.exp top₀ * π i)
    (hA : ∀ t i j, (EReal.exp (a t i j)).toReal = A t i j)
    (hb : ∀ t j, (EReal.exp (e t j)).toReal = Real.exp (top t) * b t j)
    (hs : IsNormalizer (scaled π A b s) s) (hn : ∀ t, 0 < ∑ i, scaled π A b s t i) (T : ℕ) :
    lse (logForward init a e T) =
      ((top₀ + ∑ t ∈ Finset.range T, top t +
        ∑ t ∈ Finset.range (T + 1), Real.log (∑ i, scaled π A b s t i) : ℝ) : EReal) := by
  have fin : ∀ x : EReal, x ≠ ⊤ → EReal.exp x ≠ ⊤ := fun x hx => by simpa using hx
  have hf := toReal_forward (fun i => fin _ (hi i)) (fun t i j => fin _ (ha t i j))
    (fun t j => fin _ (he t j)) T
  rw [← log_forward_eq_scaled hs hn, lse]
  simp_rw [exp_logForward]
  have hsum := ENNReal.toReal_sum (s := Finset.univ) (fun i _ => (hf i).1)
  simp only [(hf _).2, hπ, hA, hb] at hsum
  have hne : ∑ i, forward (fun i => EReal.exp (init i)) (fun t i j => EReal.exp (a t i j))
      (fun t j => EReal.exp (e t j)) T i ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => (hf i).1
  have hs0 : ∀ t, s t ≠ 0 := fun t => by rw [hs t]; exact inv_ne_zero (hn t).ne'
  have hpos : 0 < ∑ i, forward (fun i => Real.exp top₀ * π i) A
      (fun t j => Real.exp (top t) * b t j) T i := by
    simp_rw [forward_eq_scaled hs0 (Real.exp top₀) (fun t => Real.exp (top t)), ← Finset.mul_sum]
    refine mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun u _ => ?_)) (hn T)
    rw [hs u, inv_inv]
    exact mul_pos (Real.exp_pos _) (hn u)
  rw [← hsum] at hpos ⊢
  exact ENNReal.log_pos_real (ENNReal.toReal_pos_iff.mp hpos).1.ne' hne

/-! ## The backward sweep -/

/-- Weight of the `r` transitions after time `t`, given the state at time `t`. -/
def backward (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) : ℕ → ℕ → ι → ℝ
  | 0, _ => fun _ => 1
  | r + 1, t => fun i => ∑ j, A t i j * b t j * backward A b r (t + 1) j

/-- The likelihood splits at every time into what came before and what comes after. -/
theorem likelihood_split (π : ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (r t : ℕ) :
    ∑ i, forward π A b t i * backward A b r t i = ∑ i, forward π A b (t + r) i := by
  induction r generalizing t with
  | zero => simp [backward]
  | succ r ih =>
    rw [show t + (r + 1) = t + 1 + r by omega, ← ih (t + 1)]
    simp only [forward, backward, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

open Classical in
/-- The vector `w` of the backward sweep at time `t`, `r` transitions before the end. A state that
cannot be reached passes nothing back. -/
def adjoint (p : ℕ → ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (s : ℕ → ℝ) :
    ℕ → ℕ → ι → ℝ
  | 0, t => fun _ => s t
  | r + 1, t => fun i =>
      ∑ j, A t i j * if 0 < p (t + 1) j then b t j * adjoint p A b s r (t + 1) j * s t else 0

section Sweep

variable {π : ι → ℝ} {A : ℕ → ι → ι → ℝ} {b : ℕ → ι → ℝ} {s : ℕ → ℝ}

lemma scaled_nonneg (hπ : ∀ i, 0 ≤ π i) (hA : ∀ t i j, 0 ≤ A t i j) (hb : ∀ t j, 0 ≤ b t j)
    (hs : ∀ t, 0 < s t) (t : ℕ) (i : ι) : 0 ≤ scaled π A b s t i := by
  induction t generalizing i with
  | zero => exact hπ i
  | succ t ih =>
    exact mul_nonneg (mul_nonneg (hb t i) (hs t).le)
      (Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (hA t k i))

/-- A state without forward weight has no transition into it that carries weight. -/
lemma scaled_term_eq_zero (hπ : ∀ i, 0 ≤ π i) (hA : ∀ t i j, 0 ≤ A t i j)
    (hb : ∀ t j, 0 ≤ b t j) (hs : ∀ t, 0 < s t) {t : ℕ} {j : ι}
    (h : ¬ 0 < scaled π A b s (t + 1) j) (i : ι) :
    scaled π A b s t i * A t i j * b t j = 0 := by
  have hp := scaled_nonneg hπ hA hb hs
  have h0 : b t j * s t * ∑ i, scaled π A b s t i * A t i j = 0 :=
    le_antisymm (not_lt.mp h) (hp (t + 1) j)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [h2, mul_zero]
    · exact absurd h2 (hs t).ne'
  · rw [(Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp t k) (hA t k j)).mp h1 i
      (Finset.mem_univ i), zero_mul]

variable (hπ : ∀ i, 0 ≤ π i) (hA : ∀ t i j, 0 ≤ A t i j) (hb : ∀ t j, 0 ≤ b t j)
  (hs : ∀ t, 0 < s t)
include hπ hA hb hs

/-- `p_t[i] w_t[i]` is the weight of all paths through state `i` at time `t`, up to the same factor
at each time. -/
lemma scaled_mul_adjoint (r t : ℕ) (i : ι) :
    scaled π A b s t i * adjoint (scaled π A b s) A b s r t i =
      scaled π A b s t i * backward A b r t i * ∏ u ∈ Finset.range (r + 1), s (t + u) := by
  induction r generalizing t i with
  | zero => simp [adjoint, backward]
  | succ r ih =>
    simp only [adjoint, backward, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : ∏ u ∈ Finset.range (r + 1 + 1), s (t + u) =
        s t * ∏ u ∈ Finset.range (r + 1), s (t + 1 + u) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp [add_assoc, add_comm 1]
    rw [hprod]
    split_ifs with h
    · have hw : adjoint (scaled π A b s) A b s r (t + 1) j =
          backward A b r (t + 1) j * ∏ u ∈ Finset.range (r + 1), s (t + 1 + u) :=
        mul_left_cancel₀ h.ne' (by rw [ih (t + 1) j, mul_assoc])
      rw [hw]; ring
    · have h0 := scaled_term_eq_zero hπ hA hb hs h i
      linear_combination (-(backward A b r (t + 1) j) *
        (s t * ∏ u ∈ Finset.range (r + 1), s (t + 1 + u))) * h0

omit hπ hA hb in
/-- The factor of `scaled_mul_adjoint` is the reciprocal of the scaled likelihood. -/
lemma prod_scale (hn : IsNormalizer (scaled π A b s) s) (r t : ℕ) :
    (∑ i, scaled π A b s t i * backward A b r t i) *
      ∏ u ∈ Finset.range (r + 1), s (t + u) = 1 := by
  induction r generalizing t with
  | zero =>
    have h := hn t
    have h0 : ∑ i, scaled π A b s t i ≠ 0 := fun h0 => (hs t).ne' (by rw [h, h0, inv_zero])
    simp [backward, h, h0]
  | succ r ih =>
    rw [← ih (t + 1)]
    have hprod : ∏ u ∈ Finset.range (r + 1 + 1), s (t + u) =
        s t * ∏ u ∈ Finset.range (r + 1), s (t + 1 + u) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp [add_assoc, add_comm 1]
    rw [hprod, ← mul_assoc]
    congr 1
    simp only [scaled, backward, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The sweep computes the posterior probability of state `i` at time `t`. -/
theorem scaled_state (hn : IsNormalizer (scaled π A b s) s) (r t : ℕ) (i : ι) :
    scaled π A b s t i * adjoint (scaled π A b s) A b s r t i =
      forward π A b t i * backward A b r t i / ∑ k, forward π A b (t + r) k := by
  have hs0 : ∀ t, s t ≠ 0 := fun t => (hs t).ne'
  have hf : ∀ j, forward π A b t j =
      (∏ u ∈ Finset.range t, (s u)⁻¹) * scaled π A b s t j := fun j => by
    simpa using forward_eq_scaled hs0 1 (fun _ => 1) t j
  have hC : (∏ u ∈ Finset.range t, (s u)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => inv_ne_zero (hs0 u)
  have h1 := prod_scale hs hn r t
  rw [scaled_mul_adjoint hπ hA hb hs, ← likelihood_split]
  simp only [hf, mul_assoc]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hC, eq_div_iff (left_ne_zero_of_mul_eq_one h1)]
  linear_combination (scaled π A b s t i * backward A b r t i) * h1

open Classical in
/-- The sweep computes the posterior probability of the transition from `i` to `j` at time `t`. -/
theorem scaled_transition (hn : IsNormalizer (scaled π A b s) s) (r t : ℕ) (i j : ι) :
    scaled π A b s t i * (A t i j *
        if 0 < scaled π A b s (t + 1) j then
          b t j * adjoint (scaled π A b s) A b s r (t + 1) j * s t else 0) =
      forward π A b t i * (A t i j * b t j) * backward A b r (t + 1) j /
        ∑ k, forward π A b (t + 1 + r) k := by
  have hs0 : ∀ t, s t ≠ 0 := fun t => (hs t).ne'
  have hf : ∀ i, forward π A b t i =
      (∏ u ∈ Finset.range t, (s u)⁻¹) * scaled π A b s t i := fun i => by
    simpa using forward_eq_scaled hs0 1 (fun _ => 1) t i
  split_ifs with h
  · have hst := scaled_state hπ hA hb hs hn r (t + 1) j
    have hf' : forward π A b (t + 1) j =
        (∏ u ∈ Finset.range t, (s u)⁻¹) * (s t)⁻¹ * scaled π A b s (t + 1) j := by
      simpa [Finset.prod_range_succ, mul_comm, mul_left_comm, mul_assoc] using
        forward_eq_scaled hs0 1 (fun _ => 1) (t + 1) j
    have hw : adjoint (scaled π A b s) A b s r (t + 1) j =
        (∏ u ∈ Finset.range t, (s u)⁻¹) * (s t)⁻¹ * backward A b r (t + 1) j /
          ∑ k, forward π A b (t + 1 + r) k :=
      mul_left_cancel₀ h.ne' (by rw [hst, hf']; ring)
    rw [hw, hf]
    field_simp [hs0 t]
  · have h0 := scaled_term_eq_zero hπ hA hb hs h i
    rw [hf, mul_zero, mul_zero]
    have : (∏ u ∈ Finset.range t, (s u)⁻¹) * scaled π A b s t i * (A t i j * b t j) = 0 := by
      linear_combination (∏ u ∈ Finset.range t, (s u)⁻¹) * h0
    rw [this, zero_mul, zero_div]

end Sweep

/-! ## The gradient -/

/-- Derivative of the forward variables when the logarithms of the weights move at the rates
`di`, `da` and `de`. -/
def dForward (π : ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (di : ι → ℝ)
    (da : ℕ → ι → ι → ℝ) (de : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun i => π i * di i
  | t + 1 => fun j =>
      b t j * de t j * ∑ i, forward π A b t i * A t i j +
        b t j * ∑ i, (dForward π A b di da de t i * A t i j +
          forward π A b t i * (A t i j * da t i j))

/-- The derivative reaches the likelihood through the backward variables. -/
lemma sum_dForward (π : ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (di : ι → ℝ)
    (da : ℕ → ι → ι → ℝ) (de : ℕ → ι → ℝ) (r t : ℕ) :
    ∑ i, dForward π A b di da de t i * backward A b r t i =
      ∑ i, π i * di i * backward A b (t + r) 0 i +
        ∑ u ∈ Finset.range t,
          (∑ j, forward π A b (u + 1) j * backward A b (t + r - (u + 1)) (u + 1) j * de u j +
            ∑ i, ∑ j, forward π A b u i * (A u i j * b u j) *
              backward A b (t + r - (u + 1)) (u + 1) j * da u i j) := by
  induction t generalizing r with
  | zero => simp [dForward]
  | succ t ih =>
    rw [Finset.sum_range_succ, show t + 1 + r = t + (r + 1) by omega, ← add_assoc, ← ih (r + 1),
      show t + (r + 1) - (t + 1) = r by omega]
    simp only [dForward, forward, backward, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, dForward π A b di da de t i * (A t i j * b t j * backward A b r (t + 1) j)
        = ∑ j, ∑ i, b t j * (dForward π A b di da de t i * A t i j) *
          backward A b r (t + 1) j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, forward π A b t i * (A t i j * b t j) * backward A b r (t + 1) j *
          da t i j = ∑ j, ∑ i, b t j * (forward π A b t i * (A t i j * da t i j)) *
          backward A b r (t + 1) j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ j, ∑ i, b t j * (forward π A b t i * A t i j) * backward A b r (t + 1) j * de t j
        = ∑ j, ∑ i, b t j * de t j * (forward π A b t i * A t i j) *
          backward A b r (t + 1) j :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3]
    ring

/-- The gradient of the log-likelihood in the logarithms of the weights is the posterior
probability of each first state, of each state after a transition, and of each transition. With
`scaled_state` and `scaled_transition`, this is what the backward sweep adds up. A weight that is
zero for all parameters satisfies the hypotheses with any rate and has gradient zero. -/
theorem hasDerivAt_logLikelihood {π : ℝ → ι → ℝ} {A : ℝ → ℕ → ι → ι → ℝ} {b : ℝ → ℕ → ι → ℝ}
    {di : ι → ℝ} {da : ℕ → ι → ι → ℝ} {de : ℕ → ι → ℝ} {θ : ℝ}
    (hπ : ∀ i, HasDerivAt (fun x => π x i) (π θ i * di i) θ)
    (hA : ∀ t i j, HasDerivAt (fun x => A x t i j) (A θ t i j * da t i j) θ)
    (hb : ∀ t j, HasDerivAt (fun x => b x t j) (b θ t j * de t j) θ) (T : ℕ)
    (hL : ∑ i, forward (π θ) (A θ) (b θ) T i ≠ 0) :
    HasDerivAt (fun x => Real.log (∑ i, forward (π x) (A x) (b x) T i))
      (∑ i, forward (π θ) (A θ) (b θ) 0 i * backward (A θ) (b θ) T 0 i /
          (∑ k, forward (π θ) (A θ) (b θ) T k) * di i +
        ∑ u ∈ Finset.range T,
          (∑ j, forward (π θ) (A θ) (b θ) (u + 1) j *
              backward (A θ) (b θ) (T - (u + 1)) (u + 1) j /
              (∑ k, forward (π θ) (A θ) (b θ) T k) * de u j +
            ∑ i, ∑ j, forward (π θ) (A θ) (b θ) u i * (A θ u i j * b θ u j) *
              backward (A θ) (b θ) (T - (u + 1)) (u + 1) j /
              (∑ k, forward (π θ) (A θ) (b θ) T k) * da u i j)) θ := by
  have hf : ∀ t j, HasDerivAt (fun x => forward (π x) (A x) (b x) t j)
      (dForward (π θ) (A θ) (b θ) di da de t j) θ := by
    intro t
    induction t with
    | zero => exact hπ
    | succ t ih =>
      intro j
      exact (hb t j).mul (HasDerivAt.fun_sum fun i _ => (ih i).mul (hA t i j))
  have hsum := sum_dForward (π θ) (A θ) (b θ) di da de 0 T
  simp only [backward, mul_one, add_zero] at hsum
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hf T i).log hL
  rw [hsum] at h
  convert h using 1
  simp only [add_div, Finset.sum_div, forward, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · congr 1
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

/-! ## When the sweep is safe -/

/-- Zero, or between `lo` and `hi`. -/
def Within (lo hi x : ℝ) : Prop := x = 0 ∨ lo ≤ x ∧ x ≤ hi

lemma Within.mul {l₁ h₁ l₂ h₂ x y : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hx : Within l₁ h₁ x)
    (hy : Within l₂ h₂ y) : Within (l₁ * l₂) (h₁ * h₂) (x * y) := by
  rcases hx with rfl | ⟨hx, hx'⟩
  · left; simp
  rcases hy with rfl | ⟨hy, hy'⟩
  · left; simp
  exact Or.inr ⟨mul_le_mul hx hy hl₂ (hl₁.trans hx),
    mul_le_mul hx' hy' (hl₂.trans hy) (hl₁.trans (hx.trans hx'))⟩

lemma Within.sum {κ : Type*} {lo hi : ℝ} (hlo : 0 ≤ lo) (hh : 0 ≤ hi) {x : κ → ℝ} (S : Finset κ)
    (hx : ∀ i ∈ S, Within lo hi (x i)) : Within lo (S.card * hi) (∑ i ∈ S, x i) := by
  have h0 : ∀ i ∈ S, 0 ≤ x i := fun i hi => (hx i hi).elim (·.ge) fun h => hlo.trans h.1
  by_cases hz : ∀ i ∈ S, x i = 0
  · exact Or.inl (Finset.sum_eq_zero hz)
  push Not at hz
  obtain ⟨i, hi, hne⟩ := hz
  refine Or.inr ⟨((hx i hi).resolve_left hne).1.trans (Finset.single_le_sum h0 hi), ?_⟩
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hx i hi).elim (fun h => h ▸ hh) (·.2)

/-- The checks of the sweep keep every product of a step, and every partial sum over the states
`S`, at zero or in the range of normal double precision numbers. The checks are: a nonzero forward
variable is at least `2^-300`, a nonzero transition weight is between `2^-100` and `2^100`, and a
nonzero emission weight between `2^-300` and `1`. The forward variables are at most `2^100`
by `scaled_le`. -/
theorem scaled_step_range {p : ι → ℝ} {a : ι → ℝ} {b : ℝ} (S : Finset ι)
    (hK : (Fintype.card ι : ℝ) ≤ 2 ^ 20) (hp : ∀ i, Within (2⁻¹ ^ 300) (2 ^ 100) (p i))
    (ha : ∀ i, Within (2⁻¹ ^ 100) (2 ^ 100) (a i)) (hb : Within (2⁻¹ ^ 300) 1 b)
    (hn : 0 < ∑ i, p i) :
    (∀ i, Within (2⁻¹ ^ 1022) (2 ^ 1023) (p i * a i)) ∧
      Within (2⁻¹ ^ 1022) (2 ^ 1023) (∑ i ∈ S, p i * a i) ∧
      Within (2⁻¹ ^ 1022) (2 ^ 1023) (b * (∑ i, p i)⁻¹) ∧
      Within (2⁻¹ ^ 1022) (2 ^ 1023) (b * (∑ i, p i)⁻¹ * ∑ i ∈ S, p i * a i) := by
  have weaken : ∀ {l h x : ℝ}, 2⁻¹ ^ 1022 ≤ l → h ≤ 2 ^ 1023 → Within l h x →
      Within (2⁻¹ ^ 1022) (2 ^ 1023) x :=
    fun hl hh hx => hx.imp_right fun h => ⟨hl.trans h.1, h.2.trans hh⟩
  have hpa : ∀ i, Within (2⁻¹ ^ 300 * 2⁻¹ ^ 100) (2 ^ 100 * 2 ^ 100) (p i * a i) :=
    fun i => (hp i).mul (by positivity) (by positivity) (ha i)
  have hS : (S.card : ℝ) ≤ 2 ^ 20 := le_trans (by exact_mod_cast S.card_le_univ) hK
  have hq : Within (2⁻¹ ^ 300 * 2⁻¹ ^ 100) (2 ^ 20 * (2 ^ 100 * 2 ^ 100)) (∑ i ∈ S, p i * a i) :=
    (Within.sum (by positivity) (by positivity) S fun i _ => hpa i).imp_right fun h =>
      ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hS (by positivity))⟩
  have hsum : 2⁻¹ ^ 300 ≤ ∑ i, p i ∧ ∑ i, p i ≤ 2 ^ 20 * 2 ^ 100 := by
    have h := (Within.sum (by positivity) (by positivity) Finset.univ fun i _ => hp i).resolve_left
      hn.ne'
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩
  have hinv : Within (2⁻¹ ^ 120) (2 ^ 300) ((∑ i, p i)⁻¹) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [inv_pow]
      exact inv_anti₀ hn (hsum.2.trans_eq (pow_add _ _ _).symm)
    · rw [show (2 : ℝ) ^ 300 = (2⁻¹ ^ 300)⁻¹ by rw [inv_pow, inv_inv]]
      exact inv_anti₀ (by positivity) hsum.1
  have hbs := hb.mul (by positivity) (by positivity) hinv
  have small : ∀ {n : ℕ}, n ≤ 1022 → (2⁻¹ : ℝ) ^ 1022 ≤ 2⁻¹ ^ n := fun h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have large : ∀ {n : ℕ}, n ≤ 1023 → (2 : ℝ) ^ n ≤ 2 ^ 1023 := fun h =>
    pow_le_pow_right₀ (by norm_num) h
  have hbq := hbs.mul (by positivity) (by positivity) hq
  simp only [one_mul, ← pow_add] at hpa hq hbs hbq
  exact ⟨fun i => weaken (small (by norm_num)) (large (by norm_num)) (hpa i),
    weaken (small (by norm_num)) (large (by norm_num)) hq,
    weaken (small (by norm_num)) (large (by norm_num)) hbs,
    weaken (small (by norm_num)) (large (by norm_num)) hbq⟩

/-- Scaled forward variables stay below the largest transition weight. -/
theorem scaled_le {p a : ι → ℝ} {b M : ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, a i ≤ M)
    (hM : 0 ≤ M) (hb₀ : 0 ≤ b) (hb : b ≤ 1) (hn : 0 < ∑ i, p i) :
    b * (∑ i, p i)⁻¹ * ∑ i, p i * a i ≤ M := by
  have h : ∑ i, p i * a i ≤ (∑ i, p i) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp i)
  calc b * (∑ i, p i)⁻¹ * ∑ i, p i * a i
      ≤ b * (∑ i, p i)⁻¹ * ((∑ i, p i) * M) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hb₀ (inv_nonneg.mpr hn.le))
    _ = b * M := by field_simp
    _ ≤ M := mul_le_of_le_one_left hM hb

lemma two_pow_eq_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log two_pos]

lemma half_pow_eq_exp (n : ℕ) : (2⁻¹ : ℝ) ^ n = Real.exp (-(n * Real.log 2)) := by
  rw [Real.exp_neg, ← two_pow_eq_exp, inv_pow]

/-- The threshold on the logarithm of an emission, `-207` below the likeliest state, implies the
bound that `scaled_step_range` needs. -/
theorem threshold_emission {x : ℝ} (h₀ : -207 ≤ x) (h₁ : x ≤ 0) :
    Within (2⁻¹ ^ 300) 1 (Real.exp x) := by
  have := Real.log_two_gt_d9
  refine Or.inr ⟨?_, Real.exp_le_one_iff.mpr h₁⟩
  rw [half_pow_eq_exp, Real.exp_le_exp]
  push_cast
  linarith

/-- The same for the logarithm of a transition weight, which has to lie in `±69`. -/
theorem threshold_transition {x : ℝ} (h : |x| ≤ 69) :
    Within (2⁻¹ ^ 100) (2 ^ 100) (Real.exp x) := by
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  have := Real.log_two_gt_d9
  refine Or.inr ⟨?_, ?_⟩
  · rw [half_pow_eq_exp, Real.exp_le_exp]
    push_cast
    linarith
  · rw [two_pow_eq_exp, Real.exp_le_exp]
    push_cast
    linarith

end Cascade.Transforms.HiddenMarkov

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
Statement-only comparator challenge for `Cascade.Transforms.HiddenMarkov`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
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
  sorry

/-- The log-likelihood is `-∞` iff every final forward variable vanishes. -/
theorem lse_eq_bot_iff (x : ι → EReal) : lse x = ⊥ ↔ ∀ i, x i = ⊥ := by
  sorry

/-- An observation that no state can produce makes the log-likelihood `-∞`, whatever follows. -/
theorem impossible_observation (init : ι → EReal) (a : ℕ → ι → ι → EReal) (e : ℕ → ι → EReal)
    {t : ℕ} (h : ∀ j, e t j = ⊥) (r : ℕ) :
    lse (logForward init a e (t + 1 + r)) = ⊥ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ## The backward sweep -/

/-- Weight of the `r` transitions after time `t`, given the state at time `t`. -/
def backward (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) : ℕ → ℕ → ι → ℝ
  | 0, _ => fun _ => 1
  | r + 1, t => fun i => ∑ j, A t i j * b t j * backward A b r (t + 1) j

/-- The likelihood splits at every time into what came before and what comes after. -/
theorem likelihood_split (π : ι → ℝ) (A : ℕ → ι → ι → ℝ) (b : ℕ → ι → ℝ) (r t : ℕ) :
    ∑ i, forward π A b t i * backward A b r t i = ∑ i, forward π A b (t + r) i := by
  sorry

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

variable (hπ : ∀ i, 0 ≤ π i) (hA : ∀ t i j, 0 ≤ A t i j) (hb : ∀ t j, 0 ≤ b t j)
  (hs : ∀ t, 0 < s t)
include hπ hA hb hs

/-- The sweep computes the posterior probability of state `i` at time `t`. -/
theorem scaled_state (hn : IsNormalizer (scaled π A b s) s) (r t : ℕ) (i : ι) :
    scaled π A b s t i * adjoint (scaled π A b s) A b s r t i =
      forward π A b t i * backward A b r t i / ∑ k, forward π A b (t + r) k := by
  sorry

open Classical in
/-- The sweep computes the posterior probability of the transition from `i` to `j` at time `t`. -/
theorem scaled_transition (hn : IsNormalizer (scaled π A b s) s) (r t : ℕ) (i j : ι) :
    scaled π A b s t i * (A t i j *
        if 0 < scaled π A b s (t + 1) j then
          b t j * adjoint (scaled π A b s) A b s r (t + 1) j * s t else 0) =
      forward π A b t i * (A t i j * b t j) * backward A b r (t + 1) j /
        ∑ k, forward π A b (t + 1 + r) k := by
  sorry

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
  sorry

/-! ## When the sweep is safe -/

/-- Zero, or between `lo` and `hi`. -/
def Within (lo hi x : ℝ) : Prop := x = 0 ∨ lo ≤ x ∧ x ≤ hi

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
  sorry

/-- Scaled forward variables stay below the largest transition weight. -/
theorem scaled_le {p a : ι → ℝ} {b M : ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, a i ≤ M)
    (hM : 0 ≤ M) (hb₀ : 0 ≤ b) (hb : b ≤ 1) (hn : 0 < ∑ i, p i) :
    b * (∑ i, p i)⁻¹ * ∑ i, p i * a i ≤ M := by
  sorry

/-- The threshold on the logarithm of an emission, `-207` below the likeliest state, implies the
bound that `scaled_step_range` needs. -/
theorem threshold_emission {x : ℝ} (h₀ : -207 ≤ x) (h₁ : x ≤ 0) :
    Within (2⁻¹ ^ 300) 1 (Real.exp x) := by
  sorry

/-- The same for the logarithm of a transition weight, which has to lie in `±69`. -/
theorem threshold_transition {x : ℝ} (h : |x| ≤ 69) :
    Within (2⁻¹ ^ 100) (2 ^ 100) (Real.exp x) := by
  sorry

end Cascade.Transforms.HiddenMarkov

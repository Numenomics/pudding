import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.HmmMarginal
import NumenomicsPPL.SoundRewrite

/-!
# Time-Inhomogeneous Discrete HMM Marginalization and FFBS

Extends exact discrete HMM marginalization (`NumenomicsPPL.HmmMarginal`) to time-varying
transition tables `A : Fin n → Fin S → Fin S → ℝ≥0∞` and arbitrary nonnegative emission
weights `e : Fin (n + 1) → Fin S → ℝ≥0∞`, covering discrete `_lpmf` change-point models
(e.g. Coal Mining Disasters) and time-varying survival capture-recapture models (e.g. CJS `φ_t`).

* `hmmJointWeightTimeVarying` — unnormalized joint path weight `w(θ, z)` for `z : Fin (n + 1) → Fin S`
  with initial weights `π`, step-indexed transitions `A t`, and step-indexed emissions `e t`.
* `hmmForwardVecTimeVarying` — forward DP recursion `α_n(s)` summing path weights ending in `s`.
* `hmmJointWeightTimeVarying_snoc` — exact one-step factorization for `Fin.snoc z_prev s_last`.
* `hmm_timeVarying_forward_vec_eq_sum` / `hmm_timeVarying_forward_eq_sum` — exact equivalence
  between the forward DP sum `∑ s, α_n(s)` and the exhaustive path sum `∑ z, w(z)`.
* `hmmJointWeightTimeVarying_const_eq` / `hmmForwardVecTimeVarying_const_eq` — exact reduction
  to `hmmJointWeight` / `hmmForwardVec` when `A` is constant in time.
* `hmm_timeVarying_marginal_sound` / `hmm_timeVarying_marginal_fiberwise` — `FiberwiseSoundRewrite`
  (and `SoundRewrite`) eliminating `z : Fin (n + 1) → Fin S` with exact forward DP marginal and
  exact fiberwise posterior reconstruction kernel `hmmTimeVaryingPosteriorKernel`.
* `hmm_timeVarying_forward_mul_ffbsCondProb` / `hmm_timeVarying_ffbs_factorization` — exact
  equivalence between sequential time-inhomogeneous FFBS backward-sampling probabilities and the
  joint posterior `discretePosteriorProb` under finite weights and positive marginal mass.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-! ## Time-Inhomogeneous HMM Joint Weight and Forward DP Recursion -/

/-- Unnormalized joint weight of a discrete HMM state path `z : Fin (n + 1) → Fin S` with
initial weights `π`, time-indexed transition weights `A : Fin n → Fin S → Fin S → ℝ≥0∞`,
and emission weights `e : Fin (n + 1) → Fin S → ℝ≥0∞`. -/
def hmmJointWeightTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  π (z 0) * e 0 (z 0) *
    ∏ t : Fin n, A t (z t.castSucc) (z t.succ) * e t.succ (z t.succ)

/-- Forward DP message vector `α_n(s)` summing the weights of all length-`(n + 1)` state paths
ending in state `s : Fin S` under time-indexed transitions `A : Fin n → Fin S → Fin S → ℝ≥0∞`. -/
def hmmForwardVecTimeVarying {S : ℕ} (π : Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin n → Fin S → Fin S → ℝ≥0∞) →
      (Fin (n + 1) → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, _, e, s => π s * e 0 s
  | n + 1, A, e, s_next =>
    (∑ s_prev : Fin S,
      hmmForwardVecTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc) s_prev *
        A (Fin.last n) s_prev s_next) *
      e (Fin.last (n + 1)) s_next

/-- Splitting a length-`(n + 2)` state sequence into its prefix of length `n + 1` and its final
state. -/
private def snocSplitEquivTV {α : Type*} (n : ℕ) :
    (Fin (n + 2) → α) ≃ (Fin (n + 1) → α) × α where
  toFun z := (Fin.init z, z (Fin.last (n + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])

/-- When the transition table `A` is constant in time, `hmmJointWeightTimeVarying` coincides
with the time-homogeneous `hmmJointWeight`. -/
theorem hmmJointWeightTimeVarying_const_eq {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) :
    hmmJointWeightTimeVarying π (fun _ => A) e z = hmmJointWeight π A e z :=
  rfl

/-- When the transition table `A` is constant in time, `hmmForwardVecTimeVarying` coincides
with the time-homogeneous `hmmForwardVec`. -/
theorem hmmForwardVecTimeVarying_const_eq {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVecTimeVarying π n (fun _ => A) e s = hmmForwardVec π A n e s
  | 0, _, _ => rfl
  | n + 1, e, s_next => by
    unfold hmmForwardVecTimeVarying hmmForwardVec
    congr 1
    refine Finset.sum_congr rfl fun s_prev _ => ?_
    rw [hmmForwardVecTimeVarying_const_eq π A n (fun t => e t.castSucc) s_prev]

/-- Exact one-step factorization of `hmmJointWeightTimeVarying` when extending a path `z_prev`
by a final state `s_last` using the last transition matrix `A (Fin.last n)`. -/
theorem hmmJointWeightTimeVarying_snoc {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin (n + 1) → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (z_prev : Fin (n + 1) → Fin S) (s_last : Fin S) :
    hmmJointWeightTimeVarying π A e (Fin.snoc z_prev s_last) =
      hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev *
        A (Fin.last n) (z_prev (Fin.last n)) s_last *
        e (Fin.last (n + 1)) s_last := by
  unfold hmmJointWeightTimeVarying
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc (α := fun _ => Fin S) z_prev s_last) 0 = z_prev 0 := by
    change Fin.snoc (α := fun _ => Fin S) z_prev s_last (0 : Fin (n + 1)).castSucc = z_prev 0
    simp
  have hlast : (Fin.snoc (α := fun _ => Fin S) z_prev s_last) (Fin.last n).succ = s_last := by
    rw [Fin.succ_last]
    simp [Fin.snoc_last]
  have hprev_last :
      (Fin.snoc (α := fun _ => Fin S) z_prev s_last) (Fin.last n).castSucc =
        z_prev (Fin.last n) := by
    simp [Fin.snoc_castSucc]
  have hprod :
      ∏ t : Fin n,
          A t.castSucc (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.castSucc)
            (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.succ) *
            e t.castSucc.succ (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.succ) =
        ∏ t : Fin n,
          A t.castSucc (z_prev t.castSucc) (z_prev t.succ) *
            e t.succ.castSucc (z_prev t.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have hidx : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp)
    rw [hidx]
    simp only [Fin.snoc_castSucc]
  rw [h0, hprev_last, hlast, hprod, show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n]
  change
    π (z_prev 0) * e (0 : Fin (n + 1)).castSucc (z_prev 0) *
      ((∏ t : Fin n, A t.castSucc (z_prev t.castSucc) (z_prev t.succ) *
          e t.succ.castSucc (z_prev t.succ)) *
        (A (Fin.last n) (z_prev (Fin.last n)) s_last * e (Fin.last (n + 1)) s_last)) = _
  ring

/-- Forward DP invariant for time-inhomogeneous HMMs: `hmmForwardVecTimeVarying π n A e s`
equals the exact sum of `hmmJointWeightTimeVarying π A e z` over all state paths
`z : Fin (n + 1) → Fin S` ending in `z (Fin.last n) = s`. -/
theorem hmm_timeVarying_forward_vec_eq_sum {S : ℕ} (π : Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (A : Fin n → Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVecTimeVarying π n A e s =
        ∑ z : Fin (n + 1) → Fin S,
          if z (Fin.last n) = s then hmmJointWeightTimeVarying π A e z else 0
  | 0, A, e, s => by
    unfold hmmForwardVecTimeVarying hmmJointWeightTimeVarying
    have hsum :
        (∑ z : Fin 1 → Fin S,
            if z (Fin.last 0) = s then π (z 0) * e 0 (z 0) * ∏ t : Fin 0,
              A t (z t.castSucc) (z t.succ) * e t.succ (z t.succ)
            else 0) =
          ∑ x : Fin S, if x = s then π x * e 0 x else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin S)) _ _ fun z => ?_
      have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
      have hdef0 : (default : Fin 1) = (0 : Fin 1) := Fin.ext (by simp)
      simp [Equiv.funUnique, hlast0, hdef0]
    rw [hsum]
    simp
  | n + 1, A, e, s => by
    unfold hmmForwardVecTimeVarying
    have hsplit :
        (∑ z : Fin (n + 2) → Fin S,
            if z (Fin.last (n + 1)) = s then hmmJointWeightTimeVarying π A e z else 0) =
          ∑ p : (Fin (n + 1) → Fin S) × Fin S,
            if p.2 = s then hmmJointWeightTimeVarying π A e (Fin.snoc p.1 p.2) else 0 := by
      refine Fintype.sum_equiv (snocSplitEquivTV n) _ _ fun z => ?_
      simp [snocSplitEquivTV]
    rw [hsplit, Fintype.sum_prod_type]
    have hcollapse :
        (∑ z_prev : Fin (n + 1) → Fin S,
            ∑ s_last : Fin S,
              if s_last = s then hmmJointWeightTimeVarying π A e (Fin.snoc z_prev s_last) else 0) =
          ∑ z_prev : Fin (n + 1) → Fin S,
            hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev *
              A (Fin.last n) (z_prev (Fin.last n)) s *
              e (Fin.last (n + 1)) s := by
      refine Finset.sum_congr rfl fun z_prev _ => ?_
      simp [hmmJointWeightTimeVarying_snoc]
    rw [hcollapse, ← Finset.sum_mul]
    congr 1
    simp_rw [hmm_timeVarying_forward_vec_eq_sum π n (fun t => A t.castSucc) (fun t => e t.castSucc)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z_prev _ => ?_
    have hpick :
        (∑ s_prev : Fin S,
            (if z_prev (Fin.last n) = s_prev then
                hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev
              else 0) * A (Fin.last n) s_prev s) =
          hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev *
            A (Fin.last n) (z_prev (Fin.last n)) s := by
      rw [show (∑ s_prev : Fin S,
            (if z_prev (Fin.last n) = s_prev then
                hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev
              else 0) * A (Fin.last n) s_prev s) =
          ∑ s_prev : Fin S,
            if s_prev = z_prev (Fin.last n) then
              hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev *
                A (Fin.last n) s_prev s
            else 0 from
        Finset.sum_congr rfl fun s_prev _ => by
          by_cases h : z_prev (Fin.last n) = s_prev
          · simp [h]
          · simp [h, Ne.symm h]]
      simp
    exact hpick

/-- Exact algebraic DP equivalence for time-inhomogeneous HMMs: summing the forward DP vector
at the final step equals the exhaustive sum over all `S^(n + 1)` discrete state sequences. -/
theorem hmm_timeVarying_forward_eq_sum {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) :
    ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s =
      ∑ z : Fin (n + 1) → Fin S, hmmJointWeightTimeVarying π A e z := by
  simp_rw [hmm_timeVarying_forward_vec_eq_sum π n A e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

/-! ## Measure-Level `FiberwiseSoundRewrite` for Time-Inhomogeneous HMMs -/

/-- Measurability of `hmmJointWeightTimeVarying` in the continuous parameters `θ` for each
fixed discrete state path `z`. -/
lemma measurable_hmmJointWeightTimeVarying {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ)
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (z : Fin (n + 1) → Fin S) :
    Measurable (fun θ => hmmJointWeightTimeVarying (π θ) (A θ) (e θ) z) := by
  unfold hmmJointWeightTimeVarying
  refine ((hπ (z 0)).mul (he 0 (z 0))).mul ?_
  exact Finset.measurable_prod _ fun t _ =>
    (hA t (z t.castSucc) (z t.succ)).mul (he t.succ (z t.succ))

/-- Exact posterior kernel on `Θ × (Fin (n + 1) → Fin S)` reconstructing the discrete
state sequence `z` given `θ` via `discretePosteriorProb`: equals the normalized posterior
`w(θ, z) / Z(θ)` whenever the marginal weight satisfies `Z(θ) ≠ 0` and `Z(θ) ≠ ⊤` (with
deterministic fallback `Measure.dirac (θ, default)` on the `ν`-null set `Z(θ) = 0`), and is a
Markov kernel whenever `∀ θ, Z(θ) ≠ ⊤` (since `Z(θ) = ⊤` yields zero mass under `ENNReal`
division). By `hmm_timeVarying_ffbs_factorization`, these point masses agree with the sequential
time-inhomogeneous FFBS backward-sampling law when `Z(θ) ≠ 0` and all `π`, `A`, `e` weights are
finite. -/
def hmmTimeVaryingPosteriorKernel {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s)) :
    Kernel Θ (Θ × (Fin (n + 1) → Fin S)) :=
  discretePosteriorKernel
    (fun θ z => hmmJointWeightTimeVarying (π θ) (A θ) (e θ) z)
    (measurable_hmmJointWeightTimeVarying n S π A e hπ hA he)

/-- Exact discrete marginalization for a time-inhomogeneous hidden Markov model.

Eliminates the discrete state sequence `z : Fin (n + 1) → Fin S` from the joint HMM measure on
`Θ × (Fin (n + 1) → Fin S)` using `discrete_marginal_sound`, exposing in its
`FiberwiseSoundRewrite` type the reduced measure weighted by the exact forward DP marginal
`∑ s, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s` together with the exact fiberwise
conditional posterior reconstruction kernel `hmmTimeVaryingPosteriorKernel`. -/
theorem hmm_timeVarying_marginal_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s ≠ ⊤) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.count : Measure (Fin (n + 1) → Fin S))).withDensity
        (fun p => hmmJointWeightTimeVarying (π p.1) (A p.1) (e p.1) p.2))
      (μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s))
      (hmmTimeVaryingPosteriorKernel n S π A e hπ hA he) := by
  let w : Θ → (Fin (n + 1) → Fin S) → ℝ≥0∞ :=
    fun θ z => hmmJointWeightTimeVarying (π θ) (A θ) (e θ) z
  have hw : ∀ z, Measurable (fun θ => w θ z) :=
    measurable_hmmJointWeightTimeVarying n S π A e hπ hA he
  have hsum_eq : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z =
      ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s := fun θ =>
    (hmm_timeVarying_forward_eq_sum (π θ) (A θ) (e θ)).symm
  have hfin_w : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z ≠ ⊤ := fun θ => by
    rw [hsum_eq θ]
    exact hfin θ
  have base := discrete_marginal_sound μΘ w hw hfin_w
  have hν :
      μΘ.withDensity (fun θ => ∑ z : Fin (n + 1) → Fin S, w θ z) =
        μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s) := by
    congr 1
    funext θ
    exact hsum_eq θ
  simpa only [hν, hmmTimeVaryingPosteriorKernel] using base

/-- Fiberwise preservation (`IsFiberwiseKernel`) for `hmmTimeVaryingPosteriorKernel`. -/
theorem hmm_timeVarying_marginal_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s ≠ ⊤) :
    IsFiberwiseKernel (hmmTimeVaryingPosteriorKernel n S π A e hπ hA he) :=
  discretePosteriorKernel_fiberwise _ (measurable_hmmJointWeightTimeVarying n S π A e hπ hA he)
    (fun θ => by rw [← hmm_timeVarying_forward_eq_sum]; exact hfin θ)

/-! ## Time-Inhomogeneous Forward-Filtering Backward-Sampling (FFBS) Corollary -/

/-- Single-step time-inhomogeneous FFBS backward transition ratio
`α_n(s_prev) A_n(s_prev, s_next) / ∑ s', α_n(s') A_n(s', s_next)`.
This defines a normalized conditional probability `P(z_n = s_prev | z_{n+1} = s_next, y_{0..n})`
for reachable states with nonzero finite denominator `∑ s', α_n(s') A_n(s', s_next) ∉ {0, ⊤}`
(under `ENNReal` division, an unreachable denominator `0` yields `0 / 0 = 0`, which is handled
explicitly in `hmm_timeVarying_forward_mul_ffbsCondProb`). -/
def hmmFfbsStepProbTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin (n + 1) → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (s_next s_prev : Fin S) : ℝ≥0∞ :=
  let α := hmmForwardVecTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc)
  (α s_prev * A (Fin.last n) s_prev s_next) /
    ∑ s' : Fin S, α s' * A (Fin.last n) s' s_next

/-- Product of the `n` sequential time-inhomogeneous FFBS backward transition probabilities
for path `z` conditioned on its terminal state `z (Fin.last n)`. -/
def hmmFfbsCondProbTimeVarying {S : ℕ} (π : Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin n → Fin S → Fin S → ℝ≥0∞) →
      (Fin (n + 1) → Fin S → ℝ≥0∞) → (Fin (n + 1) → Fin S) → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, A, e, z =>
    hmmFfbsStepProbTimeVarying π A e (z (Fin.last (n + 1))) (z (Fin.last n).castSucc) *
      hmmFfbsCondProbTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc) (Fin.init z)

/-- Full sequential time-inhomogeneous FFBS path probability: draw terminal state
`z_n ~ α_n / ∑ s, α_n(s)` and step backward from `t = n - 1` down to `0` using
`hmmFfbsStepProbTimeVarying`. -/
def hmmFfbsPathProbTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  (hmmForwardVecTimeVarying π n A e (z (Fin.last n)) /
      ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s) *
    hmmFfbsCondProbTimeVarying π n A e z

private lemma hmmForwardVecTimeVarying_ne_top {S : ℕ}
    {π : Fin S → ℝ≥0∞} (hπ : ∀ s, π s ≠ ⊤) :
    ∀ (n : ℕ) (A : Fin n → Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞),
      (∀ t i j, A t i j ≠ ⊤) → (∀ t s, e t s ≠ ⊤) →
      ∀ s, hmmForwardVecTimeVarying π n A e s ≠ ⊤
  | 0, _, e, _, he, s => ENNReal.mul_ne_top (hπ s) (he 0 s)
  | n + 1, A, e, hA, he, s => by
    unfold hmmForwardVecTimeVarying
    refine ENNReal.mul_ne_top ?_ (he (Fin.last (n + 1)) s)
    refine ENNReal.sum_ne_top.mpr fun s_prev _ => ?_
    exact ENNReal.mul_ne_top
      (hmmForwardVecTimeVarying_ne_top hπ n (fun t => A t.castSucc) (fun t => e t.castSucc)
        (fun t => hA t.castSucc) (fun t => he t.castSucc) s_prev)
      (hA (Fin.last n) s_prev s)

private lemma hmmJointWeightTimeVarying_le_forwardVec {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) :
    hmmJointWeightTimeVarying π A e z ≤
      hmmForwardVecTimeVarying π n A e (z (Fin.last n)) := by
  rw [hmm_timeVarying_forward_vec_eq_sum]
  have hmem := Finset.single_le_sum (f := fun z' : Fin (n + 1) → Fin S =>
    if z' (Fin.last n) = z (Fin.last n) then hmmJointWeightTimeVarying π A e z' else 0)
    (fun _ _ => bot_le) (Finset.mem_univ z)
  simpa using hmem

/-- Telescoping time-inhomogeneous FFBS identity: multiplying the final forward DP weight
`α_n(z_n)` by the backward conditional chain `hmmFfbsCondProbTimeVarying` recovers the exact
joint path weight `hmmJointWeightTimeVarying π A e z`. -/
theorem hmm_timeVarying_forward_mul_ffbsCondProb {S : ℕ}
    {π : Fin S → ℝ≥0∞} (hπ : ∀ s, π s ≠ ⊤) :
    ∀ (n : ℕ) (A : Fin n → Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞),
      (∀ t i j, A t i j ≠ ⊤) → (∀ t s, e t s ≠ ⊤) →
      ∀ (z : Fin (n + 1) → Fin S),
        hmmForwardVecTimeVarying π n A e (z (Fin.last n)) *
            hmmFfbsCondProbTimeVarying π n A e z =
          hmmJointWeightTimeVarying π A e z
  | 0, _, e, _, _, z => by
    unfold hmmForwardVecTimeVarying hmmFfbsCondProbTimeVarying hmmJointWeightTimeVarying
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp [h0]
  | n + 1, A, e, hA, he, z => by
    set A_prev : Fin n → Fin S → Fin S → ℝ≥0∞ := fun t => A t.castSucc
    set e_prev : Fin (n + 1) → Fin S → ℝ≥0∞ := fun t => e t.castSucc
    set α_prev : Fin S → ℝ≥0∞ := hmmForwardVecTimeVarying π n A_prev e_prev
    set s_last : Fin S := z (Fin.last (n + 1))
    set s_prev : Fin S := z (Fin.last n).castSucc
    set D : ℝ≥0∞ := ∑ s' : Fin S, α_prev s' * A (Fin.last n) s' s_last
    have hsnoc : z = Fin.snoc (Fin.init z) s_last := (Fin.snoc_init_self z).symm
    have hs_prev_eq : (Fin.init z) (Fin.last n) = s_prev := rfl
    have hD_fin : D ≠ ⊤ := by
      refine ENNReal.sum_ne_top.mpr fun s' _ =>
        ENNReal.mul_ne_top ?_ (hA (Fin.last n) s' s_last)
      exact hmmForwardVecTimeVarying_ne_top hπ n A_prev e_prev
        (fun t => hA t.castSucc) (fun t => he t.castSucc) s'
    have ih := hmm_timeVarying_forward_mul_ffbsCondProb hπ n A_prev e_prev
      (fun t => hA t.castSucc) (fun t => he t.castSucc) (Fin.init z)
    rw [hs_prev_eq] at ih
    by_cases hD0 : D = 0
    · have hterm0 : α_prev s_prev * A (Fin.last n) s_prev s_last = 0 :=
        (Finset.sum_eq_zero_iff.mp hD0) s_prev (Finset.mem_univ s_prev)
      have hw_le : hmmJointWeightTimeVarying π A_prev e_prev (Fin.init z) ≤ α_prev s_prev := by
        simpa [hs_prev_eq] using
          hmmJointWeightTimeVarying_le_forwardVec π A_prev e_prev (Fin.init z)
      have hrhs0 : hmmJointWeightTimeVarying π A e z = 0 := by
        rw [hsnoc, hmmJointWeightTimeVarying_snoc, hs_prev_eq]
        have hle :
            hmmJointWeightTimeVarying π A_prev e_prev (Fin.init z) *
                A (Fin.last n) s_prev s_last ≤
              α_prev s_prev * A (Fin.last n) s_prev s_last :=
          mul_le_mul_of_nonneg_right hw_le bot_le
        rw [hterm0, nonpos_iff_eq_zero] at hle
        rw [hle, zero_mul]
      have hlhs0 : hmmForwardVecTimeVarying π (n + 1) A e s_last = 0 := by
        change D * e (Fin.last (n + 1)) s_last = 0
        rw [hD0, zero_mul]
      rw [hlhs0, zero_mul, hrhs0]
    · change (D * e (Fin.last (n + 1)) s_last) *
          (((α_prev s_prev * A (Fin.last n) s_prev s_last) / D) *
            hmmFfbsCondProbTimeVarying π n A_prev e_prev (Fin.init z)) = _
      have hcancel : D * ((α_prev s_prev * A (Fin.last n) s_prev s_last) / D) =
          α_prev s_prev * A (Fin.last n) s_prev s_last :=
        ENNReal.mul_div_cancel hD0 hD_fin
      calc
        (D * e (Fin.last (n + 1)) s_last) *
            (((α_prev s_prev * A (Fin.last n) s_prev s_last) / D) *
              hmmFfbsCondProbTimeVarying π n A_prev e_prev (Fin.init z))
            = (D * ((α_prev s_prev * A (Fin.last n) s_prev s_last) / D)) *
                hmmFfbsCondProbTimeVarying π n A_prev e_prev (Fin.init z) *
                e (Fin.last (n + 1)) s_last := by ring
        _ = (α_prev s_prev * hmmFfbsCondProbTimeVarying π n A_prev e_prev (Fin.init z)) *
              A (Fin.last n) s_prev s_last * e (Fin.last (n + 1)) s_last := by
              rw [hcancel]; ring
        _ = hmmJointWeightTimeVarying π A_prev e_prev (Fin.init z) *
              A (Fin.last n) s_prev s_last * e (Fin.last (n + 1)) s_last := by rw [ih]
        _ = hmmJointWeightTimeVarying π A e (Fin.snoc (Fin.init z) s_last) := by
              rw [hmmJointWeightTimeVarying_snoc, hs_prev_eq]
        _ = hmmJointWeightTimeVarying π A e z := by rw [← hsnoc]

/-- Exact equivalence between sequential time-inhomogeneous FFBS backward-sampling
probabilities computed from `hmmForwardVecTimeVarying` and the exact joint posterior
`discretePosteriorProb` used in `hmm_timeVarying_marginal_sound`. -/
theorem hmm_timeVarying_ffbs_factorization {n S : ℕ} [NeZero S]
    {π : Fin S → ℝ≥0∞} {A : Fin n → Fin S → Fin S → ℝ≥0∞}
    {e : Fin (n + 1) → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ t i j, A t i j ≠ ⊤) (he : ∀ t s, e t s ≠ ⊤)
    (hpos : ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s ≠ 0)
    (z : Fin (n + 1) → Fin S) :
    hmmFfbsPathProbTimeVarying π A e z =
      discretePosteriorProb (fun (_ : Unit) => hmmJointWeightTimeVarying π A e) () z := by
  unfold hmmFfbsPathProbTimeVarying discretePosteriorProb
  have hsum : ∑ z' : Fin (n + 1) → Fin S, hmmJointWeightTimeVarying π A e z' =
      ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s :=
    (hmm_timeVarying_forward_eq_sum π A e).symm
  simp only [hsum, hpos, ↓reduceIte]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc,
    hmm_timeVarying_forward_mul_ffbsCondProb hπ n A e hA he z]

end NumenomicsPPL

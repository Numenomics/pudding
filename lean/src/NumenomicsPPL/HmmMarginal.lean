import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
# Exact discrete marginalization with the HMM forward-backward algorithm and FFBS

* `hmmJointWeight` — unnormalized joint weight `w(θ, z)` of a discrete HMM state sequence
  `z : Fin (n + 1) → Fin S` given initial weights `π`, transition matrix `A`, and emissions `e`.
* `hmmForwardVec` — forward DP recursion `α_n(s)` computing the sum of weights of all paths
  ending in state `s` at step `n`.
* `hmmBackwardVec` — backward DP recursion `β(r, e, s)` (the `ℝ≥0∞` analogue of
  `Cascade.Transforms.HiddenMarkov.backward`) summing suffix weights over `r` future steps.
* `hmmPredForwardVec` — predictive forward message `α_pred(k, s)` prior to emission `e k s`.
* `hmmJointWeight_snoc` — exact one-step factorization underlying forward-filtering
  backward-sampling (FFBS).
* `hmm_forward_vec_eq_sum` — DP invariant matching the exact path sum ending in `s`.
* `hmm_forward_eq_sum` — exact equivalence `∑ s, hmmForwardVec π A n e s = ∑ z, hmmJointWeight π A e z`.
* `hmm_ffbs_factorization` — exact equivalence between sequential FFBS backward-sampling path
  probabilities computed from `hmmForwardVec` and the joint posterior `discretePosteriorProb`.
* `discrete_marginal_sound` / `discretePosteriorKernel_fiberwise` — general finite discrete
  marginalization `FiberwiseSoundRewrite` with exact normalized posterior reconstruction kernel.
* `hmm_marginal_sound` / `hmm_marginal_fiberwise` — `FiberwiseSoundRewrite` eliminating the
  discrete HMM state sequence `Fin (n + 1) → Fin S`, exposing the forward-algorithm marginal
  measure on `Θ` and exact fiberwise posterior reconstruction kernel.
* `hmm_forward_backward_state_marginal` / `hmm_forward_backward_deletion_marginal` — exact
  single-sweep forward-backward `α_pred(k, s) * β(k, s)` identity for step-`k`-deleted LOO-CV.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-! ## HMM Joint Weight and Forward DP Recursion -/

/-- Unnormalized joint weight of a discrete HMM state path `z : Fin (n + 1) → Fin S` with
initial weights `π`, transition weights `A`, and emission likelihoods `e`. -/
def hmmJointWeight {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  π (z 0) * e 0 (z 0) *
    ∏ t : Fin n, A (z t.castSucc) (z t.succ) * e t.succ (z t.succ)

/-- Forward DP message vector `α_n(s)` summing the weights of all length-`(n + 1)` state paths
ending in state `s : Fin S`. -/
def hmmForwardVec {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, e, s => π s * e 0 s
  | n + 1, e, s_next =>
    (∑ s_prev : Fin S,
      hmmForwardVec π A n (fun t => e t.castSucc) s_prev * A s_prev s_next) *
      e (Fin.last (n + 1)) s_next

/-- Splitting a length-`(n + 2)` state sequence into its prefix of length `n + 1` and its final
state. -/
private def snocSplitEquiv {α : Type*} (n : ℕ) :
    (Fin (n + 2) → α) ≃ (Fin (n + 1) → α) × α where
  toFun z := (Fin.init z, z (Fin.last (n + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])

/-- Exact one-step factorization of `hmmJointWeight` when extending a path `z_prev` by a final
state `s_last` (the Markov identity powering both forward filtering and backward sampling). -/
theorem hmmJointWeight_snoc {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (z_prev : Fin (n + 1) → Fin S) (s_last : Fin S) :
    hmmJointWeight π A e (Fin.snoc z_prev s_last) =
      hmmJointWeight π A (fun t => e t.castSucc) z_prev *
        A (z_prev (Fin.last n)) s_last *
        e (Fin.last (n + 1)) s_last := by
  unfold hmmJointWeight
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
          A (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.castSucc)
            (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.succ) *
            e t.castSucc.succ (Fin.snoc (α := fun _ => Fin S) z_prev s_last t.castSucc.succ) =
        ∏ t : Fin n,
          A (z_prev t.castSucc) (z_prev t.succ) *
            e t.succ.castSucc (z_prev t.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have hidx : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp)
    rw [hidx]
    simp only [Fin.snoc_castSucc]
  rw [h0, hprev_last, hlast, hprod, show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n]
  change
    π (z_prev 0) * e (0 : Fin (n + 1)).castSucc (z_prev 0) *
      ((∏ t : Fin n, A (z_prev t.castSucc) (z_prev t.succ) * e t.succ.castSucc (z_prev t.succ)) *
        (A (z_prev (Fin.last n)) s_last * e (Fin.last (n + 1)) s_last)) = _
  ring

/-- Forward DP invariant: `hmmForwardVec π A n e s` equals the exact sum of `hmmJointWeight`
over all state paths `z : Fin (n + 1) → Fin S` ending in `z (Fin.last n) = s`. -/
theorem hmm_forward_vec_eq_sum {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVec π A n e s =
        ∑ z : Fin (n + 1) → Fin S, if z (Fin.last n) = s then hmmJointWeight π A e z else 0
  | 0, e, s => by
    unfold hmmForwardVec hmmJointWeight
    have hsum :
        (∑ z : Fin 1 → Fin S,
            if z (Fin.last 0) = s then π (z 0) * e 0 (z 0) * ∏ t : Fin 0,
              A (z t.castSucc) (z t.succ) * e t.succ (z t.succ)
            else 0) =
          ∑ x : Fin S, if x = s then π x * e 0 x else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin S)) _ _ fun z => ?_
      have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
      have hdef0 : (default : Fin 1) = (0 : Fin 1) := Fin.ext (by simp)
      simp [Equiv.funUnique, hlast0, hdef0]
    rw [hsum]
    simp
  | n + 1, e, s => by
    unfold hmmForwardVec
    have hsplit :
        (∑ z : Fin (n + 2) → Fin S,
            if z (Fin.last (n + 1)) = s then hmmJointWeight π A e z else 0) =
          ∑ p : (Fin (n + 1) → Fin S) × Fin S,
            if p.2 = s then hmmJointWeight π A e (Fin.snoc p.1 p.2) else 0 := by
      refine Fintype.sum_equiv (snocSplitEquiv n) _ _ fun z => ?_
      simp [snocSplitEquiv]
    rw [hsplit, Fintype.sum_prod_type]
    have hcollapse :
        (∑ z_prev : Fin (n + 1) → Fin S,
            ∑ s_last : Fin S,
              if s_last = s then hmmJointWeight π A e (Fin.snoc z_prev s_last) else 0) =
          ∑ z_prev : Fin (n + 1) → Fin S,
            hmmJointWeight π A (fun t => e t.castSucc) z_prev *
              A (z_prev (Fin.last n)) s *
              e (Fin.last (n + 1)) s := by
      refine Finset.sum_congr rfl fun z_prev _ => ?_
      simp [hmmJointWeight_snoc]
    rw [hcollapse, ← Finset.sum_mul]
    congr 1
    simp_rw [hmm_forward_vec_eq_sum π A n (fun t => e t.castSucc)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z_prev _ => ?_
    have hpick :
        (∑ s_prev : Fin S,
            (if z_prev (Fin.last n) = s_prev then
                hmmJointWeight π A (fun t => e t.castSucc) z_prev
              else 0) * A s_prev s) =
          hmmJointWeight π A (fun t => e t.castSucc) z_prev * A (z_prev (Fin.last n)) s := by
      rw [show (∑ s_prev : Fin S,
            (if z_prev (Fin.last n) = s_prev then
                hmmJointWeight π A (fun t => e t.castSucc) z_prev
              else 0) * A s_prev s) =
          ∑ s_prev : Fin S,
            if s_prev = z_prev (Fin.last n) then
              hmmJointWeight π A (fun t => e t.castSucc) z_prev * A s_prev s
            else 0 from
        Finset.sum_congr rfl fun s_prev _ => by
          by_cases h : z_prev (Fin.last n) = s_prev
          · simp [h]
          · simp [h, Ne.symm h]]
      simp
    exact hpick

/-- Exact algebraic DP equivalence: summing the forward DP vector at the final step equals the
exhaustive sum over all `S^(n + 1)` discrete state sequences. -/
theorem hmm_forward_eq_sum {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞) :
    ∑ s : Fin S, hmmForwardVec π A n e s =
      ∑ z : Fin (n + 1) → Fin S, hmmJointWeight π A e z := by
  simp_rw [hmm_forward_vec_eq_sum π A n e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

/-! ## Finite Discrete Marginalization & Exact Posterior Kernel (`SoundRewrite`) -/

/-- Normalized conditional posterior probability `P(z | θ) = w(θ, z) / ∑ z', w(θ, z')`, with a
deterministic fallback to `default` on the measure-zero locus where the marginal weight is `0`
so that the induced kernel is Markov everywhere. -/
def discretePosteriorProb {Θ Z : Type*} [Fintype Z] [DecidableEq Z] [Inhabited Z]
    (w : Θ → Z → ℝ≥0∞) (θ : Θ) (z : Z) : ℝ≥0∞ :=
  if ∑ z' : Z, w θ z' = 0 then
    if z = default then 1 else 0
  else
    w θ z / ∑ z' : Z, w θ z'

private lemma discretePosteriorProb_sum_one {Θ Z : Type*} [Fintype Z] [DecidableEq Z]
    [Inhabited Z] (w : Θ → Z → ℝ≥0∞) (θ : Θ) (hfin : ∑ z' : Z, w θ z' ≠ ⊤) :
    ∑ z : Z, discretePosteriorProb w θ z = 1 := by
  unfold discretePosteriorProb
  by_cases h0 : ∑ z' : Z, w θ z' = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    rw [mul_comm]
    exact ENNReal.mul_inv_cancel h0 hfin

private lemma marginal_mul_discretePosteriorProb {Θ Z : Type*} [Fintype Z] [DecidableEq Z]
    [Inhabited Z] (w : Θ → Z → ℝ≥0∞) (θ : Θ) (z : Z) (hfin : ∑ z' : Z, w θ z' ≠ ⊤) :
    (∑ z' : Z, w θ z') * discretePosteriorProb w θ z = w θ z := by
  unfold discretePosteriorProb
  by_cases h0 : ∑ z' : Z, w θ z' = 0
  · have hzero : w θ z = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) z (Finset.mem_univ z)
    simp [h0, hzero]
  · simp only [h0, ↓reduceIte]
    exact ENNReal.mul_div_cancel h0 hfin

private lemma measurable_discretePosteriorProb {Θ Z : Type*} [MeasurableSpace Θ]
    [Fintype Z] [DecidableEq Z] [Inhabited Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z)) (z : Z) :
    Measurable (fun θ => discretePosteriorProb w θ z) := by
  unfold discretePosteriorProb
  have hZ : Measurable (fun θ => ∑ z' : Z, w θ z') :=
    Finset.measurable_sum _ fun z' _ => hw z'
  have hset : MeasurableSet {θ : Θ | ∑ z' : Z, w θ z' = 0} :=
    measurableSet_eq_fun hZ measurable_const
  exact Measurable.ite hset measurable_const ((hw z).div hZ)

private lemma measurable_prod_fintype {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [DiscreteMeasurableSpace Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z)) :
    Measurable (fun p : Θ × Z => w p.1 p.2) := by
  have heq : (fun p : Θ × Z => w p.1 p.2) =
      fun p : Θ × Z => ∑ z : Z, if p.2 = z then w p.1 z else 0 := by
    funext p
    simp
  rw [heq]
  refine Finset.measurable_sum _ fun z _ => ?_
  have hset : MeasurableSet {p : Θ × Z | p.2 = z} :=
    measurableSet_eq_fun measurable_snd measurable_const
  exact Measurable.ite hset ((hw z).comp measurable_fst) measurable_const

/-- Exact posterior Markov kernel `K(θ) = ∑ z, P(z | θ) • δ_{(θ, z)}` reconstructing the
eliminated discrete state `z : Z` given `θ : Θ`. -/
def discretePosteriorKernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z)) :
    Kernel Θ (Θ × Z) where
  toFun θ := ∑ z : Z, discretePosteriorProb w θ z • Measure.dirac (θ, z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq :
        (fun θ : Θ => (∑ z : Z, discretePosteriorProb w θ z • Measure.dirac (θ, z)) s) =
          fun θ : Θ => ∑ z : Z, discretePosteriorProb w θ z * s.indicator 1 (θ, z) := by
      funext θ
      simp [Measure.dirac_apply' _ hs]
    rw [heq]
    refine Finset.measurable_sum _ fun z _ => ?_
    refine (measurable_discretePosteriorProb w hw z).mul ?_
    exact (measurable_const.indicator hs).comp (measurable_id.prodMk measurable_const)

/-- `discretePosteriorKernel` is fiberwise over `Θ` whenever the marginal sum is finite. -/
theorem discretePosteriorKernel_fiberwise {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z))
    (hfin : ∀ θ, ∑ z : Z, w θ z ≠ ⊤) :
    IsFiberwiseKernel (discretePosteriorKernel w hw) := by
  intro θ S hS
  change (∑ z : Z, discretePosteriorProb w θ z • Measure.dirac (θ, z)) (S ×ˢ Set.univ) =
    S.indicator 1 θ
  by_cases hθ : θ ∈ S
  · simp [Measure.dirac_apply' _ (hS.prod MeasurableSet.univ), hθ,
      discretePosteriorProb_sum_one w θ (hfin θ)]
  · simp [Measure.dirac_apply' _ (hS.prod MeasurableSet.univ), hθ]

/-- General finite discrete marginalization soundness theorem (`FiberwiseSoundRewrite`). -/
theorem discrete_marginal_sound {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (μΘ : Measure Θ)
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z))
    (hfin : ∀ θ, ∑ z : Z, w θ z ≠ ⊤) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.count : Measure Z)).withDensity (fun p => w p.1 p.2))
      (μΘ.withDensity (fun θ => ∑ z : Z, w θ z))
      (discretePosteriorKernel w hw) where
  markov := ⟨fun θ => ⟨by
    change (∑ z : Z, discretePosteriorProb w θ z • Measure.dirac (θ, z)) Set.univ = 1
    simp [Measure.dirac_apply' _ MeasurableSet.univ]
    exact discretePosteriorProb_sum_one w θ (hfin θ)⟩⟩
  sound := by
    let K := discretePosteriorKernel w hw
    have hZ : Measurable (fun θ => ∑ z : Z, w θ z) :=
      Finset.measurable_sum _ fun z _ => hw z
    have hwp : Measurable (fun p : Θ × Z => w p.1 p.2) :=
      measurable_prod_fintype w hw
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul μΘ hZ (K.measurable_coe hs),
      withDensity_apply _ hs,
      ← lintegral_indicator hs,
      MeasureTheory.lintegral_prod _ (hwp.indicator hs).aemeasurable]
    refine lintegral_congr fun θ => ?_
    change (∑ z' : Z, w θ z') *
        (∑ z : Z, discretePosteriorProb w θ z • Measure.dirac (θ, z)) s =
      ∫⁻ z : Z, s.indicator (fun p => w p.1 p.2) (θ, z) ∂Measure.count
    simp [Measure.dirac_apply' _ hs, Finset.mul_sum, ← mul_assoc]
    rw [lintegral_count, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [marginal_mul_discretePosteriorProb w θ z (hfin θ)]
    by_cases hmem : (θ, z) ∈ s <;> simp [hmem]
  fiberwise := discretePosteriorKernel_fiberwise w hw hfin

/-- Measurability of `hmmJointWeight` in the continuous parameters `θ` for each fixed path `z`. -/
lemma measurable_hmmJointWeight {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ)
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (z : Fin (n + 1) → Fin S) :
    Measurable (fun θ => hmmJointWeight (π θ) (A θ) (e θ) z) := by
  unfold hmmJointWeight
  refine ((hπ (z 0)).mul (he 0 (z 0))).mul ?_
  exact Finset.measurable_prod _ fun t _ =>
    (hA (z t.castSucc) (z t.succ)).mul (he t.succ (z t.succ))

/-- Exact posterior Markov kernel on `Θ × (Fin (n + 1) → Fin S)` reconstructing the discrete HMM
state sequence `z` given `θ` from its exact posterior probabilities `w(θ, z) / Z(θ)` (proven
equal to the sequential FFBS backward-sampling law in `hmm_ffbs_factorization` when `Z(θ) ≠ 0`
and all `π`, `A`, `e` weights are finite; on the `ν`-null set `Z(θ) = 0`, the kernel falls back
to `Measure.dirac (θ, default)`). -/
def hmmPosteriorKernel {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s)) :
    Kernel Θ (Θ × (Fin (n + 1) → Fin S)) :=
  discretePosteriorKernel
    (fun θ z => hmmJointWeight (π θ) (A θ) (e θ) z)
    (measurable_hmmJointWeight n S π A e hπ hA he)

/-- Exact discrete marginalization for a hidden Markov model.

Eliminates the discrete state sequence `z : Fin (n + 1) → Fin S` from the joint HMM measure on
`Θ × (Fin (n + 1) → Fin S)`, exposing in its `FiberwiseSoundRewrite` type the reduced measure
weighted by the exact forward DP marginal `∑ s, hmmForwardVec (π θ) (A θ) n (e θ) s` together
with the exact fiberwise conditional posterior reconstruction kernel `hmmPosteriorKernel`
(whose point masses equal the sequential FFBS backward-sampling probabilities by
`hmm_ffbs_factorization` when `Z(θ) ≠ 0` and all `π`, `A`, `e` weights are finite; the `Z(θ) = 0`
set has reduced measure zero). -/
theorem hmm_marginal_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s ≠ ⊤) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.count : Measure (Fin (n + 1) → Fin S))).withDensity
        (fun p => hmmJointWeight (π p.1) (A p.1) (e p.1) p.2))
      (μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s))
      (hmmPosteriorKernel n S π A e hπ hA he) := by
  let w : Θ → (Fin (n + 1) → Fin S) → ℝ≥0∞ :=
    fun θ z => hmmJointWeight (π θ) (A θ) (e θ) z
  have hw : ∀ z, Measurable (fun θ => w θ z) :=
    measurable_hmmJointWeight n S π A e hπ hA he
  have hsum_eq : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z =
      ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s := fun θ =>
    (hmm_forward_eq_sum (π θ) (A θ) (e θ)).symm
  have hfin_w : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z ≠ ⊤ := fun θ => by
    rw [hsum_eq θ]
    exact hfin θ
  have base := discrete_marginal_sound μΘ w hw hfin_w
  have hν :
      μΘ.withDensity (fun θ => ∑ z : Fin (n + 1) → Fin S, w θ z) =
        μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s) := by
    congr 1
    funext θ
    exact hsum_eq θ
  simpa only [hν, hmmPosteriorKernel] using base

/-- Fiberwise preservation (`IsFiberwiseKernel`) for the HMM posterior reconstruction kernel. -/
theorem hmm_marginal_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s ≠ ⊤) :
    IsFiberwiseKernel (hmmPosteriorKernel n S π A e hπ hA he) :=
  discretePosteriorKernel_fiberwise _ (measurable_hmmJointWeight n S π A e hπ hA he)
    (fun θ => by rw [← hmm_forward_eq_sum]; exact hfin θ)

/-! ## Forward-Filtering Backward-Sampling (FFBS) Exact Posterior Factorization -/

/-- Single-step FFBS backward transition probability
`P(z_n = s_prev | z_{n+1} = s_next, y_{0..n}) = α_n(s_prev) A(s_prev, s_next) / ∑ s', α_n(s') A(s', s_next)`. -/
def hmmFfbsStepProb {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (s_next s_prev : Fin S) : ℝ≥0∞ :=
  let α := hmmForwardVec π A n (fun t => e t.castSucc)
  (α s_prev * A s_prev s_next) / ∑ s' : Fin S, α s' * A s' s_next

/-- Product of the `n` sequential FFBS backward transition probabilities for path `z`
conditioned on its terminal state `z (Fin.last n)`. -/
def hmmFfbsCondProb {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → Fin S → ℝ≥0∞) → (Fin (n + 1) → Fin S) → ℝ≥0∞
  | 0, _, _ => 1
  | n + 1, e, z =>
    hmmFfbsStepProb π A e (z (Fin.last (n + 1))) (z (Fin.last n).castSucc) *
      hmmFfbsCondProb π A n (fun t => e t.castSucc) (Fin.init z)

/-- Full sequential FFBS path probability: draw terminal state `z_n ~ α_n / ∑ s, α_n(s)`
and step backward from `t = n - 1` down to `0` using `hmmFfbsStepProb`. -/
def hmmFfbsPathProb {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  (hmmForwardVec π A n e (z (Fin.last n)) / ∑ s : Fin S, hmmForwardVec π A n e s) *
    hmmFfbsCondProb π A n e z

private lemma hmmForwardVec_ne_top {S : ℕ}
    {π : Fin S → ℝ≥0∞} {A : Fin S → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞), (∀ t s, e t s ≠ ⊤) →
      ∀ s, hmmForwardVec π A n e s ≠ ⊤
  | 0, e, he, s => ENNReal.mul_ne_top (hπ s) (he 0 s)
  | n + 1, e, he, s => by
    unfold hmmForwardVec
    refine ENNReal.mul_ne_top ?_ (he (Fin.last (n + 1)) s)
    refine ENNReal.sum_ne_top.mpr fun s_prev _ => ?_
    exact ENNReal.mul_ne_top
      (hmmForwardVec_ne_top hπ hA n (fun t => e t.castSucc) (fun t => he t.castSucc) s_prev)
      (hA s_prev s)

private lemma hmmJointWeight_le_forwardVec {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (z : Fin (n + 1) → Fin S) :
    hmmJointWeight π A e z ≤ hmmForwardVec π A n e (z (Fin.last n)) := by
  rw [hmm_forward_vec_eq_sum]
  have hmem := Finset.single_le_sum (f := fun z' : Fin (n + 1) → Fin S =>
    if z' (Fin.last n) = z (Fin.last n) then hmmJointWeight π A e z' else 0)
    (fun _ _ => bot_le) (Finset.mem_univ z)
  simpa using hmem

/-- Telescoping FFBS identity: multiplying the final forward DP weight `α_n(z_n)` by the
backward conditional chain `hmmFfbsCondProb` recovers the exact joint path weight
`hmmJointWeight π A e z`. -/
theorem hmm_forward_mul_ffbsCondProb {S : ℕ}
    {π : Fin S → ℝ≥0∞} {A : Fin S → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞), (∀ t s, e t s ≠ ⊤) →
      ∀ (z : Fin (n + 1) → Fin S),
        hmmForwardVec π A n e (z (Fin.last n)) * hmmFfbsCondProb π A n e z =
          hmmJointWeight π A e z
  | 0, e, _, z => by
    unfold hmmForwardVec hmmFfbsCondProb hmmJointWeight
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp [h0]
  | n + 1, e, he, z => by
    set e_prev : Fin (n + 1) → Fin S → ℝ≥0∞ := fun t => e t.castSucc
    set α_prev : Fin S → ℝ≥0∞ := hmmForwardVec π A n e_prev
    set s_last : Fin S := z (Fin.last (n + 1))
    set s_prev : Fin S := z (Fin.last n).castSucc
    set D : ℝ≥0∞ := ∑ s' : Fin S, α_prev s' * A s' s_last
    have hsnoc : z = Fin.snoc (Fin.init z) s_last := (Fin.snoc_init_self z).symm
    have hs_prev_eq : (Fin.init z) (Fin.last n) = s_prev := rfl
    have hD_fin : D ≠ ⊤ := by
      refine ENNReal.sum_ne_top.mpr fun s' _ => ENNReal.mul_ne_top ?_ (hA s' s_last)
      exact hmmForwardVec_ne_top hπ hA n e_prev (fun t => he t.castSucc) s'
    have ih := hmm_forward_mul_ffbsCondProb hπ hA n e_prev (fun t => he t.castSucc) (Fin.init z)
    rw [hs_prev_eq] at ih
    by_cases hD0 : D = 0
    · have hterm0 : α_prev s_prev * A s_prev s_last = 0 :=
        (Finset.sum_eq_zero_iff.mp hD0) s_prev (Finset.mem_univ s_prev)
      have hw_le : hmmJointWeight π A e_prev (Fin.init z) ≤ α_prev s_prev := by
        simpa [hs_prev_eq] using hmmJointWeight_le_forwardVec π A e_prev (Fin.init z)
      have hrhs0 : hmmJointWeight π A e z = 0 := by
        rw [hsnoc, hmmJointWeight_snoc, hs_prev_eq]
        have hle : hmmJointWeight π A e_prev (Fin.init z) * A s_prev s_last ≤
            α_prev s_prev * A s_prev s_last :=
          mul_le_mul_of_nonneg_right hw_le bot_le
        rw [hterm0, nonpos_iff_eq_zero] at hle
        rw [hle, zero_mul]
      have hlhs0 : hmmForwardVec π A (n + 1) e s_last = 0 := by
        change D * e (Fin.last (n + 1)) s_last = 0
        rw [hD0, zero_mul]
      rw [hlhs0, zero_mul, hrhs0]
    · change (D * e (Fin.last (n + 1)) s_last) *
          (((α_prev s_prev * A s_prev s_last) / D) *
            hmmFfbsCondProb π A n e_prev (Fin.init z)) = _
      have hcancel : D * ((α_prev s_prev * A s_prev s_last) / D) =
          α_prev s_prev * A s_prev s_last :=
        ENNReal.mul_div_cancel hD0 hD_fin
      calc
        (D * e (Fin.last (n + 1)) s_last) *
            (((α_prev s_prev * A s_prev s_last) / D) *
              hmmFfbsCondProb π A n e_prev (Fin.init z))
            = (D * ((α_prev s_prev * A s_prev s_last) / D)) *
                hmmFfbsCondProb π A n e_prev (Fin.init z) *
                e (Fin.last (n + 1)) s_last := by ring
        _ = (α_prev s_prev * hmmFfbsCondProb π A n e_prev (Fin.init z)) *
              A s_prev s_last * e (Fin.last (n + 1)) s_last := by rw [hcancel]; ring
        _ = hmmJointWeight π A e_prev (Fin.init z) *
              A s_prev s_last * e (Fin.last (n + 1)) s_last := by rw [ih]
        _ = hmmJointWeight π A e (Fin.snoc (Fin.init z) s_last) := by
              rw [hmmJointWeight_snoc, hs_prev_eq]
        _ = hmmJointWeight π A e z := by rw [← hsnoc]

/-- Exact equivalence between sequential FFBS backward-sampling probabilities computed from
`hmmForwardVec` and the exact joint posterior `discretePosteriorProb` used in
`hmm_marginal_sound`. -/
theorem hmm_ffbs_factorization {n S : ℕ} [NeZero S]
    {π : Fin S → ℝ≥0∞} {A : Fin S → Fin S → ℝ≥0∞} {e : Fin (n + 1) → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) (he : ∀ t s, e t s ≠ ⊤)
    (hpos : ∑ s : Fin S, hmmForwardVec π A n e s ≠ 0)
    (z : Fin (n + 1) → Fin S) :
    hmmFfbsPathProb π A e z =
      discretePosteriorProb (fun (_ : Unit) => hmmJointWeight π A e) () z := by
  unfold hmmFfbsPathProb discretePosteriorProb
  have hsum : ∑ z' : Fin (n + 1) → Fin S, hmmJointWeight π A e z' =
      ∑ s : Fin S, hmmForwardVec π A n e s := (hmm_forward_eq_sum π A e).symm
  simp only [hsum, hpos, ↓reduceIte]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc,
    hmm_forward_mul_ffbsCondProb hπ hA n e he z]

/-! ## Exact Marginalized HMM Deletion Likelihood (LOO-CV) -/

/-- Emission table with observation at step `k` deleted (replaced by likelihood `1` while
retaining the initial weight `π` and every transition `A`). -/
def hmmDeleteEmission {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (n + 1) → Fin S → ℝ≥0∞ :=
  fun t s => if t = k then 1 else e t s

/-- Exact single-step emission factorization: the full joint path weight equals the
step-`k`-deleted path weight multiplied by the held-out emission `e k (z k)`. -/
theorem hmmJointWeight_eq_delete_mul {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1)) (z : Fin (n + 1) → Fin S) :
    hmmJointWeight π A e z =
      hmmJointWeight π A (hmmDeleteEmission e k) z * e k (z k) := by
  unfold hmmJointWeight hmmDeleteEmission
  refine Fin.cases ?_ ?_ k
  · simp only [↓reduceIte, mul_one]
    have hprod :
        ∏ t : Fin n, A (z t.castSucc) (z t.succ) * (if t.succ = 0 then 1 else e t.succ (z t.succ)) =
          ∏ t : Fin n, A (z t.castSucc) (z t.succ) * e t.succ (z t.succ) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [Fin.succ_ne_zero]
    rw [hprod]
    ring
  · intro j
    have h0 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [h0, ↓reduceIte]
    have hprod :
        (∏ t : Fin n,
            A (z t.castSucc) (z t.succ) *
              (if t.succ = j.succ then 1 else e t.succ (z t.succ))) * e j.succ (z j.succ) =
          ∏ t : Fin n, A (z t.castSucc) (z t.succ) * e t.succ (z t.succ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun t : Fin n => A (z t.castSucc) (z t.succ) * e t.succ (z t.succ))
          (Finset.mem_univ j)]
      have herase :
          ∏ t ∈ Finset.univ.erase j,
              A (z t.castSucc) (z t.succ) *
                (if t.succ = j.succ then 1 else e t.succ (z t.succ)) =
            ∏ t ∈ Finset.univ.erase j, A (z t.castSucc) (z t.succ) * e t.succ (z t.succ) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        have hne : t.succ ≠ j.succ := fun h =>
          (Finset.ne_of_mem_erase ht) (Fin.succ_injective _ h)
        simp [hne]
      rw [herase]
      simp only [↓reduceIte, mul_one]
      ring
    rw [← hprod]
    ring

/-- Exact marginalized HMM leave-one-out predictive identity:
`∑ z, P(z | y_{-k}, θ) * e_k(z_k) = Z(y; θ) / Z(y_{-k}; θ)`,
justifying `log p(y_k | y_{-k}, θ) = ℓ_marg(y; θ) - ℓ_marg(y_{-k}; θ)` where `y_{-k}` retains
all Markov transitions at step `k` and replaces only the step-`k` emission with `1`. -/
theorem hmm_deletion_loo_identity {n S : ℕ} [NeZero S]
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1))
    (hpos : ∑ s : Fin S, hmmForwardVec π A n (hmmDeleteEmission e k) s ≠ 0)
    (hfin : ∑ s : Fin S, hmmForwardVec π A n (hmmDeleteEmission e k) s ≠ ⊤) :
    (∑ s : Fin S, hmmForwardVec π A n e s) /
        (∑ s : Fin S, hmmForwardVec π A n (hmmDeleteEmission e k) s) =
      ∑ z : Fin (n + 1) → Fin S,
        discretePosteriorProb (fun (_ : Unit) => hmmJointWeight π A (hmmDeleteEmission e k)) () z *
          e k (z k) := by
  rw [hmm_forward_eq_sum π A e, hmm_forward_eq_sum π A (hmmDeleteEmission e k)]
  have hpos' : ∑ z : Fin (n + 1) → Fin S, hmmJointWeight π A (hmmDeleteEmission e k) z ≠ 0 := by
    rwa [← hmm_forward_eq_sum]
  have hfin' : ∑ z : Fin (n + 1) → Fin S, hmmJointWeight π A (hmmDeleteEmission e k) z ≠ ⊤ := by
    rwa [← hmm_forward_eq_sum]
  simp_rw [hmmJointWeight_eq_delete_mul π A e k]
  unfold discretePosteriorProb
  simp only [hpos', ↓reduceIte, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Grouping the exhaustive deleted-emission path sum by state `z k = s` shows that summing
over `s` weighted by `e k s` recovers `Z(y; θ)` and unweighted recovers `Z(y_{-k}; θ)`.
See `hmm_forward_backward_state_marginal` and `hmm_forward_backward_deletion_marginal` below
for the exact `O(T S²)` forward-backward DP message-passing identity
`α_pred(k, s) * β(k, s)`. -/
theorem hmm_deletion_state_marginal {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1)) :
    (∑ s : Fin S,
        (∑ z : Fin (n + 1) → Fin S,
            if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) * e k s) =
      ∑ s : Fin S, hmmForwardVec π A n e s ∧
    (∑ s : Fin S,
        ∑ z : Fin (n + 1) → Fin S,
          if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) =
      ∑ s : Fin S, hmmForwardVec π A n (hmmDeleteEmission e k) s := by
  constructor
  · rw [hmm_forward_eq_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hmmJointWeight_eq_delete_mul π A e k z]
    have hpick :
        (∑ s : Fin S,
            (if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) * e k s) =
          ∑ s : Fin S,
            if s = z k then hmmJointWeight π A (hmmDeleteEmission e k) z * e k s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : z k = s
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hpick]
    simp
  · rw [hmm_forward_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp

/-! ## Backward DP Message Passing (`β`) and Exact `α_pred · β` Factorization -/

/-- Backward DP message vector `β(r, e_suf, s)` summing the weights of all suffix paths of `r`
transitions starting from state `s` with future emissions `e_suf : Fin r → Fin S → ℝ≥0∞`
(the `ℝ≥0∞` time-homogeneous analogue of `Cascade.Transforms.HiddenMarkov.backward`). -/
def hmmBackwardVec {S : ℕ} (A : Fin S → Fin S → ℝ≥0∞) :
    (r : ℕ) → (Fin r → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, _, _ => 1
  | r + 1, e, s =>
    ∑ s_next : Fin S,
      A s s_next * e 0 s_next * hmmBackwardVec A r (fun t => e t.succ) s_next

/-- Prefix emissions `e_0, …, e_k` up to step `k : Fin (n + 1)`. -/
def hmmPrefixEmissions {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (k.val + 1) → Fin S → ℝ≥0∞ :=
  fun t => e ⟨t.val, by omega⟩

/-- Suffix emissions `e_{k+1}, …, e_n` strictly after step `k : Fin (n + 1)`. -/
def hmmSuffixEmissions {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (n - k.val) → Fin S → ℝ≥0∞ :=
  fun t => e ⟨k.val + 1 + t.val, by omega⟩

/-- Predictive forward message `α_pred(k, s)` at step `k : Fin (n + 1)` before multiplying by the
step-`k` emission `e k s`: equals `π s` at `k = 0` and `∑ s_prev, α_{k-1}(s_prev) * A s_prev s`
at `k > 0`. -/
def hmmPredForwardVec {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) (s : Fin S) : ℝ≥0∞ :=
  hmmForwardVec π A k.val (hmmDeleteEmission (hmmPrefixEmissions e k) (Fin.last k.val)) s

private lemma hmmForwardVec_mul_last_eq {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (k : ℕ) (e : Fin (k + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVec π A k (hmmDeleteEmission e (Fin.last k)) s * e (Fin.last k) s =
        hmmForwardVec π A k e s
  | 0, e, s => by
    unfold hmmForwardVec hmmDeleteEmission
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp [h0]
  | k + 1, e, s => by
    unfold hmmForwardVec hmmDeleteEmission
    have hcast :
        (fun t : Fin (k + 1) =>
            fun s' => if t.castSucc = Fin.last (k + 1) then 1 else e t.castSucc s') =
          fun t : Fin (k + 1) => e t.castSucc := by
      funext t s'
      have hne : t.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last t
      simp [hne]
    simp only [↓reduceIte, mul_one, hcast]

private lemma hmmForwardVec_eq_cast {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ {m n : ℕ} (h : m = n) (e₁ : Fin (m + 1) → Fin S → ℝ≥0∞)
      (e₂ : Fin (n + 1) → Fin S → ℝ≥0∞)
      (_ : ∀ (i : Fin (m + 1)) (s : Fin S), e₁ i s = e₂ ⟨i.val, by omega⟩ s)
      (s : Fin S),
      hmmForwardVec π A m e₁ s = hmmForwardVec π A n e₂ s
  | m, _, rfl, e₁, e₂, he, s => by
    have hfun : e₁ = e₂ := by
      funext i s'
      exact he i s'
    rw [hfun]

/-- Exact forward-backward likelihood split (`∑ s, α_k(s) * β_r(s) = ∑ s, α_{k+r}(s)`),
the `ℝ≥0∞` analogue of `Cascade.Transforms.HiddenMarkov.likelihood_split`. -/
theorem hmm_forward_backward_split {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (r k : ℕ) (e : Fin (k + r + 1) → Fin S → ℝ≥0∞),
      ∑ s : Fin S,
        hmmForwardVec π A k (fun t => e ⟨t.val, by omega⟩) s *
          hmmBackwardVec A r (fun t => e ⟨k + 1 + t.val, by omega⟩) s =
        ∑ s : Fin S, hmmForwardVec π A (k + r) e s
  | 0, k, e => by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hmmBackwardVec, mul_one]
    exact hmmForwardVec_eq_cast π A rfl _ _ (fun _ _ => rfl) s
  | r + 1, k, e => by
    have hstep :
        (∑ s : Fin S,
            hmmForwardVec π A k (fun t => e ⟨t.val, by omega⟩) s *
              hmmBackwardVec A (r + 1) (fun t => e ⟨k + 1 + t.val, by omega⟩) s) =
          ∑ s_next : Fin S,
            hmmForwardVec π A (k + 1) (fun t => e ⟨t.val, by omega⟩) s_next *
              hmmBackwardVec A r (fun t => e ⟨(k + 1) + 1 + t.val, by omega⟩) s_next := by
      have hback : ∀ s : Fin S,
          hmmBackwardVec A (r + 1) (fun t => e ⟨k + 1 + t.val, by omega⟩) s =
            ∑ s_next : Fin S,
              A s s_next * e ⟨k + 1, by omega⟩ s_next *
                hmmBackwardVec A r (fun t => e ⟨k + 1 + 1 + t.val, by omega⟩) s_next := fun s => by
        change ∑ s_next : Fin S,
            A s s_next * e ⟨k + 1 + (0 : Fin (r + 1)).val, by omega⟩ s_next *
              hmmBackwardVec A r (fun t => e ⟨k + 1 + t.succ.val, by omega⟩) s_next = _
        refine Finset.sum_congr rfl fun s_next _ => ?_
        have htail :
            (fun t : Fin r => e ⟨k + 1 + t.succ.val, by omega⟩) =
              fun t : Fin r => e ⟨k + 1 + 1 + t.val, by omega⟩ := by
          funext t s'
          congr 1
          ext
          dsimp only [Fin.val_succ]
          omega
        rw [htail]
        congr 2
      have hfwd : ∀ s_next : Fin S,
          hmmForwardVec π A (k + 1) (fun t => e ⟨t.val, by omega⟩) s_next =
            (∑ s : Fin S, hmmForwardVec π A k (fun t => e ⟨t.val, by omega⟩) s * A s s_next) *
              e ⟨k + 1, by omega⟩ s_next := fun s_next => rfl
      simp_rw [hback, hfwd, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_next _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hstep]
    have hlen : k + 1 + r = k + (r + 1) := by omega
    let e' : Fin (k + 1 + r + 1) → Fin S → ℝ≥0∞ := fun t => e ⟨t.val, by omega⟩
    have ih := hmm_forward_backward_split π A r (k + 1) e'
    have hlhs :
        (∑ s : Fin S,
            hmmForwardVec π A (k + 1) (fun t => e ⟨t.val, by omega⟩) s *
              hmmBackwardVec A r (fun t => e ⟨k + 1 + 1 + t.val, by omega⟩) s) =
          ∑ s : Fin S,
            hmmForwardVec π A (k + 1) (fun t => e' ⟨t.val, by omega⟩) s *
              hmmBackwardVec A r (fun t => e' ⟨k + 1 + 1 + t.val, by omega⟩) s := rfl
    rw [hlhs, ih]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact hmmForwardVec_eq_cast π A hlen e' e (fun _ _ => rfl) s

/-- Exact single-sweep forward-backward message-passing identity for step `k` and state `s`:
the product `α_pred(k, s) * β(k, s)` equals the exact sum of deleted-emission path weights
passing through `z k = s`, and multiplying by `e k s` equals the exact sum of full path weights
passing through `z k = s`. -/
theorem hmm_forward_backward_state_marginal {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1)) (s : Fin S) :
    hmmPredForwardVec π A e k s * hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s =
        (∑ z : Fin (n + 1) → Fin S,
            if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) ∧
      hmmPredForwardVec π A e k s * e k s *
          hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s =
        (∑ z : Fin (n + 1) → Fin S,
            if z k = s then hmmJointWeight π A e z else 0) := by
  let ePin : Fin (n + 1) → Fin S → ℝ≥0∞ :=
    fun t s' => if t = k then (if s' = s then 1 else 0) else e t s'
  have hlen : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  let ePin' : Fin (k.val + (n - k.val) + 1) → Fin S → ℝ≥0∞ := fun t => ePin ⟨t.val, by omega⟩
  have hsplit := hmm_forward_backward_split π A (n - k.val) k.val ePin'
  have hpref : ∀ s' : Fin S,
      hmmForwardVec π A k.val (fun t => ePin' ⟨t.val, by omega⟩) s' =
        if s' = s then hmmPredForwardVec π A e k s else 0 := by
    intro s'
    have hmul := hmmForwardVec_mul_last_eq π A k.val (fun t => ePin' ⟨t.val, by omega⟩) s'
    have hdel :
        hmmDeleteEmission (fun t : Fin (k.val + 1) => ePin' ⟨t.val, by omega⟩) (Fin.last k.val) =
          hmmDeleteEmission (hmmPrefixEmissions e k) (Fin.last k.val) := by
      funext t s''
      unfold hmmDeleteEmission hmmPrefixEmissions ePin' ePin
      by_cases ht : t = Fin.last k.val
      · simp [ht]
      · have hne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ k := by
          intro heq
          have hv : t.val = k.val := congrArg Fin.val heq
          exact ht (Fin.ext hv)
        simp [ht, hne]
    have hlast : ePin' ⟨(Fin.last k.val).val, by omega⟩ s' = if s' = s then 1 else 0 := by
      simp [ePin', ePin, Fin.ext_iff]
    rw [← hmul, hdel, hlast]
    by_cases hs' : s' = s
    · subst hs'
      simp [hmmPredForwardVec]
    · simp [hs']
  have hsuf :
      (fun t : Fin (n - k.val) => ePin' ⟨k.val + 1 + t.val, by omega⟩) =
        hmmSuffixEmissions e k := by
    funext t s'
    unfold hmmSuffixEmissions ePin' ePin
    have hne : (⟨k.val + 1 + t.val, by omega⟩ : Fin (n + 1)) ≠ k := by
      intro heq
      have hval : k.val + 1 + t.val = k.val := congrArg Fin.val heq
      omega
    simp [hne]
  have hlhs_eq :
      (∑ s' : Fin S,
          hmmForwardVec π A k.val (fun t => ePin' ⟨t.val, by omega⟩) s' *
            hmmBackwardVec A (n - k.val) (fun t => ePin' ⟨k.val + 1 + t.val, by omega⟩) s') =
        hmmPredForwardVec π A e k s *
          hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s := by
    simp_rw [hpref, hsuf]
    have hpick :
        (∑ s' : Fin S,
            (if s' = s then hmmPredForwardVec π A e k s else 0) *
              hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s') =
          ∑ s' : Fin S,
            if s' = s then
              hmmPredForwardVec π A e k s *
                hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s'
            else 0 := by
      refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp
    rw [hpick]
    simp
  have hrhs_eq :
      (∑ s' : Fin S, hmmForwardVec π A (k.val + (n - k.val)) ePin' s') =
        ∑ z : Fin (n + 1) → Fin S,
          if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0 := by
    have hcast :
        (∑ s' : Fin S, hmmForwardVec π A (k.val + (n - k.val)) ePin' s') =
          ∑ s' : Fin S, hmmForwardVec π A n ePin s' := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      exact hmmForwardVec_eq_cast π A hlen ePin' ePin (fun _ _ => rfl) s'
    rw [hcast, hmm_forward_eq_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hmmJointWeight_eq_delete_mul π A ePin k z]
    have hdel_pin : hmmDeleteEmission ePin k = hmmDeleteEmission e k := by
      funext t s'
      unfold hmmDeleteEmission ePin
      split_ifs with ht <;> simp
    rw [hdel_pin]
    simp only [ePin, ↓reduceIte]
    by_cases hzk : z k = s <;> simp [hzk]
  have h1 :
      hmmPredForwardVec π A e k s * hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s =
        ∑ z : Fin (n + 1) → Fin S,
          if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0 := by
    rw [← hlhs_eq, hsplit, hrhs_eq]
  refine ⟨h1, ?_⟩
  calc
    hmmPredForwardVec π A e k s * e k s *
        hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s
        = (hmmPredForwardVec π A e k s *
            hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s) * e k s := by ring
    _ = (∑ z : Fin (n + 1) → Fin S,
          if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) * e k s := by
          rw [h1]
    _ = ∑ z : Fin (n + 1) → Fin S,
          if z k = s then hmmJointWeight π A e z else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzk : z k = s
          · simp [hzk, hmmJointWeight_eq_delete_mul π A e k z]
          · simp [hzk]

/-- Exact single-sweep forward-backward LOO deletion marginal identities:
1. `∑ s, α_pred(k, s) * e_k(s) * β(k, s) = Z(y; θ)`.
2. `∑ s, α_pred(k, s) * β(k, s) = Z(y_{-k}; θ)`. -/
theorem hmm_forward_backward_deletion_marginal {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1)) :
    (∑ s : Fin S,
        hmmPredForwardVec π A e k s * e k s *
          hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s) =
      ∑ s : Fin S, hmmForwardVec π A n e s ∧
    (∑ s : Fin S,
        hmmPredForwardVec π A e k s *
          hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s) =
      ∑ s : Fin S, hmmForwardVec π A n (hmmDeleteEmission e k) s := by
  have hdel := hmm_deletion_state_marginal π A e k
  constructor
  · have heq :
        (∑ s : Fin S,
            hmmPredForwardVec π A e k s * e k s *
              hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s) =
          ∑ s : Fin S,
            (∑ z : Fin (n + 1) → Fin S,
                if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0) * e k s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← (hmm_forward_backward_state_marginal π A e k s).1]
      ring
    rw [heq, hdel.1]
  · have heq :
        (∑ s : Fin S,
            hmmPredForwardVec π A e k s *
              hmmBackwardVec A (n - k.val) (hmmSuffixEmissions e k) s) =
          ∑ s : Fin S,
            ∑ z : Fin (n + 1) → Fin S,
              if z k = s then hmmJointWeight π A (hmmDeleteEmission e k) z else 0 := by
      refine Finset.sum_congr rfl fun s _ =>
        (hmm_forward_backward_state_marginal π A e k s).1
    rw [heq, hdel.2]

end NumenomicsPPL

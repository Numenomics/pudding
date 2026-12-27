import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
# Exact discrete marginalization with the HMM forward algorithm and FFBS

* `hmmJointWeight` — unnormalized joint weight `w(θ, z)` of a discrete HMM state sequence
  `z : Fin (n + 1) → Fin S` given initial weights `π`, transition matrix `A`, and emissions `e`.
* `hmmForwardVec` — forward DP recursion `α_n(s)` computing the sum of weights of all paths
  ending in state `s` at step `n`.
* `hmmJointWeight_snoc` — exact one-step factorization underlying forward-filtering
  backward-sampling (FFBS).
* `hmm_forward_vec_eq_sum` — DP invariant matching the exact path sum ending in `s`.
* `hmm_forward_eq_sum` — exact equivalence `∑ s, hmmForwardVec π A n e s = ∑ z, hmmJointWeight π A e z`.
* `discrete_marginal_sound` — general finite discrete marginalization `SoundRewrite` with exact
  normalized posterior reconstruction kernel over `Θ × Z`.
* `hmm_marginal_sound` — `SoundRewrite` eliminating the discrete HMM state sequence
  `Fin (n + 1) → Fin S`, replacing the joint measure on `Θ × (Fin (n + 1) → Fin S)` with the
  forward-algorithm marginal measure on `Θ` and exact posterior conditional kernel.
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

/-- General finite discrete marginalization soundness theorem (`SoundRewrite`). -/
def discrete_marginal_sound {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (μΘ : Measure Θ)
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z))
    (hfin : ∀ θ, ∑ z : Z, w θ z ≠ ⊤) :
    SoundRewrite (Θ × Z) Θ
      ((μΘ.prod (Measure.count : Measure Z)).withDensity (fun p => w p.1 p.2)) where
  ν := μΘ.withDensity (fun θ => ∑ z : Z, w θ z)
  K := discretePosteriorKernel w hw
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

/-- Exact discrete marginalization for a hidden Markov model.

Eliminates the discrete state sequence `z : Fin (n + 1) → Fin S` from the joint HMM measure on
`Θ × (Fin (n + 1) → Fin S)`, producing the reduced measure weighted by the exact forward DP
marginal `∑ s, hmmForwardVec (π θ) (A θ) n (e θ) s` together with the exact conditional
posterior reconstruction kernel (sampled via FFBS at runtime). -/
def hmm_marginal_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s ≠ ⊤) :
    SoundRewrite (Θ × (Fin (n + 1) → Fin S)) Θ
      ((μΘ.prod (Measure.count : Measure (Fin (n + 1) → Fin S))).withDensity
        (fun p => hmmJointWeight (π p.1) (A p.1) (e p.1) p.2)) := by
  let w : Θ → (Fin (n + 1) → Fin S) → ℝ≥0∞ :=
    fun θ z => hmmJointWeight (π θ) (A θ) (e θ) z
  have hw : ∀ z, Measurable (fun θ => w θ z) := fun z => by
    unfold w hmmJointWeight
    refine ((hπ (z 0)).mul (he 0 (z 0))).mul ?_
    exact Finset.measurable_prod _ fun t _ => (hA (z t.castSucc) (z t.succ)).mul (he t.succ (z t.succ))
  have hsum_eq : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z =
      ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s := fun θ =>
    (hmm_forward_eq_sum (π θ) (A θ) (e θ)).symm
  have hfin_w : ∀ θ, ∑ z : Fin (n + 1) → Fin S, w θ z ≠ ⊤ := fun θ => by
    rw [hsum_eq θ]
    exact hfin θ
  let base := discrete_marginal_sound μΘ w hw hfin_w
  exact
    { ν := μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s)
      K := base.K
      markov := base.markov
      sound := by
        have hν :
            μΘ.withDensity (fun θ => ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s) =
              base.ν := by
          congr 1
          funext θ
          exact (hsum_eq θ).symm
        rw [hν]
        exact base.sound }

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

/-- Grouping the deleted-emission marginal by state `z k = s` shows that the single-sweep
forward-backward product `∑ s, α_pred(k, s) * β(k, s)` equals `Z(y_{-k}; θ)` while
`∑ s, α_pred(k, s) * e_k(s) * β(k, s)` equals `Z(y; θ)`. -/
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

end NumenomicsPPL

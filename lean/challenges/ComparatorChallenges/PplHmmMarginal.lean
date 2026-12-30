import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.HmmMarginal`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-! ## HMM Joint Weight and Forward DP Recursion -/

def hmmJointWeight {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  π (z 0) * e 0 (z 0) *
    ∏ t : Fin n, A (z t.castSucc) (z t.succ) * e t.succ (z t.succ)

def hmmForwardVec {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, e, s => π s * e 0 s
  | n + 1, e, s_next =>
    (∑ s_prev : Fin S,
      hmmForwardVec π A n (fun t => e t.castSucc) s_prev * A s_prev s_next) *
      e (Fin.last (n + 1)) s_next

theorem hmmJointWeight_snoc {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (z_prev : Fin (n + 1) → Fin S) (s_last : Fin S) :
    hmmJointWeight π A e (Fin.snoc z_prev s_last) =
      hmmJointWeight π A (fun t => e t.castSucc) z_prev *
        A (z_prev (Fin.last n)) s_last *
        e (Fin.last (n + 1)) s_last := by
  sorry

theorem hmm_forward_vec_eq_sum {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVec π A n e s =
        ∑ z : Fin (n + 1) → Fin S, if z (Fin.last n) = s then hmmJointWeight π A e z else 0 := by
  sorry

theorem hmm_forward_eq_sum {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞) :
    ∑ s : Fin S, hmmForwardVec π A n e s =
      ∑ z : Fin (n + 1) → Fin S, hmmJointWeight π A e z := by
  sorry

/-! ## Finite Discrete Marginalization & Exact Posterior Kernel (`SoundRewrite`) -/

def discretePosteriorProb {Θ Z : Type*} [Fintype Z] [DecidableEq Z] [Inhabited Z]
    (w : Θ → Z → ℝ≥0∞) (θ : Θ) (z : Z) : ℝ≥0∞ :=
  if ∑ z' : Z, w θ z' = 0 then
    if z = default then 1 else 0
  else
    w θ z / ∑ z' : Z, w θ z'

private lemma measurable_discretePosteriorProb {Θ Z : Type*} [MeasurableSpace Θ]
    [Fintype Z] [DecidableEq Z] [Inhabited Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z)) (z : Z) :
    Measurable (fun θ => discretePosteriorProb w θ z) := by
  sorry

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

theorem discretePosteriorKernel_fiberwise {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z))
    (hfin : ∀ θ, ∑ z : Z, w θ z ≠ ⊤) :
    IsFiberwiseKernel (discretePosteriorKernel w hw) := by
  sorry

theorem discrete_marginal_sound {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    [Fintype Z] [DecidableEq Z] [Inhabited Z] [DiscreteMeasurableSpace Z]
    (μΘ : Measure Θ)
    (w : Θ → Z → ℝ≥0∞) (hw : ∀ z, Measurable (fun θ => w θ z))
    (hfin : ∀ θ, ∑ z : Z, w θ z ≠ ⊤) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.count : Measure Z)).withDensity (fun p => w p.1 p.2))
      (μΘ.withDensity (fun θ => ∑ z : Z, w θ z))
      (discretePosteriorKernel w hw) := by
  sorry

lemma measurable_hmmJointWeight {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ)
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (z : Fin (n + 1) → Fin S) :
    Measurable (fun θ => hmmJointWeight (π θ) (A θ) (e θ) z) := by
  sorry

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
  sorry

theorem hmm_marginal_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ i j, Measurable (fun θ => A θ i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVec (π θ) (A θ) n (e θ) s ≠ ⊤) :
    IsFiberwiseKernel (hmmPosteriorKernel n S π A e hπ hA he) := by
  sorry

/-! ## Forward-Filtering Backward-Sampling (FFBS) Exact Posterior Factorization -/

def hmmFfbsStepProb {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (s_next s_prev : Fin S) : ℝ≥0∞ :=
  let α := hmmForwardVec π A n (fun t => e t.castSucc)
  (α s_prev * A s_prev s_next) / ∑ s' : Fin S, α s' * A s' s_next

def hmmFfbsCondProb {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → Fin S → ℝ≥0∞) → (Fin (n + 1) → Fin S) → ℝ≥0∞
  | 0, _, _ => 1
  | n + 1, e, z =>
    hmmFfbsStepProb π A e (z (Fin.last (n + 1))) (z (Fin.last n).castSucc) *
      hmmFfbsCondProb π A n (fun t => e t.castSucc) (Fin.init z)

def hmmFfbsPathProb {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  (hmmForwardVec π A n e (z (Fin.last n)) / ∑ s : Fin S, hmmForwardVec π A n e s) *
    hmmFfbsCondProb π A n e z

theorem hmm_forward_mul_ffbsCondProb {S : ℕ}
    {π : Fin S → ℝ≥0∞} {A : Fin S → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞), (∀ t s, e t s ≠ ⊤) →
      ∀ (z : Fin (n + 1) → Fin S),
        hmmForwardVec π A n e (z (Fin.last n)) * hmmFfbsCondProb π A n e z =
          hmmJointWeight π A e z := by
  sorry

theorem hmm_ffbs_factorization {n S : ℕ} [NeZero S]
    {π : Fin S → ℝ≥0∞} {A : Fin S → Fin S → ℝ≥0∞} {e : Fin (n + 1) → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤) (he : ∀ t s, e t s ≠ ⊤)
    (hpos : ∑ s : Fin S, hmmForwardVec π A n e s ≠ 0)
    (z : Fin (n + 1) → Fin S) :
    hmmFfbsPathProb π A e z =
      discretePosteriorProb (fun (_ : Unit) => hmmJointWeight π A e) () z := by
  sorry

/-! ## Exact Marginalized HMM Deletion Likelihood (LOO-CV) -/

def hmmDeleteEmission {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (n + 1) → Fin S → ℝ≥0∞ :=
  fun t s => if t = k then 1 else e t s

theorem hmmJointWeight_eq_delete_mul {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞)
    (k : Fin (n + 1)) (z : Fin (n + 1) → Fin S) :
    hmmJointWeight π A e z =
      hmmJointWeight π A (hmmDeleteEmission e k) z * e k (z k) := by
  sorry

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
  sorry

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
  sorry

/-! ## Backward DP Message Passing (`β`) and Exact `α_pred · β` Factorization -/

def hmmBackwardVec {S : ℕ} (A : Fin S → Fin S → ℝ≥0∞) :
    (r : ℕ) → (Fin r → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, _, _ => 1
  | r + 1, e, s =>
    ∑ s_next : Fin S,
      A s s_next * e 0 s_next * hmmBackwardVec A r (fun t => e t.succ) s_next

def hmmPrefixEmissions {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (k.val + 1) → Fin S → ℝ≥0∞ :=
  fun t => e ⟨t.val, by omega⟩

def hmmSuffixEmissions {n S : ℕ} (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) :
    Fin (n - k.val) → Fin S → ℝ≥0∞ :=
  fun t => e ⟨k.val + 1 + t.val, by omega⟩

def hmmPredForwardVec {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (k : Fin (n + 1)) (s : Fin S) : ℝ≥0∞ :=
  hmmForwardVec π A k.val (hmmDeleteEmission (hmmPrefixEmissions e k) (Fin.last k.val)) s

theorem hmm_forward_backward_split {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (r k : ℕ) (e : Fin (k + r + 1) → Fin S → ℝ≥0∞),
      ∑ s : Fin S,
        hmmForwardVec π A k (fun t => e ⟨t.val, by omega⟩) s *
          hmmBackwardVec A r (fun t => e ⟨k + 1 + t.val, by omega⟩) s =
        ∑ s : Fin S, hmmForwardVec π A (k + r) e s := by
  sorry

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
  sorry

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
  sorry

end NumenomicsPPL

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.HmmMarginal
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.HmmTimeVarying`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-! ## Time-Inhomogeneous HMM Joint Weight and Forward DP Recursion -/

def hmmJointWeightTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  π (z 0) * e 0 (z 0) *
    ∏ t : Fin n, A t (z t.castSucc) (z t.succ) * e t.succ (z t.succ)

def hmmForwardVecTimeVarying {S : ℕ} (π : Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin n → Fin S → Fin S → ℝ≥0∞) →
      (Fin (n + 1) → Fin S → ℝ≥0∞) → Fin S → ℝ≥0∞
  | 0, _, e, s => π s * e 0 s
  | n + 1, A, e, s_next =>
    (∑ s_prev : Fin S,
      hmmForwardVecTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc) s_prev *
        A (Fin.last n) s_prev s_next) *
      e (Fin.last (n + 1)) s_next

theorem hmmJointWeightTimeVarying_const_eq {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) :
    hmmJointWeightTimeVarying π (fun _ => A) e z = hmmJointWeight π A e z := by
  sorry

theorem hmmForwardVecTimeVarying_const_eq {S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin S → Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVecTimeVarying π n (fun _ => A) e s = hmmForwardVec π A n e s := by
  sorry

theorem hmmJointWeightTimeVarying_snoc {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin (n + 1) → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (z_prev : Fin (n + 1) → Fin S) (s_last : Fin S) :
    hmmJointWeightTimeVarying π A e (Fin.snoc z_prev s_last) =
      hmmJointWeightTimeVarying π (fun t => A t.castSucc) (fun t => e t.castSucc) z_prev *
        A (Fin.last n) (z_prev (Fin.last n)) s_last *
        e (Fin.last (n + 1)) s_last := by
  sorry

theorem hmm_timeVarying_forward_vec_eq_sum {S : ℕ} (π : Fin S → ℝ≥0∞) :
    ∀ (n : ℕ) (A : Fin n → Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞) (s : Fin S),
      hmmForwardVecTimeVarying π n A e s =
        ∑ z : Fin (n + 1) → Fin S,
          if z (Fin.last n) = s then hmmJointWeightTimeVarying π A e z else 0 := by
  sorry

theorem hmm_timeVarying_forward_eq_sum {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) :
    ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s =
      ∑ z : Fin (n + 1) → Fin S, hmmJointWeightTimeVarying π A e z := by
  sorry

/-! ## Measure-Level `FiberwiseSoundRewrite` for Time-Inhomogeneous HMMs -/

lemma measurable_hmmJointWeightTimeVarying {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ)
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (z : Fin (n + 1) → Fin S) :
    Measurable (fun θ => hmmJointWeightTimeVarying (π θ) (A θ) (e θ) z) := by
  sorry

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
  sorry

theorem hmm_timeVarying_marginal_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (n S : ℕ) [NeZero S]
    (π : Θ → Fin S → ℝ≥0∞) (A : Θ → Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Θ → Fin (n + 1) → Fin S → ℝ≥0∞)
    (hπ : ∀ s, Measurable (fun θ => π θ s))
    (hA : ∀ t i j, Measurable (fun θ => A θ t i j))
    (he : ∀ t s, Measurable (fun θ => e θ t s))
    (hfin : ∀ θ, ∑ s : Fin S, hmmForwardVecTimeVarying (π θ) n (A θ) (e θ) s ≠ ⊤) :
    IsFiberwiseKernel (hmmTimeVaryingPosteriorKernel n S π A e hπ hA he) := by
  sorry

/-! ## Time-Inhomogeneous Forward-Filtering Backward-Sampling (FFBS) Corollary -/

def hmmFfbsStepProbTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin (n + 1) → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 2) → Fin S → ℝ≥0∞)
    (s_next s_prev : Fin S) : ℝ≥0∞ :=
  let α := hmmForwardVecTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc)
  (α s_prev * A (Fin.last n) s_prev s_next) /
    ∑ s' : Fin S, α s' * A (Fin.last n) s' s_next

def hmmFfbsCondProbTimeVarying {S : ℕ} (π : Fin S → ℝ≥0∞) :
    (n : ℕ) → (Fin n → Fin S → Fin S → ℝ≥0∞) →
      (Fin (n + 1) → Fin S → ℝ≥0∞) → (Fin (n + 1) → Fin S) → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, A, e, z =>
    hmmFfbsStepProbTimeVarying π A e (z (Fin.last (n + 1))) (z (Fin.last n).castSucc) *
      hmmFfbsCondProbTimeVarying π n (fun t => A t.castSucc) (fun t => e t.castSucc) (Fin.init z)

def hmmFfbsPathProbTimeVarying {n S : ℕ}
    (π : Fin S → ℝ≥0∞) (A : Fin n → Fin S → Fin S → ℝ≥0∞)
    (e : Fin (n + 1) → Fin S → ℝ≥0∞) (z : Fin (n + 1) → Fin S) : ℝ≥0∞ :=
  (hmmForwardVecTimeVarying π n A e (z (Fin.last n)) /
      ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s) *
    hmmFfbsCondProbTimeVarying π n A e z

theorem hmm_timeVarying_forward_mul_ffbsCondProb {S : ℕ}
    {π : Fin S → ℝ≥0∞} (hπ : ∀ s, π s ≠ ⊤) :
    ∀ (n : ℕ) (A : Fin n → Fin S → Fin S → ℝ≥0∞) (e : Fin (n + 1) → Fin S → ℝ≥0∞),
      (∀ t i j, A t i j ≠ ⊤) → (∀ t s, e t s ≠ ⊤) →
      ∀ (z : Fin (n + 1) → Fin S),
        hmmForwardVecTimeVarying π n A e (z (Fin.last n)) *
            hmmFfbsCondProbTimeVarying π n A e z =
          hmmJointWeightTimeVarying π A e z := by
  sorry

theorem hmm_timeVarying_ffbs_factorization {n S : ℕ} [NeZero S]
    {π : Fin S → ℝ≥0∞} {A : Fin n → Fin S → Fin S → ℝ≥0∞}
    {e : Fin (n + 1) → Fin S → ℝ≥0∞}
    (hπ : ∀ s, π s ≠ ⊤) (hA : ∀ t i j, A t i j ≠ ⊤) (he : ∀ t s, e t s ≠ ⊤)
    (hpos : ∑ s : Fin S, hmmForwardVecTimeVarying π n A e s ≠ 0)
    (z : Fin (n + 1) → Fin S) :
    hmmFfbsPathProbTimeVarying π A e z =
      discretePosteriorProb (fun (_ : Unit) => hmmJointWeightTimeVarying π A e) () z := by
  sorry

end NumenomicsPPL

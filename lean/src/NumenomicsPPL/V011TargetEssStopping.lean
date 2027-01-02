import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.V010MamsGuard
import NumenomicsPPL.V010OmelyanSymplectic

/-!
# `NumenomicsPPL.V011TargetEssStopping` — Optional-Stopping, Adaptive-Horizon `target_ess`, `W=4` Lockstep & `MN2` MAMS Rollout (`v0.11.0`)

Formalizes the mathematical soundness boundaries for `v0.11.0` adaptive-horizon sampling
(`target_ess`), `DiscardAndDouble` fresh-block extensions (`ZeroBiasPrecommitted`),
`W=4` lockstep many-chain sampling, 5-stage palindromic `MN2` isokinetic MAMS rollouts,
and Margossian et al. (2024) nested-`Rhat` superchain variance decomposition:

## Section 1 — Naive Optional-Stopping & ESS/Variance-Peeking Counterexamples
* `radVal`, `naiveStopTime`, `naiveStopSum`, `naiveStopSampleMean` — explicit 2-step symmetric
  `±1` optional-stopping counterexample proving `E[S_τ] = 0` while `E[S_τ / τ] = 1/4 ≠ 0`.
* `skewProb`, `skewVal`, `variancePeekSampleMean` — explicit symmetric variance-peeking
  counterexample on a skewed zero-mean law `{-1, +2}` proving that stopping early when
  2-draw sample variance vanishes biases the posterior mean (`E[Ȳ_τ] = -2/27 ≠ 0`).

## Section 2 — Two-Phase Independent-Pilot Horizon Sizing (`target_ess` Zero-Bias Protocol) & `AutoTopology`
* `pilotSizedHorizon` — clamped ceiling formula
  `min nMax (max nMin (Nat.ceil (targetEss * safety / (numChains * pilotEssPerDraw))))`
  with positivity, clamping bounds, and safety-buffered target achievement.
* `pathStepKernel`, `markovChainLaw`, `pathSampleMean` — constructive finite-horizon Markov
  chain trajectory law on `Fin (k + 1) → X` with exact coordinate marginal invariance and
  unbiased Bochner expectation `E[f̄_N] = E_π[f]`.
* `twoPhase_marginal_invariant`, `twoPhase_conditional_unbiased`, `twoPhase_unconditional_unbiased`
  — exact zero optional-stopping bias when horizon `N(ω₁) ≥ 1` and frozen `π`-invariant kernel
  `K(ω₁)` are determined strictly by an independent Phase-1 pilot `ω₁`.
* `SamplingTopology`, `autoTopologyKernel` — warmup-selected `AutoTopology` (`singleChainPerCore`
  vs `lockstepW4` vs `gpuManyChain`) preserves `π`-stationarity and zero bias in Phase 2,
  contrasted with `midProductionTopologySwitch_breaks_invariance`.

## Section 3 — `DiscardAndDouble` Fresh-Block Extension (`ZeroBiasPrecommitted`) & Finite-Horizon Optional Stopping
* `doublingHorizon`, `discardAndDouble_conditional_unbiased`, `discardAndDouble_unconditional_unbiased`
  — discarding diagnostic prefix blocks and drawing a fresh independent block of length
  `nInit * 2 ^ r` from `π` preserves exact zero bias.
* `IsBoundedStoppingTime`, `IsFiniteMartingale`, `stopped_process_telescope`,
  `finite_martingale_optional_stopping`, `martingale_diff_stopped_sum_zero`,
  `stopped_ratio_bias_covariance_identity` — measure-theoretic finite-horizon Optional Stopping
  Theorem `E[M_τ] = E[M_0]` and exact covariance decomposition of the nonlinear ratio bias
  `E[S_τ / τ] = E[S_τ * (1 / τ - 1 / c)]`.

## Section 4 — `W=4` Lockstep Product Invariance, `MN2` Isokinetic MAMS Rollout & Nested-`Rhat` Decomposition
* `lockstepProductKernel` — inductive `W`-lane product Markov kernel `K^{\otimes W}` on
  `Fin W → X`, exact product law `Measure.pi (fun w => K w (x w))`, `π^{\otimes W}` invariance
  and `n`-step rollout invariance, and `W = 4` shared-warmup specialization.
* `mamsMn2Step`, `mamsMn2Rollout`, `mamsMn2RolloutLogJac`, `mamsMn2RolloutDeltaH` — 5-stage
  palindromic `D(λ ε) - K(ε/2) - D((1-2λ) ε) - K(ε/2) - D(λ ε)` isokinetic MAMS macro-step
  and `L`-step rollout: unit-norm preservation, time-reversibility under momentum flip,
  log-Jacobian and `ΔH` antisymmetry, and Jacobian-weighted MH detailed balance under both
  unguarded MH and the symmetric `|ΔH| ≤ B` divergence guard (`symGuardAccept`).
* `subchainMean`, `superchainMean`, `grandMean`, `nestedAnova_ss_decomp`,
  `nestedAnova_three_level_ss_decomp`, `nestedBSuper`, `nestedWSuper`, `nestedRhatSq` —
  exact 2-level and 3-level superchain ANOVA sum-of-squares decomposition, non-negativity,
  `nestedRhatSq ≥ 1`, and `nestedRhatSq = 1 ↔` all superchain means agree.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Naive Optional-Stopping & ESS/Variance-Peeking Counterexamples -/

/-- Symmetric Rademacher value `±1` indexed by `Bool`. -/
def radVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Data-dependent peeking stopping time on 2 draws: stops at `t = 1` when `X₁ = +1`,
otherwise continues to `t = 2`. -/
def naiveStopTime (ω : Bool × Bool) : ℕ :=
  if ω.1 then 1 else 2

/-- Stopped partial sum `S_τ` under `naiveStopTime`. -/
def naiveStopSum (ω : Bool × Bool) : ℝ :=
  if ω.1 then radVal ω.1 else radVal ω.1 + radVal ω.2

/-- Stopped sample mean `S_τ / τ` under `naiveStopTime`. -/
def naiveStopSampleMean (ω : Bool × Bool) : ℝ :=
  naiveStopSum ω / (naiveStopTime ω : ℝ)

/-- Symmetric Rademacher draws have exact mean zero. -/
theorem radVal_mean_zero :
    (∑ b : Bool, (1 / 2 : ℝ) * radVal b) = 0 := by
  simp [radVal]

/-- Under the naive peeking stopping time `τ ≤ 2`, the linear stopped sum `S_τ` still has
exact expectation zero (finite-horizon optional stopping for martingale sums). -/
theorem naiveStop_sum_mean_zero :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSum ω) = 0 := by
  simp [Fintype.sum_prod_type, naiveStopSum, radVal]
  ring

/-- Under the same peeking rule, the nonlinear stopped sample mean `S_τ / τ` has exact
expectation `+1 / 4`. -/
theorem naiveStop_sampleMean_eq_quarter :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSampleMean ω) = 1 / 4 := by
  simp [Fintype.sum_prod_type, naiveStopSampleMean, naiveStopSum, naiveStopTime, radVal]

/-- **Naive Optional-Stopping Counterexample:** Peeking at the running sample path strictly
biases the stopped sample mean (`E[X̄_τ] = 1/4 ≠ 0 = E[X]`). -/
theorem naiveStop_sampleMean_biased :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSampleMean ω) ≠
      (∑ b : Bool, (1 / 2 : ℝ) * radVal b) := by
  rw [naiveStop_sampleMean_eq_quarter, radVal_mean_zero]
  norm_num

/-- Skewed 2-point probability weights `(2/3, 1/3)` on `Fin 2`. -/
def skewProb (i : Fin 2) : ℝ :=
  if i = 0 then 2 / 3 else 1 / 3

/-- Skewed 2-point support `{-1, +2}` with exact zero mean under `skewProb`. -/
def skewVal (i : Fin 2) : ℝ :=
  if i = 0 then -1 else 2

/-- Symmetric variance-peeking stopping rule on 3 i.i.d. draws from `(skewProb, skewVal)`:
stops at `t = 2` whenever the 2-draw empirical variance vanishes (`y₁ = y₂`), otherwise
continues to `t = 3`. -/
def variancePeekSampleMean (ω : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  if ω.1 = ω.2.1 then
    (skewVal ω.1 + skewVal ω.2.1) / 2
  else
    (skewVal ω.1 + skewVal ω.2.1 + skewVal ω.2.2) / 3

/-- Product probability of a 3-draw path under `skewProb`. -/
def skewPathProb (ω : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  skewProb ω.1 * skewProb ω.2.1 * skewProb ω.2.2

theorem skewProb_sum_one :
    (∑ i : Fin 2, skewProb i) = 1 := by
  simp [Fin.sum_univ_two, skewProb]
  norm_num

theorem skewVal_mean_zero :
    (∑ i : Fin 2, skewProb i * skewVal i) = 0 := by
  simp [Fin.sum_univ_two, skewProb, skewVal]
  norm_num

/-- **Symmetric Variance/ESS-Peeking Exact Bias Calculation:**
Even though the stopping condition `y₁ = y₂` depends only on the 2-draw sample variance
`(y₁ - y₂)² / 4` (with zero directional sign peeking), on the skewed zero-mean law `{-1, +2}`
it produces exact expected sample mean `-2 / 27`. -/
theorem variancePeek_sampleMean_eq :
    (∑ ω : Fin 2 × Fin 2 × Fin 2, skewPathProb ω * variancePeekSampleMean ω) = -(2 / 27 : ℝ) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, skewPathProb, skewProb,
    variancePeekSampleMean, skewVal]
  norm_num

/-- **Variance/ESS-Peeking Counterexample:** Peeking at sample variance / empirical ESS to
stop early strictly biases the sample mean (`E[Ȳ_τ] = -2/27 ≠ 0 = E[Y]`). -/
theorem variancePeek_sampleMean_biased :
    (∑ ω : Fin 2 × Fin 2 × Fin 2, skewPathProb ω * variancePeekSampleMean ω) ≠
      (∑ i : Fin 2, skewProb i * skewVal i) := by
  rw [variancePeek_sampleMean_eq, skewVal_mean_zero]
  norm_num

/-! ## Section 2: Two-Phase Independent-Pilot Horizon Sizing & `AutoTopology` -/

/-- Deterministic post-pilot production horizon per chain:
`N_prod = clamp(ceil(target_ess * safety / (C * pilot_ess_per_draw)), nMin, nMax)`. -/
def pilotSizedHorizon (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) : ℕ :=
  min nMax (max nMin (Nat.ceil (targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw))))

theorem pilotSizedHorizon_bounds (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) (hMinMax : nMin ≤ nMax) :
    nMin ≤ pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax ∧
      pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax ≤ nMax := by
  unfold pilotSizedHorizon
  constructor
  · exact le_min hMinMax (le_max_left _ _)
  · exact min_le_left _ _

theorem pilotSizedHorizon_pos (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) (hPos : 1 ≤ nMin) (hMinMax : nMin ≤ nMax) :
    1 ≤ pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax :=
  le_trans hPos (pilotSizedHorizon_bounds targetEss safety numChains pilotEssPerDraw nMin nMax hMinMax).1

/-- Whenever the required horizon does not exceed `nMax`, `pilotSizedHorizon` achieves the
full safety-buffered `targetEss * safety` across `numChains` chains. -/
theorem pilotSizedHorizon_meets_target (targetEss safety : ℝ) (numChains : ℕ)
    (pilotEssPerDraw : ℝ) (nMin nMax : ℕ)
    (hChains : 0 < numChains) (hEss : 0 < pilotEssPerDraw)
    (hCap : targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw) ≤ (nMax : ℝ)) :
    targetEss * safety ≤
      (numChains : ℝ) *
        (pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax : ℝ) *
        pilotEssPerDraw := by
  have hden : 0 < (numChains : ℝ) * pilotEssPerDraw :=
    mul_pos (Nat.cast_pos.mpr hChains) hEss
  have hceil_le : Nat.ceil (targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw)) ≤ nMax :=
    Nat.ceil_le.mpr hCap
  have hle_horizon : Nat.ceil (targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw)) ≤
      pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax := by
    unfold pilotSizedHorizon
    exact le_min hceil_le (le_max_right _ _)
  have hreal : targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw) ≤
      (pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hle_horizon)
  have hmul := (div_le_iff₀ hden).mp hreal
  linarith

/-- Measurable path-extension step kernel: appends one fresh draw from `K (xs (Fin.last k))`
to a finite trajectory `xs : Fin (k + 1) → X` via `Fin.snoc`. -/
def pathStepKernel {X : Type*} [MeasurableSpace X] (K : Kernel X X) (k : ℕ) :
    Kernel (Fin (k + 1) → X) (Fin (k + 2) → X) :=
  (Kernel.id ×ₖ K.comap (fun xs : Fin (k + 1) → X => xs (Fin.last k))
    (measurable_pi_apply (Fin.last k))).map (fun p => Fin.snoc p.1 p.2)

/-- Constructive finite-horizon Markov chain trajectory law on `Fin (k + 1) → X` starting
from initial distribution `π` and transitioning under Markov kernel `K`. -/
def markovChainLaw {X : Type*} [MeasurableSpace X] (π : Measure X) (K : Kernel X X) :
    (k : ℕ) → Measure (Fin (k + 1) → X)
  | 0 => π.map (fun x _ => x)
  | k + 1 => (markovChainLaw π K k).bind (pathStepKernel K k)

/-- Empirical sample average `f̄_{k+1}` of an observable `f : X → ℝ` over a `(k + 1)`-draw
trajectory. -/
def pathSampleMean {X : Type*} (f : X → ℝ) {k : ℕ} (xs : Fin (k + 1) → X) : ℝ :=
  (∑ i : Fin (k + 1), f (xs i)) / ((k + 1 : ℕ) : ℝ)

private lemma measurable_snoc_pair {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (fun p : (Fin (k + 1) → X) × X => Fin.snoc (α := fun _ => X) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases (motive := fun i => Measurable (fun p : (Fin (k + 1) → X) × X => Fin.snoc (α := fun _ => X) p.1 p.2 i))
    ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

theorem pathStepKernel_isMarkov {X : Type*} [MeasurableSpace X] (K : Kernel X X)
    [IsMarkovKernel K] (k : ℕ) :
    IsMarkovKernel (pathStepKernel K k) := by
  unfold pathStepKernel
  have hm := measurable_snoc_pair (X := X) k
  refine ⟨fun xs => ⟨?_⟩⟩
  rw [Kernel.map_apply' _ hm xs MeasurableSet.univ, Set.preimage_univ]
  exact IsProbabilityMeasure.measure_univ

theorem markovChainLaw_isProbability {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] (K : Kernel X X) [IsMarkovKernel K] :
    ∀ k : ℕ, IsProbabilityMeasure (markovChainLaw π K k)
  | 0 => by
    unfold markovChainLaw
    have hconst : Measurable (fun x : X => (fun _ : Fin 1 => x)) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    exact ⟨by rw [Measure.map_apply hconst MeasurableSet.univ, Set.preimage_univ,
      IsProbabilityMeasure.measure_univ]⟩
  | k + 1 => by
    have : IsProbabilityMeasure (markovChainLaw π K k) := markovChainLaw_isProbability π K k
    have : IsMarkovKernel (pathStepKernel K k) := pathStepKernel_isMarkov K k
    unfold markovChainLaw
    exact ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
      simp [IsProbabilityMeasure.measure_univ]⟩

private lemma pathStepKernel_map_eval_castSucc {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K] (k : ℕ) (j : Fin (k + 1)) (xs : Fin (k + 1) → X) :
    (pathStepKernel K k xs).map (fun ys => ys j.castSucc) = Measure.dirac (xs j) := by
  have hm := measurable_snoc_pair (X := X) k
  unfold pathStepKernel
  rw [Kernel.map_apply _ hm, Measure.map_map (measurable_pi_apply j.castSucc) hm]
  have hcomp : (fun ys : Fin (k + 2) → X => ys j.castSucc) ∘
      (fun p : (Fin (k + 1) → X) × X => Fin.snoc p.1 p.2) = fun p => p.1 j := by
    ext p; simp
  rw [hcomp, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply]
  have hmap : ((Measure.dirac xs).prod (K (xs (Fin.last k)))).map (fun p : (Fin (k + 1) → X) × X => p.1 j) =
      (((Measure.dirac xs).prod (K (xs (Fin.last k)))).map Prod.fst).map (fun f => f j) := by
    rw [Measure.map_map (measurable_pi_apply j) measurable_fst]; rfl
  rw [hmap, Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul,
    Measure.map_dirac' (measurable_pi_apply j)]

private lemma pathStepKernel_map_eval_last {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K] (k : ℕ) (xs : Fin (k + 1) → X) :
    (pathStepKernel K k xs).map (fun ys => ys (Fin.last (k + 1))) = K (xs (Fin.last k)) := by
  have hm := measurable_snoc_pair (X := X) k
  unfold pathStepKernel
  rw [Kernel.map_apply _ hm, Measure.map_map (measurable_pi_apply (Fin.last (k + 1))) hm]
  have hcomp : (fun ys : Fin (k + 2) → X => ys (Fin.last (k + 1))) ∘
      (fun p : (Fin (k + 1) → X) × X => Fin.snoc p.1 p.2) = Prod.snd := by
    ext p; simp
  rw [hcomp, Kernel.prod_apply, Kernel.id_apply, Measure.map_snd_prod,
    Measure.dirac_apply_of_mem (Set.mem_univ xs), one_smul, Kernel.comap_apply]

/-- **Exact Coordinate Marginal Invariance of the Trajectory Law:**
If `K` is a `π`-invariant Markov kernel (`π.bind K = π`), then every coordinate `i : Fin (k + 1)`
of `markovChainLaw π K k` has exact marginal distribution `π`. -/
theorem markovChainLaw_marginal_eq {X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      (markovChainLaw π K k).map (fun xs => xs i) = π
  | 0, i => by
    unfold markovChainLaw
    have hconst : Measurable (fun x : X => (fun _ : Fin 1 => x)) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    rw [Measure.map_map (measurable_pi_apply i) hconst]
    exact Measure.map_id
  | k + 1, i => by
    unfold markovChainLaw
    rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_pi_apply i).aemeasurable]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hcongr : (fun xs => (pathStepKernel K k xs).map (fun ys => ys (Fin.last (k + 1)))) =
          fun xs => K (xs (Fin.last k)) := funext (pathStepKernel_map_eval_last K k)
      rw [hcongr]
      have hbind : (markovChainLaw π K k).bind (fun xs => K (xs (Fin.last k))) =
          ((markovChainLaw π K k).map (fun xs => xs (Fin.last k))).bind K := by
        ext s hs
        have hcompM : Measurable (fun xs : Fin (k + 1) → X => K (xs (Fin.last k))) :=
          K.measurable.comp (measurable_pi_apply (Fin.last k))
        rw [Measure.bind_apply hs hcompM.aemeasurable,
          Measure.bind_apply hs K.aemeasurable,
          lintegral_map (K.measurable_coe hs) (measurable_pi_apply (Fin.last k))]
      rw [hbind, markovChainLaw_marginal_eq π K hinv k (Fin.last k), hinv]
    · have hcongr : (fun xs => (pathStepKernel K k xs).map (fun ys => ys j.castSucc)) =
          fun xs => Measure.dirac (xs j) := funext (pathStepKernel_map_eval_castSucc K k j)
      rw [hcongr]
      have hdirac : (markovChainLaw π K k).bind (fun xs => Measure.dirac (xs j)) =
          (markovChainLaw π K k).map (fun xs => xs j) := by
        ext s hs
        rw [Measure.bind_apply hs (Measure.measurable_dirac.comp (measurable_pi_apply j)).aemeasurable,
          Measure.map_apply (measurable_pi_apply j) hs]
        simp_rw [Measure.dirac_apply' _ hs]
        have hpre : (fun xs : Fin (k + 1) → X => Set.indicator s (1 : X → ℝ≥0∞) (xs j)) =
            Set.indicator ((fun xs => xs j) ⁻¹' s) (1 : (Fin (k + 1) → X) → ℝ≥0∞) := by
          ext xs; by_cases hx : xs j ∈ s <;> simp [hx]
        rw [hpre, lintegral_indicator_one ((measurable_pi_apply j) hs)]
      rw [hdirac, markovChainLaw_marginal_eq π K hinv k j]

/-- **Exact Unbiasedness of Fixed-Horizon Markov Sample Averages:**
For any `π`-invariant Markov kernel `K`, any `k : ℕ`, and any `π`-integrable observable
`f : X → ℝ`, the trajectory sample average `pathSampleMean f` has exact expectation `∫ x, f x ∂π`. -/
theorem markovChainLaw_pathSampleMean_unbiased {X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (k : ℕ) (f : X → ℝ) (hf : Integrable f π) :
    ∫ xs, pathSampleMean f xs ∂(markovChainLaw π K k) = ∫ x, f x ∂π := by
  have hmarg : ∀ i : Fin (k + 1), (markovChainLaw π K k).map (fun xs => xs i) = π :=
    markovChainLaw_marginal_eq π K hinv k
  have hint_i : ∀ i : Fin (k + 1), Integrable (fun xs : Fin (k + 1) → X => f (xs i))
      (markovChainLaw π K k) := fun i => by
    have hfaesm : AEStronglyMeasurable f ((markovChainLaw π K k).map (fun xs => xs i)) := by
      rw [hmarg i]; exact hf.aestronglyMeasurable
    exact (integrable_map_measure hfaesm (measurable_pi_apply i).aemeasurable).mp (by rwa [hmarg i])
  have hint_i_eq : ∀ i : Fin (k + 1),
      ∫ xs, f (xs i) ∂(markovChainLaw π K k) = ∫ x, f x ∂π := fun i => by
    have hfaesm : AEStronglyMeasurable f ((markovChainLaw π K k).map (fun xs => xs i)) := by
      rw [hmarg i]; exact hf.aestronglyMeasurable
    have h := integral_map (φ := fun xs : Fin (k + 1) → X => xs i) (f := f)
      (measurable_pi_apply i).aemeasurable hfaesm
    rw [hmarg i] at h
    exact h.symm
  unfold pathSampleMean
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hint_i i)]
  simp_rw [hint_i_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hpos]

/-- **Two-Phase Independent-Pilot Marginal Invariance:**
Conditioned on any Phase-1 pilot outcome `ω₁ : Ω₁`, every Phase-2 draw `i` of a trajectory of
pilot-selected length `N ω₁ ≥ 1` driven by a pilot-selected `π`-invariant kernel `K ω₁`
has exact marginal law `π`. -/
theorem twoPhase_marginal_invariant {Ω₁ X : Type*} [MeasurableSpace X]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (ω₁ : Ω₁) (i : Fin ((N ω₁ - 1) + 1)) :
    (markovChainLaw π (K ω₁) (N ω₁ - 1)).map (fun xs => xs i) = π :=
  markovChainLaw_marginal_eq π (K ω₁) (hinv ω₁) (N ω₁ - 1) i

/-- **Two-Phase Independent-Pilot Conditional Zero Optional-Stopping Bias:**
Conditioned on any Phase-1 pilot outcome `ω₁ : Ω₁` selecting horizon `N ω₁` and frozen
`π`-invariant kernel `K ω₁`, the Phase-2 sample average has exact expectation `∫ x, f x ∂π`. -/
theorem twoPhase_conditional_unbiased {Ω₁ X : Type*} [MeasurableSpace X]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (f : X → ℝ) (hf : Integrable f π) (ω₁ : Ω₁) :
    ∫ xs, pathSampleMean f xs ∂(markovChainLaw π (K ω₁) (N ω₁ - 1)) = ∫ x, f x ∂π :=
  markovChainLaw_pathSampleMean_unbiased π (K ω₁) (hinv ω₁) (N ω₁ - 1) f hf

/-- **Two-Phase Independent-Pilot Unconditional Zero Optional-Stopping Bias:**
Integrating the conditional Phase-2 expectation over ANY probability measure `μ₁` on Phase-1
pilot outcomes `Ω₁` yields exact zero bias `∫ ω₁, E[f̄_{N(ω₁)} | ω₁] ∂μ₁ = ∫ x, f x ∂π`. -/
theorem twoPhase_unconditional_unbiased {Ω₁ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (f : X → ℝ) (hf : Integrable f π) :
    ∫ ω₁, (∫ xs, pathSampleMean f xs ∂(markovChainLaw π (K ω₁) (N ω₁ - 1))) ∂μ₁ =
      ∫ x, f x ∂π := by
  simp_rw [twoPhase_conditional_unbiased π N K hinv f hf]
  simp [MeasureTheory.integral_const]

/-! ### Warmup-Selected `AutoTopology` Invariance vs Mid-Production Switching -/

/-- Production execution topologies selected by `AutoTopology` after Phase-1 warmup. -/
inductive SamplingTopology
  | singleChainPerCore
  | lockstepW4
  | gpuManyChain
  deriving DecidableEq

/-- Frozen Phase-2 production kernel selected strictly from Phase-1 pilot outcome `ω₁`. -/
def autoTopologyKernel {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁)
    (K_single K_w4 K_gpu : Kernel X X) : Kernel X X :=
  match select ω₁ with
  | .singleChainPerCore => K_single
  | .lockstepW4 => K_w4
  | .gpuManyChain => K_gpu

theorem autoTopologyKernel_isMarkov {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁)
    (K_single K_w4 K_gpu : Kernel X X)
    [IsMarkovKernel K_single] [IsMarkovKernel K_w4] [IsMarkovKernel K_gpu] :
    IsMarkovKernel (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) := by
  unfold autoTopologyKernel
  cases select ω₁ <;> infer_instance

theorem autoTopologyKernel_invariant {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁) (π : Measure X)
    (K_single K_w4 K_gpu : Kernel X X)
    (hSingle : π.bind K_single = π)
    (hW4 : π.bind K_w4 = π)
    (hGpu : π.bind K_gpu = π) :
    π.bind (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) = π := by
  unfold autoTopologyKernel
  cases select ω₁ <;> assumption

theorem autoTopologyKernel_soundRewrite {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁) (π : Measure X)
    (K_single K_w4 K_gpu : Kernel X X)
    [IsMarkovKernel K_single] [IsMarkovKernel K_w4] [IsMarkovKernel K_gpu]
    (hSingle : π.bind K_single = π)
    (hW4 : π.bind K_w4 = π)
    (hGpu : π.bind K_gpu = π) :
    SoundRewrite π π (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) where
  markov := autoTopologyKernel_isMarkov select ω₁ K_single K_w4 K_gpu
  sound := autoTopologyKernel_invariant select ω₁ π K_single K_w4 K_gpu hSingle hW4 hGpu

/-- **Combined `AutoTopology` + Pilot-Sized `target_ess` Unconditional Zero Bias:**
Choosing both the execution topology (`singleChainPerCore` / `lockstepW4` / `gpuManyChain`)
and the production horizon `N(ω₁)` strictly from the Phase-1 pilot preserves exact unbiasedness. -/
theorem autoTopologyKernel_twoPhase_unbiased {Ω₁ X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (select : Ω₁ → SamplingTopology) (N : Ω₁ → ℕ)
    (K_single K_w4 K_gpu : Kernel X X)
    [IsMarkovKernel K_single] [IsMarkovKernel K_w4] [IsMarkovKernel K_gpu]
    (hSingle : π.bind K_single = π)
    (hW4 : π.bind K_w4 = π)
    (hGpu : π.bind K_gpu = π)
    (f : X → ℝ) (hf : Integrable f π) :
    ∫ ω₁, (∫ xs, pathSampleMean f xs ∂
      (markovChainLaw π (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) (N ω₁ - 1))) ∂μ₁ =
      ∫ x, f x ∂π := by
  have : ∀ ω₁, IsMarkovKernel (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) :=
    fun ω₁ => autoTopologyKernel_isMarkov select ω₁ K_single K_w4 K_gpu
  exact twoPhase_unconditional_unbiased μ₁ π N
    (fun ω₁ => autoTopologyKernel select ω₁ K_single K_w4 K_gpu)
    (fun ω₁ => autoTopologyKernel_invariant select ω₁ π K_single K_w4 K_gpu hSingle hW4 hGpu)
    f hf

/-- **Negative Control — Mid-Production State-Dependent Topology Switch Breaks Invariance:**
Even when all three candidate topology kernels (`K_single`, `K_w4`, `K_gpu` on `Fin 3`, here
identity, cyclic `+1`, and cyclic `-1`) preserve the uniform distribution `π = (1/3, 1/3, 1/3)`,
dispatching topology mid-production based on the current state (`0 ↦ K_single`, `1 ↦ K_gpu`,
`2 ↦ K_w4`) funnels all mass into state `0` (`(π K_switch)(0) = 1 ≠ 1/3 = π(0)`). -/
theorem midProductionTopologySwitch_breaks_invariance :
    let π : Fin 3 → ℝ := fun _ => 1 / 3
    let K_single : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    let K_w4 : Fin 3 → Fin 3 → ℝ := fun i j => if (i.val + 1) % 3 = j.val then 1 else 0
    let K_gpu : Fin 3 → Fin 3 → ℝ := fun i j => if (i.val + 2) % 3 = j.val then 1 else 0
    let K_switch : Fin 3 → Fin 3 → ℝ := fun i j =>
      if i = 0 then K_single i j else if i = 1 then K_gpu i j else K_w4 i j
    (∀ j, ∑ i : Fin 3, π i * K_single i j = π j) ∧
    (∀ j, ∑ i : Fin 3, π i * K_w4 i j = π j) ∧
    (∀ j, ∑ i : Fin 3, π i * K_gpu i j = π j) ∧
    (∑ i : Fin 3, π i * K_switch i 0 ≠ π 0) := by
  intro π K_single K_w4 K_gpu K_switch
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [π, K_single, Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [π, K_w4, Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [π, K_gpu, Fin.sum_univ_three]
  · norm_num [π, K_single, K_w4, K_gpu, K_switch, Fin.sum_univ_three]

/-! ## Section 3: `DiscardAndDouble` Fresh-Block Extension & Finite-Horizon Optional Stopping -/

/-- Pre-committed geometric doubling horizon schedule `N_r = nInit * 2^r` for extension
round `r : ℕ`. -/
def doublingHorizon (nInit r : ℕ) : ℕ :=
  nInit * 2 ^ r

theorem doublingHorizon_pos (nInit r : ℕ) (h : 1 ≤ nInit) :
    1 ≤ doublingHorizon nInit r := by
  unfold doublingHorizon
  have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  nlinarith

theorem doublingHorizon_mono (nInit r₁ r₂ : ℕ) (h : r₁ ≤ r₂) :
    doublingHorizon nInit r₁ ≤ doublingHorizon nInit r₂ := by
  unfold doublingHorizon
  exact Nat.mul_le_mul_left nInit (Nat.pow_le_pow_right (by norm_num) h)

/-- **`DiscardAndDouble` (`ZeroBiasPrecommitted`) Conditional Zero-Bias:**
If diagnostic inspection of prefix blocks `ω_diag` selects extension round `r = roundIdx ω_diag`,
discards the diagnostic prefix, and runs a fresh independent block of length
`doublingHorizon nInit r` from `π` using a frozen `π`-invariant kernel `K`, the reported sample
average is conditionally unbiased for every diagnostic history `ω_diag`. -/
theorem discardAndDouble_conditional_unbiased {Ω_diag X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (nInit R : ℕ) (roundIdx : Ω_diag → Fin (R + 1))
    (f : X → ℝ) (hf : Integrable f π) (ω_diag : Ω_diag) :
    ∫ xs, pathSampleMean f xs ∂
      (markovChainLaw π K (doublingHorizon nInit (roundIdx ω_diag).val - 1)) =
      ∫ x, f x ∂π :=
  markovChainLaw_pathSampleMean_unbiased π K hinv _ f hf

/-- **`DiscardAndDouble` (`ZeroBiasPrecommitted`) Unconditional Zero-Bias:**
Averaged over ANY probability law `μ_diag` on diagnostic prefix histories `Ω_diag` (regardless of
correlation or adaptive triggering within the discarded prefix), the reported fresh-block sample
average has exact expectation `∫ x, f x ∂π`. -/
theorem discardAndDouble_unconditional_unbiased {Ω_diag X : Type*}
    [MeasurableSpace Ω_diag] [MeasurableSpace X]
    (μ_diag : Measure Ω_diag) [IsProbabilityMeasure μ_diag]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (nInit R : ℕ) (roundIdx : Ω_diag → Fin (R + 1))
    (f : X → ℝ) (hf : Integrable f π) :
    ∫ ω_diag, (∫ xs, pathSampleMean f xs ∂
      (markovChainLaw π K (doublingHorizon nInit (roundIdx ω_diag).val - 1))) ∂μ_diag =
      ∫ x, f x ∂π :=
  twoPhase_unconditional_unbiased μ_diag π
    (fun ω_diag => doublingHorizon nInit (roundIdx ω_diag).val)
    (fun _ => K) (fun _ => hinv) f hf

/-! ### Finite-Horizon Discrete Martingale Optional Stopping & Ratio-Bias Boundary -/

/-- A stopping time `τ : Ω → ℕ` bounded by finite horizon `T` with respect to a discrete
filtration `ℱ : ℕ → MeasurableSpace Ω`. -/
def IsBoundedStoppingTime {Ω : Type*} (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ T) ∧ (∀ t, MeasurableSet[ℱ t] {ω | τ ω ≤ t})

/-- A finite-horizon integrable discrete martingale `M : ℕ → Ω → ℝ` up to horizon `T` with
respect to filtration `ℱ`: every increment `M (t + 1) - M t` has zero integral over every
`ℱ t`-measurable event `A`. -/
def IsFiniteMartingale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (M : ℕ → Ω → ℝ) : Prop :=
  (∀ t ≤ T, Integrable (M t) μ) ∧
  (∀ t < T, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
    ∫ ω in A, (M (t + 1) ω - M t ω) ∂μ = 0)

/-- Exact pointwise telescoping representation of a stopped process `M_{τ(ω)}(ω) - M_0(ω)`
as a finite sum of indicator-weighted increments over `t < T`. -/
theorem stopped_process_telescope {Ω : Type*} (M : ℕ → Ω → ℝ) (T : ℕ) (τ : Ω → ℕ)
    (hτ : ∀ ω, τ ω ≤ T) (ω : Ω) :
    M (τ ω) ω - M 0 ω =
      ∑ t ∈ Finset.range T,
        Set.indicator {ω' : Ω | t < τ ω'} (fun ω' => M (t + 1) ω' - M t ω') ω := by
  have hsub : Finset.range (τ ω) ⊆ Finset.range T := Finset.range_mono (hτ ω)
  have hind : ∀ t ∈ Finset.range T,
      Set.indicator {ω' : Ω | t < τ ω'} (fun ω' => M (t + 1) ω' - M t ω') ω =
        if t ∈ Finset.range (τ ω) then M (t + 1) ω - M t ω else 0 := by
    intro t _
    by_cases ht : t < τ ω
    · have hmem : ω ∈ {ω' : Ω | t < τ ω'} := ht
      simp [Set.indicator_of_mem hmem, Finset.mem_range.mpr ht]
    · simp [Finset.mem_range, ht]
  rw [Finset.sum_congr rfl hind, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Finset.sum_range_sub (fun t => M t ω)]

/-- **Finite-Horizon Discrete Martingale Optional Stopping Theorem:**
For any finite-horizon martingale `M` with respect to a sub-filtration `ℱ t ≤ mΩ` and any
bounded stopping time `τ ≤ T`, `∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ`. -/
theorem finite_martingale_optional_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (hℱ : ∀ t < T, ℱ t ≤ mΩ)
    (M : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hM : IsFiniteMartingale μ ℱ T M) (hτ : IsBoundedStoppingTime ℱ T τ) :
    ∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have hmeas_gt : ∀ t < T, MeasurableSet[ℱ t] {ω : Ω | t < τ ω} := fun t _ => by
    have hcomp : {ω : Ω | t < τ ω} = {ω : Ω | τ ω ≤ t}ᶜ := by
      ext ω; simp [not_le]
    rw [hcomp]
    exact (hτ.2 t).compl
  have hmeas_gt_mΩ : ∀ t < T, MeasurableSet {ω : Ω | t < τ ω} := fun t ht =>
    hℱ t ht _ (hmeas_gt t ht)
  have hint_inc : ∀ t ∈ Finset.range T,
      Integrable (Set.indicator {ω : Ω | t < τ ω} (fun ω => M (t + 1) ω - M t ω)) μ := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    have hsub : Integrable (fun ω => M (t + 1) ω - M t ω) μ :=
      (hM.1 (t + 1) (Nat.succ_le_of_lt htT)).sub (hM.1 t htT.le)
    exact hsub.indicator (hmeas_gt_mΩ t htT)
  have hdiff_eq : (fun ω => M (τ ω) ω - M 0 ω) =
      fun ω => ∑ t ∈ Finset.range T,
        Set.indicator {ω' : Ω | t < τ ω'} (fun ω' => M (t + 1) ω' - M t ω') ω :=
    funext (stopped_process_telescope M T τ hτ.1)
  have hint_diff : Integrable (fun ω => M (τ ω) ω - M 0 ω) μ := by
    rw [hdiff_eq]
    exact integrable_finsetSum (Finset.range T) hint_inc
  have hint_stopped : Integrable (fun ω => M (τ ω) ω) μ := by
    have h := hint_diff.add (hM.1 0 (Nat.zero_le T))
    exact h.congr (Filter.Eventually.of_forall fun ω => by simp)
  have hzero : ∫ ω, (M (τ ω) ω - M 0 ω) ∂μ = 0 := by
    rw [hdiff_eq, integral_finsetSum (Finset.range T) hint_inc]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htT : t < T := Finset.mem_range.mp ht
    rw [integral_indicator (hmeas_gt_mΩ t htT)]
    exact hM.2 t htT _ (hmeas_gt t htT)
  have hsub_int : ∫ ω, (M (τ ω) ω - M 0 ω) ∂μ = (∫ ω, M (τ ω) ω ∂μ) - (∫ ω, M 0 ω ∂μ) :=
    integral_sub hint_stopped (hM.1 0 (Nat.zero_le T))
  linarith

/-- Partial sum of martingale differences `S t ω = ∑ k < t, D k ω`. -/
def martingaleDiffSum {Ω : Type*} (D : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, D k ω

/-- **Stopped Zero-Mean Martingale-Difference Sum Identity:**
If each increment `D t` is integrable and satisfies `∫_{A} D t dμ = 0` for all `A ∈ ℱ t`,
then for any bounded stopping time `τ ≤ T`, the stopped sum has exact expectation zero:
`∫ ω, S_{τ(ω)}(ω) ∂μ = 0`. -/
theorem martingale_diff_stopped_sum_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (hℱ : ∀ t < T, ℱ t ≤ mΩ)
    (D : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hInt : ∀ t < T, Integrable (D t) μ)
    (hZero : ∀ t < T, ∀ A : Set Ω, MeasurableSet[ℱ t] A → ∫ ω in A, D t ω ∂μ = 0)
    (hτ : IsBoundedStoppingTime ℱ T τ) :
    ∫ ω, martingaleDiffSum D (τ ω) ω ∂μ = 0 := by
  have hM : IsFiniteMartingale μ ℱ T (martingaleDiffSum D) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      unfold martingaleDiffSum
      refine integrable_finsetSum (Finset.range t) fun k hk => ?_
      exact hInt k (lt_of_lt_of_le (Finset.mem_range.mp hk) ht)
    · intro t ht A hA
      have hinc : (fun ω => martingaleDiffSum D (t + 1) ω - martingaleDiffSum D t ω) = D t := by
        ext ω
        simp [martingaleDiffSum, Finset.sum_range_succ]
      rw [hinc]
      exact hZero t ht A hA
  have hopt := finite_martingale_optional_stopping μ ℱ T hℱ (martingaleDiffSum D) τ hM hτ
  have h0 : (fun ω => martingaleDiffSum D 0 ω) = fun _ => 0 := by
    ext ω; simp [martingaleDiffSum]
  rw [h0, integral_zero] at hopt
  exact hopt

/-- **Exact Nonlinear Ratio-Bias Covariance Identity:**
Even when a stopped martingale sum satisfies `∫ ω, S_τ ω ∂μ = 0`, the stopped sample average
`S_τ / τ` satisfies `∫ ω, S_τ ω / τ ω ∂μ = ∫ ω, S_τ ω * (1 / τ ω - 1 / c) ∂μ` for every
nonzero reference horizon `c`. When `τ` is independent of `S_τ` (or constant), the RHS vanishes;
when `τ` peeks at the sample path, `Cov(S_τ, 1 / τ)` is generically nonzero (as in Section 1). -/
theorem stopped_ratio_bias_covariance_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S_τ : Ω → ℝ) (τ : Ω → ℕ) (c : ℝ)
    (hS : Integrable S_τ μ)
    (hRatio : Integrable (fun ω => S_τ ω / (τ ω : ℝ)) μ)
    (hMeanZero : ∫ ω, S_τ ω ∂μ = 0) :
    ∫ ω, S_τ ω / (τ ω : ℝ) ∂μ =
      ∫ ω, S_τ ω * (1 / (τ ω : ℝ) - 1 / c) ∂μ := by
  have hrew : (fun ω => S_τ ω * (1 / (τ ω : ℝ) - 1 / c)) =
      fun ω => S_τ ω / (τ ω : ℝ) - (1 / c) * S_τ ω := by
    ext ω; ring
  rw [hrew, integral_sub hRatio (hS.const_mul (1 / c)), integral_const_mul, hMeanZero,
    mul_zero, sub_zero]

/-! ## Section 4: `W=4` Lockstep Product Invariance, `MN2` Isokinetic MAMS Rollout & Nested-`Rhat` -/

/-! ### 4.1 `W`-Lane Lockstep Many-Chain Product Invariance (`K^{\otimes W}`) -/

private lemma parallelComp_bind_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (K₁ : Kernel X X) [IsSFiniteKernel K₁] (K₂ : Kernel Y Y) [IsSFiniteKernel K₂] :
    (μ.prod ν).bind (K₁ ∥ₖ K₂) = (μ.bind K₁).prod (ν.bind K₂) := by
  rw [Measure.comp_eq_comp_const_apply, ← Kernel.prod_const (α := Unit) μ ν,
    Kernel.parallelComp_comp_prod, Kernel.comp_const, Kernel.comp_const,
    Kernel.prod_apply]
  rfl

/-- `W`-lane lockstep product Markov kernel `K^{\otimes W}` on `Fin W → X`, where each lane
`w : Fin W` transitions independently according to `K w` (supporting independent per-lane
MH/guards/momentum refresh with shared frozen warmup parameters `(ε, M)`). -/
def lockstepProductKernel {X : Type*} [MeasurableSpace X] :
    {W : ℕ} → (Fin W → Kernel X X) → Kernel (Fin W → X) (Fin W → X)
  | 0, _ => Kernel.id
  | W + 1, K =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (W + 1) => X) 0
    ((K 0 ∥ₖ lockstepProductKernel (fun i => K i.succ)).comap e e.measurable).map e.symm

theorem lockstepProductKernel_isMarkov {X : Type*} [MeasurableSpace X] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)],
      IsMarkovKernel (lockstepProductKernel K)
  | 0, _, _ => by
    unfold lockstepProductKernel
    infer_instance
  | W + 1, K, _ => by
    have : IsMarkovKernel (lockstepProductKernel (fun i : Fin W => K i.succ)) :=
      lockstepProductKernel_isMarkov (fun i => K i.succ)
    unfold lockstepProductKernel
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (W + 1) => X) 0
    refine ⟨fun x => ⟨?_⟩⟩
    rw [Kernel.map_apply' _ e.symm.measurable x MeasurableSet.univ, Set.preimage_univ,
      Kernel.comap_apply, Kernel.parallelComp_apply_univ,
      IsProbabilityMeasure.measure_univ, IsProbabilityMeasure.measure_univ, mul_one]

/-- Exact coordinatewise product characterization: at any joint state `x : Fin W → X`,
`lockstepProductKernel K x = Measure.pi (fun w => K w (x w))`. -/
theorem lockstepProductKernel_apply {X : Type*} [MeasurableSpace X] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)] (x : Fin W → X),
      lockstepProductKernel K x = Measure.pi (fun w => K w (x w))
  | 0, K, _, x => by
    unfold lockstepProductKernel
    rw [Kernel.id_apply]
    have huniq : ∀ y : Fin 0 → X, y = x := fun y => funext fun i => Fin.elim0 i
    ext s hs
    have hpi : (Measure.pi (fun w : Fin 0 => K w (x w))) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    by_cases hx : x ∈ s
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y => by rwa [huniq y]
      rw [hs_univ, Measure.dirac_apply_of_mem (Set.mem_univ x), hpi]
    · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
        rw [huniq y] at hy; exact hx hy
      rw [hs_empty, measure_empty, measure_empty]
  | W + 1, K, _, x => by
    have : IsMarkovKernel (lockstepProductKernel (fun i : Fin W => K i.succ)) :=
      lockstepProductKernel_isMarkov (fun i => K i.succ)
    unfold lockstepProductKernel
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (W + 1) => X) 0
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply, Kernel.parallelComp_apply]
    have hih := lockstepProductKernel_apply (fun i : Fin W => K i.succ) (e x).2
    rw [hih]
    have hmp := measurePreserving_piFinSuccAbove (fun w : Fin (W + 1) => K w (x w)) 0
    have hmap : (Measure.pi (fun w : Fin (W + 1) => K w (x w))).map e =
        (K 0 (x 0)).prod (Measure.pi (fun i : Fin W => K i.succ (x i.succ))) := hmp.map_eq
    have he1 : (e x).1 = x 0 := rfl
    have he2 : (fun i : Fin W => K i.succ ((e x).2 i)) = fun i : Fin W => K i.succ (x i.succ) := rfl
    rw [he1, he2, ← hmap, Measure.map_map e.symm.measurable e.measurable]
    simp

/-- **Exact `W`-Lane Lockstep Product Invariance (`K^{\otimes W}` preserves `π^{\otimes W}`):**
Whenever each lane's Markov kernel `K w` preserves `π`, the `W`-lane lockstep product kernel
preserves the `W`-fold product stationary law `Measure.pi (fun _ : Fin W => π)`. -/
theorem lockstepProductKernel_invariant {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)],
      (∀ w, π.bind (K w) = π) →
      (Measure.pi (fun _ : Fin W => π)).bind (lockstepProductKernel K) =
        Measure.pi (fun _ : Fin W => π)
  | 0, _, _, _ => by
    unfold lockstepProductKernel
    exact (SoundRewrite.refl _).sound
  | W + 1, K, _, hinv => by
    have : IsMarkovKernel (lockstepProductKernel (fun i : Fin W => K i.succ)) :=
      lockstepProductKernel_isMarkov (fun i => K i.succ)
    unfold lockstepProductKernel
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (W + 1) => X) 0
    set μ := Measure.pi (fun _ : Fin (W + 1) => π)
    set μ' := Measure.pi (fun _ : Fin W => π)
    set K' := lockstepProductKernel (fun i : Fin W => K i.succ)
    have hmap_bind : μ.bind (((K 0 ∥ₖ K').comap e e.measurable).map e.symm) =
        ((μ.map e).bind (K 0 ∥ₖ K')).map e.symm := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.map_apply e.symm.measurable hs,
        Measure.bind_apply (e.symm.measurable hs) (Kernel.aemeasurable _),
        lintegral_map ((K 0 ∥ₖ K').measurable_coe (e.symm.measurable hs)) e.measurable]
      refine lintegral_congr fun x => ?_
      rw [Kernel.map_apply' _ e.symm.measurable x hs, Kernel.comap_apply]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (W + 1) => π) 0
    have hme : μ.map e = π.prod μ' := hmp.map_eq
    have hih : μ'.bind K' = μ' :=
      lockstepProductKernel_invariant π (fun i => K i.succ) (fun i => hinv i.succ)
    rw [hmap_bind, hme, parallelComp_bind_prod π μ' (K 0) K', hinv 0, hih, ← hme,
      Measure.map_map e.symm.measurable e.measurable]
    simp

/-- **`n`-Step `W`-Lane Lockstep Rollout Invariance:** -/
theorem lockstepProductKernel_iter_invariant {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {W : ℕ}
    (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)]
    (hinv : ∀ w, π.bind (K w) = π) :
    ∀ n : ℕ,
      (Measure.pi (fun _ : Fin W => π)).bind (iterKernel (lockstepProductKernel K) n) =
        Measure.pi (fun _ : Fin W => π)
  | 0 => (SoundRewrite.refl _).sound
  | n + 1 => by
    change (Measure.pi (fun _ : Fin W => π)).bind
      (lockstepProductKernel K ∘ₖ iterKernel (lockstepProductKernel K) n) = _
    have hcomp : ∀ (μ : Measure (Fin W → X)) (K₂ K₁ : Kernel (Fin W → X) (Fin W → X)),
        μ.bind (K₂ ∘ₖ K₁) = (μ.bind K₁).bind K₂ := by
      intro μ K₂ K₁
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (K₂.measurable_coe hs).aemeasurable]
      refine lintegral_congr fun x => Kernel.comp_apply' _ _ _ hs
    rw [hcomp, lockstepProductKernel_iter_invariant π K hinv n,
      lockstepProductKernel_invariant π K hinv]

theorem lockstepProductKernel_soundRewrite {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {W : ℕ}
    (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)]
    (hinv : ∀ w, π.bind (K w) = π) :
    SoundRewrite (Measure.pi (fun _ : Fin W => π)) (Measure.pi (fun _ : Fin W => π))
      (lockstepProductKernel K) where
  markov := lockstepProductKernel_isMarkov K
  sound := lockstepProductKernel_invariant π K hinv

/-- **`W = 4` Lockstep Many-Chain Shared-Warmup Invariance on `ℝ^{4 × d}`:**
Four SIMD/lockstep lanes sharing frozen warmup parameters `w_warmup` (e.g. shared `(ε, M)`)
with independent per-lane transitions `K_lane w_warmup` preserve the exact 4-chain product
target law `π^{\otimes 4}` for every `n`-step production rollout. -/
theorem lockstepW4_sharedWarmup_invariant {W_params : Type*} {d : ℕ}
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (w_warmup : W_params)
    (K_lane : W_params → Fin 4 → Kernel (Fin d → ℝ) (Fin d → ℝ))
    [∀ lane, IsMarkovKernel (K_lane w_warmup lane)]
    (hinv : ∀ lane : Fin 4, π.bind (K_lane w_warmup lane) = π) (n : ℕ) :
    (Measure.pi (fun _ : Fin 4 => π)).bind
      (iterKernel (lockstepProductKernel (K_lane w_warmup)) n) =
      Measure.pi (fun _ : Fin 4 => π) :=
  lockstepProductKernel_iter_invariant π (K_lane w_warmup) hinv n

/-! ### 4.2 5-Stage Palindromic `MN2` Isokinetic MAMS Rollout (`D-K-D-K-D`) -/

private lemma mamsUnitForce_norm_sq' {d : ℕ} (f : Fin d → ℝ) (hf : vecNormSq f ≠ 0) :
    vecNormSq (mamsUnitForce f) = 1 := by
  have hnn : 0 ≤ vecNormSq f := by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (f i)
  have hpos : 0 < vecNormSq f := lt_of_le_of_ne hnn (Ne.symm hf)
  unfold vecNormSq vecDot mamsUnitForce
  have h : (∑ i : Fin d, ((Real.sqrt (vecNormSq f))⁻¹ * f i) *
      ((Real.sqrt (vecNormSq f))⁻¹ * f i)) =
      (Real.sqrt (vecNormSq f) ^ 2)⁻¹ * vecNormSq f := by
    unfold vecNormSq vecDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hf]

private lemma mamsDrift_reversible' {d : ℕ} (ε : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) :
    mamsFlip (mamsDrift ε (mamsFlip (mamsDrift ε s))) = s := by
  rcases s with ⟨q, u⟩
  ext i <;> simp [mamsFlip, mamsDrift]

private lemma mamsForceKick_unit_norm' {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsForceKick F ε s).2 = 1 := by
  by_cases hf : vecNormSq (F s.1) = 0
  · have hδ : mamsStepDelta d (F s.1) ε = 0 := by simp [mamsStepDelta, hf]
    have hk : (mamsForceKick F ε s).2 = s.2 := by
      ext i
      simp [mamsForceKick, hδ, mamsSphericalKick, mamsDenom, Real.cosh_zero, Real.sinh_zero]
    rw [hk, hu]
  · exact mamsSphericalKick_unit_norm _ _ _ (mamsUnitForce_norm_sq' _ hf) hu

private lemma mamsForceKick_reversible' {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsForceKick F ε (mamsFlip (mamsForceKick F ε s))) = s := by
  rcases s with ⟨q, u⟩
  by_cases hf : vecNormSq (F q) = 0
  · have hδ : mamsStepDelta d (F q) ε = 0 := by simp [mamsStepDelta, hf]
    ext i
    · rfl
    · simp [mamsFlip, mamsForceKick, hδ, mamsSphericalKick, mamsDenom,
        Real.cosh_zero, Real.sinh_zero]
  · have hrev := mamsSphericalKick_reversible
      (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u (mamsUnitForce_norm_sq' _ hf) hu
    ext i
    · rfl
    · change -mamsSphericalKick (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε)
        (-mamsSphericalKick (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u) i = u i
      rw [hrev]
      simp

private lemma mamsForceKickLogJac_rev' {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsForceKickLogJac F ε (mamsFlip (mamsForceKick F ε s)) = -mamsForceKickLogJac F ε s := by
  rcases s with ⟨q, u⟩
  by_cases hf : vecNormSq (F q) = 0
  · have hδ : mamsStepDelta d (F q) ε = 0 := by simp [mamsStepDelta, hf]
    simp [mamsForceKickLogJac, mamsFlip, mamsForceKick, hδ, mamsKickLogJac, mamsDenom,
      Real.cosh_zero, Real.sinh_zero]
  · exact mamsKickLogJac_rev
      (mamsUnitForce (F q)) (mamsStepDelta d (F q) ε) u (mamsUnitForce_norm_sq' _ hf) hu

/-- Single 5-stage palindromic `MN2` isokinetic MAMS macro-step:
`D(λ ε) ∘ K(ε / 2) ∘ D((1 - 2 λ) ε) ∘ K(ε / 2) ∘ D(λ ε)`. -/
def mamsMn2Step {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  mamsDrift (lam * ε)
    (mamsForceKick F (ε / 2)
      (mamsDrift ((1 - 2 * lam) * ε)
        (mamsForceKick F (ε / 2)
          (mamsDrift (lam * ε) s))))

/-- Accumulated log-Jacobian of one 5-stage `MN2` isokinetic MAMS macro-step (sum of its
two spherical half-kicks). -/
def mamsMn2StepLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  let s1 := mamsDrift (lam * ε) s
  let s2 := mamsForceKick F (ε / 2) s1
  let s3 := mamsDrift ((1 - 2 * lam) * ε) s2
  mamsForceKickLogJac F (ε / 2) s1 + mamsForceKickLogJac F (ε / 2) s3

/-- Microcanonical energy change `ΔH = (U q' - U q) - logJac` of one `MN2` MAMS macro-step. -/
def mamsMn2StepDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsMn2Step F ε lam s).1 - U s.1) - mamsMn2StepLogJac F ε lam s

/-- `L`-step `MN2` isokinetic MAMS rollout `Φ_MN2^L`. -/
def mamsMn2Rollout {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s)

/-- Accumulated log-Jacobian of an `L`-step `MN2` isokinetic MAMS rollout. -/
def mamsMn2RolloutLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, s =>
    mamsMn2RolloutLogJac F ε lam L s +
      mamsMn2StepLogJac F ε lam (mamsMn2Rollout F ε lam L s)

/-- Accumulated energy change `ΔH = (U q_L - U q_0) - logJac_L` of an `L`-step `MN2` MAMS rollout. -/
def mamsMn2RolloutDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsMn2Rollout F ε lam L s).1 - U s.1) - mamsMn2RolloutLogJac F ε lam L s

/-- Stage weights of `mamsMn2Step` sum to `ε` for both drift and kick stages. -/
theorem mamsMn2_stage_weights (ε lam : ℝ) :
    lam * ε + (1 - 2 * lam) * ε + lam * ε = ε ∧ ε / 2 + ε / 2 = ε := by
  constructor <;> ring

/-- Exact unit-sphere preservation `‖u'‖² = 1` of one `MN2` MAMS macro-step. -/
theorem mamsMn2Step_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsMn2Step F ε lam s).2 = 1 := by
  have h1 : vecNormSq (mamsForceKick F (ε / 2) (mamsDrift (lam * ε) s)).2 = 1 :=
    mamsForceKick_unit_norm' F (ε / 2) (mamsDrift (lam * ε) s) hu
  exact mamsForceKick_unit_norm' F (ε / 2)
    (mamsDrift ((1 - 2 * lam) * ε) (mamsForceKick F (ε / 2) (mamsDrift (lam * ε) s))) h1

private lemma mamsDrift_flip_cancel {d : ℕ} (δ : ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    mamsDrift δ (mamsFlip (mamsDrift δ x)) = mamsFlip x := by
  calc
    mamsDrift δ (mamsFlip (mamsDrift δ x))
        = mamsFlip (mamsFlip (mamsDrift δ (mamsFlip (mamsDrift δ x)))) :=
          (mamsFlip_involutive _).symm
    _ = mamsFlip x := by rw [mamsDrift_reversible' δ x]

private lemma mamsForceKick_flip_cancel {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (δ : ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq x.2 = 1) :
    mamsForceKick F δ (mamsFlip (mamsForceKick F δ x)) = mamsFlip x := by
  calc
    mamsForceKick F δ (mamsFlip (mamsForceKick F δ x))
        = mamsFlip (mamsFlip (mamsForceKick F δ (mamsFlip (mamsForceKick F δ x)))) :=
          (mamsFlip_involutive _).symm
    _ = mamsFlip x := by rw [mamsForceKick_reversible' F δ x hu]

/-- **Exact Momentum-Flip Time-Reversibility of One `MN2` Isokinetic MAMS Macro-Step:**
`mamsFlip ∘ mamsMn2Step F ε lam ∘ mamsFlip ∘ mamsMn2Step F ε lam = id` on `ℝ^d × S^{d-1}`. -/
theorem mamsMn2Step_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam s))) = s := by
  set s1 := mamsDrift (lam * ε) s
  have hu1 : vecNormSq s1.2 = 1 := hu
  set s2 := mamsForceKick F (ε / 2) s1
  have hu2 : vecNormSq s2.2 = 1 := mamsForceKick_unit_norm' F (ε / 2) s1 hu1
  set s3 := mamsDrift ((1 - 2 * lam) * ε) s2
  have hu3 : vecNormSq s3.2 = 1 := hu2
  set s4 := mamsForceKick F (ε / 2) s3
  change mamsFlip (mamsDrift (lam * ε) (mamsForceKick F (ε / 2)
    (mamsDrift ((1 - 2 * lam) * ε) (mamsForceKick F (ε / 2)
      (mamsDrift (lam * ε) (mamsFlip (mamsDrift (lam * ε) s4))))))) = s
  rw [mamsDrift_flip_cancel (lam * ε) s4,
    mamsForceKick_flip_cancel F (ε / 2) s3 hu3,
    mamsDrift_flip_cancel ((1 - 2 * lam) * ε) s2,
    mamsForceKick_flip_cancel F (ε / 2) s1 hu1]
  exact mamsDrift_reversible' (lam * ε) s

/-- **Exact Log-Jacobian Antisymmetry of One `MN2` Isokinetic MAMS Macro-Step:** -/
theorem mamsMn2StepLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2StepLogJac F ε lam (mamsFlip (mamsMn2Step F ε lam s)) =
      -mamsMn2StepLogJac F ε lam s := by
  set s1 := mamsDrift (lam * ε) s
  have hu1 : vecNormSq s1.2 = 1 := hu
  set s2 := mamsForceKick F (ε / 2) s1
  have hu2 : vecNormSq s2.2 = 1 := mamsForceKick_unit_norm' F (ε / 2) s1 hu1
  set s3 := mamsDrift ((1 - 2 * lam) * ε) s2
  have hu3 : vecNormSq s3.2 = 1 := hu2
  set s4 := mamsForceKick F (ε / 2) s3
  unfold mamsMn2StepLogJac mamsMn2Step
  change mamsForceKickLogJac F (ε / 2) (mamsDrift (lam * ε) (mamsFlip (mamsDrift (lam * ε) s4))) +
      mamsForceKickLogJac F (ε / 2)
        (mamsDrift ((1 - 2 * lam) * ε)
          (mamsForceKick F (ε / 2) (mamsDrift (lam * ε) (mamsFlip (mamsDrift (lam * ε) s4))))) =
    -(mamsForceKickLogJac F (ε / 2) s1 + mamsForceKickLogJac F (ε / 2) s3)
  rw [mamsDrift_flip_cancel (lam * ε) s4,
    mamsForceKick_flip_cancel F (ε / 2) s3 hu3,
    mamsDrift_flip_cancel ((1 - 2 * lam) * ε) s2,
    mamsForceKickLogJac_rev' F (ε / 2) s3 hu3,
    mamsForceKickLogJac_rev' F (ε / 2) s1 hu1]
  ring

/-- **Exact Energy-Change Antisymmetry of One `MN2` Isokinetic MAMS Macro-Step:** -/
theorem mamsMn2StepDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2StepDeltaH U F ε lam (mamsFlip (mamsMn2Step F ε lam s)) =
      -mamsMn2StepDeltaH U F ε lam s := by
  unfold mamsMn2StepDeltaH
  have hrev := mamsMn2Step_reversible F ε lam s hu
  have hpos : (mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam s))).1 = s.1 := by
    have := congrArg Prod.fst hrev
    simpa [mamsFlip] using this
  rw [hpos, mamsMn2StepLogJac_rev F ε lam s hu]
  simp only [mamsFlip]
  ring

/-- Exact unit-sphere preservation of an `L`-step `MN2` MAMS rollout. -/
theorem mamsMn2Rollout_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 → vecNormSq (mamsMn2Rollout F ε lam L s).2 = 1
  | 0, _, hu => hu
  | L + 1, s, hu =>
    mamsMn2Step_unit_norm F ε lam _ (mamsMn2Rollout_unit_norm F ε lam L s hu)

private lemma mamsMn2Rollout_succ_comm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
      mamsMn2Rollout F ε lam (k + 1) x = mamsMn2Rollout F ε lam k (mamsMn2Step F ε lam x)
  | 0, _ => rfl
  | k + 1, x => by
    change mamsMn2Step F ε lam (mamsMn2Rollout F ε lam (k + 1) x) = _
    rw [mamsMn2Rollout_succ_comm F ε lam k x]
    rfl

private lemma mamsMn2RolloutLogJac_succ_comm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (k : ℕ) (x : (Fin d → ℝ) × (Fin d → ℝ)),
      mamsMn2RolloutLogJac F ε lam (k + 1) x =
        mamsMn2StepLogJac F ε lam x + mamsMn2RolloutLogJac F ε lam k (mamsMn2Step F ε lam x)
  | 0, _ => by simp [mamsMn2RolloutLogJac, mamsMn2Rollout]
  | k + 1, x => by
    change mamsMn2RolloutLogJac F ε lam (k + 1) x +
        mamsMn2StepLogJac F ε lam (mamsMn2Rollout F ε lam (k + 1) x) = _
    rw [mamsMn2RolloutLogJac_succ_comm F ε lam k x, mamsMn2Rollout_succ_comm F ε lam k x]
    simp only [mamsMn2RolloutLogJac]
    ring

/-- **Exact Momentum-Flip Time-Reversibility of an `L`-Step `MN2` MAMS Rollout:** -/
theorem mamsMn2Rollout_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsFlip (mamsMn2Rollout F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s))) = s
  | 0, s, _ => by simp [mamsMn2Rollout]
  | L + 1, s, hu => by
    have huL : vecNormSq (mamsMn2Rollout F ε lam L s).2 = 1 :=
      mamsMn2Rollout_unit_norm F ε lam L s hu
    change mamsFlip (mamsMn2Rollout F ε lam (L + 1)
      (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s)))) = s
    rw [mamsMn2Rollout_succ_comm F ε lam L]
    have hstep := mamsMn2Step_reversible F ε lam (mamsMn2Rollout F ε lam L s) huL
    have hinner : mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s))) =
        mamsFlip (mamsMn2Rollout F ε lam L s) := by
      calc
        mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s)))
            = mamsFlip (mamsFlip (mamsMn2Step F ε lam
                (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s))))) :=
              (mamsFlip_involutive _).symm
        _ = mamsFlip (mamsMn2Rollout F ε lam L s) := by rw [hstep]
    rw [hinner]
    exact mamsMn2Rollout_reversible F ε lam L s hu

/-- Specialization of `mamsMn2Rollout_reversible` to the optimal Omelyan parameter `λ_c`. -/
theorem mamsMn2Rollout_lambdaC_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsMn2Rollout F ε omelyanLambdaC L
      (mamsFlip (mamsMn2Rollout F ε omelyanLambdaC L s))) = s :=
  mamsMn2Rollout_reversible F ε omelyanLambdaC L s hu

/-- **Exact Log-Jacobian Antisymmetry of an `L`-Step `MN2` MAMS Rollout:** -/
theorem mamsMn2RolloutLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsMn2RolloutLogJac F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s)) =
        -mamsMn2RolloutLogJac F ε lam L s
  | 0, _, _ => by simp [mamsMn2RolloutLogJac]
  | L + 1, s, hu => by
    have huL : vecNormSq (mamsMn2Rollout F ε lam L s).2 = 1 :=
      mamsMn2Rollout_unit_norm F ε lam L s hu
    change mamsMn2RolloutLogJac F ε lam (L + 1)
      (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s))) =
      -(mamsMn2RolloutLogJac F ε lam L s + mamsMn2StepLogJac F ε lam (mamsMn2Rollout F ε lam L s))
    rw [mamsMn2RolloutLogJac_succ_comm F ε lam L]
    have hstep := mamsMn2Step_reversible F ε lam (mamsMn2Rollout F ε lam L s) huL
    have hinner : mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s))) =
        mamsFlip (mamsMn2Rollout F ε lam L s) := by
      calc
        mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s)))
            = mamsFlip (mamsFlip (mamsMn2Step F ε lam
                (mamsFlip (mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s))))) :=
              (mamsFlip_involutive _).symm
        _ = mamsFlip (mamsMn2Rollout F ε lam L s) := by rw [hstep]
    rw [hinner, mamsMn2StepLogJac_rev F ε lam (mamsMn2Rollout F ε lam L s) huL,
      mamsMn2RolloutLogJac_rev F ε lam L s hu]
    ring

/-- **Exact Energy-Change Antisymmetry of an `L`-Step `MN2` MAMS Rollout:** -/
theorem mamsMn2RolloutDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2RolloutDeltaH U F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s)) =
      -mamsMn2RolloutDeltaH U F ε lam L s := by
  unfold mamsMn2RolloutDeltaH
  have hrev := mamsMn2Rollout_reversible F ε lam L s hu
  have hpos : (mamsMn2Rollout F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s))).1 = s.1 := by
    have := congrArg Prod.fst hrev
    simpa [mamsFlip] using this
  rw [hpos, mamsMn2RolloutLogJac_rev F ε lam L s hu]
  simp only [mamsFlip]
  ring

/-- **Exact Jacobian-Weighted MH Detailed Balance for an `L`-Step `MN2` MAMS Rollout:** -/
theorem mamsMn2Rollout_mh_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsMn2Rollout F ε lam L s
    let dH := mamsMn2RolloutDeltaH U F ε lam L s
    let dHrev := mamsMn2RolloutDeltaH U F ε lam L (mamsFlip s')
    let logJ := mamsMn2RolloutLogJac F ε lam L s
    Real.exp (-U s.1) * min 1 (Real.exp (-dH)) =
      Real.exp (-U s'.1) * Real.exp logJ * min 1 (Real.exp (-dHrev)) := by
  intro s' dH dHrev logJ
  have hdH : dHrev = -dH := mamsMn2RolloutDeltaH_rev U F ε lam L s hu
  rw [hdH, neg_neg]
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
    mul_min_of_nonneg _ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, mul_one]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have h1 : -U s.1 + -dH = -U s'.1 + logJ := by
    dsimp only [dH, mamsMn2RolloutDeltaH, s', logJ]; ring
  have h2 : -U s'.1 + logJ + dH = -U s.1 := by
    dsimp only [dH, mamsMn2RolloutDeltaH, s', logJ]; ring
  rw [h1, h2, min_comm]

/-- **Exact Jacobian-Weighted Detailed Balance for an `L`-Step `MN2` MAMS Rollout under
Symmetric `|ΔH| ≤ B` Divergence Guard (`symGuardAccept`):** -/
theorem mamsMn2Rollout_symGuard_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam B : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsMn2Rollout F ε lam L s
    let dH := mamsMn2RolloutDeltaH U F ε lam L s
    let dHrev := mamsMn2RolloutDeltaH U F ε lam L (mamsFlip s')
    let logJ := mamsMn2RolloutLogJac F ε lam L s
    Real.exp (-U s.1) * symGuardAccept B dH =
      Real.exp (-U s'.1) * Real.exp logJ * symGuardAccept B dHrev := by
  intro s' dH dHrev logJ
  have hdH : dHrev = -dH := mamsMn2RolloutDeltaH_rev U F ε lam L s hu
  rw [hdH, symGuardAccept_balance_ratio B dH, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hexp : -U s.1 + -dH = -U s'.1 + logJ := by
    dsimp only [dH, mamsMn2RolloutDeltaH, s', logJ]; ring
  rw [hexp]

/-! ### 4.3 Margossian et al. (2024) Nested-`Rhat` Superchain Variance Decomposition -/

/-- Mean of subchain `(k, m)` across its `N` draws. -/
def subchainMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) (k : Fin K) (m : Fin M) : ℝ :=
  (∑ n : Fin N, x k m n) / (N : ℝ)

/-- Mean of superchain `k` across its `M` subchains. -/
def superchainMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) (k : Fin K) : ℝ :=
  (∑ m : Fin M, subchainMean x k m) / (M : ℝ)

/-- Grand mean across all `K` superchains. -/
def grandMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (∑ k : Fin K, superchainMean x k) / (K : ℝ)

/-- Total sum of squares around the grand mean across all `K * M * N` draws. -/
def totalSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - grandMean x) ^ 2

/-- Between-superchain sum of squared deviations of superchain means from the grand mean. -/
def betweenSuperSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, (superchainMean x k - grandMean x) ^ 2

/-- Total within-superchain sum of squares around each superchain mean. -/
def withinSuperSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - superchainMean x k) ^ 2

/-- Between-subchain sum of squares within each superchain. -/
def withinSuperBetweenSubSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2

/-- Within-subchain sum of squares around each subchain mean. -/
def withinSubSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2

/-- Margossian et al. (2024) between-superchain variance `B_super` (for `K ≥ 2`). -/
def nestedBSuper {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  betweenSuperSS x / ((K : ℝ) - 1)

/-- Within-superchain variance component `W_super` of Margossian et al. (2024):
mean across `K` superchains of each superchain's within-subchain variance plus (when `M ≥ 2`)
its between-subchain sample variance. -/
def nestedWSuper {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (∑ k : Fin K,
    ((∑ m : Fin M, (∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2) / ((N : ℝ) - 1)) / (M : ℝ) +
      if 2 ≤ M then
        (∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2) / ((M : ℝ) - 1)
      else 0)) / (K : ℝ)

/-- Squared Margossian et al. (2024) nested potential scale reduction factor
`R̂_nested² = (W_super + B_super) / W_super`. -/
def nestedRhatSq {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (nestedWSuper x + nestedBSuper x) / nestedWSuper x

private lemma sum_centered_eq_zero {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    ∑ i : Fin n, (v i - (∑ j : Fin n, v j) / (n : ℝ)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

private lemma sum_sq_shift {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (c : ℝ) :
    let μ := (∑ j : Fin n, v j) / (n : ℝ)
    ∑ i : Fin n, (v i - c) ^ 2 = (n : ℝ) * (μ - c) ^ 2 + ∑ i : Fin n, (v i - μ) ^ 2 := by
  intro μ
  have hpt : ∀ i : Fin n, (v i - c) ^ 2 =
      (μ - c) ^ 2 + 2 * (μ - c) * (v i - μ) + (v i - μ) ^ 2 := fun i => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_centered_eq_zero hn v, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Exact Within-Superchain Sum-of-Squares Decomposition:**
`withinSuperSS x = N * withinSuperBetweenSubSS x + withinSubSS x` for all `N ≥ 1`. -/
theorem withinSuperSS_decomp {K M N : ℕ} (hN : 1 ≤ N) (x : Fin K → Fin M → Fin N → ℝ) :
    withinSuperSS x = (N : ℝ) * withinSuperBetweenSubSS x + withinSubSS x := by
  unfold withinSuperSS withinSuperBetweenSubSS withinSubSS
  have hinner : ∀ (k : Fin K) (m : Fin M),
      ∑ n : Fin N, (x k m n - superchainMean x k) ^ 2 =
        (N : ℝ) * (subchainMean x k m - superchainMean x k) ^ 2 +
          ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2 := fun k m =>
    sum_sq_shift hN (fun n => x k m n) (superchainMean x k)
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Exact Two-Level Superchain Total-Variance (ANOVA) Decomposition:**
`totalSS x = (M * N) * betweenSuperSS x + withinSuperSS x` for all `M ≥ 1, N ≥ 1`. -/
theorem nestedAnova_ss_decomp {K M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    totalSS x = ((M : ℝ) * (N : ℝ)) * betweenSuperSS x + withinSuperSS x := by
  have h1 : ∀ (k : Fin K) (m : Fin M),
      ∑ n : Fin N, (x k m n - grandMean x) ^ 2 =
        (N : ℝ) * (subchainMean x k m - grandMean x) ^ 2 +
          ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2 := fun k m =>
    sum_sq_shift hN (fun n => x k m n) (grandMean x)
  have h2 : ∀ k : Fin K,
      ∑ m : Fin M, (subchainMean x k m - grandMean x) ^ 2 =
        (M : ℝ) * (superchainMean x k - grandMean x) ^ 2 +
          ∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2 := fun k =>
    sum_sq_shift hM (fun m => subchainMean x k m) (grandMean x)
  calc
    totalSS x
        = ∑ k : Fin K, ∑ m : Fin M,
            ((N : ℝ) * (subchainMean x k m - grandMean x) ^ 2 +
              ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2) := by
          unfold totalSS
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => h1 k m
    _ = ∑ k : Fin K, ((N : ℝ) * (∑ m : Fin M, (subchainMean x k m - grandMean x) ^ 2) +
            ∑ m : Fin M, ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ k : Fin K,
            (((M : ℝ) * (N : ℝ)) * (superchainMean x k - grandMean x) ^ 2 +
              (N : ℝ) * (∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2) +
              ∑ m : Fin M, ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [h2 k]
            ring
    _ = ((M : ℝ) * (N : ℝ)) * betweenSuperSS x +
          ((N : ℝ) * withinSuperBetweenSubSS x + withinSubSS x) := by
          unfold betweenSuperSS withinSuperBetweenSubSS withinSubSS
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
    _ = ((M : ℝ) * (N : ℝ)) * betweenSuperSS x + withinSuperSS x := by
          rw [withinSuperSS_decomp hN x]

/-- **Exact Three-Level Superchain–Subchain–Draw ANOVA Sum-of-Squares Decomposition:**
`totalSS x = (M * N) * betweenSuperSS x + N * withinSuperBetweenSubSS x + withinSubSS x`. -/
theorem nestedAnova_three_level_ss_decomp {K M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    totalSS x =
      ((M : ℝ) * (N : ℝ)) * betweenSuperSS x +
        (N : ℝ) * withinSuperBetweenSubSS x +
        withinSubSS x := by
  rw [nestedAnova_ss_decomp hM hN x, withinSuperSS_decomp hN x]
  ring

/-- Non-negativity of `B_super` for `K ≥ 2` superchains. -/
theorem nestedBSuper_nonneg {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ) :
    0 ≤ nestedBSuper x := by
  unfold nestedBSuper betweenSuperSS
  have hden : 0 < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hden.le

/-- Non-negativity of `W_super` for `N ≥ 2` draws per subchain (and arbitrary `K, M : ℕ`). -/
theorem nestedWSuper_nonneg {K M N : ℕ} (hN : 2 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    0 ≤ nestedWSuper x := by
  unfold nestedWSuper
  have hKpos : 0 ≤ (K : ℝ) := by exact_mod_cast (Nat.zero_le K)
  have hMpos : 0 ≤ (M : ℝ) := by exact_mod_cast (Nat.zero_le M)
  have hNsub : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine div_nonneg (Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_) hKpos
  · exact div_nonneg
      (Finset.sum_nonneg fun m _ =>
        div_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _) hNsub.le)
      hMpos
  · split_ifs with hM2
    · have hMsub : 0 < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      exact div_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _) hMsub.le
    · exact le_rfl

/-- **Nested-`Rhat` Lower Bound (`R̂_nested² ≥ 1`):**
Whenever `K ≥ 2` and `W_super > 0`, `nestedRhatSq x ≥ 1`. -/
theorem nestedRhatSq_ge_one {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ)
    (hW : 0 < nestedWSuper x) :
    1 ≤ nestedRhatSq x := by
  unfold nestedRhatSq
  rw [one_le_div hW]
  linarith [nestedBSuper_nonneg hK x]

/-- **Nested-`Rhat` Equality Characterization (`R̂_nested² = 1 ↔` Equal Superchain Means):**
Whenever `K ≥ 2` and `W_super > 0`, `nestedRhatSq x = 1` if and only if all `K` superchain
means are equal. -/
theorem nestedRhatSq_eq_one_iff {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ)
    (hW : 0 < nestedWSuper x) :
    nestedRhatSq x = 1 ↔ ∀ k₁ k₂ : Fin K, superchainMean x k₁ = superchainMean x k₂ := by
  have hden : 0 < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hEq k₁ k₂
    unfold nestedRhatSq at hEq
    have hnum : nestedWSuper x + nestedBSuper x = nestedWSuper x := by
      have := (div_eq_one_iff_eq hW.ne').mp hEq
      exact this
    have hB0 : nestedBSuper x = 0 := by linarith
    unfold nestedBSuper betweenSuperSS at hB0
    have hSS0 : ∑ k : Fin K, (superchainMean x k - grandMean x) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hB0).resolve_right hden.ne'
    have hall : ∀ k : Fin K, (superchainMean x k - grandMean x) ^ 2 = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSS0 k (Finset.mem_univ k)
    have h1 : superchainMean x k₁ = grandMean x := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall k₁))
    have h2 : superchainMean x k₂ = grandMean x := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall k₂))
    exact h1.trans h2.symm
  · intro hall
    have hgm : ∀ k : Fin K, superchainMean x k = grandMean x := fun k => by
      unfold grandMean
      have hconst : ∑ j : Fin K, superchainMean x j = (K : ℝ) * superchainMean x k := by
        calc
          ∑ j : Fin K, superchainMean x j = ∑ _j : Fin K, superchainMean x k :=
            Finset.sum_congr rfl fun j _ => hall j k
          _ = (K : ℝ) * superchainMean x k := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst]
      field_simp [hKpos]
    have hB0 : nestedBSuper x = 0 := by
      unfold nestedBSuper betweenSuperSS
      have hSS0 : ∑ k : Fin K, (superchainMean x k - grandMean x) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hgm k, sub_self, sq]
        ring
      rw [hSS0, zero_div]
    unfold nestedRhatSq
    rw [hB0, add_zero, div_self hW.ne']

/-- **Strict Non-Convergence Detection (`R̂_nested² > 1`):**
Whenever `K ≥ 2`, `W_super > 0`, and two superchains have distinct means, `nestedRhatSq x > 1`. -/
theorem nestedRhatSq_gt_one_of_disagree {K M N : ℕ} (hK : 2 ≤ K)
    (x : Fin K → Fin M → Fin N → ℝ) (hW : 0 < nestedWSuper x)
    (hDis : ∃ k₁ k₂ : Fin K, superchainMean x k₁ ≠ superchainMean x k₂) :
    1 < nestedRhatSq x := by
  have hge := nestedRhatSq_ge_one hK x hW
  have hne : nestedRhatSq x ≠ 1 := by
    intro hEq
    rcases hDis with ⟨k₁, k₂, hneq⟩
    exact hneq ((nestedRhatSq_eq_one_iff hK x hW).mp hEq k₁ k₂)
  exact lt_of_le_of_ne hge (Ne.symm hne)

end NumenomicsPPL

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
Statement-only comparator challenge for `NumenomicsPPL.V011TargetEssStopping`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Naive Optional-Stopping & ESS/Variance-Peeking Counterexamples -/

def radVal (b : Bool) : ℝ :=
  if b then 1 else -1

def naiveStopTime (ω : Bool × Bool) : ℕ :=
  if ω.1 then 1 else 2

def naiveStopSum (ω : Bool × Bool) : ℝ :=
  if ω.1 then radVal ω.1 else radVal ω.1 + radVal ω.2

def naiveStopSampleMean (ω : Bool × Bool) : ℝ :=
  naiveStopSum ω / (naiveStopTime ω : ℝ)

theorem radVal_mean_zero :
    (∑ b : Bool, (1 / 2 : ℝ) * radVal b) = 0 := by
  sorry

theorem naiveStop_sum_mean_zero :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSum ω) = 0 := by
  sorry

theorem naiveStop_sampleMean_eq_quarter :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSampleMean ω) = 1 / 4 := by
  sorry

theorem naiveStop_sampleMean_biased :
    (∑ ω : Bool × Bool, (1 / 4 : ℝ) * naiveStopSampleMean ω) ≠
      (∑ b : Bool, (1 / 2 : ℝ) * radVal b) := by
  sorry

def skewProb (i : Fin 2) : ℝ :=
  if i = 0 then 2 / 3 else 1 / 3

def skewVal (i : Fin 2) : ℝ :=
  if i = 0 then -1 else 2

def variancePeekSampleMean (ω : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  if ω.1 = ω.2.1 then
    (skewVal ω.1 + skewVal ω.2.1) / 2
  else
    (skewVal ω.1 + skewVal ω.2.1 + skewVal ω.2.2) / 3

def skewPathProb (ω : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  skewProb ω.1 * skewProb ω.2.1 * skewProb ω.2.2

theorem skewProb_sum_one :
    (∑ i : Fin 2, skewProb i) = 1 := by
  sorry

theorem skewVal_mean_zero :
    (∑ i : Fin 2, skewProb i * skewVal i) = 0 := by
  sorry

theorem variancePeek_sampleMean_eq :
    (∑ ω : Fin 2 × Fin 2 × Fin 2, skewPathProb ω * variancePeekSampleMean ω) = -(2 / 27 : ℝ) := by
  sorry

theorem variancePeek_sampleMean_biased :
    (∑ ω : Fin 2 × Fin 2 × Fin 2, skewPathProb ω * variancePeekSampleMean ω) ≠
      (∑ i : Fin 2, skewProb i * skewVal i) := by
  sorry

/-! ## Section 2: Two-Phase Independent-Pilot Horizon Sizing & `AutoTopology` -/

def pilotSizedHorizon (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) : ℕ :=
  min nMax (max nMin (Nat.ceil (targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw))))

theorem pilotSizedHorizon_bounds (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) (hMinMax : nMin ≤ nMax) :
    nMin ≤ pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax ∧
      pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax ≤ nMax := by
  sorry

theorem pilotSizedHorizon_pos (targetEss safety : ℝ) (numChains : ℕ) (pilotEssPerDraw : ℝ)
    (nMin nMax : ℕ) (hPos : 1 ≤ nMin) (hMinMax : nMin ≤ nMax) :
    1 ≤ pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax := by
  sorry

theorem pilotSizedHorizon_meets_target (targetEss safety : ℝ) (numChains : ℕ)
    (pilotEssPerDraw : ℝ) (nMin nMax : ℕ)
    (hChains : 0 < numChains) (hEss : 0 < pilotEssPerDraw)
    (hCap : targetEss * safety / ((numChains : ℝ) * pilotEssPerDraw) ≤ (nMax : ℝ)) :
    targetEss * safety ≤
      (numChains : ℝ) *
        (pilotSizedHorizon targetEss safety numChains pilotEssPerDraw nMin nMax : ℝ) *
        pilotEssPerDraw := by
  sorry

def pathStepKernel {X : Type*} [MeasurableSpace X] (K : Kernel X X) (k : ℕ) :
    Kernel (Fin (k + 1) → X) (Fin (k + 2) → X) :=
  (Kernel.id ×ₖ K.comap (fun xs : Fin (k + 1) → X => xs (Fin.last k))
    (measurable_pi_apply (Fin.last k))).map (fun p => Fin.snoc p.1 p.2)

def markovChainLaw {X : Type*} [MeasurableSpace X] (π : Measure X) (K : Kernel X X) :
    (k : ℕ) → Measure (Fin (k + 1) → X)
  | 0 => π.map (fun x _ => x)
  | k + 1 => (markovChainLaw π K k).bind (pathStepKernel K k)

def pathSampleMean {X : Type*} (f : X → ℝ) {k : ℕ} (xs : Fin (k + 1) → X) : ℝ :=
  (∑ i : Fin (k + 1), f (xs i)) / ((k + 1 : ℕ) : ℝ)

theorem pathStepKernel_isMarkov {X : Type*} [MeasurableSpace X] (K : Kernel X X)
    [IsMarkovKernel K] (k : ℕ) :
    IsMarkovKernel (pathStepKernel K k) := by
  sorry

theorem markovChainLaw_isProbability {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] (K : Kernel X X) [IsMarkovKernel K] :
    ∀ k : ℕ, IsProbabilityMeasure (markovChainLaw π K k) := by
  sorry

theorem markovChainLaw_marginal_eq {X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      (markovChainLaw π K k).map (fun xs => xs i) = π := by
  sorry

theorem markovChainLaw_pathSampleMean_unbiased {X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (k : ℕ) (f : X → ℝ) (hf : Integrable f π) :
    ∫ xs, pathSampleMean f xs ∂(markovChainLaw π K k) = ∫ x, f x ∂π := by
  sorry

theorem twoPhase_marginal_invariant {Ω₁ X : Type*} [MeasurableSpace X]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (ω₁ : Ω₁) (i : Fin ((N ω₁ - 1) + 1)) :
    (markovChainLaw π (K ω₁) (N ω₁ - 1)).map (fun xs => xs i) = π := by
  sorry

theorem twoPhase_conditional_unbiased {Ω₁ X : Type*} [MeasurableSpace X]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (f : X → ℝ) (hf : Integrable f π) (ω₁ : Ω₁) :
    ∫ xs, pathSampleMean f xs ∂(markovChainLaw π (K ω₁) (N ω₁ - 1)) = ∫ x, f x ∂π := by
  sorry

theorem twoPhase_unconditional_unbiased {Ω₁ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (N : Ω₁ → ℕ) (K : Ω₁ → Kernel X X)
    [∀ ω₁, IsMarkovKernel (K ω₁)]
    (hinv : ∀ ω₁, π.bind (K ω₁) = π)
    (f : X → ℝ) (hf : Integrable f π) :
    ∫ ω₁, (∫ xs, pathSampleMean f xs ∂(markovChainLaw π (K ω₁) (N ω₁ - 1))) ∂μ₁ =
      ∫ x, f x ∂π := by
  sorry

/-! ### Warmup-Selected `AutoTopology` Invariance vs Mid-Production Switching -/

inductive SamplingTopology
  | singleChainPerCore
  | lockstepW4
  | gpuManyChain
  deriving DecidableEq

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
  sorry

theorem autoTopologyKernel_invariant {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁) (π : Measure X)
    (K_single K_w4 K_gpu : Kernel X X)
    (hSingle : π.bind K_single = π)
    (hW4 : π.bind K_w4 = π)
    (hGpu : π.bind K_gpu = π) :
    π.bind (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) = π := by
  sorry

theorem autoTopologyKernel_soundRewrite {Ω₁ X : Type*} [MeasurableSpace X]
    (select : Ω₁ → SamplingTopology) (ω₁ : Ω₁) (π : Measure X)
    (K_single K_w4 K_gpu : Kernel X X)
    [IsMarkovKernel K_single] [IsMarkovKernel K_w4] [IsMarkovKernel K_gpu]
    (hSingle : π.bind K_single = π)
    (hW4 : π.bind K_w4 = π)
    (hGpu : π.bind K_gpu = π) :
    SoundRewrite π π (autoTopologyKernel select ω₁ K_single K_w4 K_gpu) := by
  sorry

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
  sorry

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
  sorry

/-! ## Section 3: `DiscardAndDouble` Fresh-Block Extension & Finite-Horizon Optional Stopping -/

def doublingHorizon (nInit r : ℕ) : ℕ :=
  nInit * 2 ^ r

theorem doublingHorizon_pos (nInit r : ℕ) (h : 1 ≤ nInit) :
    1 ≤ doublingHorizon nInit r := by
  sorry

theorem doublingHorizon_mono (nInit r₁ r₂ : ℕ) (h : r₁ ≤ r₂) :
    doublingHorizon nInit r₁ ≤ doublingHorizon nInit r₂ := by
  sorry

theorem discardAndDouble_conditional_unbiased {Ω_diag X : Type*} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (nInit R : ℕ) (roundIdx : Ω_diag → Fin (R + 1))
    (f : X → ℝ) (hf : Integrable f π) (ω_diag : Ω_diag) :
    ∫ xs, pathSampleMean f xs ∂
      (markovChainLaw π K (doublingHorizon nInit (roundIdx ω_diag).val - 1)) =
      ∫ x, f x ∂π := by
  sorry

theorem discardAndDouble_unconditional_unbiased {Ω_diag X : Type*}
    [MeasurableSpace Ω_diag] [MeasurableSpace X]
    (μ_diag : Measure Ω_diag) [IsProbabilityMeasure μ_diag]
    (π : Measure X) (K : Kernel X X) [IsMarkovKernel K] (hinv : π.bind K = π)
    (nInit R : ℕ) (roundIdx : Ω_diag → Fin (R + 1))
    (f : X → ℝ) (hf : Integrable f π) :
    ∫ ω_diag, (∫ xs, pathSampleMean f xs ∂
      (markovChainLaw π K (doublingHorizon nInit (roundIdx ω_diag).val - 1))) ∂μ_diag =
      ∫ x, f x ∂π := by
  sorry

/-! ### Finite-Horizon Discrete Martingale Optional Stopping & Ratio-Bias Boundary -/

def IsBoundedStoppingTime {Ω : Type*} (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ T) ∧ (∀ t, MeasurableSet[ℱ t] {ω | τ ω ≤ t})

def IsFiniteMartingale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (M : ℕ → Ω → ℝ) : Prop :=
  (∀ t ≤ T, Integrable (M t) μ) ∧
  (∀ t < T, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
    ∫ ω in A, (M (t + 1) ω - M t ω) ∂μ = 0)

theorem stopped_process_telescope {Ω : Type*} (M : ℕ → Ω → ℝ) (T : ℕ) (τ : Ω → ℕ)
    (hτ : ∀ ω, τ ω ≤ T) (ω : Ω) :
    M (τ ω) ω - M 0 ω =
      ∑ t ∈ Finset.range T,
        Set.indicator {ω' : Ω | t < τ ω'} (fun ω' => M (t + 1) ω' - M t ω') ω := by
  sorry

theorem finite_martingale_optional_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (hℱ : ∀ t < T, ℱ t ≤ mΩ)
    (M : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hM : IsFiniteMartingale μ ℱ T M) (hτ : IsBoundedStoppingTime ℱ T τ) :
    ∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  sorry

def martingaleDiffSum {Ω : Type*} (D : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, D k ω

theorem martingale_diff_stopped_sum_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (T : ℕ) (hℱ : ∀ t < T, ℱ t ≤ mΩ)
    (D : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hInt : ∀ t < T, Integrable (D t) μ)
    (hZero : ∀ t < T, ∀ A : Set Ω, MeasurableSet[ℱ t] A → ∫ ω in A, D t ω ∂μ = 0)
    (hτ : IsBoundedStoppingTime ℱ T τ) :
    ∫ ω, martingaleDiffSum D (τ ω) ω ∂μ = 0 := by
  sorry

theorem stopped_ratio_bias_covariance_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S_τ : Ω → ℝ) (τ : Ω → ℕ) (c : ℝ)
    (hS : Integrable S_τ μ)
    (hRatio : Integrable (fun ω => S_τ ω / (τ ω : ℝ)) μ)
    (hMeanZero : ∫ ω, S_τ ω ∂μ = 0) :
    ∫ ω, S_τ ω / (τ ω : ℝ) ∂μ =
      ∫ ω, S_τ ω * (1 / (τ ω : ℝ) - 1 / c) ∂μ := by
  sorry

/-! ## Section 4: `W=4` Lockstep Product Invariance, `MN2` Isokinetic MAMS Rollout & Nested-`Rhat` -/

/-! ### 4.1 `W`-Lane Lockstep Many-Chain Product Invariance (`K^{\otimes W}`) -/

def lockstepProductKernel {X : Type*} [MeasurableSpace X] :
    {W : ℕ} → (Fin W → Kernel X X) → Kernel (Fin W → X) (Fin W → X)
  | 0, _ => Kernel.id
  | W + 1, K =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (W + 1) => X) 0
    ((K 0 ∥ₖ lockstepProductKernel (fun i => K i.succ)).comap e e.measurable).map e.symm

theorem lockstepProductKernel_isMarkov {X : Type*} [MeasurableSpace X] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)],
      IsMarkovKernel (lockstepProductKernel K) := by
  sorry

theorem lockstepProductKernel_apply {X : Type*} [MeasurableSpace X] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)] (x : Fin W → X),
      lockstepProductKernel K x = Measure.pi (fun w => K w (x w)) := by
  sorry

theorem lockstepProductKernel_invariant {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] :
    ∀ {W : ℕ} (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)],
      (∀ w, π.bind (K w) = π) →
      (Measure.pi (fun _ : Fin W => π)).bind (lockstepProductKernel K) =
        Measure.pi (fun _ : Fin W => π) := by
  sorry

theorem lockstepProductKernel_iter_invariant {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {W : ℕ}
    (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)]
    (hinv : ∀ w, π.bind (K w) = π) :
    ∀ n : ℕ,
      (Measure.pi (fun _ : Fin W => π)).bind (iterKernel (lockstepProductKernel K) n) =
        Measure.pi (fun _ : Fin W => π) := by
  sorry

theorem lockstepProductKernel_soundRewrite {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {W : ℕ}
    (K : Fin W → Kernel X X) [∀ w, IsMarkovKernel (K w)]
    (hinv : ∀ w, π.bind (K w) = π) :
    SoundRewrite (Measure.pi (fun _ : Fin W => π)) (Measure.pi (fun _ : Fin W => π))
      (lockstepProductKernel K) := by
  sorry

theorem lockstepW4_sharedWarmup_invariant {W_params : Type*} {d : ℕ}
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (w_warmup : W_params)
    (K_lane : W_params → Fin 4 → Kernel (Fin d → ℝ) (Fin d → ℝ))
    [∀ lane, IsMarkovKernel (K_lane w_warmup lane)]
    (hinv : ∀ lane : Fin 4, π.bind (K_lane w_warmup lane) = π) (n : ℕ) :
    (Measure.pi (fun _ : Fin 4 => π)).bind
      (iterKernel (lockstepProductKernel (K_lane w_warmup)) n) =
      Measure.pi (fun _ : Fin 4 => π) := by
  sorry

/-! ### 4.2 5-Stage Palindromic `MN2` Isokinetic MAMS Rollout (`D-K-D-K-D`) -/

def mamsMn2Step {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  mamsDrift (lam * ε)
    (mamsForceKick F (ε / 2)
      (mamsDrift ((1 - 2 * lam) * ε)
        (mamsForceKick F (ε / 2)
          (mamsDrift (lam * ε) s))))

def mamsMn2StepLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  let s1 := mamsDrift (lam * ε) s
  let s2 := mamsForceKick F (ε / 2) s1
  let s3 := mamsDrift ((1 - 2 * lam) * ε) s2
  mamsForceKickLogJac F (ε / 2) s1 + mamsForceKickLogJac F (ε / 2) s3

def mamsMn2StepDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsMn2Step F ε lam s).1 - U s.1) - mamsMn2StepLogJac F ε lam s

def mamsMn2Rollout {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, s => s
  | L + 1, s => mamsMn2Step F ε lam (mamsMn2Rollout F ε lam L s)

def mamsMn2RolloutLogJac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, s =>
    mamsMn2RolloutLogJac F ε lam L s +
      mamsMn2StepLogJac F ε lam (mamsMn2Rollout F ε lam L s)

def mamsMn2RolloutDeltaH {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (U (mamsMn2Rollout F ε lam L s).1 - U s.1) - mamsMn2RolloutLogJac F ε lam L s

theorem mamsMn2_stage_weights (ε lam : ℝ) :
    lam * ε + (1 - 2 * lam) * ε + lam * ε = ε ∧ ε / 2 + ε / 2 = ε := by
  sorry

theorem mamsMn2Step_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    vecNormSq (mamsMn2Step F ε lam s).2 = 1 := by
  sorry

theorem mamsMn2Step_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsMn2Step F ε lam (mamsFlip (mamsMn2Step F ε lam s))) = s := by
  sorry

theorem mamsMn2StepLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2StepLogJac F ε lam (mamsFlip (mamsMn2Step F ε lam s)) =
      -mamsMn2StepLogJac F ε lam s := by
  sorry

theorem mamsMn2StepDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (ε lam : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2StepDeltaH U F ε lam (mamsFlip (mamsMn2Step F ε lam s)) =
      -mamsMn2StepDeltaH U F ε lam s := by
  sorry

theorem mamsMn2Rollout_unit_norm {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 → vecNormSq (mamsMn2Rollout F ε lam L s).2 = 1 := by
  sorry

theorem mamsMn2Rollout_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsFlip (mamsMn2Rollout F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s))) = s := by
  sorry

theorem mamsMn2Rollout_lambdaC_reversible {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ)
    (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsFlip (mamsMn2Rollout F ε omelyanLambdaC L
      (mamsFlip (mamsMn2Rollout F ε omelyanLambdaC L s))) = s := by
  sorry

theorem mamsMn2RolloutLogJac_rev {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) :
    ∀ (L : ℕ) (s : (Fin d → ℝ) × (Fin d → ℝ)),
      vecNormSq s.2 = 1 →
      mamsMn2RolloutLogJac F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s)) =
        -mamsMn2RolloutLogJac F ε lam L s := by
  sorry

theorem mamsMn2RolloutDeltaH_rev {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    mamsMn2RolloutDeltaH U F ε lam L (mamsFlip (mamsMn2Rollout F ε lam L s)) =
      -mamsMn2RolloutDeltaH U F ε lam L s := by
  sorry

theorem mamsMn2Rollout_mh_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsMn2Rollout F ε lam L s
    let dH := mamsMn2RolloutDeltaH U F ε lam L s
    let dHrev := mamsMn2RolloutDeltaH U F ε lam L (mamsFlip s')
    let logJ := mamsMn2RolloutLogJac F ε lam L s
    Real.exp (-U s.1) * min 1 (Real.exp (-dH)) =
      Real.exp (-U s'.1) * Real.exp logJ * min 1 (Real.exp (-dHrev)) := by
  sorry

theorem mamsMn2Rollout_symGuard_detailed_balance {d : ℕ} (U : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε lam B : ℝ) (L : ℕ)
    (s : (Fin d → ℝ) × (Fin d → ℝ)) (hu : vecNormSq s.2 = 1) :
    let s' := mamsMn2Rollout F ε lam L s
    let dH := mamsMn2RolloutDeltaH U F ε lam L s
    let dHrev := mamsMn2RolloutDeltaH U F ε lam L (mamsFlip s')
    let logJ := mamsMn2RolloutLogJac F ε lam L s
    Real.exp (-U s.1) * symGuardAccept B dH =
      Real.exp (-U s'.1) * Real.exp logJ * symGuardAccept B dHrev := by
  sorry

/-! ### 4.3 Margossian et al. (2024) Nested-`Rhat` Superchain Variance Decomposition -/

def subchainMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) (k : Fin K) (m : Fin M) : ℝ :=
  (∑ n : Fin N, x k m n) / (N : ℝ)

def superchainMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) (k : Fin K) : ℝ :=
  (∑ m : Fin M, subchainMean x k m) / (M : ℝ)

def grandMean {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (∑ k : Fin K, superchainMean x k) / (K : ℝ)

def totalSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - grandMean x) ^ 2

def betweenSuperSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, (superchainMean x k - grandMean x) ^ 2

def withinSuperSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - superchainMean x k) ^ 2

def withinSuperBetweenSubSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2

def withinSubSS {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2

def nestedBSuper {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  betweenSuperSS x / ((K : ℝ) - 1)

def nestedWSuper {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (∑ k : Fin K,
    ((∑ m : Fin M, (∑ n : Fin N, (x k m n - subchainMean x k m) ^ 2) / ((N : ℝ) - 1)) / (M : ℝ) +
      if 2 ≤ M then
        (∑ m : Fin M, (subchainMean x k m - superchainMean x k) ^ 2) / ((M : ℝ) - 1)
      else 0)) / (K : ℝ)

def nestedRhatSq {K M N : ℕ} (x : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  (nestedWSuper x + nestedBSuper x) / nestedWSuper x

theorem withinSuperSS_decomp {K M N : ℕ} (hN : 1 ≤ N) (x : Fin K → Fin M → Fin N → ℝ) :
    withinSuperSS x = (N : ℝ) * withinSuperBetweenSubSS x + withinSubSS x := by
  sorry

theorem nestedAnova_ss_decomp {K M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    totalSS x = ((M : ℝ) * (N : ℝ)) * betweenSuperSS x + withinSuperSS x := by
  sorry

theorem nestedAnova_three_level_ss_decomp {K M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    totalSS x =
      ((M : ℝ) * (N : ℝ)) * betweenSuperSS x +
        (N : ℝ) * withinSuperBetweenSubSS x +
        withinSubSS x := by
  sorry

theorem nestedBSuper_nonneg {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ) :
    0 ≤ nestedBSuper x := by
  sorry

theorem nestedWSuper_nonneg {K M N : ℕ} (hN : 2 ≤ N)
    (x : Fin K → Fin M → Fin N → ℝ) :
    0 ≤ nestedWSuper x := by
  sorry

theorem nestedRhatSq_ge_one {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ)
    (hW : 0 < nestedWSuper x) :
    1 ≤ nestedRhatSq x := by
  sorry

theorem nestedRhatSq_eq_one_iff {K M N : ℕ} (hK : 2 ≤ K) (x : Fin K → Fin M → Fin N → ℝ)
    (hW : 0 < nestedWSuper x) :
    nestedRhatSq x = 1 ↔ ∀ k₁ k₂ : Fin K, superchainMean x k₁ = superchainMean x k₂ := by
  sorry

theorem nestedRhatSq_gt_one_of_disagree {K M N : ℕ} (hK : 2 ≤ K)
    (x : Fin K → Fin M → Fin N → ℝ) (hW : 0 < nestedWSuper x)
    (hDis : ∃ k₁ k₂ : Fin K, superchainMean x k₁ ≠ superchainMean x k₂) :
    1 < nestedRhatSq x := by
  sorry

end NumenomicsPPL

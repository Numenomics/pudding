import Cascade.Kernels.WeightedWalnutsTree
import Cascade.Kernels.VerletReversibility
import Cascade.Transforms.Normalization

/-!
# Skipping Randomized WALNUTS & Variable-Depth Stopped Doubling Tree

Closes the exact mathematical gap between `Cascade.Kernels.PartialWalnuts` (which terminates on
any non-finite trial and assigns zero mass to finer levels) and the shipped randomized WALNUTS
micro-stepping + variable-depth stopped doubling tree in `numenomics`
(`crates/numenomics-algo/src/nuts.rs:5960-6455` at `numenomics@0ea0b12`):

1. **Skipping 1-Step PMF, Coarse-Only Log Ratio & Macro-Step Balance (Section 1):**
   - When a coarse trial `t j x = none` fails (outside finite domain / non-finite density or
     gradient), randomized WALNUTS skips level `j` (`acc = 0`, `cont = 1`) and continues to finer
     levels `j + 1 .. K`, assigning remaining stick mass only if the finest fallback level `K`
     fails (`skipMass_split`).
   - Exact ratio (`skipMass_ratio`) and log-ratio (`skipMass_log_ratio`) depend only on coarser
     levels `j < k`, with failed coarse trials contributing `cont = 1` (`log 1 = 0`).
   - Exact 1-step flux balance, detailed balance, and target Boltzmann invariance (`flux_balance`,
     `detailed_balance`, `invariant`).
2. **Partial-Domain Micro-Step Trials, Measurability & Asymmetric-Finiteness Witness (Section 2):**
   - `trials_inverse` discharges `Law.inverse` from leapfrog reversibility on a flip-symmetric
     finite domain `G`; `endpoint_mp` discharges `Law.mp`; `measurable_skipMass_trials` discharges
     `Law.meas`.
   - `asymmetric_finiteness_witness`: concrete 1D harmonic oscillator `U(q) = q²/2`, `q > -2`,
     `h = 2`, `K = 1`, `δ = 1/4` where level `0` fails forward (`tw 0 z = none`) and succeeds
     backward (`tw 0 z' = some _`), proving exact skipping balance while
     `PartialWalnuts.mass 1 (1/4) tw 1 z = 0`.
3. **Nonnegative-Weight Doubling, Label-Involution Mixture & Abstract `Stopped` Tree (Section 3):**
   - `doubling_balance_nonneg`, `doubling_stochastic_nonneg`, `mixture_balance`, and the abstract
     terminal-tree framework `Stopped` (`Stopped.detailed_balance`, `Stopped.invariant`,
     `Stopped.invariant_restrict`).
4. **Shipped Variable-Depth Stopped Doubling Tree Growth Law (`Growth`, Section 4):**
   - Instantiates `Stopped` with `gen d ℓ z i = 2^(-d) · path(ℓ, z, i) · reach(O) · stop(O)` where
     `reach(O)` and `stop(O)` depend purely on the ordered orbit `O` (top-level selection at
     `nuts.rs:6410`, subtree/top-level U-turn checks at `nuts.rs:6279, 6420-6428`).
   - Discharges all 5 end-to-end growth-law obligations:
     1. `Growth.gen_total` (exact depth-telescoping induction on `D`),
     2. `Growth.reach_root_invariant` and `Growth.stopProb_root_invariant`,
     3. `Growth.toStopped_q_measurable` (full measurability of `skipMass`, `gen`, and `Stopped.q`),
     4. `Growth.orbitLogPath_eq_log_path_ratio` and `Growth.exp_logWeight_eq_wt_ratio` (exact match
        with `nuts.rs:6066-6088, 6140-6145`),
     5. Concrete `ℝ^n × ℝ^n` total-leapfrog instantiation (Section 5), including
        `leapfrog_edge_trials` and `leapfrog_exp_logWeight_eq_wt_ratio`.
5. **Concrete Total-Leapfrog End-to-End Instantiation on `ℝ^n × ℝ^n` (Section 5):**
   - Constructs the total volume-preserving, momentum-reversible leapfrog (`grad = 0` outside the
     finite position domain `D_pos`), yielding genuine concrete instances of both `Law` (1-step)
     and `Stopped` (variable-depth doubling tree with shipped `orbitEnergyGuard` and
     `mergedNoUTurn`), where any depth `d ≥ 1` orbit touching outside the flip-symmetric finite
     domain `D_fin` has `gen = 0`.
   - Headline restricted-support target invariance theorems (matching the shipped target supported
     on `D_fin` / `D_pos`): `leapfrog_stopped_invariant_restrict`,
     `leapfrog_stopped_marginal_invariant_restrict`, and
     `leapfrog_stopped_stdGauss_marginal_invariant_restrict` (alongside the unrestricted
     `leapfrog_stopped_detailed_balance`, `leapfrog_stopped_invariant`,
     `leapfrog_stopped_marginal_invariant`, and `leapfrog_stopped_stdGauss_marginal_invariant`),
     plus concrete non-vacuity witnesses `leapfrog_stopped_asymmetric_finiteness_witness` and
     `leapfrog_stopped_early_stop_witness` (`D = 2`, `0 < stopProb < 1`).

## Scope & Trusted Computing Base Note

This module formalizes exact real (`ℝ`) arithmetic, deterministic density/gradient evaluation on a
measurable finite domain, a finite starting state, and fixed post-warmup tuning parameters (`h`,
`δ`, `K`, `D`, `maxDeltaH`, inverse mass `im`). Specifically:
- **Randomized mode only (`walnuts_randomized = true`):** the deterministic `ReversibilityRejected`
  branch is not covered.
- **Leapfrog integrator only:** the concrete Section 5 instantiation covers position-only velocity
  Verlet / leapfrog micro-stepping (not `OmelyanMn2`).
- **Diagonal inverse mass only in the concrete instance:** Section 5 uses a diagonal inverse mass
  vector `im : Fin n → ℝ` (low-rank, block, and dense mass matrices are not covered by the concrete
  instance, though the abstract Section 4 `Growth` theorems are metric-agnostic). Matching Rust's
  domain semantics requires `D_fin` to be flip-symmetric and lie over `D_pos`
  (`∀ z ∈ D_fin, z.1 ∈ D_pos`), as made explicit in the `*_restrict` headline theorems. The
  Gaussian normalizer hypothesis `hprob` is explicitly discharged for `im = fun _ => 1`
  (`stdGaussMeasure n`) and is satisfiable for any strictly positive diagonal `im_i > 0`.
- **Outside the theorem boundary:** IEEE-754 `f64` floating-point rounding, finite-bit PRNG
  (`Substream`) discretization, and Rust-to-Lean source refinement remain outside the proof kernel.
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators

namespace Cascade.SkippingWalnuts

open Kernels.AdaptiveWalnutsV06 RandomizedWalnuts LabelledMH PartialWalnuts

/-! ## Section 1: Skipping 1-Step PMF, Log-Ratio & Detailed Balance -/

section CoreSkipping

variable {X : Type*} {K : ℕ}

/-- Skipping acceptance probability at level `j`: `pAcc δ (errors t x j)` if trial `j` succeeds,
else `0` (so failed trials are skipped rather than consuming the stick). -/
def acc (δ : ℝ) (t : Trials X) (x : X) (j : ℕ) : ℝ :=
  if (t j x).isSome then pAcc δ (errors t x j) else 0

/-- Skipping continuation probability at level `j`: `pCont δ (errors t x j)` if trial `j` succeeds,
else `1` (failed trials contribute multiplicative factor `1`, i.e. `log 1 = 0`). -/
def cont (δ : ℝ) (t : Trials X) (x : X) (j : ℕ) : ℝ :=
  if (t j x).isSome then pCont δ (errors t x j) else 1

/-- Probability of selecting halving level `k ∈ {0, ..., K}` under non-finite trial skipping. -/
def skipMass (K : ℕ) (δ : ℝ) (t : Trials X) (k : ℕ) (x : X) : ℝ :=
  if (t k x).isSome then walnutsLevelProb K (acc δ t x) k else 0

/-- Residual rejection probability: positive only when the finest fallback level `K` fails. -/
def reject (K : ℕ) (δ : ℝ) (t : Trials X) (x : X) : ℝ :=
  if (t K x).isSome then 0 else ∏ j ∈ Finset.range K, cont δ t x j

variable (δ : ℝ) (t : Trials X)

theorem one_sub_acc (x : X) (j : ℕ) : 1 - acc δ t x j = cont δ t x j := by
  unfold acc cont pCont
  split <;> simp

theorem acc_mem (x : X) (j : ℕ) : 0 ≤ acc δ t x j ∧ acc δ t x j ≤ 1 := by
  unfold acc
  split
  · exact ⟨(walnutsSoftAccept_pos _ _).le, walnutsSoftAccept_le_one _ _⟩
  · norm_num

theorem cont_mem (x : X) (j : ℕ) : 0 ≤ cont δ t x j ∧ cont δ t x j ≤ 1 := by
  rw [← one_sub_acc]
  have h := acc_mem δ t x j
  exact ⟨by linarith, by linarith⟩

theorem skipMass_nonneg (K k : ℕ) (x : X) : 0 ≤ skipMass K δ t k x := by
  unfold skipMass
  split
  · exact walnutsLevelProb_nonneg _ _ (fun j _ => acc_mem δ t x j) _
  · exact le_rfl

theorem skipMass_split (K : ℕ) (x : X) :
    (∑ k : Fin (K + 1), skipMass K δ t k x) + reject K δ t x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => skipMass K δ t k x), Finset.sum_range_succ,
    ← walnutsLevelProb_sum_eq_one K (acc δ t x), Finset.sum_range_succ, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    unfold skipMass
    split
    · rfl
    · rename_i h
      simp [walnutsLevelProb, this, acc, h]
  · unfold skipMass reject
    split <;> simp [walnutsLevelProb, one_sub_acc]

theorem reject_nonneg (K : ℕ) (x : X) : 0 ≤ reject K δ t x := by
  unfold reject
  split
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ => (cont_mem δ t x j).1

theorem skipMass_sum_le_one (K : ℕ) (x : X) :
    ∑ k : Fin (K + 1), skipMass K δ t k x ≤ 1 := by
  linarith [skipMass_split δ t K x, reject_nonneg δ t K x]

/-- The shipped `log_ratio`: only coarser levels contribute, and failed trials contribute `1`. -/
theorem skipMass_ratio {k : ℕ} (hk : k ≤ K) {x y : X} {e : ℝ}
    (hf : t k x = some (y, e)) (hr : t k y = some (x, e)) (hp : 0 < skipMass K δ t k x) :
    skipMass K δ t k y / skipMass K δ t k x =
      ∏ j ∈ Finset.range k, (cont δ t y j / cont δ t x j) := by
  have hx : (t k x).isSome := by simp [hf]
  have hy : (t k y).isSome := by simp [hr]
  have hs : acc δ t y k = acc δ t x k := by simp [acc, errors, hf, hr]
  have ha : acc δ t x k ≠ 0 := by
    simp only [acc, hx, ↓reduceIte]
    exact (walnutsSoftAccept_pos _ _).ne'
  simp only [skipMass, hx, hy, ↓reduceIte] at hp ⊢
  have hc : ∀ j < k, 1 - acc δ t x j ≠ 0 := fun j hj h0 => by
    have : ∏ j ∈ Finset.range k, (1 - acc δ t x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) h0
    simp [walnutsLevelProb, this] at hp
  rw [walnutsLevelProb_coarse_ratio K k (acc δ t x) (acc δ t y) hk (fun _ => ⟨hs, ha⟩) hc]
  simp only [one_sub_acc]

theorem log_cont_of_none {x : X} {j : ℕ} (h : t j x = none) :
    Real.log (cont δ t x j) = 0 := by
  simp [cont, h]

theorem log_cont_eq_walnutsLogContinue {x : X} {j : ℕ}
    (hs : (t j x).isSome) (he : 0 < errors t x j) (hδ : 0 < δ) :
    Real.log (cont δ t x j) = walnutsLogContinue (errors t x j) δ := by
  have hc : cont δ t x j = 1 - walnutsSoftAccept (errors t x j) δ := by
    simp [cont, hs, pCont, pAcc, walnutsSoftAccept]
  rw [hc, ← exp_walnutsLogContinue he hδ, Real.log_exp]

/-- Exact logarithmic form of `skipMass_ratio`: matches `log_reverse - log_forward` in
`nuts.rs:6066-6088`, where failed coarse trials contribute `Real.log 1 = 0`. -/
theorem skipMass_log_ratio {k : ℕ} (hk : k ≤ K) {x y : X} {e : ℝ}
    (hf : t k x = some (y, e)) (hr : t k y = some (x, e))
    (hpx : 0 < skipMass K δ t k x) (hpy : 0 < skipMass K δ t k y) :
    Real.log (skipMass K δ t k y / skipMass K δ t k x) =
      ∑ j ∈ Finset.range k, (Real.log (cont δ t y j) - Real.log (cont δ t x j)) := by
  have hcx : ∀ j ∈ Finset.range k, cont δ t x j ≠ 0 := by
    intro j hj h0
    have h1 : 1 - acc δ t x j = 0 := by rw [one_sub_acc]; exact h0
    have hprod : ∏ i ∈ Finset.range k, (1 - acc δ t x i) = 0 := Finset.prod_eq_zero hj h1
    simp [skipMass, hf, walnutsLevelProb, hprod] at hpx
  have hcy : ∀ j ∈ Finset.range k, cont δ t y j ≠ 0 := by
    intro j hj h0
    have h1 : 1 - acc δ t y j = 0 := by rw [one_sub_acc]; exact h0
    have hprod : ∏ i ∈ Finset.range k, (1 - acc δ t y i) = 0 := Finset.prod_eq_zero hj h1
    simp [skipMass, hr, walnutsLevelProb, hprod] at hpy
  rw [skipMass_ratio δ t hk hf hr hpx, Real.log_prod (fun j hj => div_ne_zero (hcy j hj) (hcx j hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact Real.log_div (hcy j hj) (hcx j hj)

section OneStep

variable [MeasurableSpace X] {μ : Measure X}

/-- Axioms for a 1-step skipping randomized WALNUTS proposal kernel. -/
structure Law (μ : Measure X) (K : ℕ) (δ : ℝ) (t : Trials X) (H : X → ℝ) : Prop where
  inverse : ∀ k ≤ K, ∀ x y e, t k x = some (y, e) → t k y = some (x, e)
  err : ∀ k ≤ K, ∀ x y e, t k x = some (y, e) → e = |H y - H x|
  mp : ∀ k ≤ K, MeasurePreserving (endpoint t k) μ μ
  meas : ∀ k ≤ K, Measurable (skipMass K δ t k)
  measH : Measurable H

variable {δ t} {H : X → ℝ} (law : Law μ K δ t H)

include law in
theorem endpoint_involutive (k : ℕ) (hk : k ≤ K) : Function.Involutive (endpoint t k) := by
  intro x
  cases h : t k x with
  | none => simp [endpoint, h]
  | some z => simp [endpoint, h, law.inverse k hk x z.1 z.2 h]

def kernel : LabelledMH.Plan μ Unit (Fin (K + 1)) where
  ρ _ x := Real.exp (-H x)
  T _ _ k := endpoint t k
  q _ _ k := skipMass K δ t k
  density _ _ := (Real.exp_pos _).le
  meas _ := law.measH.neg.exp
  mp _ _ k := law.mp k (Nat.le_of_lt_succ k.isLt)
  rev _ _ k := endpoint_involutive law k (Nat.le_of_lt_succ k.isLt)
  prob _ _ k x := skipMass_nonneg δ t K k x
  measQ _ _ k := law.meas k (Nat.le_of_lt_succ k.isLt)
  bound _ x := by
    rw [Fintype.sum_unique]
    exact skipMass_sum_le_one δ t K x

theorem flux_balance (k : Fin (K + 1)) (x : X) :
    Real.exp (-H x) * (kernel law).move () () k x =
      Real.exp (-H (endpoint t k x)) * (kernel law).move () () k (endpoint t k x) := by
  have h1 := (kernel law).flux () () k x
  have h2 := (kernel law).flux () () k (endpoint t k x)
  have hi := endpoint_involutive law k (Nat.le_of_lt_succ k.isLt) x
  simp only [kernel] at h1 h2 ⊢
  rw [h1, h2, hi, min_comm]

theorem detailed_balance (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (f x * (kernel law).step (fun _ => g) () x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (g x * (kernel law).step (fun _ => f) () x) ∂μ := by
  simpa [expect, kernel] using (kernel law).detailed_balance
    (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)

theorem invariant (g : X → ℝ≥0∞) (hg : Measurable g) :
    let π := μ.withDensity fun x => ENNReal.ofReal (Real.exp (-H x))
    (∫⁻ x, (kernel law).step (fun _ => g) () x ∂π) = ∫⁻ x, g x ∂π := by
  intro π
  have hd : Measurable (fun x => ENNReal.ofReal (Real.exp (-H x))) :=
    law.measH.neg.exp.ennreal_ofReal
  unfold π
  rw [lintegral_withDensity_eq_lintegral_mul _ hd
      ((kernel law).step_meas (g := fun _ => g) (fun _ => hg) ()),
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  simpa [expect, kernel] using (kernel law).invariant (fun _ => g) (fun _ => hg)

end OneStep

end CoreSkipping

/-! ## Section 2: Partial-Domain Micro-Step Trials, Measurability & Asymmetric-Finiteness Witness -/

section MicroTrials

variable {X : Type*}

/-- `n` micro-steps; every visited state must lie in the finite domain `G`. -/
def run (G : X → Prop) [DecidablePred G] (φ : X → X) : ℕ → X → Option X
  | 0, x => if G x then some x else none
  | n + 1, x => if G x then run G φ n (φ x) else none

/-- Partial-domain dyadic micro-stepping trials returning momentum-flipped endpoint and
absolute Hamiltonian error. -/
def trials (G : X → Prop) [DecidablePred G] (flip : X → X) (φ : ℕ → X → X) (H : X → ℝ) :
    Trials X := fun k x => (run G (φ k) (2 ^ k) x).map fun y => (flip y, |H y - H x|)

theorem run_eq_some (G : X → Prop) [DecidablePred G] (φ : X → X) (n : ℕ) (x y : X) :
    run G φ n x = some y ↔ φ^[n] x = y ∧ ∀ i ≤ n, G (φ^[i] x) := by
  induction n generalizing x with
  | zero => by_cases h : G x <;> simp [run, h]
  | succ n ih =>
    by_cases h : G x
    · simp only [run, h, ↓reduceIte, ih, Function.iterate_succ_apply]
      refine and_congr_right fun _ => ⟨fun a i hi => ?_, fun a i hi => a (i + 1) (by omega)⟩
      cases i with
      | zero => exact h
      | succ i => exact a i (by omega)
    · simp only [run, h, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun a => h (a.2 0 (by omega))

theorem run_isSome_iff (G : X → Prop) [DecidablePred G] (φ : X → X) (n : ℕ) (x : X) :
    (run G φ n x).isSome ↔ ∀ i ≤ n, G (φ^[i] x) := by
  constructor
  · intro h
    rw [Option.isSome_iff_exists] at h
    obtain ⟨y, hy⟩ := h
    exact ((run_eq_some G φ n x y).mp hy).2
  · intro h
    have hy : run G φ n x = some (φ^[n] x) := (run_eq_some G φ n x (φ^[n] x)).mpr ⟨rfl, h⟩
    simp [hy]

/-- Same-level success is symmetric: discharges `Law.inverse` from leapfrog reversibility. -/
theorem trials_inverse (G : X → Prop) [DecidablePred G] (flip : X → X) (φ : ℕ → X → X) (H : X → ℝ)
    (hff : ∀ x, flip (flip x) = x) (hG : ∀ x, G (flip x) ↔ G x) (hH : ∀ x, H (flip x) = H x)
    (hrev : ∀ k x, φ k (flip (φ k x)) = flip x) (k : ℕ) (x y : X) (e : ℝ)
    (h : trials G flip φ H k x = some (y, e)) : trials G flip φ H k y = some (x, e) := by
  simp only [trials, Option.map_eq_some_iff, Prod.mk.injEq, run_eq_some] at h ⊢
  obtain ⟨z, ⟨rfl, hs⟩, rfl, rfl⟩ := h
  have key : ∀ i ≤ 2 ^ k, (φ k)^[i] (flip ((φ k)^[2 ^ k] x)) = flip ((φ k)^[2 ^ k - i] x) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        show 2 ^ k - i = (2 ^ k - (i + 1)) + 1 by omega, Function.iterate_succ_apply', hrev]
  refine ⟨flip x, ⟨by simpa using key _ le_rfl, fun i hi => ?_⟩, hff x, ?_⟩
  · rw [key i hi, hG]
    exact hs _ (by omega)
  · rw [hH, hH, abs_sub_comm]

/-- Extension by the identity off a symmetric success set. -/
theorem endpoint_mp [MeasurableSpace X] {μ : Measure X} (t : Trials X) (k : ℕ) (F : X → X)
    (hF : MeasurePreserving F μ μ) (S : Set X) (hS : MeasurableSet S)
    (hsome : ∀ x ∈ S, endpoint t k x = F x) (hnone : ∀ x ∉ S, endpoint t k x = x)
    (hinv : ∀ x, F x ∈ S ↔ x ∈ S) : MeasurePreserving (endpoint t k) μ μ := by
  classical
  have he : endpoint t k = S.piecewise F id := by
    ext x
    by_cases h : x ∈ S <;> simp [h, hsome, hnone]
  rw [he]
  refine ⟨hF.measurable.piecewise hS measurable_id, ?_⟩
  ext s hs
  rw [Measure.map_apply (hF.measurable.piecewise hS measurable_id) hs]
  have h1 : (S.piecewise F id) ⁻¹' s = F ⁻¹' (s ∩ S) ∪ (s \ S) := by
    ext x
    by_cases h : x ∈ S <;> simp [h, hinv]
  have hd : Disjoint (F ⁻¹' (s ∩ S)) (s \ S) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h⟩ ⟨_, h'⟩
    exact h' ((hinv x).mp h)
  rw [h1, measure_union hd (hs.diff hS), hF.measure_preimage (hs.inter hS).nullMeasurableSet,
    measure_inter_add_sdiff s hS]

/-- General measurability of `skipMass` from measurability of trial success sets and errors. -/
theorem measurable_skipMass [MeasurableSpace X] (K : ℕ) (δ : ℝ) (t : Trials X)
    (hdom : ∀ j ≤ K, MeasurableSet {x : X | (t j x).isSome})
    (herr : ∀ j ≤ K, Measurable fun x : X => errors t x j)
    {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ t k) := by
  have hacc : ∀ j ≤ K, Measurable fun x : X => acc δ t x j := by
    intro j hj
    have heq : (fun x : X => acc δ t x j) =
        Set.piecewise {x : X | (t j x).isSome}
          (fun x => pAcc δ (errors t x j)) (fun _ => 0) := by
      ext x
      simp [acc, Set.piecewise]
    rw [heq]
    have hp : Measurable fun x : X => pAcc δ (errors t x j) := by
      unfold pAcc
      exact measurable_const.div
        (measurable_const.add (((herr j hj).div_const δ).pow_const 6))
    exact hp.piecewise (hdom j hj) measurable_const
  have hprob : Measurable fun x : X => walnutsLevelProb K (acc δ t x) k := by
    unfold walnutsLevelProb
    have hfront : Measurable fun x : X =>
        (if k < K then acc δ t x k else if k = K then 1 else 0) := by
      split_ifs
      · exact hacc k hk
      · exact measurable_const
      · exact measurable_const
    have hprod : Measurable fun x : X => ∏ j ∈ Finset.range k, (1 - acc δ t x j) := by
      refine Finset.measurable_prod (Finset.range k) fun j hj => ?_
      exact measurable_const.sub (hacc j (le_trans (Finset.mem_range.mp hj).le hk))
    exact hfront.mul hprod
  have hskip : skipMass K δ t k =
      Set.piecewise {x : X | (t k x).isSome}
        (fun x => walnutsLevelProb K (acc δ t x) k) (fun _ => 0) := by
    ext x
    simp [skipMass, Set.piecewise]
  rw [hskip]
  exact hprob.piecewise (hdom k hk) measurable_const

theorem measurableSet_trials_isSome [MeasurableSpace X]
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k)) (H : X → ℝ) (k : ℕ) :
    MeasurableSet {x : X | (trials G flip φ H k x).isSome} := by
  have heq : {x : X | (trials G flip φ H k x).isSome} =
      ⋂ i : Fin (2 ^ k + 1), ((φ k)^[i.1]) ⁻¹' {x : X | G x} := by
    ext x
    simp only [Set.mem_ofPred_eq, trials, Option.isSome_map, run_isSome_iff,
      Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i; exact h i.1 (by omega)
    · intro h i hi; exact h ⟨i, by omega⟩
  rw [heq]
  exact MeasurableSet.iInter fun i => hG.preimage ((hφ k).iterate i.1)

theorem measurable_trials_errors [MeasurableSpace X]
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k))
    (H : X → ℝ) (hH : Measurable H) (k : ℕ) :
    Measurable fun x : X => errors (trials G flip φ H) x k := by
  have hS : MeasurableSet {x : X | (trials G flip φ H k x).isSome} :=
    measurableSet_trials_isSome G hG flip φ hφ H k
  have heq : (fun x : X => errors (trials G flip φ H) x k) =
      Set.piecewise {x : X | (trials G flip φ H k x).isSome}
        (fun x => |H ((φ k)^[2 ^ k] x) - H x|) (fun _ => 0) := by
    ext x
    by_cases hs : (trials G flip φ H k x).isSome
    · simp only [Set.piecewise, Set.mem_ofPred_eq, hs, ↓reduceIte]
      have hrun : (run G (φ k) (2 ^ k) x).isSome := by simpa [trials] using hs
      have hval : run G (φ k) (2 ^ k) x = some ((φ k)^[2 ^ k] x) :=
        (run_eq_some G (φ k) (2 ^ k) x _).mpr ⟨rfl, (run_isSome_iff G (φ k) (2 ^ k) x).mp hrun⟩
      simp [errors, trials, hval]
    · have hnone : trials G flip φ H k x = none := Option.not_isSome_iff_eq_none.mp hs
      simp [Set.piecewise, errors, hnone]
  rw [heq]
  exact (continuous_abs.measurable.comp ((hH.comp ((hφ k).iterate (2 ^ k))).sub hH)).piecewise
    hS measurable_const

/-- Measurability of `skipMass` discharged directly from measurable `G`, `φ`, and `H`. -/
theorem measurable_skipMass_trials [MeasurableSpace X] (K : ℕ) (δ : ℝ)
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k))
    (H : X → ℝ) (hH : Measurable H) {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ (trials G flip φ H) k) :=
  measurable_skipMass K δ (trials G flip φ H)
    (fun j _ => measurableSet_trials_isSome G hG flip φ hφ H j)
    (fun j _ => measurable_trials_errors G hG flip φ hφ H hH j) hk

/-! ### Concrete leapfrog witness: `U(q) = q²/2` on `q > -2`, `h = 2`, `K = 1`, `δ = 1/4` -/

def lf (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let p := z.2 - h / 2 * z.1
  let q := z.1 + h * p
  (q, p - h / 2 * q)

def flipP (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)
def ham (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + z.2 ^ 2) / 2
def dom (z : ℝ × ℝ) : Prop := -2 < z.1

instance : DecidablePred dom := fun _ => Classical.propDecidable _

def tw : Trials (ℝ × ℝ) := trials dom flipP (fun k => lf (2 / 2 ^ k)) ham

theorem asymmetric_finiteness_witness :
    let z : ℝ × ℝ := (1, -1)
    let z' : ℝ × ℝ := (-3 / 2, 1 / 4)
    tw 0 z = none ∧ tw 1 z = some (z', 5 / 32) ∧
    tw 0 z' = some ((2, 1 / 4), 7 / 8) ∧ tw 1 z' = some (z, 5 / 32) ∧
    skipMass 1 (1 / 4) tw 1 z = 1 ∧ skipMass 1 (1 / 4) tw 1 z' = 117649 / 117713 ∧
    mass 1 (1 / 4) tw 1 z = 0 := by
  intro z z'
  have h0 : tw 0 z = none := by
    simp [tw, trials, run, dom, lf, z]
    norm_num
  have h1 : tw 1 z = some (z', 5 / 32) := by
    norm_num [tw, trials, run, dom, lf, z, z', flipP, ham, abs_of_pos]
  have h2 : tw 0 z' = some ((2, 1 / 4), 7 / 8) := by
    norm_num [tw, trials, run, dom, lf, z', flipP, ham, abs_of_pos]
  have h3 : tw 1 z' = some (z, 5 / 32) := by
    norm_num [tw, trials, run, dom, lf, z, z', flipP, ham, abs_of_neg]
  refine ⟨h0, h1, h2, h3, ?_, ?_, failure_cut _ _ (Nat.zero_le 1) le_rfl h0⟩
  · simp [skipMass, h1, walnutsLevelProb, acc, h0]
  · norm_num [skipMass, h3, walnutsLevelProb, acc, h2, errors, pAcc]

end MicroTrials

/-! ## Section 3: Nonnegative-Weight Doubling, Label-Involution Mixture & Abstract `Stopped` Tree -/

section AbstractStopped

variable {X : Type*}

theorem cross_balance_nonneg {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a = 0 → u = 0) (hv : b = 0 → v = 0) :
    u * (min 1 (b / a) * (v / b)) = v * (min 1 (a / b) * (u / a)) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, hu h.symm]
  rcases hb.eq_or_lt with h' | h'
  · simp [← h', hv h'.symm]
  exact cross_balance u v h h'

theorem doubling_balance_nonneg {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (w : Fin (2 ^ D) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : Fin (2 ^ D)) :
    w i * nutsDoublingKernel valid bridge D orb w i j =
      w j * nutsDoublingKernel valid bridge D orb w j i := by
  induction D with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ D ih =>
    let l := fun k : Fin (2 ^ D) => (⟨k.val, by omega⟩ : Fin (2 ^ (D + 1)))
    let r := fun k : Fin (2 ^ D) => (⟨2 ^ D + k.val, by omega⟩ : Fin (2 ^ (D + 1)))
    have nn (f : Fin (2 ^ D) → Fin (2 ^ (D + 1))) : 0 ≤ ∑ k, w (f k) :=
      Finset.sum_nonneg fun _ _ => hw _
    have z (f : Fin (2 ^ D) → Fin (2 ^ (D + 1))) (k) (h : ∑ k, w (f k) = 0) : w (f k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hw _).mp h k (Finset.mem_univ k)
    by_cases hi : i.val < 2 ^ D <;> by_cases hj : j.val < 2 ^ D <;>
      simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte]
    · have h := ih (orb ∘ l) (w ∘ l) (fun _ => hw _) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [Function.comp_def, l] at h
      split
      · rw [mul_left_comm, h, mul_left_comm]
      · exact h
    · split
      · simp only [Nat.add_sub_of_le (le_of_not_gt hj)]
        refine cross_balance_nonneg (nn l) (nn r) (z l ⟨i, hi⟩) (fun h => ?_)
        simpa [r, Nat.add_sub_of_le (le_of_not_gt hj)] using z r ⟨j.val - 2 ^ D, by omega⟩ h
      · simp
    · split
      · simp only [Nat.add_sub_of_le (le_of_not_gt hi)]
        refine cross_balance_nonneg (nn r) (nn l) (fun h => ?_) (z l ⟨j, hj⟩)
        simpa [r, Nat.add_sub_of_le (le_of_not_gt hi)] using z r ⟨i.val - 2 ^ D, by omega⟩ h
      · simp
    · have h := ih (orb ∘ r) (w ∘ r) (fun _ => hw _) ⟨i.val - 2 ^ D, by omega⟩
        ⟨j.val - 2 ^ D, by omega⟩
      simp only [Function.comp_def, r, Nat.add_sub_of_le (le_of_not_gt hi),
        Nat.add_sub_of_le (le_of_not_gt hj)] at h
      split
      · rw [mul_left_comm, h, mul_left_comm]
      · exact h

theorem doubling_stochastic_nonneg {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (w : Fin (2 ^ D) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ i j, 0 ≤ nutsDoublingKernel valid bridge D orb w i j) ∧
    ∀ i, ∑ j, nutsDoublingKernel valid bridge D orb w i j = 1 := by
  induction D with
  | zero => exact ⟨fun _ _ => by simp [nutsDoublingKernel], fun _ => by simp [nutsDoublingKernel]⟩
  | succ D ih =>
    let l := fun k : Fin (2 ^ D) => (⟨k.val, by omega⟩ : Fin (2 ^ (D + 1)))
    let r := fun k : Fin (2 ^ D) => (⟨2 ^ D + k.val, by omega⟩ : Fin (2 ^ (D + 1)))
    have nn (f : Fin (2 ^ D) → Fin (2 ^ (D + 1))) : 0 ≤ ∑ k, w (f k) :=
      Finset.sum_nonneg fun _ _ => hw _
    have hl := ih (orb ∘ l) (w ∘ l) (fun _ => hw _)
    have hr := ih (orb ∘ r) (w ∘ r) (fun _ => hw _)
    have hmin (a b : ℝ) : 0 ≤ 1 - min 1 (a / b) := sub_nonneg.mpr (min_le_left _ _)
    have split (f : Fin (2 ^ (D + 1)) → ℝ) : ∑ j, f j = ∑ j, f (l j) + ∑ j, f (r j) := by
      have e : 2 ^ D + 2 ^ D = 2 ^ (D + 1) := by ring
      rw [← Equiv.sum_comp (finCongr e), Fin.sum_univ_add]
      rfl
    have cross (a b : ℝ) (v : Fin (2 ^ D) → ℝ) (hb : ∑ k, v k = b) :
        ∑ k, min 1 (b / a) * (v k / b) = min 1 (b / a) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, hb]
      by_cases h : b = 0
      · simp [h]
      · rw [div_self h, mul_one]
    constructor
    · intro i j
      by_cases hi : i.val < 2 ^ D <;> by_cases hj : j.val < 2 ^ D <;>
        simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte] <;> split
      · exact mul_nonneg (hmin _ _) (hl.1 _ _)
      · exact hl.1 _ _
      · exact mul_nonneg (le_min zero_le_one (div_nonneg (nn r) (nn l))) (div_nonneg (hw _) (nn r))
      · exact le_rfl
      · exact mul_nonneg (le_min zero_le_one (div_nonneg (nn l) (nn r))) (div_nonneg (hw _) (nn l))
      · exact le_rfl
      · exact mul_nonneg (hmin _ _) (hr.1 _ _)
      · exact hr.1 _ _
    · intro i
      rw [split]
      have hj1 (j : Fin (2 ^ D)) : (l j).val < 2 ^ D := j.isLt
      have hj2 (j : Fin (2 ^ D)) : ¬ (r j).val < 2 ^ D := by simp [r]
      by_cases hi : i.val < 2 ^ D <;>
        simp only [nutsDoublingKernel, hi, hj1, hj2, ↓reduceDIte]
      · have h1 := hl.2 ⟨i.val, hi⟩
        simp only [Function.comp_def, l] at h1
        by_cases hc : (valid D fun k => orb ⟨k.1, by omega⟩) ∧
            (valid D fun k => orb ⟨2 ^ D + k.1, by omega⟩) ∧
            bridge D (fun k => orb ⟨k.1, by omega⟩) fun k => orb ⟨2 ^ D + k.1, by omega⟩
        · simp only [hc, and_self, ↓reduceIte, l, r, Nat.add_sub_cancel_left]
          rw [← Finset.mul_sum, h1, cross _ _ (fun k => w ⟨2 ^ D + k.1, by omega⟩) rfl]
          ring
        · simp only [hc, ↓reduceIte, l, Finset.sum_const_zero, add_zero]
          exact h1
      · have h1 := hr.2 ⟨i.val - 2 ^ D, by omega⟩
        simp only [Function.comp_def, r] at h1
        by_cases hc : (valid D fun k => orb ⟨k.1, by omega⟩) ∧
            (valid D fun k => orb ⟨2 ^ D + k.1, by omega⟩) ∧
            bridge D (fun k => orb ⟨k.1, by omega⟩) fun k => orb ⟨2 ^ D + k.1, by omega⟩
        · simp only [hc, and_self, ↓reduceIte, l, r, Nat.add_sub_cancel_left]
          rw [cross _ _ (fun k => w ⟨k.1, by omega⟩) rfl, ← Finset.mul_sum, h1]
          ring
        · simp only [hc, ↓reduceIte, r, Finset.sum_const_zero, zero_add, Nat.add_sub_cancel_left]
          exact h1

/-- Label-involution mixture detailed balance. -/
theorem mixture_balance [MeasurableSpace X] {μ : Measure X} {A : Type*} [Fintype A]
    (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (mρ : Measurable ρ)
    (σ : A → A) (hσ : Function.Involutive σ) (T : A → X → X)
    (mp : ∀ a, MeasurePreserving (T a) μ μ) (rev : ∀ a x, T (σ a) (T a x) = x)
    (q : A → X → ℝ) (mq : ∀ a, Measurable (q a))
    (bal : ∀ a x, ρ x * q a x = ρ (T a x) * q (σ a) (T a x))
    (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (ρ x) * (f x * ∑ a, ENNReal.ofReal (q a x) * g (T a x)) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (ρ x) * (g x * ∑ a, ENNReal.ofReal (q a x) * f (T a x)) ∂μ := by
  have hm (u v : X → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) (a : A) :
      Measurable fun x => ENNReal.ofReal (ρ x) * (u x * (ENNReal.ofReal (q a x) * v (T a x))) :=
    mρ.ennreal_ofReal.mul (hu.mul ((mq a).ennreal_ofReal.mul (hv.comp (mp a).measurable)))
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum _ (fun a _ => hm f g hf hg a),
    lintegral_finsetSum _ (fun a _ => hm g f hg hf a),
    ← Equiv.sum_comp (hσ.toPerm σ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := (mp a).lintegral_comp (hm f g hf hg (σ a))
  refine Eq.trans h.symm (lintegral_congr fun x => ?_)
  have hr := rev a x
  have hb : ENNReal.ofReal (ρ x) * ENNReal.ofReal (q a x) =
      ENNReal.ofReal (ρ (T a x)) * ENNReal.ofReal (q (σ a) (T a x)) := by
    rw [← ENNReal.ofReal_mul (hρ _), ← ENNReal.ofReal_mul (hρ _), bal]
  change ENNReal.ofReal (ρ (T a x)) * (f (T a x) *
    (ENNReal.ofReal (q (σ a) (T a x)) * g (T (σ a) (T a x)))) = _
  rw [hr, mul_left_comm (f _), ← mul_assoc, ← hb]
  ring

/-- Terminal trees of incremental doubling. `gen d l z i` is the probability that growth from
root `i` of the orbit anchored at `z` stops with exactly this labelled orbit. -/
structure Stopped [MeasurableSpace X] (μ : Measure X) (D : ℕ) where
  L : Fin (D + 1) → Type
  fin : ∀ d, Fintype (L d)
  H : X → ℝ
  measH : Measurable H
  point : ∀ d, L d → Root d → X ≃ᵐ X
  mp : ∀ d l i, MeasurePreserving (point d l i) μ μ
  gen : ∀ d, L d → X → Root d → ℝ
  gen_nonneg : ∀ d l z i, 0 ≤ gen d l z i

namespace Stopped

variable [MeasurableSpace X] {μ : Measure X} {D : ℕ} (s : Stopped μ D)

instance (d) : Fintype (s.L d) := s.fin d

abbrev Lab := Σ d : Fin (D + 1), s.L d × Root d × Root d

def wt (d) (l : s.L d) (z : X) (i : Root d) : ℝ :=
  Real.exp (-s.H (s.point d l i z)) * s.gen d l z i

/-- Validity is already encoded in `gen`, so every retained merge may be crossed. -/
def sel (d) (l : s.L d) (z : X) : Root d → Root d → ℝ :=
  nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) d (fun i => s.point d l i z) (s.wt d l z)

def T (a : s.Lab) (x : X) : X :=
  s.point a.1 a.2.1 a.2.2.2 ((s.point a.1 a.2.1 a.2.2.1).symm x)

def q (a : s.Lab) (x : X) : ℝ :=
  let z := (s.point a.1 a.2.1 a.2.2.1).symm x
  s.gen a.1 a.2.1 z a.2.2.1 * s.sel a.1 a.2.1 z a.2.2.1 a.2.2.2

def step (g : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal (s.q a x) * g (s.T a x)

theorem wt_nonneg (d l z i) : 0 ≤ s.wt d l z i :=
  mul_nonneg (Real.exp_pos _).le (s.gen_nonneg _ _ _ _)

theorem q_nonneg (a x) : 0 ≤ s.q a x :=
  mul_nonneg (s.gen_nonneg _ _ _ _)
    ((doubling_stochastic_nonneg _ _ _ _ _ (s.wt_nonneg _ _ _)).1 _ _)

theorem q_sum (x : X) : ∑ a, s.q a x =
    ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [q, ← Finset.mul_sum, sel]
  rw [(doubling_stochastic_nonneg _ _ _ _ _ (s.wt_nonneg _ _ _)).2, mul_one]

theorem step_meas (mq : ∀ a, Measurable (s.q a)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (s.step g) := by
  refine Finset.measurable_sum Finset.univ fun a _ => ?_
  have hT : Measurable (s.T a) :=
    (s.point a.1 a.2.1 a.2.2.2).measurable.comp (s.point a.1 a.2.1 a.2.2.1).symm.measurable
  exact (mq a).ennreal_ofReal.mul (hg.comp hT)

theorem detailed_balance (mq : ∀ a, Measurable (s.q a)) (f g : X → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * (f x * s.step g x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * (g x * s.step f x) ∂μ := by
  refine mixture_balance (fun x => Real.exp (-s.H x)) (fun _ => (Real.exp_pos _).le)
    s.measH.neg.exp (fun a : s.Lab => ⟨a.1, a.2.1, a.2.2.2, a.2.2.1⟩) (fun _ => rfl) s.T
    (fun a => (s.mp _ _ _).comp (MeasurePreserving.symm _ (s.mp _ _ _)))
    (fun a x => by simp [T]) s.q mq ?_ f g hf hg
  intro a x
  have h := doubling_balance_nonneg (fun _ _ => True) (fun _ _ _ => True) a.1
    (fun i => s.point a.1 a.2.1 i ((s.point a.1 a.2.1 a.2.2.1).symm x))
    (s.wt a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm x)) (s.wt_nonneg _ _ _) a.2.2.1 a.2.2.2
  simp only [q, T, sel, MeasurableEquiv.symm_apply_apply, ← mul_assoc]
  simpa only [wt, MeasurableEquiv.apply_symm_apply] using h

theorem invariant (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * s.step g x ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * g x ∂μ := by
  have h1 (x : X) : s.step (fun _ => 1) x = 1 := by
    simp only [step, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => s.q_nonneg a x, s.q_sum, total, ENNReal.ofReal_one]
  simpa only [one_mul, h1, mul_one] using
    s.detailed_balance mq (fun _ => 1) g measurable_const hg

theorem invariant_withDensity (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1) :
    IsInvariantOp (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-s.H x))) s.step := by
  intro g hg
  have hd : Measurable (fun x => ENNReal.ofReal (Real.exp (-s.H x))) :=
    s.measH.neg.exp.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (s.step_meas mq hg),
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  exact s.invariant mq total g hg

theorem step_congr_of_pos (S : Set X)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S))
    (g : X → ℝ≥0∞) (x : X) (hx : x ∈ S) : s.step (S.indicator g) x = s.step g x := by
  classical
  unfold Stopped.step
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hq : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm x) a.2.2.1 = 0
  · simp [Stopped.q, hq]
  · have h : s.T a x ∈ S := (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hq).mp (by simpa using hx)
    rw [Set.indicator_of_mem h]

theorem step_indicator_outside (S : Set X)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S))
    (g : X → ℝ≥0∞) (x : X) (hx : x ∉ S) : s.step (S.indicator g) x = 0 := by
  classical
  unfold Stopped.step
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hq : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm x) a.2.2.1 = 0
  · simp [Stopped.q, hq]
  · have h : s.T a x ∉ S := (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hq).not.mp (by simpa using hx)
    rw [Set.indicator_of_notMem h, mul_zero]

/-- Restricted-support target invariance: whenever positive-mass orbits never cross the boundary
of a measurable set `S`, the stopped tree leaves `(μ.withDensity (exp (-H))).restrict S` invariant. -/
theorem invariant_restrict (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1)
    (S : Set X) (hSm : MeasurableSet S)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S)) :
    IsInvariantOp ((μ.withDensity fun x => ENNReal.ofReal (Real.exp (-s.H x))).restrict S) s.step := by
  intro g hg
  have h := s.invariant_withDensity mq total (S.indicator g) (hg.indicator hSm)
  rw [lintegral_indicator hSm] at h
  rw [← h, ← lintegral_indicator hSm]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, s.step_congr_of_pos S hS g x hx]
  · rw [Set.indicator_of_notMem hx, s.step_indicator_outside S hS g x hx]

end Stopped

end AbstractStopped

/-! ## Section 4: Shipped Variable-Depth Stopped Doubling Tree Growth Law (`Growth`) -/

section GrowthLaw

/-- Local copy of interval-splitting helpers (so existing `RandomizedWalnuts.lean` is untouched). -/
theorem intervalRootedProb_split_right (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hib : i ≤ b) :
    intervalRootedProb fwd rev a c i =
      intervalRootedProb fwd rev a b i * (∏ t ∈ Finset.Ico b c, fwd t) := by
  unfold intervalRootedProb
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have hbt : b ≤ t := (Finset.mem_Ico.mp ht).1
  have hnot : ¬ (t < i) := by omega
  simp [hnot]

theorem intervalRootedProb_split_left (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hbi : b ≤ i) :
    intervalRootedProb fwd rev a c i =
      (∏ t ∈ Finset.Ico a b, rev t) * intervalRootedProb fwd rev b c i := by
  unfold intervalRootedProb
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have htb : t < b := (Finset.mem_Ico.mp ht).2
  have hlt : t < i := lt_of_lt_of_le htb hbi
  simp [hlt]

/-- Measurability of `nutsDoublingKernel` when validity and bridge checks are `True` (because all
stopping/validity predicates are already folded into `gen`). -/
theorem measurable_nutsDoublingKernel_true {X A : Type*} [MeasurableSpace X]
    (D : ℕ) (orb : X → Root D → A) (w : X → Root D → ℝ)
    (hw : ∀ k : Root D, Measurable fun z => w z k) (i j : Root D) :
    Measurable fun z =>
      nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) D (orb z) (w z) i j := by
  induction D with
  | zero =>
    simp [nutsDoublingKernel]
  | succ D ih =>
    let wL : X → Root D → ℝ := fun z k => w z ⟨k.1, by omega⟩
    let wR : X → Root D → ℝ := fun z k => w z ⟨2 ^ D + k.1, by omega⟩
    let orbL : X → Root D → A := fun z k => orb z ⟨k.1, by omega⟩
    let orbR : X → Root D → A := fun z k => orb z ⟨2 ^ D + k.1, by omega⟩
    have hwL : ∀ k, Measurable fun z => wL z k := fun k => hw ⟨k.1, by omega⟩
    have hwR : ∀ k, Measurable fun z => wR z k := fun k => hw ⟨2 ^ D + k.1, by omega⟩
    have hsumL : Measurable fun z => ∑ k : Root D, wL z k :=
      Finset.measurable_sum Finset.univ fun k _ => hwL k
    have hsumR : Measurable fun z => ∑ k : Root D, wR z k :=
      Finset.measurable_sum Finset.univ fun k _ => hwR k
    by_cases hi : i.1 < 2 ^ D <;> by_cases hj : j.1 < 2 ^ D
    · simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte, and_self, ↓reduceIte]
      exact (measurable_const.sub (measurable_const.min (hsumR.div hsumL))).mul
        (ih orbL wL hwL ⟨i.1, hi⟩ ⟨j.1, hj⟩)
    · simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte, and_self, ↓reduceIte]
      exact (measurable_const.min (hsumR.div hsumL)).mul
        ((hwR ⟨j.1 - 2 ^ D, by omega⟩).div hsumR)
    · simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte, and_self, ↓reduceIte]
      exact (measurable_const.min (hsumL.div hsumR)).mul
        ((hwL ⟨j.1, hj⟩).div hsumL)
    · simp only [nutsDoublingKernel, hi, hj, ↓reduceDIte, and_self, ↓reduceIte]
      exact (measurable_const.sub (measurable_const.min (hsumL.div hsumR))).mul
        (ih orbR wR hwR ⟨i.1 - 2 ^ D, by omega⟩ ⟨j.1 - 2 ^ D, by omega⟩)

/-- Halving-level labels on the `2^d - 1` edges of a depth-`d` dyadic orbit. -/
abbrev EdgeLabels (K d : ℕ) : Type := Fin (2 ^ d - 1) → Fin (K + 1)

/-- Last vertex index `2^d - 1` of a depth-`d` orbit. -/
def lastRoot (d : ℕ) : Root d :=
  ⟨2 ^ d - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩

/-- First vertex index `0` of a depth-`d` orbit. -/
def firstRoot (d : ℕ) : Root d :=
  ⟨0, by positivity⟩

/-- Embedding of the left half `Root d` into `Root (d + 1)`. -/
def leftIdx (d : ℕ) (i : Root d) : Root (d + 1) :=
  ⟨i.1, by have := i.2; omega⟩

/-- Embedding of the right half `Root d` into `Root (d + 1)`. -/
def rightIdx (d : ℕ) (i : Root d) : Root (d + 1) :=
  ⟨2 ^ d + i.1, by have := i.2; omega⟩

/-- Left half of a depth-`(d + 1)` orbit. -/
def leftHalf {X : Type*} {d : ℕ} (O : Root (d + 1) → X) : Root d → X :=
  fun k => O (leftIdx d k)

/-- Right half of a depth-`(d + 1)` orbit. -/
def rightHalf {X : Type*} {d : ℕ} (O : Root (d + 1) → X) : Root d → X :=
  fun k => O (rightIdx d k)

/-- Concatenation of two depth-`d` orbits into a depth-`(d + 1)` orbit. -/
def concatOrbit {X : Type*} {d : ℕ} (OL OR : Root d → X) : Root (d + 1) → X :=
  fun k => if h : k.1 < 2 ^ d then OL ⟨k.1, h⟩ else OR ⟨k.1 - 2 ^ d, by have := k.2; omega⟩

theorem leftHalf_concatOrbit {X : Type*} {d : ℕ} (OL OR : Root d → X) :
    leftHalf (concatOrbit OL OR) = OL := by
  funext k
  simp [leftHalf, concatOrbit, leftIdx, k.2]

theorem rightHalf_concatOrbit {X : Type*} {d : ℕ} (OL OR : Root d → X) :
    rightHalf (concatOrbit OL OR) = OR := by
  funext k
  have hnot : ¬ (2 ^ d + k.1 < 2 ^ d) := by omega
  simp [rightHalf, concatOrbit, rightIdx, hnot]

theorem concatOrbit_leftHalf_rightHalf {X : Type*} {d : ℕ} (O : Root (d + 1) → X) :
    concatOrbit (leftHalf O) (rightHalf O) = O := by
  funext k
  by_cases h : k.1 < 2 ^ d
  · simp [concatOrbit, leftHalf, leftIdx, h]
  · simp only [concatOrbit, rightHalf, rightIdx, h, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

/-- Exact splitting equivalence between depth-`(d + 1)` edge labels and
`(left edges, bridge level, right edges)`. -/
def splitLabels (K d : ℕ) : EdgeLabels K (d + 1) ≃ EdgeLabels K d × Fin (K + 1) × EdgeLabels K d where
  toFun ℓ :=
    (fun e => ℓ ⟨e.1, by have := e.2; have := Nat.one_le_two_pow (n := d); omega⟩,
     ℓ ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩,
     fun e => ℓ ⟨2 ^ d + e.1, by have := e.2; have := Nat.one_le_two_pow (n := d); omega⟩)
  invFun p e :=
    if h1 : e.1 < 2 ^ d - 1 then p.1 ⟨e.1, h1⟩
    else if h2 : e.1 = 2 ^ d - 1 then p.2.1
    else p.2.2 ⟨e.1 - 2 ^ d, by have := e.2; have := Nat.one_le_two_pow (n := d); omega⟩
  left_inv ℓ := by
    funext e
    by_cases h1 : e.1 < 2 ^ d - 1
    · simp [h1]
    · by_cases h2 : e.1 = 2 ^ d - 1
      · simp [h2]
        congr 1
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceDIte]
        congr 1
        ext
        dsimp
        have := Nat.one_le_two_pow (n := d)
        omega
  right_inv p := by
    rcases p with ⟨ℓL, kMid, ℓR⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e
      simp [e.2]
    · simp
    · funext e
      have h1 : ¬ (2 ^ d + e.1 < 2 ^ d - 1) := by omega
      have h2 : ¬ (2 ^ d + e.1 = 2 ^ d - 1) := by
        have := Nat.one_le_two_pow (n := d)
        omega
      simp [h1, h2]

/-- Exact splitting equivalence between `Root (d + 1)` and `Root d ⊕ Root d`. -/
def splitRoot (d : ℕ) : Root (d + 1) ≃ Root d ⊕ Root d where
  toFun i := if h : i.1 < 2 ^ d then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2 ^ d, by have := i.2; omega⟩
  invFun s := match s with | Sum.inl i => leftIdx d i | Sum.inr i => rightIdx d i
  left_inv i := by
    by_cases h : i.1 < 2 ^ d
    · simp [h, leftIdx]
    · simp only [h, ↓reduceDIte, rightIdx]
      ext
      dsimp
      omega
  right_inv s := by
    cases s with
    | inl i => simp [leftIdx, i.2]
    | inr i =>
      have hnot : ¬ (2 ^ d + i.1 < 2 ^ d) := by omega
      simp [rightIdx, hnot]

/-- Data for the shipped variable-depth stopped doubling tree with non-finite trial skipping. -/
structure Growth {X : Type*} [MeasurableSpace X] (μ : Measure X) (D K : ℕ) (δ : ℝ) where
  H : X → ℝ
  measH : Measurable H
  flip : X → X
  measFlip : Measurable flip
  step : Fin (K + 1) → X ≃ᵐ X
  stepMP : ∀ k, MeasurePreserving (step k) μ μ
  t : Trials X
  measSkip : ∀ k ≤ K, Measurable (skipMass K δ t k)
  diamOk : ∀ d, (Root d → X) → Prop
  measDiamOk : ∀ d, MeasurableSet {O : Root d → X | diamOk d O}
  noUTurn : ∀ d, (Root d → X) → Prop
  noUTurn_zero : ∀ O : Root 0 → X, noUTurn 0 O
  measNoUTurn : ∀ d, MeasurableSet {O : Root d → X | noUTurn d O}

namespace Growth

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D K : ℕ} {δ : ℝ}
variable (g : Growth μ D K δ)

/-- Build the `n`-th vertex map along edge labels `ℓ` starting from anchor vertex `0`. -/
def pointAux (g : Growth μ D K δ) (d : ℕ) (ℓ : EdgeLabels K d) : (n : ℕ) → n < 2 ^ d → X ≃ᵐ X
  | 0, _ => MeasurableEquiv.refl X
  | n + 1, hn => (pointAux g d ℓ n (by omega)).trans (g.step (ℓ ⟨n, by omega⟩))

/-- Coordinate equivalence mapping anchor `z = O(0)` to vertex `O(i)`. -/
def point (d : ℕ) (ℓ : EdgeLabels K d) (i : Root d) : X ≃ᵐ X :=
  g.pointAux d ℓ i.1 i.2

theorem pointAux_mp (d : ℕ) (ℓ : EdgeLabels K d) (n : ℕ) (hn : n < 2 ^ d) :
    MeasurePreserving (g.pointAux d ℓ n hn) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih => exact (g.stepMP _).comp (ih (by omega))

theorem point_mp (d : ℕ) (ℓ : EdgeLabels K d) (i : Root d) :
    MeasurePreserving (g.point d ℓ i) μ μ :=
  g.pointAux_mp d ℓ i.1 i.2

/-- The ordered depth-`d` orbit anchored at `z = O(0)`. -/
def orb (d : ℕ) (ℓ : EdgeLabels K d) (z : X) : Root d → X :=
  fun i => g.point d ℓ i z

theorem orb_zero (d : ℕ) (ℓ : EdgeLabels K d) (z : X) :
    g.orb d ℓ z (firstRoot d) = z := rfl

theorem orb_succ (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (n : ℕ) (hn : n + 1 < 2 ^ d) :
    g.orb d ℓ z ⟨n + 1, hn⟩ = g.step (ℓ ⟨n, by omega⟩) (g.orb d ℓ z ⟨n, by omega⟩) := rfl

/-- Re-anchoring at any root `i` yields the exact same ordered orbit `O`. -/
theorem orb_reanchor (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (i : Root d) :
    g.orb d ℓ ((g.point d ℓ i).symm (g.orb d ℓ z i)) = g.orb d ℓ z := by
  funext j
  simp [orb]

theorem point_split_left (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (i : Root d) :
    g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (leftIdx d i) = g.point d ℓL i := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < 2 ^ d - 1 := by omega
    have hstep : (splitLabels K d).symm (ℓL, kMid, ℓR) ⟨n, by omega⟩ = ℓL ⟨n, hlt⟩ := by
      simp [splitLabels, hlt]
    change (g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (leftIdx d ⟨n, by omega⟩)).trans
      (g.step ((splitLabels K d).symm (ℓL, kMid, ℓR) ⟨n, by omega⟩)) =
      (g.point d ℓL ⟨n, by omega⟩).trans (g.step (ℓL ⟨n, hlt⟩))
    rw [ih (by omega), hstep]

theorem point_split_right (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (i : Root d) :
    g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (rightIdx d i) =
      ((g.point d ℓL (lastRoot d)).trans (g.step kMid)).trans (g.point d ℓR i) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ d = (2 ^ d - 1) + 1 := by omega
    have hmid : (splitLabels K d).symm (ℓL, kMid, ℓR) ⟨2 ^ d - 1, by omega⟩ = kMid := by
      simp [splitLabels]
    have hbase : g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (2 ^ d) (by omega) =
        (g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (2 ^ d - 1) (by omega)).trans
          (g.step ((splitLabels K d).symm (ℓL, kMid, ℓR) ⟨2 ^ d - 1, by omega⟩)) := by
      have haux : ∀ (m : ℕ) (hm : m + 1 < 2 ^ (d + 1)),
          g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (m + 1) hm =
          (g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) m (by omega)).trans
            (g.step ((splitLabels K d).symm (ℓL, kMid, ℓR) ⟨m, by omega⟩)) :=
        fun _ _ => rfl
      have hstep' := haux (2 ^ d - 1) (by omega)
      have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : a < 2 ^ (d + 1)) (hb : b < 2 ^ (d + 1)),
          g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) a ha =
          g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) b hb := by
        intro a b hab ha hb
        subst hab
        rfl
      exact (hcast h2 (by omega) (by omega)).trans hstep'
    ext x
    change g.pointAux (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (2 ^ d + 0) (by omega) x =
      g.step kMid (g.point d ℓL (lastRoot d) x)
    simp only [Nat.add_zero]
    rw [hbase, hmid]
    have hl := g.point_split_left d ℓL kMid ℓR (lastRoot d)
    exact congrArg (g.step kMid) (congrFun (congrArg DFunLike.coe hl) x)
  | succ n ih =>
    have h1 : ¬ (2 ^ d + n < 2 ^ d - 1) := by omega
    have h2 : ¬ (2 ^ d + n = 2 ^ d - 1) := by
      have := Nat.one_le_two_pow (n := d)
      omega
    have hstep : (splitLabels K d).symm (ℓL, kMid, ℓR) ⟨2 ^ d + n, by omega⟩ = ℓR ⟨n, by omega⟩ := by
      simp [splitLabels, h1, h2]
    ext x
    change g.step ((splitLabels K d).symm (ℓL, kMid, ℓR) ⟨2 ^ d + n, by omega⟩)
        (g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (rightIdx d ⟨n, by omega⟩) x) =
      g.step (ℓR ⟨n, by omega⟩) (g.point d ℓR ⟨n, by omega⟩
        (g.step kMid (g.point d ℓL (lastRoot d) x)))
    rw [hstep, ih (by omega)]
    rfl

theorem leftHalf_orb_split (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) :
    leftHalf (g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z) = g.orb d ℓL z := by
  funext i
  exact congrFun (congrArg DFunLike.coe (g.point_split_left d ℓL kMid ℓR i)) z

theorem rightHalf_orb_split (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) :
    rightHalf (g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z) =
      g.orb d ℓR (g.step kMid (g.orb d ℓL z (lastRoot d))) := by
  funext i
  exact congrFun (congrArg DFunLike.coe (g.point_split_right d ℓL kMid ℓR i)) z

/-- Forward-right edge probability along `ℓ` at edge `e`. -/
def fwdEdge (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (e : ℕ) : ℝ :=
  if h : e < 2 ^ d - 1 then
    skipMass K δ g.t (ℓ ⟨e, h⟩) (g.orb d ℓ z ⟨e, by omega⟩)
  else 1

/-- Backward-left edge probability along `ℓ` at edge `e`. -/
def revEdge (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (e : ℕ) : ℝ :=
  if h : e < 2 ^ d - 1 then
    skipMass K δ g.t (ℓ ⟨e, h⟩) (g.flip (g.orb d ℓ z ⟨e + 1, by omega⟩))
  else 1

/-- Rooted skipping path probability `∏_{e < i} skipMass(ℓ_e, flip x_{e+1}) · ∏_{e ≥ i} skipMass(ℓ_e, x_e)`. -/
def path (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (i : Root d) : ℝ :=
  intervalRootedProb (g.fwdEdge d ℓ z) (g.revEdge d ℓ z) 0 (2 ^ d - 1) i.1

theorem path_nonneg (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (i : Root d) :
    0 ≤ g.path d ℓ z i := by
  unfold path intervalRootedProb
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs
  · unfold revEdge; split_ifs; exact skipMass_nonneg _ _ _ _ _; norm_num
  · unfold fwdEdge; split_ifs; exact skipMass_nonneg _ _ _ _ _; norm_num

theorem path_zero_depth (ℓ : EdgeLabels K 0) (z : X) (i : Root 0) :
    g.path 0 ℓ z i = 1 := by
  simp [path, intervalRootedProb]

/-- Forward extension probability of right subtree `(kMid, ℓR)` from right endpoint `xPlus`. -/
def extR (d : ℕ) (xPlus : X) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) : ℝ :=
  skipMass K δ g.t kMid xPlus * g.path d ℓR (g.step kMid xPlus) (firstRoot d)

/-- Backward extension probability of left subtree `(kMid, ℓL)` from left endpoint `xMinus`. -/
def extL (d : ℕ) (xMinus : X) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) : ℝ :=
  let zL := (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm xMinus)
  skipMass K δ g.t kMid (g.flip xMinus) * g.path d ℓL zL (lastRoot d)

theorem extR_nonneg (d : ℕ) (xPlus : X) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) :
    0 ≤ g.extR d xPlus kMid ℓR :=
  mul_nonneg (skipMass_nonneg _ _ _ _ _) (g.path_nonneg _ _ _ _)

theorem extL_nonneg (d : ℕ) (xMinus : X) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) :
    0 ≤ g.extL d xMinus kMid ℓL :=
  mul_nonneg (skipMass_nonneg _ _ _ _ _) (g.path_nonneg _ _ _ _)

/-- Path factorization when root `i = leftIdx d iL` lies in the left half. -/
theorem path_split_left (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) (iL : Root d) :
    g.path (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z (leftIdx d iL) =
      g.path d ℓL z iL * g.extR d (g.orb d ℓL z (lastRoot d)) kMid ℓR := by
  let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hle1 : 2 ^ d - 1 ≤ 2 ^ (d + 1) - 1 := by omega
  have hle2 : 2 ^ d - 1 ≤ 2 ^ d := by omega
  have hle3 : 2 ^ d ≤ 2 ^ (d + 1) - 1 := by omega
  have hiL : iL.1 ≤ 2 ^ d - 1 := by have := iL.2; omega
  unfold path
  change intervalRootedProb (g.fwdEdge (d + 1) ℓ z) (g.revEdge (d + 1) ℓ z) 0 (2 ^ (d + 1) - 1) iL.1 = _
  rw [intervalRootedProb_split_right _ _ (Nat.zero_le _) hle1 hiL,
    ← Finset.prod_Ico_consecutive _ hle2 hle3]
  have hleft : intervalRootedProb (g.fwdEdge (d + 1) ℓ z) (g.revEdge (d + 1) ℓ z) 0 (2 ^ d - 1) iL.1 =
      intervalRootedProb (g.fwdEdge d ℓL z) (g.revEdge d ℓL z) 0 (2 ^ d - 1) iL.1 := by
    refine Finset.prod_congr rfl fun e he => ?_
    have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
    have he2 : e < 2 ^ (d + 1) - 1 := by omega
    have hℓ : ℓ ⟨e, he2⟩ = ℓL ⟨e, he1⟩ := by simp [ℓ, splitLabels, he1]
    have hx : g.orb (d + 1) ℓ z ⟨e, by omega⟩ = g.orb d ℓL z ⟨e, by omega⟩ := by
      have := g.leftHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e, by omega⟩
    have hx1 : g.orb (d + 1) ℓ z ⟨e + 1, by omega⟩ = g.orb d ℓL z ⟨e + 1, by omega⟩ := by
      have := g.leftHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e + 1, by omega⟩
    by_cases hlt : e < iL.1
    · simp [hlt, revEdge, he1, he2, hℓ, hx1]
    · simp [hlt, fwdEdge, he1, he2, hℓ, hx]
  have hmid : ∏ e ∈ Finset.Ico (2 ^ d - 1) (2 ^ d), g.fwdEdge (d + 1) ℓ z e =
      skipMass K δ g.t kMid (g.orb d ℓL z (lastRoot d)) := by
    have heq : Finset.Ico (2 ^ d - 1) (2 ^ d) = {2 ^ d - 1} := by
      ext e
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [heq, Finset.prod_singleton]
    have he2 : 2 ^ d - 1 < 2 ^ (d + 1) - 1 := by omega
    have hℓ : ℓ ⟨2 ^ d - 1, he2⟩ = kMid := by simp [ℓ, splitLabels]
    have hx : g.orb (d + 1) ℓ z ⟨2 ^ d - 1, by omega⟩ = g.orb d ℓL z (lastRoot d) := by
      have := g.leftHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this (lastRoot d)
    simp [fwdEdge, he2, hℓ, hx]
  have hright : ∏ e ∈ Finset.Ico (2 ^ d) (2 ^ (d + 1) - 1), g.fwdEdge (d + 1) ℓ z e =
      intervalRootedProb (g.fwdEdge d ℓR (g.step kMid (g.orb d ℓL z (lastRoot d))))
        (g.revEdge d ℓR (g.step kMid (g.orb d ℓL z (lastRoot d)))) 0 (2 ^ d - 1) 0 := by
    unfold intervalRootedProb
    have hshift : Finset.Ico (2 ^ d) (2 ^ (d + 1) - 1) =
        (Finset.Ico 0 (2 ^ d - 1)).map ⟨(2 ^ d + ·), add_right_injective _⟩ := by
      ext e
      simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨e - 2 ^ d, ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hshift, Finset.prod_map]
    refine Finset.prod_congr rfl fun e he => ?_
    have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
    have he2 : 2 ^ d + e < 2 ^ (d + 1) - 1 := by omega
    have h1 : ¬ (2 ^ d + e < 2 ^ d - 1) := by omega
    have h2 : ¬ (2 ^ d + e = 2 ^ d - 1) := by omega
    have hℓ : ℓ ⟨2 ^ d + e, he2⟩ = ℓR ⟨e, he1⟩ := by simp [ℓ, splitLabels, h1, h2]
    have hx : g.orb (d + 1) ℓ z ⟨2 ^ d + e, by omega⟩ =
        g.orb d ℓR (g.step kMid (g.orb d ℓL z (lastRoot d))) ⟨e, by omega⟩ := by
      have := g.rightHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e, by omega⟩
    simp [fwdEdge, he1, he2, hℓ, hx]
  rw [hleft, hmid, hright]
  unfold extR path firstRoot
  ring

/-- Path factorization when root `i = rightIdx d iR` lies in the right half. -/
theorem path_split_right (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) (iR : Root d) :
    let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
    let xMinus := g.step kMid (g.orb d ℓL z (lastRoot d))
    g.path (d + 1) ℓ z (rightIdx d iR) =
      g.path d ℓR xMinus iR * g.extL d xMinus kMid ℓL := by
  intro ℓ xMinus
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hle2 : 2 ^ d - 1 ≤ 2 ^ d := by omega
  have hle3 : 2 ^ d ≤ 2 ^ (d + 1) - 1 := by omega
  have hiR : 2 ^ d ≤ (rightIdx d iR).1 := by simp [rightIdx]
  unfold path
  rw [intervalRootedProb_split_left _ _ (Nat.zero_le _) hle3 hiR,
    ← Finset.prod_Ico_consecutive _ (Nat.zero_le _) hle2]
  have hzL : (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm xMinus) = z := by
    simp [xMinus, orb]
  have hleft : ∏ e ∈ Finset.Ico 0 (2 ^ d - 1), g.revEdge (d + 1) ℓ z e =
      intervalRootedProb (g.fwdEdge d ℓL z) (g.revEdge d ℓL z) 0 (2 ^ d - 1) (lastRoot d).1 := by
    unfold intervalRootedProb
    refine Finset.prod_congr rfl fun e he => ?_
    have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
    have he2 : e < 2 ^ (d + 1) - 1 := by omega
    have hℓ : ℓ ⟨e, he2⟩ = ℓL ⟨e, he1⟩ := by simp [ℓ, splitLabels, he1]
    have hx1 : g.orb (d + 1) ℓ z ⟨e + 1, by omega⟩ = g.orb d ℓL z ⟨e + 1, by omega⟩ := by
      have := g.leftHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e + 1, by omega⟩
    simp [lastRoot, he1, revEdge, he2, hℓ, hx1]
  have hmid : ∏ e ∈ Finset.Ico (2 ^ d - 1) (2 ^ d), g.revEdge (d + 1) ℓ z e =
      skipMass K δ g.t kMid (g.flip xMinus) := by
    have heq : Finset.Ico (2 ^ d - 1) (2 ^ d) = {2 ^ d - 1} := by
      ext e
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [heq, Finset.prod_singleton]
    have he2 : 2 ^ d - 1 < 2 ^ (d + 1) - 1 := by omega
    have hℓ : ℓ ⟨2 ^ d - 1, he2⟩ = kMid := by simp [ℓ, splitLabels]
    have hx1 : g.orb (d + 1) ℓ z ⟨(2 ^ d - 1) + 1, by omega⟩ = xMinus := by
      have hidx : (⟨(2 ^ d - 1) + 1, by omega⟩ : Root (d + 1)) = rightIdx d (firstRoot d) := by
        ext; dsimp [rightIdx, firstRoot]; omega
      rw [hidx]
      have := g.rightHalf_orb_split d ℓL kMid ℓR z
      simpa [rightHalf, xMinus, orb_zero] using congrFun this (firstRoot d)
    simp [revEdge, he2, hℓ, hx1]
  have hright : intervalRootedProb (g.fwdEdge (d + 1) ℓ z) (g.revEdge (d + 1) ℓ z)
      (2 ^ d) (2 ^ (d + 1) - 1) (rightIdx d iR).1 =
      intervalRootedProb (g.fwdEdge d ℓR xMinus) (g.revEdge d ℓR xMinus) 0 (2 ^ d - 1) iR.1 := by
    unfold intervalRootedProb
    have hshift : Finset.Ico (2 ^ d) (2 ^ (d + 1) - 1) =
        (Finset.Ico 0 (2 ^ d - 1)).map ⟨(2 ^ d + ·), add_right_injective _⟩ := by
      ext e
      simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨e - 2 ^ d, ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hshift, Finset.prod_map]
    refine Finset.prod_congr rfl fun e he => ?_
    have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
    have he2 : 2 ^ d + e < 2 ^ (d + 1) - 1 := by omega
    have h1 : ¬ (2 ^ d + e < 2 ^ d - 1) := by omega
    have h2 : ¬ (2 ^ d + e = 2 ^ d - 1) := by omega
    have hℓ : ℓ ⟨2 ^ d + e, he2⟩ = ℓR ⟨e, he1⟩ := by simp [ℓ, splitLabels, h1, h2]
    have hx : g.orb (d + 1) ℓ z ⟨2 ^ d + e, by omega⟩ = g.orb d ℓR xMinus ⟨e, by omega⟩ := by
      have := g.rightHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e, by omega⟩
    have hx1 : g.orb (d + 1) ℓ z ⟨2 ^ d + e + 1, by omega⟩ = g.orb d ℓR xMinus ⟨e + 1, by omega⟩ := by
      have := g.rightHalf_orb_split d ℓL kMid ℓR z
      exact congrFun this ⟨e + 1, by omega⟩
    have hlt_iff : (2 ^ d + e < (rightIdx d iR).1) ↔ (e < iR.1) := by
      simp [rightIdx]
    by_cases hlt : e < iR.1
    · simp [hlt_iff, hlt, revEdge, he1, he2, hℓ, hx1]
    · simp [hlt_iff, hlt, fwdEdge, he1, he2, hℓ, hx]
  rw [hleft, hmid, hright]
  unfold extL path
  rw [hzL]
  ring

/-! ### Orbit-intrinsic validity, reachability, and stopping probabilities -/

/-- Recursive subtree validity (matching `build_tree`): every dyadic block up to and including
`O` satisfies both `diamOk` and `noUTurn`. Pure function of the ordered orbit `O`. -/
def validSub (g : Growth μ D K δ) : ∀ d, (Root d → X) → Prop
  | 0, _ => True
  | d + 1, O =>
      validSub g d (leftHalf O) ∧ validSub g d (rightHalf O) ∧
        g.diamOk (d + 1) O ∧ g.noUTurn (d + 1) O

/-- Orbit reachability (matching `nuts_transition`): every proper dyadic block satisfies both
`diamOk` and `noUTurn`, and `O` itself satisfies `diamOk`. Pure function of the ordered orbit `O`. -/
def reach (g : Growth μ D K δ) : ∀ d, (Root d → X) → Prop
  | 0, _ => True
  | d + 1, O =>
      validSub g d (leftHalf O) ∧ validSub g d (rightHalf O) ∧ g.diamOk (d + 1) O

theorem validSub_iff_reach_and_noUTurn (d : ℕ) (O : Root d → X) :
    g.validSub d O ↔ g.reach d O ∧ g.noUTurn d O := by
  cases d with
  | zero => simp [validSub, reach, g.noUTurn_zero]
  | succ d => simp [validSub, reach, and_assoc]

/-- Probability that a right extension from depth-`d` orbit `O` produces a valid merged depth-`(d+1)` orbit. -/
def pRight (d : ℕ) (O : Root d → X) : ℝ :=
  open Classical in
  ∑ kMid : Fin (K + 1), ∑ ℓR : EdgeLabels K d,
    let OR := g.orb d ℓR (g.step kMid (O (lastRoot d)))
    if g.validSub d OR ∧ g.diamOk (d + 1) (concatOrbit O OR) then
      g.extR d (O (lastRoot d)) kMid ℓR
    else 0

/-- Probability that a left extension from depth-`d` orbit `O` produces a valid merged depth-`(d+1)` orbit. -/
def pLeft (d : ℕ) (O : Root d → X) : ℝ :=
  open Classical in
  ∑ kMid : Fin (K + 1), ∑ ℓL : EdgeLabels K d,
    let zL := (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm (O (firstRoot d)))
    let OL := g.orb d ℓL zL
    if g.validSub d OL ∧ g.diamOk (d + 1) (concatOrbit OL O) then
      g.extL d (O (firstRoot d)) kMid ℓL
    else 0

/-- Continuation probability out of depth-`d` orbit `O`: `0` if `O` U-turns, else the
50/50 mixture of valid left and right extensions. Pure function of `O`. -/
def contProb (d : ℕ) (O : Root d → X) : ℝ :=
  open Classical in
  if g.noUTurn d O then (2 : ℝ)⁻¹ * g.pLeft d O + (2 : ℝ)⁻¹ * g.pRight d O else 0

/-- Stopping probability at depth `d : Fin (D + 1)` on orbit `O`: `1` at `d = D`, else
`1 - contProb d O`. Pure function of `O`. -/
def stopProb (d : Fin (D + 1)) (O : Root d → X) : ℝ :=
  if d.1 = D then 1 else 1 - g.contProb d.1 O

/-- Terminal orbit generation probability for the shipped variable-depth stopped doubling tree:
`gen d ℓ z i = 2^(-d) · path(ℓ, z, i) · reach(O) · stop(O)`. -/
def gen (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (i : Root d) : ℝ :=
  open Classical in
  (2 : ℝ)⁻¹ ^ d.1 * g.path d.1 ℓ z i *
    (if g.reach d.1 (g.orb d.1 ℓ z) then 1 else 0) *
    g.stopProb d (g.orb d.1 ℓ z)

/-! ### Obligation 2: Root-Invariance of `reach` and `stopProb` -/

theorem reach_root_invariant (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (i j : Root d) :
    g.reach d (g.orb d ℓ ((g.point d ℓ i).symm (g.orb d ℓ z i))) ↔
      g.reach d (g.orb d ℓ ((g.point d ℓ j).symm (g.orb d ℓ z j))) := by
  rw [g.orb_reanchor d ℓ z i, g.orb_reanchor d ℓ z j]

theorem stopProb_root_invariant (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (i j : Root d) :
    g.stopProb d (g.orb d ℓ ((g.point d ℓ i).symm (g.orb d ℓ z i))) =
      g.stopProb d (g.orb d ℓ ((g.point d ℓ j).symm (g.orb d ℓ z j))) := by
  rw [g.orb_reanchor d ℓ z i, g.orb_reanchor d ℓ z j]

/-! ### Obligation 1: Subprobability Bounds & Exact Depth-Telescoping Proof of `gen_total` -/

theorem pRight_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.pRight d O := by
  classical
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  dsimp only
  split_ifs
  · exact g.extR_nonneg _ _ _ _
  · exact le_rfl

theorem pLeft_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.pLeft d O := by
  classical
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  dsimp only
  split_ifs
  · exact g.extL_nonneg _ _ _ _
  · exact le_rfl

theorem contProb_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.contProb d O := by
  classical
  unfold contProb
  split_ifs
  · exact add_nonneg (mul_nonneg (by positivity) (g.pLeft_nonneg d O))
      (mul_nonneg (by positivity) (g.pRight_nonneg d O))
  · exact le_rfl

/-- Total forward path mass from any starting point `x` over all depth-`d` edge labels is `≤ 1`. -/
theorem fwd_path_sum_le_one (d : ℕ) :
    ∀ x : X, ∑ ℓ : EdgeLabels K d, g.path d ℓ x (firstRoot d) ≤ 1 := by
  induction d with
  | zero =>
    intro x
    have hcard : Fintype.card (EdgeLabels K 0) = 1 := by simp [EdgeLabels]
    have h1 : ∀ ℓ : EdgeLabels K 0, g.path 0 ℓ x (firstRoot 0) = 1 := fun ℓ => g.path_zero_depth ℓ x _
    simp [h1]
  | succ d ih =>
    intro x
    rw [← Equiv.sum_comp (splitLabels K d).symm]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ ℓL : EdgeLabels K d,
        ∑ p : Fin (K + 1) × EdgeLabels K d,
          g.path (d + 1) ((splitLabels K d).symm (ℓL, p.1, p.2)) x (firstRoot (d + 1)) =
        g.path d ℓL x (firstRoot d) *
          ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.orb d ℓL x (lastRoot d)) *
            ∑ ℓR : EdgeLabels K d,
              g.path d ℓR (g.step kMid (g.orb d ℓL x (lastRoot d))) (firstRoot d) := by
      intro ℓL
      rw [Fintype.sum_prod_type]
      have hfirst : firstRoot (d + 1) = leftIdx d (firstRoot d) := rfl
      simp_rw [hfirst, g.path_split_left, extR, ← Finset.mul_sum]
    simp_rw [hstep]
    calc
      ∑ ℓL : EdgeLabels K d, g.path d ℓL x (firstRoot d) *
          ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.orb d ℓL x (lastRoot d)) *
            ∑ ℓR : EdgeLabels K d,
              g.path d ℓR (g.step kMid (g.orb d ℓL x (lastRoot d))) (firstRoot d)
        ≤ ∑ ℓL : EdgeLabels K d, g.path d ℓL x (firstRoot d) * 1 := by
          refine Finset.sum_le_sum fun ℓL _ => mul_le_mul_of_nonneg_left ?_ (g.path_nonneg _ _ _ _)
          calc
            ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.orb d ℓL x (lastRoot d)) *
                ∑ ℓR : EdgeLabels K d,
                  g.path d ℓR (g.step kMid (g.orb d ℓL x (lastRoot d))) (firstRoot d)
              ≤ ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.orb d ℓL x (lastRoot d)) * 1 :=
                Finset.sum_le_sum fun kMid _ =>
                  mul_le_mul_of_nonneg_left (ih _) (skipMass_nonneg _ _ _ _ _)
            _ ≤ 1 := by simpa using skipMass_sum_le_one δ g.t K (g.orb d ℓL x (lastRoot d))
      _ ≤ 1 := by simpa using ih x

/-- Total backward path mass from any endpoint `y` over all depth-`d` edge labels is `≤ 1`. -/
theorem bwd_path_sum_le_one (d : ℕ) :
    ∀ y : X, ∑ ℓ : EdgeLabels K d,
      g.path d ℓ ((g.point d ℓ (lastRoot d)).symm y) (lastRoot d) ≤ 1 := by
  induction d with
  | zero =>
    intro y
    have h1 : ∀ ℓ : EdgeLabels K 0,
        g.path 0 ℓ ((g.point 0 ℓ (lastRoot 0)).symm y) (lastRoot 0) = 1 :=
      fun ℓ => g.path_zero_depth ℓ _ _
    simp [h1]
  | succ d ih =>
    intro y
    rw [← Equiv.sum_comp (splitLabels K d).symm]
    rw [Fintype.sum_prod_type]
    have hlast : lastRoot (d + 1) = rightIdx d (lastRoot d) := by
      ext
      dsimp [lastRoot, rightIdx]
      have := Nat.one_le_two_pow (n := d)
      omega
    have hterm : ∀ (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d),
        let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
        g.path (d + 1) ℓ ((g.point (d + 1) ℓ (lastRoot (d + 1))).symm y) (lastRoot (d + 1)) =
        g.path d ℓR ((g.point d ℓR (lastRoot d)).symm y) (lastRoot d) *
          (skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) *
            g.path d ℓL ((g.point d ℓL (lastRoot d)).symm
              ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y))) (lastRoot d)) := by
      intro ℓL kMid ℓR
      dsimp only
      rw [hlast, g.path_split_right]
      have hpt := g.point_split_right d ℓL kMid ℓR (lastRoot d)
      have hz : ((g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR))
          (rightIdx d (lastRoot d))).symm y) =
          (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y)) := by
        rw [hpt]
        rfl
      have hxM : g.step kMid (g.orb d ℓL
          ((g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR))
            (rightIdx d (lastRoot d))).symm y) (lastRoot d)) =
          (g.point d ℓR (lastRoot d)).symm y := by
        rw [hz]
        simp [orb]
      rw [hxM]
      rfl
    simp_rw [Fintype.sum_prod_type, hterm]
    rw [Finset.sum_comm]
    calc
      ∑ kMid : Fin (K + 1), ∑ ℓL : EdgeLabels K d, ∑ ℓR : EdgeLabels K d,
          g.path d ℓR ((g.point d ℓR (lastRoot d)).symm y) (lastRoot d) *
            (skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) *
              g.path d ℓL ((g.point d ℓL (lastRoot d)).symm
                ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y))) (lastRoot d))
        = ∑ ℓR : EdgeLabels K d, g.path d ℓR ((g.point d ℓR (lastRoot d)).symm y) (lastRoot d) *
            ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) *
              ∑ ℓL : EdgeLabels K d, g.path d ℓL ((g.point d ℓL (lastRoot d)).symm
                ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y))) (lastRoot d) := by
          trans ∑ kMid : Fin (K + 1), ∑ ℓR : EdgeLabels K d, ∑ ℓL : EdgeLabels K d,
              g.path d ℓR ((g.point d ℓR (lastRoot d)).symm y) (lastRoot d) *
                (skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) *
                  g.path d ℓL ((g.point d ℓL (lastRoot d)).symm
                    ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y))) (lastRoot d))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓR _ => ?_
            simp_rw [← Finset.mul_sum]
      _ ≤ ∑ ℓR : EdgeLabels K d, g.path d ℓR ((g.point d ℓR (lastRoot d)).symm y) (lastRoot d) * 1 := by
          refine Finset.sum_le_sum fun ℓR _ => mul_le_mul_of_nonneg_left ?_ (g.path_nonneg _ _ _ _)
          calc
            ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) *
                ∑ ℓL : EdgeLabels K d, g.path d ℓL ((g.point d ℓL (lastRoot d)).symm
                  ((g.step kMid).symm ((g.point d ℓR (lastRoot d)).symm y))) (lastRoot d)
              ≤ ∑ kMid : Fin (K + 1),
                  skipMass K δ g.t kMid (g.flip ((g.point d ℓR (lastRoot d)).symm y)) * 1 :=
                Finset.sum_le_sum fun kMid _ =>
                  mul_le_mul_of_nonneg_left (ih _) (skipMass_nonneg _ _ _ _ _)
            _ ≤ 1 := by
                simpa using skipMass_sum_le_one δ g.t K (g.flip ((g.point d ℓR (lastRoot d)).symm y))
      _ ≤ 1 := by simpa using ih y

theorem pRight_le_one (d : ℕ) (O : Root d → X) : g.pRight d O ≤ 1 := by
  classical
  calc
    g.pRight d O
      ≤ ∑ kMid : Fin (K + 1), ∑ ℓR : EdgeLabels K d, g.extR d (O (lastRoot d)) kMid ℓR := by
        refine Finset.sum_le_sum fun kMid _ => Finset.sum_le_sum fun ℓR _ => ?_
        dsimp only
        split_ifs
        · exact le_rfl
        · exact g.extR_nonneg _ _ _ _
    _ = ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (O (lastRoot d)) *
          ∑ ℓR : EdgeLabels K d, g.path d ℓR (g.step kMid (O (lastRoot d))) (firstRoot d) := by
        refine Finset.sum_congr rfl fun kMid _ => ?_
        simp_rw [extR, ← Finset.mul_sum]
    _ ≤ ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (O (lastRoot d)) * 1 :=
        Finset.sum_le_sum fun kMid _ =>
          mul_le_mul_of_nonneg_left (g.fwd_path_sum_le_one d _) (skipMass_nonneg _ _ _ _ _)
    _ ≤ 1 := by simpa using skipMass_sum_le_one δ g.t K (O (lastRoot d))

theorem pLeft_le_one (d : ℕ) (O : Root d → X) : g.pLeft d O ≤ 1 := by
  classical
  calc
    g.pLeft d O
      ≤ ∑ kMid : Fin (K + 1), ∑ ℓL : EdgeLabels K d, g.extL d (O (firstRoot d)) kMid ℓL := by
        refine Finset.sum_le_sum fun kMid _ => Finset.sum_le_sum fun ℓL _ => ?_
        dsimp only
        split_ifs
        · exact le_rfl
        · exact g.extL_nonneg _ _ _ _
    _ = ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.flip (O (firstRoot d))) *
          ∑ ℓL : EdgeLabels K d, g.path d ℓL
            ((g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm (O (firstRoot d)))) (lastRoot d) := by
        refine Finset.sum_congr rfl fun kMid _ => ?_
        simp_rw [extL, ← Finset.mul_sum]
    _ ≤ ∑ kMid : Fin (K + 1), skipMass K δ g.t kMid (g.flip (O (firstRoot d))) * 1 :=
        Finset.sum_le_sum fun kMid _ =>
          mul_le_mul_of_nonneg_left (g.bwd_path_sum_le_one d _) (skipMass_nonneg _ _ _ _ _)
    _ ≤ 1 := by simpa using skipMass_sum_le_one δ g.t K (g.flip (O (firstRoot d)))

theorem contProb_le_one (d : ℕ) (O : Root d → X) : g.contProb d O ≤ 1 := by
  classical
  unfold contProb
  split_ifs
  · linarith [g.pLeft_le_one d O, g.pRight_le_one d O]
  · norm_num

theorem stopProb_nonneg (d : Fin (D + 1)) (O : Root d → X) : 0 ≤ g.stopProb d O := by
  unfold stopProb
  split_ifs
  · norm_num
  · linarith [g.contProb_le_one d.1 O]

theorem gen_nonneg (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (i : Root d) :
    0 ≤ g.gen d ℓ z i := by
  classical
  unfold gen
  have h1 : 0 ≤ (2 : ℝ)⁻¹ ^ d.1 := by positivity
  have h2 : 0 ≤ g.path d.1 ℓ z i := g.path_nonneg _ _ _ _
  have h3 : 0 ≤ (if g.reach d.1 (g.orb d.1 ℓ z) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h4 : 0 ≤ g.stopProb d (g.orb d.1 ℓ z) := g.stopProb_nonneg _ _
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- Total probability of reaching depth `d` from starting state `x`. -/
def reachMass (d : ℕ) (x : X) : ℝ :=
  open Classical in
  ∑ ℓ : EdgeLabels K d, ∑ i : Root d,
    let z := (g.point d ℓ i).symm x
    (2 : ℝ)⁻¹ ^ d * g.path d ℓ z i * (if g.reach d (g.orb d ℓ z) then 1 else 0)

/-- Total probability of reaching depth `d` and continuing to depth `d + 1` from `x`. -/
def contMass (d : ℕ) (x : X) : ℝ :=
  open Classical in
  ∑ ℓ : EdgeLabels K d, ∑ i : Root d,
    let z := (g.point d ℓ i).symm x
    (2 : ℝ)⁻¹ ^ d * g.path d ℓ z i * (if g.reach d (g.orb d ℓ z) then 1 else 0) *
      g.contProb d (g.orb d ℓ z)

theorem reachMass_zero (x : X) : g.reachMass 0 x = 1 := by
  classical
  unfold reachMass
  simp [g.path_zero_depth, reach]

/-- Key 1-step depth-telescoping identity: the probability of reaching depth `d + 1` equals the
probability of reaching depth `d` and continuing. -/
theorem reachMass_succ_eq_contMass (d : ℕ) (x : X) :
    g.reachMass (d + 1) x = g.contMass d x := by
  classical
  unfold reachMass
  rw [← Equiv.sum_comp (splitLabels K d).symm]
  have hsplit_sum :
      (∑ p : EdgeLabels K d × Fin (K + 1) × EdgeLabels K d,
        ∑ i : Root (d + 1),
          let ℓ := (splitLabels K d).symm p
          let z := (g.point (d + 1) ℓ i).symm x
          (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z i *
            (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)) =
      (∑ p : EdgeLabels K d × Fin (K + 1) × EdgeLabels K d, ∑ iL : Root d,
        let ℓ := (splitLabels K d).symm p
        let z := (g.point (d + 1) ℓ (leftIdx d iL)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (leftIdx d iL) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)) +
      (∑ p : EdgeLabels K d × Fin (K + 1) × EdgeLabels K d, ∑ iR : Root d,
        let ℓ := (splitLabels K d).symm p
        let z := (g.point (d + 1) ℓ (rightIdx d iR)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (rightIdx d iR) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (splitRoot d).symm, Fintype.sum_sum_type]
    rfl
  rw [hsplit_sum]
  -- Left half (`i = leftIdx d iL`): corresponds to `(1/2) * pRight`
  have hLeft :
      (∑ p : EdgeLabels K d × Fin (K + 1) × EdgeLabels K d, ∑ iL : Root d,
        let ℓ := (splitLabels K d).symm p
        let z := (g.point (d + 1) ℓ (leftIdx d iL)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (leftIdx d iL) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)) =
      ∑ ℓL : EdgeLabels K d, ∑ iL : Root d,
        let zL := (g.point d ℓL iL).symm x
        (2 : ℝ)⁻¹ ^ d * g.path d ℓL zL iL * (if g.reach d (g.orb d ℓL zL) then 1 else 0) *
          (if g.noUTurn d (g.orb d ℓL zL) then (2 : ℝ)⁻¹ * g.pRight d (g.orb d ℓL zL) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓL _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iL _ => ?_
    rw [Fintype.sum_prod_type]
    set zL := (g.point d ℓL iL).symm x
    set OL := g.orb d ℓL zL
    have hinner : ∀ (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d),
        let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
        let z := (g.point (d + 1) ℓ (leftIdx d iL)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (leftIdx d iL) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0) =
        ((2 : ℝ)⁻¹ ^ d * g.path d ℓL zL iL * (if g.reach d OL then 1 else 0) *
          (if g.noUTurn d OL then (2 : ℝ)⁻¹ else 0)) *
          (let OR := g.orb d ℓR (g.step kMid (OL (lastRoot d)))
           if g.validSub d OR ∧ g.diamOk (d + 1) (concatOrbit OL OR) then
             g.extR d (OL (lastRoot d)) kMid ℓR else 0) := by
      intro kMid ℓR
      dsimp only
      have hz : (g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (leftIdx d iL)).symm x = zL := by
        rw [g.point_split_left]
      rw [hz, g.path_split_left]
      set OR := g.orb d ℓR (g.step kMid (OL (lastRoot d)))
      have horb : g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) zL = concatOrbit OL OR := by
        rw [← concatOrbit_leftHalf_rightHalf (g.orb (d + 1) _ zL),
          g.leftHalf_orb_split, g.rightHalf_orb_split]
      rw [horb]
      have hreach_iff : g.reach (d + 1) (concatOrbit OL OR) ↔
          (g.reach d OL ∧ g.noUTurn d OL) ∧ (g.validSub d OR ∧ g.diamOk (d + 1) (concatOrbit OL OR)) := by
        change g.validSub d (leftHalf (concatOrbit OL OR)) ∧
            g.validSub d (rightHalf (concatOrbit OL OR)) ∧ g.diamOk (d + 1) (concatOrbit OL OR) ↔ _
        rw [leftHalf_concatOrbit, rightHalf_concatOrbit, g.validSub_iff_reach_and_noUTurn d OL]
      rw [pow_succ', hreach_iff]
      by_cases hr1 : g.reach d OL <;> by_cases hr2 : g.noUTurn d OL <;>
        by_cases hr3 : g.validSub d OR ∧ g.diamOk (d + 1) (concatOrbit OL OR) <;>
        simp only [hr1, hr2, hr3, and_self, and_true, and_false,
          ↓reduceIte, mul_one, mul_zero, zero_mul]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    change ((2 : ℝ)⁻¹ ^ d * g.path d ℓL zL iL * (if g.reach d OL then 1 else 0) *
        (if g.noUTurn d OL then (2 : ℝ)⁻¹ else 0)) * g.pRight d OL =
      (2 : ℝ)⁻¹ ^ d * g.path d ℓL zL iL * (if g.reach d OL then 1 else 0) *
        (if g.noUTurn d OL then (2 : ℝ)⁻¹ * g.pRight d OL else 0)
    by_cases hnt : g.noUTurn d OL
    · simp only [hnt, ↓reduceIte]; ring
    · simp only [hnt, ↓reduceIte, mul_zero, zero_mul]
  -- Right half (`i = rightIdx d iR`): corresponds to `(1/2) * pLeft`
  have hRight :
      (∑ p : EdgeLabels K d × Fin (K + 1) × EdgeLabels K d, ∑ iR : Root d,
        let ℓ := (splitLabels K d).symm p
        let z := (g.point (d + 1) ℓ (rightIdx d iR)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (rightIdx d iR) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)) =
      ∑ ℓR : EdgeLabels K d, ∑ iR : Root d,
        let zR := (g.point d ℓR iR).symm x
        (2 : ℝ)⁻¹ ^ d * g.path d ℓR zR iR * (if g.reach d (g.orb d ℓR zR) then 1 else 0) *
          (if g.noUTurn d (g.orb d ℓR zR) then (2 : ℝ)⁻¹ * g.pLeft d (g.orb d ℓR zR) else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Reorder sums: outer `ℓR`, then `iR`, inner `kMid`, then `ℓL`
    let term : EdgeLabels K d → Fin (K + 1) → EdgeLabels K d → Root d → ℝ := fun ℓL kMid ℓR iR =>
      let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
      let z := (g.point (d + 1) ℓ (rightIdx d iR)).symm x
      (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (rightIdx d iR) *
        (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0)
    trans ∑ ℓR : EdgeLabels K d, ∑ iR : Root d, ∑ kMid : Fin (K + 1), ∑ ℓL : EdgeLabels K d,
        term ℓL kMid ℓR iR
    · change (∑ ℓL, ∑ kMid, ∑ ℓR, ∑ iR, term ℓL kMid ℓR iR) = _
      rw [Finset.sum_comm]
      trans ∑ kMid : Fin (K + 1), ∑ ℓR : EdgeLabels K d, ∑ ℓL : EdgeLabels K d, ∑ iR : Root d,
          term ℓL kMid ℓR iR
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓR _ => ?_
        trans ∑ kMid : Fin (K + 1), ∑ iR : Root d, ∑ ℓL : EdgeLabels K d, term ℓL kMid ℓR iR
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
    dsimp only [term]
    refine Finset.sum_congr rfl fun ℓR _ => Finset.sum_congr rfl fun iR _ => ?_
    set zR := (g.point d ℓR iR).symm x
    set OR := g.orb d ℓR zR
    have hinner : ∀ (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d),
        let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
        let z := (g.point (d + 1) ℓ (rightIdx d iR)).symm x
        (2 : ℝ)⁻¹ ^ (d + 1) * g.path (d + 1) ℓ z (rightIdx d iR) *
          (if g.reach (d + 1) (g.orb (d + 1) ℓ z) then 1 else 0) =
        ((2 : ℝ)⁻¹ ^ d * g.path d ℓR zR iR * (if g.reach d OR then 1 else 0) *
          (if g.noUTurn d OR then (2 : ℝ)⁻¹ else 0)) *
          (let zL := (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm (OR (firstRoot d)))
           let OL := g.orb d ℓL zL
           if g.validSub d OL ∧ g.diamOk (d + 1) (concatOrbit OL OR) then
             g.extL d (OR (firstRoot d)) kMid ℓL else 0) := by
      intro kMid ℓL
      dsimp only
      set zL := (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm (OR (firstRoot d)))
      set OL := g.orb d ℓL zL
      have hzR_eq : OR (firstRoot d) = zR := g.orb_zero d ℓR zR
      have hz : (g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (rightIdx d iR)).symm x = zL := by
        rw [g.point_split_right]
        change (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm zR) = zL
        simp [zL, hzR_eq]
      have hxM : g.step kMid (g.orb d ℓL zL (lastRoot d)) = zR := by
        simp [zL, orb, hzR_eq]
      rw [hz, g.path_split_right]
      simp only [hxM]
      have horb : g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) zL = concatOrbit OL OR := by
        rw [← concatOrbit_leftHalf_rightHalf (g.orb (d + 1) _ zL),
          g.leftHalf_orb_split, g.rightHalf_orb_split, hxM]
      rw [horb]
      have hreach_iff : g.reach (d + 1) (concatOrbit OL OR) ↔
          (g.reach d OR ∧ g.noUTurn d OR) ∧ (g.validSub d OL ∧ g.diamOk (d + 1) (concatOrbit OL OR)) := by
        change g.validSub d (leftHalf (concatOrbit OL OR)) ∧
            g.validSub d (rightHalf (concatOrbit OL OR)) ∧ g.diamOk (d + 1) (concatOrbit OL OR) ↔ _
        rw [leftHalf_concatOrbit, rightHalf_concatOrbit, g.validSub_iff_reach_and_noUTurn d OR]
        tauto
      rw [pow_succ', ← hzR_eq, hreach_iff]
      by_cases hr1 : g.reach d OR <;> by_cases hr2 : g.noUTurn d OR <;>
        by_cases hr3 : g.validSub d OL ∧ g.diamOk (d + 1) (concatOrbit OL OR) <;>
        simp only [hr1, hr2, hr3, and_self, and_true, and_false,
          ↓reduceIte, mul_one, mul_zero, zero_mul]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    change ((2 : ℝ)⁻¹ ^ d * g.path d ℓR zR iR * (if g.reach d OR then 1 else 0) *
        (if g.noUTurn d OR then (2 : ℝ)⁻¹ else 0)) * g.pLeft d OR =
      (2 : ℝ)⁻¹ ^ d * g.path d ℓR zR iR * (if g.reach d OR then 1 else 0) *
        (if g.noUTurn d OR then (2 : ℝ)⁻¹ * g.pLeft d OR else 0)
    by_cases hnt : g.noUTurn d OR
    · simp only [hnt, ↓reduceIte]; ring
    · simp only [hnt, ↓reduceIte, mul_zero, zero_mul]
  rw [hLeft, hRight, ← Finset.sum_add_distrib]
  unfold contMass contProb
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hrc : g.reach d (g.orb d ℓ ((g.point d ℓ i).symm x)) <;>
    by_cases hnt : g.noUTurn d (g.orb d ℓ ((g.point d ℓ i).symm x))
  · simp [hrc, hnt]; ring
  · simp [hrc, hnt]
  · simp [hrc, hnt]
  · simp [hrc, hnt]

/-- **Obligation 1 (`gen_total`):** For every starting state `x`, the stopped tree generation
probabilities sum to exactly `1` across all depths `d ≤ D`, edge labels `ℓ`, and roots `i`. -/
theorem gen_total (x : X) :
    ∑ d : Fin (D + 1), ∑ ℓ : EdgeLabels K d, ∑ i : Root d,
      g.gen d ℓ ((g.point d ℓ i).symm x) i = 1 := by
  classical
  have hterm : ∀ d : Fin (D + 1),
      (∑ ℓ : EdgeLabels K d, ∑ i : Root d, g.gen d ℓ ((g.point d ℓ i).symm x) i) =
        if d.1 = D then g.reachMass D x else g.reachMass d.1 x - g.reachMass (d.1 + 1) x := by
    rintro ⟨d, hd⟩
    dsimp only
    by_cases hD : d = D
    · subst hD
      simp only [↓reduceIte]
      unfold gen stopProb reachMass
      simp
    · simp only [hD, ↓reduceIte, g.reachMass_succ_eq_contMass]
      unfold gen stopProb reachMass contMass
      simp only [hD, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun d =>
    if d = D then g.reachMass D x else g.reachMass d x - g.reachMass (d + 1) x),
    Finset.sum_range_succ]
  simp only [↓reduceIte]
  have htele : ∀ (m : ℕ) (f : ℕ → ℝ), ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hpre :
      ∑ d ∈ Finset.range D,
        (if d = D then g.reachMass D x else g.reachMass d x - g.reachMass (d + 1) x) =
      g.reachMass 0 x - g.reachMass D x := by
    have hcongr :
        ∑ d ∈ Finset.range D,
          (if d = D then g.reachMass D x else g.reachMass d x - g.reachMass (d + 1) x) =
        ∑ d ∈ Finset.range D, (g.reachMass d x - g.reachMass (d + 1) x) :=
      Finset.sum_congr rfl fun d hd => by
        have hne : d ≠ D := (Finset.mem_range.mp hd).ne
        simp [hne]
    rw [hcongr]
    exact htele D (fun k => g.reachMass k x)
  rw [hpre, g.reachMass_zero]
  ring

/-! ### Obligation 3: Full Measurability & Instantiation of `Stopped` -/

theorem measurable_orb (d : ℕ) (ℓ : EdgeLabels K d) :
    Measurable fun z : X => g.orb d ℓ z :=
  measurable_pi_iff.mpr fun i => (g.point d ℓ i).measurable

theorem measurable_leftHalf (d : ℕ) :
    Measurable (leftHalf : (Root (d + 1) → X) → (Root d → X)) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (leftIdx d k)

theorem measurable_rightHalf (d : ℕ) :
    Measurable (rightHalf : (Root (d + 1) → X) → (Root d → X)) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (rightIdx d k)

theorem measurable_concatOrbit {Y : Type*} [MeasurableSpace Y] (d : ℕ)
    {fL fR : Y → Root d → X} (hfL : Measurable fL) (hfR : Measurable fR) :
    Measurable fun y : Y => concatOrbit (fL y) (fR y) := by
  refine measurable_pi_iff.mpr fun k => ?_
  dsimp [concatOrbit]
  split_ifs with h
  · exact (measurable_pi_apply ⟨k.1, h⟩).comp hfL
  · exact (measurable_pi_apply ⟨k.1 - 2 ^ d, by have := k.2; omega⟩).comp hfR

theorem measurableSet_validSub (d : ℕ) :
    MeasurableSet {O : Root d → X | g.validSub d O} := by
  induction d with
  | zero => simp [validSub]
  | succ d ih =>
    have heq : {O : Root (d + 1) → X | g.validSub (d + 1) O} =
        leftHalf ⁻¹' {O | g.validSub d O} ∩
        rightHalf ⁻¹' {O | g.validSub d O} ∩
        {O | g.diamOk (d + 1) O} ∩
        {O | g.noUTurn (d + 1) O} := by
      ext O
      simp [validSub, and_assoc]
    rw [heq]
    exact (((ih.preimage (measurable_leftHalf d)).inter
      (ih.preimage (measurable_rightHalf d))).inter
      (g.measDiamOk (d + 1))).inter (g.measNoUTurn (d + 1))

theorem measurableSet_reach (d : ℕ) :
    MeasurableSet {O : Root d → X | g.reach d O} := by
  cases d with
  | zero => simp [reach]
  | succ d =>
    have heq : {O : Root (d + 1) → X | g.reach (d + 1) O} =
        leftHalf ⁻¹' {O | g.validSub d O} ∩
        rightHalf ⁻¹' {O | g.validSub d O} ∩
        {O | g.diamOk (d + 1) O} := by
      ext O
      simp [reach, and_assoc]
    rw [heq]
    exact ((g.measurableSet_validSub d).preimage (measurable_leftHalf d) |>.inter
      ((g.measurableSet_validSub d).preimage (measurable_rightHalf d))).inter
      (g.measDiamOk (d + 1))

theorem measurable_path (d : ℕ) (ℓ : EdgeLabels K d) (i : Root d) :
    Measurable fun z : X => g.path d ℓ z i := by
  unfold path intervalRootedProb
  refine Finset.measurable_prod (Finset.Ico 0 (2 ^ d - 1)) fun e he => ?_
  have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
  by_cases hlt : e < i.1
  · simp only [hlt, ↓reduceIte, revEdge, he1, ↓reduceDIte]
    exact (g.measSkip _ (Nat.le_of_lt_succ (ℓ ⟨e, he1⟩).2)).comp
      (g.measFlip.comp (g.point d ℓ ⟨e + 1, by omega⟩).measurable)
  · simp only [hlt, ↓reduceIte, fwdEdge, he1, ↓reduceDIte]
    exact (g.measSkip _ (Nat.le_of_lt_succ (ℓ ⟨e, he1⟩).2)).comp
      (g.point d ℓ ⟨e, by omega⟩).measurable

theorem measurable_extR (d : ℕ) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) :
    Measurable fun xPlus : X => g.extR d xPlus kMid ℓR :=
  (g.measSkip _ (Nat.le_of_lt_succ kMid.2)).mul
    ((g.measurable_path d ℓR (firstRoot d)).comp (g.step kMid).measurable)

theorem measurable_extL (d : ℕ) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) :
    Measurable fun xMinus : X => g.extL d xMinus kMid ℓL :=
  ((g.measSkip _ (Nat.le_of_lt_succ kMid.2)).comp g.measFlip).mul
    ((g.measurable_path d ℓL (lastRoot d)).comp
      ((g.point d ℓL (lastRoot d)).symm.measurable.comp (g.step kMid).symm.measurable))

theorem measurable_pRight (d : ℕ) : Measurable (g.pRight d) := by
  classical
  refine Finset.measurable_sum Finset.univ fun kMid _ =>
    Finset.measurable_sum Finset.univ fun ℓR _ => ?_
  let fOR : (Root d → X) → Root d → X :=
    fun O => g.orb d ℓR (g.step kMid (O (lastRoot d)))
  have hfOR : Measurable fOR :=
    (g.measurable_orb d ℓR).comp ((g.step kMid).measurable.comp (measurable_pi_apply (lastRoot d)))
  have hS : MeasurableSet {O : Root d → X | g.validSub d (fOR O) ∧ g.diamOk (d + 1) (concatOrbit O (fOR O))} :=
    ((g.measurableSet_validSub d).preimage hfOR).inter
      ((g.measDiamOk (d + 1)).preimage (measurable_concatOrbit d measurable_id hfOR))
  have hf : Measurable fun O : Root d → X => g.extR d (O (lastRoot d)) kMid ℓR :=
    (g.measurable_extR d kMid ℓR).comp (measurable_pi_apply (lastRoot d))
  exact Measurable.ite hS hf measurable_const

theorem measurable_pLeft (d : ℕ) : Measurable (g.pLeft d) := by
  classical
  refine Finset.measurable_sum Finset.univ fun kMid _ =>
    Finset.measurable_sum Finset.univ fun ℓL _ => ?_
  let fOL : (Root d → X) → Root d → X :=
    fun O => g.orb d ℓL ((g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm (O (firstRoot d))))
  have hfOL : Measurable fOL :=
    (g.measurable_orb d ℓL).comp ((g.point d ℓL (lastRoot d)).symm.measurable.comp
      ((g.step kMid).symm.measurable.comp (measurable_pi_apply (firstRoot d))))
  have hS : MeasurableSet {O : Root d → X | g.validSub d (fOL O) ∧ g.diamOk (d + 1) (concatOrbit (fOL O) O)} :=
    ((g.measurableSet_validSub d).preimage hfOL).inter
      ((g.measDiamOk (d + 1)).preimage (measurable_concatOrbit d hfOL measurable_id))
  have hf : Measurable fun O : Root d → X => g.extL d (O (firstRoot d)) kMid ℓL :=
    (g.measurable_extL d kMid ℓL).comp (measurable_pi_apply (firstRoot d))
  exact Measurable.ite hS hf measurable_const

theorem measurable_contProb (d : ℕ) : Measurable (g.contProb d) := by
  classical
  exact Measurable.ite (g.measNoUTurn d)
    ((measurable_const.mul (g.measurable_pLeft d)).add (measurable_const.mul (g.measurable_pRight d)))
    measurable_const

theorem measurable_stopProb (d : Fin (D + 1)) : Measurable (g.stopProb d) := by
  unfold stopProb
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub (g.measurable_contProb d.1)

theorem measurable_gen (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (i : Root d) :
    Measurable fun z : X => g.gen d ℓ z i := by
  classical
  have hreach : Measurable fun z : X => if g.reach d.1 (g.orb d.1 ℓ z) then (1 : ℝ) else 0 :=
    Measurable.ite ((g.measurableSet_reach d.1).preimage (g.measurable_orb d.1 ℓ))
      measurable_const measurable_const
  have hstop : Measurable fun z : X => g.stopProb d (g.orb d.1 ℓ z) :=
    (g.measurable_stopProb d).comp (g.measurable_orb d.1 ℓ)
  exact ((measurable_const.mul (g.measurable_path d.1 ℓ i)).mul hreach).mul hstop

/-- Concrete `Stopped` instance for the shipped variable-depth stopped doubling tree. -/
def toStopped : Stopped μ D where
  L d := EdgeLabels K d
  fin _ := inferInstance
  H := g.H
  measH := g.measH
  point d := g.point d.1
  mp d := g.point_mp d.1
  gen d := g.gen d
  gen_nonneg d := g.gen_nonneg d

/-- **Obligation 3:** Full measurability of `toStopped.q` for every terminal tree label `a`. -/
theorem toStopped_q_measurable (a : g.toStopped.Lab) : Measurable (g.toStopped.q a) := by
  rcases a with ⟨d, ℓ, i, j⟩
  have hgen : Measurable fun z : X => g.toStopped.gen d ℓ z i := g.measurable_gen d ℓ i
  have hwt : ∀ k : Root d, Measurable fun z : X => g.toStopped.wt d ℓ z k := fun k =>
    (g.measH.comp (g.point d.1 ℓ k).measurable).neg.exp.mul (g.measurable_gen d ℓ k)
  have hsel : Measurable fun z : X => g.toStopped.sel d ℓ z i j :=
    measurable_nutsDoublingKernel_true d.1 (fun z => g.orb d.1 ℓ z)
      (fun z => g.toStopped.wt d ℓ z) hwt i j
  exact (hgen.mul hsel).comp (g.point d.1 ℓ i).symm.measurable

/-- Detailed balance of the shipped variable-depth stopped skipping-WALNUTS doubling tree. -/
theorem toStopped_detailed_balance (f h : X → ℝ≥0∞) (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-g.H x)) * (f x * g.toStopped.step h x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-g.H x)) * (h x * g.toStopped.step f x) ∂μ :=
  g.toStopped.detailed_balance g.toStopped_q_measurable f h hf hh

/-- Target-measure invariance of the shipped variable-depth stopped skipping-WALNUTS doubling tree. -/
theorem toStopped_invariant :
    IsInvariantOp (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-g.H x))) g.toStopped.step :=
  g.toStopped.invariant_withDensity g.toStopped_q_measurable g.gen_total

/-! ### Obligation 4: Exact `log_path` Ratio Matching `nuts.rs:6066-6088, 6140-6145`

Note on exact zero reverse error: if a coarser reverse trial `j < k` succeeds with exact `0`
energy error (`cont = 0`), Rust's `log_continue(0, tol) = -∞` sends `log_path` to `-∞` (yielding
zero weight `exp(-∞) = 0`), whereas Lean's total real logarithm satisfies `Real.log 0 = 0`. The
`hrev` hypothesis (`0 < skipMass` on the reverse edge) excludes exact-zero reverse continuation
from the finite-log identities below; the stopped-tree kernel `Stopped.wt` handles exact-zero
reverse mass directly with weight `0`. -/

/-- Single-edge skipping log continuation ratio (`log_reverse - log_forward` in `nuts.rs:6066-6088`),
where failed trials contribute `log 1 = 0`. -/
def edgeLogRatio (k : Fin (K + 1)) (x y : X) : ℝ :=
  ∑ j ∈ Finset.range k.1, (Real.log (cont δ g.t (g.flip y) j) - Real.log (cont δ g.t x j))

/-- Accumulated `log_path` from initial root `s` to vertex `i` along the orbit `O = g.orb d ℓ z`
(matching `next_log_path = ws.start.log_path + log_ratio` in `nuts.rs:6140`). -/
def orbitLogPath (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s i : Root d) : ℝ :=
  if s.1 ≤ i.1 then
    ∑ e ∈ Finset.Ico s.1 i.1,
      if he : e < 2 ^ d - 1 then
        g.edgeLogRatio (ℓ ⟨e, he⟩) (g.orb d ℓ z ⟨e, by omega⟩) (g.orb d ℓ z ⟨e + 1, by omega⟩)
      else 0
  else
    - ∑ e ∈ Finset.Ico i.1 s.1,
      if he : e < 2 ^ d - 1 then
        g.edgeLogRatio (ℓ ⟨e, he⟩) (g.orb d ℓ z ⟨e, by omega⟩) (g.orb d ℓ z ⟨e + 1, by omega⟩)
      else 0

theorem orbitLogPath_self (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s : Root d) :
    g.orbitLogPath d ℓ z s s = 0 := by
  simp [orbitLogPath]

/-- Rightward recurrence matching `next_log_path = start.log_path + log_ratio` (`nuts.rs:6140`). -/
theorem orbitLogPath_step_right (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s : Root d)
    (e : ℕ) (he : e + 1 < 2 ^ d) :
    g.orbitLogPath d ℓ z s ⟨e + 1, he⟩ =
      g.orbitLogPath d ℓ z s ⟨e, by omega⟩ +
        g.edgeLogRatio (ℓ ⟨e, by omega⟩)
          (g.orb d ℓ z ⟨e, by omega⟩) (g.orb d ℓ z ⟨e + 1, he⟩) := by
  have he' : e < 2 ^ d - 1 := by omega
  unfold orbitLogPath
  by_cases hs : s.1 ≤ e
  · have hs1 : s.1 ≤ e + 1 := by omega
    simp only [hs, hs1, ↓reduceIte]
    rw [Finset.sum_Ico_succ_top hs]
    simp only [he', ↓reduceDIte]
  · by_cases hs1 : s.1 ≤ e + 1
    · have hse : s.1 = e + 1 := by omega
      simp only [hs, hs1, ↓reduceIte]
      rw [hse, Finset.Ico_self, Finset.sum_empty, Nat.Ico_succ_singleton, Finset.sum_singleton]
      simp only [he', ↓reduceDIte]
      ring
    · simp only [hs, hs1, ↓reduceIte]
      have hlt : e + 1 ≤ s.1 := by omega
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ e) hlt,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      simp only [he', ↓reduceDIte]
      ring

/-- Exact `exp(orbitLogPath) = path(i) / path(s)` identity matching `nuts.rs:6066-6088, 6140-6145`. -/
theorem exp_orbitLogPath_eq_path_ratio (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s i : Root d)
    (ht : ∀ e (he : e < 2 ^ d - 1),
      let x := g.orb d ℓ z ⟨e, by omega⟩
      let y := g.orb d ℓ z ⟨e + 1, by omega⟩
      ∃ err, g.t (ℓ ⟨e, he⟩) x = some (g.flip y, err) ∧
        g.t (ℓ ⟨e, he⟩) (g.flip y) = some (x, err))
    (hfwd : ∀ e (he : e < 2 ^ d - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d ℓ z ⟨e, by omega⟩))
    (hrev : ∀ e (he : e < 2 ^ d - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d ℓ z ⟨e + 1, by omega⟩))) :
    Real.exp (g.orbitLogPath d ℓ z s i) = g.path d ℓ z i / g.path d ℓ z s := by
  have hpath_pos : ∀ r : Root d, 0 < g.path d ℓ z r := by
    intro r
    unfold path intervalRootedProb
    refine Finset.prod_pos fun e he => ?_
    have he1 : e < 2 ^ d - 1 := (Finset.mem_Ico.mp he).2
    by_cases hlt : e < r.1
    · simp only [hlt, ↓reduceIte, revEdge, he1, ↓reduceDIte]
      exact hrev e he1
    · simp only [hlt, ↓reduceIte, fwdEdge, he1, ↓reduceDIte]
      exact hfwd e he1
  have hedge : ∀ e (he : e < 2 ^ d - 1),
      Real.exp (g.edgeLogRatio (ℓ ⟨e, he⟩)
          (g.orb d ℓ z ⟨e, by omega⟩) (g.orb d ℓ z ⟨e + 1, by omega⟩)) =
        g.revEdge d ℓ z e / g.fwdEdge d ℓ z e := by
    intro e he
    obtain ⟨err, h1, h2⟩ := ht e he
    have hk : (ℓ ⟨e, he⟩).1 ≤ K := Nat.le_of_lt_succ (ℓ ⟨e, he⟩).2
    have hlog := skipMass_log_ratio δ g.t hk h1 h2 (hfwd e he) (hrev e he)
    have hpos_div : 0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d ℓ z ⟨e + 1, by omega⟩)) /
        skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d ℓ z ⟨e, by omega⟩) :=
      div_pos (hrev e he) (hfwd e he)
    unfold edgeLogRatio
    rw [← hlog, Real.exp_log hpos_div]
    simp [revEdge, fwdEdge, he]
  have hstep_path : ∀ e (he : e + 1 < 2 ^ d),
      g.path d ℓ z ⟨e + 1, he⟩ =
        g.path d ℓ z ⟨e, by omega⟩ * (g.revEdge d ℓ z e / g.fwdEdge d ℓ z e) := by
    intro e he
    have he1 : e < 2 ^ d - 1 := by omega
    have hstep := intervalRootedProb_step (g.fwdEdge d ℓ z) (g.revEdge d ℓ z) (Nat.zero_le e) he1
    have hfe : g.fwdEdge d ℓ z e ≠ 0 := by simp [fwdEdge, he1, (hfwd e he1).ne']
    unfold path
    rw [← mul_div_assoc, eq_div_iff hfe]
    exact hstep
  -- Prove by induction on `n = i.1` starting from `n = 0`, then compare with `s`
  have hfrom0 : ∀ n (hn : n < 2 ^ d),
      Real.exp (g.orbitLogPath d ℓ z s ⟨n, hn⟩) / Real.exp (g.orbitLogPath d ℓ z s (firstRoot d)) =
        g.path d ℓ z ⟨n, hn⟩ / g.path d ℓ z (firstRoot d) := by
    intro n hn
    induction n with
    | zero =>
      have h0 : (⟨0, hn⟩ : Root d) = firstRoot d := rfl
      rw [h0, div_self (Real.exp_pos _).ne', div_self (hpath_pos _).ne']
    | succ n ih =>
      have h1 := g.orbitLogPath_step_right d ℓ z s n hn
      have he1 : n < 2 ^ d - 1 := by omega
      rw [h1, Real.exp_add, mul_div_right_comm, ih (by omega), hedge n he1,
        hstep_path n hn, mul_div_right_comm]
  have hi := hfrom0 i.1 i.2
  have hs := hfrom0 s.1 s.2
  rw [g.orbitLogPath_self, Real.exp_zero] at hs
  have hexp0 : Real.exp (g.orbitLogPath d ℓ z s (firstRoot d)) ≠ 0 := (Real.exp_pos _).ne'
  have hp0 : g.path d ℓ z (firstRoot d) ≠ 0 := (hpath_pos _).ne'
  have hps : g.path d ℓ z s ≠ 0 := (hpath_pos s).ne'
  have h1 : Real.exp (g.orbitLogPath d ℓ z s i) =
      (g.path d ℓ z i / g.path d ℓ z (firstRoot d)) *
        Real.exp (g.orbitLogPath d ℓ z s (firstRoot d)) := by
    rwa [div_eq_iff hexp0] at hi
  have h2 : Real.exp (g.orbitLogPath d ℓ z s (firstRoot d)) =
      g.path d ℓ z (firstRoot d) / g.path d ℓ z s := by
    have := eq_div_iff hexp0 |>.mp hs.symm
    field_simp [hexp0, hp0, hps] at hs ⊢
    linarith
  rw [h1, h2]
  field_simp [hp0, hps]

/-- Exact logarithmic identity: `orbitLogPath = Real.log (path(i) / path(s))`. -/
theorem orbitLogPath_eq_log_path_ratio (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s i : Root d)
    (ht : ∀ e (he : e < 2 ^ d - 1),
      let x := g.orb d ℓ z ⟨e, by omega⟩
      let y := g.orb d ℓ z ⟨e + 1, by omega⟩
      ∃ err, g.t (ℓ ⟨e, he⟩) x = some (g.flip y, err) ∧
        g.t (ℓ ⟨e, he⟩) (g.flip y) = some (x, err))
    (hfwd : ∀ e (he : e < 2 ^ d - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d ℓ z ⟨e, by omega⟩))
    (hrev : ∀ e (he : e < 2 ^ d - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d ℓ z ⟨e + 1, by omega⟩))) :
    g.orbitLogPath d ℓ z s i = Real.log (g.path d ℓ z i / g.path d ℓ z s) := by
  rw [← g.exp_orbitLogPath_eq_path_ratio d ℓ z s i ht hfwd hrev, Real.log_exp]

/-- Exact unnormalized log-weight identity matching `log_w = -(H_i - H_s) + log_path` in
`nuts.rs:6141-6145`: the common root-invariant factor `2^(-d) · reach(O) · stop(O)` cancels. -/
theorem exp_logWeight_eq_wt_ratio (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (s i : Root d)
    (hreach : g.reach d.1 (g.orb d.1 ℓ z))
    (hstop : 0 < g.stopProb d (g.orb d.1 ℓ z))
    (ht : ∀ e (he : e < 2 ^ d.1 - 1),
      let x := g.orb d.1 ℓ z ⟨e, by omega⟩
      let y := g.orb d.1 ℓ z ⟨e + 1, by omega⟩
      ∃ err, g.t (ℓ ⟨e, he⟩) x = some (g.flip y, err) ∧
        g.t (ℓ ⟨e, he⟩) (g.flip y) = some (x, err))
    (hfwd : ∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d.1 ℓ z ⟨e, by omega⟩))
    (hrev : ∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d.1 ℓ z ⟨e + 1, by omega⟩))) :
    Real.exp (-(g.H (g.orb d.1 ℓ z i) - g.H (g.orb d.1 ℓ z s)) + g.orbitLogPath d.1 ℓ z s i) =
      g.toStopped.wt d ℓ z i / g.toStopped.wt d ℓ z s := by
  classical
  rw [Real.exp_add, g.exp_orbitLogPath_eq_path_ratio d.1 ℓ z s i ht hfwd hrev]
  have hcommon_pos : 0 < (2 : ℝ)⁻¹ ^ d.1 * g.stopProb d (g.orb d.1 ℓ z) :=
    mul_pos (by positivity) hstop
  have hcommon_ne : (2 : ℝ)⁻¹ ^ d.1 * g.stopProb d (g.orb d.1 ℓ z) ≠ 0 := hcommon_pos.ne'
  have hps : g.path d.1 ℓ z s ≠ 0 := by
    unfold path intervalRootedProb
    refine (Finset.prod_pos fun e he => ?_).ne'
    have he1 : e < 2 ^ d.1 - 1 := (Finset.mem_Ico.mp he).2
    by_cases hlt : e < s.1
    · simp only [hlt, ↓reduceIte, revEdge, he1, ↓reduceDIte]
      exact hrev e he1
    · simp only [hlt, ↓reduceIte, fwdEdge, he1, ↓reduceDIte]
      exact hfwd e he1
  have hexp : Real.exp (-(g.H (g.orb d.1 ℓ z i) - g.H (g.orb d.1 ℓ z s))) =
      Real.exp (-g.H (g.orb d.1 ℓ z i)) / Real.exp (-g.H (g.orb d.1 ℓ z s)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp]
  simp only [Stopped.wt, toStopped, gen, hreach, ↓reduceIte, mul_one, orb]
  have h1 : Real.exp (-g.H (g.point d.1 ℓ s z)) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : (2 : ℝ)⁻¹ ^ d.1 ≠ 0 := by positivity
  have h3 : g.stopProb d (fun j => g.point d.1 ℓ j z) ≠ 0 := hstop.ne'
  field_simp [h1, h2, h3, hps]

end Growth

end GrowthLaw

/-! ## Section 5: Concrete Total-Leapfrog End-to-End Instantiation on `ℝ^n × ℝ^n` -/

section ConcreteLeapfrog

variable {n : ℕ}

/-- Position-only total force with `grad = 0` outside the finite position domain `D_pos`. -/
def maskedForce (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (q : Fin n → ℝ) : Fin n → ℝ :=
  if q ∈ D_pos then -gradU q else 0

theorem measurable_maskedForce (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (hD : MeasurableSet D_pos) (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU) :
    Measurable (maskedForce D_pos gradU) :=
  Measurable.ite hD hgrad.neg measurable_const

/-- Single level-`k` micro-step `Verlet.leapfrog` with step size `h / 2^k`. -/
def leapfrogMicro (F : (Fin n → ℝ) → (Fin n → ℝ)) (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
  Verlet.leapfrog F im (h / (2 : ℝ) ^ k)

/-- Total level-`k` macro-step `(leapfrog F im (h / 2^k))^[2^k]`. -/
def leapfrogMacro (F : (Fin n → ℝ) → (Fin n → ℝ)) (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
  (leapfrogMicro F im h k)^[2 ^ k]

theorem leapfrogMicro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    MeasurePreserving (leapfrogMicro F im h k) (volume : Measure (Verlet.Phase (Fin n))) volume :=
  (Verlet.measurePreserving_kick F hF _).comp
    ((Verlet.measurePreserving_drift im _).comp (Verlet.measurePreserving_kick F hF _))

theorem leapfrogMacro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    MeasurePreserving (leapfrogMacro F im h k) (volume : Measure (Verlet.Phase (Fin n))) volume := by
  have hiter : ∀ m : ℕ, MeasurePreserving ((leapfrogMicro F im h k)^[m])
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
    intro m
    induction m with
    | zero => exact MeasurePreserving.id _
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp (leapfrogMicro_mp F hF im h k)
  exact hiter (2 ^ k)

theorem leapfrogMicro_rev (F : (Fin n → ℝ) → (Fin n → ℝ)) (im : Fin n → ℝ) (h : ℝ)
    (k : ℕ) (z : Verlet.Phase (Fin n)) :
    leapfrogMicro F im h k (Verlet.flip (leapfrogMicro F im h k z)) = Verlet.flip z := by
  have h1 := Verlet.step_reversible F im (h / (2 : ℝ) ^ k) z
  rw [← Verlet.flip_flip (leapfrogMicro F im h k (Verlet.flip (leapfrogMicro F im h k z)))]
  exact congrArg Verlet.flip h1

/-- Total volume-preserving, momentum-reversible `MeasurableEquiv` for the level-`k` leapfrog macro-step. -/
def leapfrogMacroEquiv (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (im : Fin n → ℝ) (h : ℝ) (k : ℕ) : Verlet.Phase (Fin n) ≃ᵐ Verlet.Phase (Fin n) where
  toFun := leapfrogMacro F im h k
  invFun z := Verlet.flip (leapfrogMacro F im h k (Verlet.flip z))
  left_inv z := by
    have hr := Verlet.iterate_reversible F im (h / (2 : ℝ) ^ k) (2 ^ k) (Verlet.flip z)
    have hinv : Verlet.flip (leapfrogMacro F im h k (Verlet.flip (leapfrogMacro F im h k z))) = z :=
      Verlet.iterate_reversible F im (h / (2 : ℝ) ^ k) (2 ^ k) z
    have hstep : leapfrogMacro F im h k (Verlet.flip (leapfrogMacro F im h k z)) = Verlet.flip z := by
      rw [← Verlet.flip_flip (leapfrogMacro F im h k _), hinv]
    -- Use `invFun ∘ toFun = id` via `flip ∘ Φ ∘ flip ∘ Φ = id`:
    exact Verlet.iterate_reversible F im (h / (2 : ℝ) ^ k) (2 ^ k) z
  right_inv z := by
    have h1 := Verlet.iterate_reversible F im (h / (2 : ℝ) ^ k) (2 ^ k) (Verlet.flip z)
    unfold leapfrogMacro leapfrogMicro
    simpa [Verlet.flip_flip] using congrArg Verlet.flip h1
  measurable_toFun := (leapfrogMacro_mp F hF im h k).measurable
  measurable_invFun := Verlet.measurePreserving_flip.measurable.comp
    ((leapfrogMacro_mp F hF im h k).measurable.comp Verlet.measurePreserving_flip.measurable)

theorem leapfrogMacroEquiv_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    MeasurePreserving (leapfrogMacroEquiv F hF im h k)
      (volume : Measure (Verlet.Phase (Fin n))) volume :=
  leapfrogMacro_mp F hF im h k

/-- Canonical diagonal-metric Hamiltonian `H(q, p) = U(q) + ½ ∑_i im_i · p_i²`. -/
def leapfrogHam (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ) (z : Verlet.Phase (Fin n)) : ℝ :=
  U z.1 + (1 / 2 : ℝ) * ∑ i : Fin n, im i * (z.2 i) ^ 2

theorem leapfrogHam_flip (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ) (z : Verlet.Phase (Fin n)) :
    leapfrogHam U im (Verlet.flip z) = leapfrogHam U im z := by
  simp [leapfrogHam, Verlet.flip]

theorem measurable_leapfrogHam (U : (Fin n → ℝ) → ℝ) (hU : Measurable U) (im : Fin n → ℝ) :
    Measurable (leapfrogHam U im) := by
  unfold leapfrogHam
  refine (hU.comp measurable_fst).add (measurable_const.mul ?_)
  refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => ?_
  exact measurable_const.mul (((measurable_pi_apply i).comp measurable_snd).pow_const 2)

/-- Concrete skipping trials on `ℝ^n × ℝ^n` using `maskedForce D_pos gradU` and finite domain `D_fin`. -/
def leapfrogTrials (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ))
    (im : Fin n → ℝ) (h : ℝ) : Trials (Verlet.Phase (Fin n)) :=
  trials (· ∈ D_fin) Verlet.flip (leapfrogMicro (maskedForce D_pos gradU) im h) (leapfrogHam U im)

/-- Concrete 1-step `Law` instance on `ℝ^n × ℝ^n` with Lebesgue reference measure. -/
theorem leapfrogLaw (K : ℕ) (δ : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (hDfin : MeasurableSet D_fin) (hDfin_flip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) :
    Law (volume : Measure (Verlet.Phase (Fin n))) K δ
      (leapfrogTrials D_pos D_fin U gradU im h) (leapfrogHam U im) := by
  have hF : Measurable (maskedForce D_pos gradU) :=
    measurable_maskedForce D_pos hDpos gradU hgrad
  have hφ : ∀ k, Measurable (leapfrogMicro (maskedForce D_pos gradU) im h k) :=
    fun k => (leapfrogMicro_mp _ hF im h k).measurable
  have hH : Measurable (leapfrogHam U im) := measurable_leapfrogHam U hU im
  have hinv : ∀ k ≤ K, ∀ x y e,
      leapfrogTrials D_pos D_fin U gradU im h k x = some (y, e) →
      leapfrogTrials D_pos D_fin U gradU im h k y = some (x, e) := fun k _ x y e ht =>
    trials_inverse (· ∈ D_fin) Verlet.flip _ (leapfrogHam U im)
      Verlet.flip_flip hDfin_flip (leapfrogHam_flip U im) (leapfrogMicro_rev _ im h) k x y e ht
  refine ⟨hinv, ?_, ?_, ?_, hH⟩
  · intro k _ x y e ht
    simp only [leapfrogTrials, trials, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨w, _, rfl, rfl⟩ := ht
    rw [leapfrogHam_flip]
  · intro k hk
    let S : Set (Verlet.Phase (Fin n)) := {z | (leapfrogTrials D_pos D_fin U gradU im h k z).isSome}
    let Φ : Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
      fun z => Verlet.flip (leapfrogMacro (maskedForce D_pos gradU) im h k z)
    have hS : MeasurableSet S :=
      measurableSet_trials_isSome (· ∈ D_fin) hDfin Verlet.flip _ hφ (leapfrogHam U im) k
    have hΦmp : MeasurePreserving Φ volume volume :=
      Verlet.measurePreserving_flip.comp (leapfrogMacro_mp _ hF im h k)
    refine endpoint_mp _ k Φ hΦmp S hS ?_ ?_ ?_
    · intro x hx
      have hrun : (run (· ∈ D_fin) (leapfrogMicro (maskedForce D_pos gradU) im h k) (2 ^ k) x).isSome := by
        simpa [S, leapfrogTrials, trials] using hx
      have hval : run (· ∈ D_fin) (leapfrogMicro (maskedForce D_pos gradU) im h k) (2 ^ k) x =
          some (leapfrogMacro (maskedForce D_pos gradU) im h k x) :=
        (run_eq_some _ _ _ _ _).mpr ⟨rfl, (run_isSome_iff _ _ _ _).mp hrun⟩
      simp [endpoint, leapfrogTrials, trials, hval, Φ]
    · intro x hx
      have hnone : leapfrogTrials D_pos D_fin U gradU im h k x = none :=
        Option.not_isSome_iff_eq_none.mp hx
      simp [endpoint, hnone]
    · intro x
      have hΦinv : Φ (Φ x) = x := Verlet.iterate_reversible _ im (h / (2 : ℝ) ^ k) (2 ^ k) x
      constructor
      · intro hΦx
        dsimp only [S] at hΦx
        rw [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hΦx
        obtain ⟨⟨y, e⟩, hy⟩ := hΦx
        have hrun : run (· ∈ D_fin) (leapfrogMicro (maskedForce D_pos gradU) im h k) (2 ^ k) (Φ x) =
            some (leapfrogMacro (maskedForce D_pos gradU) im h k (Φ x)) :=
          (run_eq_some _ _ _ _ _).mpr ⟨rfl, by
            simp only [leapfrogTrials, trials, Option.map_eq_some_iff] at hy
            obtain ⟨w, hw, _⟩ := hy
            exact ((run_eq_some _ _ _ _ _).mp hw).2⟩
        have hy_eq : y = x := by
          simp only [leapfrogTrials, trials, hrun, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hy
          rw [← hy.1]
          exact hΦinv
        rw [hy_eq] at hy
        have hback := hinv k hk (Φ x) x e hy
        simp [S, hback]
      · intro hx
        dsimp only [S] at hx
        rw [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hx
        obtain ⟨⟨y, e⟩, hy⟩ := hx
        have hrun : run (· ∈ D_fin) (leapfrogMicro (maskedForce D_pos gradU) im h k) (2 ^ k) x =
            some (leapfrogMacro (maskedForce D_pos gradU) im h k x) :=
          (run_eq_some _ _ _ _ _).mpr ⟨rfl, by
            simp only [leapfrogTrials, trials, Option.map_eq_some_iff] at hy
            obtain ⟨w, hw, _⟩ := hy
            exact ((run_eq_some _ _ _ _ _).mp hw).2⟩
        have hy_eq : y = Φ x := by
          simp only [leapfrogTrials, trials, hrun, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hy
          exact hy.1.symm
        subst hy_eq
        have hback := hinv k hk x (Φ x) e hy
        simp [S, hback]
  · intro k hk
    exact measurable_skipMass_trials K δ (· ∈ D_fin) hDfin Verlet.flip _ hφ (leapfrogHam U im) hH hk

/-- Shipped U-turn predicate on a depth-`d` phase-space orbit (`nuts.rs:6279, 6420-6428`):
`True` at depth `0`, and `mergedNoUTurn (Matrix.diagonal im) (decide (1 ≤ d))` on the left and
right halves at depth `d + 1`. -/
def shippedNoUTurn (im : Fin n → ℝ) : ∀ d, (Root d → Verlet.Phase (Fin n)) → Prop
  | 0, _ => True
  | d + 1, O =>
      let OL := leftHalf O
      let OR := rightHalf O
      let pSumL : Vec n := fun j => ∑ k : Root d, (OL k).2 j
      let pSumR : Vec n := fun j => ∑ k : Root d, (OR k).2 j
      mergedNoUTurn (Matrix.diagonal im) (decide (1 ≤ d))
        (OL (firstRoot d)).2 (OL (lastRoot d)).2 pSumL
        (OR (firstRoot d)).2 (OR (lastRoot d)).2 pSumR

theorem measurableSet_orbitEnergyGuard (H : Verlet.Phase (Fin n) → ℝ) (hH : Measurable H)
    (maxDeltaH : ℝ) (d : ℕ) :
    MeasurableSet {O : Root d → Verlet.Phase (Fin n) |
      orbitEnergyGuard (fun i => H (O i)) maxDeltaH} := by
  have heq : {O : Root d → Verlet.Phase (Fin n) |
      orbitEnergyGuard (fun i => H (O i)) maxDeltaH} =
      (⋂ i : Root d, ⋂ j : Root d, {O | H (O i) - H (O j) ≤ maxDeltaH}) ∩
      (⋂ i : Fin (2 ^ d - 1),
        {O | |H (O ⟨i.1 + 1, by have := i.2; omega⟩) - H (O ⟨i.1, by have := i.2; omega⟩)| ≤ maxDeltaH}) := by
    ext O
    simp only [Set.mem_ofPred_eq, orbitEnergyGuard, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr Iff.rfl ⟨fun h i => h i.1 (by have := i.2; omega), fun h i hi => h ⟨i, by omega⟩⟩
  rw [heq]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => ?_)
  · exact measurableSet_le
      ((hH.comp (measurable_pi_apply i)).sub (hH.comp (measurable_pi_apply j)))
      measurable_const
  · exact measurableSet_le
      (continuous_abs.measurable.comp
        ((hH.comp (measurable_pi_apply (⟨i.1 + 1, by have := i.2; omega⟩ : Root d))).sub
         (hH.comp (measurable_pi_apply (⟨i.1, by have := i.2; omega⟩ : Root d)))))
      measurable_const

theorem measurableSet_shippedNoUTurn (im : Fin n → ℝ) (d : ℕ) :
    MeasurableSet {O : Root d → Verlet.Phase (Fin n) | shippedNoUTurn im d O} := by
  cases d with
  | zero => simp [shippedNoUTurn]
  | succ d =>
    have hdot : ∀ (f g : (Root (d + 1) → Verlet.Phase (Fin n)) → Vec n),
        (∀ j, Measurable fun O => f O j) → (∀ j, Measurable fun O => g O j) →
        MeasurableSet {O | 0 ≤ vecDot (f O) (Matrix.diagonal im *ᵥ g O)} := by
      intro f g hf hg
      have hmeas : Measurable fun O => vecDot (f O) (Matrix.diagonal im *ᵥ g O) := by
        unfold vecDot
        refine Finset.measurable_sum Finset.univ fun j _ => ?_
        simp only [Matrix.mulVec_diagonal]
        exact (hf j).mul (measurable_const.mul (hg j))
      exact measurableSet_le measurable_const hmeas
    have hnoU : ∀ (rho pM pP : (Root (d + 1) → Verlet.Phase (Fin n)) → Vec n),
        (∀ j, Measurable fun O => rho O j) →
        (∀ j, Measurable fun O => pM O j) →
        (∀ j, Measurable fun O => pP O j) →
        MeasurableSet {O | noUTurnRho (Matrix.diagonal im) (rho O) (pM O) (pP O)} := by
      intro rho pM pP hr hm hp
      exact (hdot rho pM hr hm).inter (hdot rho pP hr hp)
    have hcoord (k : Root (d + 1)) (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) => (O k).2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply k))
    have hpSumL (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) =>
          ∑ k : Root d, (leftHalf O k).2 j :=
      Finset.measurable_sum Finset.univ fun k _ => hcoord (leftIdx d k) j
    have hpSumR (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) =>
          ∑ k : Root d, (rightHalf O k).2 j :=
      Finset.measurable_sum Finset.univ fun k _ => hcoord (rightIdx d k) j
    have hmain := hnoU
      (fun O => (fun j => ∑ k : Root d, (leftHalf O k).2 j) +
                (fun j => ∑ k : Root d, (rightHalf O k).2 j))
      (fun O => (leftHalf O (firstRoot d)).2)
      (fun O => (rightHalf O (lastRoot d)).2)
      (fun j => (hpSumL j).add (hpSumR j))
      (fun j => hcoord (leftIdx d (firstRoot d)) j)
      (fun j => hcoord (rightIdx d (lastRoot d)) j)
    have hcross1 := hnoU
      (fun O => (fun j => ∑ k : Root d, (leftHalf O k).2 j) + (rightHalf O (firstRoot d)).2)
      (fun O => (leftHalf O (firstRoot d)).2)
      (fun O => (rightHalf O (firstRoot d)).2)
      (fun j => (hpSumL j).add (hcoord (rightIdx d (firstRoot d)) j))
      (fun j => hcoord (leftIdx d (firstRoot d)) j)
      (fun j => hcoord (rightIdx d (firstRoot d)) j)
    have hcross2 := hnoU
      (fun O => (leftHalf O (lastRoot d)).2 + (fun j => ∑ k : Root d, (rightHalf O k).2 j))
      (fun O => (leftHalf O (lastRoot d)).2)
      (fun O => (rightHalf O (lastRoot d)).2)
      (fun j => (hcoord (leftIdx d (lastRoot d)) j).add (hpSumR j))
      (fun j => hcoord (leftIdx d (lastRoot d)) j)
      (fun j => hcoord (rightIdx d (lastRoot d)) j)
    by_cases h1 : 1 ≤ d
    · have heq : {O : Root (d + 1) → Verlet.Phase (Fin n) | shippedNoUTurn im (d + 1) O} =
          {O | noUTurnRho (Matrix.diagonal im)
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) +
             (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (firstRoot d)).2 (rightHalf O (lastRoot d)).2} ∩
          ({O | noUTurnRho (Matrix.diagonal im)
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) + (rightHalf O (firstRoot d)).2)
            (leftHalf O (firstRoot d)).2 (rightHalf O (firstRoot d)).2} ∩
          {O | noUTurnRho (Matrix.diagonal im)
            ((leftHalf O (lastRoot d)).2 + (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (lastRoot d)).2 (rightHalf O (lastRoot d)).2}) := by
        ext O
        simp [shippedNoUTurn, mergedNoUTurn, h1]
      rw [heq]
      exact hmain.inter (hcross1.inter hcross2)
    · have heq : {O : Root (d + 1) → Verlet.Phase (Fin n) | shippedNoUTurn im (d + 1) O} =
          {O | noUTurnRho (Matrix.diagonal im)
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) +
             (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (firstRoot d)).2 (rightHalf O (lastRoot d)).2} := by
        ext O
        simp [shippedNoUTurn, mergedNoUTurn, h1]
      rw [heq]
      exact hmain

/-- Concrete `Growth` instance for the shipped randomized skipping WALNUTS doubling tree on
`ℝ^n × ℝ^n` with total masked-force leapfrog dynamics, `orbitEnergyGuard`, and `mergedNoUTurn`. -/
def leapfrogGrowth (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) :
    Growth (volume : Measure (Verlet.Phase (Fin n))) D K δ where
  H := leapfrogHam U im
  measH := measurable_leapfrogHam U hU im
  flip := Verlet.flip
  measFlip := Verlet.measurePreserving_flip.measurable
  step k := leapfrogMacroEquiv (maskedForce D_pos gradU)
    (measurable_maskedForce D_pos hDpos gradU hgrad) im h k.1
  stepMP k := leapfrogMacroEquiv_mp (maskedForce D_pos gradU)
    (measurable_maskedForce D_pos hDpos gradU hgrad) im h k.1
  t := leapfrogTrials D_pos D_fin U gradU im h
  measSkip _ hk :=
    measurable_skipMass_trials K δ (· ∈ D_fin) hDfin Verlet.flip _
      (fun j => (leapfrogMicro_mp _ (measurable_maskedForce D_pos hDpos gradU hgrad) im h j).measurable)
      (leapfrogHam U im) (measurable_leapfrogHam U hU im) hk
  diamOk _ O := orbitEnergyGuard (fun i => leapfrogHam U im (O i)) maxDeltaH
  measDiamOk d := measurableSet_orbitEnergyGuard (leapfrogHam U im) (measurable_leapfrogHam U hU im) maxDeltaH d
  noUTurn := shippedNoUTurn im
  noUTurn_zero _ := trivial
  measNoUTurn := measurableSet_shippedNoUTurn im

/-- Concrete `Stopped` kernel for the shipped variable-depth skipping WALNUTS doubling tree on `ℝ^n × ℝ^n`. -/
def leapfrogStopped (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) :
    Stopped (volume : Measure (Verlet.Phase (Fin n))) D :=
  (leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h).toStopped

/-- Any depth `d ≥ 1` orbit touching outside the flip-symmetric finite domain `D_fin` receives
exact generation probability `gen = 0`. -/
theorem leapfrogStopped_gen_eq_zero_of_outside (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (hDfin : MeasurableSet D_fin) (hDfin_flip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ)
    (d : Fin (D + 1)) (hd : 1 ≤ d.1) (ℓ : EdgeLabels K d) (z : Verlet.Phase (Fin n))
    (i v : Root d)
    (hout : (leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h).orb d.1 ℓ z v ∉ D_fin) :
    (leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h).gen d ℓ z i = 0 := by
  let g := leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
  have hpath0 : g.path d.1 ℓ z i = 0 := by
    unfold Growth.path intervalRootedProb
    have h2 : 2 ≤ 2 ^ d.1 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d.1 := Nat.pow_le_pow_right (by norm_num) hd
    -- Choose an incident edge `e ∈ [0, 2^d - 1)` adjacent to vertex `v`.
    have hedge_zero : ∀ (e : ℕ) (he : e < 2 ^ d.1 - 1),
        (g.orb d.1 ℓ z ⟨e, by omega⟩ ∉ D_fin ∨ g.orb d.1 ℓ z ⟨e + 1, by omega⟩ ∉ D_fin) →
        (if e < i.1 then g.revEdge d.1 ℓ z e else g.fwdEdge d.1 ℓ z e) = 0 := by
      intro e he hbad
      let k := (ℓ ⟨e, he⟩).1
      let x := g.orb d.1 ℓ z ⟨e, by omega⟩
      let y := g.orb d.1 ℓ z ⟨e + 1, by omega⟩
      have hxy : leapfrogMacro (maskedForce D_pos gradU) im h k x = y := rfl
      have hyx : leapfrogMacro (maskedForce D_pos gradU) im h k (Verlet.flip y) = Verlet.flip x := by
        rw [← hxy]
        have hr := Verlet.iterate_reversible (maskedForce D_pos gradU) im (h / (2 : ℝ) ^ k) (2 ^ k) x
        rw [← Verlet.flip_flip (leapfrogMacro _ im h k (Verlet.flip (leapfrogMacro _ im h k x)))]
        exact congrArg Verlet.flip hr
      have hnone_x : g.t k x = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hs
        have hrun : ∀ m ≤ 2 ^ k, (leapfrogMicro (maskedForce D_pos gradU) im h k)^[m] x ∈ D_fin :=
          (run_isSome_iff _ _ _ _).mp (by simpa [g, leapfrogGrowth, leapfrogTrials, trials] using hs)
        rcases hbad with hbx | hby
        · exact hbx (hrun 0 (Nat.zero_le _))
        · exact hby (by change y ∈ D_fin; rw [← hxy]; exact hrun (2 ^ k) le_rfl)
      have hnone_y : g.t k (Verlet.flip y) = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hs
        have hrun : ∀ m ≤ 2 ^ k,
            (leapfrogMicro (maskedForce D_pos gradU) im h k)^[m] (Verlet.flip y) ∈ D_fin :=
          (run_isSome_iff _ _ _ _).mp (by simpa [g, leapfrogGrowth, leapfrogTrials, trials] using hs)
        rcases hbad with hbx | hby
        · exact hbx ((hDfin_flip x).mp (by rw [← hyx]; exact hrun (2 ^ k) le_rfl))
        · exact hby ((hDfin_flip y).mp (hrun 0 (Nat.zero_le _)))
      by_cases hlt : e < i.1
      · have hflip : g.flip = Verlet.flip := rfl
        simp only [hlt, ↓reduceIte, Growth.revEdge, he, ↓reduceDIte, hflip, skipMass]
        change (if (g.t k (Verlet.flip y)).isSome then _ else 0) = 0
        simp [hnone_y]
      · simp only [hlt, ↓reduceIte, Growth.fwdEdge, he, ↓reduceDIte, skipMass]
        change (if (g.t k x).isSome then _ else 0) = 0
        simp [hnone_x]
    by_cases hv : v.1 < 2 ^ d.1 - 1
    · exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hv⟩)
        (hedge_zero v.1 hv (Or.inl (by simpa using hout)))
    · have hv_eq : v.1 = 2 ^ d.1 - 1 := by have := v.2; omega
      have he : 2 ^ d.1 - 2 < 2 ^ d.1 - 1 := by omega
      have hv' : (⟨(2 ^ d.1 - 2) + 1, by omega⟩ : Root d.1) = v := by ext; dsimp; omega
      exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨Nat.zero_le _, he⟩)
        (hedge_zero (2 ^ d.1 - 2) he (Or.inr (by simpa [hv'] using hout)))
  simp [leapfrogStopped, Growth.toStopped, Growth.gen, g, hpath0]

/-- **Headline End-to-End Detailed Balance Theorem on `ℝ^n × ℝ^n`** for the shipped randomized
skipping WALNUTS variable-depth stopped doubling tree. -/
theorem leapfrog_stopped_detailed_balance (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ)
    (f g : Verlet.Phase (Fin n) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    (∫⁻ z, ENNReal.ofReal (Real.exp (-leapfrogHam U im z)) * (f z * s.step g z) ∂volume) =
    ∫⁻ z, ENNReal.ofReal (Real.exp (-leapfrogHam U im z)) * (g z * s.step f z) ∂volume :=
  (leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h).toStopped_detailed_balance
    f g hf hg

/-- **Headline End-to-End Target-Measure Invariance Theorem on `ℝ^n × ℝ^n`** for the shipped
randomized skipping WALNUTS variable-depth stopped doubling tree. -/
theorem leapfrog_stopped_invariant (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    IsInvariantOp
      ((volume : Measure (Verlet.Phase (Fin n))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-leapfrogHam U im z)))
      s.step :=
  (leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h).toStopped_invariant

/-- Abstract position-marginal invariance for any `Stopped` kernel on `ℝ^n × ℝ^n` whose
Hamiltonian separates as `H(q, p) = U(q) + K_kin(p)`. -/
theorem stopped_marginal_invariant_of_separable {D : ℕ}
    (s : Stopped (volume : Measure (Verlet.Phase (Fin n))) D)
    (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (Kkin : (Fin n → ℝ) → ℝ) (hKkin : Measurable Kkin)
    (hH : ∀ qp : Verlet.Phase (Fin n), s.H qp = U qp.1 + Kkin qp.2)
    (c : ℝ) (hc : 0 < c)
    (μp : Measure (Fin n → ℝ))
    (hμp : μp = (volume : Measure (Fin n → ℝ)).withDensity
      fun p => ENNReal.ofReal (c * Real.exp (-Kkin p)))
    (hprob : ∫⁻ p, ENNReal.ofReal (c * Real.exp (-Kkin p)) ∂(volume : Measure (Fin n → ℝ)) = 1) :
    IsInvariantOp
      ((volume : Measure (Fin n → ℝ)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q)))
      (nutsMarginalExpect μp s.step) := by
  intro f hf
  let ρq : (Fin n → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-U q))
  let ρp : (Fin n → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (c * Real.exp (-Kkin p))
  have hρq : Measurable ρq := hU.neg.exp.ennreal_ofReal
  have hρp : Measurable ρp := (measurable_const.mul hKkin.neg.exp).ennreal_ofReal
  have hstep_meas : Measurable (s.step (fun qp => f qp.1)) :=
    s.step_meas mq (hf.comp measurable_fst)
  have hstep_q : ∀ q : Fin n → ℝ, Measurable fun p : Fin n → ℝ => s.step (fun qp => f qp.1) (q, p) :=
    fun q => hstep_meas.comp (measurable_const.prodMk measurable_id)
  have hmarg_eq : nutsMarginalExpect μp s.step f =
      fun q => ∫⁻ p, ρp p * s.step (fun qp => f qp.1) (q, p) ∂volume := by
    funext q
    unfold nutsMarginalExpect
    rw [hμp, lintegral_withDensity_eq_lintegral_mul _ hρp (hstep_q q)]
    rfl
  have hmarg_meas : Measurable (nutsMarginalExpect μp s.step f) := by
    rw [hmarg_eq]
    have hprod : Measurable fun qp : Verlet.Phase (Fin n) => ρp qp.2 * s.step (fun x => f x.1) qp :=
      (hρp.comp measurable_snd).mul hstep_meas
    exact hprod.lintegral_prod_right'
  have hfactor : ∀ qp : Verlet.Phase (Fin n),
      ρq qp.1 * ρp qp.2 = ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-s.H qp)) := by
    intro qp
    simp only [ρq, ρp, hH]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [neg_add, Real.exp_add]
    ring
  rw [lintegral_withDensity_eq_lintegral_mul _ hρq hmarg_meas,
    lintegral_withDensity_eq_lintegral_mul _ hρq hf]
  have hlhs :
      ∫⁻ q, ρq q * nutsMarginalExpect μp s.step f q ∂volume =
        ENNReal.ofReal c *
          ∫⁻ qp, ENNReal.ofReal (Real.exp (-s.H qp)) *
            s.step (fun x => f x.1) qp ∂(volume : Measure (Verlet.Phase (Fin n))) := by
    calc
      ∫⁻ q, ρq q * nutsMarginalExpect μp s.step f q ∂volume
        = ∫⁻ q, ∫⁻ p, (ρq q * ρp p) * s.step (fun x => f x.1) (q, p) ∂volume ∂volume := by
          refine lintegral_congr fun q => ?_
          rw [hmarg_eq]
          dsimp only
          have hm : Measurable fun p : Fin n → ℝ => ρp p * s.step (fun x => f x.1) (q, p) :=
            hρp.mul (hstep_q q)
          rw [← lintegral_const_mul _ hm]
          refine lintegral_congr fun p => ?_
          rw [mul_assoc]
      _ = ∫⁻ qp, (ρq qp.1 * ρp qp.2) * s.step (fun x => f x.1) qp ∂(volume.prod volume) :=
          (lintegral_prod _ (((hρq.comp measurable_fst).mul (hρp.comp measurable_snd)).mul
            hstep_meas).aemeasurable).symm
      _ = ∫⁻ qp, ENNReal.ofReal c *
            (ENNReal.ofReal (Real.exp (-s.H qp)) * s.step (fun x => f x.1) qp)
            ∂(volume : Measure (Verlet.Phase (Fin n))) := by
          refine lintegral_congr fun qp => ?_
          rw [hfactor qp, mul_assoc]
      _ = ENNReal.ofReal c *
            ∫⁻ qp, ENNReal.ofReal (Real.exp (-s.H qp)) *
              s.step (fun x => f x.1) qp ∂(volume : Measure (Verlet.Phase (Fin n))) :=
          lintegral_const_mul _ (s.measH.neg.exp.ennreal_ofReal.mul hstep_meas)
  have hrhs :
      ∫⁻ q, ρq q * f q ∂volume =
        ENNReal.ofReal c *
          ∫⁻ qp, ENNReal.ofReal (Real.exp (-s.H qp)) * f qp.1
            ∂(volume : Measure (Verlet.Phase (Fin n))) := by
    calc
      ∫⁻ q, ρq q * f q ∂volume
        = ∫⁻ q, (ρq q * f q) * ∫⁻ p, ρp p ∂volume ∂volume := by simp [ρp, hprob]
      _ = ∫⁻ q, ∫⁻ p, (ρq q * ρp p) * f q ∂volume ∂volume := by
          refine lintegral_congr fun q => ?_
          rw [← lintegral_const_mul _ hρp]
          refine lintegral_congr fun p => ?_
          ring
      _ = ∫⁻ qp, (ρq qp.1 * ρp qp.2) * f qp.1 ∂(volume.prod volume) :=
          (lintegral_prod _ (((hρq.comp measurable_fst).mul (hρp.comp measurable_snd)).mul
            (hf.comp measurable_fst)).aemeasurable).symm
      _ = ∫⁻ qp, ENNReal.ofReal c *
            (ENNReal.ofReal (Real.exp (-s.H qp)) * f qp.1)
            ∂(volume : Measure (Verlet.Phase (Fin n))) := by
          refine lintegral_congr fun qp => ?_
          rw [hfactor qp, mul_assoc]
      _ = ENNReal.ofReal c *
            ∫⁻ qp, ENNReal.ofReal (Real.exp (-s.H qp)) * f qp.1
            ∂(volume : Measure (Verlet.Phase (Fin n))) :=
          lintegral_const_mul _ (s.measH.neg.exp.ennreal_ofReal.mul (hf.comp measurable_fst))
  change (∫⁻ q, ρq q * nutsMarginalExpect μp s.step f q ∂volume) = ∫⁻ q, ρq q * f q ∂volume
  rw [hlhs, hrhs]
  exact congrArg (ENNReal.ofReal c * ·)
    (s.invariant mq total (fun qp => f qp.1) (hf.comp measurable_fst))

/-- **Position-Marginal Invariance** after independent Gaussian momentum refresh `p ~ μp` with
normalizer `c > 0` matching diagonal kinetic energy `½ ∑_i im_i · p_i²`.
The normalization hypothesis `hprob` is explicitly discharged for `im = fun _ => 1` in
`leapfrog_stopped_stdGauss_marginal_invariant` and is satisfiable for any strictly positive
diagonal `∀ i, 0 < im i`. -/
theorem leapfrog_stopped_marginal_invariant (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ)
    (c : ℝ) (hc : 0 < c)
    (μp : Measure (Fin n → ℝ))
    (hμp : μp = (volume : Measure (Fin n → ℝ)).withDensity
      fun p => ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, im i * (p i) ^ 2))))
    (hprob : ∫⁻ p, ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, im i * (p i) ^ 2)))
      ∂(volume : Measure (Fin n → ℝ)) = 1) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    IsInvariantOp
      ((volume : Measure (Fin n → ℝ)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q)))
      (nutsMarginalExpect μp s.step) :=
  let g := leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
  stopped_marginal_invariant_of_separable g.toStopped g.toStopped_q_measurable g.gen_total
    U hU (fun p => (1 / 2 : ℝ) * ∑ i : Fin n, im i * (p i) ^ 2)
    (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).pow_const 2)))
    (fun _ => rfl) c hc μp hμp hprob

/-- Specialization of `leapfrog_stopped_marginal_invariant` to standard Gaussian momentum
refresh `p ~ stdGaussMeasure n` (`im = fun _ => 1`). -/
theorem leapfrog_stopped_stdGauss_marginal_invariant (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU) (h : ℝ) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad (fun _ => 1) h
    IsInvariantOp
      ((volume : Measure (Fin n → ℝ)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q)))
      (nutsMarginalExpect (stdGaussMeasure n) s.step) := by
  have hc : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdens : (fun p : Fin n → ℝ =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, (1 : ℝ) * (p i) ^ 2)))) =
      fun p : Fin n → ℝ => ENNReal.ofReal (gaussStd n p) := by
    funext p
    congr 1
    unfold gaussStd sqn
    congr 2
    simp only [one_mul]
    ring
  refine leapfrog_stopped_marginal_invariant D K δ maxDeltaH D_pos hDpos D_fin hDfin
    U hU gradU hgrad (fun _ => 1) h ((2 * Real.pi) ^ (-(n : ℝ) / 2)) hc (stdGaussMeasure n) ?_ ?_
  · rw [hdens]
    rfl
  · rw [hdens]
    exact Normalization.lintegral_gaussStd n

/-! ### Headline Restricted-Support Target Invariance (`exp(-H) · 1_{D_fin}` & `exp(-U) · 1_{D_pos}`) -/

/-- **Headline Restricted-Support Phase-Space Invariance on `D_fin`:**
For any flip-symmetric measurable finite domain `D_fin`, positive-mass orbits never cross the
boundary of `D_fin`, so the shipped variable-depth stopped skipping-WALNUTS doubling tree leaves
the restricted target `(volume.withDensity (exp (-H))).restrict D_fin` invariant.
(Matching Rust's masked-force evaluation further pairs `D_fin` with `∀ z ∈ D_fin, z.1 ∈ D_pos`.) -/
theorem leapfrog_stopped_invariant_restrict (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    IsInvariantOp
      (((volume : Measure (Verlet.Phase (Fin n))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-leapfrogHam U im z))).restrict D_fin) s.step := by
  intro s
  let g := leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
  refine Stopped.invariant_restrict g.toStopped g.toStopped_q_measurable g.gen_total D_fin hDfin ?_
  intro d l z i j hne
  by_cases hd : 1 ≤ d.1
  · have key : ∀ v, g.point d.1 l v z ∈ D_fin := by
      intro v
      by_contra hv
      exact hne (leapfrogStopped_gen_eq_zero_of_outside D K δ maxDeltaH D_pos hDpos D_fin hDfin
        hflip U hU gradU hgrad im h d hd l z i v hv)
    exact ⟨fun _ => key j, fun _ => key i⟩
  · have h0 : d.1 = 0 := by omega
    have hij : i = j := by
      apply Fin.ext
      have hi := i.2
      have hj := j.2
      simp only [h0, pow_zero] at hi hj
      omega
    rw [hij]

/-- **Headline Restricted-Support Position-Marginal Invariance on `D_pos`:**
When `D_fin` is flip-symmetric and lies over `D_pos` (`∀ z ∈ D_fin, z.1 ∈ D_pos`), refreshing
momentum `p ~ μp` followed by one variable-depth stopped skipping-WALNUTS doubling transition
leaves the truncated target `(volume.withDensity (exp (-U))).restrict D_pos` invariant.
(The normalizer hypothesis `hprob` is explicitly discharged for `im = fun _ => 1` in
`leapfrog_stopped_stdGauss_marginal_invariant_restrict` and is satisfiable for any `∀ i, 0 < im i`.) -/
theorem leapfrog_stopped_marginal_invariant_restrict (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin) (hsub : ∀ z ∈ D_fin, z.1 ∈ D_pos)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) (c : ℝ) (hc : 0 < c) (μp : Measure (Fin n → ℝ))
    (hμp : μp = (volume : Measure (Fin n → ℝ)).withDensity
      fun p => ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, im i * (p i) ^ 2))))
    (hprob : ∫⁻ p, ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, im i * (p i) ^ 2)))
      ∂(volume : Measure (Fin n → ℝ)) = 1) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    IsInvariantOp
      (((volume : Measure (Fin n → ℝ)).withDensity
        fun q => ENNReal.ofReal (Real.exp (-U q))).restrict D_pos)
      (nutsMarginalExpect μp s.step) := by
  classical
  intro s f hf
  have hS : ∀ d l z i j, s.gen d l z i ≠ 0 →
      ((s.point d l i z).1 ∈ D_pos ↔ (s.point d l j z).1 ∈ D_pos) := by
    intro d l z i j hne
    by_cases hd : 1 ≤ d.1
    · have key : ∀ v, (s.point d l v z).1 ∈ D_pos := by
        intro v
        refine hsub _ ?_
        by_contra hv
        exact hne (leapfrogStopped_gen_eq_zero_of_outside D K δ maxDeltaH D_pos hDpos D_fin hDfin
          hflip U hU gradU hgrad im h d hd l z i v hv)
      exact ⟨fun _ => key j, fun _ => key i⟩
    · have hij : i = j := by
        apply Fin.ext
        have hi := i.2
        have hj := j.2
        have h0 : d.1 = 0 := by omega
        simp only [h0, pow_zero] at hi hj
        omega
      rw [hij]
  have hin : ∀ q ∈ D_pos, ∀ p, s.step (fun qp => D_pos.indicator f qp.1) (q, p) =
      s.step (fun qp => f qp.1) (q, p) := by
    intro q hq p
    unfold Stopped.step
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hg : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm (q, p)) a.2.2.1 = 0
    · simp [Stopped.q, hg]
    · have h1 : (s.T a (q, p)).1 ∈ D_pos :=
        (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hg).mp (by simpa using hq)
      dsimp only
      rw [Set.indicator_of_mem h1]
  have hout : ∀ q ∉ D_pos, ∀ p, s.step (fun qp => D_pos.indicator f qp.1) (q, p) = 0 := by
    intro q hq p
    unfold Stopped.step
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hg : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm (q, p)) a.2.2.1 = 0
    · simp [Stopped.q, hg]
    · have h1 : (s.T a (q, p)).1 ∉ D_pos :=
        (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hg).not.mp (by simpa using hq)
      dsimp only
      rw [Set.indicator_of_notMem h1, mul_zero]
  have hbase := leapfrog_stopped_marginal_invariant D K δ maxDeltaH D_pos hDpos D_fin hDfin
    U hU gradU hgrad im h c hc μp hμp hprob (D_pos.indicator f) (hf.indicator hDpos)
  rw [lintegral_indicator hDpos] at hbase
  rw [← hbase, ← lintegral_indicator hDpos]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ D_pos
  · rw [Set.indicator_of_mem hq]
    exact lintegral_congr fun p => (hin q hq p).symm
  · rw [Set.indicator_of_notMem hq]
    unfold nutsMarginalExpect
    rw [lintegral_congr (hout q hq), lintegral_zero]

/-- **Headline Restricted-Support Standard-Gaussian Position-Marginal Invariance on `D_pos`:**
Specialization of `leapfrog_stopped_marginal_invariant_restrict` to `im = fun _ => 1` and
`p ~ stdGaussMeasure n` (discharging `hprob` via `Normalization.lintegral_gaussStd`). -/
theorem leapfrog_stopped_stdGauss_marginal_invariant_restrict (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin) (hsub : ∀ z ∈ D_fin, z.1 ∈ D_pos)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU) (h : ℝ) :
    let s := leapfrogStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad (fun _ => 1) h
    IsInvariantOp
      (((volume : Measure (Fin n → ℝ)).withDensity
        fun q => ENNReal.ofReal (Real.exp (-U q))).restrict D_pos)
      (nutsMarginalExpect (stdGaussMeasure n) s.step) := by
  have hc : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdens : (fun p : Fin n → ℝ =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-((1 / 2 : ℝ) * ∑ i : Fin n, (1 : ℝ) * (p i) ^ 2)))) =
      fun p : Fin n → ℝ => ENNReal.ofReal (gaussStd n p) := by
    funext p
    congr 1
    unfold gaussStd sqn
    congr 2
    simp only [one_mul]
    ring
  refine leapfrog_stopped_marginal_invariant_restrict D K δ maxDeltaH D_pos hDpos D_fin hDfin
    hflip hsub U hU gradU hgrad (fun _ => 1) h ((2 * Real.pi) ^ (-(n : ℝ) / 2)) hc
    (stdGaussMeasure n) ?_ ?_
  · rw [hdens]
    rfl
  · rw [hdens]
    exact Normalization.lintegral_gaussStd n

/-! ### Discharging Obligation 4 (`ht` and `exp_logWeight_eq_wt_ratio`) on the Concrete Leapfrog -/

/-- Discharges the symmetric edge-trial hypothesis `ht` of Obligation 4 directly on the concrete
total-leapfrog instance from flip-symmetry of `D_fin` and positive forward `skipMass`. -/
theorem leapfrog_edge_trials (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ) (k : Fin (K + 1)) (x : Verlet.Phase (Fin n)) :
    let g := leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    0 < skipMass K δ g.t k x →
    ∃ err, g.t k x = some (g.flip (g.step k x), err) ∧
      g.t k (g.flip (g.step k x)) = some (x, err) := by
  intro g hp
  have hs : (g.t k x).isSome := by
    by_contra hn
    simp [skipMass, hn] at hp
  have law := leapfrogLaw K δ D_pos hDpos D_fin hDfin hflip U hU gradU hgrad im h
  obtain ⟨⟨y, e⟩, hy⟩ := Option.isSome_iff_exists.mp hs
  have hyx : y = g.flip (g.step k x) := by
    have hy' := hy
    simp only [g, leapfrogGrowth, leapfrogTrials, trials, Option.map_eq_some_iff, Prod.mk.injEq,
      run_eq_some] at hy'
    obtain ⟨w, ⟨hw, _⟩, rfl, _⟩ := hy'
    rw [← hw]
    rfl
  subst hyx
  exact ⟨e, hy, law.inverse k (Nat.le_of_lt_succ k.2) _ _ _ hy⟩

/-- Concrete Obligation 4 corollary: on the concrete leapfrog instance, positive forward and reverse
`skipMass` along every edge directly implies the exact `nuts.rs:6141-6145` log-weight ratio
identity `exp(-(H_i - H_s) + log_path) = wt(i) / wt(s)` with no separate `ht` assumption. -/
theorem leapfrog_exp_logWeight_eq_wt_ratio (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (im : Fin n → ℝ) (h : ℝ)
    (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : Verlet.Phase (Fin n)) (s i : Root d) :
    let g := leapfrogGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad im h
    g.reach d.1 (g.orb d.1 ℓ z) →
    0 < g.stopProb d (g.orb d.1 ℓ z) →
    (∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d.1 ℓ z ⟨e, by omega⟩)) →
    (∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d.1 ℓ z ⟨e + 1, by omega⟩))) →
    Real.exp (-(g.H (g.orb d.1 ℓ z i) - g.H (g.orb d.1 ℓ z s)) + g.orbitLogPath d.1 ℓ z s i) =
      g.toStopped.wt d ℓ z i / g.toStopped.wt d ℓ z s := by
  intro g hreach hstop hfwd hrev
  refine g.exp_logWeight_eq_wt_ratio d ℓ z s i hreach hstop ?_ hfwd hrev
  intro e he
  exact leapfrog_edge_trials D K δ maxDeltaH D_pos hDpos D_fin hDfin hflip U hU gradU hgrad im h
    (ℓ ⟨e, he⟩) (g.orb d.1 ℓ z ⟨e, by omega⟩) (hfwd e he)

/-! ### Concrete End-to-End Non-Vacuity Witnesses for the Full `Stopped` Tree Theorem -/

/-- Concrete 1D harmonic oscillator witness (`n = 1, D = 1, K = 1, h = 2, δ = 1/4, maxDeltaH = 1`,
`U(q) = q²/2`, `D_pos = {q | -2 < q 0}`) exercising the full end-to-end `leapfrogStopped` theorem:
1. Restricted-support target invariance on `D_fin` holds for this concrete stopped tree kernel.
2. At `z₀ = (1, -1)`, level `0` fails forward (`t 0 z₀ = none`), so
   `PartialWalnuts.mass 1 (1/4) t 1 z₀ = 0`, while the reverse level-0 trial from `flip z₁`
   succeeds (`t 0 (Verlet.flip z₁) = some ((2, 1/4), 7/8)`), demonstrating genuine asymmetric
   finiteness.
3. Our concrete `Stopped` tree transitions from `z₀` to `z₁ = (-3/2, -1/4)` with strictly positive
   probability `s.q a z₀ > 0`. -/
theorem leapfrog_stopped_asymmetric_finiteness_witness :
    let D_pos : Set (Fin 1 → ℝ) := {q | -2 < q 0}
    let D_fin : Set (Verlet.Phase (Fin 1)) := {z | -2 < z.1 0}
    letI : DecidablePred (· ∈ D_pos) := fun _ => Classical.propDecidable _
    letI : DecidablePred (· ∈ D_fin) := fun _ => Classical.propDecidable _
    let U : (Fin 1 → ℝ) → ℝ := fun q => (q 0) ^ 2 / 2
    let gradU : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q => q
    let hDpos : MeasurableSet D_pos := measurableSet_lt measurable_const (measurable_pi_apply 0)
    let hDfin : MeasurableSet D_fin :=
      measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_fst)
    let hU : Measurable U := ((measurable_pi_apply 0).pow_const 2).div_const 2
    let s := leapfrogStopped 1 1 (1 / 4) 1 D_pos hDpos D_fin hDfin U hU gradU measurable_id (fun _ => 1) 2
    let t := leapfrogTrials D_pos D_fin U gradU (fun _ => 1) 2
    let z₀ : Verlet.Phase (Fin 1) := (fun _ => 1, fun _ => -1)
    let z₁ : Verlet.Phase (Fin 1) := (fun _ => -3 / 2, fun _ => -1 / 4)
    let a : s.Lab := ⟨⟨1, by omega⟩, (fun _ => ⟨1, by omega⟩), ⟨0, by decide⟩, ⟨1, by decide⟩⟩
    IsInvariantOp
      (((volume : Measure (Verlet.Phase (Fin 1))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-leapfrogHam U (fun _ => 1) z))).restrict D_fin) s.step ∧
    t 0 z₀ = none ∧
    t 0 (Verlet.flip z₁) = some ((fun _ => 2, fun _ => 1 / 4), 7 / 8) ∧
    mass 1 (1 / 4) t 1 z₀ = 0 ∧
    s.T a z₀ = z₁ ∧
    0 < s.q a z₀ := by
  intro D_pos D_fin U gradU hDpos hDfin hU s t z₀ z₁ a
  have hinv := leapfrog_stopped_invariant_restrict 1 1 (1 / 4) 1 D_pos hDpos D_fin hDfin
    (fun z => by simp [D_fin, Verlet.flip]) U hU gradU measurable_id (fun _ => 1) 2
  have hstep0 : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 z₀ =
      (fun _ => -3, fun _ => -2) := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, z₀] <;> norm_num
  have ht0 : t 0 z₀ = none := by
    have hmem0 : z₀ ∈ D_fin := by simp [D_fin, z₀]; norm_num
    have hmem1 : ¬ (leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 z₀ ∈ D_fin) := by
      rw [hstep0]
      simp [D_fin]
      norm_num
    simp [t, leapfrogTrials, trials, run, hmem0, hmem1]
  have hstep1a : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 1 z₀ =
      (fun _ => -1 / 2, fun _ => -5 / 4) := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, z₀] <;> norm_num
  have hstep1b : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 1
      (fun _ => -1 / 2, fun _ => -5 / 4) = z₁ := by
    have hmem : (fun _ : Fin 1 => (-1 / 2 : ℝ)) ∈ D_pos := by simp [D_pos]; norm_num
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, hmem, gradU, z₁] <;> norm_num
  have hmacro1 : leapfrogMacro (maskedForce D_pos gradU) (fun _ => 1) 2 1 z₀ = z₁ := by
    simp [leapfrogMacro, hstep1a, hstep1b]
  have hT : s.T a z₀ = z₁ := by
    change leapfrogMacro (maskedForce D_pos gradU) (fun _ => 1) 2 1 z₀ = z₁
    exact hmacro1
  have ht1 : t 1 z₀ = some (Verlet.flip z₁, 5 / 32) := by
    have h0 : z₀ ∈ D_fin := by simp [D_fin, z₀]; norm_num
    have h1 : (fun _ : Fin 1 => (-1 / 2 : ℝ), fun _ : Fin 1 => (-5 / 4 : ℝ)) ∈ D_fin := by
      simp [D_fin]; norm_num
    have h2 : z₁ ∈ D_fin := by simp [D_fin, z₁]; norm_num
    have hH0 : leapfrogHam U (fun _ => 1) z₀ = 1 := by
      simp [leapfrogHam, U, z₀]; norm_num
    have hH1 : leapfrogHam U (fun _ => 1) z₁ = 37 / 32 := by
      simp [leapfrogHam, U, z₁]; norm_num
    simp only [t, leapfrogTrials, trials, run, pow_one, h0, ↓reduceIte, hstep1a, h1, hstep1b, h2,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [hH0, hH1]
    norm_num
  have hback1 : t 1 (Verlet.flip z₁) = some (z₀, 5 / 32) := by
    have hlaw := leapfrogLaw 1 (1 / 4) D_pos hDpos D_fin hDfin
      (fun z => by simp [D_fin, Verlet.flip]) U hU gradU measurable_id (fun _ => 1) 2
    exact hlaw.inverse 1 le_rfl z₀ (Verlet.flip z₁) (5 / 32) ht1
  have hback0_step : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 (Verlet.flip z₁) =
      (fun _ => 2, fun _ => -1 / 4) := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, Verlet.flip, z₁] <;> norm_num
  have hback0 : t 0 (Verlet.flip z₁) = some ((fun _ => 2, fun _ => 1 / 4), 7 / 8) := by
    have h0 : Verlet.flip z₁ ∈ D_fin := by simp [D_fin, Verlet.flip, z₁]; norm_num
    have h1 : (fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => (-1 / 4 : ℝ)) ∈ D_fin := by
      norm_num [D_fin]
    have hHz1 : leapfrogHam U (fun _ => 1) (Verlet.flip z₁) = 37 / 32 := by
      simp [leapfrogHam, U, Verlet.flip, z₁]; norm_num
    have hH2 : leapfrogHam U (fun _ => 1) (fun _ => 2, fun _ => -1 / 4) = 65 / 32 := by
      simp [leapfrogHam, U]; norm_num
    simp only [t, leapfrogTrials, trials, run, pow_zero, h0, ↓reduceIte, hback0_step, h1,
      Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · ext i <;> fin_cases i <;> simp [Verlet.flip]
      norm_num
    · rw [hHz1, hH2]
      norm_num
  have hskip0 : skipMass 1 (1 / 4) t 1 z₀ = 1 := by
    simp [skipMass, ht1, walnutsLevelProb, acc, ht0]
  have hskip1 : skipMass 1 (1 / 4) t 1 (Verlet.flip z₁) = 117649 / 117713 := by
    norm_num [skipMass, hback1, walnutsLevelProb, acc, hback0, errors, pAcc]
  have hq_pos : 0 < s.q a z₀ := by
    let g := leapfrogGrowth 1 1 (1 / 4) 1 D_pos hDpos D_fin hDfin U hU gradU measurable_id (fun _ => 1) 2
    let d1 : Fin 2 := ⟨1, by decide⟩
    let ℓ1 : EdgeLabels 1 1 := fun _ => ⟨1, by decide⟩
    let r0 : Root 1 := ⟨0, by decide⟩
    let r1 : Root 1 := ⟨1, by decide⟩
    have horb0 : g.orb 1 ℓ1 z₀ r0 = z₀ := rfl
    have horb1 : g.orb 1 ℓ1 z₀ r1 = z₁ := hmacro1
    have hreach : g.reach 1 (g.orb 1 ℓ1 z₀) := by
      refine ⟨trivial, trivial, ?_, ?_⟩
      · intro i j
        have hi : i = r0 ∨ i = r1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hj : j = r0 ∨ j = r1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> dsimp only
        · rw [horb0]; norm_num
        · rw [horb0, horb1]; simp [leapfrogHam, U, z₀, z₁]; norm_num
        · rw [horb0, horb1]; simp [leapfrogHam, U, z₀, z₁]; norm_num
        · rw [horb1]; norm_num
      · intro i hi
        have hi0 : i = 0 := by norm_num at hi; omega
        subst hi0
        change |leapfrogHam U (fun _ => 1) (g.orb 1 ℓ1 z₀ r1) -
          leapfrogHam U (fun _ => 1) (g.orb 1 ℓ1 z₀ r0)| ≤ 1
        rw [horb0, horb1]
        simp [leapfrogHam, U, z₀, z₁]
        norm_num
    have hpath0 : g.path 1 ℓ1 z₀ r0 = 1 := by
      unfold Growth.path intervalRootedProb
      simp only [pow_one, Nat.reduceSub, Nat.Ico_succ_singleton, Finset.prod_singleton,
        r0, lt_irrefl, ↓reduceIte, Growth.fwdEdge, Nat.zero_lt_one, ↓reduceDIte]
      exact hskip0
    have hpath1 : g.path 1 ℓ1 z₀ r1 = 117649 / 117713 := by
      unfold Growth.path intervalRootedProb
      simp only [pow_one, Nat.reduceSub, Nat.Ico_succ_singleton, Finset.prod_singleton,
        r1, Nat.zero_lt_one, ↓reduceIte, Growth.revEdge, ↓reduceDIte]
      change skipMass 1 (1 / 4) t 1 (Verlet.flip (g.orb 1 ℓ1 z₀ r1)) = 117649 / 117713
      rw [horb1]
      exact hskip1
    have hgen0 : g.gen d1 ℓ1 z₀ r0 = 1 / 2 := by
      unfold Growth.gen Growth.stopProb
      simp only [d1, ↓reduceIte, pow_one, mul_one, hreach, hpath0, one_div]
    have hgen1 : g.gen d1 ℓ1 z₀ r1 = (1 / 2) * (117649 / 117713) := by
      unfold Growth.gen Growth.stopProb
      simp only [d1, ↓reduceIte, pow_one, mul_one, hreach, hpath1, one_div]
    have hsel_pos : ∀ {A : Type} (O : Root 1 → A) (w : Root 1 → ℝ), 0 < w r0 → 0 < w r1 →
        0 < nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) 1 O w r0 r1 := by
      intro A O w hw0 hw1
      have hsum0 : (∑ k : Fin (2 ^ 0), w ⟨k.1, by omega⟩) = w r0 :=
        Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0)) (fun k hk =>
          (hk (Fin.ext (by have := k.2; norm_num at this; omega))).elim)
      have hsum1 : (∑ k : Fin (2 ^ 0), w ⟨2 ^ 0 + k.1, by omega⟩) = w r1 :=
        Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0)) (fun k hk =>
          (hk (Fin.ext (by have := k.2; norm_num at this; omega))).elim)
      unfold nutsDoublingKernel
      simp only [r0, r1, pow_zero, Nat.zero_lt_one, ↓reduceDIte, lt_irrefl, and_self, ↓reduceIte,
        Nat.sub_self]
      have hval : min 1 ((∑ k : Fin (2 ^ 0), w ⟨2 ^ 0 + k.1, by omega⟩) /
          (∑ k : Fin (2 ^ 0), w ⟨k.1, by omega⟩)) *
          (w r1 / (∑ k : Fin (2 ^ 0), w ⟨2 ^ 0 + k.1, by omega⟩)) > 0 := by
        rw [hsum0, hsum1, div_self hw1.ne', mul_one]
        exact lt_min zero_lt_one (div_pos hw1 hw0)
      exact hval
    have hwt0 : 0 < g.toStopped.wt d1 ℓ1 z₀ r0 := by
      unfold Stopped.wt
      change 0 < Real.exp _ * g.gen d1 ℓ1 z₀ r0
      rw [hgen0]
      positivity
    have hwt1 : 0 < g.toStopped.wt d1 ℓ1 z₀ r1 := by
      unfold Stopped.wt
      change 0 < Real.exp _ * g.gen d1 ℓ1 z₀ r1
      rw [hgen1]
      positivity
    have hgen0_pos : 0 < g.gen d1 ℓ1 z₀ r0 := by rw [hgen0]; norm_num
    change 0 < g.gen d1 ℓ1 z₀ r0 *
      nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) 1
        (fun i => g.point 1 ℓ1 i z₀) (g.toStopped.wt d1 ℓ1 z₀) r0 r1
    exact mul_pos hgen0_pos (hsel_pos (fun i => g.point 1 ℓ1 i z₀) (g.toStopped.wt d1 ℓ1 z₀) hwt0 hwt1)
  exact ⟨hinv, ht0, hback0, failure_cut _ _ (Nat.zero_le 1) le_rfl ht0, hT, hq_pos⟩

/-- Concrete `D = 2, K = 1` early-stopping witness (`n = 1, h = 2, δ = 1/4, maxDeltaH = 1/10`,
`U(q) = q²/2`, `D_pos = {q | -2 < q 0}`): exercises nontrivial variable-depth stopping before max
depth `D = 2`! At `z₀ = (1, -1)` (depth `d = 0 < 2`), the right extension fails (`k = 0` exits
`D_fin`, `k = 1` has `|ΔH| = 5/32 > 1/10`), while the left extension succeeds (`k = 0` from
`flip z₀ = (1, 1)` lands at `(1, 1)` with `ΔH = 0 ≤ 1/10` and `skipMass = 1`), giving
`stopProb ⟨0, _⟩ O₀ = 1/2 ∈ (0, 1)` and strictly positive early-stop probability
`gen ⟨0, _⟩ _ z₀ 0 = 1/2`. -/
theorem leapfrog_stopped_early_stop_witness :
    let D_pos : Set (Fin 1 → ℝ) := {q | -2 < q 0}
    let D_fin : Set (Verlet.Phase (Fin 1)) := {z | -2 < z.1 0}
    letI : DecidablePred (· ∈ D_pos) := fun _ => Classical.propDecidable _
    letI : DecidablePred (· ∈ D_fin) := fun _ => Classical.propDecidable _
    let U : (Fin 1 → ℝ) → ℝ := fun q => (q 0) ^ 2 / 2
    let gradU : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q => q
    let hDpos : MeasurableSet D_pos := measurableSet_lt measurable_const (measurable_pi_apply 0)
    let hDfin : MeasurableSet D_fin :=
      measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_fst)
    let hU : Measurable U := ((measurable_pi_apply 0).pow_const 2).div_const 2
    let g := leapfrogGrowth 2 1 (1 / 4) (1 / 10) D_pos hDpos D_fin hDfin U hU gradU measurable_id (fun _ => 1) 2
    let z₀ : Verlet.Phase (Fin 1) := (fun _ => 1, fun _ => -1)
    let d0 : Fin 3 := ⟨0, by decide⟩
    let ℓ0 : EdgeLabels 1 0 := fun e => (Fin.elim0 e)
    let O₀ : Root 0 → Verlet.Phase (Fin 1) := g.orb 0 ℓ0 z₀
    IsInvariantOp
      (((volume : Measure (Verlet.Phase (Fin 1))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-leapfrogHam U (fun _ => 1) z))).restrict D_fin)
      g.toStopped.step ∧
    g.stopProb d0 O₀ = 1 / 2 ∧
    0 < g.stopProb d0 O₀ ∧
    g.stopProb d0 O₀ < 1 ∧
    0 < g.gen d0 ℓ0 z₀ (firstRoot 0) := by
  classical
  intro D_pos D_fin U gradU hDpos hDfin hU g z₀ d0 ℓ0 O₀
  have hinv := leapfrog_stopped_invariant_restrict 2 1 (1 / 4) (1 / 10) D_pos hDpos D_fin hDfin
    (fun z => by simp [D_fin, Verlet.flip]) U hU gradU measurable_id (fun _ => 1) 2
  let t := leapfrogTrials D_pos D_fin U gradU (fun _ => 1) 2
  let z₁ : Verlet.Phase (Fin 1) := (fun _ => -3 / 2, fun _ => -1 / 4)
  have hstep0 : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 z₀ =
      (fun _ => -3, fun _ => -2) := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, z₀] <;> norm_num
  have ht0 : t 0 z₀ = none := by
    have hmem0 : z₀ ∈ D_fin := by simp [D_fin, z₀]; norm_num
    have hmem1 : ¬ (leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 z₀ ∈ D_fin) := by
      rw [hstep0]; simp [D_fin]; norm_num
    simp [t, leapfrogTrials, trials, run, hmem0, hmem1]
  have hstep1a : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 1 z₀ =
      (fun _ => -1 / 2, fun _ => -5 / 4) := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, z₀] <;> norm_num
  have hstep1b : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 1
      (fun _ => -1 / 2, fun _ => -5 / 4) = z₁ := by
    have hmem : (fun _ : Fin 1 => (-1 / 2 : ℝ)) ∈ D_pos := by simp [D_pos]; norm_num
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, hmem, gradU, z₁] <;> norm_num
  have hmacro1 : leapfrogMacro (maskedForce D_pos gradU) (fun _ => 1) 2 1 z₀ = z₁ := by
    simp [leapfrogMacro, hstep1a, hstep1b]
  have hflip0_step : leapfrogMicro (maskedForce D_pos gradU) (fun _ => 1) 2 0 (Verlet.flip z₀) = z₀ := by
    ext i <;> fin_cases i <;>
      simp [leapfrogMicro, Verlet.leapfrog, Verlet.kick, Verlet.drift, maskedForce,
        D_pos, gradU, Verlet.flip, z₀] <;> norm_num
  have hflip0_macro : leapfrogMacro (maskedForce D_pos gradU) (fun _ => 1) 2 0 (Verlet.flip z₀) = z₀ := by
    simp [leapfrogMacro, hflip0_step]
  have ht_flip0 : t 0 (Verlet.flip z₀) = some (Verlet.flip z₀, 0) := by
    have h0 : Verlet.flip z₀ ∈ D_fin := by simp [D_fin, Verlet.flip, z₀]; norm_num
    have h1 : z₀ ∈ D_fin := by simp [D_fin, z₀]; norm_num
    have hHf : leapfrogHam U (fun _ => 1) (Verlet.flip z₀) = 1 := by
      simp [leapfrogHam, U, Verlet.flip, z₀]; norm_num
    have hHz : leapfrogHam U (fun _ => 1) z₀ = 1 := by
      simp [leapfrogHam, U, z₀]; norm_num
    simp only [t, leapfrogTrials, trials, run, pow_zero, h0, ↓reduceIte, hflip0_step, h1,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [hHf, hHz]
    norm_num
  have hskip_flip0 : skipMass 1 (1 / 4) t 0 (Verlet.flip z₀) = 1 := by
    simp [skipMass, ht_flip0, walnutsLevelProb, acc, errors, pAcc]
  have hskip_flip1 : skipMass 1 (1 / 4) t 1 (Verlet.flip z₀) = 0 := by
    have hsum := skipMass_sum_le_one (1 / 4) t 1 (Verlet.flip z₀)
    rw [Fin.sum_univ_two] at hsum
    have hnn := skipMass_nonneg (1 / 4) t 1 1 (Verlet.flip z₀)
    change skipMass 1 (1 / 4) t 0 (Verlet.flip z₀) + skipMass 1 (1 / 4) t 1 (Verlet.flip z₀) ≤ 1 at hsum
    linarith
  have hO0_last : O₀ (lastRoot 0) = z₀ := rfl
  have hO0_first : O₀ (firstRoot 0) = z₀ := rfl
  have hpR : g.pRight 0 O₀ = 0 := by
    unfold Growth.pRight
    rw [Fin.sum_univ_two]
    have hterm0 : (∑ ℓR : EdgeLabels 1 0,
        let OR := g.orb 0 ℓR (g.step ⟨0, by decide⟩ (O₀ (lastRoot 0)))
        if g.validSub 0 OR ∧ g.diamOk 1 (concatOrbit O₀ OR) then
          g.extR 0 (O₀ (lastRoot 0)) ⟨0, by decide⟩ ℓR else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓR _ => ?_
      dsimp only
      have hskip0 : skipMass 1 (1 / 4) g.t 0 (O₀ (lastRoot 0)) = 0 := by
        rw [hO0_last]
        change skipMass 1 (1 / 4) t 0 z₀ = 0
        simp [skipMass, ht0]
      split_ifs
      · unfold Growth.extR
        rw [hskip0, zero_mul]
      · rfl
    have hterm1 : (∑ ℓR : EdgeLabels 1 0,
        let OR := g.orb 0 ℓR (g.step ⟨1, by decide⟩ (O₀ (lastRoot 0)))
        if g.validSub 0 OR ∧ g.diamOk 1 (concatOrbit O₀ OR) then
          g.extR 0 (O₀ (lastRoot 0)) ⟨1, by decide⟩ ℓR else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓR _ => ?_
      dsimp only
      have hndiam : ¬ g.diamOk 1 (concatOrbit O₀ (g.orb 0 ℓR (g.step ⟨1, by decide⟩ (O₀ (lastRoot 0))))) := by
        intro hd
        have h10 := hd.1 ⟨1, by decide⟩ ⟨0, by decide⟩
        have hc0 : concatOrbit O₀ (g.orb 0 ℓR (g.step ⟨1, by decide⟩ (O₀ (lastRoot 0)))) ⟨0, by decide⟩ = z₀ := rfl
        have hc1 : concatOrbit O₀ (g.orb 0 ℓR (g.step ⟨1, by decide⟩ (O₀ (lastRoot 0)))) ⟨1, by decide⟩ = z₁ := hmacro1
        dsimp only at h10
        rw [hc0, hc1] at h10
        have hH0 : leapfrogHam U (fun _ => 1) z₀ = 1 := by simp [leapfrogHam, U, z₀]; norm_num
        have hH1 : leapfrogHam U (fun _ => 1) z₁ = 37 / 32 := by simp [leapfrogHam, U, z₁]; norm_num
        rw [hH0, hH1] at h10
        norm_num at h10
      simp only [hndiam, and_false, ↓reduceIte]
    exact congrArg₂ (· + ·) hterm0 hterm1 |>.trans (add_zero 0)
  have hpL : g.pLeft 0 O₀ = 1 := by
    unfold Growth.pLeft
    rw [Fin.sum_univ_two]
    have hterm0 : (∑ ℓL : EdgeLabels 1 0,
        let zL := (g.point 0 ℓL (lastRoot 0)).symm ((g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0)))
        let OL := g.orb 0 ℓL zL
        if g.validSub 0 OL ∧ g.diamOk 1 (concatOrbit OL O₀) then
          g.extL 0 (O₀ (firstRoot 0)) ⟨0, by decide⟩ ℓL else 0) = 1 := by
      rw [Fintype.sum_eq_single ℓ0 (fun ℓ hℓ => (hℓ (funext fun e => Fin.elim0 e)).elim)]
      dsimp only
      have hback_pt : (g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0)) = Verlet.flip z₀ := by
        change Verlet.flip (leapfrogMacro (maskedForce D_pos gradU) (fun _ => 1) 2 0 (Verlet.flip z₀)) =
          Verlet.flip z₀
        rw [hflip0_macro]
      have hdiam : g.diamOk 1 (concatOrbit (g.orb 0 ℓ0
          ((g.point 0 ℓ0 (lastRoot 0)).symm ((g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0))))) O₀) := by
        have hc0 : concatOrbit (g.orb 0 ℓ0
            ((g.point 0 ℓ0 (lastRoot 0)).symm ((g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0))))) O₀
            ⟨0, by decide⟩ = Verlet.flip z₀ := by
          change (g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0)) = Verlet.flip z₀
          exact hback_pt
        have hc1 : concatOrbit (g.orb 0 ℓ0
            ((g.point 0 ℓ0 (lastRoot 0)).symm ((g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0))))) O₀
            ⟨1, by decide⟩ = z₀ := rfl
        have hHf : leapfrogHam U (fun _ => 1) (Verlet.flip z₀) = 1 := by
          simp [leapfrogHam, U, Verlet.flip, z₀]; norm_num
        have hHz : leapfrogHam U (fun _ => 1) z₀ = 1 := by
          simp [leapfrogHam, U, z₀]; norm_num
        refine ⟨fun i j => ?_, fun i hi => ?_⟩
        · have hi' : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
            fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hj' : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
            fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> dsimp only
          · rw [hc0, hHf]; norm_num
          · rw [hc0, hc1, hHf, hHz]; norm_num
          · rw [hc0, hc1, hHf, hHz]; norm_num
          · rw [hc1, hHz]; norm_num
        · have hi0 : i = 0 := by norm_num at hi; omega
          subst hi0
          dsimp only
          have h1 : (⟨0 + 1, hi⟩ : Root 1) = ⟨1, by decide⟩ := rfl
          have h0 : (⟨0, Nat.lt_of_succ_lt hi⟩ : Root 1) = ⟨0, by decide⟩ := rfl
          rw [h1, h0, hc0, hc1, hHf, hHz]
          norm_num
      have hvalid : g.validSub 0 (g.orb 0 ℓ0
          ((g.point 0 ℓ0 (lastRoot 0)).symm ((g.step ⟨0, by decide⟩).symm (O₀ (firstRoot 0))))) := trivial
      simp only [hvalid, hdiam, and_self, ↓reduceIte]
      unfold Growth.extL
      dsimp only
      rw [g.path_zero_depth, mul_one]
      exact hskip_flip0
    have hterm1 : (∑ ℓL : EdgeLabels 1 0,
        let zL := (g.point 0 ℓL (lastRoot 0)).symm ((g.step ⟨1, by decide⟩).symm (O₀ (firstRoot 0)))
        let OL := g.orb 0 ℓL zL
        if g.validSub 0 OL ∧ g.diamOk 1 (concatOrbit OL O₀) then
          g.extL 0 (O₀ (firstRoot 0)) ⟨1, by decide⟩ ℓL else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓL _ => ?_
      dsimp only
      split_ifs
      · unfold Growth.extL
        rw [hO0_first]
        change skipMass 1 (1 / 4) t 1 (Verlet.flip z₀) * _ = 0
        rw [hskip_flip1, zero_mul]
      · rfl
    exact congrArg₂ (· + ·) hterm0 hterm1 |>.trans (add_zero 1)
  have hstop : g.stopProb d0 O₀ = 1 / 2 := by
    unfold Growth.stopProb Growth.contProb
    have hne : d0.1 ≠ 2 := by decide
    have hnt : g.noUTurn 0 O₀ := trivial
    simp only [hne, ↓reduceIte]
    change 1 - (if g.noUTurn 0 O₀ then (2 : ℝ)⁻¹ * g.pLeft 0 O₀ + (2 : ℝ)⁻¹ * g.pRight 0 O₀ else 0) = 1 / 2
    simp only [hnt, ↓reduceIte, hpL, hpR]
    norm_num
  have hgen : 0 < g.gen d0 ℓ0 z₀ (firstRoot 0) := by
    unfold Growth.gen
    have hrc : g.reach 0 O₀ := trivial
    change 0 < (2 : ℝ)⁻¹ ^ d0.1 * g.path 0 ℓ0 z₀ (firstRoot 0) *
      (if g.reach 0 O₀ then 1 else 0) * g.stopProb d0 O₀
    rw [g.path_zero_depth, hstop]
    simp only [d0, hrc, pow_zero, ↓reduceIte, mul_one]
    norm_num
  exact ⟨hinv, hstop, by linarith, by linarith, hgen⟩

end ConcreteLeapfrog

end Cascade.SkippingWalnuts

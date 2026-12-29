import Cascade.Kernels.WeightedWalnutsTree
import Cascade.Kernels.VerletReversibility
import Cascade.Transforms.Normalization

/-!
Statement-only comparator challenge for `Cascade.Kernels.SkippingWalnuts`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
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
  sorry

theorem acc_mem (x : X) (j : ℕ) : 0 ≤ acc δ t x j ∧ acc δ t x j ≤ 1 := by
  sorry

theorem cont_mem (x : X) (j : ℕ) : 0 ≤ cont δ t x j ∧ cont δ t x j ≤ 1 := by
  sorry

theorem skipMass_nonneg (K k : ℕ) (x : X) : 0 ≤ skipMass K δ t k x := by
  sorry

theorem skipMass_split (K : ℕ) (x : X) :
    (∑ k : Fin (K + 1), skipMass K δ t k x) + reject K δ t x = 1 := by
  sorry

theorem reject_nonneg (K : ℕ) (x : X) : 0 ≤ reject K δ t x := by
  sorry

theorem skipMass_sum_le_one (K : ℕ) (x : X) :
    ∑ k : Fin (K + 1), skipMass K δ t k x ≤ 1 := by
  sorry

/-- The shipped `log_ratio`: only coarser levels contribute, and failed trials contribute `1`. -/
theorem skipMass_ratio {k : ℕ} (hk : k ≤ K) {x y : X} {e : ℝ}
    (hf : t k x = some (y, e)) (hr : t k y = some (x, e)) (hp : 0 < skipMass K δ t k x) :
    skipMass K δ t k y / skipMass K δ t k x =
      ∏ j ∈ Finset.range k, (cont δ t y j / cont δ t x j) := by
  sorry

theorem log_cont_of_none {x : X} {j : ℕ} (h : t j x = none) :
    Real.log (cont δ t x j) = 0 := by
  sorry

theorem log_cont_eq_walnutsLogContinue {x : X} {j : ℕ}
    (hs : (t j x).isSome) (he : 0 < errors t x j) (hδ : 0 < δ) :
    Real.log (cont δ t x j) = walnutsLogContinue (errors t x j) δ := by
  sorry

/-- Exact logarithmic form of `skipMass_ratio`: matches `log_reverse - log_forward` in
`nuts.rs:6066-6088`, where failed coarse trials contribute `Real.log 1 = 0`. -/
theorem skipMass_log_ratio {k : ℕ} (hk : k ≤ K) {x y : X} {e : ℝ}
    (hf : t k x = some (y, e)) (hr : t k y = some (x, e))
    (hpx : 0 < skipMass K δ t k x) (hpy : 0 < skipMass K δ t k y) :
    Real.log (skipMass K δ t k y / skipMass K δ t k x) =
      ∑ j ∈ Finset.range k, (Real.log (cont δ t y j) - Real.log (cont δ t x j)) := by
  sorry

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
  sorry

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
  sorry

theorem detailed_balance (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (f x * (kernel law).step (fun _ => g) () x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-H x)) *
      (g x * (kernel law).step (fun _ => f) () x) ∂μ := by
  sorry

theorem invariant (g : X → ℝ≥0∞) (hg : Measurable g) :
    let π := μ.withDensity fun x => ENNReal.ofReal (Real.exp (-H x))
    (∫⁻ x, (kernel law).step (fun _ => g) () x ∂π) = ∫⁻ x, g x ∂π := by
  sorry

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
  sorry

theorem run_isSome_iff (G : X → Prop) [DecidablePred G] (φ : X → X) (n : ℕ) (x : X) :
    (run G φ n x).isSome ↔ ∀ i ≤ n, G (φ^[i] x) := by
  sorry

/-- Same-level success is symmetric: discharges `Law.inverse` from leapfrog reversibility. -/
theorem trials_inverse (G : X → Prop) [DecidablePred G] (flip : X → X) (φ : ℕ → X → X) (H : X → ℝ)
    (hff : ∀ x, flip (flip x) = x) (hG : ∀ x, G (flip x) ↔ G x) (hH : ∀ x, H (flip x) = H x)
    (hrev : ∀ k x, φ k (flip (φ k x)) = flip x) (k : ℕ) (x y : X) (e : ℝ)
    (h : trials G flip φ H k x = some (y, e)) : trials G flip φ H k y = some (x, e) := by
  sorry

/-- Extension by the identity off a symmetric success set. -/
theorem endpoint_mp [MeasurableSpace X] {μ : Measure X} (t : Trials X) (k : ℕ) (F : X → X)
    (hF : MeasurePreserving F μ μ) (S : Set X) (hS : MeasurableSet S)
    (hsome : ∀ x ∈ S, endpoint t k x = F x) (hnone : ∀ x ∉ S, endpoint t k x = x)
    (hinv : ∀ x, F x ∈ S ↔ x ∈ S) : MeasurePreserving (endpoint t k) μ μ := by
  sorry

/-- General measurability of `skipMass` from measurability of trial success sets and errors. -/
theorem measurable_skipMass [MeasurableSpace X] (K : ℕ) (δ : ℝ) (t : Trials X)
    (hdom : ∀ j ≤ K, MeasurableSet {x : X | (t j x).isSome})
    (herr : ∀ j ≤ K, Measurable fun x : X => errors t x j)
    {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ t k) := by
  sorry

theorem measurableSet_trials_isSome [MeasurableSpace X]
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k)) (H : X → ℝ) (k : ℕ) :
    MeasurableSet {x : X | (trials G flip φ H k x).isSome} := by
  sorry

theorem measurable_trials_errors [MeasurableSpace X]
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k))
    (H : X → ℝ) (hH : Measurable H) (k : ℕ) :
    Measurable fun x : X => errors (trials G flip φ H) x k := by
  sorry

/-- Measurability of `skipMass` discharged directly from measurable `G`, `φ`, and `H`. -/
theorem measurable_skipMass_trials [MeasurableSpace X] (K : ℕ) (δ : ℝ)
    (G : X → Prop) [DecidablePred G] (hG : MeasurableSet {x : X | G x})
    (flip : X → X) (φ : ℕ → X → X) (hφ : ∀ k, Measurable (φ k))
    (H : X → ℝ) (hH : Measurable H) {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ (trials G flip φ H) k) := by
  sorry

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
  sorry

end MicroTrials

/-! ## Section 3: Nonnegative-Weight Doubling, Label-Involution Mixture & Abstract `Stopped` Tree -/

section AbstractStopped

variable {X : Type*}

theorem cross_balance_nonneg {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a = 0 → u = 0) (hv : b = 0 → v = 0) :
    u * (min 1 (b / a) * (v / b)) = v * (min 1 (a / b) * (u / a)) := by
  sorry

theorem doubling_balance_nonneg {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (w : Fin (2 ^ D) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : Fin (2 ^ D)) :
    w i * nutsDoublingKernel valid bridge D orb w i j =
      w j * nutsDoublingKernel valid bridge D orb w j i := by
  sorry

theorem doubling_stochastic_nonneg {A : Type*}
    (valid : ∀ d, (Fin (2 ^ d) → A) → Prop)
    (bridge : ∀ d, (Fin (2 ^ d) → A) → (Fin (2 ^ d) → A) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → A) (w : Fin (2 ^ D) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ i j, 0 ≤ nutsDoublingKernel valid bridge D orb w i j) ∧
    ∀ i, ∑ j, nutsDoublingKernel valid bridge D orb w i j = 1 := by
  sorry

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
  sorry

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

theorem wt_nonneg (d l z i) : 0 ≤ s.wt d l z i := by
  sorry

theorem q_nonneg (a x) : 0 ≤ s.q a x := by
  sorry

theorem q_sum (x : X) : ∑ a, s.q a x =
    ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i := by
  sorry

theorem step_meas (mq : ∀ a, Measurable (s.q a)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (s.step g) := by
  sorry

theorem detailed_balance (mq : ∀ a, Measurable (s.q a)) (f g : X → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * (f x * s.step g x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * (g x * s.step f x) ∂μ := by
  sorry

theorem invariant (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * s.step g x ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s.H x)) * g x ∂μ := by
  sorry

theorem invariant_withDensity (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1) :
    IsInvariantOp (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-s.H x))) s.step := by
  sorry

theorem step_congr_of_pos (S : Set X)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S))
    (g : X → ℝ≥0∞) (x : X) (hx : x ∈ S) : s.step (S.indicator g) x = s.step g x := by
  sorry

theorem step_indicator_outside (S : Set X)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S))
    (g : X → ℝ≥0∞) (x : X) (hx : x ∉ S) : s.step (S.indicator g) x = 0 := by
  sorry

/-- Restricted-support target invariance: whenever positive-mass orbits never cross the boundary
of a measurable set `S`, the stopped tree leaves `(μ.withDensity (exp (-H))).restrict S` invariant. -/
theorem invariant_restrict (mq : ∀ a, Measurable (s.q a))
    (total : ∀ x, ∑ d, ∑ l : s.L d, ∑ i, s.gen d l ((s.point d l i).symm x) i = 1)
    (S : Set X) (hSm : MeasurableSet S)
    (hS : ∀ d l z i j, s.gen d l z i ≠ 0 → (s.point d l i z ∈ S ↔ s.point d l j z ∈ S)) :
    IsInvariantOp ((μ.withDensity fun x => ENNReal.ofReal (Real.exp (-s.H x))).restrict S) s.step := by
  sorry

end Stopped

end AbstractStopped

/-! ## Section 4: Shipped Variable-Depth Stopped Doubling Tree Growth Law (`Growth`) -/

section GrowthLaw

/-- Local copy of interval-splitting helpers (so existing `RandomizedWalnuts.lean` is untouched). -/
theorem intervalRootedProb_split_right (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hib : i ≤ b) :
    intervalRootedProb fwd rev a c i =
      intervalRootedProb fwd rev a b i * (∏ t ∈ Finset.Ico b c, fwd t) := by
  sorry

theorem intervalRootedProb_split_left (fwd rev : ℕ → ℝ) {a b c i : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hbi : b ≤ i) :
    intervalRootedProb fwd rev a c i =
      (∏ t ∈ Finset.Ico a b, rev t) * intervalRootedProb fwd rev b c i := by
  sorry

/-- Measurability of `nutsDoublingKernel` when validity and bridge checks are `True` (because all
stopping/validity predicates are already folded into `gen`). -/
theorem measurable_nutsDoublingKernel_true {X A : Type*} [MeasurableSpace X]
    (D : ℕ) (orb : X → Root D → A) (w : X → Root D → ℝ)
    (hw : ∀ k : Root D, Measurable fun z => w z k) (i j : Root D) :
    Measurable fun z =>
      nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) D (orb z) (w z) i j := by
  sorry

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
  sorry

theorem rightHalf_concatOrbit {X : Type*} {d : ℕ} (OL OR : Root d → X) :
    rightHalf (concatOrbit OL OR) = OR := by
  sorry

theorem concatOrbit_leftHalf_rightHalf {X : Type*} {d : ℕ} (O : Root (d + 1) → X) :
    concatOrbit (leftHalf O) (rightHalf O) = O := by
  sorry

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
  sorry

theorem point_mp (d : ℕ) (ℓ : EdgeLabels K d) (i : Root d) :
    MeasurePreserving (g.point d ℓ i) μ μ := by
  sorry

/-- The ordered depth-`d` orbit anchored at `z = O(0)`. -/
def orb (d : ℕ) (ℓ : EdgeLabels K d) (z : X) : Root d → X :=
  fun i => g.point d ℓ i z

theorem orb_zero (d : ℕ) (ℓ : EdgeLabels K d) (z : X) :
    g.orb d ℓ z (firstRoot d) = z := by
  sorry

theorem orb_succ (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (n : ℕ) (hn : n + 1 < 2 ^ d) :
    g.orb d ℓ z ⟨n + 1, hn⟩ = g.step (ℓ ⟨n, by omega⟩) (g.orb d ℓ z ⟨n, by omega⟩) := by
  sorry

/-- Re-anchoring at any root `i` yields the exact same ordered orbit `O`. -/
theorem orb_reanchor (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (i : Root d) :
    g.orb d ℓ ((g.point d ℓ i).symm (g.orb d ℓ z i)) = g.orb d ℓ z := by
  sorry

theorem point_split_left (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (i : Root d) :
    g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (leftIdx d i) = g.point d ℓL i := by
  sorry

theorem point_split_right (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (i : Root d) :
    g.point (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) (rightIdx d i) =
      ((g.point d ℓL (lastRoot d)).trans (g.step kMid)).trans (g.point d ℓR i) := by
  sorry

theorem leftHalf_orb_split (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) :
    leftHalf (g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z) = g.orb d ℓL z := by
  sorry

theorem rightHalf_orb_split (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) :
    rightHalf (g.orb (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z) =
      g.orb d ℓR (g.step kMid (g.orb d ℓL z (lastRoot d))) := by
  sorry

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
  sorry

theorem path_zero_depth (ℓ : EdgeLabels K 0) (z : X) (i : Root 0) :
    g.path 0 ℓ z i = 1 := by
  sorry

/-- Forward extension probability of right subtree `(kMid, ℓR)` from right endpoint `xPlus`. -/
def extR (d : ℕ) (xPlus : X) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) : ℝ :=
  skipMass K δ g.t kMid xPlus * g.path d ℓR (g.step kMid xPlus) (firstRoot d)

/-- Backward extension probability of left subtree `(kMid, ℓL)` from left endpoint `xMinus`. -/
def extL (d : ℕ) (xMinus : X) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) : ℝ :=
  let zL := (g.point d ℓL (lastRoot d)).symm ((g.step kMid).symm xMinus)
  skipMass K δ g.t kMid (g.flip xMinus) * g.path d ℓL zL (lastRoot d)

theorem extR_nonneg (d : ℕ) (xPlus : X) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) :
    0 ≤ g.extR d xPlus kMid ℓR := by
  sorry

theorem extL_nonneg (d : ℕ) (xMinus : X) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) :
    0 ≤ g.extL d xMinus kMid ℓL := by
  sorry

/-- Path factorization when root `i = leftIdx d iL` lies in the left half. -/
theorem path_split_left (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) (iL : Root d) :
    g.path (d + 1) ((splitLabels K d).symm (ℓL, kMid, ℓR)) z (leftIdx d iL) =
      g.path d ℓL z iL * g.extR d (g.orb d ℓL z (lastRoot d)) kMid ℓR := by
  sorry

/-- Path factorization when root `i = rightIdx d iR` lies in the right half. -/
theorem path_split_right (d : ℕ) (ℓL : EdgeLabels K d) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d)
    (z : X) (iR : Root d) :
    let ℓ := (splitLabels K d).symm (ℓL, kMid, ℓR)
    let xMinus := g.step kMid (g.orb d ℓL z (lastRoot d))
    g.path (d + 1) ℓ z (rightIdx d iR) =
      g.path d ℓR xMinus iR * g.extL d xMinus kMid ℓL := by
  sorry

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
  sorry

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
  sorry

theorem stopProb_root_invariant (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (i j : Root d) :
    g.stopProb d (g.orb d ℓ ((g.point d ℓ i).symm (g.orb d ℓ z i))) =
      g.stopProb d (g.orb d ℓ ((g.point d ℓ j).symm (g.orb d ℓ z j))) := by
  sorry

/-! ### Obligation 1: Subprobability Bounds & Exact Depth-Telescoping Proof of `gen_total` -/

theorem pRight_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.pRight d O := by
  sorry

theorem pLeft_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.pLeft d O := by
  sorry

theorem contProb_nonneg (d : ℕ) (O : Root d → X) : 0 ≤ g.contProb d O := by
  sorry

/-- Total forward path mass from any starting point `x` over all depth-`d` edge labels is `≤ 1`. -/
theorem fwd_path_sum_le_one (d : ℕ) :
    ∀ x : X, ∑ ℓ : EdgeLabels K d, g.path d ℓ x (firstRoot d) ≤ 1 := by
  sorry

/-- Total backward path mass from any endpoint `y` over all depth-`d` edge labels is `≤ 1`. -/
theorem bwd_path_sum_le_one (d : ℕ) :
    ∀ y : X, ∑ ℓ : EdgeLabels K d,
      g.path d ℓ ((g.point d ℓ (lastRoot d)).symm y) (lastRoot d) ≤ 1 := by
  sorry

theorem pRight_le_one (d : ℕ) (O : Root d → X) : g.pRight d O ≤ 1 := by
  sorry

theorem pLeft_le_one (d : ℕ) (O : Root d → X) : g.pLeft d O ≤ 1 := by
  sorry

theorem contProb_le_one (d : ℕ) (O : Root d → X) : g.contProb d O ≤ 1 := by
  sorry

theorem stopProb_nonneg (d : Fin (D + 1)) (O : Root d → X) : 0 ≤ g.stopProb d O := by
  sorry

theorem gen_nonneg (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : X) (i : Root d) :
    0 ≤ g.gen d ℓ z i := by
  sorry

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
  sorry

/-- Key 1-step depth-telescoping identity: the probability of reaching depth `d + 1` equals the
probability of reaching depth `d` and continuing. -/
theorem reachMass_succ_eq_contMass (d : ℕ) (x : X) :
    g.reachMass (d + 1) x = g.contMass d x := by
  sorry

/-- **Obligation 1 (`gen_total`):** For every starting state `x`, the stopped tree generation
probabilities sum to exactly `1` across all depths `d ≤ D`, edge labels `ℓ`, and roots `i`. -/
theorem gen_total (x : X) :
    ∑ d : Fin (D + 1), ∑ ℓ : EdgeLabels K d, ∑ i : Root d,
      g.gen d ℓ ((g.point d ℓ i).symm x) i = 1 := by
  sorry

/-! ### Obligation 3: Full Measurability & Instantiation of `Stopped` -/

theorem measurable_orb (d : ℕ) (ℓ : EdgeLabels K d) :
    Measurable fun z : X => g.orb d ℓ z := by
  sorry

theorem measurable_leftHalf (d : ℕ) :
    Measurable (leftHalf : (Root (d + 1) → X) → (Root d → X)) := by
  sorry

theorem measurable_rightHalf (d : ℕ) :
    Measurable (rightHalf : (Root (d + 1) → X) → (Root d → X)) := by
  sorry

theorem measurable_concatOrbit {Y : Type*} [MeasurableSpace Y] (d : ℕ)
    {fL fR : Y → Root d → X} (hfL : Measurable fL) (hfR : Measurable fR) :
    Measurable fun y : Y => concatOrbit (fL y) (fR y) := by
  sorry

theorem measurableSet_validSub (d : ℕ) :
    MeasurableSet {O : Root d → X | g.validSub d O} := by
  sorry

theorem measurableSet_reach (d : ℕ) :
    MeasurableSet {O : Root d → X | g.reach d O} := by
  sorry

theorem measurable_path (d : ℕ) (ℓ : EdgeLabels K d) (i : Root d) :
    Measurable fun z : X => g.path d ℓ z i := by
  sorry

theorem measurable_extR (d : ℕ) (kMid : Fin (K + 1)) (ℓR : EdgeLabels K d) :
    Measurable fun xPlus : X => g.extR d xPlus kMid ℓR := by
  sorry

theorem measurable_extL (d : ℕ) (kMid : Fin (K + 1)) (ℓL : EdgeLabels K d) :
    Measurable fun xMinus : X => g.extL d xMinus kMid ℓL := by
  sorry

theorem measurable_pRight (d : ℕ) : Measurable (g.pRight d) := by
  sorry

theorem measurable_pLeft (d : ℕ) : Measurable (g.pLeft d) := by
  sorry

theorem measurable_contProb (d : ℕ) : Measurable (g.contProb d) := by
  sorry

theorem measurable_stopProb (d : Fin (D + 1)) : Measurable (g.stopProb d) := by
  sorry

theorem measurable_gen (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (i : Root d) :
    Measurable fun z : X => g.gen d ℓ z i := by
  sorry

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
  sorry

/-- Detailed balance of the shipped variable-depth stopped skipping-WALNUTS doubling tree. -/
theorem toStopped_detailed_balance (f h : X → ℝ≥0∞) (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-g.H x)) * (f x * g.toStopped.step h x) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (-g.H x)) * (h x * g.toStopped.step f x) ∂μ := by
  sorry

/-- Target-measure invariance of the shipped variable-depth stopped skipping-WALNUTS doubling tree. -/
theorem toStopped_invariant :
    IsInvariantOp (μ.withDensity fun x => ENNReal.ofReal (Real.exp (-g.H x))) g.toStopped.step := by
  sorry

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
  sorry

/-- Rightward recurrence matching `next_log_path = start.log_path + log_ratio` (`nuts.rs:6140`). -/
theorem orbitLogPath_step_right (d : ℕ) (ℓ : EdgeLabels K d) (z : X) (s : Root d)
    (e : ℕ) (he : e + 1 < 2 ^ d) :
    g.orbitLogPath d ℓ z s ⟨e + 1, he⟩ =
      g.orbitLogPath d ℓ z s ⟨e, by omega⟩ +
        g.edgeLogRatio (ℓ ⟨e, by omega⟩)
          (g.orb d ℓ z ⟨e, by omega⟩) (g.orb d ℓ z ⟨e + 1, he⟩) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
    Measurable (maskedForce D_pos gradU) := by
  sorry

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
    MeasurePreserving (leapfrogMicro F im h k) (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

theorem leapfrogMacro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (im : Fin n → ℝ) (h : ℝ) (k : ℕ) :
    MeasurePreserving (leapfrogMacro F im h k) (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

theorem leapfrogMicro_rev (F : (Fin n → ℝ) → (Fin n → ℝ)) (im : Fin n → ℝ) (h : ℝ)
    (k : ℕ) (z : Verlet.Phase (Fin n)) :
    leapfrogMicro F im h k (Verlet.flip (leapfrogMicro F im h k z)) = Verlet.flip z := by
  sorry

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
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

/-- Canonical diagonal-metric Hamiltonian `H(q, p) = U(q) + ½ ∑_i im_i · p_i²`. -/
def leapfrogHam (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ) (z : Verlet.Phase (Fin n)) : ℝ :=
  U z.1 + (1 / 2 : ℝ) * ∑ i : Fin n, im i * (z.2 i) ^ 2

theorem leapfrogHam_flip (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ) (z : Verlet.Phase (Fin n)) :
    leapfrogHam U im (Verlet.flip z) = leapfrogHam U im z := by
  sorry

theorem measurable_leapfrogHam (U : (Fin n → ℝ) → ℝ) (hU : Measurable U) (im : Fin n → ℝ) :
    Measurable (leapfrogHam U im) := by
  sorry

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
  sorry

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
  sorry

theorem measurableSet_shippedNoUTurn (im : Fin n → ℝ) (d : ℕ) :
    MeasurableSet {O : Root d → Verlet.Phase (Fin n) | shippedNoUTurn im d O} := by
  sorry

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
  sorry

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
    ∫⁻ z, ENNReal.ofReal (Real.exp (-leapfrogHam U im z)) * (g z * s.step f z) ∂volume := by
  sorry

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
      s.step := by
  sorry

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
  sorry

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
      (nutsMarginalExpect μp s.step) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end ConcreteLeapfrog

end Cascade.SkippingWalnuts

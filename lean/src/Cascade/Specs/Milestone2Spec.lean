import Cascade.Specs.PilotSpec
import Mathlib.Data.Finset.Functor

/-!
# Numenomics Cascade v5.4 — Milestone 2 frozen formal specification

Covers all non-NUTS / non-MAMS production routes of `crates/numenomics-algo/src/cascade.rs`:

1. **HMC Leapfrog, `∇ log q_0`, & Single- and Multi-Chart SMC Mutation** (`cascade.rs:739–938, 1552–1840`)
2. **Systematic & Chart-Sorted Resampling, Waste-Free SMC (`P = 3`), & Feynman–Kac `Ẑ` Unbiasedness** (`cascade.rs:1842–1926, 2329–2755`)
3. **Suwa–Todo (2010) Geometric Allocation & Route F Pool-MCMC `π`-Invariance** (`cascade.rs:3373–3650`)
4. **Delayed-Acceptance Harmonic-Oscillator pCN & Speculative Parallel-in-Time Equivalence** (`cascade.rs:2760–3134`)

This file holds **only** data structures, definitions, and target statements as `def … : Prop`.
It is frozen and committed before any proof module is written. `Cascade/Spec.lean` is untouched.
All statements hold for arbitrary finite dimension `d : ℕ` and arbitrary pool / particle counts.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade

/-! ## Section 1: Exact `∇_z log q_0(z)`, Leapfrog HMC, & Multi-Chart Auxiliary HMC -/

/-- Exact responsibility-weighted gradient `∇_z log q_0(z)` matching
`DefensiveMixture::log_density_and_grad_with_scratch` (`cascade.rs:739–896`). -/
def gradLogQ0 {d K : ℕ} (charts : Fin K → Chart d) (z : Vec d) : Vec d :=
  let qz := q0 charts z
  ∑ k : Fin K,
    let ch := charts k
    let ε := ch.eps z
    let q := sqn ε
    let pref := ch.weight * |ch.L.det|⁻¹
    let r0 := pref * (0.50 * gaussStd d ε) / qz
    let r1 := pref * (0.25 * studentT d 7 1.15 ε) / qz
    let r2 := pref * (0.15 * studentT d 3 1.5 ε) / qz
    let r3 := pref * (0.05 * studentT d 1 2 ε) / qz
    let r4 := pref * (0.05 * cauchyProd d 2 ε) / qz
    let α :=
      -r0
      - r1 * ((7 + (d : ℝ)) / (7 * 1.15 ^ 2 + q))
      - r2 * ((3 + (d : ℝ)) / (3 * 1.5 ^ 2 + q))
      - r3 * ((1 + (d : ℝ)) / (1 * 2 ^ 2 + q))
    let g_eps : Vec d := fun j => α * ε j - 2 * r4 * ε j / (4 + ε j ^ 2)
    ch.L⁻¹ᵀ *ᵥ g_eps

/-- Unnormalized Student-`t_3` chart weight (`cascade.rs:924–937`):
`π_k |det L_k|⁻¹ (1 + ‖L_k⁻¹(z - μ_k)‖² / 3)^{-(d+3)/2}`. -/
def chartRespRaw {d K : ℕ} (charts : Fin K → Chart d) (k : Fin K) (z : Vec d) : ℝ :=
  (charts k).weight * |(charts k).L.det|⁻¹ * (1 + sqn ((charts k).eps z) / 3) ^ (-((d : ℝ) + 3) / 2)

/-- Normalized Student-`t_3` chart responsibility `r_k(z)` (`chart_log_responsibilities_from_q`). -/
def chartResp {d K : ℕ} (charts : Fin K → Chart d) (k : Fin K) (z : Vec d) : ℝ :=
  chartRespRaw charts k z / ∑ j : Fin K, chartRespRaw charts j z

/-- Diagonal momentum kick `(q, p) ↦ (q, p + h · (s ⊙ g(q)))`. -/
def kickMap {d : ℕ} (g : Vec d → Vec d) (s : Vec d) (h : ℝ) (qp : Vec d × Vec d) :
    Vec d × Vec d :=
  (qp.1, fun i => qp.2 i + h * s i * g qp.1 i)

/-- Diagonal position drift `(q, p) ↦ (q + h · (s ⊙ p), p)`. -/
def driftMap {d : ℕ} (s : Vec d) (h : ℝ) (qp : Vec d × Vec d) : Vec d × Vec d :=
  (fun i => qp.1 i + h * s i * qp.2 i, qp.2)

/-- One symmetric Störmer–Verlet / leapfrog step of size `ε` with diagonal momentum scale `s`:
`kick(ε/2) ; drift(ε) ; kick(ε/2)`. -/
def leapfrogStep {d : ℕ} (g : Vec d → Vec d) (s : Vec d) (ε : ℝ) (qp : Vec d × Vec d) :
    Vec d × Vec d :=
  kickMap g s (ε / 2) (driftMap s ε (kickMap g s (ε / 2) qp))

/-- `n`-step leapfrog trajectory (`smc_hmc_step`, `cascade.rs:1754–1819`). -/
def leapfrog {d : ℕ} (g : Vec d → Vec d) (s : Vec d) (ε : ℝ) (n : ℕ) :
    Vec d × Vec d → Vec d × Vec d :=
  (leapfrogStep g s ε)^[n]

/-- Momentum reflection involution `R(q, p) = (q, -p)`. -/
def momFlip {d : ℕ} (qp : Vec d × Vec d) : Vec d × Vec d :=
  (qp.1, -qp.2)

/-- Tempered unnormalized density `γ_β(z) = q_0(z)^{1 - β} · γ(z)^β` (`cascade.rs:1735`). -/
def temperedDensity {d K : ℕ} (charts : Fin K → Chart d) (γ : Vec d → ℝ) (β : ℝ) (z : Vec d) : ℝ :=
  q0 charts z ^ (1 - β) * γ z ^ β

/-- Standard normal momentum measure `N(0, I_d)` on `ℝ^d`. -/
def stdGaussMeasure (d : ℕ) : Measure (Vec d) :=
  volume.withDensity fun p => ENNReal.ofReal (gaussStd d p)

/-- Metropolis–Hastings acceptance probability `min(1, ρ_new / ρ_old)` in `ℝ≥0∞`,
returning `0` if `ρ_old = 0`. -/
def mhAlpha (ρ_old ρ_new : ℝ≥0∞) : ℝ≥0∞ :=
  if ρ_old = 0 then 0 else min 1 (ρ_new / ρ_old)

/-- Expected value of test function `f : Vec d → ℝ≥0∞` after one HMC MH transition
starting at `z` using proposal map `Φ : Vec d × Vec d → Vec d × Vec d` and target density
`ρ : Vec d → ℝ≥0∞` (with standard normal momentum `p ~ N(0, I_d)`). -/
def hmcKernelExpect {d : ℕ} (ρ : Vec d → ℝ≥0∞) (Φ : Vec d × Vec d → Vec d × Vec d)
    (f : Vec d → ℝ≥0∞) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ p,
    let qp' := Φ (z, p)
    let α := mhAlpha (ρ z * ENNReal.ofReal (gaussStd d p))
                     (ρ qp'.1 * ENNReal.ofReal (gaussStd d qp'.2))
    α * f qp'.1 + (1 - α) * f z ∂(stdGaussMeasure d)

/-- Chart-whitened leapfrog map in `z`-space for chart `ch` (`smc_hmc_step`, `cascade.rs:1617–1698`):
maps `(z, p) ↦ (μ_k + L_k w', p')` where `(w', p') = leapfrog g_w 1 ε n (L_k⁻¹(z - μ_k), p)`. -/
def chartWhitenedLeapfrog {d : ℕ} (ch : Chart d) (g_w : Vec d → Vec d) (ε : ℝ) (n : ℕ)
    (zp : Vec d × Vec d) : Vec d × Vec d :=
  let wp' := leapfrog g_w (fun _ => 1) ε n (ch.eps zp.1, zp.2)
  (ch.center + ch.L *ᵥ wp'.1, wp'.2)

/-- Expected value of `f` after one multi-chart auxiliary-chart-preconditioned HMC step
(`smc_hmc_step`, `cascade.rs:1580–1715`):
1. Exact Gibbs draw `k ~ r(· | z)`.
2. Fixed-`k` whitened leapfrog in `w = L_k⁻¹(z - μ_k)` with MH ratio targeting `ρ(z) r_k(z)`. -/
def multichartAuxHmcExpect {d K : ℕ} (charts : Fin K → Chart d)
    (ρ : Vec d → ℝ≥0∞) (g_w : Fin K → Vec d → Vec d) (ε : ℝ) (n : ℕ)
    (f : Vec d → ℝ≥0∞) (z : Vec d) : ℝ≥0∞ :=
  ∑ k : Fin K,
    ENNReal.ofReal (chartResp charts k z) *
      hmcKernelExpect
        (fun x => ρ x * ENNReal.ofReal (chartResp charts k x))
        (chartWhitenedLeapfrog (charts k) (g_w k) ε n)
        f z

/-! ## Section 2: Systematic / Chart-Sorted Resampling, Waste-Free SMC, & Feynman–Kac `Ẑ` -/

/-- Cumulative prefix sums `C(i) = ∑_{j < i} w_j` for `i : ℕ`. -/
def prefixSum {m : ℕ} (w : Fin m → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin m, if (j : ℕ) < i then w j else 0

/-- Exact indicator for systematic grid point `u_k = u0 + k / n_out` falling in slot `i`:
half-open intervals `[C(i), C(i+1))` (with `C(0) = 0`, `C(m) = 1`). -/
def sysSlotContains {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (u : ℝ) : Prop :=
  prefixSum w i.1 ≤ u ∧ u < prefixSum w (i.1 + 1)

/-- Number of offspring assigned to particle `i` by systematic resampling with `n_out`
grid points at offset `u0 ∈ [0, 1 / n_out)` (`systematic_resample_n_indices`, `cascade.rs:1868–1878`). -/
def sysOffspringCount {m : ℕ} (w : Fin m → ℝ) (n_out : ℕ) (u0 : ℝ) (i : Fin m) : ℕ :=
  open Classical in
  ((Finset.range n_out).filter fun k =>
    sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ))).card

/-- Offspring count for particle `i` under permuted systematic resampling
(`chart_sorted_resample_indices_from_positions`, `cascade.rs:1885–1926`),
where `σ : Equiv.Perm (Fin m)` maps sorted rank `r` to original particle index `σ r`. -/
def sortedOffspringCount {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → ℝ)
    (n_out : ℕ) (u0 : ℝ) (i : Fin m) : ℕ :=
  sysOffspringCount (w ∘ σ) n_out u0 (σ.symm i)

/-- A Markov transition operator on measurable nonnegative functions `f : α → ℝ≥0∞`
leaving a measure `μ` invariant: `∫⁻ x, T f x ∂μ = ∫⁻ x, f x ∂μ`. -/
def IsInvariantOp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (T : (α → ℝ≥0∞) → (α → ℝ≥0∞)) : Prop :=
  ∀ f : α → ℝ≥0∞, Measurable f → ∫⁻ x, T f x ∂μ = ∫⁻ x, f x ∂μ

/-- `r`-step iterate of a Markov expectation operator `T`. -/
def iterOp {α : Type*} (T : (α → ℝ≥0∞) → (α → ℝ≥0∞)) : ℕ → (α → ℝ≥0∞) → (α → ℝ≥0∞)
  | 0, f => f
  | r + 1, f => T (iterOp T r f)

/-- Waste-Free SMC (`P` states `[X_0, X_1, ..., X_{P-1}]`, `P = 3` in `mutate_smc_prod_triplet_with_key`):
expected uniform average `(1/P) ∑_{r<P} f(X_r)` starting from ancestor `x`. -/
def wasteFreeOp {α : Type*} (P : ℕ) (T : (α → ℝ≥0∞) → (α → ℝ≥0∞))
    (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  (P : ℝ≥0∞)⁻¹ * ∑ r ∈ Finset.range P, iterOp T r f x

/-- Incremental SMC potential `G_t(z) = (γ(z) / q_0(z))^{β_t - β_{t-1}}` (`cascade.rs:2386`). -/
def smcIncrWeight {d K : ℕ} (charts : Fin K → Chart d) (γ : Vec d → ℝ)
    (β_prev β_t : ℝ) (z : Vec d) : ℝ :=
  (γ z / q0 charts z) ^ (β_t - β_prev)

/-- Abstract Feynman–Kac particle-pool unbiasedness predicate for unnormalized measure `γ_t`:
a weighted empirical operator `(W, X)` has `𝔼[W · (1/m) ∑_i f(X_i)] = ∫⁻ f dγ_t`. -/
def PoolUnbiased {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (P : Measure Ω) (γ_t : Measure α) (m : ℕ)
    (W : Ω → ℝ≥0∞) (X : Ω → Fin m → α) : Prop :=
  ∀ f : α → ℝ≥0∞, Measurable f →
    ∫⁻ ω, W ω * ((m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, f (X ω i)) ∂P = ∫⁻ x, f x ∂γ_t

/-! ## Section 3: Suwa–Todo (2010) Geometric Allocation & Route F Pool-MCMC -/

/-- Wrap `y ∈ ℝ` into `[0, 1)` via `Int.fract` (`while y >= 1.0 { y -= 1.0 }` in `cascade.rs:3455`). -/
def wrapUnit (y : ℝ) : ℝ := Int.fract y

/-- Cumulative interval `[S_i, S_{i+1}) ⊆ [0, 1)` for rank `i : Fin p`. -/
def stInterval {p : ℕ} (w : Fin p → ℝ) (i : Fin p) : Set ℝ :=
  Set.Ico (prefixSum w i.1) (prefixSum w (i.1 + 1))

/-- Suwa–Todo geometric probability flow `v_{i → j}` from rank `i` to rank `j`:
Lebesgue measure of `{x ∈ [S_i, S_{i+1}) | wrapUnit (x + w 0) ∈ [S_j, S_{j+1})}`
(`suwa_todo_select_from_with_tie_break`, `cascade.rs:3451–3473`). -/
def stFlow {p : ℕ} (hp : 0 < p) (w : Fin p → ℝ) (i j : Fin p) : ℝ≥0∞ :=
  volume {x : ℝ | x ∈ stInterval w i ∧ wrapUnit (x + w ⟨0, hp⟩) ∈ stInterval w j}

/-- Valid descending-sorted Suwa–Todo weight vector (`w 0 ≥ w 1 ≥ ... ≥ 0`, `∑ w = 1`). -/
structure SuwaTodoWeights (p : ℕ) (w : Fin p → ℝ) : Prop where
  hp : 2 ≤ p
  nonneg : ∀ i, 0 ≤ w i
  sum_one : ∑ i, w i = 1
  antitone : Antitone w

/-- Classic Suwa–Todo (2010) closed-form flow formula using `Δ_{i,j} = S_i - S_j + w_0` (mod 1):
specifically, the overlap length of two intervals on the circle `ℝ / ℤ`. -/
def stDelta {p : ℕ} (hp : 0 < p) (w : Fin p → ℝ) (i j : Fin p) : ℝ :=
  prefixSum w i.1 - prefixSum w j.1 + w ⟨0, hp⟩

/-- Closed-form Suwa–Todo flow on the circle `[0, 1)`:
`max(0, min(Δ, w_i + w_j - Δ, w_i, w_j))` wrapped across shifts `0` and `1`
(since `0 ≤ S_i, S_j ≤ 1` and `0 ≤ w_0 ≤ 1`, `Δ ∈ [-1, 2]`, so only `k ∈ {0, 1}` can overlap). -/
def stClosedForm {p : ℕ} (hp : 0 < p) (w : Fin p → ℝ) (i j : Fin p) : ℝ :=
  let a := prefixSum w i.1 + w ⟨0, hp⟩
  let b := prefixSum w (i.1 + 1) + w ⟨0, hp⟩
  let c := prefixSum w j.1
  let d := prefixSum w (j.1 + 1)
  max 0 (min b d - max a c) + max 0 (min (b - 1) d - max (a - 1) c)

/-- Continuous-space pool-MCMC transition expectation (`run_suwa_todo_pool_chain`, `cascade.rs:3494–3648`):
given current state `z_0`, draw `z_1, ..., z_{P-1} ~ q_0` i.i.d. and select `z_j` with probability
`K_pool (z_0, ..., z_{P-1}) 0 j`. -/
def poolMcmcExpect {d P : ℕ} (hP : 1 ≤ P) (q0m : Measure (Vec d))
    (K_pool : (Fin P → Vec d) → Fin P → Fin P → ℝ≥0∞)
    (f : Vec d → ℝ≥0∞) (z0 : Vec d) : ℝ≥0∞ :=
  ∫⁻ rest : Fin (P - 1) → Vec d,
    let pool : Fin P → Vec d := fun idx =>
      if h : idx.1 = 0 then z0 else rest ⟨idx.1 - 1, by omega⟩
    ∑ j : Fin P, K_pool pool ⟨0, by omega⟩ j * f (pool j)
    ∂(Measure.pi fun _ : Fin (P - 1) => q0m)

/-! ## Section 4: Delayed-Acceptance Harmonic-Oscillator pCN & Speculative Parallel DA -/

/-- Exact harmonic-oscillator rotation `Ψ_t(z, p)` around `center` (`run_delayed_acceptance_chain`,
`cascade.rs:2839–2843, 2879–2883`):
`z' = c + (z - c) cos t + p sin t`, `p' = -(z - c) sin t + p cos t`. -/
def hoRot {d : ℕ} (center : Vec d) (t : ℝ) (zp : Vec d × Vec d) : Vec d × Vec d :=
  (fun j => center j + (zp.1 j - center j) * Real.cos t + zp.2 j * Real.sin t,
   fun j => -(zp.1 j - center j) * Real.sin t + zp.2 j * Real.cos t)

/-- Gaussian surrogate log-density `log q̃(z) = -½ ‖z - c‖²` (`cascade.rs:2814–2821`). -/
def daLogQTilde {d : ℕ} (center : Vec d) (z : Vec d) : ℝ :=
  -0.5 * sqn (z - center)

/-- Exact DA MH acceptance probability (`cascade.rs:2889–2890`):
`min(1, exp((ℓ(z') - ℓ(z)) - (log q̃(z') - log q̃(z))))`. -/
def daAcceptProb {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (z z' : Vec d) : ℝ :=
  min 1 (Real.exp ((ℓ z' - ℓ z) - (daLogQTilde center z' - daLogQTilde center z)))

/-- One production step of `run_delayed_acceptance_chain` at fixed angle `t`. -/
def daFixedAngleExpect {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (t : ℝ)
    (f : Vec d → ℝ≥0∞) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ p,
    let z' := (hoRot center t (z, p)).1
    let α := ENNReal.ofReal (daAcceptProb center ℓ z z')
    α * f z' + (1 - α) * f z ∂(stdGaussMeasure d)

/-- One production step of `run_delayed_acceptance_chain` with random angle `t ~ μ_t`
independent of `(z, p)` (`cascade.rs:2878`). -/
def daRandomAngleExpect {d : ℕ} (center : Vec d) (ℓ : Vec d → ℝ) (μ_t : Measure ℝ)
    (f : Vec d → ℝ≥0∞) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ t, daFixedAngleExpect center ℓ t f z ∂μ_t

/-- Sequential DA production loop (`cascade.rs:2876–2901`):
at step `step`, calls `stepFn step cur = (next, accepted)` and records `next` if accepted else `cur`. -/
def daSeqRun {α : Type*} (stepFn : ℕ → α → α × Bool) : ℕ → ℕ → α → List α × α
  | _, 0, cur => ([], cur)
  | step, n + 1, cur =>
    let res := stepFn step cur
    let next := if res.2 then res.1 else cur
    let tail := daSeqRun stepFn (step + 1) n next
    (next :: tail.1, tail.2)

/-- Commit a pre-evaluated speculative reject-branch batch `[0..b-1]` sequentially until
the first accepted step (`cascade.rs:3099–3122`), returning `(emitted_draws, new_state, steps_consumed)`. -/
def daCommitBatch {α : Type*} (cur : α) : List (α × Bool) → List α × α × ℕ
  | [] => ([], cur, 0)
  | (cand, acc) :: rest =>
    if acc then ([cand], cand, 1)
    else
      let sub := daCommitBatch cur rest
      (cur :: sub.1, sub.2.1, sub.2.2 + 1)

private theorem daCommitBatch_pos {α : Type*} (cur : α) (hd : α × Bool) (tl : List (α × Bool)) :
    0 < (daCommitBatch cur (hd :: tl)).2.2 := by
  simp only [daCommitBatch]
  split <;> exact Nat.succ_pos _

private theorem daCommitBatch_le {α : Type*} (cur : α) (l : List (α × Bool)) :
    (daCommitBatch cur l).2.2 ≤ l.length := by
  induction l with
  | nil => simp [daCommitBatch]
  | cons hd tl ih =>
    simp only [daCommitBatch]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

/-- Speculative parallel-in-time DA loop (`run_delayed_acceptance_chain_speculative`,
`cascade.rs:3041–3123`) with batch size `b ≥ 1`: evaluates `min b rem` proposals from the
**same** current state `cur` and commits sequentially until first accept. -/
def daSpecRun {α : Type*} (stepFn : ℕ → α → α × Bool) (b : ℕ) (hb : 1 ≤ b) :
    ℕ → ℕ → α → List α × α
  | _, 0, cur => ([], cur)
  | step, rem + 1, cur =>
    let batchLen := min b (rem + 1)
    let batch := (List.range batchLen).map fun off => stepFn (step + off) cur
    let committed := daCommitBatch cur batch
    let consumed := committed.2.2
    have hpos : 0 < consumed := by
      have hbl : 0 < batchLen := Nat.lt_min.2 ⟨hb, Nat.succ_pos rem⟩
      cases hbl_eq : batchLen with
      | zero => omega
      | succ k =>
        simpa only [consumed, committed, batch, hbl_eq, List.range_succ_eq_map, List.map_cons,
          List.map_map]
          using daCommitBatch_pos cur (stepFn (step + 0) cur)
            ((List.range k).map ((fun off => stepFn (step + off) cur) ∘ Nat.succ))
    have hle : consumed ≤ rem + 1 :=
      (daCommitBatch_le cur batch).trans (by
        simp only [batch, List.length_map, List.length_range]
        exact Nat.min_le_right b (rem + 1))
    let tail := daSpecRun stepFn b hb (step + consumed) (rem + 1 - consumed) committed.2.1
    (committed.1 ++ tail.1, tail.2)
termination_by _ rem _ => rem

/-- Error-propagating sequential DA loop (`Except ε`). -/
def daSeqRunErr {α ε : Type*} (stepFn : ℕ → α → Except ε (α × Bool)) :
    ℕ → ℕ → α → Except ε (List α × α)
  | _, 0, cur => .ok ([], cur)
  | step, n + 1, cur => do
    let res ← stepFn step cur
    let next := if res.2 then res.1 else cur
    let tail ← daSeqRunErr stepFn (step + 1) n next
    return (next :: tail.1, tail.2)

/-- Error-propagating speculative batch commit (`cascade.rs:3099–3122`):
propagates errors strictly in commit order and **ignores** errors after an earlier accept. -/
def daCommitBatchErr {α ε : Type*} (cur : α) :
    List (Except ε (α × Bool)) → Except ε (List α × α × ℕ)
  | [] => .ok ([], cur, 0)
  | r :: rest => do
    let (cand, acc) ← r
    if acc then return ([cand], cand, 1)
    else
      let sub ← daCommitBatchErr cur rest
      return (cur :: sub.1, sub.2.1, sub.2.2 + 1)

private theorem daCommitBatchErr_pos {α ε : Type*} (cur : α)
    (hd : Except ε (α × Bool)) (tl : List (Except ε (α × Bool)))
    (out : List α × α × ℕ) (h : daCommitBatchErr cur (hd :: tl) = .ok out) :
    0 < out.2.2 := by
  cases hd with
  | error e => simp [daCommitBatchErr, bind, Except.bind] at h
  | ok p =>
    simp only [daCommitBatchErr, bind, Except.bind] at h
    by_cases ha : p.2 = true
    · simp only [ha, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact Nat.zero_lt_one
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : daCommitBatchErr cur tl with
      | error e => simp [hsub] at h
      | ok sub =>
        simp only [hsub, pure, Except.pure, Except.ok.injEq] at h
        subst h; exact Nat.succ_pos _

private theorem daCommitBatchErr_le {α ε : Type*} (cur : α)
    (l : List (Except ε (α × Bool))) (out : List α × α × ℕ)
    (h : daCommitBatchErr cur l = .ok out) :
    out.2.2 ≤ l.length := by
  induction l generalizing out with
  | nil =>
    simp only [daCommitBatchErr, Except.ok.injEq] at h
    subst h; exact Nat.zero_le _
  | cons hd tl ih =>
    cases hd with
    | error e => simp [daCommitBatchErr, bind, Except.bind] at h
    | ok p =>
      simp only [daCommitBatchErr, bind, Except.bind] at h
      by_cases ha : p.2 = true
      · simp only [ha, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h; exact Nat.succ_le_succ (Nat.zero_le _)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases hsub : daCommitBatchErr cur tl with
        | error e => simp [hsub] at h
        | ok sub =>
          simp only [hsub, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Nat.succ_le_succ (ih sub hsub)

/-- Error-propagating speculative DA loop (`cascade.rs:3041–3123`). -/
def daSpecRunErr {α ε : Type*} (stepFn : ℕ → α → Except ε (α × Bool)) (b : ℕ) (hb : 1 ≤ b) :
    ℕ → ℕ → α → Except ε (List α × α)
  | _, 0, cur => .ok ([], cur)
  | step, rem + 1, cur =>
    let batchLen := min b (rem + 1)
    let batch := (List.range batchLen).map fun off => stepFn (step + off) cur
    match hcom : daCommitBatchErr cur batch with
    | .error e => .error e
    | .ok committed =>
      have hpos : 0 < committed.2.2 := by
        have hbl : 0 < batchLen := Nat.lt_min.2 ⟨hb, Nat.succ_pos rem⟩
        cases hbl_eq : batchLen with
        | zero => omega
        | succ k =>
          have hcom' : daCommitBatchErr cur
              (stepFn (step + 0) cur ::
                (List.range k).map ((fun off => stepFn (step + off) cur) ∘ Nat.succ)) =
                .ok committed := by
            simpa only [batch, hbl_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
              using hcom
          exact daCommitBatchErr_pos cur _ _ committed hcom'
      have hle : committed.2.2 ≤ rem + 1 :=
        (daCommitBatchErr_le cur batch committed hcom).trans (by
          simp only [batch, List.length_map, List.length_range]
          exact Nat.min_le_right b (rem + 1))
      match daSpecRunErr stepFn b hb (step + committed.2.2) (rem + 1 - committed.2.2) committed.2.1 with
      | .error e => .error e
      | .ok tail => .ok (committed.1 ++ tail.1, tail.2)
termination_by _ rem _ => rem

/-! ## Frozen target theorem statements (26 `Prop`s) -/

namespace Milestone2Spec

/-! ### Slice 1: `∇ log q_0`, Leapfrog, & Single- and Multi-Chart HMC (7 theorems) -/

/-- S1.1: `gradLogQ0` is the exact Fréchet derivative of `z ↦ log q_0(z)`. -/
def gradLogQ0_eq : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ z : Vec d,
      HasFDerivAt (fun x => Real.log (q0 charts x))
        (∑ i : Fin d,
          (gradLogQ0 charts z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) z

/-- S1.2: Student-`t_3` chart responsibilities are strictly positive and sum to `1`. -/
def chartResp_valid : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ z : Vec d, (∀ k, 0 < chartResp charts k z) ∧ ∑ k, chartResp charts k z = 1

/-- S1.3: `n`-step diagonal-preconditioned leapfrog is a `C¹` bijection with `|det DΦ_n| = 1`
(hence volume-preserving on `ℝ^d × ℝ^d`). -/
def leapfrog_volume_preserving : Prop :=
  ∀ (d : ℕ) (g : Vec d → Vec d), ContDiff ℝ 1 g →
    ∀ (s : Vec d) (ε : ℝ) (n : ℕ),
      Function.Bijective (leapfrog g s ε n) ∧
      ContDiff ℝ 1 (leapfrog g s ε n) ∧
      ∀ qp : Vec d × Vec d, |(fderiv ℝ (leapfrog g s ε n) qp).det| = 1

/-- S1.4: `n`-step leapfrog is exactly time-reversible under momentum reflection `R(q, p) = (q, -p)`. -/
def leapfrog_reversible : Prop :=
  ∀ (d : ℕ) (g : Vec d → Vec d) (s : Vec d) (ε : ℝ) (n : ℕ) (qp : Vec d × Vec d),
    momFlip (leapfrog g s ε n (momFlip (leapfrog g s ε n qp))) = qp

/-- S1.5: General involutive, volume-preserving HMC MH detailed balance & target invariance. -/
def hmc_mh_invariant : Prop :=
  ∀ (d : ℕ) (ρ : Vec d → ℝ≥0∞) (_hρ : Measurable ρ), (∀ z, ρ z ≠ ⊤) →
    ∀ (Φ : Vec d × Vec d → Vec d × Vec d),
      ContDiff ℝ 1 Φ →
      Function.Bijective Φ →
      (∀ qp, |(fderiv ℝ Φ qp).det| = 1) →
      (∀ qp, momFlip (Φ (momFlip (Φ qp))) = qp) →
      ∀ f : Vec d → ℝ≥0∞, Measurable f →
        ∫⁻ z, hmcKernelExpect ρ Φ f z ∂(volume.withDensity ρ) =
          ∫⁻ z, f z ∂(volume.withDensity ρ)

/-- S1.6: Single-chart `smc_hmc_step` leaves the tempered target `γ_β(z) dz` invariant for every `β`. -/
def smc_single_chart_hmc_invariant : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ (γ : Vec d → ℝ), Measurable γ →
      ∀ (g : Vec d → Vec d), ContDiff ℝ 1 g →
        ∀ (s : Vec d) (β ε : ℝ) (n : ℕ) (f : Vec d → ℝ≥0∞), Measurable f →
          let ρ : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (temperedDensity charts γ β z)
          ∫⁻ z, hmcKernelExpect ρ (leapfrog g s ε n) f z ∂(volume.withDensity ρ) =
            ∫⁻ z, f z ∂(volume.withDensity ρ)

/-- S1.7: Multi-chart auxiliary-chart-preconditioned HMC (`smc_hmc_step`, `cascade.rs:1580–1715`)
leaves `ρ(z) dz` (hence `γ_β(z) dz`) exactly invariant for any `C¹` chart forces `g_w`. -/
def smc_multichart_aux_hmc_invariant : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ (ρ : Vec d → ℝ≥0∞), Measurable ρ → (∀ z, ρ z ≠ ⊤) →
      ∀ (g_w : Fin K → Vec d → Vec d), (∀ k, ContDiff ℝ 1 (g_w k)) →
        ∀ (ε : ℝ) (n : ℕ) (f : Vec d → ℝ≥0∞), Measurable f →
          ∫⁻ z, multichartAuxHmcExpect charts ρ g_w ε n f z ∂(volume.withDensity ρ) =
            ∫⁻ z, f z ∂(volume.withDensity ρ)

/-! ### Slice 2: Systematic Resampling, Waste-Free SMC, & Feynman–Kac `Ẑ` (7 theorems) -/

/-- S2.1: Systematic resampling produces exactly `n_out` offspring in total for every `u0 ∈ [0, 1/n_out)`. -/
def systematic_resample_total_count : Prop :=
  ∀ (m n_out : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n_out) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    ∀ u0 : ℝ, 0 ≤ u0 → u0 < 1 / (n_out : ℝ) →
      ∑ i : Fin m, sysOffspringCount w n_out u0 i = n_out

/-- S2.2: Exact low-variance stratification bounds `⌊n_out w_i⌋ ≤ N_i(u0) ≤ ⌈n_out w_i⌉`. -/
def systematic_resample_stratified_bounds : Prop :=
  ∀ (m n_out : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n_out) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    ∀ u0 : ℝ, 0 ≤ u0 → u0 < 1 / (n_out : ℝ) →
      ∀ i : Fin m,
        ⌊(n_out : ℝ) * w i⌋₊ ≤ sysOffspringCount w n_out u0 i ∧
        sysOffspringCount w n_out u0 i ≤ ⌈(n_out : ℝ) * w i⌉₊

/-- S2.3: Systematic resampling has exact unbiased offspring counts `𝔼[N_i] = n_out · w_i`
under `u0 ~ Unif[0, 1/n_out)`. -/
def systematic_resample_unbiased : Prop :=
  ∀ (m n_out : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n_out) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    ∀ i : Fin m,
      (n_out : ℝ≥0∞) *
        ∫⁻ u0 in Set.Ico (0 : ℝ) (1 / (n_out : ℝ)),
          (sysOffspringCount w n_out u0 i : ℝ≥0∞) =
        ENNReal.ofReal ((n_out : ℝ) * w i)

/-- S2.4: Chart-sorted (arbitrary-permutation) systematic resampling preserves exact
unbiased offspring counts `𝔼[N_i^σ] = n_out · w_i`. -/
def chart_sorted_resample_unbiased : Prop :=
  ∀ (m n_out : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n_out)
    (σ : Equiv.Perm (Fin m)) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    ∀ i : Fin m,
      (n_out : ℝ≥0∞) *
        ∫⁻ u0 in Set.Ico (0 : ℝ) (1 / (n_out : ℝ)),
          (sortedOffspringCount σ w n_out u0 i : ℝ≥0∞) =
        ENNReal.ofReal ((n_out : ℝ) * w i)

/-- S2.5: Waste-Free SMC (`P ≥ 1` steps, `P = 3` in Cascade) preserves target expectations
whenever the single-step mutation operator `T` leaves `μ` invariant. -/
def waste_free_preserves_invariant : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α)
    (T : (α → ℝ≥0∞) → (α → ℝ≥0∞)),
    (∀ f, Measurable f → Measurable (T f)) →
    IsInvariantOp μ T →
    ∀ (P : ℕ), 1 ≤ P → IsInvariantOp μ (wasteFreeOp P T)

/-- S2.6: One-step Feynman–Kac unbiasedness (covering both standard `P = 1` and waste-free `P ≥ 1`):
reweighting by `G` (updating `W' = W · mean G`), unbiased resampling, and applying any
`μ_next`-invariant (or waste-free) Markov operator `M` maps a `γ_prev`-unbiased pool to a
`γ_next`-unbiased pool where `dγ_next = G dγ_prev`. -/
def feynman_kac_step_unbiased : Prop :=
  ∀ (α : Type) [MeasurableSpace α]
    (γ_prev : Measure α) (G : α → ℝ≥0∞), Measurable G → (∀ x, G x ≠ ⊤) →
    ∀ (M : (α → ℝ≥0∞) → (α → ℝ≥0∞)),
      (∀ f, Measurable f → Measurable (M f)) →
      IsInvariantOp (γ_prev.withDensity G) M →
      ∀ (m : ℕ), 1 ≤ m →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
          (W : Ω → ℝ≥0∞) (X : Ω → Fin m → α),
          PoolUnbiased P γ_prev m W X →
          ∀ f : α → ℝ≥0∞, Measurable f →
            ∫⁻ ω,
              (W ω * ((m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, G (X ω i))) *
                (if ∑ i : Fin m, G (X ω i) = 0 then 0
                 else (∑ i : Fin m, G (X ω i))⁻¹ * ∑ i : Fin m, G (X ω i) * M f (X ω i))
              ∂P = ∫⁻ x, f x ∂(γ_prev.withDensity G)

/-- S2.7: Multi-stage tempered SMC evidence telescoping / induction lemma: given a frozen
ladder `0 = β_0 ≤ β_1 ≤ ... ≤ β_T = 1` with `γ_0 = q_0`, `dγ_t = G_t dγ_{t-1}`, `γ_T = γ`,
a `γ_0`-unbiased initial pool `(W 0, X 0)`, and assuming the per-stage one-step unbiasedness
recurrence directly for each `t < T`, induction yields `∫⁻ ω, W T ω ∂P = ∫⁻ z, ENNReal.ofReal (γ z)`.

Note: this lemma assumes the per-stage one-step recurrence directly as a hypothesis rather than
constructing the resample–move Markov kernel; for the full measure-theoretic kernel-level
tempered SMC unbiasedness theorem, see `Cascade.Spec2.smc_tempered_unbiased`
(`Cascade/Specs/EnginePhase2Spec.lean:516`, proved as `Cascade.smc_tempered_unbiased` in
`Cascade/Bridges/TceEvidence.lean:308`). -/
def tempered_smc_zhat_telescoping : Prop :=
  ∀ (d K : ℕ) (charts : Fin K → Chart d), MixtureValid charts →
    ∀ (γ : Vec d → ℝ), Measurable γ → (∀ z, 0 ≤ γ z) →
      ∀ (T : ℕ) (β : ℕ → ℝ), β 0 = 0 → β T = 1 → (∀ t < T, β t ≤ β (t + 1)) →
        let γ_t : ℕ → Measure (Vec d) := fun t =>
          volume.withDensity fun z => ENNReal.ofReal (temperedDensity charts γ (β t) z)
        ∀ (G_step : ℕ → Vec d → ℝ≥0∞),
          (∀ t < T, G_step t = fun z => ENNReal.ofReal (smcIncrWeight charts γ (β t) (β (t + 1)) z)) →
          (∀ t < T, γ_t (t + 1) = (γ_t t).withDensity (G_step t)) →
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
            (m : ℕ → ℕ) (_hm : ∀ t ≤ T, 1 ≤ m t)
            (W : ℕ → Ω → ℝ≥0∞) (X : ∀ t, Ω → Fin (m t) → Vec d),
            PoolUnbiased P (γ_t 0) (m 0) (W 0) (X 0) →
            (∀ t < T,
              (∀ f : Vec d → ℝ≥0∞, Measurable f →
                ∫⁻ ω, W (t + 1) ω * ((m (t + 1) : ℝ≥0∞)⁻¹ * ∑ i : Fin (m (t + 1)), f (X (t + 1) ω i)) ∂P =
                ∫⁻ ω, W t ω * ((m t : ℝ≥0∞)⁻¹ * ∑ i : Fin (m t), G_step t (X t ω i) * f (X t ω i)) ∂P)) →
            ∫⁻ ω, W T ω ∂P = ∫⁻ z, ENNReal.ofReal (γ z)

/-! ### Slice 3: Suwa–Todo (2010) & Route F Pool-MCMC (6 theorems) -/

/-- S3.1: Row-sum stochasticity `∑_j v_{i → j} = w_i` (so `P_{i→j} = v_{i→j}/w_i` sums to `1`). -/
def suwa_todo_row_sum : Prop :=
  ∀ (p : ℕ) (w : Fin p → ℝ) (hw : SuwaTodoWeights p w),
    ∀ i : Fin p, ∑ j : Fin p, stFlow (lt_of_lt_of_le (by decide) hw.hp) w i j = ENNReal.ofReal (w i)

/-- S3.2: Column-sum global balance `∑_i v_{i → j} = w_j` for every `j`. -/
def suwa_todo_global_balance : Prop :=
  ∀ (p : ℕ) (w : Fin p → ℝ) (hw : SuwaTodoWeights p w),
    ∀ j : Fin p, ∑ i : Fin p, stFlow (lt_of_lt_of_le (by decide) hw.hp) w i j = ENNReal.ofReal (w j)

/-- S3.3: Zero-rejection optimality: `v_{i → i} = 0` for all `i ≠ 0`, and
`v_{0 → 0} = max(0, 2 w_0 - 1)`. -/
def suwa_todo_zero_rejection : Prop :=
  ∀ (p : ℕ) (w : Fin p → ℝ) (hw : SuwaTodoWeights p w),
    let hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
    (∀ i : Fin p, i.1 ≠ 0 → stFlow hp0 w i i = 0) ∧
    stFlow hp0 w ⟨0, hp0⟩ ⟨0, hp0⟩ =
      ENNReal.ofReal (max 0 (2 * w ⟨0, hp0⟩ - 1))

/-- S3.4: Rejection-free regime: whenever `w_max ≤ 1/2`, EVERY state has zero self-transition flow. -/
def suwa_todo_rejection_free : Prop :=
  ∀ (p : ℕ) (w : Fin p → ℝ) (hw : SuwaTodoWeights p w),
    let hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
    w ⟨0, hp0⟩ ≤ (1 : ℝ) / 2 → ∀ i : Fin p, stFlow hp0 w i i = 0

/-- S3.5: Geometric interval-shift flow equals the closed-form Suwa–Todo formula. -/
def suwa_todo_closed_form : Prop :=
  ∀ (p : ℕ) (w : Fin p → ℝ) (hw : SuwaTodoWeights p w),
    let hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
    ∀ i j : Fin p, stFlow hp0 w i j = ENNReal.ofReal (stClosedForm hp0 w i j)

/-- S3.6: Route F continuous-space Pool-MCMC `π`-invariance (`run_suwa_todo_pool_chain`,
`cascade.rs:3494–3648`): any permutation-equivariant finite pool kernel `K_pool` satisfying
global balance for importance weights `W(z) = γ(z)/q_0(z)` leaves `π(dz) ∝ γ(z) dz` invariant. -/
def suwa_todo_pool_mcmc_invariant : Prop :=
  ∀ (d P : ℕ) (hP : 2 ≤ P)
    (q0_dens γ : Vec d → ℝ≥0∞),
    Measurable q0_dens → Measurable γ →
    (∀ z, q0_dens z ≠ 0 ∧ q0_dens z ≠ ⊤) →
    (∫⁻ z, q0_dens z = 1) →
    ∀ (K_pool : (Fin P → Vec d) → Fin P → Fin P → ℝ≥0∞),
      (∀ i j, Measurable fun pool => K_pool pool i j) →
      -- Permutation equivariance (guaranteed in Rust by state-dependent lexicographic tie-breaking)
      (∀ (σ : Equiv.Perm (Fin P)) (pool : Fin P → Vec d) (i j : Fin P),
        K_pool (pool ∘ σ) i j = K_pool pool (σ i) (σ j)) →
      -- Finite global balance on every pool with positive total importance weight
      (∀ (pool : Fin P → Vec d) (j : Fin P),
        ∑ i : Fin P, (γ (pool i) / q0_dens (pool i)) * K_pool pool i j =
          γ (pool j) / q0_dens (pool j)) →
      ∀ f : Vec d → ℝ≥0∞, Measurable f →
        ∫⁻ z0, poolMcmcExpect (by omega) (volume.withDensity q0_dens) K_pool f z0
          ∂(volume.withDensity γ) =
          ∫⁻ z, f z ∂(volume.withDensity γ)

/-! ### Slice 4: Delayed-Acceptance pCN & Speculative Parallel DA (6 theorems) -/

/-- S4.1: Harmonic-oscillator rotation `Ψ_t` is a `C^∞` bijection with `|det DΨ_t| = 1`. -/
def ho_rotation_volume_preserving : Prop :=
  ∀ (d : ℕ) (center : Vec d) (t : ℝ),
    Function.Bijective (hoRot center t) ∧
    ContDiff ℝ ⊤ (hoRot center t) ∧
    ∀ zp : Vec d × Vec d, |(fderiv ℝ (hoRot center t) zp).det| = 1

/-- S4.2: `Ψ_t` preserves the Gaussian surrogate Hamiltonian `½‖z - c‖² + ½‖p‖²` and is
exactly time-reversible under momentum reflection `R(z, p) = (z, -p)`. -/
def ho_rotation_energy_and_reversible : Prop :=
  ∀ (d : ℕ) (center : Vec d) (t : ℝ) (zp : Vec d × Vec d),
    sqn ((hoRot center t zp).1 - center) + sqn (hoRot center t zp).2 =
      sqn (zp.1 - center) + sqn zp.2 ∧
    momFlip (hoRot center t (momFlip (hoRot center t zp))) = zp

/-- S4.3: One fixed-angle DA-HMC production step (`run_delayed_acceptance_chain`, `cascade.rs:2876–2896`)
leaves `exp(ℓ(z)) dz` exactly invariant. -/
def da_fixed_angle_invariant : Prop :=
  ∀ (d : ℕ) (center : Vec d) (ℓ : Vec d → ℝ), Measurable ℓ →
    ∀ (t : ℝ) (f : Vec d → ℝ≥0∞), Measurable f →
      ∫⁻ z, daFixedAngleExpect center ℓ t f z ∂(targetMeasure ℓ) =
        ∫⁻ z, f z ∂(targetMeasure ℓ)

/-- S4.4: Random-angle DA-HMC production step (mixing over any probability measure `μ_t`
independent of `(z, p)`, `cascade.rs:2878`) leaves `exp(ℓ(z)) dz` exactly invariant. -/
def da_random_angle_invariant : Prop :=
  ∀ (d : ℕ) (center : Vec d) (ℓ : Vec d → ℝ), Measurable ℓ →
    ∀ (μ_t : Measure ℝ) [IsProbabilityMeasure μ_t] (f : Vec d → ℝ≥0∞), Measurable f →
      ∫⁻ z, daRandomAngleExpect center ℓ μ_t f z ∂(targetMeasure ℓ) =
        ∫⁻ z, f z ∂(targetMeasure ℓ)

/-- S4.5: Exact pathwise / bit-identical equivalence of speculative parallel-in-time DA
(`run_delayed_acceptance_chain_speculative`, `cascade.rs:3041–3123`) to sequential DA
(`run_delayed_acceptance_chain`, `cascade.rs:2876–2901`) for every batch size `b ≥ 1`. -/
def speculative_da_bit_identical : Prop :=
  ∀ (α : Type) (stepFn : ℕ → α → α × Bool) (b : ℕ) (hb : 1 ≤ b)
    (step n : ℕ) (cur : α),
    daSpecRun stepFn b hb step n cur = daSeqRun stepFn step n cur

/-- S4.6: Exact error-propagation equivalence (`cascade.rs:3097–3122`): speculative batch commit
ignoring errors after an earlier accept returns the exact same `Except ε (List α × α)` as
sequential execution for every batch size `b ≥ 1`. -/
def speculative_da_error_equiv : Prop :=
  ∀ (α ε : Type) (stepFn : ℕ → α → Except ε (α × Bool)) (b : ℕ) (hb : 1 ≤ b)
    (step n : ℕ) (cur : α),
    daSpecRunErr stepFn b hb step n cur = daSeqRunErr stepFn step n cur

end Milestone2Spec
end Cascade

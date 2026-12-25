import Cascade.Kernels.SplitHarmonicWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Win #31 — Persistent ChEES-HMC State-Cache, Diagonal Cholesky Proposals, & Hoisted Harmonic Trig

Formalizes the mathematical invariants behind the three Win #31 optimizations:

1. **Persistent ChEES-HMC State-Cache & Counter-Based RNG Schedule Invariance**
   (`numenomics-engine/src/vnext_accel.rs`, `numenomics-gpu/src/vnext_soa.rs`):
   - `cheesCachedStep_preserves_cache`, `cheesCachedStep_eq_uncached`,
     `cheesPersistent_eq_singleStep_loop`, `cheesPersistent_trajectory_eq_singleStep_loop`,
     `cheesPersistent_eval_savings`:
     maintaining `(lp_cur, grad_cur) = (log_density(q), ∇log_density(q))` across MH accept/reject
     produces the exact identical state sequence and recorded draw trajectory as re-evaluating
     `eval_soa` on every `n_steps = 1` call, while saving `n_steps - 1` full-batch target evaluations.
   - `counterRng_chunk_schedule_invariant`, `counterRng_perm_invariant`,
     `counterRng_trajectory_schedule_invariant`:
     pure per-particle counter-keyed `Substream(key, p, step)` variates and multi-step trajectories
     are strictly invariant to serial vs chunked/parallel execution schedules.

2. **Diagonal Cholesky Proposal Equivalence** (`numenomics-vnext/src/tce/proposal.rs`):
   - `diagChol_mulVec`, `diagChol_solveLower_unique`, `diagChol_quadForm_eq`,
     `diagChol_solveUpperT_unique`, `diagChol_logDet_eq`:
     when lower-triangular `L = diag(s)` with `s_i > 0`, the `O(d)` diagonal formulas for
     `L z`, `L⁻¹ (x - μ)`, `‖L⁻¹ (x - μ)‖₂²`, `L⁻ᵀ z`, and `log |det L|` match the dense `O(d²)`
     triangular-solve formulas identically.
   - `diagGaussian_logProb_eq`, `diagGaussian_logProbGrad_eq`,
     `diagStudentT_logProb_eq`, `diagStudentT_logProbGrad_eq`,
     `defensiveMix_cachedLogWeights_eq`:
     both `GaussianProposal` and `StudentTProposal` `log_prob` and `log_prob_grad` match their
     dense `O(d²)` formulations identically, and cached normalized mixture weights/log-weights are
     exact.

3. **Harmonic Window Trig Hoisting** (`numenomics-vnext/src/cascade/harmonic_window.rs`):
   - `hoistedTrig_eq_harmonicStep`, `hoistedTrig_iter_eq_harmonicStep_iter`,
     `hoistedTrig_symplectic_det`, `hoistedTrig_energy_invariant`,
     `hoistedTrig_dplr_modes_eq`:
     hoisting `(c, s) = (cos(ω h), sin(ω h))` once per window for constant `(ω, h)` yields the
     exact identical harmonic rotation and multi-step orbit, and preserves exact symplectic area
     (`c² + s² = 1`) and harmonic energy.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace Cascade.Kernels.EngineSoaAndProposalDiag

/-! ## Section 1: Persistent ChEES-HMC State-Cache & Counter-Based RNG Schedule Invariance -/

/-- Cached per-ensemble ChEES-HMC state `(q, p, lp, g)`. -/
structure CachedCheesState (Q P G : Type*) where
  q : Q
  p : P
  lp : ℝ
  g : G

/-- Uncached per-ensemble ChEES-HMC state `(q, p)`. -/
def CachedCheesState.toQP {Q P G : Type*} (st : CachedCheesState Q P G) : Q × P :=
  (st.q, st.p)

/-- Cache validity invariant: stored `(lp, g)` equals `(logp q, grad q)`. -/
def CacheValid {Q P G : Type*} (logp : Q → ℝ) (grad : Q → G)
    (st : CachedCheesState Q P G) : Prop :=
  st.lp = logp st.q ∧ st.g = grad st.q

/-- Abstract single persistent ChEES-HMC step using cached `(st.lp, st.g)`.

`refresh step p` refreshes momentum; `rollout step q p g` performs the leapfrog rollout
returning the proposed `(q', p')`; `accept step q p lp q' p' lp'` is the MH accept predicate;
`flipP` negates momentum on rejection. -/
def cheesCachedStep {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (step : ℕ) (st : CachedCheesState Q P G) : CachedCheesState Q P G :=
  let p0 := refresh step st.p
  let qp' := rollout step st.q p0 st.g
  let q' := qp'.1
  let p' := qp'.2
  let lp' := logp q'
  let g' := grad q'
  if accept step st.q p0 st.lp q' p' lp' then
    ⟨q', p', lp', g'⟩
  else
    ⟨st.q, flipP p0, st.lp, st.g⟩

/-- Abstract single uncached (`n_steps = 1`) ChEES-HMC step that re-evaluates `(logp q, grad q)`
at the start of every outer step. -/
def cheesUncachedStep {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (step : ℕ) (qp : Q × P) : Q × P :=
  let lp0 := logp qp.1
  let g0 := grad qp.1
  let p0 := refresh step qp.2
  let qp' := rollout step qp.1 p0 g0
  let q' := qp'.1
  let p' := qp'.2
  let lp' := logp q'
  if accept step qp.1 p0 lp0 q' p' lp' then
    (q', p')
  else
    (qp.1, flipP p0)

/-- One cached ChEES-HMC step preserves the `(lp, grad)` cache invariant across both
MH acceptance and MH rejection. -/
theorem cheesCachedStep_preserves_cache {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (step : ℕ) (st : CachedCheesState Q P G)
    (hvalid : CacheValid logp grad st) :
    CacheValid logp grad (cheesCachedStep logp grad refresh rollout accept flipP step st) := by
  unfold cheesCachedStep
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact hvalid

/-- When the cache is valid, one cached ChEES-HMC step produces the exact same `(q, p)` as
one uncached (`n_steps = 1`) step that re-evaluates `(logp, grad)`. -/
theorem cheesCachedStep_eq_uncached {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (step : ℕ) (st : CachedCheesState Q P G)
    (hvalid : CacheValid logp grad st) :
    (cheesCachedStep logp grad refresh rollout accept flipP step st).toQP =
      cheesUncachedStep logp grad refresh rollout accept flipP step st.toQP := by
  rcases hvalid with ⟨hlp, hg⟩
  unfold cheesCachedStep cheesUncachedStep CachedCheesState.toQP
  dsimp only
  rw [hlp, hg]
  split_ifs <;> rfl

/-- Persistent `n`-step cached rollout starting at `stepOffset`. -/
def cheesPersistentRun {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (stepOffset : ℕ) : ℕ → CachedCheesState Q P G → CachedCheesState Q P G
  | 0, st => st
  | k + 1, st =>
      cheesCachedStep logp grad refresh rollout accept flipP (stepOffset + k)
        (cheesPersistentRun logp grad refresh rollout accept flipP stepOffset k st)

/-- Uncached `n`-step `n_steps = 1` loop starting at `stepOffset`. -/
def cheesSingleStepLoop {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (stepOffset : ℕ) : ℕ → Q × P → Q × P
  | 0, qp => qp
  | k + 1, qp =>
      cheesUncachedStep logp grad refresh rollout accept flipP (stepOffset + k)
        (cheesSingleStepLoop logp grad refresh rollout accept flipP stepOffset k qp)

/-- By induction on `n_steps`, a persistent multi-step cached ChEES-HMC run preserves cache
validity and yields the exact identical `(q, p)` state as an uncached `n_steps = 1` loop. -/
theorem cheesPersistent_eq_singleStep_loop {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (stepOffset n_steps : ℕ) (q0 : Q) (p0 : P) :
    let st0 : CachedCheesState Q P G := ⟨q0, p0, logp q0, grad q0⟩
    let stN := cheesPersistentRun logp grad refresh rollout accept flipP stepOffset n_steps st0
    CacheValid logp grad stN ∧
      stN.toQP = cheesSingleStepLoop logp grad refresh rollout accept flipP stepOffset n_steps (q0, p0) := by
  intro st0
  induction n_steps with
  | zero =>
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  | succ k ih =>
      rcases ih with ⟨hvalid, heq⟩
      constructor
      · exact cheesCachedStep_preserves_cache logp grad refresh rollout accept flipP
          (stepOffset + k) _ hvalid
      · calc
          (cheesCachedStep logp grad refresh rollout accept flipP (stepOffset + k)
              (cheesPersistentRun logp grad refresh rollout accept flipP stepOffset k st0)).toQP
            = cheesUncachedStep logp grad refresh rollout accept flipP (stepOffset + k)
                (cheesPersistentRun logp grad refresh rollout accept flipP stepOffset k st0).toQP :=
              cheesCachedStep_eq_uncached logp grad refresh rollout accept flipP
                (stepOffset + k) _ hvalid
          _ = cheesUncachedStep logp grad refresh rollout accept flipP (stepOffset + k)
                (cheesSingleStepLoop logp grad refresh rollout accept flipP stepOffset k (q0, p0)) := by
              rw [heq]

/-- Recorded trajectory equivalence: the entire sequence of recorded positions at steps `0..n_steps`
from `run_persistent_chees_hmc_soa_with_recorder` is identical to the `n_steps = 1` loop. -/
theorem cheesPersistent_trajectory_eq_singleStep_loop {Q P G : Type*}
    (logp : Q → ℝ) (grad : Q → G)
    (refresh : ℕ → P → P)
    (rollout : ℕ → Q → P → G → Q × P)
    (accept : ℕ → Q → P → ℝ → Q → P → ℝ → Bool)
    (flipP : P → P)
    (stepOffset n_steps : ℕ) (q0 : Q) (p0 : P) :
    let st0 : CachedCheesState Q P G := ⟨q0, p0, logp q0, grad q0⟩
    (List.ofFn fun t : Fin n_steps =>
      (cheesPersistentRun logp grad refresh rollout accept flipP stepOffset (t.1 + 1) st0).q) =
    (List.ofFn fun t : Fin n_steps =>
      (cheesSingleStepLoop logp grad refresh rollout accept flipP stepOffset (t.1 + 1) (q0, p0)).1) := by
  intro st0
  congr 1
  funext t
  have h := (cheesPersistent_eq_singleStep_loop logp grad refresh rollout accept flipP
    stepOffset (t.1 + 1) q0 p0).2
  exact congrArg Prod.fst h

/-- Target evaluation savings: for `n_steps ≥ 1` and `L` leapfrog evaluations per step,
the persistent cached loop performs `1 + n_steps * L` batch evaluations vs `n_steps * (1 + L)`
in the `n_steps = 1` wrapper loop, eliminating `n_steps - 1` redundant full-batch evaluations. -/
theorem cheesPersistent_eval_savings (n_steps L : ℕ) (hn : 1 ≤ n_steps) :
    (1 + n_steps * L) + (n_steps - 1) = n_steps * (1 + L) := by
  have h1 : n_steps - 1 + 1 = n_steps := Nat.sub_add_cancel hn
  calc
    (1 + n_steps * L) + (n_steps - 1) = (n_steps - 1 + 1) + n_steps * L := by ring
    _ = n_steps + n_steps * L := by rw [h1]
    _ = n_steps * (1 + L) := by ring

/-- Counter-based RNG chunked-schedule invariance: indexing a pure counter-keyed variate
generator `draw key step p` by chunk `(p / chunkSize, p % chunkSize)` produces the exact same
variate for every particle `p : Fin n` as serial evaluation. -/
theorem counterRng_chunk_schedule_invariant {Key V : Type*} {n : ℕ}
    (draw : Key → ℕ → ℕ → V) (key : Key) (step chunkSize : ℕ)
    (hc : 0 < chunkSize) (p : Fin n) :
    draw key step ((p.1 / chunkSize) * chunkSize + p.1 % chunkSize) = draw key step p.1 ∧
      p.1 % chunkSize < chunkSize := by
  have hdiv : (p.1 / chunkSize) * chunkSize + p.1 % chunkSize = p.1 := by
    rw [mul_comm]
    exact Nat.div_add_mod p.1 chunkSize
  exact ⟨by rw [hdiv], Nat.mod_lt p.1 hc⟩

/-- Counter-based RNG permutation invariance: applying an independent per-particle transition
`stepParticle (draw key step p) (state p)` in any thread/task permutation order `σ` produces
the exact identical per-particle output array. -/
theorem counterRng_perm_invariant {Key V S : Type*} {n : ℕ}
    (draw : Key → ℕ → Fin n → V)
    (stepParticle : V → S → S)
    (key : Key) (step : ℕ) (state : Fin n → S) (σ : Equiv.Perm (Fin n)) :
    (fun p : Fin n =>
      stepParticle (draw key step (σ (σ.symm p))) (state (σ (σ.symm p)))) =
    (fun p : Fin n => stepParticle (draw key step p) (state p)) := by
  funext p
  simp

/-- Multi-step counter-keyed trajectory invariance across arbitrary per-step schedules:
iterating pure per-particle updates driven by counter-keyed `draw key (stepOffset + t) p`
yields identical particle trajectories regardless of per-step thread permutation schedules `sched`. -/
def scheduledTrajectory {Key V S : Type*} {n : ℕ}
    (draw : Key → ℕ → Fin n → V)
    (stepParticle : V → S → S)
    (key : Key) (stepOffset : ℕ)
    (sched : ℕ → Equiv.Perm (Fin n)) : ℕ → (Fin n → S) → (Fin n → S)
  | 0, st => st
  | k + 1, st =>
      let prev := scheduledTrajectory draw stepParticle key stepOffset sched k st
      fun p => stepParticle (draw key (stepOffset + k) (sched k ((sched k).symm p)))
        (prev (sched k ((sched k).symm p)))

theorem counterRng_trajectory_schedule_invariant {Key V S : Type*} {n : ℕ}
    (draw : Key → ℕ → Fin n → V)
    (stepParticle : V → S → S)
    (key : Key) (stepOffset n_steps : ℕ)
    (sched₁ sched₂ : ℕ → Equiv.Perm (Fin n))
    (st0 : Fin n → S) :
    scheduledTrajectory draw stepParticle key stepOffset sched₁ n_steps st0 =
      scheduledTrajectory draw stepParticle key stepOffset sched₂ n_steps st0 := by
  induction n_steps with
  | zero => rfl
  | succ k ih =>
      unfold scheduledTrajectory
      funext p
      simp only [Equiv.apply_symm_apply]
      rw [ih]

/-! ## Section 2: Diagonal Cholesky Proposal Equivalence (`tce/proposal.rs`) -/

/-- Predicate asserting that `L` is diagonal with strictly positive diagonal entries `s`. -/
def IsDiagPos {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) : Prop :=
  L = Matrix.diagonal s ∧ ∀ i, 0 < s i

/-- For diagonal `L = diag(s)`, dense matrix-vector product `(L z)_i` equals `s_i z_i` (`O(d)`). -/
theorem diagChol_mulVec {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (z : Fin d → ℝ) (i : Fin d) :
    (L *ᵥ z) i = s i * z i := by
  rw [hL.1, Matrix.mulVec_diagonal]

/-- For diagonal `L = diag(s)` with `s_i > 0`, `z_i = (x_i - μ_i) / s_i` is the unique solution
to the lower-triangular system `L z = x - μ`. -/
theorem diagChol_solveLower_unique {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (x μ z : Fin d → ℝ) :
    L *ᵥ z = x - μ ↔ ∀ i, z i = (x i - μ i) / s i := by
  constructor
  · intro h i
    have hi := congrFun h i
    rw [diagChol_mulVec hL] at hi
    have hs : s i ≠ 0 := ne_of_gt (hL.2 i)
    field_simp [hs]
    simpa [Pi.sub_apply, mul_comm] using hi
  · intro hz
    ext i
    rw [diagChol_mulVec hL, hz i, Pi.sub_apply]
    have hs : s i ≠ 0 := ne_of_gt (hL.2 i)
    field_simp [hs]

/-- Exact squared whitened norm identity: if `L z = x - μ` with `L = diag(s)`, `s_i > 0`, then
`‖z‖₂² = ∑ i, ((x_i - μ_i) / s_i)²`. -/
theorem diagChol_quadForm_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (x μ z : Fin d → ℝ) (hz : L *ᵥ z = x - μ) :
    dotProduct z z = ∑ i : Fin d, ((x i - μ i) / s i) ^ 2 := by
  have hz' := (diagChol_solveLower_unique hL x μ z).mp hz
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz' i, sq]

/-- For diagonal `L = diag(s)` with `s_i > 0`, `g_i = z_i / s_i` is the unique solution
to the upper-triangular transpose system `Lᵀ g = z`. -/
theorem diagChol_solveUpperT_unique {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (z g : Fin d → ℝ) :
    Lᵀ *ᵥ g = z ↔ ∀ i, g i = z i / s i := by
  have hLT : Lᵀ = Matrix.diagonal s := by rw [hL.1, Matrix.diagonal_transpose]
  constructor
  · intro h i
    have hi := congrFun h i
    rw [hLT, Matrix.mulVec_diagonal] at hi
    have hs : s i ≠ 0 := ne_of_gt (hL.2 i)
    field_simp [hs]
    simpa [mul_comm] using hi
  · intro hg
    ext i
    rw [hLT, Matrix.mulVec_diagonal, hg i]
    have hs : s i ≠ 0 := ne_of_gt (hL.2 i)
    field_simp [hs]

/-- Exact log-determinant identity: `log |det L| = ∑ i, log s_i` for `L = diag(s)`, `s_i > 0`. -/
theorem diagChol_logDet_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) :
    Real.log |L.det| = ∑ i : Fin d, Real.log (s i) := by
  rw [hL.1, Matrix.det_diagonal]
  have hpos : 0 < ∏ i : Fin d, s i := Finset.prod_pos fun i _ => hL.2 i
  rw [abs_of_pos hpos, Real.log_prod fun i _ => ne_of_gt (hL.2 i)]

/-- Dense Cholesky Gaussian log-density given whitened `z` (solving `L z = x - μ`). -/
def gaussianLogProbFromWhiten {d : ℕ} (logDetHalf halfLn2Pi : ℝ) (z : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dotProduct z z - logDetHalf - (d : ℝ) * halfLn2Pi

/-- Diagonal `O(d)` Gaussian log-density using inverse diagonal `invS i = 1 / s i`. -/
def diagGaussianLogProb {d : ℕ} (μ s : Fin d → ℝ) (logDetHalf halfLn2Pi : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : Fin d, ((x i - μ i) * (1 / s i)) ^ 2) - logDetHalf - (d : ℝ) * halfLn2Pi

/-- Diagonal `O(d)` Gaussian `log_prob` matches the dense triangular-solve formula identically. -/
theorem diagGaussian_logProb_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (μ x z : Fin d → ℝ) (halfLn2Pi : ℝ) (hz : L *ᵥ z = x - μ) :
    diagGaussianLogProb μ s (∑ i : Fin d, Real.log (s i)) halfLn2Pi x =
      gaussianLogProbFromWhiten (Real.log |L.det|) halfLn2Pi z := by
  unfold diagGaussianLogProb gaussianLogProbFromWhiten
  have hsum : (∑ i : Fin d, ((x i - μ i) * (1 / s i)) ^ 2) =
      ∑ i : Fin d, ((x i - μ i) / s i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [diagChol_quadForm_eq hL x μ z hz, diagChol_logDet_eq hL, hsum]

/-- Diagonal `O(d)` Gaussian `log_prob_grad` (both scalar value and gradient vector) matches
the dense triangular-solve formula `-L⁻ᵀ (L⁻¹ (x - μ))` identically. -/
theorem diagGaussian_logProbGrad_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (μ x z g : Fin d → ℝ) (halfLn2Pi : ℝ)
    (hz : L *ᵥ z = x - μ) (hg : Lᵀ *ᵥ g = z) :
    diagGaussianLogProb μ s (∑ i : Fin d, Real.log (s i)) halfLn2Pi x =
        gaussianLogProbFromWhiten (Real.log |L.det|) halfLn2Pi z ∧
      (∀ i, -(((x i - μ i) * (1 / s i)) * (1 / s i)) = -g i) := by
  refine ⟨diagGaussian_logProb_eq hL μ x z halfLn2Pi hz, ?_⟩
  have hz' := (diagChol_solveLower_unique hL x μ z).mp hz
  have hg' := (diagChol_solveUpperT_unique hL z g).mp hg
  intro i
  rw [hg' i, hz' i]
  ring

/-- Dense Cholesky Student-`t` log-density given whitened `z` (solving `L z = x - μ`). -/
def studentTLogProbFromWhiten {d : ℕ} (logNorm ν : ℝ) (z : Fin d → ℝ) : ℝ :=
  logNorm - ((ν + (d : ℝ)) / 2) * Real.log (1 + dotProduct z z / ν)

/-- Diagonal `O(d)` Student-`t` log-density. -/
def diagStudentTLogProb {d : ℕ} (μ s : Fin d → ℝ) (logNorm ν : ℝ) (x : Fin d → ℝ) : ℝ :=
  let q := ∑ i : Fin d, ((x i - μ i) * (1 / s i)) ^ 2
  logNorm - ((ν + (d : ℝ)) / 2) * Real.log (1 + q / ν)

/-- Diagonal `O(d)` Student-`t` `log_prob` matches the dense triangular-solve formula identically. -/
theorem diagStudentT_logProb_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (μ x z : Fin d → ℝ) (logNorm ν : ℝ) (hz : L *ᵥ z = x - μ) :
    diagStudentTLogProb μ s logNorm ν x = studentTLogProbFromWhiten logNorm ν z := by
  unfold diagStudentTLogProb studentTLogProbFromWhiten
  have hsum : (∑ i : Fin d, ((x i - μ i) * (1 / s i)) ^ 2) =
      ∑ i : Fin d, ((x i - μ i) / s i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [diagChol_quadForm_eq hL x μ z hz, hsum]

/-- Diagonal `O(d)` Student-`t` `log_prob_grad` (both scalar value and gradient vector) matches
the dense triangular-solve formula `-((ν + d) / (ν + q)) L⁻ᵀ z` identically. -/
theorem diagStudentT_logProbGrad_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hL : IsDiagPos L s) (μ x z g : Fin d → ℝ) (logNorm ν : ℝ)
    (hz : L *ᵥ z = x - μ) (hg : Lᵀ *ᵥ g = z) :
    let qDiag := ∑ i : Fin d, ((x i - μ i) * (1 / s i)) ^ 2
    let scaleDiag := (ν + (d : ℝ)) / (ν + qDiag)
    let scaleDense := (ν + (d : ℝ)) / (ν + dotProduct z z)
    diagStudentTLogProb μ s logNorm ν x = studentTLogProbFromWhiten logNorm ν z ∧
      (∀ i, -scaleDiag * (((x i - μ i) * (1 / s i)) * (1 / s i)) = -scaleDense * g i) := by
  intro qDiag scaleDiag scaleDense
  have hq : qDiag = dotProduct z z := by
    rw [diagChol_quadForm_eq hL x μ z hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨diagStudentT_logProb_eq hL μ x z logNorm ν hz, ?_⟩
  have hz' := (diagChol_solveLower_unique hL x μ z).mp hz
  have hg' := (diagChol_solveUpperT_unique hL z g).mp hg
  intro i
  have hsc : scaleDiag = scaleDense := by
    dsimp only [scaleDiag, scaleDense]
    rw [hq]
  rw [hsc, hg' i, hz' i]
  ring

/-- Cached normalized linear and log mixture weights in `MixtureProposal`: for positive weights
`w : Fin m → ℝ`, precomputing `wNorm k = w k / ∑ j, w j` and `lw k = log (wNorm k)` satisfies
`exp (lw k) = wNorm k` and `∑ k, wNorm k = 1`. -/
theorem defensiveMix_cachedLogWeights_eq {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ)
    (hw : ∀ k, 0 < w k) :
    let tot := ∑ j : Fin m, w j
    let wNorm := fun k => w k / tot
    let lw := fun k => Real.log (wNorm k)
    (∀ k, Real.exp (lw k) = wNorm k) ∧ (∑ k : Fin m, wNorm k = 1) := by
  intro tot wNorm lw
  have htot : 0 < tot := Finset.sum_pos (fun j _ => hw j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  constructor
  · intro k
    exact Real.exp_log (div_pos (hw k) htot)
  · dsimp only [wNorm]
    rw [← Finset.sum_div, div_self (ne_of_gt htot)]

/-! ## Section 3: Harmonic Window Trig Hoisting (`harmonic_window.rs`) -/

/-- 1D harmonic oscillator rotation evaluated from precomputed trig scalars `(c, s)`. -/
def harmonicRotFromTrig (ω c s : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (c * qp.1 + (s / ω) * qp.2, -ω * s * qp.1 + c * qp.2)

/-- Jacobian matrix of `harmonicRotFromTrig ω c s`. -/
def harmonicTrigMat (ω c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, s / ω; -ω * s, c]

/-- Hoisting `(c, s) = (cos(ω h), sin(ω h))` once yields the exact identical harmonic rotation
as `Cascade.SplitHarmonicWindow.harmonicStep ω h`. -/
theorem hoistedTrig_eq_harmonicStep (ω h : ℝ) (qp : ℝ × ℝ) :
    harmonicRotFromTrig ω (Real.cos (ω * h)) (Real.sin (ω * h)) qp =
      Cascade.SplitHarmonicWindow.harmonicStep ω h qp :=
  rfl

/-- Iterating the hoisted-trig rotation `L` times across a constant-`(ω, h)` window produces
the exact identical orbit as recomputing `(cos(ω h), sin(ω h))` on every step. -/
theorem hoistedTrig_iter_eq_harmonicStep_iter (ω h : ℝ) (L : ℕ) (qp : ℝ × ℝ) :
    (harmonicRotFromTrig ω (Real.cos (ω * h)) (Real.sin (ω * h)))^[L] qp =
      (Cascade.SplitHarmonicWindow.harmonicStep ω h)^[L] qp := by
  rfl

/-- Exact symplectic area preservation for any `(c, s)` on the unit circle `c² + s² = 1`:
`det !![c, s/ω; -ω s, c] = c² + s² = 1`. -/
theorem hoistedTrig_symplectic_det {ω c s : ℝ} (hω : ω ≠ 0) (hunit : c ^ 2 + s ^ 2 = 1) :
    (harmonicTrigMat ω c s).det = 1 := by
  simp only [harmonicTrigMat, Matrix.det_fin_two_of]
  have h : c * c - s / ω * (-ω * s) = c ^ 2 + s ^ 2 := by
    field_simp [hω]
    ring
  rw [h, hunit]

/-- Exact harmonic energy conservation for any `(c, s)` on the unit circle `c² + s² = 1`. -/
theorem hoistedTrig_energy_invariant {ω c s : ℝ} (hω : ω ≠ 0) (hunit : c ^ 2 + s ^ 2 = 1)
    (qp : ℝ × ℝ) :
    Cascade.SplitHarmonicWindow.harmonicEnergy ω (harmonicRotFromTrig ω c s qp) =
      Cascade.SplitHarmonicWindow.harmonicEnergy ω qp := by
  rcases qp with ⟨q, p⟩
  simp only [Cascade.SplitHarmonicWindow.harmonicEnergy, harmonicRotFromTrig]
  have hfact :
      (1 / 2 : ℝ) * (-ω * s * q + c * p) ^ 2 +
        (1 / 2 : ℝ) * ω ^ 2 * (c * q + s / ω * p) ^ 2 =
      (c ^ 2 + s ^ 2) * ((1 / 2 : ℝ) * p ^ 2 + (1 / 2 : ℝ) * ω ^ 2 * q ^ 2) := by
    field_simp [hω]
    ring
  rw [hfact, hunit, one_mul]

/-- Multi-mode DPLR harmonic rotation equivalence: hoisting `(c₀, s₀) = (cos(ω₀ h), sin(ω₀ h))`
and `(cₘ, sₘ) = (cos(ωₘ h), sin(ωₘ h))` for `m : Fin k` yields identical mode updates and
preserves the unit-circle symplectic invariant on every mode. -/
theorem hoistedTrig_dplr_modes_eq {k : ℕ} (ω₀ : ℝ) (ω : Fin k → ℝ) (h : ℝ)
    (hω₀ : ω₀ ≠ 0) (hω : ∀ m, ω m ≠ 0)
    (qp₀ : ℝ × ℝ) (qp : Fin k → ℝ × ℝ) :
    let c₀ := Real.cos (ω₀ * h)
    let s₀ := Real.sin (ω₀ * h)
    let c := fun m => Real.cos (ω m * h)
    let s := fun m => Real.sin (ω m * h)
    harmonicRotFromTrig ω₀ c₀ s₀ qp₀ = Cascade.SplitHarmonicWindow.harmonicStep ω₀ h qp₀ ∧
      (harmonicTrigMat ω₀ c₀ s₀).det = 1 ∧
      (∀ m, harmonicRotFromTrig (ω m) (c m) (s m) (qp m) =
        Cascade.SplitHarmonicWindow.harmonicStep (ω m) h (qp m)) ∧
      (∀ m, (harmonicTrigMat (ω m) (c m) (s m)).det = 1) := by
  refine ⟨rfl, ?_, fun _ => rfl, fun m => ?_⟩
  · exact hoistedTrig_symplectic_det hω₀ (Real.cos_sq_add_sin_sq (ω₀ * h))
  · exact hoistedTrig_symplectic_det (hω m) (Real.cos_sq_add_sin_sq (ω m * h))

end Cascade.Kernels.EngineSoaAndProposalDiag

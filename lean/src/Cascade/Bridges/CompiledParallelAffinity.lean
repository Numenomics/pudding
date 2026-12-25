import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Defs

/-!
# Execution-Affinity Gating and Determinism for Compiled-Density Parallel Chains

Formalizes the safety and determinism invariants for Win #42 (`perf/10wh-parallel-chains-compiled`):
when a BridgeStan shared library is compiled without `STAN_THREADS=true` and opened with
`NonThreadedPolicy::ProcessGlobalLock`, `numenomics-worker` keeps black-box oracle calls strictly
serialized (`parallel_chains = false`), while allowing Cascade v0.6 to run parallel chains on the
certified pure-Rust `Send + Sync` `CompiledDensity`.

Three invariants are proved:
1. **Exact execution-affinity dispatch** (`effectiveParallel`, `worker_v06_composition_exact`,
   `worker_v06_kill_switch_exact`, `v06_backward_compat_default`, `audit_fallback_restores_serial`,
   `worker_threadpool_sufficient`): parallel execution activates if and only if the user allows
   parallelism and either the oracle is thread-safe or the pure-Rust compiled density certified.
2. **Zero concurrent non-threaded FFI calls** (`compiled_sampling_zero_oracle_calls`,
   `nonthreaded_phase_concurrent_oracle_le_one`, `maxConcurrentOracle_le_one_of_safe`,
   `certified_run_max_concurrent_oracle_le_one`): during parallel compiled sampling, concurrent
   oracle FFI calls are `0`, and across the entire run (including certification, final audit, and
   audit-failure fallback), concurrent non-threaded FFI calls never exceed `1`.
3. **Bit-identical chain determinism** (`parallel_at_eq_serial`, `parallel_list_eq_serial_list`,
   `dispatchRun_bit_identical`, `chain_substreams_disjoint`): indexed scatter-gather over `0..C`
   with independent counter-based per-chain Philox substreams yields literally identical output
   regardless of serial vs parallel scheduling or worker completion order.
-/

namespace Cascade.Bridges.CompiledParallelAffinity

/-! ## 1. Exact Execution-Affinity Dispatch Rule -/

/-- Exact gating predicate: parallel chains are enabled iff the user allows parallelism and either
the oracle itself is thread-safe (`ExecutionAffinity::ConcurrentWorkers`) or a pure-Rust
`CompiledDensity` certified against the oracle. -/
def effectiveParallel (userAllows oracleThreadSafe compiledCertified : Bool) : Bool :=
  userAllows && (oracleThreadSafe || compiledCertified)

/-- Worker-side `V06RunConfig.parallel_chains`: only enabled when the oracle is thread-safe. -/
def workerParallel (userAllows oracleThreadSafe : Bool) : Bool :=
  userAllows && oracleThreadSafe

/-- Worker-side `V06RunConfig.parallel_chains_when_compiled`: opt-in for non-threaded oracles when
the user allows parallelism and the `NUMENOMICS_V06_PARALLEL_COMPILED` kill switch is enabled. -/
def workerParallelWhenCompiled
    (userAllows oracleThreadSafe allowCompiledParallel : Bool) : Bool :=
  userAllows && !oracleThreadSafe && allowCompiledParallel

/-- `V06RunConfig::effective_parallel_chains`: upgrades to parallel only once `CompiledTarget`
certifies; black-box fallback preserves `parallelChains`. -/
def v06SamplingParallel
    (parallelChains parallelWhenCompiled compiledCertified : Bool) : Bool :=
  if compiledCertified then parallelChains || parallelWhenCompiled else parallelChains

/-- Worker-side Rayon thread-pool construction predicate for `--threads K` (`K > 1`). -/
def workerNeedsThreadPool
    (parallelChains parallelWhenCompiled enableCompiled hasModelGraph : Bool) : Bool :=
  parallelChains || (parallelWhenCompiled && enableCompiled && hasModelGraph)

theorem effectiveParallel_false_of_not_userAllows
    (oracleThreadSafe compiledCertified : Bool) :
    effectiveParallel false oracleThreadSafe compiledCertified = false := rfl

theorem effectiveParallel_false_of_serialized_uncompiled (userAllows : Bool) :
    effectiveParallel userAllows false false = false := by
  cases userAllows <;> rfl

theorem effectiveParallel_iff
    (userAllows oracleThreadSafe compiledCertified : Bool) :
    effectiveParallel userAllows oracleThreadSafe compiledCertified = true ↔
      userAllows = true ∧ (oracleThreadSafe = true ∨ compiledCertified = true) := by
  cases userAllows <;> cases oracleThreadSafe <;> cases compiledCertified <;> simp [effectiveParallel]

theorem effectiveParallel_compiled_unlocks :
    effectiveParallel true false true = true := rfl

theorem worker_v06_composition_exact
    (userAllows oracleThreadSafe compiledCertified : Bool) :
    v06SamplingParallel
      (workerParallel userAllows oracleThreadSafe)
      (workerParallelWhenCompiled userAllows oracleThreadSafe true)
      compiledCertified =
    effectiveParallel userAllows oracleThreadSafe compiledCertified := by
  cases userAllows <;> cases oracleThreadSafe <;> cases compiledCertified <;> rfl

theorem worker_v06_kill_switch_exact
    (userAllows oracleThreadSafe compiledCertified : Bool) :
    v06SamplingParallel
      (workerParallel userAllows oracleThreadSafe)
      (workerParallelWhenCompiled userAllows oracleThreadSafe false)
      compiledCertified =
    (userAllows && oracleThreadSafe) := by
  cases userAllows <;> cases oracleThreadSafe <;> cases compiledCertified <;> rfl

theorem v06_backward_compat_default
    (parallelChains compiledCertified : Bool) :
    v06SamplingParallel parallelChains false compiledCertified = parallelChains := by
  cases parallelChains <;> cases compiledCertified <;> rfl

theorem audit_fallback_restores_serial
    (userAllows allowCompiledParallel : Bool) :
    v06SamplingParallel
      (workerParallel userAllows false)
      (workerParallelWhenCompiled userAllows false allowCompiledParallel)
      false = false := by
  cases userAllows <;> cases allowCompiledParallel <;> rfl

theorem worker_threadpool_sufficient
    (userAllows oracleThreadSafe allowCompiledParallel enableCompiled hasModelGraph
      compiledCertified : Bool)
    (hcert : compiledCertified = true → enableCompiled = true ∧ hasModelGraph = true)
    (hpar :
      v06SamplingParallel
        (workerParallel userAllows oracleThreadSafe)
        (workerParallelWhenCompiled userAllows oracleThreadSafe allowCompiledParallel)
        compiledCertified = true) :
    workerNeedsThreadPool
      (workerParallel userAllows oracleThreadSafe)
      (workerParallelWhenCompiled userAllows oracleThreadSafe allowCompiledParallel)
      enableCompiled hasModelGraph = true := by
  cases compiledCertified with
  | false =>
    cases userAllows <;> cases oracleThreadSafe <;> cases allowCompiledParallel <;>
      cases enableCompiled <;> cases hasModelGraph <;>
      simp_all [v06SamplingParallel, workerParallel, workerParallelWhenCompiled,
        workerNeedsThreadPool]
  | true =>
    obtain ⟨hen, hmg⟩ := hcert rfl
    subst hen
    subst hmg
    cases userAllows <;> cases oracleThreadSafe <;> cases allowCompiledParallel <;>
      simp_all [v06SamplingParallel, workerParallel, workerParallelWhenCompiled,
        workerNeedsThreadPool]

/-! ## 2. Zero Concurrent Non-Threaded FFI Calls Invariant -/

/-- Execution phases of `run_cascade_v06_with_model` on a non-threaded oracle. -/
inductive RunPhase where
  | certify
  | sampleCompiled
  | audit
  | sampleOracleFallback
  deriving DecidableEq, Repr

/-- Whether a phase invokes the underlying FFI oracle (`log_density` / `log_density_grad`).
Sampling on pure-Rust `CompiledDensity` makes zero calls to the oracle. -/
def phaseCallsOracle : RunPhase → Bool
  | .certify => true
  | .sampleCompiled => false
  | .audit => true
  | .sampleOracleFallback => true

/-- Active worker threads in each phase for a non-threaded oracle (`oracleThreadSafe = false`).
Certification, post-sampling audit, and audit-failure fallback are strictly single-threaded. -/
def phaseActiveWorkers (k : ℕ) (parallelSampling : Bool) : RunPhase → ℕ
  | .certify => 1
  | .sampleCompiled => if parallelSampling then k else 1
  | .audit => 1
  | .sampleOracleFallback => 1

/-- Concurrent oracle FFI calls in a phase with `workers` active threads. -/
def concurrentOracleCalls (workers : ℕ) (callsOracle : Bool) : ℕ :=
  if callsOracle then workers else 0

/-- Concurrent oracle FFI calls for a concrete `RunPhase`. -/
def phaseConcurrentOracle (k : ℕ) (parallelSampling : Bool) (p : RunPhase) : ℕ :=
  concurrentOracleCalls (phaseActiveWorkers k parallelSampling p) (phaseCallsOracle p)

theorem compiled_sampling_zero_oracle_calls (k : ℕ) (parallelSampling : Bool) :
    phaseConcurrentOracle k parallelSampling .sampleCompiled = 0 := rfl

theorem nonthreaded_phase_concurrent_oracle_le_one
    (k : ℕ) (parallelSampling : Bool) (p : RunPhase) :
    phaseConcurrentOracle k parallelSampling p ≤ 1 := by
  cases p <;> simp [phaseConcurrentOracle, concurrentOracleCalls, phaseActiveWorkers,
    phaseCallsOracle]

/-- Peak concurrent oracle FFI calls over a sequence of execution phases `(workers, callsOracle)`. -/
def maxConcurrentOracle (trace : List (ℕ × Bool)) : ℕ :=
  trace.foldl (fun acc phase => max acc (concurrentOracleCalls phase.1 phase.2)) 0

private theorem maxConcurrentOracle_foldl_le_one
    (trace : List (ℕ × Bool)) (init : ℕ)
    (hinit : init ≤ 1)
    (hsafe : ∀ p ∈ trace, p.2 = false ∨ p.1 ≤ 1) :
    trace.foldl (fun acc phase => max acc (concurrentOracleCalls phase.1 phase.2)) init ≤ 1 := by
  induction trace generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    · have hhd : concurrentOracleCalls hd.1 hd.2 ≤ 1 := by
        rcases hsafe hd (List.mem_cons_self) with hc | hw
        · simp [concurrentOracleCalls, hc]
        · cases hd.2 <;> simp [concurrentOracleCalls, hw]
      exact Nat.max_le.mpr ⟨hinit, hhd⟩
    · intro p hp
      exact hsafe p (List.mem_cons_of_mem hd hp)

theorem maxConcurrentOracle_le_one_of_safe
    (trace : List (ℕ × Bool))
    (hsafe : ∀ p ∈ trace, p.2 = false ∨ p.1 ≤ 1) :
    maxConcurrentOracle trace ≤ 1 :=
  maxConcurrentOracle_foldl_le_one trace 0 (Nat.zero_le 1) hsafe

/-- Full phase trace of a certified run, both when post-sampling audit passes and when it fails
and falls back to the serialized oracle. -/
def certifiedRunTrace (auditPassed : Bool) : List RunPhase :=
  if auditPassed then
    [.certify, .sampleCompiled, .audit]
  else
    [.certify, .sampleCompiled, .audit, .sampleOracleFallback]

theorem certified_run_max_concurrent_oracle_le_one
    (k : ℕ) (parallelSampling auditPassed : Bool) :
    maxConcurrentOracle
      ((certifiedRunTrace auditPassed).map
        (fun p => (phaseActiveWorkers k parallelSampling p, phaseCallsOracle p))) ≤ 1 := by
  apply maxConcurrentOracle_le_one_of_safe
  intro ph hph
  rcases List.mem_map.mp hph with ⟨p, _, rfl⟩
  cases p
  · right; simp [phaseActiveWorkers]
  · left; rfl
  · right; simp [phaseActiveWorkers]
  · right; simp [phaseActiveWorkers]

/-! ## 3. Bit-Identical Chain Determinism Under Arbitrary Parallel Schedules -/

/-- Canonical serial execution over chains `0..C-1`. -/
def execSerial {C : ℕ} {α : Type*} (run : Fin C → α) : List α :=
  (List.finRange C).map run

/-- Result at canonical chain slot `i` when workers execute in an arbitrary completion permutation
`sched : Equiv.Perm (Fin C)` and scatter each output back to its originating chain index. -/
def execParallelAt {C : ℕ} {α : Type*} (sched : Equiv.Perm (Fin C)) (run : Fin C → α)
    (i : Fin C) : α :=
  let completed : Fin C → α := fun j => run (sched j)
  completed (sched.symm i)

/-- Parallel execution collecting the scattered per-chain outputs in canonical order `0..C-1`. -/
def execParallel {C : ℕ} {α : Type*} (sched : Equiv.Perm (Fin C)) (run : Fin C → α) : List α :=
  (List.finRange C).map (execParallelAt sched run)

theorem parallel_at_eq_serial {C : ℕ} {α : Type*}
    (sched : Equiv.Perm (Fin C)) (run : Fin C → α) (i : Fin C) :
    execParallelAt sched run i = run i := by
  simp [execParallelAt]

theorem parallel_list_eq_serial_list {C : ℕ} {α : Type*}
    (sched : Equiv.Perm (Fin C)) (run : Fin C → α) :
    execParallel sched run = execSerial run := by
  unfold execParallel execSerial
  apply List.map_congr_left
  intro i _
  exact parallel_at_eq_serial sched run i

/-- Dispatched run selecting serial or parallel execution based on `useParallel`. -/
def dispatchRun {C : ℕ} {α : Type*}
    (useParallel : Bool) (sched : Equiv.Perm (Fin C)) (run : Fin C → α) : List α :=
  if useParallel then execParallel sched run else execSerial run

theorem dispatchRun_bit_identical {C : ℕ} {α : Type*}
    (userAllows oracleThreadSafe compiledCertified : Bool)
    (sched : Equiv.Perm (Fin C)) (run : Fin C → α) :
    dispatchRun (effectiveParallel userAllows oracleThreadSafe compiledCertified) sched run =
      execSerial run := by
  unfold dispatchRun
  split_ifs
  · exact parallel_list_eq_serial_list sched run
  · rfl

theorem chain_substreams_disjoint {C : ℕ} {K : Type*}
    (substreamKey : Fin C → K) (hinj : Function.Injective substreamKey)
    {i j : Fin C} (hne : i ≠ j) :
    substreamKey i ≠ substreamKey j :=
  fun h => hne (hinj h)

end Cascade.Bridges.CompiledParallelAffinity

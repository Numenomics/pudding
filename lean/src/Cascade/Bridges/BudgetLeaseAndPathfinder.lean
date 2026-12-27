import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Chunked-Lease Hard Budget Safety, Zero-Solve Affine Densities, and Extended-Horizon Upper Bounds

Formalizes the three correctness invariants behind Win #18 of Cascade v0.8:

1. **Chunked-Lease Hard Budget Safety (`cascade/plan.rs`):**
   Models `n` concurrent threads sharing a global `reserved ≤ cap` counter with per-thread
   `(spent_i, lease_i)` satisfying `∑ i, (spent_i + lease_i) = reserved ≤ cap`.
   Proves that:
   - reserving `take = min chunk (cap - reserved)` preserves the invariant (`reserve_valid`),
   - consuming `k ≤ lease_i` units (`k = 1` or `k = 2` for HVP) preserves the invariant
     (`consume_valid`, `consume_one_valid`),
   - returning `k ≤ spent_i` units on an unsupported HVP preserves the invariant
     (`returnToLease_valid`),
   - refunding unspent `lease_i` on `Drop`/`flush` preserves the invariant (`refund_valid`),
     and once all threads flush (`∀ i, lease_i = 0`), `reserved = ∑ i, spent_i ≤ cap`
     (`all_refunded_reserved_eq_spent`),
   - across any arbitrary finite interleaving of these operations, total evaluations across all
     threads never exceed `cap` (`trace_total_spent_le_cap`).

2. **Zero-Solve Affine Gaussian / Student-t Log-Density & Compact L-BFGS Factor
   (`tce/pathfinder.rs` & `cascade/v06/basin_evidence.rs`):**
   - For invertible `L`, `y = μ + L z` satisfies `L⁻¹ (y - μ) = z` (`affine_whiten_cancel`) and
     `‖L⁻¹ (y - μ)‖² = ‖z‖²` (`affine_whiten_norm_sq`), yielding the exact zero-solve Gaussian
     log-density (`gaussian_log_prob_zero_solve`).
   - For scaled Student-t draws `y = μ + s L z`, `L⁻¹ (y - μ) = s z` (`scaled_affine_whiten_cancel`)
     and `‖L⁻¹ (y - μ)‖² = s² ‖z‖²` (`scaled_affine_whiten_norm_sq`), yielding the exact zero-solve
     Student-t log-density (`studentT_log_density_zero_solve`).
   - For the compact L-BFGS square-root factor `F = √α (I - Q Qᵀ) + Q L_B Qᵀ` with `Qᵀ Q = I_r`,
     `F Fᵀ = α (I - Q Qᵀ) + Q (L_B L_Bᵀ) Qᵀ` (`compact_lbfgs_factor_mul_transpose`).

3. **Extended-Horizon `last_before` Monotonicity & Markov Soundness
   (`cascade/v06/basin_evidence.rs`):**
   - Raising the search ceiling `B₁ ≤ B₂` can only tighten (never weaken) the upper bound
     `U(B₂) ≤ U(B₁)` (`cappedUpper_antitone`),
   - Resolves deep traps beyond `B₁` to a finite upper bound `< ⊤` (`cappedUpper_finite_of_witness`),
   - Preserves exact Markov-inequality upper-bound validity for every horizon `B`
     (`cappedUpper_ge_true`, `cappedUpper_markov_sound`).
-/

open MeasureTheory Real
open scoped BigOperators ENNReal Matrix

namespace Cascade.Bridges.BudgetLeaseAndPathfinder

/-! ## 1. Chunked-Lease Hard Budget Safety (`cascade/plan.rs`) -/

/-- State of a shared `EvalBudget` with hard cap `cap` and `n` concurrent chains/guards.
`reserved` is the shared atomic counter (`EvalBudget::used`); each thread `i` has actually
consumed `spent i` evaluations and holds `lease i` pre-reserved unspent evaluations. -/
structure LeaseState (n : ℕ) where
  cap : ℕ
  reserved : ℕ
  spent : Fin n → ℕ
  lease : Fin n → ℕ

/-- The hard-cap accounting invariant: every reserved evaluation is either spent or sitting in
some thread's lease, and total reservations never exceed `cap`. -/
def LeaseState.Valid {n : ℕ} (s : LeaseState n) : Prop :=
  (∑ i : Fin n, (s.spent i + s.lease i)) = s.reserved ∧ s.reserved ≤ s.cap

/-- Initial empty budget state with cap `cap`. -/
def LeaseState.init (n cap : ℕ) : LeaseState n :=
  { cap := cap, reserved := 0, spent := fun _ => 0, lease := fun _ => 0 }

theorem LeaseState.init_valid (n cap : ℕ) : (LeaseState.init n cap).Valid := by
  simp [LeaseState.Valid, LeaseState.init]

/-- Under the accounting invariant, total spent evaluations across all threads never exceed
`cap`. -/
theorem LeaseState.total_spent_le_cap {n : ℕ} {s : LeaseState n} (hs : s.Valid) :
    (∑ i : Fin n, s.spent i) ≤ s.cap := by
  calc
    (∑ i : Fin n, s.spent i)
        ≤ ∑ i : Fin n, (s.spent i + s.lease i) :=
          Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    _ = s.reserved := hs.1
    _ ≤ s.cap := hs.2

/-- Adaptive chunk size `min(256, max(1, remaining / 16))` used by `BudgetedTarget` and
`ChainBudgetGuard`. -/
def adaptiveChunk (remaining : ℕ) : ℕ :=
  min 256 (max 1 (remaining / 16))

theorem adaptiveChunk_take_bounds {remaining : ℕ} (hrem : 0 < remaining) :
    1 ≤ min (adaptiveChunk remaining) remaining ∧
      min (adaptiveChunk remaining) remaining ≤ remaining := by
  unfold adaptiveChunk
  omega

/-- Single-CAS chunked lease reservation by thread `t`: reserves
`take = min chunk (cap - reserved)`. -/
def LeaseState.reserve {n : ℕ} (s : LeaseState n) (t : Fin n) (chunk : ℕ) : LeaseState n :=
  let take := min chunk (s.cap - s.reserved)
  { cap := s.cap
    reserved := s.reserved + take
    spent := s.spent
    lease := Function.update s.lease t (s.lease t + take) }

theorem LeaseState.reserve_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (t : Fin n) (chunk : ℕ) : (s.reserve t chunk).Valid := by
  have hle : s.reserved ≤ s.cap := hs.2
  have htake : min chunk (s.cap - s.reserved) ≤ s.cap - s.reserved := min_le_right _ _
  refine ⟨?_, by dsimp only [LeaseState.reserve]; omega⟩
  dsimp only [LeaseState.reserve]
  have hsum :
      ∑ i : Fin n, (s.spent i + Function.update s.lease t (s.lease t + min chunk (s.cap - s.reserved)) i) =
      (∑ i : Fin n, (s.spent i + s.lease i)) + min chunk (s.cap - s.reserved) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    have herase :
        ∑ i ∈ Finset.univ.erase t,
          (s.spent i + Function.update s.lease t (s.lease t + min chunk (s.cap - s.reserved)) i) =
        ∑ i ∈ Finset.univ.erase t, (s.spent i + s.lease i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase, Function.update_self]
    omega
  rw [hsum, hs.1]

/-- Thread `t` consumes `k` evaluations from its local lease (zero shared-counter traffic). -/
def LeaseState.consume {n : ℕ} (s : LeaseState n) (t : Fin n) (k : ℕ) : LeaseState n :=
  { cap := s.cap
    reserved := s.reserved
    spent := Function.update s.spent t (s.spent t + k)
    lease := Function.update s.lease t (s.lease t - k) }

theorem LeaseState.consume_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (t : Fin n) {k : ℕ} (hk : k ≤ s.lease t) : (s.consume t k).Valid := by
  refine ⟨?_, hs.2⟩
  dsimp only [LeaseState.consume]
  have hsum :
      ∑ i : Fin n, (Function.update s.spent t (s.spent t + k) i +
        Function.update s.lease t (s.lease t - k) i) =
      ∑ i : Fin n, (s.spent i + s.lease i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = t
    · subst h
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne h]
  rw [hsum, hs.1]

/-- Special case of `consume_valid` for a single evaluation (`k = 1`). -/
theorem LeaseState.consume_one_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (t : Fin n) (hl : 0 < s.lease t) : (s.consume t 1).Valid :=
  s.consume_valid hs t hl

/-- Thread `t` returns `k` previously consumed evaluations back to its lease (e.g., when
`log_density_hvp` returns `None`). -/
def LeaseState.returnToLease {n : ℕ} (s : LeaseState n) (t : Fin n) (k : ℕ) : LeaseState n :=
  { cap := s.cap
    reserved := s.reserved
    spent := Function.update s.spent t (s.spent t - k)
    lease := Function.update s.lease t (s.lease t + k) }

theorem LeaseState.returnToLease_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (t : Fin n) {k : ℕ} (hk : k ≤ s.spent t) : (s.returnToLease t k).Valid := by
  refine ⟨?_, hs.2⟩
  dsimp only [LeaseState.returnToLease]
  have hsum :
      ∑ i : Fin n, (Function.update s.spent t (s.spent t - k) i +
        Function.update s.lease t (s.lease t + k) i) =
      ∑ i : Fin n, (s.spent i + s.lease i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = t
    · subst h
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne h]
  rw [hsum, hs.1]

/-- Thread `t` refunds all of its unspent lease on `Drop` or `flush()`. -/
def LeaseState.refund {n : ℕ} (s : LeaseState n) (t : Fin n) : LeaseState n :=
  { cap := s.cap
    reserved := s.reserved - s.lease t
    spent := s.spent
    lease := Function.update s.lease t 0 }

theorem LeaseState.refund_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (t : Fin n) : (s.refund t).Valid := by
  have hle_res : s.lease t ≤ s.reserved := by
    rw [← hs.1]
    calc
      s.lease t ≤ s.spent t + s.lease t := Nat.le_add_left _ _
      _ ≤ ∑ i : Fin n, (s.spent i + s.lease i) :=
        Finset.single_le_sum (f := fun i => s.spent i + s.lease i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ t)
  refine ⟨?_, by dsimp only [LeaseState.refund]; have := hs.2; omega⟩
  dsimp only [LeaseState.refund]
  have hsum :
      (∑ i : Fin n, (s.spent i + Function.update s.lease t 0 i)) + s.lease t =
      ∑ i : Fin n, (s.spent i + s.lease i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    have herase :
        ∑ i ∈ Finset.univ.erase t, (s.spent i + Function.update s.lease t 0 i) =
        ∑ i ∈ Finset.univ.erase t, (s.spent i + s.lease i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase, Function.update_self]
    omega
  have h1 : (∑ i : Fin n, (s.spent i + s.lease i)) = s.reserved := hs.1
  omega

/-- Once every thread has flushed or dropped its unspent lease, the shared counter `reserved`
equals the exact sum of spent evaluations and remains `≤ cap`. -/
theorem LeaseState.all_refunded_reserved_eq_spent {n : ℕ} {s : LeaseState n}
    (hs : s.Valid) (hzero : ∀ i : Fin n, s.lease i = 0) :
    s.reserved = (∑ i : Fin n, s.spent i) ∧ (∑ i : Fin n, s.spent i) ≤ s.cap := by
  have hsum : (∑ i : Fin n, s.spent i) = s.reserved := by
    rw [← hs.1]
    apply Finset.sum_congr rfl
    intro i _
    simp [hzero i]
  exact ⟨hsum.symm, hsum ▸ hs.2⟩

/-- Atomic protocol step executed by any thread in an interleaved concurrent schedule. -/
inductive LeaseOp (n : ℕ) where
  | reserve (t : Fin n) (chunk : ℕ)
  | consume (t : Fin n) (k : ℕ)
  | returnToLease (t : Fin n) (k : ℕ)
  | refund (t : Fin n)

/-- Apply one guarded protocol step (refused `consume`/`returnToLease` leave state unchanged). -/
def LeaseState.step {n : ℕ} (s : LeaseState n) : LeaseOp n → LeaseState n
  | .reserve t chunk => s.reserve t chunk
  | .consume t k => if k ≤ s.lease t then s.consume t k else s
  | .returnToLease t k => if k ≤ s.spent t then s.returnToLease t k else s
  | .refund t => s.refund t

theorem LeaseState.step_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid) (op : LeaseOp n) :
    (s.step op).Valid := by
  cases op with
  | reserve t chunk => exact s.reserve_valid hs t chunk
  | consume t k =>
    dsimp only [LeaseState.step]
    split_ifs with hk
    · exact s.consume_valid hs t hk
    · exact hs
  | returnToLease t k =>
    dsimp only [LeaseState.step]
    split_ifs with hk
    · exact s.returnToLease_valid hs t hk
    · exact hs
  | refund t => exact s.refund_valid hs t

/-- Execute an arbitrary finite interleaving of thread operations. -/
def LeaseState.runTrace {n : ℕ} (s : LeaseState n) (ops : List (LeaseOp n)) : LeaseState n :=
  ops.foldl LeaseState.step s

theorem LeaseState.trace_valid {n : ℕ} {s : LeaseState n} (hs : s.Valid)
    (ops : List (LeaseOp n)) : (s.runTrace ops).Valid := by
  induction ops generalizing s with
  | nil => exact hs
  | cons op rest ih => exact ih (s.step_valid hs op)

/-- End-to-end hard-cap safety: across any concurrent interleaving of chunked leases,
consumptions, HVP refunds, and guard drops/flushes, total evaluations never exceed `cap`. -/
theorem LeaseState.trace_total_spent_le_cap (n cap : ℕ) (ops : List (LeaseOp n)) :
    (∑ i : Fin n, ((LeaseState.init n cap).runTrace ops).spent i) ≤ cap := by
  have hv := LeaseState.trace_valid (LeaseState.init_valid n cap) ops
  have hcap : ((LeaseState.init n cap).runTrace ops).cap = cap := by
    suffices ∀ (s : LeaseState n) (l : List (LeaseOp n)), (s.runTrace l).cap = s.cap from
      this (LeaseState.init n cap) ops
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons op rest ih =>
      rw [LeaseState.runTrace, List.foldl_cons, ← LeaseState.runTrace, ih]
      cases op <;> dsimp [LeaseState.step, LeaseState.reserve, LeaseState.consume,
        LeaseState.returnToLease, LeaseState.refund] <;> split_ifs <;> rfl
  have hle := LeaseState.total_spent_le_cap hv
  rwa [hcap] at hle

/-! ## 2. Zero-Solve Affine Densities & Compact L-BFGS Factor (`pathfinder.rs`, `basin_evidence.rs`) -/

section AffineZeroSolve

variable {d r : ℕ}

/-- For an invertible matrix `L` and `y = μ + L z`, whitening `L⁻¹ (y - μ)` recovers `z`
identically without performing a triangular solve. -/
theorem affine_whiten_cancel (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) :
    L⁻¹.mulVec ((μ + L.mulVec z) - μ) = z := by
  rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec]

/-- Zero-solve Mahalanobis squared norm for Gaussian draws `y = μ + L z`. -/
theorem affine_whiten_norm_sq (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) :
    (∑ i : Fin d, (L⁻¹.mulVec ((μ + L.mulVec z) - μ) i) ^ 2) = ∑ i : Fin d, (z i) ^ 2 := by
  rw [affine_whiten_cancel L hL μ z]

/-- Exact zero-solve Gaussian log-density identity used in `PathState::elbo`. -/
theorem gaussian_log_prob_zero_solve (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) (logDetHalf halfLn2Pi : ℝ) :
    (-(1 / 2 : ℝ) * (∑ i : Fin d, (L⁻¹.mulVec ((μ + L.mulVec z) - μ) i) ^ 2)
      - logDetHalf - (d : ℝ) * halfLn2Pi) =
    (-(1 / 2 : ℝ) * (∑ i : Fin d, (z i) ^ 2) - logDetHalf - (d : ℝ) * halfLn2Pi) := by
  rw [affine_whiten_norm_sq L hL μ z]

/-- For scaled Student-t draws `y = μ + s L z`, whitening `L⁻¹ (y - μ)` equals `s z`. -/
theorem scaled_affine_whiten_cancel (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) (s : ℝ) :
    L⁻¹.mulVec ((μ + s • L.mulVec z) - μ) = s • z := by
  rw [add_sub_cancel_left, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec]

/-- Zero-solve Mahalanobis squared norm for Student-t draws `y = μ + s L z`. -/
theorem scaled_affine_whiten_norm_sq (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) (s : ℝ) :
    (∑ i : Fin d, (L⁻¹.mulVec ((μ + s • L.mulVec z) - μ) i) ^ 2) =
      s ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
  rw [scaled_affine_whiten_cancel L hL μ z s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact zero-solve Student-t log-density identity used in `Reference::draw_with_log_density`. -/
theorem studentT_log_density_zero_solve (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (μ z : Fin d → ℝ) (s dof logNorm : ℝ) :
    (logNorm - (1 / 2 : ℝ) * (dof + (d : ℝ)) *
      Real.log (1 + (∑ i : Fin d, (L⁻¹.mulVec ((μ + s • L.mulVec z) - μ) i) ^ 2) / dof)) =
    (logNorm - (1 / 2 : ℝ) * (dof + (d : ℝ)) *
      Real.log (1 + (s ^ 2 * ∑ i : Fin d, (z i) ^ 2) / dof)) := by
  rw [scaled_affine_whiten_norm_sq L hL μ z s]

/-- Compact L-BFGS square-root covariance factorization used in `pathfinder.rs`:
for orthonormal columns `Qᵀ Q = I_r`, `α ≥ 0`, and `F = √α (I - Q Qᵀ) + Q L_B Qᵀ`,
`F Fᵀ = α (I - Q Qᵀ) + Q (L_B L_Bᵀ) Qᵀ`. -/
theorem compact_lbfgs_factor_mul_transpose
    (Q : Matrix (Fin d) (Fin r) ℝ) (hQ : Qᵀ * Q = 1)
    (L_B : Matrix (Fin r) (Fin r) ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let P := Q * Qᵀ
    let F := Real.sqrt α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P) + Q * L_B * Qᵀ
    F * Fᵀ = α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P) + Q * (L_B * L_Bᵀ) * Qᵀ := by
  intro P F
  have hP_sym : Pᵀ = P := by
    dsimp [P]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q Qᵀ, hQ, Matrix.one_mul]
  have hQ_orth : (1 - P) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    dsimp [P]
    rw [Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  have hQT_orth : Qᵀ * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    dsimp [P]
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
  have h1mP_idem : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hP_idem]
    abel
  have hFt : Fᵀ = Real.sqrt α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P) + Q * L_Bᵀ * Qᵀ := by
    dsimp [F]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_one, hP_sym, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα
  rw [hFt]
  dsimp [F]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have t1 : (Real.sqrt α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) *
      (Real.sqrt α • (1 - P)) = α • (1 - P) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, h1mP_idem]
  have t2 : (Real.sqrt α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) * (Q * L_Bᵀ * Qᵀ) = 0 := by
    rw [Matrix.smul_mul]
    have : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * (Q * L_Bᵀ * Qᵀ) = 0 := by
      calc
        ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * (Q * L_Bᵀ * Qᵀ)
            = (((1 - P) * Q) * L_Bᵀ) * Qᵀ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQ_orth, Matrix.zero_mul, Matrix.zero_mul]
    rw [this, smul_zero]
  have t3 : (Q * L_B * Qᵀ) * (Real.sqrt α • ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) = 0 := by
    rw [Matrix.mul_smul]
    have : (Q * L_B * Qᵀ) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) = 0 := by
      calc
        (Q * L_B * Qᵀ) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)
            = Q * L_B * (Qᵀ * (1 - P)) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQT_orth, Matrix.mul_zero]
    rw [this, smul_zero]
  have t4 : (Q * L_B * Qᵀ) * (Q * L_Bᵀ * Qᵀ) = Q * (L_B * L_Bᵀ) * Qᵀ := by
    calc
      (Q * L_B * Qᵀ) * (Q * L_Bᵀ * Qᵀ)
          = Q * (L_B * ((Qᵀ * Q) * L_Bᵀ)) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (L_B * L_Bᵀ) * Qᵀ := by rw [hQ, Matrix.one_mul]
  rw [t1, t2, t3, t4, add_zero, zero_add]

end AffineZeroSolve

/-! ## 3. Extended-Horizon `last_before` Monotonicity & Markov Soundness (`basin_evidence.rs`) -/

section ExtendedHorizon

/-- Rejection candidates for `last_before` with search horizon `B` above `start`:
real thresholds `z ≤ start + B` where the rejection predicate `P z` holds, embedded in
`EReal` (so an empty set yields `⊤ = +∞`). -/
def horizonSet (start B : ℝ) (P : ℝ → Prop) : Set EReal :=
  { x : EReal | ∃ z : ℝ, x = (z : EReal) ∧ z ≤ start + B ∧ P z }

/-- Exact horizon-capped upper bound `U(B) = inf { z ≤ start + B | P z }` in `EReal`
(returning `⊤ = +∞` when `P` never fires within `start + B`). -/
noncomputable def cappedUpper (start B : ℝ) (P : ℝ → Prop) : EReal :=
  sInf (horizonSet start B P)

/-- Raising the search ceiling `B₁ ≤ B₂` can only tighten (never weaken) the upper bound:
`U(B₂) ≤ U(B₁)`. -/
theorem cappedUpper_antitone (start : ℝ) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (P : ℝ → Prop) :
    cappedUpper start B₂ P ≤ cappedUpper start B₁ P := by
  unfold cappedUpper
  apply sInf_le_sInf
  intro x hx
  rcases hx with ⟨z, rfl, hz, hP⟩
  exact ⟨z, rfl, le_trans hz (by linarith), hP⟩

/-- If `P` never fires within `B₁` (so `U(B₁) = +∞`), but fires at some `z₀ ≤ start + B₂`
(e.g., a deep `-1e8`-nat trap beyond `1e4` but within `1e12`), then `U(B₁) = ⊤` while
`U(B₂) ≤ z₀ < ⊤`. -/
theorem cappedUpper_finite_of_witness (start B₁ B₂ z₀ : ℝ) (P : ℝ → Prop)
    (hnone : ∀ z : ℝ, z ≤ start + B₁ → ¬ P z)
    (hz₀ : z₀ ≤ start + B₂) (hPz₀ : P z₀) :
    cappedUpper start B₁ P = ⊤ ∧ cappedUpper start B₂ P ≤ (z₀ : EReal) ∧
      cappedUpper start B₂ P < ⊤ := by
  have hempty : horizonSet start B₁ P = ∅ := by
    ext x
    simp only [horizonSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨z, -, hz, hP⟩
    exact hnone z hz hP
  have htop : cappedUpper start B₁ P = ⊤ := by
    simp [cappedUpper, hempty]
  have hle : cappedUpper start B₂ P ≤ (z₀ : EReal) :=
    sInf_le ⟨z₀, rfl, hz₀, hPz₀⟩
  have hlt : cappedUpper start B₂ P < ⊤ :=
    lt_of_le_of_lt hle (EReal.coe_lt_top z₀)
  exact ⟨htop, hle, hlt⟩

/-- Deterministic validity: if the evidence statistic `E` is monotone in `z` and does not
exceed `level` at the true log-mass `z*`, then `(z* : EReal) ≤ cappedUpper start B (level ≤ E ·)`
for EVERY horizon `B`. -/
theorem cappedUpper_ge_true (start B zStar : ℝ) (E : ℝ → ℝ≥0∞) (level : ℝ≥0∞)
    (hmono : Monotone E) (hpass : E zStar < level) :
    (zStar : EReal) ≤ cappedUpper start B (fun z => level ≤ E z) := by
  unfold cappedUpper
  apply le_sInf
  intro x hx
  rcases hx with ⟨z, rfl, _, hrej⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hlt
  have hlt' : z < zStar := lt_of_not_ge hlt
  have hle : E z ≤ E zStar := hmono hlt'.le
  exact not_lt_of_ge (le_trans hrej hle) hpass

/-- Markov-inequality upper-bound soundness at ANY search horizon `B`:
if `E ω z` is monotone in `z`, measurable at `z*`, and has e-value expectation
`∫⁻ ω, E ω z* ∂μ ≤ 1`, then the probability that `cappedUpper start B` falls below the true
log-mass `z*` is at most `1 / level`. -/
theorem cappedUpper_markov_sound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (start B zStar : ℝ) (E : Ω → ℝ → ℝ≥0∞) (level : ℝ≥0∞)
    (hmono : ∀ ω, Monotone (E ω))
    (hmeas : AEMeasurable (fun ω => E ω zStar) μ)
    (heval : ∫⁻ ω, E ω zStar ∂μ ≤ 1)
    (hlevel : level ≠ 0) (htop : level ≠ ⊤) :
    μ { ω | cappedUpper start B (fun z => level ≤ E ω z) < (zStar : EReal) } ≤
      1 / level := by
  have hsub :
      { ω | cappedUpper start B (fun z => level ≤ E ω z) < (zStar : EReal) } ⊆
      { ω | level ≤ E ω zStar } := by
    intro ω hω
    by_contra hlt
    have hlt' : E ω zStar < level := lt_of_not_ge hlt
    have hge := cappedUpper_ge_true start B zStar (E ω) level (hmono ω) hlt'
    exact not_lt_of_ge hge hω
  calc
    μ { ω | cappedUpper start B (fun z => level ≤ E ω z) < (zStar : EReal) }
        ≤ μ { ω | level ≤ E ω zStar } := measure_mono hsub
    _ ≤ (∫⁻ ω, E ω zStar ∂μ) / level :=
        mul_meas_ge_le_lintegral₀ hmeas level |>.trans_eq (by rfl) |> fun h =>
          (ENNReal.le_div_iff_mul_le (Or.inl hlevel) (Or.inl htop)).mpr (by rw [mul_comm]; exact h)
    _ ≤ 1 / level := ENNReal.div_le_div_right heval level

end ExtendedHorizon

end Cascade.Bridges.BudgetLeaseAndPathfinder

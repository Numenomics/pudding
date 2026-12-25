import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Algorithmic Identities for `levy_curl`, `crown_os`, and `stein_sos`

Formal verification of the mathematical identities underlying the Win #34 optimizations in
`numenomics-algo`:

1. **Checkerboard Skew-Symmetric Curl Gauge (`levy_curl.rs`)**:
   - Skew-symmetry `J_checker d c i k = - J_checker d c k i`, vanishing quadratic form
     `gᵀ J g = 0`, and zero trace (zero divergence).
   - Exact `O(d)` alternating prefix-suffix formula for `(J_checker d c) *ᵥ g`.

2. **Batched Rejection Prefix-Order Exactness & Tilted Inverse-CDF (`crown_os.rs`)**:
   - For any deterministic proposal stream `f : ℕ → Option α` and any partition of `[0, M)`
     into consecutive batches, scanning each batch in ascending index order produces the
     exact same accepted output sequence and stopping proposal count as batch-size-1
     sequential sampling.
   - Precomputed tilted inverse-CDF equivalence for both `a > 0` and `a < 0` branches.

3. **Woodbury Linear Solve & PSD Cone Projection (`stein_sos.rs`)**:
   - Exact Woodbury inverse identity for `(D + μ • (Eᵀ * E))` reducing the `n_vars × n_vars`
     ADMM normal equations to the `n_eq × n_eq` capacitance system `S = μ⁻¹ • 1 + E D⁻¹ Eᵀ`.
   - Exact PSD cone projection factorization `∑_{λ_k > 0} λ_k u_k u_kᵀ = U_+ U_+ᵀ`,
     symmetry, and quadratic-form non-negativity `vᵀ (U_+ U_+ᵀ) v = ∑_k (U_+ᵀ v)_k² ≥ 0`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.AlgoCurlCrownSteinIdentities

/-! ## 1. Checkerboard Skew-Symmetric Curl Gauge (`levy_curl.rs`) -/

/-- Checkerboard skew-symmetric curl matrix `J` of dimension `d` with amplitude `c`:
    `J_{i,k} = (-1)^(i+k) * c` for `k > i`, `-(-1)^(i+k) * c` for `k < i`, and `0` on the diagonal. -/
def J_checker (d : ℕ) (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i k =>
    if k > i then ((-1 : ℝ) ^ (i.val + k.val)) * c
    else if k < i then -((-1 : ℝ) ^ (i.val + k.val)) * c
    else 0

/-- Diagonal entries of `J_checker` vanish. -/
theorem J_checker_diag (d : ℕ) (c : ℝ) (i : Fin d) :
    J_checker d c i i = 0 := by
  simp [J_checker]

/-- `J_checker` is skew-symmetric: `J_{i,k} = -J_{k,i}`. -/
theorem J_checker_skew (d : ℕ) (c : ℝ) (i k : Fin d) :
    J_checker d c i k = -J_checker d c k i := by
  unfold J_checker
  by_cases h1 : k > i
  · have h2 : ¬ (i > k) := not_lt.mpr (le_of_lt h1)
    simp only [h1, h2, ↓reduceIte, Nat.add_comm k.val i.val]
    ring
  · by_cases h2 : k < i
    · simp only [h1, h2, ↓reduceIte, Nat.add_comm k.val i.val]
      ring
    · have hEq : i = k := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hEq
      simp

/-- Matrix transpose form of skew-symmetry: `Jᵀ = -J`. -/
theorem J_checker_transpose (d : ℕ) (c : ℝ) :
    (J_checker d c)ᵀ = -J_checker d c := by
  ext i k
  simp [Matrix.transpose_apply, J_checker_skew d c k i]

/-- Zero trace (zero divergence of a constant skew-symmetric curl gauge). -/
theorem J_checker_trace_zero (d : ℕ) (c : ℝ) :
    Matrix.trace (J_checker d c) = 0 := by
  simp [Matrix.trace, Matrix.diag, J_checker_diag]

/-- Vanishing quadratic form `gᵀ (J g) = 0` for any gradient vector `g`. -/
theorem J_checker_quadForm_zero (d : ℕ) (c : ℝ) (g : Fin d → ℝ) :
    dotProduct g ((J_checker d c) *ᵥ g) = 0 := by
  have hsum :
      dotProduct g ((J_checker d c) *ᵥ g) + dotProduct g ((J_checker d c) *ᵥ g) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [J_checker_skew d c k i]
    ring
  linarith

/-- Exact `O(d)` alternating prefix-suffix identity for `(J_checker d c) *ᵥ g`:
    `∑ k, J_{i,k} g_k = (-1)^i c ((∑ k, (-1)^k g_k) - 2 (∑_{k < i} (-1)^k g_k) - (-1)^i g_i)`. -/
theorem J_checker_mulVec_prefix_suffix (d : ℕ) (c : ℝ) (g : Fin d → ℝ) (i : Fin d) :
    ((J_checker d c) *ᵥ g) i =
      (-1 : ℝ) ^ i.val * c *
        ((∑ k : Fin d, (-1 : ℝ) ^ k.val * g k)
          - 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin d => k < i), (-1 : ℝ) ^ k.val * g k)
          - (-1 : ℝ) ^ i.val * g i) := by
  let s : Fin d → ℝ := fun k => (-1 : ℝ) ^ k.val * g k
  have hfilter :
      (∑ k ∈ Finset.univ.filter (fun k : Fin d => k < i), s k) =
        ∑ k : Fin d, if k < i then s k else 0 := by
    rw [Finset.sum_filter]
  have hdiag : s i = ∑ k : Fin d, if k = i then s k else 0 := by
    simp
  have hrhs_inner :
      (∑ k : Fin d, s k)
        - 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin d => k < i), s k)
        - s i
      = ∑ k : Fin d, (s k - 2 * (if k < i then s k else 0) - (if k = i then s k else 0)) := by
    rw [hfilter, hdiag, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  change (∑ k : Fin d, J_checker d c i k * g k) =
    (-1 : ℝ) ^ i.val * c *
      ((∑ k : Fin d, s k)
        - 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin d => k < i), s k)
        - s i)
  rw [hrhs_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold J_checker
  dsimp only [s]
  by_cases hgt : k > i
  · have hlt : ¬ (k < i) := not_lt.mpr (le_of_lt hgt)
    have hne : k ≠ i := ne_of_gt hgt
    simp only [hgt, hlt, hne, ↓reduceIte, pow_add]
    ring
  · by_cases hlt : k < i
    · have hne : k ≠ i := ne_of_lt hlt
      simp only [hgt, hlt, hne, ↓reduceIte, pow_add]
      ring
    · have heq : k = i := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      simp

/-! ## 2. Batched Rejection Prefix-Order Exactness & Tilted Inverse-CDF (`crown_os.rs`) -/

/-- Scan `len` consecutive proposals from `f` starting at index `start`, appending accepted
    (`some`) draws in ascending index order until `acc.length = target` or the range is
    exhausted. Returns `(accepted_samples, total_proposals_consumed)`. -/
def scanRange {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ℕ → ℕ → List α × ℕ → List α × ℕ
  | _, 0, st => st
  | start, len + 1, (acc, n_props) =>
      if acc.length < target then
        let acc' := match f start with
          | some x => acc ++ [x]
          | none => acc
        scanRange f target (start + 1) len (acc', n_props + 1)
      else
        (acc, n_props)

/-- Once `target` accepted draws have been collected, `scanRange` is a no-op. -/
theorem scanRange_of_ge {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ∀ (len start : ℕ) (st : List α × ℕ),
      target ≤ st.1.length → scanRange f target start len st = st
  | 0, _, _, _ => rfl
  | len + 1, start, (acc, n_props), h => by
      have hnot : ¬ (acc.length < target) := not_lt.mpr h
      simp [scanRange, hnot]

/-- Scanning `[start, start + a)` followed by `[start + a, start + a + b)` is identical to
    scanning `[start, start + a + b)` sequentially one proposal at a time. -/
theorem scanRange_add {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ∀ (a b start : ℕ) (st : List α × ℕ),
      scanRange f target (start + a) b (scanRange f target start a st) =
        scanRange f target start (a + b) st
  | 0, b, start, st => by
      simp [scanRange]
  | a + 1, b, start, (acc, n_props) => by
      by_cases h : acc.length < target
      · have h1 : start + (a + 1) = (start + 1) + a := by omega
        have h2 : (a + 1) + b = (a + b) + 1 := by omega
        rw [h2]
        simp only [scanRange, h, ↓reduceIte]
        rw [h1]
        exact scanRange_add f target a b (start + 1) _
      · have h2 : (a + 1) + b = (a + b) + 1 := by omega
        rw [h2]
        simp only [scanRange, h, ↓reduceIte]
        exact scanRange_of_ge f target b (start + (a + 1)) (acc, n_props) (not_lt.mp h)

/-- Fold a pre-evaluated batch of `Option α` values in ascending index order, matching the
    parallel batch collection loop in `crown_os.rs`. -/
def foldBatch {α : Type*} (target : ℕ) : List (Option α) → List α × ℕ → List α × ℕ
  | [], st => st
  | o :: os, (acc, n_props) =>
      if acc.length < target then
        let acc' := match o with
          | some x => acc ++ [x]
          | none => acc
        foldBatch target os (acc', n_props + 1)
      else
        (acc, n_props)

/-- Evaluating a batch `k ↦ f (start + k)` for `k ∈ [0, len)` (e.g. in parallel) and folding
    the results in ascending order equals `scanRange`. -/
theorem foldBatch_map_range_eq_scanRange {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ∀ (len start : ℕ) (st : List α × ℕ),
      foldBatch target ((List.range len).map (fun k => f (start + k))) st =
        scanRange f target start len st
  | 0, _, _ => rfl
  | len + 1, start, (acc, n_props) => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hcomp :
          (fun k => f (start + k)) ∘ Nat.succ = (fun k => f ((start + 1) + k)) := by
        funext k
        simp only [Function.comp_apply]
        congr 1
        omega
      rw [hcomp, Nat.add_zero]
      by_cases h : acc.length < target
      · simp only [foldBatch, scanRange, h, ↓reduceIte]
        exact foldBatch_map_range_eq_scanRange f target len (start + 1) _
      · simp only [foldBatch, scanRange, h, ↓reduceIte]

/-- Execute batched rejection sampling across an arbitrary sequence of batch sizes `batches`. -/
def runBatches {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ℕ → List ℕ → List α × ℕ → List α × ℕ
  | _, [], st => st
  | start, b :: bs, st =>
      runBatches f target (start + b) bs (scanRange f target start b st)

/-- Any partition of `[start, start + batches.sum)` into consecutive batches yields the exact
    same accepted sequence and stopping proposal count as batch-size-1 sequential sampling. -/
theorem runBatches_eq_scanRange {α : Type*} (f : ℕ → Option α) (target : ℕ) :
    ∀ (batches : List ℕ) (start : ℕ) (st : List α × ℕ),
      runBatches f target start batches st = scanRange f target start batches.sum st
  | [], start, st => by
      simp [runBatches, scanRange]
  | b :: bs, start, st => by
      simp only [runBatches, List.sum_cons]
      rw [runBatches_eq_scanRange f target bs (start + b)]
      exact scanRange_add f target b bs.sum start st

/-- Corollary: for any partition `batches` of `[0, M)` (`batches.sum = M`), batched rejection
    sampling returns the exact same accepted draws and stopping index as sequential sampling. -/
theorem batched_rejection_prefix_exact {α : Type*} (f : ℕ → Option α) (target M : ℕ)
    (batches : List ℕ) (hsum : batches.sum = M) :
    runBatches f target 0 batches ([], 0) = scanRange f target 0 M ([], 0) := by
  rw [runBatches_eq_scanRange, hsum]

/-- `expm1 x = exp x - 1`. -/
def expm1 (x : ℝ) : ℝ := Real.exp x - 1

/-- Precomputed tilted inverse-CDF equivalence (`a < 0` / general form):
    multiplying by precomputed `inv_a = a⁻¹` with `expm1 (a * w)` equals division by `a`. -/
theorem tilted_inv_cdf_precomp_eq (lo hi a u : ℝ) :
    lo + Real.log (1 + u * expm1 (a * (hi - lo))) * a⁻¹ =
      lo + Real.log (1 + u * (Real.exp (a * (hi - lo)) - 1)) / a := by
  simp [expm1, div_eq_mul_inv]

/-- Precomputed tilted inverse-CDF equivalence (`a > 0` branch):
    multiplying by precomputed `inv_a = a⁻¹` with precomputed `exp(-a * w)` equals division by `a`. -/
theorem tilted_inv_cdf_pos_precomp_eq (lo hi a u : ℝ) :
    hi + Real.log (u + (1 - u) * Real.exp (-(a * (hi - lo)))) * a⁻¹ =
      hi + Real.log (u + (1 - u) * Real.exp (-(a * (hi - lo)))) / a := by
  simp [div_eq_mul_inv]

/-- Exact equivalence between the `a > 0` and `a < 0` numerically stable inverse-CDF formulas
    for the truncated exponential density `∝ exp(a x)` on `[lo, hi]` (`a ≠ 0`, `u ∈ [0, 1]`). -/
theorem tilted_inv_cdf_branches_agree (lo hi a u : ℝ) (ha : a ≠ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hi + Real.log (u + (1 - u) * Real.exp (-(a * (hi - lo)))) * a⁻¹ =
      lo + Real.log (1 + u * expm1 (a * (hi - lo))) * a⁻¹ := by
  set w := hi - lo
  have hpos1 : 0 < u + (1 - u) * Real.exp (-(a * w)) := by
    have hexp : 0 < Real.exp (-(a * w)) := Real.exp_pos _
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · linarith
    · have h2 : 0 ≤ (1 - u) * Real.exp (-(a * w)) := mul_nonneg (by linarith) hexp.le
      linarith
  have hpos2 : 0 < 1 + u * expm1 (a * w) := by
    have hexp : 0 < Real.exp (a * w) := Real.exp_pos _
    have hrew : 1 + u * expm1 (a * w) = (1 - u) + u * Real.exp (a * w) := by
      simp only [expm1]; ring
    rw [hrew]
    rcases eq_or_lt_of_le hu1 with rfl | hult
    · linarith
    · have h2 : 0 ≤ u * Real.exp (a * w) := mul_nonneg hu0 hexp.le
      linarith
  have hfac :
      u + (1 - u) * Real.exp (-(a * w)) =
        Real.exp (-(a * w)) * (1 + u * expm1 (a * w)) := by
    simp only [expm1]
    have hcancel : Real.exp (-(a * w)) * Real.exp (a * w) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      u + (1 - u) * Real.exp (-(a * w))
          = u * (Real.exp (-(a * w)) * Real.exp (a * w)) + (1 - u) * Real.exp (-(a * w)) := by
            rw [hcancel, mul_one]
      _ = Real.exp (-(a * w)) * (1 + u * (Real.exp (a * w) - 1)) := by ring
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp]
  have hmul : -(a * w) * a⁻¹ = -w := by
    field_simp [ha]
  rw [add_mul, hmul]
  dsimp only [w]
  ring

/-! ## 3. Exact Woodbury Identity & PSD Cone Projection (`stein_sos.rs`) -/

/-- Exact Woodbury matrix inverse identity for the Stein-SOS ADMM linear system:
    if `D * D_inv = 1`, `μ ≠ 0`, and `S = μ⁻¹ • 1 + E * D_inv * Eᵀ` satisfies `S * S_inv = 1`,
    then `(D + μ • (Eᵀ * E)) * (D_inv - D_inv * Eᵀ * S_inv * E * D_inv) = 1`. -/
theorem woodbury_admm_right_inv {n m : ℕ}
    (D D_inv : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ)
    (S_inv : Matrix (Fin m) (Fin m) ℝ)
    (μ : ℝ)
    (hD : D * D_inv = 1)
    (hμ : μ ≠ 0)
    (hS : (μ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + E * D_inv * Eᵀ) * S_inv = 1) :
    (D + μ • (Eᵀ * E)) * (D_inv - D_inv * Eᵀ * S_inv * E * D_inv) = 1 := by
  have hS_expand :
      μ⁻¹ • S_inv + E * D_inv * Eᵀ * S_inv = 1 := by
    simpa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using hS
  have hE_cancel :
      Eᵀ * S_inv * E * D_inv + μ • (Eᵀ * E * (D_inv * Eᵀ * S_inv * E * D_inv)) =
        μ • (Eᵀ * E * D_inv) := by
    have hsmul :
        μ • (Eᵀ * (μ⁻¹ • S_inv + E * D_inv * Eᵀ * S_inv) * E * D_inv) =
          μ • (Eᵀ * E * D_inv) := by
      rw [hS_expand, Matrix.mul_one]
    have hexp :
        μ • (Eᵀ * (μ⁻¹ • S_inv + E * D_inv * Eᵀ * S_inv) * E * D_inv) =
          Eᵀ * S_inv * E * D_inv + μ • (Eᵀ * E * (D_inv * Eᵀ * S_inv * E * D_inv)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul, Matrix.mul_assoc]
    rw [← hexp, hsmul]
  calc
    (D + μ • (Eᵀ * E)) * (D_inv - D_inv * Eᵀ * S_inv * E * D_inv)
        = D * D_inv - D * (D_inv * Eᵀ * S_inv * E * D_inv)
          + (μ • (Eᵀ * E) * D_inv - μ • (Eᵀ * E) * (D_inv * Eᵀ * S_inv * E * D_inv)) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    _ = 1 - Eᵀ * S_inv * E * D_inv
          + (μ • (Eᵀ * E * D_inv) - μ • (Eᵀ * E * (D_inv * Eᵀ * S_inv * E * D_inv))) := by
          have h1 : D * (D_inv * Eᵀ * S_inv * E * D_inv) = Eᵀ * S_inv * E * D_inv := by
            simp only [← Matrix.mul_assoc, hD, Matrix.one_mul]
          rw [hD, h1, Matrix.smul_mul, Matrix.smul_mul]
    _ = 1 + (μ • (Eᵀ * E * D_inv) -
          (Eᵀ * S_inv * E * D_inv + μ • (Eᵀ * E * (D_inv * Eᵀ * S_inv * E * D_inv)))) := by
          abel
    _ = 1 := by
          rw [hE_cancel, sub_self, add_zero]

/-- Vector solve corollary: applying the Woodbury operator to `b` solves
    `(D + μ • (Eᵀ * E)) *ᵥ x = b` exactly. -/
theorem woodbury_admm_solve {n m : ℕ}
    (D D_inv : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ)
    (S_inv : Matrix (Fin m) (Fin m) ℝ)
    (μ : ℝ) (b : Fin n → ℝ)
    (hD : D * D_inv = 1)
    (hμ : μ ≠ 0)
    (hS : (μ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + E * D_inv * Eᵀ) * S_inv = 1) :
    (D + μ • (Eᵀ * E)) *ᵥ ((D_inv - D_inv * Eᵀ * S_inv * E * D_inv) *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, woodbury_admm_right_inv D D_inv E S_inv μ hD hμ hS, Matrix.one_mulVec]

/-- Positive-eigenvalue factor `U_+` whose `k`-th column is `√(max(λ_k, 0)) · u_k`. -/
def psdFactor {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i k => Real.sqrt (max (lam k) 0) * U i k

/-- Exact PSD cone projection factorization:
    `∑_{λ_k > 0} λ_k u_{i,k} u_{j,k} = (U_+ U_+ᵀ)_{i,j}`. -/
theorem psd_proj_factor_eq {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (i j : Fin m) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < lam k), lam k * U i k * U j k) =
      (psdFactor U lam * (psdFactor U lam)ᵀ) i j := by
  rw [Finset.sum_filter, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [psdFactor, Matrix.transpose_apply]
  have hsq : Real.sqrt (max (lam k) 0) * Real.sqrt (max (lam k) 0) = max (lam k) 0 :=
    Real.mul_self_sqrt (le_max_right (lam k) 0)
  have hmul :
      (Real.sqrt (max (lam k) 0) * U i k) * (Real.sqrt (max (lam k) 0) * U j k) =
        max (lam k) 0 * U i k * U j k := by
    calc
      (Real.sqrt (max (lam k) 0) * U i k) * (Real.sqrt (max (lam k) 0) * U j k)
          = (Real.sqrt (max (lam k) 0) * Real.sqrt (max (lam k) 0)) * U i k * U j k := by ring
      _ = max (lam k) 0 * U i k * U j k := by rw [hsq]
  rw [hmul]
  by_cases hpos : 0 < lam k
  · simp [hpos, max_eq_left hpos.le]
  · have hle : lam k ≤ 0 := not_lt.mp hpos
    simp [hpos, max_eq_right hle]

/-- Symmetry of the PSD projection factor product `U_+ U_+ᵀ`. -/
theorem psd_proj_factor_symm {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    (psdFactor U lam * (psdFactor U lam)ᵀ)ᵀ = psdFactor U lam * (psdFactor U lam)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact quadratic-form identity `vᵀ (U_+ U_+ᵀ) v = ∑_k ((U_+ᵀ v)_k)²`. -/
theorem psd_proj_quadForm_eq_sq_norm {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (v : Fin m → ℝ) :
    dotProduct v ((psdFactor U lam * (psdFactor U lam)ᵀ) *ᵥ v) =
      ∑ k : Fin m, (((psdFactor U lam)ᵀ *ᵥ v) k) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, pow_two]

/-- Positive semi-definiteness: `vᵀ (U_+ U_+ᵀ) v ≥ 0` for every vector `v`. -/
theorem psd_proj_quadForm_nonneg {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((psdFactor U lam * (psdFactor U lam)ᵀ) *ᵥ v) := by
  rw [psd_proj_quadForm_eq_sq_norm]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

end Cascade.Transforms.AlgoCurlCrownSteinIdentities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import Cascade.Transforms.DynamicBlock
import Cascade.Transforms.TakahashiSelectedInverse
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.HoistedGramHsgp
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.SoundRewrite

/-!
# Tridiagonal Gaussian State-Space Model (SSM) Collapse with Arbitrary Missing Observations

Formalizes exact Pass-4 collapse for linear-Gaussian Markov chains of length `T = n + 1 ≥ 1`
on `x : Fin (n + 1) → ℝ` (`Numenomics/numenomics#352`):
- Initial prior `x_0 ~ N(μ_0, τ_0²)` (`τ_0 > 0`),
- Markov transitions `x_{t+1} | x_t ~ N(φ_t x_t + u_t, τ_{t+1}²)` (`τ_{t+1} > 0`),
- Arbitrary pointwise Gaussian observation precision weights `w_t ≥ 0` and explicit Boolean
  observation mask `obsMask : Fin (n + 1) → Bool` (matching `#352`'s
  `DynamicBlockObsWitness::missing_mask`, where masked timestamps contribute `0` precision and
  the log-density / quadratic form is independent of missing `y_t` entries, covering models such
  as `BrownianMotionUnknownScalesMissingMiddle`).

1. **Exact symmetric tridiagonal precision matrix `Q`**:
   Explicit closed-form diagonal and subdiagonal entries, `Qᵀ = Q`, `Q i j = 0` whenever
   `1 < Int.natAbs ((i : ℤ) - (j : ℤ))`, and exact quadratic-form equivalence with the sum of
   Markov transition log-densities plus masked observation log-densities.
2. **Unconditional strict positive definiteness**:
   Explicit unit-lower-bidiagonal innovation matrix `U` (`det U = 1`) giving the congruence
   `Q = Uᵀ diag(τ_k⁻²) U + diag(w)` and exact sum-of-squares identity
   `xᵀ Q x = τ_0⁻² x_0² + ∑_t τ_{t+1}⁻² (x_{t+1} - φ_t x_t)² + ∑_k w_k x_k²`, proving
   `Q.PosDef` for ALL `τ_k > 0` and ALL `w_k ≥ 0` — even when all middle observations are
   missing or `w = 0` everywhere!
3. **Exact `O(T)` lower-bidiagonal Cholesky / Thomas factorization `Q = L Lᵀ` (zero fill-in
   under identity ordering `σ = id`)**:
   Constructs the filtered precision `r_k > 0`, pivot `p_k > 0`, and explicit lower-bidiagonal
   factor `L = ssmChol φ τ w` with `L_{kk} = √p_k > 0`, `L * Lᵀ = Q`,
   `det Q = (∏ L_{kk})²`, `log det Q = 2 * ∑ log L_{kk}`, and zero fill-in outside the
   tridiagonal band (`bandwidth ≤ 1`) under identity ordering `Equiv.refl (Fin (n + 1))`.
4. **Exact `O(T)` Takahashi selected-inverse recursion and `HasDerivAt` log-marginal derivative**:
   Specializes `TakahashiSelectedInverse` to lower-bidiagonal `L` to obtain the exact `O(1)`-per-step
   backward recursions for `(Q⁻¹)_{t+1, t}` and `(Q⁻¹)_{t, t}`, proves
   `tr(Z * Q') = ∑_k Z_{kk} Q'_{kk} + 2 ∑_t Z_{t+1, t} Q'_{t+1, t}` for symmetric tridiagonal `Q'`,
   and proves `tridiag_logMarginal_hasDerivAt` matching `DynamicBlock.logMarginal`, where for
   symmetric tridiagonal `Q'` the trace term `tr(Q⁻¹ * Q')` depends ONLY on the diagonal and
   adjacent subdiagonal entries of `Q⁻¹` (alongside the mode solve `m = Q⁻¹ b`).
5. **Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`)**:
   Eliminates the latent state chain `x : Fin (n + 1) → ℝ` from `Θ × (Fin (n + 1) → ℝ)` to `Θ`
   with exact reduced marginal log-density (combining Lean's abstract `Q⁻¹ *ᵥ b` solve with the
   bidiagonal Cholesky log-determinant `∑ log L_{kk}` realized in `O(T)` by an imperative
   Thomas/bidiagonal solver) and exact conditional Gaussian reconstruction kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Part C.1: Tridiagonal SSM Precision Matrix and Exact Quadratic Form -/

/-- Diagonal entry `Q_{k, k}` of the tridiagonal Gaussian SSM precision matrix:
`τ_k⁻² + φ_k² τ_{k+1}⁻² + w_k` for `k < n`, and `τ_n⁻² + w_n` for `k = n`. -/
def ssmDiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  (τ k ^ 2)⁻¹ +
    (if h : k.val < n then (φ ⟨k.val, h⟩) ^ 2 * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹ else 0) +
    w k

/-- Subdiagonal (and superdiagonal) entry `Q_{t+1, t} = Q_{t, t+1} = -φ_t τ_{t+1}⁻²`. -/
def ssmSubdiag {n : ℕ} (φ : Fin n → ℝ) (τ : Fin (n + 1) → ℝ) (t : Fin n) : ℝ :=
  -(φ t) * (τ t.succ ^ 2)⁻¹

/-- Symmetric tridiagonal precision matrix `Q ∈ ℝ^{(n+1) × (n+1)}` for the Markov Gaussian
state-space model with transition slopes `φ`, innovation scales `τ`, and observation precision
weights `w`. -/
def ssmPrecision {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      ssmDiag φ τ w i
    else if h1 : j.val + 1 = i.val then
      ssmSubdiag φ τ ⟨j.val, by omega⟩
    else if h2 : i.val + 1 = j.val then
      ssmSubdiag φ τ ⟨i.val, by omega⟩
    else
      0

/-- Natural linear parameter `b ∈ ℝ^{n+1}` combining initial prior `(μ_0, τ_0)`, transition
drifts `u_t`, and pointwise linear observation terms `η_k`. -/
def ssmLinear {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ η : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (if hk0 : k.val = 0 then μ₀ * (τ 0 ^ 2)⁻¹ else u ⟨k.val - 1, by omega⟩ * (τ k ^ 2)⁻¹) -
    (if hkn : k.val < n then
      φ ⟨k.val, hkn⟩ * u ⟨k.val, hkn⟩ * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
    else 0) +
    η k

/-- Constant log-density offset `c_prior` of the Markov Gaussian prior chain
`x_0 ~ N(μ_0, τ_0²)`, `x_{t+1} | x_t ~ N(φ_t x_t + u_t, τ_{t+1}²)`. -/
def ssmPriorConst {n : ℕ} (μ₀ : ℝ) (u : Fin n → ℝ) (τ : Fin (n + 1) → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (μ₀ ^ 2 * (τ 0 ^ 2)⁻¹ + ∑ t : Fin n, (u t) ^ 2 * (τ t.succ ^ 2)⁻¹) -
    (∑ k : Fin (n + 1), Real.log (τ k)) -
    ((n + 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)

/-- Full `LogQuadMv (n + 1)` for a Gaussian SSM with arbitrary pointwise observation precision
weights `w_k`, linear terms `η_k`, and observation constant `c_obs`. -/
def ssmLogQuad {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ) :
    LogQuadMv (n + 1) where
  P := ssmPrecision φ τ w
  b := ssmLinear μ₀ φ u τ η
  c := ssmPriorConst μ₀ u τ + c_obs

/-- Masked pointwise Gaussian observation precision weight `w_k = a_k² / σ_k²` if `obsMask k`
is true, and `0` on missing timestamps. -/
def ssmObsWeight {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  if obsMask k then (a k) ^ 2 / (σ k) ^ 2 else 0

/-- Masked pointwise Gaussian observation linear natural parameter `η_k = a_k (y_k - d_k) / σ_k²`
if `obsMask k` is true, and `0` on missing timestamps. -/
def ssmObsLinear {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a d y σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  if obsMask k then a k * (y k - d k) / (σ k) ^ 2 else 0

/-- Masked pointwise Gaussian observation constant term `c_obs`. -/
def ssmObsConst {n : ℕ} (obsMask : Fin (n + 1) → Bool) (d y σ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1),
    if obsMask k then
      -(y k - d k) ^ 2 / (2 * (σ k) ^ 2) - Real.log (σ k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    else 0

/-- Nonnegativity of `ssmObsWeight` for any observation mask, slopes, and scales. -/
theorem ssmObsWeight_nonneg {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    0 ≤ ssmObsWeight obsMask a σ k := by
  unfold ssmObsWeight
  split_ifs
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

/-- Exact missing-mask invariance (`Numenomics/numenomics#352`, `DynamicBlockObsWitness::missing_mask`):
on every masked timestamp `obsMask k = false`, `ssmObsWeight` and `ssmObsLinear` are `0`, and
any two response vectors `y, y'` agreeing on observed indices (`∀ k, obsMask k = true → y k = y' k`)
yield identical `ssmObsLinear`, `ssmObsConst`, and `ssmLogQuad` (showing exact mathematical value
independence from missing `y k` entries). -/
theorem ssm_masked_indep_of_missing_y {n : ℕ}
    (obsMask : Fin (n + 1) → Bool) (μ₀ : ℝ) (φ u : Fin n → ℝ)
    (τ a d y y' σ : Fin (n + 1) → ℝ)
    (hagree : ∀ k : Fin (n + 1), obsMask k = true → y k = y' k) :
    (∀ k : Fin (n + 1), obsMask k = false →
        ssmObsWeight obsMask a σ k = 0 ∧ ssmObsLinear obsMask a d y σ k = 0) ∧
      ssmObsLinear obsMask a d y σ = ssmObsLinear obsMask a d y' σ ∧
      ssmObsConst obsMask d y σ = ssmObsConst obsMask d y' σ ∧
      ssmLogQuad μ₀ φ u τ (ssmObsWeight obsMask a σ) (ssmObsLinear obsMask a d y σ)
          (ssmObsConst obsMask d y σ) =
        ssmLogQuad μ₀ φ u τ (ssmObsWeight obsMask a σ) (ssmObsLinear obsMask a d y' σ)
          (ssmObsConst obsMask d y' σ) := by
  have hzero : ∀ k : Fin (n + 1), obsMask k = false →
      ssmObsWeight obsMask a σ k = 0 ∧ ssmObsLinear obsMask a d y σ k = 0 := by
    intro k hk
    simp [ssmObsWeight, ssmObsLinear, hk]
  have hlin : ssmObsLinear obsMask a d y σ = ssmObsLinear obsMask a d y' σ := by
    funext k
    unfold ssmObsLinear
    by_cases hm : obsMask k = true
    · simp [hm, hagree k hm]
    · simp [hm]
  have hconst : ssmObsConst obsMask d y σ = ssmObsConst obsMask d y' σ := by
    unfold ssmObsConst
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hm : obsMask k = true
    · simp [hm, hagree k hm]
    · simp [hm]
  refine ⟨hzero, hlin, hconst, ?_⟩
  rw [hlin, hconst]

/-- Symmetry of `ssmPrecision`. -/
theorem ssmPrecision_symm {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    (ssmPrecision φ τ w)ᵀ = ssmPrecision φ τ w := by
  ext i j
  unfold ssmPrecision
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : j.val + 1 = i.val
    · have h2 : ¬ i.val + 1 = j.val := by omega
      simp [h1, h2]
    · by_cases h2 : i.val + 1 = j.val
      · simp [h1, h2]
      · simp [h1, h2]

/-- Exact tridiagonal sparsity of `ssmPrecision`: `Q i j = 0` whenever `|i - j| > 1`. -/
theorem ssmPrecision_tridiagonal {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ssmPrecision φ τ w i j = 0 := by
  unfold ssmPrecision
  simp only [Matrix.of_apply]
  have hne : i ≠ j := by intro heq; subst heq; simp at h
  have h1 : j.val + 1 ≠ i.val := by omega
  have h2 : i.val + 1 ≠ j.val := by omega
  simp [hne, h1, h2]

/-- Closed-form diagonal entry for `k = t.castSucc` (`t : Fin n`). -/
theorem ssmPrecision_diag_castSucc {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.castSucc t.castSucc =
      (τ t.castSucc ^ 2)⁻¹ + (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹ + w t.castSucc := by
  unfold ssmPrecision ssmDiag
  simp only [Matrix.of_apply, ↓reduceIte, Fin.val_castSucc, t.isLt, ↓reduceDIte]
  rfl

/-- Closed-form final diagonal entry for `k = Fin.last n`. -/
theorem ssmPrecision_diag_last {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmPrecision φ τ w (Fin.last n) (Fin.last n) =
      (τ (Fin.last n) ^ 2)⁻¹ + w (Fin.last n) := by
  unfold ssmPrecision ssmDiag
  simp [Matrix.of_apply]

/-- Closed-form subdiagonal entry `Q_{t+1, t} = -φ_t τ_{t+1}⁻²`. -/
theorem ssmPrecision_subdiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.succ t.castSucc = -(φ t) * (τ t.succ ^ 2)⁻¹ := by
  unfold ssmPrecision ssmSubdiag
  have hne : t.succ ≠ t.castSucc := by intro h; have := congrArg Fin.val h; simp at this
  have h1 : t.castSucc.val + 1 = t.succ.val := by simp
  simp only [Matrix.of_apply, hne, ↓reduceIte, h1, ↓reduceDIte]
  rfl

/-- Closed-form superdiagonal entry `Q_{t, t+1} = -φ_t τ_{t+1}⁻²`. -/
theorem ssmPrecision_superdiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.castSucc t.succ = -(φ t) * (τ t.succ ^ 2)⁻¹ := by
  have hsym := congrFun (congrFun (ssmPrecision_symm φ τ w) t.castSucc) t.succ
  simpa only [Matrix.transpose_apply] using hsym.symm.trans (ssmPrecision_subdiag φ τ w t)

/-! ## Part C.2: Unit-Lower-Bidiagonal Congruence, Sum-of-Squares, and Unconditional `PosDef` -/

/-- Unit-lower-bidiagonal transition-difference matrix `U ∈ ℝ^{(n+1) × (n+1)}`:
`U_{k, k} = 1`, `U_{t+1, t} = -φ_t`, and `0` elsewhere. -/
def ssmUnitBidiag {n : ℕ} (φ : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : j.val + 1 = i.val then -(φ ⟨j.val, by omega⟩)
    else 0

/-- `ssmUnitBidiag φ` is lower triangular with unit diagonal, hence `det U = 1`. -/
theorem ssmUnitBidiag_det {n : ℕ} (φ : Fin n → ℝ) :
    (ssmUnitBidiag φ).det = 1 := by
  have htri : ∀ i j : Fin (n + 1), i < j → ssmUnitBidiag φ i j = 0 := by
    intro i j hij
    unfold ssmUnitBidiag
    have hne : i ≠ j := ne_of_lt hij
    have h1 : j.val + 1 ≠ i.val := by have := hij; omega
    simp [Matrix.of_apply, hne, h1]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun k _ => ?_
  simp [ssmUnitBidiag]

/-- Action of `ssmUnitBidiag φ` on a state trajectory `x`:
`(U x)_0 = x_0` and `(U x)_{t+1} = x_{t+1} - φ_t x_t`. -/
theorem ssmUnitBidiag_mulVec {n : ℕ} (φ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    (ssmUnitBidiag φ).mulVec x 0 = x 0 ∧
      ∀ t : Fin n, (ssmUnitBidiag φ).mulVec x t.succ = x t.succ - φ t * x t.castSucc := by
  constructor
  · simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [ssmUnitBidiag]
    · intro j _ hj
      unfold ssmUnitBidiag
      have hne : (0 : Fin (n + 1)) ≠ j := hj.symm
      simp [Matrix.of_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t
    simp only [Matrix.mulVec, dotProduct]
    have hpair :
        ∑ j : Fin (n + 1), ssmUnitBidiag φ t.succ j * x j =
          ssmUnitBidiag φ t.succ t.castSucc * x t.castSucc +
            ssmUnitBidiag φ t.succ t.succ * x t.succ := by
      have hne : t.castSucc ≠ t.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.castSucc),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t.succ⟩)]
      have hzero :
          ∑ j ∈ (Finset.univ.erase t.castSucc).erase t.succ, ssmUnitBidiag φ t.succ j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j ≠ t.succ := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ t.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hval1 : t.succ ≠ j := hj1.symm
        have hval2 : j.val ≠ t.val := fun heq => hj2 (Fin.ext heq)
        simp [ssmUnitBidiag, hval1, hval2]
      rw [hzero, add_zero]
    rw [hpair]
    have h1 : ssmUnitBidiag φ t.succ t.castSucc = -φ t := by
      unfold ssmUnitBidiag
      have hne : t.succ ≠ t.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      have hstep : t.castSucc.val + 1 = t.succ.val := by simp
      simp only [Matrix.of_apply, hne, ↓reduceIte, hstep, ↓reduceDIte]
      rfl
    have h2 : ssmUnitBidiag φ t.succ t.succ = 1 := by simp [ssmUnitBidiag]
    rw [h1, h2]
    ring

/-- Explicit unit-lower-bidiagonal congruence factorization of the tridiagonal SSM precision:
`Q = Uᵀ * diag(τ_k⁻²) * U + diag(w)`. -/
theorem ssmPrecision_eq_congruence {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmPrecision φ τ w =
      (ssmUnitBidiag φ)ᵀ * Matrix.diagonal (fun k => (τ k ^ 2)⁻¹) * ssmUnitBidiag φ +
        Matrix.diagonal w := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply]
  have hentry :
      ∑ k : Fin (n + 1),
          ((ssmUnitBidiag φ)ᵀ * Matrix.diagonal (fun r => (τ r ^ 2)⁻¹)) i k *
            ssmUnitBidiag φ k j =
        ∑ k : Fin (n + 1),
          ssmUnitBidiag φ k i * (τ k ^ 2)⁻¹ * ssmUnitBidiag φ k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hentry]
  unfold ssmPrecision
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ssmDiag]
    by_cases hi : i.val < n
    · let iNext : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      have hne : iNext ≠ i := by intro h; have := congrArg Fin.val h; simp [iNext] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iNext⟩)]
      have hzero :
          ∑ k ∈ (Finset.univ.erase i).erase iNext,
            ssmUnitBidiag φ k i * (τ k ^ 2)⁻¹ * ssmUnitBidiag φ k i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ iNext := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hstep : i.val + 1 ≠ k.val := fun h => hk1 (Fin.ext (by simp [iNext, h]))
        simp [ssmUnitBidiag, hk2, hstep]
      rw [hzero, add_zero]
      have hself : ssmUnitBidiag φ i i = 1 := by simp [ssmUnitBidiag]
      have hnext : ssmUnitBidiag φ iNext i = -φ ⟨i.val, hi⟩ := by
        unfold ssmUnitBidiag
        have hstep : i.val + 1 = iNext.val := rfl
        simp only [Matrix.of_apply, hne, ↓reduceIte, hstep, ↓reduceDIte]
      rw [hself, hnext]
      simp only [hi, ↓reduceDIte, iNext]
      ring
    · rw [Finset.sum_eq_single i]
      · simp [ssmUnitBidiag, hi]
      · intro k _ hki
        have hstep : i.val + 1 ≠ k.val := by omega
        simp [ssmUnitBidiag, hki, hstep]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte, add_zero]
    by_cases h1 : j.val + 1 = i.val
    · simp only [h1, ↓reduceDIte, ssmSubdiag]
      rw [Finset.sum_eq_single i]
      · have hself : ssmUnitBidiag φ i i = 1 := by simp [ssmUnitBidiag]
        have hsub : ssmUnitBidiag φ i j = -φ ⟨j.val, by omega⟩ := by
          unfold ssmUnitBidiag
          simp only [Matrix.of_apply, hij, ↓reduceIte, h1, ↓reduceDIte]
        have hidx : (⟨j.val, by omega⟩ : Fin n).succ = i := Fin.ext (by simp [h1])
        rw [hself, hsub, hidx]
        ring
      · intro k _ hki
        have hzero_j : ssmUnitBidiag φ k j = 0 ∨ ssmUnitBidiag φ k i = 0 := by
          by_cases hkj : k = j
          · right
            have hstep : i.val + 1 ≠ k.val := by omega
            simp [ssmUnitBidiag, hki, hstep]
          · left
            have hstep : j.val + 1 ≠ k.val := fun heq => hki (Fin.ext (by omega))
            simp [ssmUnitBidiag, hkj, hstep]
        rcases hzero_j with hj0 | hi0
        · rw [hj0, mul_zero]
        · rw [hi0, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2 : i.val + 1 = j.val
      · simp only [h1, h2, ↓reduceDIte, ssmSubdiag]
        rw [Finset.sum_eq_single j]
        · have hself : ssmUnitBidiag φ j j = 1 := by simp [ssmUnitBidiag]
          have hsub : ssmUnitBidiag φ j i = -φ ⟨i.val, by omega⟩ := by
            unfold ssmUnitBidiag
            simp only [Matrix.of_apply, Ne.symm hij, ↓reduceIte, h2, ↓reduceDIte]
          have hidx : (⟨i.val, by omega⟩ : Fin n).succ = j := Fin.ext (by simp [h2])
          rw [hself, hsub, hidx]
          ring
        · intro k _ hkj
          have hzero_ij : ssmUnitBidiag φ k i = 0 ∨ ssmUnitBidiag φ k j = 0 := by
            by_cases hki : k = i
            · right
              have hstep : j.val + 1 ≠ k.val := by omega
              simp [ssmUnitBidiag, hkj, hstep]
            · left
              have hstep : i.val + 1 ≠ k.val := fun heq => hkj (Fin.ext (by omega))
              simp [ssmUnitBidiag, hki, hstep]
          rcases hzero_ij with hi0 | hj0
          · rw [hi0, zero_mul, zero_mul]
          · rw [hj0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h1, h2, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzero : ssmUnitBidiag φ k i = 0 ∨ ssmUnitBidiag φ k j = 0 := by
          by_cases hki : k = i
          · right
            have hkj : k ≠ j := by rw [hki]; exact hij
            have hstep : j.val + 1 ≠ k.val := by omega
            simp [ssmUnitBidiag, hkj, hstep]
          · by_cases hstepi : i.val + 1 = k.val
            · right
              have hkj : k ≠ j := fun heq => h2 (by rw [← heq]; exact hstepi)
              have hstepj : j.val + 1 ≠ k.val := fun heq => hij (Fin.ext (by omega))
              simp [ssmUnitBidiag, hkj, hstepj]
            · left
              simp [ssmUnitBidiag, hki, hstepi]
        rcases hzero with hi0 | hj0
        · rw [hi0, zero_mul, zero_mul]
        · rw [hj0, mul_zero]

/-- Exact sum-of-squares quadratic form of `ssmPrecision`:
`xᵀ Q x = τ_0⁻² x_0² + ∑_t τ_{t+1}⁻² (x_{t+1} - φ_t x_t)² + ∑_k w_k x_k²`. -/
theorem ssmPrecision_quadForm_eq_sos {n : ℕ}
    (φ : Fin n → ℝ) (τ w x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (ssmPrecision φ τ w).mulVec x =
      (τ 0 ^ 2)⁻¹ * (x 0) ^ 2 +
        (∑ t : Fin n, (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc) ^ 2) +
        (∑ k : Fin (n + 1), w k * (x k) ^ 2) := by
  rw [ssmPrecision_eq_congruence, Matrix.add_mulVec, dotProduct_add]
  have h1 :
      x ⬝ᵥ ((ssmUnitBidiag φ)ᵀ * Matrix.diagonal (fun k => (τ k ^ 2)⁻¹) * ssmUnitBidiag φ).mulVec x =
        (ssmUnitBidiag φ).mulVec x ⬝ᵥ
          (Matrix.diagonal (fun k => (τ k ^ 2)⁻¹)).mulVec ((ssmUnitBidiag φ).mulVec x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  have h2 :
      (ssmUnitBidiag φ).mulVec x ⬝ᵥ
          (Matrix.diagonal (fun k => (τ k ^ 2)⁻¹)).mulVec ((ssmUnitBidiag φ).mulVec x) =
        (τ 0 ^ 2)⁻¹ * (x 0) ^ 2 +
          ∑ t : Fin n, (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Fin.sum_univ_succ, (ssmUnitBidiag_mulVec φ x).1]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [(ssmUnitBidiag_mulVec φ x).2 t]
      ring
  have h3 : x ⬝ᵥ (Matrix.diagonal w).mulVec x = ∑ k : Fin (n + 1), w k * (x k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, h3]

/-- Unconditional strict positive definiteness of `ssmPrecision φ τ w` for ALL `τ_k > 0` and
ALL `w_k ≥ 0` — including when all middle observations are missing or `w = 0` everywhere!
Proved directly from the unit-lower-bidiagonal congruence `Q = Uᵀ diag(τ_k⁻²) U + diag(w)`. -/
theorem ssmPrecision_posDef {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    (ssmPrecision φ τ w).PosDef := by
  rw [ssmPrecision_eq_congruence]
  have hD : (Matrix.diagonal (fun k : Fin (n + 1) => (τ k ^ 2)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun k => inv_pos.mpr (pow_pos (hτ k) 2)
  have hU_inj : Function.Injective (ssmUnitBidiag φ).mulVec := by
    have hU_unit : IsUnit (ssmUnitBidiag φ).det := by
      rw [ssmUnitBidiag_det]; exact isUnit_one
    intro x y hxy
    have h1 := congrArg (ssmUnitBidiag φ)⁻¹.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU_unit, Matrix.one_mulVec] using h1
  have hUtDU :
      ((ssmUnitBidiag φ)ᵀ * Matrix.diagonal (fun k => (τ k ^ 2)⁻¹) * ssmUnitBidiag φ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same hU_inj
  have hW : (Matrix.diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  exact hUtDU.add_posSemidef hW

/-- Exact quadratic-form identity matching the Markov Gaussian prior chain log-density plus
arbitrary pointwise quadratic observation terms `∑_k (-(1/2) w_k x_k² + η_k x_k) + c_obs`. -/
theorem ssm_weighted_logDensity_eq_logQuad {n : ℕ}
    (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ)
    (x : Fin (n + 1) → ℝ) :
    (-(x 0 - μ₀) ^ 2 / (2 * (τ 0) ^ 2) - Real.log (τ 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
      (∑ t : Fin n,
        (-(x t.succ - (φ t * x t.castSucc + u t)) ^ 2 / (2 * (τ t.succ) ^ 2) -
          Real.log (τ t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      ((∑ k : Fin (n + 1), (-(1 / 2 : ℝ) * w k * (x k) ^ 2 + η k * x k)) + c_obs) =
      (ssmLogQuad μ₀ φ u τ w η c_obs).eval x := by
  have hlin_sum :
      ssmLinear μ₀ φ u τ η ⬝ᵥ x =
        μ₀ * (τ 0 ^ 2)⁻¹ * x 0 +
          (∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc)) +
          (∑ k : Fin (n + 1), η k * x k) := by
    unfold dotProduct ssmLinear
    simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    have hfirst :
        (∑ k : Fin (n + 1),
            (if hk0 : k.val = 0 then μ₀ * (τ 0 ^ 2)⁻¹
              else u ⟨k.val - 1, by omega⟩ * (τ k ^ 2)⁻¹) * x k) =
          μ₀ * (τ 0 ^ 2)⁻¹ * x 0 + ∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * x t.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Fin.eta]
    have hsecond :
        (∑ k : Fin (n + 1),
            (if hkn : k.val < n then
              φ ⟨k.val, hkn⟩ * u ⟨k.val, hkn⟩ * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
            else 0) * x k) =
          ∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * (φ t * x t.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
        Fin.val_castSucc, Fin.is_lt, Fin.eta]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsucc : (⟨t.val + 1, by omega⟩ : Fin (n + 1)) = t.succ := Fin.ext rfl
      rw [hsucc]
      ring
    rw [hfirst, hsecond]
    have hsub_t :
        (∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc)) =
          (∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * x t.succ) -
            (∑ t : Fin n, u t * (τ t.succ ^ 2)⁻¹ * (φ t * x t.castSucc)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub_t]
    ring
  have hlogτ :
      Real.log (τ 0) + ∑ t : Fin n, Real.log (τ t.succ) = ∑ k : Fin (n + 1), Real.log (τ k) :=
    (Fin.sum_univ_succ fun k => Real.log (τ k)).symm
  have hinit :
      -(x 0 - μ₀) ^ 2 / (2 * (τ 0) ^ 2) =
        -(1 / 2 : ℝ) * ((τ 0 ^ 2)⁻¹ * (x 0) ^ 2) + μ₀ * (τ 0 ^ 2)⁻¹ * x 0 -
          (1 / 2 : ℝ) * (μ₀ ^ 2 * (τ 0 ^ 2)⁻¹) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hstep : ∀ t : Fin n,
      -(x t.succ - (φ t * x t.castSucc + u t)) ^ 2 / (2 * (τ t.succ) ^ 2) =
        -(1 / 2 : ℝ) * ((τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc) ^ 2) +
          u t * (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc) -
          (1 / 2 : ℝ) * ((u t) ^ 2 * (τ t.succ ^ 2)⁻¹) := fun t => by
    rw [div_eq_mul_inv, mul_inv]
    ring
  unfold LogQuadMv.eval ssmLogQuad ssmPriorConst
  dsimp only
  rw [ssmPrecision_quadForm_eq_sos, hlin_sum, hinit]
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← hlogτ]
  have hobs_quad :
      (∑ k : Fin (n + 1), -(1 / 2 : ℝ) * w k * (x k) ^ 2) =
        -(1 / 2 : ℝ) * ∑ k : Fin (n + 1), w k * (x k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hobs_quad]
  push_cast
  ring

/-- Exact masked-observation Gaussian SSM log-density identity: for positive observation scales
`σ k > 0` on observed timestamps (`obsMask k = true`), the sum of the initial prior
`x_0 ~ N(μ_0, τ_0²)`, Markov transitions `x_{t+1} | x_t ~ N(φ_t x_t + u_t, τ_{t+1}²)`, and
masked affine Gaussian observations `y_k ~ N(a_k x_k + d_k, σ_k²)` on `{k | obsMask k = true}`
equals `(ssmLogQuad μ₀ φ u τ (ssmObsWeight obsMask a σ) (ssmObsLinear obsMask a d y σ) (ssmObsConst obsMask d y σ)).eval x`. -/
theorem ssm_masked_logDensity_eq_logQuad {n : ℕ}
    (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ : Fin (n + 1) → ℝ)
    (obsMask : Fin (n + 1) → Bool) (a d y σ : Fin (n + 1) → ℝ)
    (hσ_obs : ∀ k : Fin (n + 1), obsMask k = true → 0 < σ k)
    (x : Fin (n + 1) → ℝ) :
    (-(x 0 - μ₀) ^ 2 / (2 * (τ 0) ^ 2) - Real.log (τ 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
      (∑ t : Fin n,
        (-(x t.succ - (φ t * x t.castSucc + u t)) ^ 2 / (2 * (τ t.succ) ^ 2) -
          Real.log (τ t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      (∑ k : Fin (n + 1),
        if obsMask k then
          -(y k - (a k * x k + d k)) ^ 2 / (2 * (σ k) ^ 2) -
            Real.log (σ k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
        else 0) =
      (ssmLogQuad μ₀ φ u τ (ssmObsWeight obsMask a σ)
        (ssmObsLinear obsMask a d y σ) (ssmObsConst obsMask d y σ)).eval x := by
  rw [← ssm_weighted_logDensity_eq_logQuad]
  congr 1
  unfold ssmObsWeight ssmObsLinear ssmObsConst
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hm : obsMask k = true
  · have hσk : σ k ≠ 0 := (hσ_obs k hm).ne'
    simp only [hm, ↓reduceIte]
    field_simp [hσk]
    ring
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    ring

/-! ## Part C.3: Exact `O(T)` Bidiagonal Cholesky / Thomas Factorization `Q = L Lᵀ` -/

/-- Forward Kalman-filtered precision `r_k` (excluding the next step's `φ_k² τ_{k+1}⁻²` term):
- `r_0 = τ_0⁻² + w_0`
- `r_{k+1} = r_k / (r_k τ_{k+1}² + φ_k²) + w_{k+1}`
Unconditionally strictly positive for all `τ_k > 0` and `w_k ≥ 0`. -/
def ssmFilteredPrec {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    (k : ℕ) → k ≤ n → ℝ
  | 0, _ => (τ 0 ^ 2)⁻¹ + w 0
  | k + 1, hk =>
    let r := ssmFilteredPrec φ τ w k (by omega)
    r / (r * (τ ⟨k + 1, by omega⟩) ^ 2 + (φ ⟨k, by omega⟩) ^ 2) + w ⟨k + 1, by omega⟩

/-- Thomas / bidiagonal Cholesky squared diagonal pivot `p_k = L_{k, k}²`:
`p_k = r_k + φ_k² τ_{k+1}⁻²` for `k < n`, and `p_n = r_n`. -/
def ssmCholPivot {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : k.val < n then
    ssmFilteredPrec φ τ w k.val (Nat.le_of_lt h) +
      (φ ⟨k.val, h⟩) ^ 2 * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
  else
    ssmFilteredPrec φ τ w k.val (Nat.le_of_lt_succ k.isLt)

/-- Unconditional strict positivity of the forward filtered precision `r_k > 0`. -/
theorem ssmFilteredPrec_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ∀ (k : ℕ) (hk : k ≤ n), 0 < ssmFilteredPrec φ τ w k hk
  | 0, _ => by
    unfold ssmFilteredPrec
    have h1 : 0 < (τ 0 ^ 2)⁻¹ := inv_pos.mpr (pow_pos (hτ 0) 2)
    linarith [hw 0]
  | k + 1, hk => by
    unfold ssmFilteredPrec
    have hr : 0 < ssmFilteredPrec φ τ w k (by omega) :=
      ssmFilteredPrec_pos φ τ w hτ hw k (by omega)
    have hτpos : 0 < (τ ⟨k + 1, by omega⟩) ^ 2 := pow_pos (hτ ⟨k + 1, by omega⟩) 2
    have hden : 0 < ssmFilteredPrec φ τ w k (by omega) * (τ ⟨k + 1, by omega⟩) ^ 2 +
        (φ ⟨k, by omega⟩) ^ 2 := by
      nlinarith [sq_nonneg (φ ⟨k, by omega⟩)]
    have hdiv : 0 < ssmFilteredPrec φ τ w k (by omega) /
        (ssmFilteredPrec φ τ w k (by omega) * (τ ⟨k + 1, by omega⟩) ^ 2 +
          (φ ⟨k, by omega⟩) ^ 2) := div_pos hr hden
    linarith [hw ⟨k + 1, by omega⟩]

/-- Unconditional strict positivity of the Thomas / Cholesky diagonal pivot `p_k > 0`. -/
theorem ssmCholPivot_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    0 < ssmCholPivot φ τ w k := by
  unfold ssmCholPivot
  split_ifs with h
  · have hr := ssmFilteredPrec_pos φ τ w hτ hw k.val (Nat.le_of_lt h)
    have hterm : 0 ≤ (φ ⟨k.val, h⟩) ^ 2 * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
    linarith
  · exact ssmFilteredPrec_pos φ τ w hτ hw k.val (Nat.le_of_lt_succ k.isLt)

/-- Base Thomas equation at `k = 0`: `p_0 = Q_{0, 0}`. -/
theorem ssmCholPivot_zero {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmCholPivot φ τ w 0 = ssmDiag φ τ w 0 := by
  by_cases h : (0 : ℕ) < n
  · unfold ssmCholPivot ssmDiag
    simp only [Fin.val_zero, h, ↓reduceDIte]
    unfold ssmFilteredPrec
    ring
  · unfold ssmCholPivot ssmDiag
    simp only [Fin.val_zero, h, ↓reduceDIte]
    unfold ssmFilteredPrec
    ring

/-- Inductive Thomas / Schur-complement equation at `k = t.succ`:
`p_{t+1} + e_t² / p_t = Q_{t+1, t+1}` where `e_t = -φ_t τ_{t+1}⁻²`. -/
theorem ssmCholPivot_step {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (t : Fin n) :
    ssmCholPivot φ τ w t.succ + (ssmSubdiag φ τ t) ^ 2 / ssmCholPivot φ τ w t.castSucc =
      ssmDiag φ τ w t.succ := by
  set r := ssmFilteredPrec φ τ w t.val (Nat.le_of_lt t.isLt)
  have hr : 0 < r := ssmFilteredPrec_pos φ τ w hτ hw t.val (Nat.le_of_lt t.isLt)
  have hτ2 : 0 < (τ t.succ) ^ 2 := pow_pos (hτ t.succ) 2
  have hpt_eq : ssmCholPivot φ τ w t.castSucc = r + (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹ := by
    unfold ssmCholPivot
    simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
    rfl
  have hden1 : 0 < r * (τ t.succ) ^ 2 + (φ t) ^ 2 := by nlinarith [sq_nonneg (φ t)]
  have hden2 : 0 < r + (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹ := by
    have : 0 ≤ (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hτ2.le)
    linarith
  have hcancel :
      r / (r * (τ t.succ) ^ 2 + (φ t) ^ 2) +
          (-(φ t) * (τ t.succ ^ 2)⁻¹) ^ 2 / (r + (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹) =
        (τ t.succ ^ 2)⁻¹ := by
    set a := (τ t.succ) ^ 2
    have ha : a ≠ 0 := hτ2.ne'
    have hd1 : r * a + (φ t) ^ 2 ≠ 0 := hden1.ne'
    have hd2 : r + (φ t) ^ 2 * a⁻¹ ≠ 0 := hden2.ne'
    field_simp [ha, hd1, hd2]
  have hfilt_succ :
      ssmFilteredPrec φ τ w t.succ.val (Nat.le_of_lt_succ t.succ.isLt) =
        r / (r * (τ t.succ) ^ 2 + (φ t) ^ 2) + w t.succ := by
    change ssmFilteredPrec φ τ w (t.val + 1) _ = _
    unfold ssmFilteredPrec
    rfl
  rw [hpt_eq]
  unfold ssmCholPivot ssmDiag ssmSubdiag
  split_ifs with h
  · change ssmFilteredPrec φ τ w t.succ.val (Nat.le_of_lt_succ t.succ.isLt) + _ + _ = _
    rw [hfilt_succ]
    linarith [hcancel]
  · change ssmFilteredPrec φ τ w t.succ.val (Nat.le_of_lt_succ t.succ.isLt) + _ = _
    rw [hfilt_succ]
    linarith [hcancel]

/-- Explicit `O(T)` lower-bidiagonal Cholesky factor `L ∈ ℝ^{(n+1) × (n+1)}` of `ssmPrecision φ τ w`:
- Diagonal: `L_{k, k} = √(p_k)`
- Subdiagonal: `L_{t+1, t} = (-φ_t τ_{t+1}⁻²) / √(p_t)`
- Zero everywhere else. -/
def ssmChol {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      Real.sqrt (ssmCholPivot φ τ w i)
    else if h : j.val + 1 = i.val then
      ssmSubdiag φ τ ⟨j.val, by omega⟩ / Real.sqrt (ssmCholPivot φ τ w j)
    else
      0

/-- `ssmChol` is strictly lower bidiagonal: zero outside the main diagonal and first subdiagonal. -/
theorem ssmChol_lowerBidiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hne : i ≠ j) (hsub : j.val + 1 ≠ i.val) :
    ssmChol φ τ w i j = 0 := by
  unfold ssmChol
  simp [Matrix.of_apply, hne, hsub]

/-- `ssmChol` is lower triangular (`L_{i, j} = 0` for `i < j`). -/
theorem ssmChol_lowerTriangular {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hij : i < j) :
    ssmChol φ τ w i j = 0 :=
  ssmChol_lowerBidiag φ τ w i j (ne_of_lt hij) (by omega)

/-- Every diagonal pivot `L_{k, k} = √(p_k)` of `ssmChol` is strictly positive. -/
theorem ssmChol_diag_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    0 < ssmChol φ τ w k k := by
  unfold ssmChol
  simp only [Matrix.of_apply, ↓reduceIte]
  exact Real.sqrt_pos.mpr (ssmCholPivot_pos φ τ w hτ hw k)

/-- Exact `O(T)` lower-bidiagonal Cholesky factorization `L * Lᵀ = Q` for `ssmPrecision φ τ w`. -/
theorem ssmChol_mul_transpose {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ssmChol φ τ w * (ssmChol φ τ w)ᵀ = ssmPrecision φ τ w := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    unfold ssmPrecision
    simp only [Matrix.of_apply, ↓reduceIte]
    refine Fin.cases ?_ ?_ i
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · have hpos := ssmCholPivot_pos φ τ w hτ hw 0
        unfold ssmChol
        simp only [Matrix.of_apply, ↓reduceIte]
        rw [Real.mul_self_sqrt hpos.le, ssmCholPivot_zero]
      · intro k _ hk
        have hzero := ssmChol_lowerBidiag φ τ w 0 k hk.symm (by simp)
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t
      have hne : t.succ ≠ t.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t.castSucc⟩)]
      have hzero :
          ∑ k ∈ (Finset.univ.erase t.succ).erase t.castSucc,
            ssmChol φ τ w t.succ k * ssmChol φ τ w t.succ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ t.castSucc := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ t.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hsub : k.val + 1 ≠ t.succ.val := by
          intro h; apply hk1; exact Fin.ext (by simp at h ⊢; omega)
        rw [ssmChol_lowerBidiag φ τ w t.succ k hk2.symm hsub, zero_mul]
      rw [hzero, add_zero]
      have hdiag : ssmChol φ τ w t.succ t.succ = Real.sqrt (ssmCholPivot φ τ w t.succ) := by
        simp [ssmChol]
      have hsub : ssmChol φ τ w t.succ t.castSucc =
          ssmSubdiag φ τ t / Real.sqrt (ssmCholPivot φ τ w t.castSucc) := by
        unfold ssmChol
        have hstep : t.castSucc.val + 1 = t.succ.val := by simp
        simp only [Matrix.of_apply, hne, ↓reduceIte, hstep, ↓reduceDIte]
        rfl
      have hp_succ := ssmCholPivot_pos φ τ w hτ hw t.succ
      have hp_cast := ssmCholPivot_pos φ τ w hτ hw t.castSucc
      rw [hdiag, hsub, Real.mul_self_sqrt hp_succ.le,
        show (ssmSubdiag φ τ t / Real.sqrt (ssmCholPivot φ τ w t.castSucc)) *
            (ssmSubdiag φ τ t / Real.sqrt (ssmCholPivot φ τ w t.castSucc)) =
          (ssmSubdiag φ τ t) ^ 2 / (Real.sqrt (ssmCholPivot φ τ w t.castSucc) *
            Real.sqrt (ssmCholPivot φ τ w t.castSucc)) by ring,
        Real.mul_self_sqrt hp_cast.le]
      exact ssmCholPivot_step φ τ w hτ hw t
  · unfold ssmPrecision
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    by_cases h1 : j.val + 1 = i.val
    · simp only [h1, ↓reduceDIte]
      rw [Finset.sum_eq_single j]
      · have hdiag : ssmChol φ τ w j j = Real.sqrt (ssmCholPivot φ τ w j) := by simp [ssmChol]
        have hsub : ssmChol φ τ w i j =
            ssmSubdiag φ τ ⟨j.val, by omega⟩ / Real.sqrt (ssmCholPivot φ τ w j) := by
          unfold ssmChol
          simp only [Matrix.of_apply, hij, ↓reduceIte, h1, ↓reduceDIte]
        have hsq_ne : Real.sqrt (ssmCholPivot φ τ w j) ≠ 0 :=
          (Real.sqrt_pos.mpr (ssmCholPivot_pos φ τ w hτ hw j)).ne'
        rw [hdiag, hsub, div_mul_cancel₀ _ hsq_ne]
      · intro k _ hkj
        have hzero : ssmChol φ τ w i k = 0 ∨ ssmChol φ τ w j k = 0 := by
          by_cases hstepj : k.val + 1 = j.val
          · left
            have hki : i ≠ k := by intro heq; omega
            have hstepi : k.val + 1 ≠ i.val := by omega
            exact ssmChol_lowerBidiag φ τ w i k hki hstepi
          · right
            exact ssmChol_lowerBidiag φ τ w j k hkj.symm hstepj
        rcases hzero with hi0 | hj0
        · rw [hi0, zero_mul]
        · rw [hj0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2 : i.val + 1 = j.val
      · simp only [h1, h2, ↓reduceDIte]
        rw [Finset.sum_eq_single i]
        · have hdiag : ssmChol φ τ w i i = Real.sqrt (ssmCholPivot φ τ w i) := by simp [ssmChol]
          have hsub : ssmChol φ τ w j i =
              ssmSubdiag φ τ ⟨i.val, by omega⟩ / Real.sqrt (ssmCholPivot φ τ w i) := by
            unfold ssmChol
            simp only [Matrix.of_apply, Ne.symm hij, ↓reduceIte, h2, ↓reduceDIte]
          have hsq_ne : Real.sqrt (ssmCholPivot φ τ w i) ≠ 0 :=
            (Real.sqrt_pos.mpr (ssmCholPivot_pos φ τ w hτ hw i)).ne'
          rw [hdiag, hsub, mul_div_cancel₀ _ hsq_ne]
        · intro k _ hki
          have hzero : ssmChol φ τ w i k = 0 ∨ ssmChol φ τ w j k = 0 := by
            by_cases hstepi : k.val + 1 = i.val
            · right
              have hkj : j ≠ k := by intro heq; omega
              have hstepj : k.val + 1 ≠ j.val := by omega
              exact ssmChol_lowerBidiag φ τ w j k hkj hstepj
            · left
              exact ssmChol_lowerBidiag φ τ w i k hki.symm hstepi
          rcases hzero with hi0 | hj0
          · rw [hi0, zero_mul]
          · rw [hj0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h1, h2, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzero : ssmChol φ τ w i k = 0 ∨ ssmChol φ τ w j k = 0 := by
          by_cases hki : i = k
          · right
            have hkj : j ≠ k := by rw [← hki]; exact Ne.symm hij
            have hstepj : k.val + 1 ≠ j.val := by rw [← hki]; exact h2
            exact ssmChol_lowerBidiag φ τ w j k hkj hstepj
          · by_cases hstepi : k.val + 1 = i.val
            · right
              have hkj : j ≠ k := fun heq => h1 (by rw [heq]; exact hstepi)
              have hstepj : k.val + 1 ≠ j.val := fun heq => hij (Fin.ext (by omega))
              exact ssmChol_lowerBidiag φ τ w j k hkj hstepj
            · left
              exact ssmChol_lowerBidiag φ τ w i k hki hstepi
        rcases hzero with hi0 | hj0
        · rw [hi0, zero_mul]
        · rw [hj0, mul_zero]

/-- Zero fill-in under identity ordering (`σ = Equiv.refl (Fin (n + 1))`, bandwidth `≤ 1`):
permuting `Q` by the identity permutation leaves `Q` unchanged and its Cholesky factor
`L = ssmChol φ τ w` has `L i j = 0` for every entry outside the lower tridiagonal band
`{ (i, j) | i = j ∨ j.val + 1 = i.val }` (in particular whenever `1 < Int.natAbs ((i : ℤ) - (j : ℤ))`
or `i < j`). -/
theorem ssmChol_zero_fill_identity_order {n : ℕ}
    (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    let P := Cascade.Transforms.TakahashiSelectedInverse.permMat (Equiv.refl (Fin (n + 1)))
    let L := ssmChol φ τ w
    P * ssmPrecision φ τ w * Pᵀ = L * Lᵀ ∧
      (∀ i j : Fin (n + 1), 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → L i j = 0) ∧
      (∀ i j : Fin (n + 1), i < j → L i j = 0) := by
  intro P L
  have hP : P = 1 := by
    ext i j
    simp [P, Cascade.Transforms.TakahashiSelectedInverse.permMat, Matrix.one_apply, eq_comm]
  refine ⟨?_, ?_, ssmChol_lowerTriangular φ τ w⟩
  · rw [hP, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      ssmChol_mul_transpose φ τ w hτ hw]
  · intro i j hband
    exact ssmChol_lowerBidiag φ τ w i j
      (fun heq => by subst heq; simp at hband)
      (by omega)

/-- Exact determinant and log-determinant of `ssmPrecision φ τ w` from the `O(T)` bidiagonal
Cholesky diagonal pivots:
`det Q = (∏ k, L_{k, k})²` and `log det Q = 2 * ∑ k, log L_{k, k}`. -/
theorem ssmChol_det_and_logDet {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    (ssmPrecision φ τ w).det = (∏ k : Fin (n + 1), ssmChol φ τ w k k) ^ 2 ∧
      Real.log (ssmPrecision φ τ w).det =
        2 * ∑ k : Fin (n + 1), Real.log (ssmChol φ τ w k k) := by
  have hL_det : (ssmChol φ τ w).det = ∏ k : Fin (n + 1), ssmChol φ τ w k k :=
    Matrix.det_of_isLowerTriangular _ (ssmChol_lowerTriangular φ τ w)
  have hQ_det : (ssmPrecision φ τ w).det = (∏ k : Fin (n + 1), ssmChol φ τ w k k) ^ 2 := by
    rw [← ssmChol_mul_transpose φ τ w hτ hw, Matrix.det_mul, Matrix.det_transpose, hL_det, sq]
  refine ⟨hQ_det, ?_⟩
  rw [hQ_det, Real.log_pow, Real.log_prod fun k _ => (ssmChol_diag_pos φ τ w hτ hw k).ne']
  push_cast
  ring

/-! ## Part C.4: `O(T)` Takahashi Selected-Inverse Recursion & Tridiagonal `HasDerivAt` -/

/-- Exact `O(T)` Takahashi selected-inverse recursion for ANY invertible lower-bidiagonal
factor `L` (`L_{i, j} = 0` outside `i = j` and `i = j + 1`) and `Z = (L * Lᵀ)⁻¹`:
1. Terminal diagonal: `Z_{n, n} = (L_{n, n}⁻¹)²`.
2. Subdiagonal (`t : Fin n`): `Z_{t+1, t} = Z_{t, t+1} = -(L_{t+1, t} / L_{t, t}) * Z_{t+1, t+1}`.
3. Diagonal (`t : Fin n`): `Z_{t, t} = (L_{t, t}⁻¹)² - (L_{t+1, t} / L_{t, t}) * Z_{t+1, t}`. -/
theorem tridiag_takahashi_band_recursion {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hL_bidiag : ∀ i j : Fin (n + 1), i ≠ j → j.val + 1 ≠ i.val → L i j = 0)
    (hL_diag : ∀ k : Fin (n + 1), L k k ≠ 0) :
    let Z := (L * Lᵀ)⁻¹
    Z (Fin.last n) (Fin.last n) = ((L (Fin.last n) (Fin.last n))⁻¹) ^ 2 ∧
      (∀ t : Fin n,
        Z t.succ t.castSucc =
          -(L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.succ ∧
        Z t.castSucc t.succ = Z t.succ t.castSucc) ∧
      (∀ t : Fin n,
        Z t.castSucc t.castSucc =
          ((L t.castSucc t.castSucc)⁻¹) ^ 2 -
            (L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.castSucc) := by
  intro Z
  have hL_tri : ∀ i j : Fin (n + 1), i < j → L i j = 0 :=
    fun i j hij => hL_bidiag i j (ne_of_lt hij) (by omega)
  have hL_unit : IsUnit L.det :=
    Cascade.Transforms.TakahashiSelectedInverse.isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hZ_symm : Zᵀ = Z :=
    (Cascade.Transforms.TakahashiSelectedInverse.cholesky_inv_symm_and_lt_mul L hL_unit).2.1
  have hZ_eq : ∀ i j, Z j i = Z i j := fun i j => by
    have := congrFun (congrFun hZ_symm i) j
    simpa [Matrix.transpose_apply] using this
  have hlast : Z (Fin.last n) (Fin.last n) = ((L (Fin.last n) (Fin.last n))⁻¹) ^ 2 := by
    have h := Cascade.Transforms.TakahashiSelectedInverse.takahashi_diag_sparse_symm
      L hL_tri hL_diag (Fin.last n)
    have hempty :
        Finset.univ.filter (fun k : Fin (n + 1) => Fin.last n < k ∧ L k (Fin.last n) ≠ 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hlt
      exact absurd hlt (not_lt.mpr (Fin.le_last k))
    dsimp only at h
    rw [hempty, Finset.sum_empty, mul_zero, sub_zero] at h
    exact h
  have hsub : ∀ t : Fin n,
      Z t.succ t.castSucc =
        -(L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.succ ∧
      Z t.castSucc t.succ = Z t.succ t.castSucc := by
    intro t
    have hlt : t.castSucc < t.succ := Fin.castSucc_lt_succ
    have h := Cascade.Transforms.TakahashiSelectedInverse.takahashi_offdiag
      L hL_tri hL_diag hlt
    dsimp only at h
    have hsingle :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => t.castSucc < k),
            L k t.castSucc * Z k t.succ =
          L t.succ t.castSucc * Z t.succ t.succ := by
      rw [Finset.sum_eq_single t.succ]
      · intro k hk hkne
        have hgt : t.castSucc < k := (Finset.mem_filter.mp hk).2
        have hne_c : k ≠ t.castSucc := ne_of_gt hgt
        have hstep : t.castSucc.val + 1 ≠ k.val := by
          intro heq
          exact hkne (Fin.ext (by simp at heq ⊢; omega))
        rw [hL_bidiag k t.castSucc hne_c hstep, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hnot
    rw [hsingle] at h
    refine ⟨?_, ?_⟩
    · rw [hZ_eq t.castSucc t.succ]
      dsimp only [Z] at h ⊢
      rw [h]
      ring
    · exact (hZ_eq t.castSucc t.succ).symm
  have hdiag : ∀ t : Fin n,
      Z t.castSucc t.castSucc =
        ((L t.castSucc t.castSucc)⁻¹) ^ 2 -
          (L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.castSucc := by
    intro t
    have h := Cascade.Transforms.TakahashiSelectedInverse.takahashi_diag_sparse_symm
      L hL_tri hL_diag t.castSucc
    dsimp only at h
    have hsingle :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => t.castSucc < k ∧ L k t.castSucc ≠ 0),
            L k t.castSucc * Z t.castSucc k =
          L t.succ t.castSucc * Z t.succ t.castSucc := by
      by_cases hnz : L t.succ t.castSucc = 0
      · rw [hnz, zero_mul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have ⟨hgt, hLne⟩ := (Finset.mem_filter.mp hk).2
        by_cases hkt : k = t.succ
        · subst hkt; exact absurd hnz hLne
        · have hstep : t.castSucc.val + 1 ≠ k.val := fun heq =>
            hkt (Fin.ext (by simp at heq ⊢; omega))
          exact absurd (hL_bidiag k t.castSucc (ne_of_gt hgt) hstep) hLne
      · rw [Finset.sum_eq_single t.succ]
        · rw [hZ_eq t.succ t.castSucc]
        · intro k hk hkne
          have ⟨hgt, _⟩ := (Finset.mem_filter.mp hk).2
          have hstep : t.castSucc.val + 1 ≠ k.val := fun heq =>
            hkne (Fin.ext (by simp at heq ⊢; omega))
          rw [hL_bidiag k t.castSucc (ne_of_gt hgt) hstep, zero_mul]
        · intro hnot
          exact absurd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ, hnz⟩) hnot
    rw [hsingle] at h
    dsimp only [Z] at h ⊢
    rw [h]
    ring
  exact ⟨hlast, hsub, hdiag⟩

/-- Specialization of `tridiag_takahashi_band_recursion` directly to the SSM precision
`Q = ssmPrecision φ τ w` and its `O(T)` bidiagonal Cholesky factor `L = ssmChol φ τ w`. -/
theorem ssm_takahashi_band_recursion {n : ℕ}
    (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    let Q := ssmPrecision φ τ w
    let L := ssmChol φ τ w
    let Z := Q⁻¹
    Z (Fin.last n) (Fin.last n) = ((L (Fin.last n) (Fin.last n))⁻¹) ^ 2 ∧
      (∀ t : Fin n,
        Z t.succ t.castSucc =
          -(L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.succ ∧
        Z t.castSucc t.succ = Z t.succ t.castSucc) ∧
      (∀ t : Fin n,
        Z t.castSucc t.castSucc =
          ((L t.castSucc t.castSucc)⁻¹) ^ 2 -
            (L t.succ t.castSucc / L t.castSucc t.castSucc) * Z t.succ t.castSucc) := by
  intro Q L Z
  have hfact : L * Lᵀ = Q := ssmChol_mul_transpose φ τ w hτ hw
  have h := tridiag_takahashi_band_recursion L (ssmChol_lowerBidiag φ τ w)
    (fun k => (ssmChol_diag_pos φ τ w hτ hw k).ne')
  simpa only [Z, ← hfact] using h

/-- Exact tridiagonal band trace reduction: for symmetric `Z` and symmetric tridiagonal `Q'`
(`Q' i j = 0` whenever `|i - j| > 1`),
`tr(Z * Q') = ∑_k Z_{kk} Q'_{kk} + 2 * ∑_t Z_{t+1, t} Q'_{t+1, t}`. -/
theorem tridiag_trace_eq_band_sum {n : ℕ}
    (Z Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ_symm : Zᵀ = Z) (hQ'_symm : Q'ᵀ = Q')
    (hQ'_tridiag : ∀ i j : Fin (n + 1), 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → Q' i j = 0) :
    Matrix.trace (Z * Q') =
      (∑ k : Fin (n + 1), Z k k * Q' k k) +
        2 * ∑ t : Fin n, Z t.succ t.castSucc * Q' t.succ t.castSucc := by
  let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 1
  have hsupp : ∀ i j : Fin (n + 1), Q' i j ≠ 0 → (i, j) ∈ S := by
    intro i j hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hne (hQ'_tridiag i j hgt)
  have hS_symm : ∀ p ∈ S, (p.2, p.1) ∈ S := by
    intro p hp
    have hle := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hneg : ((p.2 : ℤ) - (p.1 : ℤ)) = -((p.1 : ℤ) - (p.2 : ℤ)) := by ring
    rw [hneg, Int.natAbs_neg]
    exact hle
  rw [Cascade.Transforms.TakahashiSelectedInverse.trace_mul_symm_lower_triangle
    Z Q' hZ_symm hQ'_symm S hsupp hS_symm]
  congr 2
  symm
  refine Finset.sum_nbij (fun t : Fin n => (t.succ, t.castSucc)) ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Fin.castSucc_lt_succ⟩
    have : ((t.succ : ℤ) - (t.castSucc : ℤ)) = 1 := by simp
    rw [this]; decide
  · intro t₁ _ t₂ _ heq
    have h2 : t₁.castSucc = t₂.castSucc := (Prod.mk.inj heq).2
    exact Fin.castSucc_injective n h2
  · intro p hp
    have hlt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
    have hle : Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hstep : p.1.val = p.2.val + 1 := by omega
    refine ⟨⟨p.2.val, by have := p.1.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext (by simp [hstep])) (Fin.ext rfl)
  · intro t _; rfl

private lemma tridiag_dot_hasDerivAt {m : ℕ} {t : ℝ} {x y : ℝ → Fin m → ℝ} {dx dy : Fin m → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (dx ⬝ᵥ y t + x t ⬝ᵥ dy) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hx i).mul (hy i)

private lemma tridiag_solve_differentiableAt {m : ℕ} {t : ℝ}
    {Q : ℝ → Matrix (Fin m) (Fin m) ℝ} {Q' : Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → Fin m → ℝ} {b' : Fin m → ℝ}
    (hpos : (Q t).PosDef)
    (hQ : ∀ i j, HasDerivAt (fun s => Q s i j) (Q' i j) t)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (b' i) t) (i : Fin m) :
    DifferentiableAt ℝ (fun s => ((Q s)⁻¹.mulVec (b s)) i) t := by
  let A (s : ℝ) := (Q s).updateCol i (b s)
  have hA : ∀ j k, HasDerivAt (fun s => A s j k) (Q'.updateCol i b' j k) t := by
    intro j k
    by_cases hk : k = i
    · simpa [A, Matrix.updateCol_apply, hk] using hb j
    · simpa [A, Matrix.updateCol_apply, hk] using hQ j k
  have hdetA := Cascade.Transforms.TakahashiSelectedInverse.hasDerivAt_det_eq_trace_adjugate A _ t hA
  have hdetQ := Cascade.Transforms.TakahashiSelectedInverse.hasDerivAt_det_eq_trace_adjugate Q _ t hQ
  have heq : (fun s => ((Q s)⁻¹.mulVec (b s)) i) = fun s => (Q s).det⁻¹ * (A s).det := by
    funext s
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  rw [heq]
  exact (hdetQ.differentiableAt.inv hpos.det_pos.ne').mul hdetA.differentiableAt

/-- Exact `HasDerivAt` log-marginal derivative for a differentiable tridiagonal precision path
`(base(s), b(s), Q(s))` connecting `Cascade.Transforms.DynamicBlock.logMarginal` and
`TakahashiSelectedInverse`: the trace term depends ONLY on the diagonal entries `(Q⁻¹)_{k,k}`
and adjacent subdiagonal entries `(Q⁻¹)_{t+1,t}` computed in `O(T)` by
`tridiag_takahashi_band_recursion`. -/
theorem tridiag_logMarginal_hasDerivAt {n : ℕ}
    (base : ℝ → ℝ) (b : ℝ → Fin (n + 1) → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {s₀ base' : ℝ} {b' : Fin (n + 1) → ℝ}
    {Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ_pos : (Q s₀).PosDef)
    (hQ'_symm : Q'ᵀ = Q')
    (hQ'_tridiag : ∀ i j : Fin (n + 1), 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → Q' i j = 0)
    (hbase : HasDerivAt base base' s₀)
    (hb : ∀ k, HasDerivAt (fun s => b s k) (b' k) s₀)
    (hQ : ∀ i j, HasDerivAt (fun s => Q s i j) (Q' i j) s₀) :
    let m := (Q s₀)⁻¹.mulVec (b s₀)
    let Z := (Q s₀)⁻¹
    HasDerivAt (Cascade.Transforms.DynamicBlock.logMarginal base b Q)
      (base' + b' ⬝ᵥ m -
        (m ⬝ᵥ Q'.mulVec m +
          ((∑ k : Fin (n + 1), Z k k * Q' k k) +
            2 * ∑ t : Fin n, Z t.succ t.castSucc * Q' t.succ t.castSucc)) / 2) s₀ := by
  intro m Z
  let w : ℝ → Fin (n + 1) → ℝ := fun s => (Q s)⁻¹.mulVec (b s)
  let dw : Fin (n + 1) → ℝ := fun i => deriv (fun s => w s i) s₀
  have hw : ∀ i, HasDerivAt (fun s => w s i) (dw i) s₀ :=
    fun i => (tridiag_solve_differentiableAt hQ_pos hQ hb i).hasDerivAt
  have hdet := Cascade.Transforms.TakahashiSelectedInverse.hasDerivAt_det_eq_trace_adjugate Q Q' s₀ hQ
  have hne := hdet.continuousAt.eventually_ne hQ_pos.det_pos.ne'
  have hQw : ∀ s, (Q s).det ≠ 0 → (Q s).mulVec (w s) = b s := fun s hs => by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),
      Matrix.one_mulVec]
  have hdiff_eq : Q'.mulVec m + (Q s₀).mulVec dw = b' := by
    funext i
    have hu : HasDerivAt (fun s => (Q s i) ⬝ᵥ w s) (b' i) s₀ := by
      refine (hb i).congr_of_eventuallyEq ?_
      filter_upwards [hne] with s hs
      exact congrFun (hQw s hs) i
    exact (tridiag_dot_hasDerivAt (hQ i) hw).unique hu
  have hQ_symm : (Q s₀)ᵀ = Q s₀ := hQ_pos.isHermitian.isSymm
  have hZ_symm : Zᵀ = Z := by
    dsimp only [Z]
    rw [Matrix.transpose_nonsing_inv, hQ_symm]
  have hbdw : b s₀ ⬝ᵥ dw = m ⬝ᵥ b' - m ⬝ᵥ Q'.mulVec m := by
    have h1 : b s₀ ⬝ᵥ dw = m ⬝ᵥ (Q s₀).mulVec dw := by
      have hsym : m ⬝ᵥ (Q s₀).mulVec dw = ((Q s₀).mulVec m) ⬝ᵥ dw := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]
      rw [hsym, hQw s₀ hQ_pos.det_pos.ne']
    have h2 : (Q s₀).mulVec dw = b' - Q'.mulVec m := eq_sub_of_add_eq' hdiff_eq
    rw [h1, h2, dotProduct_sub]
  have hquad : HasDerivAt (fun s => b s ⬝ᵥ w s) (2 * (b' ⬝ᵥ m) - m ⬝ᵥ Q'.mulVec m) s₀ := by
    refine (tridiag_dot_hasDerivAt hb hw).congr_deriv ?_
    rw [hbdw, dotProduct_comm m b']
    ring
  have hlog : HasDerivAt (fun s => Real.log (Q s).det) (Matrix.trace (Z * Q')) s₀ := by
    refine (hdet.log hQ_pos.det_pos.ne').congr_deriv ?_
    dsimp only [Z]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      div_eq_inv_mul]
  have htr := tridiag_trace_eq_band_sum Z Q' hZ_symm hQ'_symm hQ'_tridiag
  unfold Cascade.Transforms.DynamicBlock.logMarginal
  refine (hbase.add ((hquad.sub hlog).div_const 2)).congr_deriv ?_
  rw [htr]
  ring

/-! ## Part C.5: Measure-Level `FiberwiseSoundRewrite` Eliminating the Latent State Chain -/

private lemma measurable_ssmPrecision_entry {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (φ : Θ → Fin n → ℝ) (τ w : Θ → Fin (n + 1) → ℝ)
    (hφ : Measurable φ) (hτ : Measurable τ) (hw : Measurable w)
    (i j : Fin (n + 1)) :
    Measurable (fun θ => ssmPrecision (φ θ) (τ θ) (w θ) i j) := by
  unfold ssmPrecision
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, ssmDiag]
    have h1 : Measurable (fun θ => (τ θ j ^ 2)⁻¹) :=
      (((measurable_pi_apply j).comp hτ).pow_const 2).inv
    have h2 : Measurable (fun θ =>
        if h : j.val < n then
          (φ θ ⟨j.val, h⟩) ^ 2 * (τ θ ⟨j.val + 1, by omega⟩ ^ 2)⁻¹
        else 0) := by
      by_cases h : j.val < n
      · simp only [h, ↓reduceDIte]
        exact (((measurable_pi_apply (⟨j.val, h⟩ : Fin n)).comp hφ).pow_const 2).mul
          ((((measurable_pi_apply (⟨j.val + 1, by omega⟩ : Fin (n + 1))).comp hτ).pow_const 2).inv)
      · simp only [h, ↓reduceDIte]
        exact measurable_const
    exact (h1.add h2).add ((measurable_pi_apply j).comp hw)
  · simp only [hij, ↓reduceIte]
    by_cases h1 : j.val + 1 = i.val
    · simp only [h1, ↓reduceDIte, ssmSubdiag]
      exact (((measurable_pi_apply (⟨j.val, by omega⟩ : Fin n)).comp hφ).neg).mul
        ((((measurable_pi_apply (⟨j.val, by omega⟩ : Fin n).succ).comp hτ).pow_const 2).inv)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val + 1 = j.val
      · simp only [h2, ↓reduceDIte, ssmSubdiag]
        exact (((measurable_pi_apply (⟨i.val, by omega⟩ : Fin n)).comp hφ).neg).mul
          ((((measurable_pi_apply (⟨i.val, by omega⟩ : Fin n).succ).comp hτ).pow_const 2).inv)
      · simp only [h2, ↓reduceDIte]
        exact measurable_const

private lemma measurable_ssmLinear {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (μ₀ : Θ → ℝ) (φ u : Θ → Fin n → ℝ) (τ η : Θ → Fin (n + 1) → ℝ)
    (hμ₀ : Measurable μ₀) (hφ : Measurable φ) (hu : Measurable u)
    (hτ : Measurable τ) (hη : Measurable η) :
    Measurable (fun θ => ssmLinear (μ₀ θ) (φ θ) (u θ) (τ θ) (η θ)) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold ssmLinear
  have h1 : Measurable (fun θ =>
      if hk0 : k.val = 0 then μ₀ θ * (τ θ 0 ^ 2)⁻¹
      else u θ ⟨k.val - 1, by omega⟩ * (τ θ k ^ 2)⁻¹) := by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      exact hμ₀.mul ((((measurable_pi_apply (0 : Fin (n + 1))).comp hτ).pow_const 2).inv)
    · simp only [hk0, ↓reduceDIte]
      exact ((measurable_pi_apply (⟨k.val - 1, by omega⟩ : Fin n)).comp hu).mul
        ((((measurable_pi_apply k).comp hτ).pow_const 2).inv)
  have h2 : Measurable (fun θ =>
      if hkn : k.val < n then
        φ θ ⟨k.val, hkn⟩ * u θ ⟨k.val, hkn⟩ * (τ θ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
      else 0) := by
    by_cases hkn : k.val < n
    · simp only [hkn, ↓reduceDIte]
      exact (((measurable_pi_apply (⟨k.val, hkn⟩ : Fin n)).comp hφ).mul
        ((measurable_pi_apply (⟨k.val, hkn⟩ : Fin n)).comp hu)).mul
        ((((measurable_pi_apply (⟨k.val + 1, by omega⟩ : Fin (n + 1))).comp hτ).pow_const 2).inv)
    · simp only [hkn, ↓reduceDIte]
      exact measurable_const
  exact (h1.sub h2).add ((measurable_pi_apply k).comp hη)

private lemma measurable_ssmPriorConst {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (μ₀ : Θ → ℝ) (u : Θ → Fin n → ℝ) (τ : Θ → Fin (n + 1) → ℝ)
    (hμ₀ : Measurable μ₀) (hu : Measurable u) (hτ : Measurable τ) :
    Measurable (fun θ => ssmPriorConst (μ₀ θ) (u θ) (τ θ)) := by
  unfold ssmPriorConst
  have h0 : Measurable (fun θ => μ₀ θ ^ 2 * (τ θ 0 ^ 2)⁻¹) :=
    (hμ₀.pow_const 2).mul ((((measurable_pi_apply (0 : Fin (n + 1))).comp hτ).pow_const 2).inv)
  have hsum_u : Measurable (fun θ => ∑ t : Fin n, (u θ t) ^ 2 * (τ θ t.succ ^ 2)⁻¹) :=
    Finset.measurable_sum _ fun t _ =>
      (((measurable_pi_apply t).comp hu).pow_const 2).mul
        ((((measurable_pi_apply t.succ).comp hτ).pow_const 2).inv)
  have hlogτ : Measurable (fun θ => ∑ k : Fin (n + 1), Real.log (τ θ k)) :=
    Finset.measurable_sum _ fun k _ => Real.measurable_log.comp ((measurable_pi_apply k).comp hτ)
  exact ((measurable_const.mul (h0.add hsum_u)).sub hlogτ).sub measurable_const

/-- Bidiagonal-Cholesky formula for the SSM marginal log-normalizer:
`(1/2) bᵀ Q⁻¹ b + ((n+1)/2) log(2π) - ∑_k log L_{k, k} + c_prior + c_obs`.
In Lean, the quadratic term uses abstract `q.P⁻¹.mulVec q.b` while the log-determinant uses the
explicit bidiagonal Cholesky diagonal `ssmChol φ τ w k k`, expressing the algebraic identity that
an imperative `O(T)` Thomas / bidiagonal Cholesky implementation realizes. -/
def ssmMarginalLogZ {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ)
    (c_obs : ℝ) : ℝ :=
  let q := ssmLogQuad μ₀ φ u τ w η c_obs
  (1 / 2 : ℝ) * (q.b ⬝ᵥ q.P⁻¹.mulVec q.b) +
    ((n + 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) -
    (∑ k : Fin (n + 1), Real.log (ssmChol φ τ w k k)) + q.c

/-- `ssmMarginalLogZ` agrees identically with `(ssmLogQuad ...).marginalLogZPosDef`. -/
theorem ssmMarginalLogZ_eq_posDef {n : ℕ}
    (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ssmMarginalLogZ μ₀ φ u τ w η c_obs =
      (ssmLogQuad μ₀ φ u τ w η c_obs).marginalLogZPosDef := by
  unfold ssmMarginalLogZ LogQuadMv.marginalLogZPosDef
  dsimp only [ssmLogQuad]
  rw [(ssmChol_det_and_logDet φ τ w hτ hw).2]
  ring

private lemma fiberwiseSoundRewrite_congr {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    {μ₁ μ₂ : Measure (Θ × Z)} {ν₁ ν₂ : Measure Θ} {K : Kernel Θ (Θ × Z)}
    (h : FiberwiseSoundRewrite μ₁ ν₁ K) (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) :
    FiberwiseSoundRewrite μ₂ ν₂ K := by
  subst hμ; subst hν; exact h

/-- Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`) eliminating the entire
latent state chain `x : Fin (n + 1) → ℝ` of a tridiagonal Gaussian SSM with arbitrary
pointwise observation precision weights `w θ k ≥ 0` (covering arbitrary missing-observation
masks, including missing middle blocks and completely unobserved chains `w = 0`).

The reduced measure on `Θ` uses the bidiagonal-Cholesky marginal log-density formula
`ssmMarginalLogZ` (combining abstract `Q⁻¹ *ᵥ b` with the explicit bidiagonal diagonal sum
`∑ log L_{kk}` realized in `O(T)` by an imperative solver), and the explicit Markov kernel
`Kernel.id ×ₖ posDefGaussKernel Q b` reconstructs `x | θ` from its exact conditional Gaussian
posterior `N(Q(θ)⁻¹ b(θ), Q(θ)⁻¹)`. -/
theorem ssm_collapse_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ) {n : ℕ}
    (μ₀ : Θ → ℝ) (φ u : Θ → Fin n → ℝ) (τ w η : Θ → Fin (n + 1) → ℝ) (c_obs : Θ → ℝ)
    (hμ₀ : Measurable μ₀) (hφ : Measurable φ) (hu : Measurable u)
    (hτ : Measurable τ) (hw : Measurable w) (hη : Measurable η) (hc_obs : Measurable c_obs)
    (hτ_pos : ∀ θ k, 0 < τ θ k) (hw_nonneg : ∀ θ k, 0 ≤ w θ k) :
    let Q := fun θ => ssmPrecision (φ θ) (τ θ) (w θ)
    let b := fun θ => ssmLinear (μ₀ θ) (φ θ) (u θ) (τ θ) (η θ)
    have hQ : ∀ i j, Measurable (fun θ => Q θ i j) :=
      measurable_ssmPrecision_entry φ τ w hφ hτ hw
    have hb : Measurable b := measurable_ssmLinear μ₀ φ u τ η hμ₀ hφ hu hτ hη
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
              Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            (∑ t : Fin n,
              (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
                Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            ((∑ k : Fin (n + 1), (-(1 / 2 : ℝ) * w p.1 k * (p.2 k) ^ 2 + η p.1 k * p.2 k)) +
              c_obs p.1))))
      (μΘ.withDensity fun θ =>
        ENNReal.ofReal (Real.exp (ssmMarginalLogZ (μ₀ θ) (φ θ) (u θ) (τ θ) (w θ) (η θ) (c_obs θ))))
      (Kernel.id ×ₖ posDefGaussKernel Q b hQ hb) := by
  intro Q b hQ hb
  have hc : Measurable (fun θ => ssmPriorConst (μ₀ θ) (u θ) (τ θ) + c_obs θ) :=
    (measurable_ssmPriorConst μ₀ u τ hμ₀ hu hτ).add hc_obs
  have hbase := logQuadMv_posDef_sound μΘ (n + 1) Q b
    (fun θ => ssmPriorConst (μ₀ θ) (u θ) (τ θ) + c_obs θ) hQ hb hc
    (fun θ => ssmPrecision_posDef (φ θ) (τ θ) (w θ) (hτ_pos θ) (hw_nonneg θ))
  have hμ_eq :
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
              Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            (∑ t : Fin n,
              (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
                Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            ((∑ k : Fin (n + 1), (-(1 / 2 : ℝ) * w p.1 k * (p.2 k) ^ 2 + η p.1 k * p.2 k)) +
              c_obs p.1)))) =
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((LogQuadMv.mk (Q p.1) (b p.1) (ssmPriorConst (μ₀ p.1) (u p.1) (τ p.1) + c_obs p.1)).eval
            p.2))) := by
    refine congrArg (Measure.withDensity _) (funext fun p =>
      congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_)
    exact ssm_weighted_logDensity_eq_logQuad (μ₀ p.1) (φ p.1) (u p.1) (τ p.1)
      (w p.1) (η p.1) (c_obs p.1) p.2
  have hν_eq :
      (μΘ.withDensity fun θ =>
        ENNReal.ofReal (Real.exp
          (ssmMarginalLogZ (μ₀ θ) (φ θ) (u θ) (τ θ) (w θ) (η θ) (c_obs θ)))) =
      (μΘ.withDensity fun θ =>
        ENNReal.ofReal (Real.exp
          (LogQuadMv.mk (Q θ) (b θ)
            (ssmPriorConst (μ₀ θ) (u θ) (τ θ) + c_obs θ)).marginalLogZPosDef)) := by
    refine congrArg (Measure.withDensity _) (funext fun θ =>
      congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_)
    exact ssmMarginalLogZ_eq_posDef (μ₀ θ) (φ θ) (u θ) (τ θ) (w θ) (η θ) (c_obs θ)
      (hτ_pos θ) (hw_nonneg θ)
  exact fiberwiseSoundRewrite_congr hbase hμ_eq.symm hν_eq.symm

/-- Measure-level `FiberwiseSoundRewrite` specialized directly to a masked-observation Gaussian
SSM (`obsMask : Fin (n + 1) → Bool`) with positive transition scales `τ θ k > 0` and positive
observation scales `σ θ k > 0` on observed timestamps (`obsMask k = true`), eliminating
`x : Fin (n + 1) → ℝ` while preserving exact marginal density, exact total evidence, and exact
conditional Gaussian reconstruction. -/
theorem ssm_masked_collapse_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ) {n : ℕ}
    (obsMask : Fin (n + 1) → Bool) (y : Fin (n + 1) → ℝ)
    (μ₀ : Θ → ℝ) (φ u : Θ → Fin n → ℝ) (τ a d σ : Θ → Fin (n + 1) → ℝ)
    (hμ₀ : Measurable μ₀) (hφ : Measurable φ) (hu : Measurable u)
    (hτ : Measurable τ) (ha : Measurable a) (hd : Measurable d) (hσ : Measurable σ)
    (hτ_pos : ∀ θ k, 0 < τ θ k)
    (hσ_pos : ∀ θ k, obsMask k = true → 0 < σ θ k) :
    let w := fun θ => ssmObsWeight obsMask (a θ) (σ θ)
    let η := fun θ => ssmObsLinear obsMask (a θ) (d θ) y (σ θ)
    let c_obs := fun θ => ssmObsConst obsMask (d θ) y (σ θ)
    let Q := fun θ => ssmPrecision (φ θ) (τ θ) (w θ)
    let b := fun θ => ssmLinear (μ₀ θ) (φ θ) (u θ) (τ θ) (η θ)
    have hw : Measurable w := by
      refine measurable_pi_iff.mpr fun k => ?_
      unfold w ssmObsWeight
      by_cases hm : obsMask k = true
      · simp only [hm, ↓reduceIte]
        exact (((measurable_pi_apply k).comp ha).pow_const 2).div
          (((measurable_pi_apply k).comp hσ).pow_const 2)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact measurable_const
    have hη : Measurable η := by
      refine measurable_pi_iff.mpr fun k => ?_
      unfold η ssmObsLinear
      by_cases hm : obsMask k = true
      · simp only [hm, ↓reduceIte]
        exact (((measurable_pi_apply k).comp ha).mul
          (measurable_const.sub ((measurable_pi_apply k).comp hd))).div
          (((measurable_pi_apply k).comp hσ).pow_const 2)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact measurable_const
    have hQ : ∀ i j, Measurable (fun θ => Q θ i j) :=
      measurable_ssmPrecision_entry φ τ w hφ hτ hw
    have hb : Measurable b := measurable_ssmLinear μ₀ φ u τ η hμ₀ hφ hu hτ hη
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
              Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            (∑ t : Fin n,
              (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
                Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ k : Fin (n + 1),
              if obsMask k then
                -(y k - (a p.1 k * p.2 k + d p.1 k)) ^ 2 / (2 * (σ p.1 k) ^ 2) -
                  Real.log (σ p.1 k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
              else 0))))
      (μΘ.withDensity fun θ =>
        ENNReal.ofReal (Real.exp (ssmMarginalLogZ (μ₀ θ) (φ θ) (u θ) (τ θ) (w θ) (η θ) (c_obs θ))))
      (Kernel.id ×ₖ posDefGaussKernel Q b hQ hb) := by
  intro w η c_obs Q b hw hη hQ hb
  have hc_obs : Measurable c_obs := by
    unfold c_obs ssmObsConst
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases hm : obsMask k = true
    · simp only [hm, ↓reduceIte]
      have hterm1 : Measurable (fun θ => -(y k - d θ k) ^ 2 / (2 * (σ θ k) ^ 2)) :=
        (((measurable_const.sub ((measurable_pi_apply k).comp hd)).pow_const 2).neg).div
          (measurable_const.mul (((measurable_pi_apply k).comp hσ).pow_const 2))
      exact (hterm1.sub (Real.measurable_log.comp ((measurable_pi_apply k).comp hσ))).sub
        measurable_const
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact measurable_const
  have hbase := ssm_collapse_sound μΘ μ₀ φ u τ w η c_obs hμ₀ hφ hu hτ hw hη hc_obs
    hτ_pos (fun θ k => ssmObsWeight_nonneg obsMask (a θ) (σ θ) k)
  have hμ_eq :
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
              Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            (∑ t : Fin n,
              (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
                Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            (∑ k : Fin (n + 1),
              if obsMask k then
                -(y k - (a p.1 k * p.2 k + d p.1 k)) ^ 2 / (2 * (σ p.1 k) ^ 2) -
                  Real.log (σ p.1 k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
              else 0)))) =
      ((μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
        ENNReal.ofReal (Real.exp
          ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
              Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            (∑ t : Fin n,
              (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
                Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
            ((∑ k : Fin (n + 1), (-(1 / 2 : ℝ) * w p.1 k * (p.2 k) ^ 2 + η p.1 k * p.2 k)) +
              c_obs p.1)))) := by
    refine congrArg (Measure.withDensity _) (funext fun p =>
      congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_)
    rw [ssm_masked_logDensity_eq_logQuad _ _ _ _ _ _ _ _ _ (hσ_pos p.1),
      ssm_weighted_logDensity_eq_logQuad]
  exact fiberwiseSoundRewrite_congr hbase hμ_eq.symm rfl

/-- Exact total-evidence, `ENNReal.log`-evidence, and pushforward-marginal preservation for
`ssm_masked_collapse_sound`. -/
theorem ssm_masked_collapse_evidence {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ) {n : ℕ}
    (obsMask : Fin (n + 1) → Bool) (y : Fin (n + 1) → ℝ)
    (μ₀ : Θ → ℝ) (φ u : Θ → Fin n → ℝ) (τ a d σ : Θ → Fin (n + 1) → ℝ)
    (hμ₀ : Measurable μ₀) (hφ : Measurable φ) (hu : Measurable u)
    (hτ : Measurable τ) (ha : Measurable a) (hd : Measurable d) (hσ : Measurable σ)
    (hτ_pos : ∀ θ k, 0 < τ θ k)
    (hσ_pos : ∀ θ k, obsMask k = true → 0 < σ θ k) :
    let w := fun θ => ssmObsWeight obsMask (a θ) (σ θ)
    let η := fun θ => ssmObsLinear obsMask (a θ) (d θ) y (σ θ)
    let c_obs := fun θ => ssmObsConst obsMask (d θ) y (σ θ)
    let μ := (μΘ.prod (volume : Measure (Fin (n + 1) → ℝ))).withDensity fun p =>
      ENNReal.ofReal (Real.exp
        ((-(p.2 0 - μ₀ p.1) ^ 2 / (2 * (τ p.1 0) ^ 2) -
            Real.log (τ p.1 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
          (∑ t : Fin n,
            (-(p.2 t.succ - (φ p.1 t * p.2 t.castSucc + u p.1 t)) ^ 2 / (2 * (τ p.1 t.succ) ^ 2) -
              Real.log (τ p.1 t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
          (∑ k : Fin (n + 1),
            if obsMask k then
              -(y k - (a p.1 k * p.2 k + d p.1 k)) ^ 2 / (2 * (σ p.1 k) ^ 2) -
                Real.log (σ p.1 k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
            else 0)))
    let ν := μΘ.withDensity fun θ =>
      ENNReal.ofReal (Real.exp (ssmMarginalLogZ (μ₀ θ) (φ θ) (u θ) (τ θ) (w θ) (η θ) (c_obs θ)))
    ν Set.univ = μ Set.univ ∧
      ENNReal.log (ν Set.univ) = ENNReal.log (μ Set.univ) ∧
      μ.map Prod.fst = ν := by
  intro w η c_obs μ ν
  have hr := ssm_masked_collapse_sound μΘ obsMask y μ₀ φ u τ a d σ
    hμ₀ hφ hu hτ ha hd hσ hτ_pos hσ_pos
  exact ⟨hr.preserves_univ, soundRewrite_logEvidence_ennreal_eq hr.toSoundRewrite, hr.marginal_eq⟩

end NumenomicsPPL

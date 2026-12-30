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
Statement-only comparator challenge for `NumenomicsPPL.TridiagonalSsm`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Part C.1: Tridiagonal SSM Precision Matrix and Exact Quadratic Form -/

def ssmDiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  (τ k ^ 2)⁻¹ +
    (if h : k.val < n then (φ ⟨k.val, h⟩) ^ 2 * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹ else 0) +
    w k

def ssmSubdiag {n : ℕ} (φ : Fin n → ℝ) (τ : Fin (n + 1) → ℝ) (t : Fin n) : ℝ :=
  -(φ t) * (τ t.succ ^ 2)⁻¹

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

def ssmLinear {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ η : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (if hk0 : k.val = 0 then μ₀ * (τ 0 ^ 2)⁻¹ else u ⟨k.val - 1, by omega⟩ * (τ k ^ 2)⁻¹) -
    (if hkn : k.val < n then
      φ ⟨k.val, hkn⟩ * u ⟨k.val, hkn⟩ * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
    else 0) +
    η k

def ssmPriorConst {n : ℕ} (μ₀ : ℝ) (u : Fin n → ℝ) (τ : Fin (n + 1) → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (μ₀ ^ 2 * (τ 0 ^ 2)⁻¹ + ∑ t : Fin n, (u t) ^ 2 * (τ t.succ ^ 2)⁻¹) -
    (∑ k : Fin (n + 1), Real.log (τ k)) -
    ((n + 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)

def ssmLogQuad {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ) :
    LogQuadMv (n + 1) where
  P := ssmPrecision φ τ w
  b := ssmLinear μ₀ φ u τ η
  c := ssmPriorConst μ₀ u τ + c_obs

def ssmObsWeight {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  if obsMask k then (a k) ^ 2 / (σ k) ^ 2 else 0

def ssmObsLinear {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a d y σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  if obsMask k then a k * (y k - d k) / (σ k) ^ 2 else 0

def ssmObsConst {n : ℕ} (obsMask : Fin (n + 1) → Bool) (d y σ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1),
    if obsMask k then
      -(y k - d k) ^ 2 / (2 * (σ k) ^ 2) - Real.log (σ k) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    else 0

theorem ssmObsWeight_nonneg {n : ℕ} (obsMask : Fin (n + 1) → Bool) (a σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    0 ≤ ssmObsWeight obsMask a σ k := by
  sorry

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
  sorry

theorem ssmPrecision_symm {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    (ssmPrecision φ τ w)ᵀ = ssmPrecision φ τ w := by
  sorry

theorem ssmPrecision_tridiagonal {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ssmPrecision φ τ w i j = 0 := by
  sorry

theorem ssmPrecision_diag_castSucc {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.castSucc t.castSucc =
      (τ t.castSucc ^ 2)⁻¹ + (φ t) ^ 2 * (τ t.succ ^ 2)⁻¹ + w t.castSucc := by
  sorry

theorem ssmPrecision_diag_last {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmPrecision φ τ w (Fin.last n) (Fin.last n) =
      (τ (Fin.last n) ^ 2)⁻¹ + w (Fin.last n) := by
  sorry

theorem ssmPrecision_subdiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.succ t.castSucc = -(φ t) * (τ t.succ ^ 2)⁻¹ := by
  sorry

theorem ssmPrecision_superdiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (t : Fin n) :
    ssmPrecision φ τ w t.castSucc t.succ = -(φ t) * (τ t.succ ^ 2)⁻¹ := by
  sorry

/-! ## Part C.2: Unit-Lower-Bidiagonal Congruence, Sum-of-Squares, and Unconditional `PosDef` -/

def ssmUnitBidiag {n : ℕ} (φ : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : j.val + 1 = i.val then -(φ ⟨j.val, by omega⟩)
    else 0

theorem ssmUnitBidiag_det {n : ℕ} (φ : Fin n → ℝ) :
    (ssmUnitBidiag φ).det = 1 := by
  sorry

theorem ssmUnitBidiag_mulVec {n : ℕ} (φ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    (ssmUnitBidiag φ).mulVec x 0 = x 0 ∧
      ∀ t : Fin n, (ssmUnitBidiag φ).mulVec x t.succ = x t.succ - φ t * x t.castSucc := by
  sorry

theorem ssmPrecision_eq_congruence {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmPrecision φ τ w =
      (ssmUnitBidiag φ)ᵀ * Matrix.diagonal (fun k => (τ k ^ 2)⁻¹) * ssmUnitBidiag φ +
        Matrix.diagonal w := by
  sorry

theorem ssmPrecision_quadForm_eq_sos {n : ℕ}
    (φ : Fin n → ℝ) (τ w x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (ssmPrecision φ τ w).mulVec x =
      (τ 0 ^ 2)⁻¹ * (x 0) ^ 2 +
        (∑ t : Fin n, (τ t.succ ^ 2)⁻¹ * (x t.succ - φ t * x t.castSucc) ^ 2) +
        (∑ k : Fin (n + 1), w k * (x k) ^ 2) := by
  sorry

theorem ssmPrecision_posDef {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    (ssmPrecision φ τ w).PosDef := by
  sorry

theorem ssm_weighted_logDensity_eq_logQuad {n : ℕ}
    (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ)
    (x : Fin (n + 1) → ℝ) :
    (-(x 0 - μ₀) ^ 2 / (2 * (τ 0) ^ 2) - Real.log (τ 0) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
      (∑ t : Fin n,
        (-(x t.succ - (φ t * x t.castSucc + u t)) ^ 2 / (2 * (τ t.succ) ^ 2) -
          Real.log (τ t.succ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      ((∑ k : Fin (n + 1), (-(1 / 2 : ℝ) * w k * (x k) ^ 2 + η k * x k)) + c_obs) =
      (ssmLogQuad μ₀ φ u τ w η c_obs).eval x := by
  sorry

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
  sorry

/-! ## Part C.3: Exact `O(T)` Bidiagonal Cholesky / Thomas Factorization `Q = L Lᵀ` -/

def ssmFilteredPrec {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    (k : ℕ) → k ≤ n → ℝ
  | 0, _ => (τ 0 ^ 2)⁻¹ + w 0
  | k + 1, hk =>
    let r := ssmFilteredPrec φ τ w k (by omega)
    r / (r * (τ ⟨k + 1, by omega⟩) ^ 2 + (φ ⟨k, by omega⟩) ^ 2) + w ⟨k + 1, by omega⟩

def ssmCholPivot {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : k.val < n then
    ssmFilteredPrec φ τ w k.val (Nat.le_of_lt h) +
      (φ ⟨k.val, h⟩) ^ 2 * (τ ⟨k.val + 1, by omega⟩ ^ 2)⁻¹
  else
    ssmFilteredPrec φ τ w k.val (Nat.le_of_lt_succ k.isLt)

theorem ssmFilteredPrec_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ∀ (k : ℕ) (hk : k ≤ n), 0 < ssmFilteredPrec φ τ w k hk := by
  sorry

theorem ssmCholPivot_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    0 < ssmCholPivot φ τ w k := by
  sorry

theorem ssmCholPivot_zero {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    ssmCholPivot φ τ w 0 = ssmDiag φ τ w 0 := by
  sorry

theorem ssmCholPivot_step {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (t : Fin n) :
    ssmCholPivot φ τ w t.succ + (ssmSubdiag φ τ t) ^ 2 / ssmCholPivot φ τ w t.castSucc =
      ssmDiag φ τ w t.succ := by
  sorry

def ssmChol {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      Real.sqrt (ssmCholPivot φ τ w i)
    else if h : j.val + 1 = i.val then
      ssmSubdiag φ τ ⟨j.val, by omega⟩ / Real.sqrt (ssmCholPivot φ τ w j)
    else
      0

theorem ssmChol_lowerBidiag {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hne : i ≠ j) (hsub : j.val + 1 ≠ i.val) :
    ssmChol φ τ w i j = 0 := by
  sorry

theorem ssmChol_lowerTriangular {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (hij : i < j) :
    ssmChol φ τ w i j = 0 := by
  sorry

theorem ssmChol_diag_pos {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    0 < ssmChol φ τ w k k := by
  sorry

theorem ssmChol_mul_transpose {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ssmChol φ τ w * (ssmChol φ τ w)ᵀ = ssmPrecision φ τ w := by
  sorry

theorem ssmChol_zero_fill_identity_order {n : ℕ}
    (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    let P := Cascade.Transforms.TakahashiSelectedInverse.permMat (Equiv.refl (Fin (n + 1)))
    let L := ssmChol φ τ w
    P * ssmPrecision φ τ w * Pᵀ = L * Lᵀ ∧
      (∀ i j : Fin (n + 1), 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → L i j = 0) ∧
      (∀ i j : Fin (n + 1), i < j → L i j = 0) := by
  sorry

theorem ssmChol_det_and_logDet {n : ℕ} (φ : Fin n → ℝ) (τ w : Fin (n + 1) → ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    (ssmPrecision φ τ w).det = (∏ k : Fin (n + 1), ssmChol φ τ w k k) ^ 2 ∧
      Real.log (ssmPrecision φ τ w).det =
        2 * ∑ k : Fin (n + 1), Real.log (ssmChol φ τ w k k) := by
  sorry

/-! ## Part C.4: `O(T)` Takahashi Selected-Inverse Recursion & Tridiagonal `HasDerivAt` -/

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
  sorry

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
  sorry

theorem tridiag_trace_eq_band_sum {n : ℕ}
    (Z Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ_symm : Zᵀ = Z) (hQ'_symm : Q'ᵀ = Q')
    (hQ'_tridiag : ∀ i j : Fin (n + 1), 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → Q' i j = 0) :
    Matrix.trace (Z * Q') =
      (∑ k : Fin (n + 1), Z k k * Q' k k) +
        2 * ∑ t : Fin n, Z t.succ t.castSucc * Q' t.succ t.castSucc := by
  sorry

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
  sorry

/-! ## Part C.5: Measure-Level `FiberwiseSoundRewrite` Eliminating the Latent State Chain -/

private lemma measurable_ssmPrecision_entry {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (φ : Θ → Fin n → ℝ) (τ w : Θ → Fin (n + 1) → ℝ)
    (hφ : Measurable φ) (hτ : Measurable τ) (hw : Measurable w)
    (i j : Fin (n + 1)) :
    Measurable (fun θ => ssmPrecision (φ θ) (τ θ) (w θ) i j) := by
  sorry

private lemma measurable_ssmLinear {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (μ₀ : Θ → ℝ) (φ u : Θ → Fin n → ℝ) (τ η : Θ → Fin (n + 1) → ℝ)
    (hμ₀ : Measurable μ₀) (hφ : Measurable φ) (hu : Measurable u)
    (hτ : Measurable τ) (hη : Measurable η) :
    Measurable (fun θ => ssmLinear (μ₀ θ) (φ θ) (u θ) (τ θ) (η θ)) := by
  sorry

def ssmMarginalLogZ {n : ℕ} (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ)
    (c_obs : ℝ) : ℝ :=
  let q := ssmLogQuad μ₀ φ u τ w η c_obs
  (1 / 2 : ℝ) * (q.b ⬝ᵥ q.P⁻¹.mulVec q.b) +
    ((n + 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) -
    (∑ k : Fin (n + 1), Real.log (ssmChol φ τ w k k)) + q.c

theorem ssmMarginalLogZ_eq_posDef {n : ℕ}
    (μ₀ : ℝ) (φ u : Fin n → ℝ) (τ w η : Fin (n + 1) → ℝ) (c_obs : ℝ)
    (hτ : ∀ k, 0 < τ k) (hw : ∀ k, 0 ≤ w k) :
    ssmMarginalLogZ μ₀ φ u τ w η c_obs =
      (ssmLogQuad μ₀ φ u τ w η c_obs).marginalLogZPosDef := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end NumenomicsPPL

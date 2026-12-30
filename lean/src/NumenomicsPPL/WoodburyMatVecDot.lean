import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import Cascade.Transforms.WoodburyExpressionCollapse
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.HoistedGramHsgp
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.SoundRewrite

/-!
# Dynamic-Scale Low-Rank Woodbury `MatVecDot` Collapse (`P ≫ N`)

Formalizes exact Pass-4 Woodbury marginalization and Matheron conditional Gaussian
reconstruction (`Numenomics/numenomics#352`, `N < P` Woodbury dual) for linear-Gaussian
models with static design `X : Matrix (Fin N) (Fin P) ℝ`, dynamic diagonal prior variances
`D(θ) = diag(d_j(θ))` (`d_j(θ) > 0`), dynamic observation noise scale `σ(θ) > 0`, and dynamic
residual `r(θ) = y - c(θ) ∈ ℝ^N`.

1. **Strict SPD**:
   Both the `N × N` Woodbury marginal covariance `M = σ² I_N + X D Xᵀ` and the `P × P` dense
   precision `P_prec = D⁻¹ + σ⁻² Xᵀ X` are strictly positive definite (`Matrix.PosDef`) for all
   `d_j > 0` and `σ > 0` (no rank assumption on `X`).
2. **Sherman–Morrison–Woodbury inverse, determinant, and quadratic-form identities**:
   - `P_prec⁻¹ = D - D Xᵀ M⁻¹ X D` and dual `M⁻¹ = σ⁻² I_N - σ⁻⁴ X P_prec⁻¹ Xᵀ`.
   - `det(P_prec) · (∏ d_j) · (σ²)^N = det(M)` and
     `log det(P_prec) + ∑ log d_j + 2 N log σ = log det(M)`.
   - `rᵀ M⁻¹ r = σ⁻² ‖r‖² - σ⁻⁴ (Xᵀ r)ᵀ P_prec⁻¹ (Xᵀ r)`.
   - Exact agreement between the `N × N` Woodbury marginal log-density `DenseGp.logPdf M r` and
     the `P × P` dense-precision marginal log-density `(woodburyDenseLogQuad X r d σ).marginalLogZPosDef`.
3. **Measure-level Matheron conditional Gaussian reconstruction**:
   Pushing `N(0, D) × N(0, σ² I_N)` forward along the rectangular Matheron map
   `(ε_β, ε_y) ↦ ε_β + D Xᵀ M⁻¹ (r - X ε_β - ε_y)` yields the exact conditional Gaussian
   posterior `N(m*, P_prec⁻¹)` where `m* = D Xᵀ M⁻¹ r = P_prec⁻¹ (σ⁻² Xᵀ r)`.
4. **Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`)**:
   `woodbury_matVecDot_sound` eliminates `β ∈ ℝ^P` to the `N × N` Woodbury-reduced marginal
   measure with exact Matheron reconstruction kernel `Kernel.id ×ₖ woodburyMatheronKernel`,
   and `woodbury_matVecDot_marginal_eq_dense` proves the Woodbury-reduced marginal measure
   equals the exact `P × P` dense-precision marginal measure identically.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Definitions -/

/-- `N × N` Woodbury marginal covariance `M = σ² I_N + X D Xᵀ` where `D = diag(d)`. -/
def woodburyCov {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) + X * Matrix.diagonal d * Xᵀ

/-- `P × P` dense regression precision `P_prec = D⁻¹ + σ⁻² Xᵀ X` where `D = diag(d)`. -/
def woodburyPrec {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  Matrix.diagonal (fun j => (d j)⁻¹) + (σ ^ 2)⁻¹ • (Xᵀ * X)

/-- Woodbury Kalman-style gain matrix `G = D Xᵀ M⁻¹ ∈ ℝ^{P × N}`. -/
def woodburyGain {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin P) (Fin N) ℝ :=
  Matrix.diagonal d * Xᵀ * (woodburyCov X d σ)⁻¹

/-- Rectangular Matheron conditional Gaussian sampling map: given an independent prior draw
`z.1 ~ N(0, D)` and noise draw `z.2 ~ N(0, σ² I_N)`, returns
`z.1 + D Xᵀ M⁻¹ (r - X z.1 - z.2)`. -/
def woodburyMatheron {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (r : Fin N → ℝ) (z : (Fin P → ℝ) × (Fin N → ℝ)) : Fin P → ℝ :=
  z.1 + (woodburyGain X d σ).mulVec (r - X.mulVec z.1 - z.2)

/-- Equivalent `P × P` dense-precision `LogQuadMv P` for the joint density
`β ~ N(0, D)`, `r | β ~ N(X β, σ² I_N)`. -/
def woodburyDenseLogQuad {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (r : Fin N → ℝ)
    (d : Fin P → ℝ) (σ : ℝ) : LogQuadMv P where
  P := woodburyPrec X d σ
  b := (σ ^ 2)⁻¹ • Xᵀ.mulVec r
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (r ⬝ᵥ r) -
    (1 / 2 : ℝ) * (∑ j : Fin P, Real.log (d j)) -
    (N : ℝ) * Real.log σ -
    ((P : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

/-! ## Part B.1: Strict Positive Definiteness of `M` and `P_prec` -/

/-- Strict positive definiteness of the `N × N` Woodbury marginal covariance
`M = σ² I_N + X D Xᵀ` for all `d_j > 0` and `σ > 0` (no rank assumption on `X`). -/
theorem woodburyCov_posDef {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Fin P → ℝ) (σ : ℝ) (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyCov X d σ).PosDef := by
  unfold woodburyCov
  have hS : (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (pow_pos hσ 2)
  have hD : (Matrix.diagonal d).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (hd j).le
  have hXDX : (X * Matrix.diagonal d * Xᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same X
  exact hS.add_posSemidef hXDX

/-- Strict positive definiteness of the `P × P` dense precision
`P_prec = D⁻¹ + σ⁻² Xᵀ X` for all `d_j > 0` and `σ > 0` (no rank assumption on `X`). -/
theorem woodburyPrec_posDef {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Fin P → ℝ) (σ : ℝ) (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyPrec X d σ).PosDef := by
  unfold woodburyPrec
  have hDinv : (Matrix.diagonal (fun j : Fin P => (d j)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j => inv_pos.mpr (hd j)
  have hXtX : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact hDinv.add_posSemidef (hXtX.smul (inv_pos.mpr (pow_pos hσ 2)).le)

/-! ## Part B.2: Sherman–Morrison–Woodbury Inverse, Determinant, and Quadratic-Form Identities -/

private lemma diag_const_eq_smul_one {N : ℕ} (a : ℝ) :
    Matrix.diagonal (fun _ : Fin N => a) = a • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma woodburyPrec_eq_heteroscedastic {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    woodburyPrec X d σ =
      Matrix.diagonal (fun j => (d j)⁻¹) +
        Xᵀ * Matrix.diagonal (fun _ : Fin N => (σ ^ 2)⁻¹) * X := by
  unfold woodburyPrec
  rw [diag_const_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private lemma woodburyCov_eq_heteroscedastic {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    woodburyCov X d σ =
      Matrix.diagonal (fun _ : Fin N => σ ^ 2) + X * Matrix.diagonal d * Xᵀ := by
  unfold woodburyCov
  rw [diag_const_eq_smul_one]

/-- Exact precision-gain identity `P_prec * G = σ⁻² Xᵀ` where `G = D Xᵀ M⁻¹`. -/
theorem woodbury_prec_mul_gain {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    woodburyPrec X d σ * woodburyGain X d σ = (σ ^ 2)⁻¹ • Xᵀ := by
  have hM_unit : IsUnit (woodburyCov X d σ).det :=
    isUnit_iff_ne_zero.mpr (woodburyCov_posDef X d σ hd hσ).det_pos.ne'
  have hDD : Matrix.diagonal (fun j => (d j)⁻¹) * Matrix.diagonal d = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [(hd i).ne']
    · simp [h]
  have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  have hstep : woodburyPrec X d σ * (Matrix.diagonal d * Xᵀ) =
      ((σ ^ 2)⁻¹ • Xᵀ) * woodburyCov X d σ := by
    unfold woodburyPrec woodburyCov
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hσ2, one_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal (fun j => (d j)⁻¹)) (Matrix.diagonal d),
      hDD, Matrix.one_mul]
  unfold woodburyGain
  rw [← Matrix.mul_assoc, hstep, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]

/-- Exact Sherman–Morrison–Woodbury inverse identities for both `P_prec⁻¹` and `M⁻¹`:
1. `P_prec⁻¹ = D - D Xᵀ M⁻¹ X D`.
2. `M⁻¹ = σ⁻² I_N - σ⁻⁴ X P_prec⁻¹ Xᵀ`. -/
theorem woodbury_matVecDot_inv {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    let D := Matrix.diagonal d
    let M := woodburyCov X d σ
    let Pprec := woodburyPrec X d σ
    Pprec⁻¹ = D - D * Xᵀ * M⁻¹ * X * D ∧
      M⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ) := by
  intro D M Pprec
  have hM_unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (woodburyCov_posDef X d σ hd hσ).det_pos.ne'
  have hP_unit : IsUnit Pprec.det :=
    isUnit_iff_ne_zero.mpr (woodburyPrec_posDef X d σ hd hσ).det_pos.ne'
  have hPinv : Pprec⁻¹ = D - D * Xᵀ * M⁻¹ * X * D := by
    have h := (Cascade.Transforms.WoodburyExpressionCollapse.woodbury_precision_inverse
      X d (fun _ : Fin N => σ ^ 2) (fun j => (hd j).ne') (fun _ => (pow_pos hσ 2).ne')
      (by rwa [← woodburyCov_eq_heteroscedastic])).2
    rw [← woodburyPrec_eq_heteroscedastic, ← woodburyCov_eq_heteroscedastic] at h
    exact h
  have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  have hgain : Pprec * woodburyGain X d σ = (σ ^ 2)⁻¹ • Xᵀ :=
    woodbury_prec_mul_gain X d σ hd hσ
  have hMinv : M⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
      ((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ) := by
    have hmul :
        M * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
          ((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ)) = 1 := by
      have hX_Pinv : (X * D * Xᵀ) * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) -
          M * (((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ)) = 0 := by
        have hP_D : Pprec * D = 1 + (σ ^ 2)⁻¹ • (Xᵀ * X * D) := by
          unfold Pprec woodburyPrec D
          rw [Matrix.add_mul, Matrix.smul_mul]
          have hDD : Matrix.diagonal (fun j => (d j)⁻¹) * Matrix.diagonal d = 1 := by
            ext i j
            by_cases h : i = j
            · subst h; simp [(hd i).ne']
            · simp [h]
          rw [hDD]
        have hM_X : M * X = (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) + X * D * Xᵀ) * X := rfl
        have hMX_eq : M * X = σ ^ 2 • (X * D * Pprec) := by
          rw [hM_X, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
          have hDP : D * Pprec = 1 + (σ ^ 2)⁻¹ • (D * Xᵀ * X) := by
            unfold Pprec woodburyPrec D
            rw [Matrix.mul_add, Matrix.mul_smul]
            have hDD : Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹) = 1 := by
              ext i j
              by_cases h : i = j
              · subst h; simp [(hd i).ne']
              · simp [h]
            rw [hDD, Matrix.mul_assoc]
          rw [Matrix.mul_assoc X D Pprec, hDP, Matrix.mul_add, Matrix.mul_one,
            Matrix.mul_smul, smul_add, smul_smul, mul_inv_cancel₀ hσ2, one_smul]
          simp only [Matrix.mul_assoc]
        have hRHS :
            M * (((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ)) =
              (σ ^ 2)⁻¹ • (X * D * Xᵀ) := by
          calc
            M * (((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ))
                = ((σ ^ 2)⁻¹) ^ 2 • ((M * X) * Pprec⁻¹ * Xᵀ) := by
                  rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
            _ = ((σ ^ 2)⁻¹) ^ 2 • ((σ ^ 2 • (X * D * Pprec)) * Pprec⁻¹ * Xᵀ) := by
                  rw [hMX_eq]
            _ = (((σ ^ 2)⁻¹) ^ 2 * σ ^ 2) • (X * D * (Pprec * Pprec⁻¹) * Xᵀ) := by
                  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            _ = (σ ^ 2)⁻¹ • (X * D * Xᵀ) := by
                  rw [Matrix.mul_nonsing_inv Pprec hP_unit, Matrix.mul_one,
                    show ((σ ^ 2)⁻¹) ^ 2 * σ ^ 2 = (σ ^ 2)⁻¹ by field_simp [hσ2]]
        rw [hRHS, Matrix.mul_smul, Matrix.mul_one, sub_self]
      calc
        M * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
            ((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ))
            = M * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) -
                M * (((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ)) := Matrix.mul_sub _ _ _
        _ = (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) *
                ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) +
              ((X * D * Xᵀ) * ((σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) -
                M * (((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ))) := by
              dsimp only [M, woodburyCov]; rw [Matrix.add_mul]; abel
        _ = 1 + 0 := by
              rw [hX_Pinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                smul_smul, mul_inv_cancel₀ hσ2, one_smul]
        _ = 1 := add_zero 1
    exact Matrix.inv_eq_right_inv hmul
  exact ⟨hPinv, hMinv⟩

/-- Matrix determinant lemma for dynamic-scale Woodbury `MatVecDot`:
`det(P_prec) · (∏ d_j) · (σ²)^N = det(M)`. -/
theorem woodbury_matVecDot_det {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyPrec X d σ).det * (∏ j : Fin P, d j) * (σ ^ 2) ^ N =
      (woodburyCov X d σ).det := by
  have h := Cascade.Transforms.WoodburyExpressionCollapse.woodbury_det_lemma
    X d (fun _ : Fin N => σ ^ 2) (fun j => (hd j).ne') (fun _ => (pow_pos hσ 2).ne')
  dsimp only at h
  rw [← woodburyPrec_eq_heteroscedastic, ← woodburyCov_eq_heteroscedastic,
    Matrix.det_diagonal, Matrix.det_diagonal] at h
  simpa [Finset.prod_const] using h

/-- Exact log-determinant identity linking `P_prec` and `M`:
`log det(P_prec) + ∑ log d_j + 2 N log σ = log det(M)`. -/
theorem woodbury_matVecDot_logDet {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    Real.log (woodburyPrec X d σ).det + (∑ j : Fin P, Real.log (d j)) +
        2 * (N : ℝ) * Real.log σ =
      Real.log (woodburyCov X d σ).det := by
  have hPpos : 0 < (woodburyPrec X d σ).det := (woodburyPrec_posDef X d σ hd hσ).det_pos
  have hDpos : 0 < ∏ j : Fin P, d j := Finset.prod_pos fun j _ => hd j
  have hSpos : 0 < (σ ^ 2) ^ N := pow_pos (pow_pos hσ 2) N
  have hdet := woodbury_matVecDot_det X d σ hd hσ
  have hlog := congrArg Real.log hdet
  rw [Real.log_mul (mul_pos hPpos hDpos).ne' hSpos.ne',
    Real.log_mul hPpos.ne' hDpos.ne',
    Real.log_prod fun j _ => (hd j).ne',
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Exact Woodbury quadratic-form identity:
`rᵀ M⁻¹ r = σ⁻² ‖r‖² - σ⁻⁴ (Xᵀ r)ᵀ P_prec⁻¹ (Xᵀ r)`. -/
theorem woodbury_matVecDot_quadForm {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    r ⬝ᵥ (woodburyCov X d σ)⁻¹.mulVec r =
      (σ ^ 2)⁻¹ * (r ⬝ᵥ r) -
        ((σ ^ 2)⁻¹) ^ 2 * ((Xᵀ.mulVec r) ⬝ᵥ (woodburyPrec X d σ)⁻¹.mulVec (Xᵀ.mulVec r)) := by
  have hMinv := (woodbury_matVecDot_inv X d σ hd hσ).2
  rw [hMinv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  have hvecMul : r ᵥ* X = Xᵀ.mulVec r := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvecMul,
    Matrix.mulVec_mulVec]

/-- Exact mode equivalence: `G r = D Xᵀ M⁻¹ r = P_prec⁻¹ (σ⁻² Xᵀ r)`. -/
theorem woodbury_matVecDot_mode_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyGain X d σ).mulVec r =
      (woodburyPrec X d σ)⁻¹.mulVec ((σ ^ 2)⁻¹ • Xᵀ.mulVec r) := by
  have hP_unit : IsUnit (woodburyPrec X d σ).det :=
    isUnit_iff_ne_zero.mpr (woodburyPrec_posDef X d σ hd hσ).det_pos.ne'
  have hgain : woodburyPrec X d σ * woodburyGain X d σ = (σ ^ 2)⁻¹ • Xᵀ :=
    woodbury_prec_mul_gain X d σ hd hσ
  calc
    (woodburyGain X d σ).mulVec r
        = ((woodburyPrec X d σ)⁻¹ * woodburyPrec X d σ * woodburyGain X d σ).mulVec r := by
          rw [Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mul]
    _ = ((woodburyPrec X d σ)⁻¹ * ((σ ^ 2)⁻¹ • Xᵀ)).mulVec r := by
          rw [Matrix.mul_assoc, hgain]
    _ = (woodburyPrec X d σ)⁻¹.mulVec ((σ ^ 2)⁻¹ • Xᵀ.mulVec r) := by
          rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]

/-- Exact pointwise joint log-density equality between `DenseGp.logPdf D β + DenseGp.logPdf (σ² I) (r - X β)`
and `(woodburyDenseLogQuad X r d σ).eval β`. -/
theorem woodbury_matVecDot_joint_eq_logQuad {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ) (β : Fin P → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.logPdf (Matrix.diagonal d) β +
        DenseGp.logPdf (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r - X.mulVec β) =
      (woodburyDenseLogQuad X r d σ).eval β := by
  have hDinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j => (d j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases h : i = j
    · subst h; simp [(hd i).ne']
    · simp [h]
  have hSinv : (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (pow_pos hσ 2).ne', one_smul]
  have hDlog : Real.log (Matrix.diagonal d).det = ∑ j : Fin P, Real.log (d j) := by
    rw [Matrix.det_diagonal, Real.log_prod fun j _ => (hd j).ne']
  have hSlog : Real.log (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).det =
      2 * (N : ℝ) * Real.log σ := by
    rw [← diag_const_eq_smul_one, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.log_pow, Real.log_pow]
    ring
  have hvecMul : ∀ u : Fin N → ℝ, u ᵥ* X = Xᵀ.mulVec u := fun u => by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hquad_lik :
      (r - X.mulVec β) ⬝ᵥ (r - X.mulVec β) =
        r ⬝ᵥ r - 2 * (Xᵀ.mulVec r) ⬝ᵥ β + β ⬝ᵥ (Xᵀ * X).mulVec β := by
    have hc1 : r ⬝ᵥ X.mulVec β = (Xᵀ.mulVec r) ⬝ᵥ β := by
      rw [Matrix.dotProduct_mulVec, hvecMul]
    have hc2 : (X.mulVec β) ⬝ᵥ r = (Xᵀ.mulVec r) ⬝ᵥ β := by
      rw [dotProduct_comm, hc1]
    have hq : (X.mulVec β) ⬝ᵥ (X.mulVec β) = β ⬝ᵥ (Xᵀ * X).mulVec β := by
      calc
        (X.mulVec β) ⬝ᵥ (X.mulVec β)
            = (Xᵀ.mulVec (X.mulVec β)) ⬝ᵥ β := by rw [Matrix.dotProduct_mulVec, hvecMul]
        _ = β ⬝ᵥ Xᵀ.mulVec (X.mulVec β) := dotProduct_comm _ _
        _ = β ⬝ᵥ (Xᵀ * X).mulVec β := by rw [Matrix.mulVec_mulVec]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hc1, hc2, hq]
    ring
  unfold DenseGp.logPdf LogQuadMv.eval woodburyDenseLogQuad woodburyPrec
  rw [hDinv, hSinv, hDlog, hSlog, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, hquad_lik, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Exact marginal log-density equivalence between the `N × N` Woodbury covariance form
`DenseGp.logPdf M r` and the `P × P` dense-precision marginal `(woodburyDenseLogQuad X r d σ).marginalLogZPosDef`. -/
theorem woodbury_matVecDot_marginalLogZ_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.logPdf (woodburyCov X d σ) r =
      (woodburyDenseLogQuad X r d σ).marginalLogZPosDef := by
  unfold DenseGp.logPdf LogQuadMv.marginalLogZPosDef woodburyDenseLogQuad
  dsimp only
  rw [← woodbury_matVecDot_logDet X d σ hd hσ, woodbury_matVecDot_quadForm X d σ r hd hσ,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact `ENNReal` joint density factorization
`p(β) p(r | β) = p_M(r) · p_{P_prec⁻¹}(β - G r)` (derived internally from the corresponding
log-space identity). -/
theorem woodbury_matVecDot_pdf_factorization {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ) (β : Fin P → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.pdf (Matrix.diagonal d) β *
        DenseGp.pdf (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r - X.mulVec β) =
      DenseGp.pdf (woodburyCov X d σ) r *
        DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r) := by
  unfold DenseGp.pdf
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [woodbury_matVecDot_joint_eq_logQuad X d σ r β hd hσ,
    woodbury_matVecDot_marginalLogZ_eq X d σ r hd hσ,
    woodbury_matVecDot_mode_eq X d σ r hd hσ]
  exact logQuadMv_posDef_eval_eq (woodburyDenseLogQuad X r d σ)
    (woodburyPrec_posDef X d σ hd hσ) β

/-! ## Part B.3: Measure-Level Matheron Conditional Gaussian Law (`N × P` Rectangular Design) -/

private lemma woodbury_matheron_translated {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ)
    (r t : Fin N → ℝ) (g : (Fin P → ℝ) → ℝ≥0∞) :
    (∫⁻ β : Fin P → ℝ,
        DenseGp.pdf (Matrix.diagonal d) β *
          DenseGp.pdf (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (t - X.mulVec β) *
          g (β + (woodburyGain X d σ).mulVec (r - t))) =
      DenseGp.pdf (woodburyCov X d σ) t *
        ∫⁻ β : Fin P → ℝ,
          DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r) * g β := by
  simp_rw [woodbury_matVecDot_pdf_factorization X d σ t _ hd hσ, mul_assoc]
  rw [lintegral_const_mul' _ _ (show DenseGp.pdf (woodburyCov X d σ) t ≠ ⊤ from
    ENNReal.ofReal_ne_top)]
  apply congrArg (fun z => DenseGp.pdf (woodburyCov X d σ) t * z)
  let a : Fin P → ℝ := (woodburyGain X d σ).mulVec (r - t)
  rw [← lintegral_add_left_eq_self
    (fun β => DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r) * g β) a]
  refine lintegral_congr fun β => ?_
  have h1 : a + β - (woodburyGain X d σ).mulVec r = β - (woodburyGain X d σ).mulVec t := by
    unfold a
    rw [Matrix.mulVec_sub]
    abel
  rw [h1, add_comm a β]

/-- Exact measure-level Matheron simulation law for rectangular design `X : Matrix (Fin N) (Fin P) ℝ`:
pushing `N(0, D) × N(0, σ² I_N)` forward along
`(ε_β, ε_y) ↦ ε_β + D Xᵀ M⁻¹ (r - X ε_β - ε_y)` yields the exact conditional Gaussian
posterior `N(G r, P_prec⁻¹)` on `Fin P → ℝ`. -/
theorem woodbury_matheron_map {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    let D := Matrix.diagonal d
    let S := σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)
    ((volume.withDensity (DenseGp.pdf D)).prod (volume.withDensity (DenseGp.pdf S))).map
        (woodburyMatheron X d σ r) =
      volume.withDensity (fun β =>
        DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r)) := by
  intro D S
  ext s hs
  let g := s.indicator (1 : (Fin P → ℝ) → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hs
  have hX : Measurable (fun v : Fin P → ℝ => X.mulVec v) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun v : Fin P → ℝ => ∑ j : Fin P, X i j * v j)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hG : Measurable (fun v : Fin N → ℝ => (woodburyGain X d σ).mulVec v) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun v : Fin N → ℝ => ∑ j : Fin N, woodburyGain X d σ i j * v j)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hm : Measurable (woodburyMatheron X d σ r) := by
    unfold woodburyMatheron
    exact measurable_fst.add
      (hG.comp ((measurable_const.sub (hX.comp measurable_fst)).sub measurable_snd))
  have hgm : Measurable (fun z => g (woodburyMatheron X d σ r z)) := hg.comp hm
  have hw : Measurable (fun z : (Fin P → ℝ) × (Fin N → ℝ) =>
      DenseGp.pdf D z.1 * DenseGp.pdf S z.2) :=
    ((DenseGp.measurable_pdf D).comp measurable_fst).mul
      ((DenseGp.measurable_pdf S).comp measurable_snd)
  have hc : Measurable (fun β =>
      DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r)) :=
    (DenseGp.measurable_pdf _).comp (measurable_id.sub measurable_const)
  conv_lhs => rw [← lintegral_indicator_one hs]
  conv_rhs => rw [← lintegral_indicator_one hs]
  rw [lintegral_map hg hm,
    prod_withDensity (DenseGp.measurable_pdf D) (DenseGp.measurable_pdf S),
    lintegral_withDensity_eq_lintegral_mul _ hw hgm,
    lintegral_withDensity_eq_lintegral_mul _ hc hg,
    lintegral_prod _ (hw.mul hgm).aemeasurable]
  let F (β : Fin P → ℝ) (t : Fin N → ℝ) :=
    DenseGp.pdf D β * DenseGp.pdf S (t - X.mulVec β) *
      g (β + (woodburyGain X d σ).mulVec (r - t))
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact (((DenseGp.measurable_pdf D).comp measurable_fst).mul
      ((DenseGp.measurable_pdf S).comp (measurable_snd.sub (hX.comp measurable_fst)))).mul
      (hg.comp (measurable_fst.add (hG.comp (measurable_const.sub measurable_snd))))
  calc
    _ = ∫⁻ β : Fin P → ℝ, ∫⁻ t : Fin N → ℝ, F β t := by
      refine lintegral_congr fun β => ?_
      rw [← lintegral_add_left_eq_self (F β) (X.mulVec β)]
      refine lintegral_congr fun e => ?_
      have hsub : r - (X.mulVec β + e) = r - X.mulVec β - e := by abel
      simp only [F, add_sub_cancel_left, Pi.mul_apply, woodburyMatheron, hsub, g]
    _ = ∫⁻ t : Fin N → ℝ, ∫⁻ β : Fin P → ℝ, F β t := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      simp only [F, D, S, woodbury_matheron_translated X d σ hd hσ r, Pi.mul_apply]
      rw [lintegral_mul_const _ (DenseGp.measurable_pdf _),
        DenseGp.normalized (woodburyCov_posDef X d σ hd hσ), one_mul]

/-! ## Part B.4: Measure-Level `FiberwiseSoundRewrite` & Equivalence to Dense Marginal -/

private lemma measurable_woodburyCov_entry {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd : Measurable d) (hσ : Measurable σ) (i j : Fin N) :
    Measurable (fun θ => woodburyCov X (d θ) (σ θ) i j) := by
  unfold woodburyCov
  have h1 : Measurable (fun θ => (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hσ.pow_const 2).mul measurable_const
  have h2 : Measurable (fun θ => (X * Matrix.diagonal (d θ) * Xᵀ) i j) := by
    have heq : (fun θ => (X * Matrix.diagonal (d θ) * Xᵀ) i j) =
        fun θ => ∑ k : Fin P, (X i k * X j k) * d θ k := by
      funext θ
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    rw [heq]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul ((measurable_pi_apply k).comp hd)
  exact h1.add h2

private lemma measurable_woodburyPrec_entry {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd : Measurable d) (hσ : Measurable σ) (i j : Fin P) :
    Measurable (fun θ => woodburyPrec X (d θ) (σ θ) i j) := by
  unfold woodburyPrec
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hdiag : Measurable (fun θ => if i = j then (d θ i)⁻¹ else 0) := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]
      exact ((measurable_pi_apply j).comp hd).inv
    · simp only [h, ↓reduceIte]
      exact measurable_const
  exact hdiag.add (((hσ.pow_const 2).inv).mul measurable_const)

private lemma measurable_woodburyGain_entry {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd : Measurable d) (hσ : Measurable σ) (i : Fin P) (j : Fin N) :
    Measurable (fun θ => woodburyGain X (d θ) (σ θ) i j) := by
  have hMinv : ∀ r c, Measurable (fun θ => (woodburyCov X (d θ) (σ θ))⁻¹ r c) :=
    fun r c => measurable_matrix_inv_entry (measurable_woodburyCov_entry X d σ hd hσ) r c
  have heq : (fun θ => woodburyGain X (d θ) (σ θ) i j) =
      fun θ => d θ i * ∑ k : Fin N, X k i * (woodburyCov X (d θ) (σ θ))⁻¹ k j := by
    funext θ
    unfold woodburyGain
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  rw [heq]
  exact ((measurable_pi_apply i).comp hd).mul
    (Finset.measurable_sum _ fun k _ => measurable_const.mul (hMinv k j))

private lemma measurable_woodbury_logPdf_param {α : Type*} [MeasurableSpace α] {K : ℕ}
    {A : α → Matrix (Fin K) (Fin K) ℝ} {v : α → Fin K → ℝ}
    (hA : ∀ i j, Measurable (fun a => A a i j)) (hv : Measurable v) :
    Measurable (fun a => DenseGp.logPdf (A a) (v a)) := by
  have hdet := measurable_det_fin hA
  have hAinv : ∀ i j, Measurable (fun a => (A a)⁻¹ i j) :=
    fun i j => measurable_matrix_inv_entry hA i j
  have hAinv_v : Measurable (fun a => (A a)⁻¹.mulVec (v a)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun a => ∑ j : Fin K, (A a)⁻¹ i j * v a j)
    exact Finset.measurable_sum _ fun j _ => (hAinv i j).mul ((measurable_pi_apply j).comp hv)
  have hquad : Measurable (fun a => v a ⬝ᵥ (A a)⁻¹.mulVec (v a)) := by
    change Measurable (fun a => ∑ i : Fin K, v a i * ((A a)⁻¹.mulVec (v a)) i)
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply i).comp hAinv_v)
  unfold DenseGp.logPdf
  exact (measurable_const.sub ((Real.measurable_log.comp hdet).div_const 2)).sub (hquad.div_const 2)

/-- Explicit Matheron conditional Gaussian Markov kernel for Woodbury `MatVecDot` collapse:
at each `θ`, simulates independent `ε_β ~ N(0, D(θ))` and `ε_y ~ N(0, σ(θ)² I_N)` and applies
`woodburyMatheron X (d θ) (σ θ) (r θ)`. -/
def woodburyMatheronKernel {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    Kernel Θ (Fin P → ℝ) where
  toFun θ :=
    ((volume.withDensity (DenseGp.pdf (Matrix.diagonal (d θ)))).prod
      (volume.withDensity (DenseGp.pdf (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))))).map
      (woodburyMatheron X (d θ) (σ θ) (r θ))
  measurable' := by
    have hPinv : ∀ i j, Measurable (fun θ => (woodburyPrec X (d θ) (σ θ))⁻¹ i j) :=
      fun i j => measurable_matrix_inv_entry (measurable_woodburyPrec_entry X d σ hd_meas hσ_meas) i j
    have hG : ∀ i j, Measurable (fun θ => woodburyGain X (d θ) (σ θ) i j) :=
      measurable_woodburyGain_entry X d σ hd_meas hσ_meas
    have hGr : Measurable (fun θ => (woodburyGain X (d θ) (σ θ)).mulVec (r θ)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      change Measurable (fun θ => ∑ j : Fin N, woodburyGain X (d θ) (σ θ) i j * r θ j)
      exact Finset.measurable_sum _ fun j _ => (hG i j).mul ((measurable_pi_apply j).comp hr_meas)
    have hcond : Measurable (fun p : Θ × (Fin P → ℝ) =>
        DenseGp.pdf (woodburyPrec X (d p.1) (σ p.1))⁻¹
          (p.2 - (woodburyGain X (d p.1) (σ p.1)).mulVec (r p.1))) :=
      (measurable_woodbury_logPdf_param
        (fun i j => (hPinv i j).comp measurable_fst)
        (measurable_snd.sub (hGr.comp measurable_fst))).exp.ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : ∀ θ,
        (((volume.withDensity (DenseGp.pdf (Matrix.diagonal (d θ)))).prod
          (volume.withDensity (DenseGp.pdf (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))))).map
          (woodburyMatheron X (d θ) (σ θ) (r θ))) s =
        ∫⁻ β : Fin P → ℝ,
          (Set.univ ×ˢ s : Set (Θ × (Fin P → ℝ))).indicator
            (fun p => DenseGp.pdf (woodburyPrec X (d p.1) (σ p.1))⁻¹
              (p.2 - (woodburyGain X (d p.1) (σ p.1)).mulVec (r p.1))) (θ, β) := fun θ => by
      rw [woodbury_matheron_map X (d θ) (σ θ) (r θ) (hd_pos θ) (hσ_pos θ),
        withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun β => ?_
      by_cases hβ : β ∈ s <;> simp [hβ]
    simp_rw [heq]
    exact (hcond.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'

/-- Pointwise density characterization of `woodburyMatheronKernel`. -/
theorem woodburyMatheronKernel_apply {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) (θ : Θ) :
    woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos θ =
      volume.withDensity (fun β =>
        DenseGp.pdf (woodburyPrec X (d θ) (σ θ))⁻¹
          (β - (woodburyGain X (d θ) (σ θ)).mulVec (r θ))) :=
  woodbury_matheron_map X (d θ) (σ θ) (r θ) (hd_pos θ) (hσ_pos θ)

/-- `woodburyMatheronKernel` is a Markov kernel. -/
lemma isMarkovKernel_woodburyMatheronKernel {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    IsMarkovKernel (woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos) := by
  refine ⟨fun θ => ⟨?_⟩⟩
  rw [woodburyMatheronKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact DenseGp.shift_normalized (woodburyPrec_posDef X (d θ) (σ θ) (hd_pos θ) (hσ_pos θ)).inv _

/-- Measure-level `FiberwiseSoundRewrite` (extending `SoundRewrite`) for dynamic-scale
low-rank Woodbury `MatVecDot` collapse (`P ≫ N`):
eliminates `β : Fin P → ℝ` from the joint measure on `Θ × (Fin P → ℝ)` to the `N × N`
Woodbury-reduced marginal measure `μΘ.withDensity (fun θ => DenseGp.pdf (M θ) (y - c θ))`
with the explicit Matheron conditional Gaussian reconstruction kernel
`Kernel.id ×ₖ woodburyMatheronKernel`. -/
theorem woodbury_matVecDot_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hc_meas : Measurable c) (hd_meas : Measurable d) (hσ_meas : Measurable σ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let r : Θ → Fin N → ℝ := fun θ => y - c θ
    have hr_meas : Measurable r := measurable_const.sub hc_meas
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin P → ℝ))).withDensity fun p =>
        DenseGp.pdf (Matrix.diagonal (d p.1)) p.2 *
          DenseGp.pdf (σ p.1 ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
            (r p.1 - X.mulVec p.2))
      (μΘ.withDensity fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ))
      (Kernel.id ×ₖ woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos) := by
  intro r hr_meas
  let κ := woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos
  have : IsMarkovKernel κ :=
    isMarkovKernel_woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos
  have hM_meas : ∀ i j, Measurable (fun θ => woodburyCov X (d θ) (σ θ) i j) :=
    measurable_woodburyCov_entry X d σ hd_meas hσ_meas
  have hMarg_meas : Measurable (fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ)) :=
    (measurable_woodbury_logPdf_param hM_meas hr_meas).exp.ennreal_ofReal
  have hD_meas : ∀ i j, Measurable (fun θ => Matrix.diagonal (d θ) i j) := fun i j => by
    simp only [Matrix.diagonal_apply]
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; exact (measurable_pi_apply j).comp hd_meas
    · simp only [h, ↓reduceIte]; exact measurable_const
  have hS_meas : ∀ i j, Measurable (fun θ => (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) :=
    fun i j => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (hσ_meas.pow_const 2).mul measurable_const
  have hXβ : Measurable (fun p : Θ × (Fin P → ℝ) => X.mulVec p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun p : Θ × (Fin P → ℝ) => ∑ j : Fin P, X i j * p.2 j)
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
  have hJoint_meas : Measurable (fun p : Θ × (Fin P → ℝ) =>
      DenseGp.pdf (Matrix.diagonal (d p.1)) p.2 *
        DenseGp.pdf (σ p.1 ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r p.1 - X.mulVec p.2)) :=
    ((measurable_woodbury_logPdf_param
        (fun i j => (hD_meas i j).comp measurable_fst) measurable_snd).exp.ennreal_ofReal).mul
      ((measurable_woodbury_logPdf_param
        (fun i j => (hS_meas i j).comp measurable_fst)
        ((hr_meas.comp measurable_fst).sub hXβ)).exp.ennreal_ofReal)
  refine
    { markov := inferInstance
      sound := ?_
      fiberwise := isFiberwiseKernel_id_prod κ }
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul μΘ hMarg_meas (Kernel.measurable_coe _ hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    MeasureTheory.lintegral_prod _ (hJoint_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply]
  rw [Kernel.id_prod_apply' κ θ hs, woodburyMatheronKernel_apply,
    withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul' _ _ (show DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ) ≠ ⊤ from
      ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun β => ?_
  by_cases hmem : (θ, β) ∈ s
  · have hmem' : β ∈ Prod.mk θ ⁻¹' s := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    exact (woodbury_matVecDot_pdf_factorization X (d θ) (σ θ) (r θ) β
      (hd_pos θ) (hσ_pos θ)).symm
  · have hnot' : β ∉ Prod.mk θ ⁻¹' s := hmem
    simp [hmem, hnot']

/-- Exact measure equality showing the `N × N` Woodbury-reduced marginal measure equals the
`P × P` dense-precision marginal measure identically on `Θ`. -/
theorem woodbury_matVecDot_marginal_eq_dense {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    μΘ.withDensity (fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (y - c θ)) =
      μΘ.withDensity (fun θ =>
        ENNReal.ofReal (Real.exp
          (woodburyDenseLogQuad X (y - c θ) (d θ) (σ θ)).marginalLogZPosDef)) := by
  congr 1
  funext θ
  unfold DenseGp.pdf
  rw [woodbury_matVecDot_marginalLogZ_eq X (d θ) (σ θ) (y - c θ) (hd_pos θ) (hσ_pos θ)]

/-- Exact total-evidence, `ENNReal.log`-evidence, and pushforward-marginal preservation for
`woodbury_matVecDot_sound`, together with exact equivalence to the `P × P` dense marginal. -/
theorem woodbury_matVecDot_evidence {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hc_meas : Measurable c) (hd_meas : Measurable d) (hσ_meas : Measurable σ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let r : Θ → Fin N → ℝ := fun θ => y - c θ
    let μ := (μΘ.prod (volume : Measure (Fin P → ℝ))).withDensity fun p =>
      DenseGp.pdf (Matrix.diagonal (d p.1)) p.2 *
        DenseGp.pdf (σ p.1 ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r p.1 - X.mulVec p.2)
    let ν_woodbury := μΘ.withDensity fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ)
    let ν_dense := μΘ.withDensity fun θ =>
      ENNReal.ofReal (Real.exp (woodburyDenseLogQuad X (r θ) (d θ) (σ θ)).marginalLogZPosDef)
    ν_woodbury = ν_dense ∧
      ν_woodbury Set.univ = μ Set.univ ∧
      ENNReal.log (ν_woodbury Set.univ) = ENNReal.log (μ Set.univ) ∧
      μ.map Prod.fst = ν_woodbury := by
  intro r μ ν_woodbury ν_dense
  have hr := woodbury_matVecDot_sound μΘ X y c d σ hc_meas hd_meas hσ_meas hd_pos hσ_pos
  have heq := woodbury_matVecDot_marginal_eq_dense μΘ X y c d σ hd_pos hσ_pos
  exact ⟨heq, hr.preserves_univ, soundRewrite_logEvidence_ennreal_eq hr.toSoundRewrite, hr.marginal_eq⟩

end NumenomicsPPL

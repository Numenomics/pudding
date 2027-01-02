import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.AlgRewrite
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.V011IftOtsu`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Real Matrix MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Shared Linear Functional & Hadamard Helpers -/

def dotCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

def hadamard {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun j => u j * v j

/-! ## Part 1A: Implicit Function Theorem (IFT) VJP & Newton–Armijo Descent (`algebra_solver.rs`) -/

def iftBlockCLM {K P : ℕ}
    (J_y : Matrix (Fin K) (Fin K) ℝ) (J_θ : Matrix (Fin K) (Fin P) ℝ) :
    ((Fin K → ℝ) × (Fin P → ℝ)) →L[ℝ] (Fin K → ℝ) :=
  (Matrix.toLin' J_y).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin P → ℝ)) +
    (Matrix.toLin' J_θ).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin P → ℝ))

def iftAdjointSolve {K : ℕ} (J_y : Matrix (Fin K) (Fin K) ℝ) (g_y : Fin K → ℝ) : Fin K → ℝ :=
  (J_yᵀ)⁻¹ *ᵥ g_y

def iftVjp {K P : ℕ}
    (J_y : Matrix (Fin K) (Fin K) ℝ) (J_θ : Matrix (Fin K) (Fin P) ℝ)
    (g_y : Fin K → ℝ) : Fin P → ℝ :=
  -(J_θᵀ *ᵥ iftAdjointSolve J_y g_y)

def residualEnergy {K : ℕ} (F : (Fin K → ℝ) → (Fin K → ℝ)) (y : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (F y ⬝ᵥ F y)

def newtonStep {K : ℕ} (J_y : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ) : Fin K → ℝ :=
  -(J_y⁻¹ *ᵥ r)

theorem ift_forward_tangent_eq_local {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : (fun θ => F (yStar θ, θ)) =ᶠ[𝓝 θ₀] fun _ => (0 : Fin K → ℝ))
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀) :
    J_y * D_yStar + J_θ = 0 := by
  sorry

theorem ift_forward_tangent_eq {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : ∀ θ, F (yStar θ, θ) = 0)
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀) :
    J_y * D_yStar + J_θ = 0 := by
  sorry

theorem ift_jacobian_eq_neg_inv_mul {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : ∀ θ, F (yStar θ, θ) = 0)
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀)
    (hJy : IsUnit J_y.det) :
    D_yStar = -(J_y⁻¹ * J_θ) := by
  sorry

theorem ift_forward_jvp_eq {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : ∀ θ, F (yStar θ, θ) = 0)
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀)
    (hJy : IsUnit J_y.det) (v : Fin P → ℝ) :
    D_yStar *ᵥ v = -(J_y⁻¹ *ᵥ (J_θ *ᵥ v)) ∧ J_y *ᵥ (D_yStar *ᵥ v) = -(J_θ *ᵥ v) := by
  sorry

theorem ift_transpose_inv_eq {K : ℕ} {J_y : Matrix (Fin K) (Fin K) ℝ}
    (hJy : IsUnit J_y.det) :
    (J_yᵀ)⁻¹ = (J_y⁻¹)ᵀ ∧ IsUnit J_yᵀ.det := by
  sorry

theorem ift_vjp_identity_local {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : (fun θ => F (yStar θ, θ)) =ᶠ[𝓝 θ₀] fun _ => (0 : Fin K → ℝ))
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀)
    (hJy : IsUnit J_y.det) (g_y : Fin K → ℝ) :
    D_yStarᵀ *ᵥ g_y = iftVjp J_y J_θ g_y := by
  sorry

theorem ift_vjp_identity {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : ∀ θ, F (yStar θ, θ) = 0)
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀)
    (hJy : IsUnit J_y.det) (g_y : Fin K → ℝ) :
    D_yStarᵀ *ᵥ g_y = iftVjp J_y J_θ g_y := by
  sorry

theorem ift_vjp_of_adjoint_solve {K P : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    {lam g_y : Fin K → ℝ}
    (htan : J_y * D_yStar + J_θ = 0)
    (hadj : J_yᵀ *ᵥ lam = g_y) :
    D_yStarᵀ *ᵥ g_y = -(J_θᵀ *ᵥ lam) := by
  sorry

theorem ift_vjp_adjoint_pairing {K P : ℕ}
    {F : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {θ₀ : Fin P → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hroot : ∀ θ, F (yStar θ, θ) = 0)
    (hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀))
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀)
    (hJy : IsUnit J_y.det) (v : Fin P → ℝ) (g_y : Fin K → ℝ) :
    (D_yStar *ᵥ v) ⬝ᵥ g_y = v ⬝ᵥ iftVjp J_y J_θ g_y := by
  sorry

theorem ift_zero_initial_guess_sensitivity {K P : ℕ}
    {rootMap : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {y₀ : Fin K → ℝ} {θ₀ : Fin P → ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hindep : ∀ y θ, rootMap (y, θ) = yStar θ)
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀) :
    HasFDerivAt rootMap (iftBlockCLM 0 D_yStar) (y₀, θ₀) ∧
      ∀ dy₀ : Fin K → ℝ, iftBlockCLM 0 D_yStar (dy₀, 0) = 0 := by
  sorry

theorem residualEnergy_hasFDerivAt {K : ℕ}
    {F : (Fin K → ℝ) → (Fin K → ℝ)} {y : Fin K → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    (hF : HasFDerivAt F (Matrix.toLin' J_y).toContinuousLinearMap y) :
    HasFDerivAt (residualEnergy F) (dotCLM (J_yᵀ *ᵥ F y)) y := by
  sorry

theorem newton_armijo_directional_deriv {K : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ} (hJy : IsUnit J_y.det) (r : Fin K → ℝ) :
    (J_yᵀ *ᵥ r) ⬝ᵥ newtonStep J_y r = -(r ⬝ᵥ r) := by
  sorry

theorem newton_armijo_strict_descent {K : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ} (hJy : IsUnit J_y.det)
    {r : Fin K → ℝ} (hr : r ≠ 0) :
    (J_yᵀ *ᵥ r) ⬝ᵥ newtonStep J_y r < 0 := by
  sorry

/-! ## Part 1B: BDF1 / BDF2 A-Stability, L-Stability, Dahlquist Order Bounds & Negative Controls -/

def bdfGamma (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

def bdfAlpha (k : ℕ) : ℝ :=
  1 / bdfGamma k

def bdf1Amplification (z : ℂ) : ℂ :=
  1 / (1 - z)

def bdf2CharPoly (z ζ : ℂ) : ℂ :=
  (3 - 2 * z) * ζ ^ 2 - 4 * ζ + 1

def bdf2RootMap (w : ℂ) : ℂ :=
  (3 - 4 * w + w ^ 2) / 2

def bdf1Residual (y y' : ℝ → ℝ) (t h : ℝ) : ℝ :=
  y (t + h) - y t - h * y' (t + h)

def bdf2Residual (y y' : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (3 / 2 : ℝ) * y (t + h) - 2 * y t + (1 / 2 : ℝ) * y (t - h) - h * y' (t + h)

def forwardEulerAmplification (z : ℂ) : ℂ :=
  1 + z

def bdf3CharPoly (z ζ : ℂ) : ℂ :=
  ((11 / 6 : ℂ) - z) * ζ ^ 3 - 3 * ζ ^ 2 + (3 / 2 : ℂ) * ζ - (1 / 3 : ℂ)

def bdf3RootMap (w : ℂ) : ℂ :=
  (11 / 6 : ℂ) - 3 * w + (3 / 2 : ℂ) * w ^ 2 - (1 / 3 : ℂ) * w ^ 3

theorem bdfGamma_values_1_to_5 :
    bdfGamma 1 = 1 ∧
      bdfGamma 2 = 3 / 2 ∧
      bdfGamma 3 = 11 / 6 ∧
      bdfGamma 4 = 25 / 12 ∧
      bdfGamma 5 = 137 / 60 := by
  sorry

theorem bdfAlpha_values_1_to_5 :
    bdfAlpha 1 = 1 ∧
      bdfAlpha 2 = 2 / 3 ∧
      bdfAlpha 3 = 6 / 11 ∧
      bdfAlpha 4 = 12 / 25 ∧
      bdfAlpha 5 = 60 / 137 := by
  sorry

theorem bdf1_denom_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    1 - z ≠ 0 ∧ 1 ≤ ‖1 - z‖ := by
  sorry

theorem bdf1_A_stable {z : ℂ} (hz : z.re ≤ 0) :
    ‖bdf1Amplification z‖ ≤ 1 := by
  sorry

theorem bdf1_strict_damping {z : ℂ} (hz : z.re < 0) :
    ‖bdf1Amplification z‖ < 1 := by
  sorry

theorem bdf1_L_stable :
    (∀ z : ℂ, 1 < ‖z‖ → ‖bdf1Amplification z‖ ≤ 1 / (‖z‖ - 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖bdf1Amplification z‖ < ε := by
  sorry

theorem bdf2_rootMap_re_identity (w : ℂ) :
    (bdf2RootMap w).re = ((1 - ‖w‖ ^ 2) + 2 * (1 - w.re) ^ 2) / 2 := by
  sorry

theorem bdf2_rootMap_re_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (bdf2RootMap w).re := by
  sorry

theorem bdf2_rootMap_re_nonneg_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ (bdf2RootMap w).re := by
  sorry

theorem bdf2_leading_coeff_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    3 - 2 * z ≠ 0 := by
  sorry

theorem bdf2_A_stable {z ζ : ℂ} (hz : z.re ≤ 0) (hroot : bdf2CharPoly z ζ = 0) :
    ‖ζ‖ ≤ 1 := by
  sorry

theorem bdf2_strict_damping {z ζ : ℂ} (hz : z.re < 0) (hroot : bdf2CharPoly z ζ = 0) :
    ‖ζ‖ < 1 := by
  sorry

theorem bdf2_zero_stability_roots (ζ : ℂ) :
    (bdf2CharPoly 0 ζ = 0 ↔ ζ = 1 ∨ ζ = 1 / 3) ∧ ‖(1 / 3 : ℂ)‖ < 1 := by
  sorry

theorem bdf2_L_stable_root_bound :
    (∀ z ζ : ℂ, 5 < ‖3 - 2 * z‖ → bdf2CharPoly z ζ = 0 →
        ‖ζ‖ ^ 2 ≤ 5 / ‖3 - 2 * z‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ z ζ : ℂ, R ≤ ‖z‖ → bdf2CharPoly z ζ = 0 → ‖ζ‖ < ε := by
  sorry

theorem bdf1_order1_consistency_and_error (c₀ c₁ t h : ℝ) :
    bdf1Residual (fun s => c₀ + c₁ * s) (fun _ => c₁) t h = 0 ∧
      bdf1Residual (fun s => s ^ 2 / 2) (fun s => s) t h = -(1 / 2 : ℝ) * h ^ 2 := by
  sorry

theorem bdf2_order2_consistency_and_error (c₀ c₁ c₂ t h : ℝ) :
    bdf2Residual (fun s => c₀ + c₁ * s + c₂ * s ^ 2) (fun s => c₁ + 2 * c₂ * s) t h = 0 ∧
      bdf2Residual (fun s => s ^ 3 / 6) (fun s => s ^ 2 / 2) t h = -(1 / 3 : ℝ) * h ^ 3 ∧
      bdfAlpha 2 * bdf2Residual (fun s => s ^ 3 / 6) (fun s => s ^ 2 / 2) t h =
        -(2 / 9 : ℝ) * h ^ 3 := by
  sorry

theorem forwardEuler_not_A_stable :
    ((-3 : ℂ).re < 0) ∧ 1 < ‖forwardEulerAmplification (-3 : ℂ)‖ := by
  sorry

theorem bdf3_not_A_stable :
    ∃ z ζ : ℂ, z.re < 0 ∧ bdf3CharPoly z ζ = 0 ∧ 1 < ‖ζ‖ := by
  sorry

/-! ## Part 2: Exact 1D Otsu Variance Decomposition, Affine Invariance & Witnesses (`fisher_damping.rs`) -/

def otsuLeftIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

def otsuRightIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ¬ (i.val < k)

def otsuMean {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, z i) / (n : ℝ)

def otsuTotalVar {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (z i - otsuMean z) ^ 2) / (n : ℝ)

def otsuWeight0 (n k : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

def otsuWeight1 (n k : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) / (n : ℝ)

def otsuMean0 {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ otsuLeftIdx n k, z i) / (k : ℝ)

def otsuMean1 {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ otsuRightIdx n k, z i) / ((n - k : ℕ) : ℝ)

def otsuBetweenVar {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  otsuWeight0 n k * otsuWeight1 n k * (otsuMean0 z k - otsuMean1 z k) ^ 2

def otsuWithinVar {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  ((∑ i ∈ otsuLeftIdx n k, (z i - otsuMean0 z k) ^ 2) +
    (∑ i ∈ otsuRightIdx n k, (z i - otsuMean1 z k) ^ 2)) / (n : ℝ)

def otsuEtaSq {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  otsuBetweenVar z k / otsuTotalVar z

def otsuCoordGap {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (z j - z i) / Real.sqrt (otsuTotalVar z)

def otsuValleyGap {n : ℕ} (z : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) : ℝ :=
  otsuCoordGap z ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.zero_lt_one) hkn⟩ ⟨k, hkn⟩

def otsuUnimodal20 : Fin 20 → ℝ :=
  fun i => (i.val : ℝ)

def otsuBimodal20 : Fin 20 → ℝ :=
  fun i =>
    if i.val < 10 then
      -10 + ((i.val : ℝ) - 9 / 2) / 5
    else
      10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5

theorem otsuWeight_sum_one {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    otsuWeight0 n k + otsuWeight1 n k = 1 := by
  sorry

theorem otsuMean_eq_weighted_sum {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuMean z = otsuWeight0 n k * otsuMean0 z k + otsuWeight1 n k * otsuMean1 z k := by
  sorry

theorem otsu_variance_decomposition {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar z k + otsuWithinVar z k = otsuTotalVar z := by
  sorry

theorem otsu_variances_nonneg {n k : ℕ} (z : Fin n → ℝ) :
    0 ≤ otsuTotalVar z ∧ 0 ≤ otsuBetweenVar z k ∧ 0 ≤ otsuWithinVar z k := by
  sorry

theorem otsuBetweenVar_le_totalVar {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar z k ≤ otsuTotalVar z := by
  sorry

theorem otsuEtaSq_bounds {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    0 ≤ otsuEtaSq z k ∧ otsuEtaSq z k ≤ 1 := by
  sorry

theorem otsuEtaSq_eq_one_iff {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hT : 0 < otsuTotalVar z) :
    otsuEtaSq z k = 1 ↔
      (∀ i : Fin n, i.val < k → z i = otsuMean0 z k) ∧
        (∀ i : Fin n, k ≤ i.val → z i = otsuMean1 z k) := by
  sorry

theorem otsuMean_affine {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (a b : ℝ) :
    otsuMean (fun i => a * z i + b) = a * otsuMean z + b := by
  sorry

theorem otsuTotalVar_affine {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (a b : ℝ) :
    otsuTotalVar (fun i => a * z i + b) = a ^ 2 * otsuTotalVar z := by
  sorry

theorem otsuBetweenVar_affine {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) (a b : ℝ) :
    otsuBetweenVar (fun i => a * z i + b) k = a ^ 2 * otsuBetweenVar z k := by
  sorry

theorem otsuWithinVar_affine {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) (a b : ℝ) :
    otsuWithinVar (fun i => a * z i + b) k = a ^ 2 * otsuWithinVar z k := by
  sorry

theorem otsuEtaSq_affine_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    otsuEtaSq (fun i => a * z i + b) k = otsuEtaSq z k := by
  sorry

theorem otsuEtaSq_sign_flip_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuEtaSq (fun i => -z i) k = otsuEtaSq z k := by
  sorry

theorem otsuValleyGap_pos_affine_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    otsuValleyGap (fun i => a * z i + b) k hk1 hkn = otsuValleyGap z k hk1 hkn := by
  sorry

theorem otsu_equispaced_totalVar {n : ℕ} (hn : 2 ≤ n) :
    otsuTotalVar (fun i : Fin n => (i.val : ℝ)) = ((n : ℝ) ^ 2 - 1) / 12 := by
  sorry

theorem otsu_equispaced_betweenVar {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar (fun i : Fin n => (i.val : ℝ)) k =
      (k : ℝ) * ((n - k : ℕ) : ℝ) / 4 := by
  sorry

theorem otsu_equispaced_etaSq_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuEtaSq (fun i : Fin n => (i.val : ℝ)) k ≤
      3 * (n : ℝ) ^ 2 / (4 * ((n : ℝ) ^ 2 - 1)) := by
  sorry

theorem otsu_equispaced_n20_below_thresholds {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 20) :
    otsuEtaSq otsuUnimodal20 k < 85 / 100 ∧
      otsuValleyGap otsuUnimodal20 k hk1 hkn < 80 / 100 := by
  sorry

theorem otsu_bimodal_n20_above_thresholds :
    95 / 100 < otsuEtaSq otsuBimodal20 10 ∧
      15 / 10 < otsuValleyGap otsuBimodal20 10 (by omega) (by omega) := by
  sorry

/-! ## Part 3: Exact Equivalence of `HoistedMultiGroup` Packed `Rank1Batch` SYRK/GEMM (`multigroup.rs`) -/

def rank1NaiveEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin R, w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2

def rank1ScaledDesign {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) : Matrix (Fin R) (Fin D) ℝ :=
  Matrix.of fun i j => Real.sqrt (w i * p i) * a i j

def rank1ScaledRhs {R : ℕ} (w p r₀ : Fin R → ℝ) : Fin R → ℝ :=
  fun i => Real.sqrt (w i * p i) * r₀ i

def rank1BatchGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (rank1ScaledDesign a w p)ᵀ * rank1ScaledDesign a w p

def rank1BatchLin {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) : Fin D → ℝ :=
  (rank1ScaledDesign a w p)ᵀ *ᵥ rank1ScaledRhs w p r₀

def rank1BatchConst {R : ℕ} (w p r₀ : Fin R → ℝ) : ℝ :=
  rank1ScaledRhs w p r₀ ⬝ᵥ rank1ScaledRhs w p r₀

def rank1BatchEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : ℝ :=
  hadamard s x ⬝ᵥ (rank1BatchGram a w p *ᵥ hadamard s x) -
    2 * (rank1BatchLin a w p r₀ ⬝ᵥ hadamard s x) +
    rank1BatchConst w p r₀

def rank1EffGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) (s : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal s * rank1BatchGram a w p * Matrix.diagonal s

def rank1NaiveLogDensity {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s : Fin D → ℝ) (c : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * rank1NaiveEnergy a w p r₀ s x + c

def rank1BatchLogDensity {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s : Fin D → ℝ) (c : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * rank1BatchEnergy a w p r₀ s x + c

def rank1NaiveGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : Fin D → ℝ :=
  (2 : ℝ) • ∑ i : Fin R, (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i)) • hadamard s (a i)

def rank1BatchGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : Fin D → ℝ :=
  (2 : ℝ) • hadamard s (rank1BatchGram a w p *ᵥ hadamard s x - rank1BatchLin a w p r₀)

def expAffineEta {R Q : ℕ}
    (c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : Fin R → ℝ :=
  fun i => c₀ i + (W *ᵥ z) i

def expAffinePrec {R Q : ℕ}
    (c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : Fin R → ℝ :=
  fun i => 1 / (Real.exp (expAffineEta c₀ W z i)) ^ 2

def expAffineLogNorm {R Q : ℕ}
    (rank c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : ℝ :=
  ∑ i : Fin R, -(rank i * expAffineEta c₀ W z i)

theorem rank1BatchGram_eq_sum_outer {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchGram a w p = ∑ i : Fin R, (w i * p i) • Matrix.vecMulVec (a i) (a i) := by
  sorry

theorem rank1BatchGram_isSymm {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) :
    (rank1BatchGram a w p).IsSymm := by
  sorry

theorem rank1BatchGram_posSemidef {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) :
    (rank1BatchGram a w p).PosSemidef := by
  sorry

theorem rank1EffGram_posSemidef {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) (s : Fin D → ℝ) :
    (rank1EffGram a w p s).PosSemidef := by
  sorry

theorem rank1BatchLin_eq_sum {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchLin a w p r₀ = ∑ i : Fin R, (w i * p i * r₀ i) • a i := by
  sorry

theorem rank1BatchConst_eq_sum {R : ℕ}
    (w p r₀ : Fin R → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchConst w p r₀ = ∑ i : Fin R, w i * p i * (r₀ i) ^ 2 := by
  sorry

theorem rank1NaiveEnergy_eq_batchEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveEnergy a w p r₀ s x = rank1BatchEnergy a w p r₀ s x := by
  sorry

theorem rank1NaiveEnergy_eq_effGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveEnergy a w p r₀ s x =
      x ⬝ᵥ (rank1EffGram a w p s *ᵥ x) -
        2 * (hadamard s (rank1BatchLin a w p r₀) ⬝ᵥ x) +
        rank1BatchConst w p r₀ := by
  sorry

theorem rank1NaiveGrad_eq_batchGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveGrad a w p r₀ s x = rank1BatchGrad a w p r₀ s x := by
  sorry

theorem rank1NaiveEnergy_hasFDerivAt {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) :
    HasFDerivAt (rank1NaiveEnergy a w p r₀ s) (dotCLM (rank1NaiveGrad a w p r₀ s x)) x := by
  sorry

theorem rank1BatchEnergy_hasFDerivAt {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    HasFDerivAt (rank1BatchEnergy a w p r₀ s) (dotCLM (rank1BatchGrad a w p r₀ s x)) x := by
  sorry

theorem expAffine_weight_prec_sq {R Q : ℕ}
    (w c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ)
    (i : Fin R) (hwi : 0 ≤ w i) :
    w i * expAffinePrec c₀ W z i =
      (Real.sqrt (w i) * Real.exp (-(expAffineEta c₀ W z i))) ^ 2 := by
  sorry

theorem expAffineLogNorm_eq_gemv_t {R Q : ℕ}
    (rank c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) :
    expAffineLogNorm rank c₀ W z = -(rank ⬝ᵥ c₀) - (Wᵀ *ᵥ rank) ⬝ᵥ z := by
  sorry

theorem expAffine_chain_rule_gemv_t {R Q : ℕ}
    {L : (Fin R → ℝ) → ℝ} {c₀ : Fin R → ℝ} {W : Matrix (Fin R) (Fin Q) ℝ}
    {z : Fin Q → ℝ} {g_η : Fin R → ℝ}
    (hL : HasFDerivAt L (dotCLM g_η) (expAffineEta c₀ W z)) :
    HasFDerivAt (fun u => L (expAffineEta c₀ W u)) (dotCLM (Wᵀ *ᵥ g_η)) z := by
  sorry

theorem expAffine_totalLogDensity_hasFDerivAt {R D Q : ℕ}
    (a : Fin R → Fin D → ℝ) (w r₀ rank c₀ : Fin R → ℝ)
    (W : Matrix (Fin R) (Fin Q) ℝ) (s x : Fin D → ℝ) (z : Fin Q → ℝ) :
    HasFDerivAt
      (fun u =>
        -(1 / 2 : ℝ) * rank1NaiveEnergy a w (expAffinePrec c₀ W u) r₀ s x +
          expAffineLogNorm rank c₀ W u)
      (dotCLM (Wᵀ *ᵥ fun i =>
        w i * expAffinePrec c₀ W z i * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2 - rank i))
      z := by
  sorry

theorem rank1Batch_soundRewrite {R D : ℕ}
    (base : Measure (Fin D → ℝ))
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s : Fin D → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    expTiltMeasure base (rank1NaiveLogDensity a w p r₀ s c) =
        expTiltMeasure base (rank1BatchLogDensity a w p r₀ s c) ∧
      SoundRewrite
        (expTiltMeasure base (rank1NaiveLogDensity a w p r₀ s c))
        (expTiltMeasure base (rank1BatchLogDensity a w p r₀ s c))
        Kernel.id := by
  sorry

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

theorem witness_ift_vjp_sqrt (g_y : Fin 1 → ℝ) :
    let F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ => (p.1 0) ^ 2 - p.2 0
    let yStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun θ _ => Real.sqrt (max 0 (θ 0))
    let θ₀ : Fin 1 → ℝ := ![4]
    let J_y : Matrix (Fin 1) (Fin 1) ℝ := !![4]
    let J_θ : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
    let D_yStar : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 4]
    HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀) ∧
      HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀ ∧
      IsUnit J_y.det ∧
      J_y * D_yStar + J_θ = 0 ∧
      D_yStarᵀ *ᵥ g_y = iftVjp J_y J_θ g_y ∧
      iftVjp J_y J_θ g_y 0 = g_y 0 / 4 ∧
      (J_yᵀ *ᵥ (![5] : Fin 1 → ℝ)) ⬝ᵥ newtonStep J_y ![5] = -25 ∧
      (J_yᵀ *ᵥ (![5] : Fin 1 → ℝ)) ⬝ᵥ newtonStep J_y ![5] < 0 := by
  sorry

theorem witness_bdf2_vs_bdf3_stability :
    ‖bdf1Amplification (-10 : ℂ)‖ = 1 / 11 ∧
      (∀ ζ : ℂ, bdf2CharPoly (-10 : ℂ) ζ = 0 → ‖ζ‖ < 1) ∧
      (∃ z ζ : ℂ, z.re < 0 ∧ bdf3CharPoly z ζ = 0 ∧ 1 < ‖ζ‖) := by
  sorry

theorem witness_otsu_unimodal_vs_bimodal :
    (∀ k : ℕ, (hk1 : 1 ≤ k) → (hkn : k < 20) →
        otsuEtaSq otsuUnimodal20 k < 85 / 100 ∧
          otsuValleyGap otsuUnimodal20 k hk1 hkn < 80 / 100) ∧
      (85 / 100 < otsuEtaSq otsuBimodal20 10 ∧
        80 / 100 < otsuValleyGap otsuBimodal20 10 (by omega) (by omega)) ∧
      otsuEtaSq (fun i => 3 * otsuBimodal20 i + 7) 10 = otsuEtaSq otsuBimodal20 10 := by
  sorry

theorem witness_rank1_batch_syrk (base : Measure (Fin 2 → ℝ)) :
    let a : Fin 2 → Fin 2 → ℝ := ![ ![1, 2], ![-1, 3] ]
    let w : Fin 2 → ℝ := ![2, 3]
    let p : Fin 2 → ℝ := ![4, 1]
    let r₀ : Fin 2 → ℝ := ![1, -2]
    let s : Fin 2 → ℝ := ![2, 1 / 2]
    let x : Fin 2 → ℝ := ![1, 4]
    (rank1BatchGram a w p).PosSemidef ∧
      rank1BatchGram a w p = !![11, 7; 7, 59] ∧
      rank1NaiveEnergy a w p r₀ s x = rank1BatchEnergy a w p r₀ s x ∧
      rank1NaiveEnergy a w p r₀ s x = 308 ∧
      rank1NaiveGrad a w p r₀ s x = rank1BatchGrad a w p r₀ s x ∧
      SoundRewrite
        (expTiltMeasure base (rank1NaiveLogDensity a w p r₀ s 0))
        (expTiltMeasure base (rank1BatchLogDensity a w p r₀ s 0))
        Kernel.id := by
  sorry

end NumenomicsPPL

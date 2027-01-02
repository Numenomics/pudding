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
# `NumenomicsPPL.V011IftOtsu` — IFT VJP, BDF1/BDF2 A-Stability, Exact 1D Otsu & `Rank1Batch` SYRK/GEMM

Formalizes exact algebraic, differential, complex-analytic, and measure-theoretic soundness for
four promoted `v0.11.x` numerical and compiler components:

## Part 1 — Implicit Function Theorem (IFT) VJP (`algebra_solver.rs`, `numenomics#431`) & BDF1/BDF2 A-Stability (`ode_bdf.rs`, `numenomics#431`)
* **Implicit Function Theorem forward tangent, reverse-mode VJP, zero initial-guess sensitivity,
  and Newton–Armijo descent:**
  - `ift_forward_tangent_eq`, `ift_jacobian_eq_neg_inv_mul`, `ift_forward_jvp_eq`,
    `ift_transpose_inv_eq`, `ift_vjp_identity`, `ift_vjp_of_adjoint_solve`,
    `ift_vjp_adjoint_pairing`, `ift_zero_initial_guess_sensitivity`.
  - `residualEnergy_hasFDerivAt`, `newton_armijo_directional_deriv`,
    `newton_armijo_strict_descent`.
* **BDF harmonic coefficients, BDF1/BDF2 A-stability & L-stability, Dahlquist order/consistency
  bounds, and negative controls:**
  - Exact harmonic coefficients `bdfGamma` and `bdfAlpha` for `k = 1..5`.
  - BDF1 A-stability (`‖1 / (1 - z)‖ ≤ 1` for `z.re ≤ 0`), strict damping (`< 1` for `z.re < 0`),
    explicit decay bound, and L-stability (`→ 0` as `‖z‖ → ∞`).
  - BDF2 exact algebraic real-part positivity identity
    `Re((3 - 4 w + w²) / 2) = ((1 - ‖w‖²) + 2 (1 - Re w)²) / 2`, yielding strict A-stability,
    strict left-half-plane damping, zero-stability root condition (`ζ ∈ {1, 1/3}`), and
    L-stability at infinity.
  - Exact order-1 (BDF1) and order-2 (BDF2) polynomial consistency and leading Taylor truncation
    error constants (`-h²/2` and `-h³/3`, normalized `-2 h³/9`).
  - Explicit non-A-stability negative controls for Forward Euler (`z = -3`) and BDF3
    (`w = 1/2 + (17/20) i`, `Re z = -67/1200 < 0`, `‖ζ‖ > 1`).

## Part 2 — Exact 1D Otsu Variance Decomposition, Affine Invariance & Separation Witnesses (`fisher_damping.rs`, `numenomics#455`)
* Exact Law of Total Variance (`otsu_variance_decomposition`: `σ_B²(k) + σ_W²(k) = σ_T²`),
  nonnegativity, `[0, 1]` bounds on `η²(k)`, and exact `η²(k) = 1` two-point characterization.
* Exact affine scaling of total/between/within variances, exact affine and sign-flip invariance of
  `η²(k)` (`a ≠ 0`), and exact positive-affine invariance of the standardized valley gap `Δ_gap(k)`
  (`a > 0`).
* General closed-form formulas for equispaced grids of any size `n ≥ 2`
  (`σ_T² = (n² - 1)/12`, `σ_B²(k) = k(n - k)/4`, `η²(k) ≤ 3 n² / (4 (n² - 1))`) and exact
  `n = 20` separation witnesses matching `#455` thresholds (`η² = 0.85`, `Δ_gap = 0.80`):
  unimodal equispaced ridge (`η² < 0.85` and `Δ_gap < 0.80` for every split) vs separated bimodal
  mixture (`η² > 0.95 > 0.85` and `Δ_gap > 1.5 > 0.80` at `k = 10`).

## Part 3 — Exact Equivalence of `HoistedMultiGroup` Packed `Rank1Batch` SYRK/GEMM Accumulation (`multigroup.rs`, `numenomics#458`)
* Exact precision Gram equality `P_batch = ∑ i, (w i * p i) • vecMulVec (a i) (a i)`, symmetry,
  unconditional `PosSemidef` of `P_batch` and coordinate-scaled congruence `P_eff = diag(s) P_batch diag(s)`.
* Exact linear RHS, constant, quadratic energy, coordinate-scaled congruence energy, and genuine
  Fréchet gradient (`HasFDerivAt`) equivalences between naive per-row accumulation and packed
  `Rank1Batch` SYRK/GEMM evaluation.
* `BatchPrec::ExpAffine` identity `w_i / σ_i² = (√w_i * exp(-η_i))²`, log-normalizer `gemv_t`
  identity, general `gemv_t` chain-rule pullback, exact full `ExpAffine` `z`-gradient, and
  measure-level `SoundRewrite` equivalence.

## Part 4 — Concrete Non-Vacuity Witnesses
* `witness_ift_vjp_sqrt` (`K = 1, P = 1`, `F(y, θ) = y² - θ` at `θ = 4, y* = 2`),
* `witness_bdf2_vs_bdf3_stability` (BDF2 at `z = -10` vs BDF3 at `w = 1/2 + (17/20) i`),
* `witness_otsu_unimodal_vs_bimodal` (`n = 20` equispaced ridge vs bimodal mixture),
* `witness_rank1_batch_syrk` (`R = 2, D = 2` SYRK/GEMM energy, gradient, and `SoundRewrite`).
-/

noncomputable section

open Real Matrix MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Shared Linear Functional & Hadamard Helpers -/

/-- Continuous linear functional `v ↦ g ⬝ᵥ v` on `Fin d → ℝ`. -/
def dotCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

/-- Coordinatewise Hadamard product `(u ⊙ v)_j = u_j * v_j` on `Fin d → ℝ`. -/
def hadamard {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun j => u j * v j

private lemma dotCLM_apply {d : ℕ} (g v : Fin d → ℝ) :
    dotCLM g v = g ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

private lemma dotCLM_comp_toLin {K P : ℕ} (g : Fin K → ℝ) (A : Matrix (Fin K) (Fin P) ℝ) :
    (dotCLM g).comp (Matrix.toLin' A).toContinuousLinearMap = dotCLM (Aᵀ *ᵥ g) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, dotCLM_apply]
  change g ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ g) ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_self_nonneg' {d : ℕ} (r : Fin d → ℝ) : 0 ≤ r ⬝ᵥ r := by
  unfold dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {r : Fin d → ℝ} (hr : r ≠ 0) :
    0 < r ⬝ᵥ r := by
  have hne : ∃ i : Fin d, r i ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  unfold dotProduct
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (r i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-! ## Part 1A: Implicit Function Theorem (IFT) VJP & Newton–Armijo Descent (`algebra_solver.rs`) -/

/-- Block Jacobian continuous linear map `(dy, dθ) ↦ J_y *ᵥ dy + J_θ *ᵥ dθ`. -/
def iftBlockCLM {K P : ℕ}
    (J_y : Matrix (Fin K) (Fin K) ℝ) (J_θ : Matrix (Fin K) (Fin P) ℝ) :
    ((Fin K → ℝ) × (Fin P → ℝ)) →L[ℝ] (Fin K → ℝ) :=
  (Matrix.toLin' J_y).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin P → ℝ)) +
    (Matrix.toLin' J_θ).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin P → ℝ))

/-- Adjoint linear-system solution `λ = (J_yᵀ)⁻¹ *ᵥ g_y`. -/
def iftAdjointSolve {K : ℕ} (J_y : Matrix (Fin K) (Fin K) ℝ) (g_y : Fin K → ℝ) : Fin K → ℝ :=
  (J_yᵀ)⁻¹ *ᵥ g_y

/-- Implicit Function Theorem reverse-mode VJP `-(J_θᵀ *ᵥ ((J_yᵀ)⁻¹ *ᵥ g_y))`. -/
def iftVjp {K P : ℕ}
    (J_y : Matrix (Fin K) (Fin K) ℝ) (J_θ : Matrix (Fin K) (Fin P) ℝ)
    (g_y : Fin K → ℝ) : Fin P → ℝ :=
  -(J_θᵀ *ᵥ iftAdjointSolve J_y g_y)

/-- Half squared residual merit function `φ(y) = (1/2) ‖F(y)‖²` for Newton–Armijo line search. -/
def residualEnergy {K : ℕ} (F : (Fin K → ℝ) → (Fin K → ℝ)) (y : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (F y ⬝ᵥ F y)

/-- Full Newton step `d = -(J_y⁻¹ *ᵥ r)`. -/
def newtonStep {K : ℕ} (J_y : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ) : Fin K → ℝ :=
  -(J_y⁻¹ *ᵥ r)

/-- Local Forward Implicit Function Theorem matrix equation: differentiating
`F(y*(θ), θ) = 0` (holding in a neighborhood of `θ₀`) yields `J_y * D_yStar + J_θ = 0`. -/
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
  have hpair :
      HasFDerivAt (fun θ => (yStar θ, θ))
        ((Matrix.toLin' D_yStar).toContinuousLinearMap.prod
          (ContinuousLinearMap.id ℝ (Fin P → ℝ))) θ₀ :=
    hy.prodMk (hasFDerivAt_id θ₀)
  have hcomp :
      HasFDerivAt (fun θ => F (yStar θ, θ))
        ((iftBlockCLM J_y J_θ).comp
          ((Matrix.toLin' D_yStar).toContinuousLinearMap.prod
            (ContinuousLinearMap.id ℝ (Fin P → ℝ)))) θ₀ :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := fun θ => (yStar θ, θ)) θ₀ hF hpair
  have hzero : HasFDerivAt (fun θ => F (yStar θ, θ)) 0 θ₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Fin K → ℝ) θ₀).congr_of_eventuallyEq hroot
  have huniq := hcomp.unique hzero
  ext i j
  have hv := congrFun (ContinuousLinearMap.ext_iff.mp huniq (Pi.single j (1 : ℝ))) i
  simp only [iftBlockCLM] at hv
  change (J_y *ᵥ (D_yStar *ᵥ Pi.single j 1) + J_θ *ᵥ Pi.single j 1) i = 0 at hv
  rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_single] at hv
  simpa using hv

/-- Forward Implicit Function Theorem matrix equation: differentiating `F(y*(θ), θ) = 0` at `θ₀`
yields `J_y * D_yStar + J_θ = 0`. -/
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
    J_y * D_yStar + J_θ = 0 :=
  ift_forward_tangent_eq_local (Filter.Eventually.of_forall hroot) hF hy

/-- Forward IFT Jacobian solution: when `J_y` is invertible (`IsUnit J_y.det`),
`D_yStar = -(J_y⁻¹ * J_θ)`. -/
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
  have heq := ift_forward_tangent_eq hroot hF hy
  have h1 : J_y * D_yStar = -J_θ := eq_neg_of_add_eq_zero_left heq
  calc
    D_yStar = 1 * D_yStar := (Matrix.one_mul D_yStar).symm
    _ = (J_y⁻¹ * J_y) * D_yStar := by rw [Matrix.nonsing_inv_mul J_y hJy]
    _ = J_y⁻¹ * (J_y * D_yStar) := Matrix.mul_assoc _ _ _
    _ = J_y⁻¹ * (-J_θ) := by rw [h1]
    _ = -(J_y⁻¹ * J_θ) := Matrix.mul_neg _ _

/-- Forward-mode JVP identity: `D_yStar *ᵥ v = -(J_y⁻¹ *ᵥ (J_θ *ᵥ v))` and
`J_y *ᵥ (D_yStar *ᵥ v) = -(J_θ *ᵥ v)`. -/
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
  have hD := ift_jacobian_eq_neg_inv_mul hroot hF hy hJy
  have h1 : D_yStar *ᵥ v = -(J_y⁻¹ *ᵥ (J_θ *ᵥ v)) := by
    rw [hD, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have h2 : J_y *ᵥ (D_yStar *ᵥ v) = -(J_θ *ᵥ v) := by
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J_y hJy,
      Matrix.one_mulVec]
  exact ⟨h1, h2⟩

/-- Transpose and nonsingular inverse commute: `(J_yᵀ)⁻¹ = (J_y⁻¹)ᵀ` whenever `IsUnit J_y.det`. -/
theorem ift_transpose_inv_eq {K : ℕ} {J_y : Matrix (Fin K) (Fin K) ℝ}
    (hJy : IsUnit J_y.det) :
    (J_yᵀ)⁻¹ = (J_y⁻¹)ᵀ ∧ IsUnit J_yᵀ.det := by
  have hdetT : IsUnit J_yᵀ.det := by simpa [Matrix.det_transpose] using hJy
  have hmul : J_yᵀ * (J_y⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J_y hJy, Matrix.transpose_one]
  have hinv : (J_yᵀ)⁻¹ = (J_y⁻¹)ᵀ := by
    calc
      (J_yᵀ)⁻¹ = (J_yᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (J_yᵀ)⁻¹ * (J_yᵀ * (J_y⁻¹)ᵀ) := by rw [hmul]
      _ = ((J_yᵀ)⁻¹ * J_yᵀ) * (J_y⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (J_y⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul J_yᵀ hdetT]
      _ = (J_y⁻¹)ᵀ := Matrix.one_mul _
  exact ⟨hinv, hdetT⟩

/-- Local reverse-mode IFT VJP identity (`algebra_solver.rs:16`): when `F(y*(θ), θ) = 0` holds
in a neighborhood of `θ₀`, `D_yStarᵀ *ᵥ g_y = -(J_θᵀ *ᵥ ((J_yᵀ)⁻¹ *ᵥ g_y))`. -/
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
  have heq := ift_forward_tangent_eq_local hroot hF hy
  have h1 : J_y * D_yStar = -J_θ := eq_neg_of_add_eq_zero_left heq
  have hD : D_yStar = -(J_y⁻¹ * J_θ) := by
    calc
      D_yStar = 1 * D_yStar := (Matrix.one_mul D_yStar).symm
      _ = (J_y⁻¹ * J_y) * D_yStar := by rw [Matrix.nonsing_inv_mul J_y hJy]
      _ = J_y⁻¹ * (J_y * D_yStar) := Matrix.mul_assoc _ _ _
      _ = J_y⁻¹ * (-J_θ) := by rw [h1]
      _ = -(J_y⁻¹ * J_θ) := Matrix.mul_neg _ _
  have hT := (ift_transpose_inv_eq hJy).1
  unfold iftVjp iftAdjointSolve
  rw [hD, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec, hT]

/-- Reverse-mode IFT VJP identity (`algebra_solver.rs:16`): for every cotangent `g_y : Fin K → ℝ`,
`D_yStarᵀ *ᵥ g_y = -(J_θᵀ *ᵥ ((J_yᵀ)⁻¹ *ᵥ g_y))`. -/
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
    D_yStarᵀ *ᵥ g_y = iftVjp J_y J_θ g_y :=
  ift_vjp_identity_local (Filter.Eventually.of_forall hroot) hF hy hJy g_y

/-- Linear-solve form of the IFT VJP: whenever `J_y * D_yStar + J_θ = 0` and the adjoint linear
system `J_yᵀ *ᵥ lam = g_y` holds, `D_yStarᵀ *ᵥ g_y = -(J_θᵀ *ᵥ lam)`. -/
theorem ift_vjp_of_adjoint_solve {K P : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    {J_θ : Matrix (Fin K) (Fin P) ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    {lam g_y : Fin K → ℝ}
    (htan : J_y * D_yStar + J_θ = 0)
    (hadj : J_yᵀ *ᵥ lam = g_y) :
    D_yStarᵀ *ᵥ g_y = -(J_θᵀ *ᵥ lam) := by
  have h1 : J_y * D_yStar = -J_θ := eq_neg_of_add_eq_zero_left htan
  calc
    D_yStarᵀ *ᵥ g_y = D_yStarᵀ *ᵥ (J_yᵀ *ᵥ lam) := by rw [hadj]
    _ = (D_yStarᵀ * J_yᵀ) *ᵥ lam := Matrix.mulVec_mulVec _ _ _
    _ = (J_y * D_yStar)ᵀ *ᵥ lam := by rw [← Matrix.transpose_mul]
    _ = (-J_θ)ᵀ *ᵥ lam := by rw [h1]
    _ = -(J_θᵀ *ᵥ lam) := by rw [Matrix.transpose_neg, Matrix.neg_mulVec]

/-- Exact JVP–VJP duality pairing: `(D_yStar *ᵥ v) ⬝ᵥ g_y = v ⬝ᵥ iftVjp J_y J_θ g_y`. -/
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
  rw [← ift_vjp_identity hroot hF hy hJy g_y, dotProduct_comm (D_yStar *ᵥ v) g_y,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Zero initial-guess sensitivity: if a root solver map `(y₀, θ) ↦ rootMap (y₀, θ)` agrees with
`yStar θ` (independent of `y₀`), its Fréchet derivative with respect to `(y₀, θ)` is
`iftBlockCLM 0 D_yStar`, whose `y₀`-directional derivative vanishes identically. -/
theorem ift_zero_initial_guess_sensitivity {K P : ℕ}
    {rootMap : (Fin K → ℝ) × (Fin P → ℝ) → (Fin K → ℝ)}
    {yStar : (Fin P → ℝ) → (Fin K → ℝ)}
    {y₀ : Fin K → ℝ} {θ₀ : Fin P → ℝ}
    {D_yStar : Matrix (Fin K) (Fin P) ℝ}
    (hindep : ∀ y θ, rootMap (y, θ) = yStar θ)
    (hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀) :
    HasFDerivAt rootMap (iftBlockCLM 0 D_yStar) (y₀, θ₀) ∧
      ∀ dy₀ : Fin K → ℝ, iftBlockCLM 0 D_yStar (dy₀, 0) = 0 := by
  have hfun : rootMap = fun p : (Fin K → ℝ) × (Fin P → ℝ) => yStar p.2 :=
    funext fun ⟨y, θ⟩ => hindep y θ
  have hcomp :
      HasFDerivAt rootMap
        ((Matrix.toLin' D_yStar).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin P → ℝ))) (y₀, θ₀) := by
    rw [hfun]
    exact hy.comp (y₀, θ₀) hasFDerivAt_snd
  have hclm :
      iftBlockCLM (0 : Matrix (Fin K) (Fin K) ℝ) D_yStar =
        (Matrix.toLin' D_yStar).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin P → ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    ext i
    simp [iftBlockCLM]
  refine ⟨hclm ▸ hcomp, fun dy₀ => ?_⟩
  ext i
  simp [iftBlockCLM]

/-- Exact Fréchet derivative of the residual merit function `φ(y) = (1/2) ‖F(y)‖²`:
`∇φ(y) = J_yᵀ *ᵥ F(y)`. -/
theorem residualEnergy_hasFDerivAt {K : ℕ}
    {F : (Fin K → ℝ) → (Fin K → ℝ)} {y : Fin K → ℝ}
    {J_y : Matrix (Fin K) (Fin K) ℝ}
    (hF : HasFDerivAt F (Matrix.toLin' J_y).toContinuousLinearMap y) :
    HasFDerivAt (residualEnergy F) (dotCLM (J_yᵀ *ᵥ F y)) y := by
  have hcoord : ∀ i : Fin K,
      HasFDerivAt (fun x => F x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
          (Matrix.toLin' J_y).toContinuousLinearMap) y := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).hasFDerivAt.comp y hF
  have hsq : ∀ i : Fin K,
      HasFDerivAt (fun x => (F x i) * (F x i))
        (F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
            (Matrix.toLin' J_y).toContinuousLinearMap) +
          F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
            (Matrix.toLin' J_y).toContinuousLinearMap)) y := fun i =>
    (hcoord i).mul (hcoord i)
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K)))
    (fun i _ => hsq i)
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have hlin :
      (1 / 2 : ℝ) •
          (∑ i : Fin K,
            (F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
                (Matrix.toLin' J_y).toContinuousLinearMap) +
              F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
                (Matrix.toLin' J_y).toContinuousLinearMap))) =
        dotCLM (J_yᵀ *ᵥ F y) := by
    ext v
    rw [dotCLM_apply]
    have hmul : ∑ i : Fin K, (F y i * (J_y *ᵥ v) i + F y i * (J_y *ᵥ v) i) =
        2 * (F y ⬝ᵥ (J_y *ᵥ v)) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hlhs :
        ((1 / 2 : ℝ) •
            (∑ i : Fin K,
              (F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
                  (Matrix.toLin' J_y).toContinuousLinearMap) +
                F y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).comp
                  (Matrix.toLin' J_y).toContinuousLinearMap)))) v =
          (1 / 2 : ℝ) * ∑ i : Fin K, (F y i * (J_y *ᵥ v) i + F y i * (J_y *ᵥ v) i) := by
      simp
    rw [hlhs, hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    ring
  exact hlin ▸ hhalf

/-- Exact Newton–Armijo directional derivative identity:
`⟨J_yᵀ *ᵥ r, -(J_y⁻¹ *ᵥ r)⟩ = -(r ⬝ᵥ r)`. -/
theorem newton_armijo_directional_deriv {K : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ} (hJy : IsUnit J_y.det) (r : Fin K → ℝ) :
    (J_yᵀ *ᵥ r) ⬝ᵥ newtonStep J_y r = -(r ⬝ᵥ r) := by
  unfold newtonStep
  rw [dotProduct_neg, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J_y hJy, Matrix.one_mulVec]

/-- Strict Newton–Armijo descent: whenever `J_y` is invertible and `r ≠ 0`, the Newton direction
is a strict descent direction for `φ(y) = (1/2) ‖F(y)‖²` (`⟨∇φ, d⟩ = -‖r‖² < 0`). -/
theorem newton_armijo_strict_descent {K : ℕ}
    {J_y : Matrix (Fin K) (Fin K) ℝ} (hJy : IsUnit J_y.det)
    {r : Fin K → ℝ} (hr : r ≠ 0) :
    (J_yᵀ *ᵥ r) ⬝ᵥ newtonStep J_y r < 0 := by
  rw [newton_armijo_directional_deriv hJy r]
  exact neg_lt_zero.mpr (dotProduct_self_pos_of_ne_zero hr)

/-! ## Part 1B: BDF1 / BDF2 A-Stability, L-Stability, Dahlquist Order Bounds & Negative Controls -/

/-- BDF harmonic coefficient `γ_k = ∑_{j=1}^k 1 / j` (`ode_bdf.rs:38-41`). -/
def bdfGamma (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- BDF leading step-size ratio `α_k = 1 / γ_k` (`ode_bdf.rs:38-41`). -/
def bdfAlpha (k : ℕ) : ℝ :=
  1 / bdfGamma k

/-- BDF1 (Backward Euler) stability amplification factor `R(z) = 1 / (1 - z)`. -/
def bdf1Amplification (z : ℂ) : ℂ :=
  1 / (1 - z)

/-- BDF2 characteristic polynomial `(3 - 2 z) ζ² - 4 ζ + 1`. -/
def bdf2CharPoly (z ζ : ℂ) : ℂ :=
  (3 - 2 * z) * ζ ^ 2 - 4 * ζ + 1

/-- BDF2 root-locus map `z(w) = (3 - 4 w + w²) / 2` where `w = ζ⁻¹`. -/
def bdf2RootMap (w : ℂ) : ℂ :=
  (3 - 4 * w + w ^ 2) / 2

/-- BDF1 local truncation residual `y(t + h) - y(t) - h y'(t + h)`. -/
def bdf1Residual (y y' : ℝ → ℝ) (t h : ℝ) : ℝ :=
  y (t + h) - y t - h * y' (t + h)

/-- BDF2 local truncation residual `(3/2) y(t + h) - 2 y(t) + (1/2) y(t - h) - h y'(t + h)`. -/
def bdf2Residual (y y' : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (3 / 2 : ℝ) * y (t + h) - 2 * y t + (1 / 2 : ℝ) * y (t - h) - h * y' (t + h)

/-- Forward Euler stability amplification factor `1 + z`. -/
def forwardEulerAmplification (z : ℂ) : ℂ :=
  1 + z

/-- BDF3 characteristic polynomial `(11/6 - z) ζ³ - 3 ζ² + (3/2) ζ - 1/3`. -/
def bdf3CharPoly (z ζ : ℂ) : ℂ :=
  ((11 / 6 : ℂ) - z) * ζ ^ 3 - 3 * ζ ^ 2 + (3 / 2 : ℂ) * ζ - (1 / 3 : ℂ)

/-- BDF3 root-locus map `z(w) = 11/6 - 3 w + (3/2) w² - (1/3) w³` where `w = ζ⁻¹`. -/
def bdf3RootMap (w : ℂ) : ℂ :=
  (11 / 6 : ℂ) - 3 * w + (3 / 2 : ℂ) * w ^ 2 - (1 / 3 : ℂ) * w ^ 3

/-- Exact BDF harmonic coefficients `γ_1..γ_5 = 1, 3/2, 11/6, 25/12, 137/60`. -/
theorem bdfGamma_values_1_to_5 :
    bdfGamma 1 = 1 ∧
      bdfGamma 2 = 3 / 2 ∧
      bdfGamma 3 = 11 / 6 ∧
      bdfGamma 4 = 25 / 12 ∧
      bdfGamma 5 = 137 / 60 := by
  simp only [bdfGamma, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Exact BDF step-size ratios `α_1..α_5 = 1, 2/3, 6/11, 12/25, 60/137`. -/
theorem bdfAlpha_values_1_to_5 :
    bdfAlpha 1 = 1 ∧
      bdfAlpha 2 = 2 / 3 ∧
      bdfAlpha 3 = 6 / 11 ∧
      bdfAlpha 4 = 12 / 25 ∧
      bdfAlpha 5 = 60 / 137 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bdfGamma_values_1_to_5
  simp only [bdfAlpha, h1, h2, h3, h4, h5]
  norm_num

/-- In the closed left half-plane `z.re ≤ 0`, `1 - z ≠ 0` and `1 ≤ ‖1 - z‖`. -/
theorem bdf1_denom_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    1 - z ≠ 0 ∧ 1 ≤ ‖1 - z‖ := by
  have hre : 1 ≤ (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hle : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
  have hnorm : 1 ≤ ‖1 - z‖ := le_trans hre hle
  have hne : 1 - z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  exact ⟨hne, hnorm⟩

/-- BDF1 (Backward Euler) is A-stable: `‖1 / (1 - z)‖ ≤ 1` for all `z.re ≤ 0`. -/
theorem bdf1_A_stable {z : ℂ} (hz : z.re ≤ 0) :
    ‖bdf1Amplification z‖ ≤ 1 := by
  obtain ⟨_, hnorm⟩ := bdf1_denom_ne_zero hz
  rw [bdf1Amplification, norm_div, norm_one]
  exact div_le_one_of_le₀ hnorm (norm_nonneg _)

/-- BDF1 strict damping in the open left half-plane: `‖1 / (1 - z)‖ < 1` for `z.re < 0`. -/
theorem bdf1_strict_damping {z : ℂ} (hz : z.re < 0) :
    ‖bdf1Amplification z‖ < 1 := by
  have hre : 1 < (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hnorm : 1 < ‖1 - z‖ := lt_of_lt_of_le hre (Complex.re_le_norm (1 - z))
  rw [bdf1Amplification, norm_div, norm_one]
  exact (div_lt_one (by linarith)).mpr hnorm

/-- Explicit BDF1 decay bound and L-stability at infinity:
`‖1 / (1 - z)‖ ≤ 1 / (‖z‖ - 1)` for `1 < ‖z‖`, hence `‖1 / (1 - z)‖ < ε` for all sufficiently
large `‖z‖`. -/
theorem bdf1_L_stable :
    (∀ z : ℂ, 1 < ‖z‖ → ‖bdf1Amplification z‖ ≤ 1 / (‖z‖ - 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖bdf1Amplification z‖ < ε := by
  have hbound : ∀ z : ℂ, 1 < ‖z‖ → ‖bdf1Amplification z‖ ≤ 1 / (‖z‖ - 1) := by
    intro z hz
    have hrev : ‖z‖ - 1 ≤ ‖1 - z‖ := by
      have h := norm_sub_norm_le z 1
      rw [norm_one, norm_sub_rev] at h
      exact h
    have hpos : 0 < ‖z‖ - 1 := by linarith
    rw [bdf1Amplification, norm_div, norm_one]
    exact one_div_le_one_div_of_le hpos hrev
  refine ⟨hbound, fun ε hε => ⟨1 + 1 / ε + 1, by positivity, fun z hz => ?_⟩⟩
  have hz1 : 1 < ‖z‖ := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    linarith
  have hle := hbound z hz1
  have hlt : 1 / (‖z‖ - 1) < ε := by
    have hdenom : 1 / ε < ‖z‖ - 1 := by linarith
    have hpos : 0 < ‖z‖ - 1 := by linarith
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < ε * (‖z‖ - 1) := by
      have := mul_lt_mul_of_pos_left hdenom hε
      rwa [mul_one_div_cancel hε.ne'] at this
    linarith
  exact lt_of_le_of_lt hle hlt

/-- Exact algebraic positivity identity for the BDF2 root-locus real part:
`Re((3 - 4 w + w²) / 2) = ((1 - ‖w‖²) + 2 (1 - Re w)²) / 2`. -/
theorem bdf2_rootMap_re_identity (w : ℂ) :
    (bdf2RootMap w).re = ((1 - ‖w‖ ^ 2) + 2 * (1 - w.re) ^ 2) / 2 := by
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  unfold bdf2RootMap
  simp [Complex.div_ofNat_re, sq]
  ring

/-- Strict positivity of `Re(bdf2RootMap w)` on the open unit disk `‖w‖ < 1`. -/
theorem bdf2_rootMap_re_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (bdf2RootMap w).re := by
  rw [bdf2_rootMap_re_identity]
  have hsq : ‖w‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have h2 : 0 ≤ 2 * (1 - w.re) ^ 2 := by positivity
  linarith

/-- Nonnegativity of `Re(bdf2RootMap w)` on the closed unit disk `‖w‖ ≤ 1`. -/
theorem bdf2_rootMap_re_nonneg_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ (bdf2RootMap w).re := by
  rw [bdf2_rootMap_re_identity]
  have hsq : ‖w‖ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have h2 : 0 ≤ 2 * (1 - w.re) ^ 2 := by positivity
  linarith

/-- The leading BDF2 characteristic coefficient `3 - 2 z` never vanishes for `z.re ≤ 0`. -/
theorem bdf2_leading_coeff_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    3 - 2 * z ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.zero_re] at hre
  linarith

/-- BDF2 is A-stable: for every `z : ℂ` with `z.re ≤ 0`, every characteristic root `ζ` of
`(3 - 2 z) ζ² - 4 ζ + 1 = 0` satisfies `‖ζ‖ ≤ 1`. -/
theorem bdf2_A_stable {z ζ : ℂ} (hz : z.re ≤ 0) (hroot : bdf2CharPoly z ζ = 0) :
    ‖ζ‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hζne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt
    linarith
  have hw_lt : ‖ζ⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  have hz_eq : z = bdf2RootMap ζ⁻¹ := by
    unfold bdf2CharPoly at hroot
    unfold bdf2RootMap
    have h2 : 2 * z * ζ ^ 2 = 3 * ζ ^ 2 - 4 * ζ + 1 := by linear_combination -hroot
    have hζ2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζne
    apply mul_right_cancel₀ hζ2
    calc
      z * ζ ^ 2 = (2 * z * ζ ^ 2) / 2 := by ring
      _ = (3 * ζ ^ 2 - 4 * ζ + 1) / 2 := by rw [h2]
      _ = (3 - 4 * ζ⁻¹ + (ζ⁻¹) ^ 2) / 2 * ζ ^ 2 := by
        field_simp [hζne]
  have hpos := bdf2_rootMap_re_pos_of_norm_lt_one hw_lt
  rw [← hz_eq] at hpos
  linarith

/-- BDF2 strict damping in the open left half-plane: for `z.re < 0`, every root satisfies
`‖ζ‖ < 1`. -/
theorem bdf2_strict_damping {z ζ : ℂ} (hz : z.re < 0) (hroot : bdf2CharPoly z ζ = 0) :
    ‖ζ‖ < 1 := by
  by_contra hge
  push Not at hge
  have hζne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hge
    linarith
  have hw_le : ‖ζ⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hge
  have hz_eq : z = bdf2RootMap ζ⁻¹ := by
    unfold bdf2CharPoly at hroot
    unfold bdf2RootMap
    have h2 : 2 * z * ζ ^ 2 = 3 * ζ ^ 2 - 4 * ζ + 1 := by linear_combination -hroot
    have hζ2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζne
    apply mul_right_cancel₀ hζ2
    calc
      z * ζ ^ 2 = (2 * z * ζ ^ 2) / 2 := by ring
      _ = (3 * ζ ^ 2 - 4 * ζ + 1) / 2 := by rw [h2]
      _ = (3 - 4 * ζ⁻¹ + (ζ⁻¹) ^ 2) / 2 * ζ ^ 2 := by
        field_simp [hζne]
  have hnonneg := bdf2_rootMap_re_nonneg_of_norm_le_one hw_le
  rw [← hz_eq] at hnonneg
  linarith

/-- BDF2 Dahlquist zero-stability root condition at `z = 0`:
`bdf2CharPoly 0 ζ = 0 ↔ ζ = 1 ∨ ζ = 1 / 3`, with the parasitic root strictly inside the unit disk. -/
theorem bdf2_zero_stability_roots (ζ : ℂ) :
    (bdf2CharPoly 0 ζ = 0 ↔ ζ = 1 ∨ ζ = 1 / 3) ∧ ‖(1 / 3 : ℂ)‖ < 1 := by
  have hiff : bdf2CharPoly 0 ζ = 0 ↔ ζ = 1 ∨ ζ = 1 / 3 := by
    have hfac : bdf2CharPoly 0 ζ = (ζ - 1) * (3 * ζ - 1) := by
      unfold bdf2CharPoly
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        calc
          ζ = (3 * ζ) / 3 := by ring
          _ = 1 / 3 := by rw [h]
    · rintro (h | h)
      · exact Or.inl h
      · right
        rw [h]
        norm_num
  have hpar : ‖(1 / 3 : ℂ)‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  exact ⟨hiff, hpar⟩

/-- BDF2 L-stability at infinity: for `5 < ‖3 - 2 z‖`, every root satisfies
`‖ζ‖² ≤ 5 / ‖3 - 2 z‖`, hence both characteristic roots converge uniformly to `0` as `‖z‖ → ∞`. -/
theorem bdf2_L_stable_root_bound :
    (∀ z ζ : ℂ, 5 < ‖3 - 2 * z‖ → bdf2CharPoly z ζ = 0 →
        ‖ζ‖ ^ 2 ≤ 5 / ‖3 - 2 * z‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ z ζ : ℂ, R ≤ ‖z‖ → bdf2CharPoly z ζ = 0 → ‖ζ‖ < ε := by
  have hbound : ∀ z ζ : ℂ, 5 < ‖3 - 2 * z‖ → bdf2CharPoly z ζ = 0 →
      ‖ζ‖ ^ 2 ≤ 5 / ‖3 - 2 * z‖ := by
    intro z ζ hbig hroot
    have heq : (3 - 2 * z) * ζ ^ 2 = 4 * ζ - 1 := by
      unfold bdf2CharPoly at hroot
      linear_combination hroot
    have htri : ‖3 - 2 * z‖ * ‖ζ‖ ^ 2 ≤ 4 * ‖ζ‖ + 1 := by
      calc
        ‖3 - 2 * z‖ * ‖ζ‖ ^ 2 = ‖(3 - 2 * z) * ζ ^ 2‖ := by rw [norm_mul, norm_pow]
        _ = ‖4 * ζ - 1‖ := by rw [heq]
        _ ≤ ‖4 * ζ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 4 * ‖ζ‖ + 1 := by rw [norm_mul, Complex.norm_ofNat, norm_one]
    have hlt1 : ‖ζ‖ < 1 := by
      by_contra hge
      push Not at hge
      have hsq : ‖ζ‖ ≤ ‖ζ‖ ^ 2 := by nlinarith
      have h1 : ‖3 - 2 * z‖ * ‖ζ‖ ≤ ‖3 - 2 * z‖ * ‖ζ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      have h2 : 4 * ‖ζ‖ + 1 ≤ 5 * ‖ζ‖ := by linarith
      have h3 : ‖3 - 2 * z‖ * ‖ζ‖ ≤ 5 * ‖ζ‖ := le_trans (le_trans h1 htri) h2
      have hζpos : 0 < ‖ζ‖ := by linarith
      have : ‖3 - 2 * z‖ ≤ 5 := le_of_mul_le_mul_right h3 hζpos
      linarith
    have hle5 : ‖3 - 2 * z‖ * ‖ζ‖ ^ 2 ≤ 5 := by linarith
    have hpos : 0 < ‖3 - 2 * z‖ := by linarith
    rw [le_div_iff₀ hpos, mul_comm]
    exact hle5
  refine ⟨hbound, fun ε hε => ?_⟩
  let M := max 6 (5 / ε ^ 2 + 1)
  refine ⟨(M + 3) / 2, by
    have : (6 : ℝ) ≤ M := le_max_left _ _
    linarith, fun z ζ hz hroot => ?_⟩
  have hrev : 2 * ‖z‖ - 3 ≤ ‖3 - 2 * z‖ := by
    have h := norm_sub_norm_le (2 * z) 3
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, norm_sub_rev] at h
    exact h
  have hM : M ≤ ‖3 - 2 * z‖ := by linarith
  have h5 : 5 < ‖3 - 2 * z‖ := by
    have : (6 : ℝ) ≤ M := le_max_left _ _
    linarith
  have hsq := hbound z ζ h5 hroot
  have h5e : 5 / ε ^ 2 < ‖3 - 2 * z‖ := by
    have : 5 / ε ^ 2 + 1 ≤ M := le_max_right _ _
    linarith
  have hpos : 0 < ‖3 - 2 * z‖ := by linarith
  have hlt : 5 / ‖3 - 2 * z‖ < ε ^ 2 := by
    rw [div_lt_iff₀ hpos]
    have h1 := mul_lt_mul_of_pos_left h5e (sq_pos_of_pos hε)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hε).ne'] at h1
    linarith
  have hζsq : ‖ζ‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hlt
  have h0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  nlinarith

/-- BDF1 order-1 Dahlquist consistency (exact on degree `≤ 1` polynomials) and exact leading
truncation error `-h² / 2` on `t ↦ t² / 2`. -/
theorem bdf1_order1_consistency_and_error (c₀ c₁ t h : ℝ) :
    bdf1Residual (fun s => c₀ + c₁ * s) (fun _ => c₁) t h = 0 ∧
      bdf1Residual (fun s => s ^ 2 / 2) (fun s => s) t h = -(1 / 2 : ℝ) * h ^ 2 := by
  unfold bdf1Residual
  constructor <;> ring

/-- BDF2 order-2 Dahlquist consistency (exact on degree `≤ 2` polynomials) and exact leading
truncation error `-h³ / 3` (normalized `-2 h³ / 9`) on `t ↦ t³ / 6`. -/
theorem bdf2_order2_consistency_and_error (c₀ c₁ c₂ t h : ℝ) :
    bdf2Residual (fun s => c₀ + c₁ * s + c₂ * s ^ 2) (fun s => c₁ + 2 * c₂ * s) t h = 0 ∧
      bdf2Residual (fun s => s ^ 3 / 6) (fun s => s ^ 2 / 2) t h = -(1 / 3 : ℝ) * h ^ 3 ∧
      bdfAlpha 2 * bdf2Residual (fun s => s ^ 3 / 6) (fun s => s ^ 2 / 2) t h =
        -(2 / 9 : ℝ) * h ^ 3 := by
  have hα2 : bdfAlpha 2 = 2 / 3 := bdfAlpha_values_1_to_5.2.1
  unfold bdf2Residual
  rw [hα2]
  refine ⟨by ring, by ring, by ring⟩

/-- Negative control: Forward Euler is NOT A-stable (`z = -3` has `z.re < 0`, yet `‖1 + z‖ = 2 > 1`). -/
theorem forwardEuler_not_A_stable :
    ((-3 : ℂ).re < 0) ∧ 1 < ‖forwardEulerAmplification (-3 : ℂ)‖ := by
  constructor
  · simp
  · unfold forwardEulerAmplification
    have h : (1 : ℂ) + (-3 : ℂ) = (-2 : ℂ) := by norm_num
    rw [h, norm_neg, Complex.norm_ofNat]
    norm_num

/-- Negative control: BDF3 is NOT A-stable. At the rational witness `w = 1/2 + (17/20) i`,
`ζ = w⁻¹` satisfies `‖ζ‖ > 1` while `z = bdf3RootMap w` satisfies `z.re = -67/1200 < 0` and
`bdf3CharPoly z ζ = 0`. -/
theorem bdf3_not_A_stable :
    ∃ z ζ : ℂ, z.re < 0 ∧ bdf3CharPoly z ζ = 0 ∧ 1 < ‖ζ‖ := by
  let w : ℂ := (1 / 2 : ℂ) + (17 / 20 : ℂ) * Complex.I
  have hw_re : w.re = 1 / 2 := by
    simp [w]
  have hw_im : w.im = 17 / 20 := by
    simp [w]
  have hwnorm_sq : ‖w‖ ^ 2 = 389 / 400 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]
    norm_num
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hwnorm_sq
    norm_num at hwnorm_sq
  have hw_lt : ‖w‖ < 1 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  refine ⟨bdf3RootMap w, w⁻¹, ?_, ?_, ?_⟩
  · unfold bdf3RootMap
    have hw2_re : (w ^ 2).re = -189 / 400 := by
      simp [sq, Complex.mul_re, hw_re, hw_im]
      norm_num
    have hw2_im : (w ^ 2).im = 17 / 20 := by
      simp [sq, Complex.mul_im, hw_re, hw_im]
      norm_num
    have hw3_re : (w ^ 3).re = -767 / 800 := by
      have h3 : w ^ 3 = w * w ^ 2 := by ring
      rw [h3, Complex.mul_re, hw_re, hw_im, hw2_re, hw2_im]
      norm_num
    have hdiv : ((11 / 6 : ℂ)).re = 11 / 6 := by norm_num
    have hdiv2 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
    have hdiv3 : ((1 / 3 : ℂ)).re = 1 / 3 := by norm_num
    have hdim2 : ((3 / 2 : ℂ)).im = 0 := by norm_num
    have hdim3 : ((1 / 3 : ℂ)).im = 0 := by norm_num
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, hdiv, hdiv2, hdiv3, hdim2, hdim3, hw_re, hw2_re, hw3_re,
      zero_mul, sub_zero]
    norm_num
  · unfold bdf3CharPoly bdf3RootMap
    field_simp [hw_ne]
    ring
  · rw [norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw_ne, hw_lt⟩

/-! ## Part 2: Exact 1D Otsu Variance Decomposition, Affine Invariance & Witnesses (`fisher_damping.rs`) -/

/-- Index set of the lower class `{i : Fin n | i.val < k}`. -/
def otsuLeftIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

/-- Index set of the upper class `{i : Fin n | ¬ (i.val < k)}`. -/
def otsuRightIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ¬ (i.val < k)

/-- Total sample mean `μ = (1/n) ∑_i z_i`. -/
def otsuMean {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, z i) / (n : ℝ)

/-- Total sample variance `σ_T² = (1/n) ∑_i (z_i - μ)²`. -/
def otsuTotalVar {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (z i - otsuMean z) ^ 2) / (n : ℝ)

/-- Lower class weight `w₀ = k / n`. -/
def otsuWeight0 (n k : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

/-- Upper class weight `w₁ = (n - k) / n`. -/
def otsuWeight1 (n k : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) / (n : ℝ)

/-- Lower class mean `μ₀ = (1/k) ∑_{i < k} z_i`. -/
def otsuMean0 {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ otsuLeftIdx n k, z i) / (k : ℝ)

/-- Upper class mean `μ₁ = (1/(n-k)) ∑_{i ≥ k} z_i`. -/
def otsuMean1 {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ otsuRightIdx n k, z i) / ((n - k : ℕ) : ℝ)

/-- Between-class variance `σ_B²(k) = w₀ w₁ (μ₀ - μ₁)²`. -/
def otsuBetweenVar {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  otsuWeight0 n k * otsuWeight1 n k * (otsuMean0 z k - otsuMean1 z k) ^ 2

/-- Within-class variance
`σ_W²(k) = (∑_{i < k} (z_i - μ₀)² + ∑_{i ≥ k} (z_i - μ₁)²) / n`. -/
def otsuWithinVar {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  ((∑ i ∈ otsuLeftIdx n k, (z i - otsuMean0 z k) ^ 2) +
    (∑ i ∈ otsuRightIdx n k, (z i - otsuMean1 z k) ^ 2)) / (n : ℝ)

/-- Otsu separability ratio `η²(k) = σ_B²(k) / σ_T²`. -/
def otsuEtaSq {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  otsuBetweenVar z k / otsuTotalVar z

/-- Standardized coordinate gap `(z_j - z_i) / √(σ_T²)`. -/
def otsuCoordGap {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (z j - z i) / Real.sqrt (otsuTotalVar z)

/-- Standardized valley gap `(z_k - z_{k-1}) / √(σ_T²)` at split `1 ≤ k < n`. -/
def otsuValleyGap {n : ℕ} (z : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) : ℝ :=
  otsuCoordGap z ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.zero_lt_one) hkn⟩ ⟨k, hkn⟩

/-- Concrete `n = 20` unimodal equispaced ridge `z_i = i`. -/
def otsuUnimodal20 : Fin 20 → ℝ :=
  fun i => (i.val : ℝ)

/-- Concrete `n = 20` separated bimodal mixture (10 points centered at `-10`, 10 at `+10`,
with within-cluster step `1/5`). -/
def otsuBimodal20 : Fin 20 → ℝ :=
  fun i =>
    if i.val < 10 then
      -10 + ((i.val : ℝ) - 9 / 2) / 5
    else
      10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5

private lemma otsuLeftIdx_card {n k : ℕ} (hkn : k ≤ n) :
    (otsuLeftIdx n k).card = k := by
  have heq : otsuLeftIdx n k = Finset.univ.image (Fin.castLE hkn) := by
    ext i
    simp only [otsuLeftIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]

private lemma otsuRightIdx_card {n k : ℕ} (hkn : k ≤ n) :
    (otsuRightIdx n k).card = n - k := by
  have hdisj : Disjoint (otsuLeftIdx n k) (otsuRightIdx n k) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : otsuLeftIdx n k ∪ otsuRightIdx n k = Finset.univ := by
    ext i
    simp only [otsuLeftIdx, otsuRightIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact iff_true_intro (em _)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_fin, otsuLeftIdx_card hkn] at hsum
  omega

private lemma otsu_sum_partition {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    (∑ i ∈ otsuLeftIdx n k, f i) + (∑ i ∈ otsuRightIdx n k, f i) = ∑ i : Fin n, f i := by
  simpa [otsuLeftIdx, otsuRightIdx] using
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n => i.val < k) f

private lemma otsu_parallel_axis {α : Type*} (s : Finset α) (z : α → ℝ) (m μ : ℝ)
    (hm : ∑ i ∈ s, z i = (s.card : ℝ) * m) :
    ∑ i ∈ s, (z i - μ) ^ 2 = (∑ i ∈ s, (z i - m) ^ 2) + (s.card : ℝ) * (m - μ) ^ 2 := by
  have hcenter : ∑ i ∈ s, (z i - m) = 0 := by
    rw [Finset.sum_sub_distrib, hm, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hexp : ∀ i ∈ s, (z i - μ) ^ 2 =
      (z i - m) ^ 2 + 2 * (m - μ) * (z i - m) + (m - μ) ^ 2 := fun i _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcenter, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Class weights sum to `1` for every `k ≤ n`, `0 < n`. -/
theorem otsuWeight_sum_one {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    otsuWeight0 n k + otsuWeight1 n k = 1 := by
  unfold otsuWeight0 otsuWeight1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← add_div, Nat.cast_sub hkn]
  field_simp [hn0]
  ring

/-- Total mean equals the weight-averaged class means `w₀ μ₀ + w₁ μ₁`. -/
theorem otsuMean_eq_weighted_sum {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuMean z = otsuWeight0 n k * otsuMean0 z k + otsuWeight1 n k * otsuMean1 z k := by
  unfold otsuMean otsuWeight0 otsuWeight1 otsuMean0 otsuMean1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← otsu_sum_partition k z]
  field_simp [hk0, hnk0, hn0]

/-- Exact 1D Otsu Law of Total Variance: `σ_B²(k) + σ_W²(k) = σ_T²`. -/
theorem otsu_variance_decomposition {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar z k + otsuWithinVar z k = otsuTotalVar z := by
  have hk_le : k ≤ n := hkn.le
  have hn : 0 < n := lt_of_lt_of_le (by omega) hk_le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ∑ i ∈ otsuLeftIdx n k, z i = ((otsuLeftIdx n k).card : ℝ) * otsuMean0 z k := by
    rw [otsuLeftIdx_card hk_le, otsuMean0, mul_div_cancel₀ _ hk0]
  have hm1 : ∑ i ∈ otsuRightIdx n k, z i = ((otsuRightIdx n k).card : ℝ) * otsuMean1 z k := by
    rw [otsuRightIdx_card hk_le, otsuMean1, mul_div_cancel₀ _ hnk0]
  have hL := otsu_parallel_axis (otsuLeftIdx n k) z (otsuMean0 z k) (otsuMean z) hm0
  have hR := otsu_parallel_axis (otsuRightIdx n k) z (otsuMean1 z k) (otsuMean z) hm1
  rw [otsuLeftIdx_card hk_le] at hL
  rw [otsuRightIdx_card hk_le] at hR
  have htot :
      otsuTotalVar z =
        otsuWithinVar z k +
          otsuWeight0 n k * (otsuMean0 z k - otsuMean z) ^ 2 +
          otsuWeight1 n k * (otsuMean1 z k - otsuMean z) ^ 2 := by
    unfold otsuTotalVar otsuWithinVar otsuWeight0 otsuWeight1
    rw [← otsu_sum_partition k (fun i => (z i - otsuMean z) ^ 2), hL, hR]
    field_simp [hn0]
    ring
  have hw := otsuWeight_sum_one hn hk_le
  have hμ := otsuMean_eq_weighted_sum z hk1 hkn
  have hdiff0 : otsuMean0 z k - otsuMean z = otsuWeight1 n k * (otsuMean0 z k - otsuMean1 z k) := by
    rw [hμ]
    have hw0 : otsuWeight0 n k = 1 - otsuWeight1 n k := by linarith
    rw [hw0]
    ring
  have hdiff1 : otsuMean1 z k - otsuMean z = -otsuWeight0 n k * (otsuMean0 z k - otsuMean1 z k) := by
    rw [hμ]
    have hw1 : otsuWeight1 n k = 1 - otsuWeight0 n k := by linarith
    rw [hw1]
    ring
  rw [htot, hdiff0, hdiff1, otsuBetweenVar]
  have hcomb :
      otsuWeight0 n k * (otsuWeight1 n k * (otsuMean0 z k - otsuMean1 z k)) ^ 2 +
        otsuWeight1 n k * (-otsuWeight0 n k * (otsuMean0 z k - otsuMean1 z k)) ^ 2 =
      otsuWeight0 n k * otsuWeight1 n k * (otsuWeight0 n k + otsuWeight1 n k) *
        (otsuMean0 z k - otsuMean1 z k) ^ 2 := by ring
  rw [add_assoc, hcomb, hw, mul_one]
  ring

/-- Nonnegativity of total, between-class, and within-class Otsu variances. -/
theorem otsu_variances_nonneg {n k : ℕ} (z : Fin n → ℝ) :
    0 ≤ otsuTotalVar z ∧ 0 ≤ otsuBetweenVar z k ∧ 0 ≤ otsuWithinVar z k := by
  refine ⟨?_, ?_, ?_⟩
  · unfold otsuTotalVar
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
  · unfold otsuBetweenVar otsuWeight0 otsuWeight1
    positivity
  · unfold otsuWithinVar
    exact div_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Nat.cast_nonneg n)

/-- Between-class variance never exceeds total variance: `σ_B²(k) ≤ σ_T²`. -/
theorem otsuBetweenVar_le_totalVar {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar z k ≤ otsuTotalVar z := by
  have hdec := otsu_variance_decomposition z hk1 hkn
  have hW := (otsu_variances_nonneg (k := k) z).2.2
  linarith

/-- Otsu ratio lies in `[0, 1]` for every valid split `1 ≤ k < n`. -/
theorem otsuEtaSq_bounds {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    0 ≤ otsuEtaSq z k ∧ otsuEtaSq z k ≤ 1 := by
  obtain ⟨hT, hB, _⟩ := otsu_variances_nonneg (k := k) z
  unfold otsuEtaSq
  refine ⟨div_nonneg hB hT, ?_⟩
  rcases hT.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    norm_num
  · exact (div_le_one hpos).mpr (otsuBetweenVar_le_totalVar z hk1 hkn)

/-- Exact characterization of `η²(k) = 1`: when `σ_T² > 0`, `η²(k) = 1` iff `z` is constant on
each of the two classes. -/
theorem otsuEtaSq_eq_one_iff {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hT : 0 < otsuTotalVar z) :
    otsuEtaSq z k = 1 ↔
      (∀ i : Fin n, i.val < k → z i = otsuMean0 z k) ∧
        (∀ i : Fin n, k ≤ i.val → z i = otsuMean1 z k) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdec := otsu_variance_decomposition z hk1 hkn
  unfold otsuEtaSq
  rw [div_eq_one_iff_eq hT.ne']
  have hWiff : otsuBetweenVar z k = otsuTotalVar z ↔ otsuWithinVar z k = 0 := by
    constructor <;> intro h <;> linarith
  rw [hWiff]
  unfold otsuWithinVar
  rw [div_eq_zero_iff]
  have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
  simp only [hn_ne, or_false]
  have hL_nonneg : 0 ≤ ∑ i ∈ otsuLeftIdx n k, (z i - otsuMean0 z k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR_nonneg : 0 ≤ ∑ i ∈ otsuRightIdx n k, (z i - otsuMean1 z k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg hL_nonneg hR_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hsq := hL i (by simp [otsuLeftIdx, hi])
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · have hsq := hR i (by simp [otsuRightIdx]; omega)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨hL, hR⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [otsuLeftIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hL i hi, sub_self, zero_pow two_ne_zero]
    · simp only [otsuRightIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [hR i hi, sub_self, zero_pow two_ne_zero]

/-- Affine equivariance of the total mean: `μ(a z + b) = a μ(z) + b`. -/
theorem otsuMean_affine {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (a b : ℝ) :
    otsuMean (fun i => a * z i + b) = a * otsuMean z + b := by
  unfold otsuMean
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Affine scaling of the total variance: `σ_T²(a z + b) = a² σ_T²(z)`. -/
theorem otsuTotalVar_affine {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (a b : ℝ) :
    otsuTotalVar (fun i => a * z i + b) = a ^ 2 * otsuTotalVar z := by
  unfold otsuTotalVar
  rw [otsuMean_affine hn z a b]
  have hterm : ∀ i : Fin n,
      (a * z i + b - (a * otsuMean z + b)) ^ 2 = a ^ 2 * (z i - otsuMean z) ^ 2 := fun i => by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Affine scaling of the between-class variance: `σ_B²(a z + b, k) = a² σ_B²(z, k)`. -/
theorem otsuBetweenVar_affine {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) (a b : ℝ) :
    otsuBetweenVar (fun i => a * z i + b) k = a ^ 2 * otsuBetweenVar z k := by
  have hk_le : k ≤ n := hkn.le
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : otsuMean0 (fun i => a * z i + b) k = a * otsuMean0 z k + b := by
    unfold otsuMean0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, otsuLeftIdx_card hk_le,
      nsmul_eq_mul]
    field_simp [hk0]
  have hm1 : otsuMean1 (fun i => a * z i + b) k = a * otsuMean1 z k + b := by
    unfold otsuMean1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, otsuRightIdx_card hk_le,
      nsmul_eq_mul]
    field_simp [hnk0]
  unfold otsuBetweenVar
  rw [hm0, hm1]
  ring

/-- Affine scaling of the within-class variance: `σ_W²(a z + b, k) = a² σ_W²(z, k)`. -/
theorem otsuWithinVar_affine {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) (a b : ℝ) :
    otsuWithinVar (fun i => a * z i + b) k = a ^ 2 * otsuWithinVar z k := by
  have hn : 0 < n := by omega
  have h1 := otsu_variance_decomposition (fun i => a * z i + b) hk1 hkn
  have h2 := otsu_variance_decomposition z hk1 hkn
  rw [otsuTotalVar_affine hn z a b, otsuBetweenVar_affine z hk1 hkn a b] at h1
  linear_combination h1 - a ^ 2 * h2

/-- Exact affine invariance of the Otsu ratio `η²(a z + b, k) = η²(z, k)` for all `a ≠ 0` and
`b ∈ ℝ` (covering both strict positive-affine invariance `a > 0` and sign-flip symmetry `a < 0`). -/
theorem otsuEtaSq_affine_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    otsuEtaSq (fun i => a * z i + b) k = otsuEtaSq z k := by
  have hn : 0 < n := by omega
  unfold otsuEtaSq
  rw [otsuBetweenVar_affine z hk1 hkn a b, otsuTotalVar_affine hn z a b,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- Exact sign-flip invariance of the Otsu ratio `η²(-z, k) = η²(z, k)`. -/
theorem otsuEtaSq_sign_flip_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuEtaSq (fun i => -z i) k = otsuEtaSq z k := by
  have h := otsuEtaSq_affine_invariant z hk1 hkn (a := -1) (by norm_num) 0
  simpa using h

/-- Exact strict positive-affine invariance of the standardized valley gap
`Δ_gap(a z + b, k) = Δ_gap(z, k)` for all `a > 0` and `b ∈ ℝ`. -/
theorem otsuValleyGap_pos_affine_invariant {n k : ℕ} (z : Fin n → ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    otsuValleyGap (fun i => a * z i + b) k hk1 hkn = otsuValleyGap z k hk1 hkn := by
  have hn : 0 < n := by omega
  unfold otsuValleyGap otsuCoordGap
  rw [otsuTotalVar_affine hn z a b, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hnum :
      (a * z ⟨k, hkn⟩ + b) - (a * z ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.zero_lt_one) hkn⟩ + b) =
        a * (z ⟨k, hkn⟩ - z ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.zero_lt_one) hkn⟩) := by
    ring
  rw [hnum, mul_div_mul_left _ _ ha.ne']

private lemma sum_fin_val_real (m : ℕ) :
    ∑ i : Fin m, (i.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

private lemma sum_fin_val_sq_real (m : ℕ) :
    ∑ i : Fin m, ((i.val : ℝ)) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

private lemma sum_otsuLeftIdx_eq {n k : ℕ} (hkn : k ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ otsuLeftIdx n k, f i.val = ∑ j : Fin k, f j.val := by
  have heq : otsuLeftIdx n k = Finset.univ.image (Fin.castLE hkn) := by
    ext i
    simp only [otsuLeftIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hkn hab)]
  rfl

private lemma sum_otsuRightIdx_eq {n k : ℕ} (hkn : k ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ otsuRightIdx n k, f i.val = ∑ j : Fin (n - k), f (k + j.val) := by
  let emb : Fin (n - k) → Fin n := fun j => ⟨k + j.val, by omega⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    simp only [emb] at hval
    omega
  have heq : otsuRightIdx n k = Finset.univ.image emb := by
    ext i
    simp only [otsuRightIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val - k, by omega⟩, Fin.ext ?_⟩
      simp only [emb]
      omega
    · rintro ⟨j, rfl⟩
      simp only [emb]
      omega
  rw [heq, Finset.sum_image (fun a _ b _ hab => hinj hab)]

/-- Exact total variance of an equispaced grid `0, 1, ..., n - 1`: `σ_T² = (n² - 1) / 12`. -/
theorem otsu_equispaced_totalVar {n : ℕ} (hn : 2 ≤ n) :
    otsuTotalVar (fun i : Fin n => (i.val : ℝ)) = ((n : ℝ) ^ 2 - 1) / 12 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ : otsuMean (fun i : Fin n => (i.val : ℝ)) = ((n : ℝ) - 1) / 2 := by
    unfold otsuMean
    rw [sum_fin_val_real]
    field_simp [hn0]
  unfold otsuTotalVar
  rw [hμ]
  have hexp : ∀ i : Fin n,
      ((i.val : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
        ((i.val : ℝ)) ^ 2 - ((n : ℝ) - 1) * (i.val : ℝ) + (((n : ℝ) - 1) / 2) ^ 2 := fun i => by
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_val_sq_real, sum_fin_val_real, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- Exact between-class variance of an equispaced grid `0, 1, ..., n - 1` at split `1 ≤ k < n`:
`σ_B²(k) = k (n - k) / 4`. -/
theorem otsu_equispaced_betweenVar {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuBetweenVar (fun i : Fin n => (i.val : ℝ)) k =
      (k : ℝ) * ((n - k : ℕ) : ℝ) / 4 := by
  have hk_le : k ≤ n := hkn.le
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : otsuMean0 (fun i : Fin n => (i.val : ℝ)) k = ((k : ℝ) - 1) / 2 := by
    unfold otsuMean0
    have hs := sum_otsuLeftIdx_eq hk_le (fun m => (m : ℝ))
    rw [hs, sum_fin_val_real]
    field_simp [hk0]
  have hm1 : otsuMean1 (fun i : Fin n => (i.val : ℝ)) k = ((n : ℝ) + (k : ℝ) - 1) / 2 := by
    unfold otsuMean1
    have hs := sum_otsuRightIdx_eq hk_le (fun m => (m : ℝ))
    rw [hs]
    have hshift : ∑ j : Fin (n - k), ((k + j.val : ℕ) : ℝ) =
        ((n - k : ℕ) : ℝ) * (k : ℝ) + ∑ j : Fin (n - k), (j.val : ℝ) := by
      simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
    rw [hshift, sum_fin_val_real, Nat.cast_sub hk_le]
    have hnk0' : (n : ℝ) - (k : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub hk_le]
      exact hnk0
    field_simp [hnk0']
    ring
  unfold otsuBetweenVar otsuWeight0 otsuWeight1
  rw [hm0, hm1]
  field_simp [hn0]
  ring

/-- Universal equispaced upper bound: for every `n ≥ 2` and every split `1 ≤ k < n`,
`η²(k) ≤ 3 n² / (4 (n² - 1))`. -/
theorem otsu_equispaced_etaSq_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    otsuEtaSq (fun i : Fin n => (i.val : ℝ)) k ≤
      3 * (n : ℝ) ^ 2 / (4 * ((n : ℝ) ^ 2 - 1)) := by
  unfold otsuEtaSq
  rw [otsu_equispaced_betweenVar hk1 hkn, otsu_equispaced_totalVar hn]
  have hden : 0 < (n : ℝ) ^ 2 - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hprod : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    rw [Nat.cast_sub hkn.le]
    nlinarith [sq_nonneg ((k : ℝ) - (n : ℝ) / 2)]
  have heq : ((k : ℝ) * ((n - k : ℕ) : ℝ) / 4) / (((n : ℝ) ^ 2 - 1) / 12) =
      3 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) / ((n : ℝ) ^ 2 - 1) := by
    field_simp [hden.ne']
    ring
  rw [heq]
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- Unimodal equispaced `n = 20` ridge lies strictly below BOTH `#455` thresholds
(`η² < 0.85` and `Δ_gap < 0.80`) at EVERY split `1 ≤ k < 20`. -/
theorem otsu_equispaced_n20_below_thresholds {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 20) :
    otsuEtaSq otsuUnimodal20 k < 85 / 100 ∧
      otsuValleyGap otsuUnimodal20 k hk1 hkn < 80 / 100 := by
  have hηle := otsu_equispaced_etaSq_le (n := 20) (k := k) (by omega) hk1 hkn
  have hη : otsuEtaSq otsuUnimodal20 k < 85 / 100 := by
    unfold otsuUnimodal20
    have hnum : 3 * (20 : ℝ) ^ 2 / (4 * ((20 : ℝ) ^ 2 - 1)) < 85 / 100 := by norm_num
    exact lt_of_le_of_lt hηle hnum
  have hgap : otsuValleyGap otsuUnimodal20 k hk1 hkn < 80 / 100 := by
    unfold otsuValleyGap otsuCoordGap otsuUnimodal20
    rw [otsu_equispaced_totalVar (n := 20) (by omega)]
    have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hk1]
      simp
    simp only [hsub, Nat.cast_ofNat]
    have hsqrt_pos : 0 < Real.sqrt (((20 : ℝ) ^ 2 - 1) / 12) := by
      apply Real.sqrt_pos.mpr
      norm_num
    rw [div_lt_iff₀ hsqrt_pos]
    have hsq : (1 : ℝ) ^ 2 < ((80 / 100 : ℝ) * Real.sqrt (((20 : ℝ) ^ 2 - 1) / 12)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  exact ⟨hη, hgap⟩

/-- Separated bimodal `n = 20` mixture exceeds BOTH `#455` thresholds cleanly at `k = 10`:
`η²(10) > 95 / 100 > 85 / 100` and `Δ_gap(10) > 15 / 10 > 80 / 100`. -/
theorem otsu_bimodal_n20_above_thresholds :
    95 / 100 < otsuEtaSq otsuBimodal20 10 ∧
      15 / 10 < otsuValleyGap otsuBimodal20 10 (by omega) (by omega) := by
  have hleft_sum : ∑ i ∈ otsuLeftIdx 20 10, otsuBimodal20 i = -100 := by
    have h := sum_otsuLeftIdx_eq (n := 20) (k := 10) (by omega)
      (fun m => if m < 10 then -10 + ((m : ℝ) - 9 / 2) / 5 else 10 + (((m - 10 : ℕ) : ℝ) - 9 / 2) / 5)
    change ∑ i ∈ otsuLeftIdx 20 10,
      (if i.val < 10 then -10 + ((i.val : ℝ) - 9 / 2) / 5 else 10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5) = -100
    rw [h]
    simp [Fin.sum_univ_succ]
    norm_num
  have hright_sum : ∑ i ∈ otsuRightIdx 20 10, otsuBimodal20 i = 100 := by
    have h := sum_otsuRightIdx_eq (n := 20) (k := 10) (by omega)
      (fun m => if m < 10 then -10 + ((m : ℝ) - 9 / 2) / 5 else 10 + (((m - 10 : ℕ) : ℝ) - 9 / 2) / 5)
    change ∑ i ∈ otsuRightIdx 20 10,
      (if i.val < 10 then -10 + ((i.val : ℝ) - 9 / 2) / 5 else 10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5) = 100
    rw [h]
    simp [Fin.sum_univ_succ]
    norm_num
  have hm0 : otsuMean0 otsuBimodal20 10 = -10 := by
    unfold otsuMean0
    rw [hleft_sum]
    norm_num
  have hm1 : otsuMean1 otsuBimodal20 10 = 10 := by
    unfold otsuMean1
    rw [hright_sum]
    norm_num
  have hB : otsuBetweenVar otsuBimodal20 10 = 100 := by
    unfold otsuBetweenVar otsuWeight0 otsuWeight1
    rw [hm0, hm1]
    norm_num
  have hL_sq : ∑ i ∈ otsuLeftIdx 20 10, (otsuBimodal20 i - otsuMean0 otsuBimodal20 10) ^ 2 = 33 / 10 := by
    rw [hm0]
    have h := sum_otsuLeftIdx_eq (n := 20) (k := 10) (by omega)
      (fun m => ((if m < 10 then -10 + ((m : ℝ) - 9 / 2) / 5 else 10 + (((m - 10 : ℕ) : ℝ) - 9 / 2) / 5) - (-10)) ^ 2)
    change ∑ i ∈ otsuLeftIdx 20 10,
      ((if i.val < 10 then -10 + ((i.val : ℝ) - 9 / 2) / 5 else 10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5) - (-10)) ^ 2 = 33 / 10
    rw [h]
    simp [Fin.sum_univ_succ]
    norm_num
  have hR_sq : ∑ i ∈ otsuRightIdx 20 10, (otsuBimodal20 i - otsuMean1 otsuBimodal20 10) ^ 2 = 33 / 10 := by
    rw [hm1]
    have h := sum_otsuRightIdx_eq (n := 20) (k := 10) (by omega)
      (fun m => ((if m < 10 then -10 + ((m : ℝ) - 9 / 2) / 5 else 10 + (((m - 10 : ℕ) : ℝ) - 9 / 2) / 5) - 10) ^ 2)
    change ∑ i ∈ otsuRightIdx 20 10,
      ((if i.val < 10 then -10 + ((i.val : ℝ) - 9 / 2) / 5 else 10 + (((i.val - 10 : ℕ) : ℝ) - 9 / 2) / 5) - 10) ^ 2 = 33 / 10
    rw [h]
    simp [Fin.sum_univ_succ]
    norm_num
  have hW : otsuWithinVar otsuBimodal20 10 = 33 / 100 := by
    unfold otsuWithinVar
    rw [hL_sq, hR_sq]
    norm_num
  have hT : otsuTotalVar otsuBimodal20 = 10033 / 100 := by
    have hdec := otsu_variance_decomposition otsuBimodal20 (k := 10) (by omega) (by omega)
    rw [hB, hW] at hdec
    linarith
  have hη : 95 / 100 < otsuEtaSq otsuBimodal20 10 := by
    unfold otsuEtaSq
    rw [hB, hT]
    norm_num
  have hgap : 15 / 10 < otsuValleyGap otsuBimodal20 10 (by omega) (by omega) := by
    unfold otsuValleyGap otsuCoordGap
    rw [hT]
    have hz10 : otsuBimodal20 ⟨10, by omega⟩ = 91 / 10 := by
      unfold otsuBimodal20
      norm_num
    have hz9 : otsuBimodal20 ⟨9, by omega⟩ = -91 / 10 := by
      unfold otsuBimodal20
      norm_num
    have hdiff : otsuBimodal20 ⟨10, by omega⟩ - otsuBimodal20 ⟨10 - 1, by omega⟩ = 182 / 10 := by
      change otsuBimodal20 ⟨10, by omega⟩ - otsuBimodal20 ⟨9, by omega⟩ = 182 / 10
      rw [hz10, hz9]
      norm_num
    rw [hdiff]
    have hsqrt_pos : 0 < Real.sqrt (10033 / 100) := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hsqrt_pos]
    have hsq : ((15 / 10 : ℝ) * Real.sqrt (10033 / 100)) ^ 2 < (182 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  exact ⟨hη, hgap⟩

/-! ## Part 3: Exact Equivalence of `HoistedMultiGroup` Packed `Rank1Batch` SYRK/GEMM (`multigroup.rs`) -/

/-- Naive per-row quadratic energy `Q_naive(x) = ∑ i, w_i p_i (a_i · (s ⊙ x) - r₀_i)²`. -/
def rank1NaiveEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin R, w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2

/-- Packed scaled design matrix `A_scaled (i, j) = √(w_i p_i) * a_{i, j}`. -/
def rank1ScaledDesign {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) : Matrix (Fin R) (Fin D) ℝ :=
  Matrix.of fun i j => Real.sqrt (w i * p i) * a i j

/-- Packed scaled residual offset vector `b_scaled_i = √(w_i p_i) * r₀_i`. -/
def rank1ScaledRhs {R : ℕ} (w p r₀ : Fin R → ℝ) : Fin R → ℝ :=
  fun i => Real.sqrt (w i * p i) * r₀ i

/-- Packed `Rank1Batch` SYRK Gram precision matrix `P_batch = A_scaledᵀ * A_scaled`. -/
def rank1BatchGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (rank1ScaledDesign a w p)ᵀ * rank1ScaledDesign a w p

/-- Packed `Rank1Batch` GEMV linear RHS `h_batch = A_scaledᵀ *ᵥ b_scaled`. -/
def rank1BatchLin {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) : Fin D → ℝ :=
  (rank1ScaledDesign a w p)ᵀ *ᵥ rank1ScaledRhs w p r₀

/-- Packed `Rank1Batch` constant term `c_batch = b_scaled · b_scaled`. -/
def rank1BatchConst {R : ℕ} (w p r₀ : Fin R → ℝ) : ℝ :=
  rank1ScaledRhs w p r₀ ⬝ᵥ rank1ScaledRhs w p r₀

/-- Packed `Rank1Batch` SYRK/GEMM quadratic energy
`(s ⊙ x)ᵀ P_batch (s ⊙ x) - 2 h_batchᵀ (s ⊙ x) + c_batch`. -/
def rank1BatchEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : ℝ :=
  hadamard s x ⬝ᵥ (rank1BatchGram a w p *ᵥ hadamard s x) -
    2 * (rank1BatchLin a w p r₀ ⬝ᵥ hadamard s x) +
    rank1BatchConst w p r₀

/-- Coordinate-scaled effective precision congruence `P_eff = diag(s) * P_batch * diag(s)`. -/
def rank1EffGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) (s : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal s * rank1BatchGram a w p * Matrix.diagonal s

/-- Naive per-row unnormalized Gaussian log-density `-(1/2) Q_naive(x) + c`. -/
def rank1NaiveLogDensity {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s : Fin D → ℝ) (c : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * rank1NaiveEnergy a w p r₀ s x + c

/-- Packed `Rank1Batch` unnormalized Gaussian log-density `-(1/2) Q_batch(x) + c`. -/
def rank1BatchLogDensity {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s : Fin D → ℝ) (c : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * rank1BatchEnergy a w p r₀ s x + c

/-- Naive per-row gradient `2 ∑ i, w_i p_i (a_i · (s ⊙ x) - r₀_i) (s ⊙ a_i)`. -/
def rank1NaiveGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : Fin D → ℝ :=
  (2 : ℝ) • ∑ i : Fin R, (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i)) • hadamard s (a i)

/-- Packed `Rank1Batch` SYRK/GEMM gradient `2 (s ⊙ (P_batch (s ⊙ x) - h_batch))`. -/
def rank1BatchGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) : Fin D → ℝ :=
  (2 : ℝ) • hadamard s (rank1BatchGram a w p *ᵥ hadamard s x - rank1BatchLin a w p r₀)

/-- `BatchPrec::ExpAffine` log-scale linear predictor `η_i(z) = c₀_i + (W *ᵥ z)_i`. -/
def expAffineEta {R Q : ℕ}
    (c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : Fin R → ℝ :=
  fun i => c₀ i + (W *ᵥ z) i

/-- `BatchPrec::ExpAffine` precision `p_i(z) = 1 / exp(η_i(z))²`. -/
def expAffinePrec {R Q : ℕ}
    (c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : Fin R → ℝ :=
  fun i => 1 / (Real.exp (expAffineEta c₀ W z i)) ^ 2

/-- `BatchPrec::ExpAffine` log-normalizer sum `∑ i, -(rank_i * η_i(z))`. -/
def expAffineLogNorm {R Q : ℕ}
    (rank c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) : ℝ :=
  ∑ i : Fin R, -(rank i * expAffineEta c₀ W z i)

/-- Exact SYRK precision equality:
`P_batch = ∑ i, (w_i * p_i) • vecMulVec (a i) (a i)`. -/
theorem rank1BatchGram_eq_sum_outer {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchGram a w p = ∑ i : Fin R, (w i * p i) • Matrix.vecMulVec (a i) (a i) := by
  ext j k
  simp only [rank1BatchGram, rank1ScaledDesign, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwp : 0 ≤ w i * p i := mul_nonneg (hw i) (hp i)
  calc
    Real.sqrt (w i * p i) * a i j * (Real.sqrt (w i * p i) * a i k) =
        (Real.sqrt (w i * p i) * Real.sqrt (w i * p i)) * (a i j * a i k) := by ring
    _ = (w i * p i) * (a i j * a i k) := by rw [Real.mul_self_sqrt hwp]

/-- Symmetry of the packed `Rank1Batch` Gram precision matrix `P_batchᵀ = P_batch`. -/
theorem rank1BatchGram_isSymm {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) :
    (rank1BatchGram a w p).IsSymm := by
  unfold Matrix.IsSymm rank1BatchGram
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Unconditional positive semidefiniteness of `P_batch = A_scaledᵀ * A_scaled`. -/
theorem rank1BatchGram_posSemidef {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) :
    (rank1BatchGram a w p).PosSemidef := by
  unfold rank1BatchGram
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (rank1ScaledDesign a w p)

/-- Unconditional positive semidefiniteness of the coordinate-scaled congruence
`P_eff = diag(s) * P_batch * diag(s)`. -/
theorem rank1EffGram_posSemidef {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) (s : Fin D → ℝ) :
    (rank1EffGram a w p s).PosSemidef := by
  have heq :
      rank1EffGram a w p s =
        (rank1ScaledDesign a w p * Matrix.diagonal s)ᵀ *
          (rank1ScaledDesign a w p * Matrix.diagonal s) := by
    unfold rank1EffGram rank1BatchGram
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp [Matrix.mul_assoc]
  rw [heq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (rank1ScaledDesign a w p * Matrix.diagonal s)

/-- Exact packed linear RHS expansion: `h_batch = ∑ i, (w_i p_i r₀_i) • a_i`. -/
theorem rank1BatchLin_eq_sum {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchLin a w p r₀ = ∑ i : Fin R, (w i * p i * r₀ i) • a i := by
  ext j
  simp only [rank1BatchLin, rank1ScaledDesign, rank1ScaledRhs, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwp : 0 ≤ w i * p i := mul_nonneg (hw i) (hp i)
  calc
    Real.sqrt (w i * p i) * a i j * (Real.sqrt (w i * p i) * r₀ i) =
        (Real.sqrt (w i * p i) * Real.sqrt (w i * p i)) * r₀ i * a i j := by ring
    _ = w i * p i * r₀ i * a i j := by rw [Real.mul_self_sqrt hwp]

/-- Exact packed constant expansion: `c_batch = ∑ i, w_i p_i r₀_i²`. -/
theorem rank1BatchConst_eq_sum {R : ℕ}
    (w p r₀ : Fin R → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1BatchConst w p r₀ = ∑ i : Fin R, w i * p i * (r₀ i) ^ 2 := by
  unfold rank1BatchConst rank1ScaledRhs dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwp : 0 ≤ w i * p i := mul_nonneg (hw i) (hp i)
  calc
    Real.sqrt (w i * p i) * r₀ i * (Real.sqrt (w i * p i) * r₀ i) =
        (Real.sqrt (w i * p i) * Real.sqrt (w i * p i)) * (r₀ i) ^ 2 := by ring
    _ = w i * p i * (r₀ i) ^ 2 := by rw [Real.mul_self_sqrt hwp]

private lemma rank1ScaledDesign_mulVec {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p : Fin R → ℝ) (u : Fin D → ℝ) (i : Fin R) :
    (rank1ScaledDesign a w p *ᵥ u) i = Real.sqrt (w i * p i) * (a i ⬝ᵥ u) := by
  simp only [rank1ScaledDesign, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact quadratic-energy equivalence between naive per-row accumulation and packed `Rank1Batch`
SYRK/GEMM accumulation. -/
theorem rank1NaiveEnergy_eq_batchEnergy {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveEnergy a w p r₀ s x = rank1BatchEnergy a w p r₀ s x := by
  let u := hadamard s x
  let A := rank1ScaledDesign a w p
  let b := rank1ScaledRhs w p r₀
  have hquad :
      u ⬝ᵥ (rank1BatchGram a w p *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
    unfold rank1BatchGram
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hlin :
      rank1BatchLin a w p r₀ ⬝ᵥ u = b ⬝ᵥ (A *ᵥ u) := by
    unfold rank1BatchLin
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hdiff :
      (A *ᵥ u - b) ⬝ᵥ (A *ᵥ u - b) =
        (A *ᵥ u) ⬝ᵥ (A *ᵥ u) - 2 * (b ⬝ᵥ (A *ᵥ u)) + b ⬝ᵥ b := by
    unfold dotProduct
    simp only [Pi.sub_apply]
    have hpt : ∀ i : Fin R,
        ((A *ᵥ u) i - b i) * ((A *ᵥ u) i - b i) =
          (A *ᵥ u) i * (A *ᵥ u) i - 2 * (b i * (A *ᵥ u) i) + b i * b i := fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbatch : rank1BatchEnergy a w p r₀ s x = (A *ᵥ u - b) ⬝ᵥ (A *ᵥ u - b) := by
    unfold rank1BatchEnergy rank1BatchConst
    change u ⬝ᵥ (rank1BatchGram a w p *ᵥ u) - 2 * (rank1BatchLin a w p r₀ ⬝ᵥ u) + b ⬝ᵥ b = _
    rw [hquad, hlin, hdiff]
  rw [hbatch]
  unfold rank1NaiveEnergy dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  have hwp : 0 ≤ w i * p i := mul_nonneg (hw i) (hp i)
  simp only [Pi.sub_apply, A, b, rank1ScaledRhs]
  rw [rank1ScaledDesign_mulVec]
  calc
    w i * p i * (a i ⬝ᵥ u - r₀ i) ^ 2 =
        (Real.sqrt (w i * p i) * Real.sqrt (w i * p i)) * (a i ⬝ᵥ u - r₀ i) ^ 2 := by
      rw [Real.mul_self_sqrt hwp]
    _ = (Real.sqrt (w i * p i) * (a i ⬝ᵥ u) - Real.sqrt (w i * p i) * r₀ i) *
          (Real.sqrt (w i * p i) * (a i ⬝ᵥ u) - Real.sqrt (w i * p i) * r₀ i) := by ring

/-- Coordinate-scaled congruence energy identity:
`Q_naive(x) = xᵀ P_eff x - 2 (s ⊙ h_batch)ᵀ x + c_batch`. -/
theorem rank1NaiveEnergy_eq_effGram {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveEnergy a w p r₀ s x =
      x ⬝ᵥ (rank1EffGram a w p s *ᵥ x) -
        2 * (hadamard s (rank1BatchLin a w p r₀) ⬝ᵥ x) +
        rank1BatchConst w p r₀ := by
  rw [rank1NaiveEnergy_eq_batchEnergy a w p r₀ s x hw hp]
  unfold rank1BatchEnergy rank1EffGram
  have hdiag : Matrix.diagonal s *ᵥ x = hadamard s x := by
    ext j
    simp [Matrix.mulVec_diagonal, hadamard]
  have hquad :
      hadamard s x ⬝ᵥ (rank1BatchGram a w p *ᵥ hadamard s x) =
        x ⬝ᵥ ((Matrix.diagonal s * rank1BatchGram a w p * Matrix.diagonal s) *ᵥ x) := by
    have hvec : x ᵥ* Matrix.diagonal s = hadamard s x := by
      ext j
      simp [Matrix.vecMul_diagonal, hadamard, mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag,
      Matrix.dotProduct_mulVec x (Matrix.diagonal s), hvec]
  have hlin :
      rank1BatchLin a w p r₀ ⬝ᵥ hadamard s x =
        hadamard s (rank1BatchLin a w p r₀) ⬝ᵥ x := by
    unfold dotProduct hadamard
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hquad, hlin]

/-- Exact gradient equivalence between naive per-row accumulation and packed `Rank1Batch`
SYRK/GEMM accumulation. -/
theorem rank1NaiveGrad_eq_batchGrad {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    rank1NaiveGrad a w p r₀ s x = rank1BatchGrad a w p r₀ s x := by
  unfold rank1NaiveGrad rank1BatchGrad
  congr 1
  ext j
  have hgram := rank1BatchGram_eq_sum_outer a w p hw hp
  have hlin := rank1BatchLin_eq_sum a w p r₀ hw hp
  rw [hgram, hlin]
  simp only [hadamard, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmv : (Matrix.vecMulVec (a i) (a i) *ᵥ hadamard s x) j =
      a i j * (a i ⬝ᵥ hadamard s x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hmv]
  ring

/-- Genuine Fréchet derivative of the naive per-row quadratic energy `Q_naive(x)`. -/
theorem rank1NaiveEnergy_hasFDerivAt {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ) :
    HasFDerivAt (rank1NaiveEnergy a w p r₀ s) (dotCLM (rank1NaiveGrad a w p r₀ s x)) x := by
  have hrow : ∀ i : Fin R,
      HasFDerivAt (fun y => a i ⬝ᵥ hadamard s y - r₀ i) (dotCLM (hadamard s (a i))) x := by
    intro i
    have hfun : (fun y : Fin D → ℝ => a i ⬝ᵥ hadamard s y - r₀ i) =
        fun y => dotCLM (hadamard s (a i)) y - r₀ i := by
      ext y
      rw [dotCLM_apply]
      unfold dotProduct hadamard
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfun]
    exact (dotCLM (hadamard s (a i))).hasFDerivAt.sub_const (r₀ i)
  have hterm : ∀ i : Fin R,
      HasFDerivAt (fun y => w i * p i * (a i ⬝ᵥ hadamard s y - r₀ i) ^ 2)
        ((2 * (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i))) • dotCLM (hadamard s (a i))) x := by
    intro i
    have hsq := ((hrow i).pow 2).const_mul (w i * p i)
    have hclm :
        (w i * p i) •
            (((2 : ℕ) • (a i ⬝ᵥ hadamard s x - r₀ i) ^ (2 - 1)) •
              dotCLM (hadamard s (a i))) =
          (2 * (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i))) • dotCLM (hadamard s (a i)) := by
      ext v
      simp [dotCLM_apply]
      ring
    exact hclm ▸ hsq
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin R))) (fun i _ => hterm i)
  have hclm :
      (∑ i : Fin R,
          (2 * (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i))) • dotCLM (hadamard s (a i))) =
        dotCLM (rank1NaiveGrad a w p r₀ s x) := by
    ext v
    have hlhs :
        (∑ i : Fin R,
            (2 * (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i))) • dotCLM (hadamard s (a i))) v =
          ∑ i : Fin R,
            (2 * (w i * p i * (a i ⬝ᵥ hadamard s x - r₀ i))) * (hadamard s (a i) ⬝ᵥ v) := by
      simp [dotCLM_apply]
    rw [hlhs, dotCLM_apply]
    simp only [rank1NaiveGrad, dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  exact hclm ▸ hsum

/-- Genuine Fréchet derivative of the packed `Rank1Batch` SYRK/GEMM quadratic energy `Q_batch(x)`. -/
theorem rank1BatchEnergy_hasFDerivAt {R D : ℕ}
    (a : Fin R → Fin D → ℝ) (w p r₀ : Fin R → ℝ) (s x : Fin D → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) :
    HasFDerivAt (rank1BatchEnergy a w p r₀ s) (dotCLM (rank1BatchGrad a w p r₀ s x)) x := by
  have heq : rank1BatchEnergy a w p r₀ s = rank1NaiveEnergy a w p r₀ s :=
    funext fun y => (rank1NaiveEnergy_eq_batchEnergy a w p r₀ s y hw hp).symm
  rw [heq, ← rank1NaiveGrad_eq_batchGrad a w p r₀ s x hw hp]
  exact rank1NaiveEnergy_hasFDerivAt a w p r₀ s x

/-- `BatchPrec::ExpAffine` weight-precision square factorization:
`w_i / exp(η_i)² = (√w_i * exp(-η_i))²`. -/
theorem expAffine_weight_prec_sq {R Q : ℕ}
    (w c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ)
    (i : Fin R) (hwi : 0 ≤ w i) :
    w i * expAffinePrec c₀ W z i =
      (Real.sqrt (w i) * Real.exp (-(expAffineEta c₀ W z i))) ^ 2 := by
  unfold expAffinePrec
  rw [mul_pow, Real.sq_sqrt hwi, Real.exp_neg, inv_pow, one_div]

/-- `BatchPrec::ExpAffine` log-normalizer `gemv_t` identity:
`∑ i, -(rank_i * (c₀_i + (W *ᵥ z)_i)) = -(rank · c₀) - (Wᵀ *ᵥ rank) · z`. -/
theorem expAffineLogNorm_eq_gemv_t {R Q : ℕ}
    (rank c₀ : Fin R → ℝ) (W : Matrix (Fin R) (Fin Q) ℝ) (z : Fin Q → ℝ) :
    expAffineLogNorm rank c₀ W z = -(rank ⬝ᵥ c₀) - (Wᵀ *ᵥ rank) ⬝ᵥ z := by
  unfold expAffineLogNorm expAffineEta
  have h1 : ∑ i : Fin R, -(rank i * (c₀ i + (W *ᵥ z) i)) =
      -(∑ i : Fin R, rank i * c₀ i) - ∑ i : Fin R, rank i * (W *ᵥ z) i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have h2 : ∑ i : Fin R, rank i * (W *ᵥ z) i = (Wᵀ *ᵥ rank) ⬝ᵥ z := by
    change rank ⬝ᵥ (W *ᵥ z) = (Wᵀ *ᵥ rank) ⬝ᵥ z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h2]
  rfl

/-- General `gemv_t` chain-rule pullback for `BatchPrec::ExpAffine`: if `L(η)` has gradient `g_η`
at `η = c₀ + W *ᵥ z`, then `z ↦ L(c₀ + W *ᵥ z)` has exact gradient `Wᵀ *ᵥ g_η`. -/
theorem expAffine_chain_rule_gemv_t {R Q : ℕ}
    {L : (Fin R → ℝ) → ℝ} {c₀ : Fin R → ℝ} {W : Matrix (Fin R) (Fin Q) ℝ}
    {z : Fin Q → ℝ} {g_η : Fin R → ℝ}
    (hL : HasFDerivAt L (dotCLM g_η) (expAffineEta c₀ W z)) :
    HasFDerivAt (fun u => L (expAffineEta c₀ W u)) (dotCLM (Wᵀ *ᵥ g_η)) z := by
  have heta :
      HasFDerivAt (expAffineEta c₀ W) (Matrix.toLin' W).toContinuousLinearMap z := by
    have hfun : expAffineEta c₀ W = fun u => c₀ + (Matrix.toLin' W).toContinuousLinearMap u := by
      ext u i
      rfl
    rw [hfun]
    simpa using (hasFDerivAt_const c₀ z).add (Matrix.toLin' W).toContinuousLinearMap.hasFDerivAt
  have hcomp := hL.comp z heta
  rwa [dotCLM_comp_toLin] at hcomp

/-- Exact full `BatchPrec::ExpAffine` `z`-gradient via `gemv_t`: differentiating
`z ↦ -(1/2) Q_naive(x; expAffinePrec(z)) + expAffineLogNorm(z)` produces exact gradient
`Wᵀ *ᵥ (fun i => w_i p_i(z) (a_i · (s ⊙ x) - r₀_i)² - rank_i)`. -/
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
  let L : (Fin R → ℝ) → ℝ := fun η =>
    ∑ i : Fin R,
      (-(1 / 2 : ℝ) * (w i * (1 / (Real.exp (η i)) ^ 2) * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2) -
        rank i * η i)
  have hfun :
      (fun u =>
        -(1 / 2 : ℝ) * rank1NaiveEnergy a w (expAffinePrec c₀ W u) r₀ s x +
          expAffineLogNorm rank c₀ W u) =
      fun u => L (expAffineEta c₀ W u) := by
    ext u
    simp only [L, rank1NaiveEnergy, expAffinePrec, expAffineLogNorm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  have hL :
      HasFDerivAt L
        (dotCLM (fun i =>
          w i * expAffinePrec c₀ W z i * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2 - rank i))
        (expAffineEta c₀ W z) := by
    have hterm : ∀ i : Fin R,
        HasFDerivAt
          (fun η : Fin R → ℝ =>
            -(1 / 2 : ℝ) * (w i * (1 / (Real.exp (η i)) ^ 2) * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2) -
              rank i * η i)
          ((w i * expAffinePrec c₀ W z i * (a i ⬝ᵥ hadamard s x - r₀ i) ^ 2 - rank i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) i)
          (expAffineEta c₀ W z) := by
      intro i
      let r := a i ⬝ᵥ hadamard s x - r₀ i
      have h1d :
          HasDerivAt
            (fun t : ℝ => -(1 / 2 : ℝ) * (w i * (1 / (Real.exp t) ^ 2) * r ^ 2) - rank i * t)
            (w i * (1 / (Real.exp (expAffineEta c₀ W z i)) ^ 2) * r ^ 2 - rank i)
            (expAffineEta c₀ W z i) := by
        have hrew :
            (fun t : ℝ => -(1 / 2 : ℝ) * (w i * (1 / (Real.exp t) ^ 2) * r ^ 2) - rank i * t) =
            fun t : ℝ => (-(1 / 2 : ℝ) * w i * r ^ 2) * Real.exp (-2 * t) - rank i * t := by
          ext t
          have hexp : Real.exp (-2 * t) = 1 / (Real.exp t) ^ 2 := by
            rw [show -2 * t = -(2 * t) by ring, Real.exp_neg,
              show 2 * t = (2 : ℕ) * t by norm_num, Real.exp_natCast_mul, one_div]
          rw [hexp]
          ring
        rw [hrew]
        have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) (expAffineEta c₀ W z i) := by
          simpa using (hasDerivAt_id (expAffineEta c₀ W z i)).const_mul (-2 : ℝ)
        have hexpd :
            HasDerivAt (fun t : ℝ => Real.exp (-2 * t))
              (Real.exp (-2 * expAffineEta c₀ W z i) * (-2)) (expAffineEta c₀ W z i) :=
          (Real.hasDerivAt_exp _).comp _ hlin
        have h1 := hexpd.const_mul (-(1 / 2 : ℝ) * w i * r ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => rank i * t) (rank i) (expAffineEta c₀ W z i) := by
          simpa using (hasDerivAt_id (expAffineEta c₀ W z i)).const_mul (rank i)
        have hsub := h1.sub h2
        have hval :
            (-(1 / 2 : ℝ) * w i * r ^ 2) * (Real.exp (-2 * expAffineEta c₀ W z i) * (-2)) - rank i =
              w i * (1 / (Real.exp (expAffineEta c₀ W z i)) ^ 2) * r ^ 2 - rank i := by
          have hexp : Real.exp (-2 * expAffineEta c₀ W z i) =
              1 / (Real.exp (expAffineEta c₀ W z i)) ^ 2 := by
            rw [show -2 * expAffineEta c₀ W z i = -(2 * expAffineEta c₀ W z i) by ring,
              Real.exp_neg, show 2 * expAffineEta c₀ W z i = (2 : ℕ) * expAffineEta c₀ W z i by norm_num,
              Real.exp_natCast_mul, one_div]
          rw [hexp]
          ring
        exact hval ▸ hsub
      have hcomp := h1d.comp_hasFDerivAt (expAffineEta c₀ W z)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) i).hasFDerivAt
      exact hcomp
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin R))) (fun i _ => hterm i)
    simpa [L, dotCLM] using hsum
  exact expAffine_chain_rule_gemv_t hL

/-- Measure-level `SoundRewrite` equivalence: replacing naive per-row accumulation with packed
`Rank1Batch` SYRK/GEMM accumulation induces the exact same target measure. -/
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
  have hfun : rank1NaiveLogDensity a w p r₀ s c = rank1BatchLogDensity a w p r₀ s c := by
    ext x
    unfold rank1NaiveLogDensity rank1BatchLogDensity
    rw [rank1NaiveEnergy_eq_batchEnergy a w p r₀ s x hw hp]
  rw [hfun]
  exact ⟨rfl, SoundRewrite.refl _⟩

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

/-- Concrete `K = 1, P = 1` end-to-end IFT & Newton–Armijo witness for `F(y, θ) = y² - θ = 0`
at `θ₀ = ![4]`, `y* = ![2]`: genuinely satisfies all `HasFDerivAt` hypotheses of
`ift_vjp_identity_local` (with `yStar θ = ![√(max 0 (θ 0))]`), verifying exact derivative `1/4`,
exact VJP `g_y / 4`, and strict Newton–Armijo descent `-25 < 0` for residual `r = ![5]` (i.e.
`F(![3], ![4]) = ![5]`). -/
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
  dsimp only
  let F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ => (p.1 0) ^ 2 - p.2 0
  let yStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun θ _ => Real.sqrt (max 0 (θ 0))
  let θ₀ : Fin 1 → ℝ := ![4]
  let J_y : Matrix (Fin 1) (Fin 1) ℝ := !![4]
  let J_θ : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let D_yStar : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 4]
  have hy0 : yStar θ₀ 0 = 2 := by
    simp only [yStar, θ₀, Matrix.cons_val_zero]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hF : HasFDerivAt F (iftBlockCLM J_y J_θ) (yStar θ₀, θ₀) := by
    have hpi : iftBlockCLM J_y J_θ =
        ContinuousLinearMap.pi (fun i =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
            (iftBlockCLM J_y J_θ)) := by
      ext <;> rfl
    rw [hpi, hasFDerivAt_pi]
    intro i
    fin_cases i
    have hp1 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) (yStar θ₀, θ₀) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp
        (yStar θ₀, θ₀) hasFDerivAt_fst
    have hp2 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.2 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) (yStar θ₀, θ₀) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp
        (yStar θ₀, θ₀) hasFDerivAt_snd
    have hsub := (hp1.pow 2).sub hp2
    have hclm :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
            (iftBlockCLM J_y J_θ)) =
          ((2 : ℕ) • (yStar θ₀ 0) ^ (2 - 1)) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
                (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) -
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
              (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dy, dθ⟩
      simp only [iftBlockCLM]
      change (J_y *ᵥ dy + J_θ *ᵥ dθ) 0 = ((2 : ℕ) • (yStar θ₀ 0) ^ (2 - 1)) * dy 0 - dθ 0
      rw [hy0]
      simp [J_y, J_θ, dotProduct]
      ring
    exact hclm ▸ hsub
  have hy : HasFDerivAt yStar (Matrix.toLin' D_yStar).toContinuousLinearMap θ₀ := by
    have hpi : (Matrix.toLin' D_yStar).toContinuousLinearMap =
        ContinuousLinearMap.pi (fun i =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
            (Matrix.toLin' D_yStar).toContinuousLinearMap) := by
      ext v i; rfl
    rw [hpi, hasFDerivAt_pi]
    intro i
    fin_cases i
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (4 : ℝ))) (4 : ℝ) :=
      Real.hasDerivAt_sqrt (by norm_num)
    have hmax_ev : (fun t : ℝ => Real.sqrt (max 0 t)) =ᶠ[𝓝 (4 : ℝ)] Real.sqrt := by
      filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 4)] with t ht
      rw [max_eq_right ht.le]
    have h1d : HasDerivAt (fun t : ℝ => Real.sqrt (max 0 t)) (1 / 4 : ℝ) (4 : ℝ) := by
      have h' := hsqrt.congr_of_eventuallyEq hmax_ev
      have hval : (1 : ℝ) / (2 * Real.sqrt (4 : ℝ)) = 1 / 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      exact hval ▸ h'
    have hcomp := h1d.comp_hasFDerivAt θ₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    have hclm :
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
            (Matrix.toLin' D_yStar).toContinuousLinearMap =
          (1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change (D_yStar *ᵥ v) 0 = (1 / 4 : ℝ) * v 0
      simp [D_yStar, Matrix.mulVec, dotProduct]
    exact hclm ▸ hcomp
  have hroot_loc : (fun θ => F (yStar θ, θ)) =ᶠ[𝓝 θ₀] fun _ => (0 : Fin 1 → ℝ) := by
    have hcont : Continuous (fun θ : Fin 1 → ℝ => θ 0) := continuous_apply 0
    have hopen : IsOpen {θ : Fin 1 → ℝ | (0 : ℝ) < θ 0} := isOpen_lt continuous_const hcont
    have hmem : θ₀ ∈ {θ : Fin 1 → ℝ | (0 : ℝ) < θ 0} := by
      simp [θ₀]
    filter_upwards [hopen.mem_nhds hmem] with θ hθ
    ext i
    fin_cases i
    simp only [F, yStar, Pi.zero_apply]
    rw [max_eq_right (le_of_lt hθ), Real.sq_sqrt (le_of_lt hθ), sub_self]
  have hdet : J_y.det = 4 := by
    simp [J_y]
  have hJy : IsUnit J_y.det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have htan : J_y * D_yStar + J_θ = 0 :=
    ift_forward_tangent_eq_local hroot_loc hF hy
  have hvjp : D_yStarᵀ *ᵥ g_y = iftVjp J_y J_θ g_y :=
    ift_vjp_identity_local hroot_loc hF hy hJy g_y
  have hval : iftVjp J_y J_θ g_y 0 = g_y 0 / 4 := by
    rw [← hvjp]
    simp [D_yStar, Matrix.mulVec, dotProduct]
    ring
  have hdesc :
      (J_yᵀ *ᵥ (![5] : Fin 1 → ℝ)) ⬝ᵥ newtonStep J_y ![5] = -25 := by
    rw [newton_armijo_directional_deriv hJy ![5]]
    simp [dotProduct]
    norm_num
  exact ⟨hF, hy, hJy, htan, hvjp, hval, hdesc, by linarith⟩

/-- Concrete BDF1/BDF2 vs BDF3 stability witness: at `z = -10`, BDF1 has amplification `1/11 < 1`
and every BDF2 root has `‖ζ‖ < 1`, whereas BDF3 admits an unstable root `‖ζ‖ > 1` in the open
left half-plane. -/
theorem witness_bdf2_vs_bdf3_stability :
    ‖bdf1Amplification (-10 : ℂ)‖ = 1 / 11 ∧
      (∀ ζ : ℂ, bdf2CharPoly (-10 : ℂ) ζ = 0 → ‖ζ‖ < 1) ∧
      (∃ z ζ : ℂ, z.re < 0 ∧ bdf3CharPoly z ζ = 0 ∧ 1 < ‖ζ‖) := by
  refine ⟨?_, fun ζ hζ => bdf2_strict_damping (by simp) hζ, bdf3_not_A_stable⟩
  unfold bdf1Amplification
  have h : (1 : ℂ) - (-10 : ℂ) = (11 : ℂ) := by norm_num
  rw [h, norm_div, norm_one, Complex.norm_ofNat]

/-- Concrete Otsu `n = 20` unimodal vs bimodal separation witness with positive-affine invariance. -/
theorem witness_otsu_unimodal_vs_bimodal :
    (∀ k : ℕ, (hk1 : 1 ≤ k) → (hkn : k < 20) →
        otsuEtaSq otsuUnimodal20 k < 85 / 100 ∧
          otsuValleyGap otsuUnimodal20 k hk1 hkn < 80 / 100) ∧
      (85 / 100 < otsuEtaSq otsuBimodal20 10 ∧
        80 / 100 < otsuValleyGap otsuBimodal20 10 (by omega) (by omega)) ∧
      otsuEtaSq (fun i => 3 * otsuBimodal20 i + 7) 10 = otsuEtaSq otsuBimodal20 10 := by
  obtain ⟨hη, hgap⟩ := otsu_bimodal_n20_above_thresholds
  refine ⟨fun k hk1 hkn => otsu_equispaced_n20_below_thresholds hk1 hkn,
    ⟨by linarith, by linarith⟩,
    otsuEtaSq_affine_invariant otsuBimodal20 (by omega) (by omega) (by norm_num) 7⟩

/-- Concrete `R = 2, D = 2` `Rank1Batch` SYRK/GEMM equivalence, PSD, gradient, and `SoundRewrite`
witness. -/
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
  dsimp only
  let a : Fin 2 → Fin 2 → ℝ := ![ ![1, 2], ![-1, 3] ]
  let w : Fin 2 → ℝ := ![2, 3]
  let p : Fin 2 → ℝ := ![4, 1]
  let r₀ : Fin 2 → ℝ := ![1, -2]
  let s : Fin 2 → ℝ := ![2, 1 / 2]
  let x : Fin 2 → ℝ := ![1, 4]
  have hw : ∀ i : Fin 2, 0 ≤ w i := by
    intro i; fin_cases i <;> norm_num [w]
  have hp : ∀ i : Fin 2, 0 ≤ p i := by
    intro i; fin_cases i <;> norm_num [p]
  have hgram : rank1BatchGram a w p = !![11, 7; 7, 59] := by
    rw [rank1BatchGram_eq_sum_outer a w p hw hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, w, p, Fin.sum_univ_two, Matrix.vecMulVec_apply] <;> norm_num
  have hval : rank1NaiveEnergy a w p r₀ s x = 308 := by
    unfold rank1NaiveEnergy dotProduct hadamard
    simp [a, w, p, r₀, s, x, Fin.sum_univ_two]
    norm_num
  exact ⟨rank1BatchGram_posSemidef a w p, hgram,
    rank1NaiveEnergy_eq_batchEnergy a w p r₀ s x hw hp, hval,
    rank1NaiveGrad_eq_batchGrad a w p r₀ s x hw hp,
    (rank1Batch_soundRewrite base a w p r₀ s 0 hw hp).2⟩

end NumenomicsPPL

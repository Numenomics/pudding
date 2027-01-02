import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DistributionsV010
import NumenomicsPPL.KroneckerGpV010
import NumenomicsPPL.SoundRewrite

/-!
# `NumenomicsPPL.V011CirculantSkewT` — Circulant Spectral Whitening, Periodic FAHMC, and Skew-t Proposals

Formalizes exact algebraic, measure-theoretic, and analytic properties for two promoted
inference methods:

## Section 1 — Exact 1D & 2D Circulant-Embedding Spectral Whitening & Periodic FAHMC
* Orthogonal spectral covariance `circulantCov Q lam = Q * diagonal lam * Qᵀ`,
  square-root factor `circulantSqrtFactor Q lam = Q * diagonal (√lam)`, and embedded
  whitening map `circulantWhiteningMap P Q lam = P * circulantSqrtFactor Q lam`:
  strict positive definiteness (`circulantCov_posDef`), exact inverse, determinant,
  log-determinant, covariance parity `A * Aᵀ = P * C * Pᵀ = K`, and exact adjoint-gradient
  pullback `(A *ᵥ w) ⬝ᵥ g = w ⬝ᵥ (Aᵀ *ᵥ g)`.
* Measure-theoretic Gaussian pushforward (`gauss_linear_pushforward_of_gram`,
  `circulantWhitening_pushforward_gauss`) and `SoundRewrite` posterior equivalence
  (`circulantWhitening_posterior_soundRewrite`) for arbitrary measurable likelihoods and
  arbitrary embedding dimensions `D ≤ M` (both periodic `M = D` and padded `M > D`).
* 2D separable BCCB/BTTB tensor-product embedding (`circulantEmbed2D_posDef`,
  `circulantWhitening2D_mul_transpose`, `circulantWhitening2D_cov_parity`,
  `circulantWhitening2D_adjoint`).
* Periodic Fourier-accelerated HMC preconditioning (`M = D`, `P = 1`): exact diagonal Gram
  matrix (`periodicWhitening_gram_diagonal`), strict SPD of Fourier-space mass
  `M_w = 1 + hBar • diagonal lam`, exact congruence `Aᵀ * (C⁻¹ + hBar • 1) * A = M_w`
  (`fahmc_mass_congruence`), quadratic energy equality, and diagonal inverse.
* Negative controls: every prefix projection of a circulant matrix is Toeplitz
  (`circulant_prefix_isToeplitz`), an explicit `3 × 3` non-Toeplitz irregular-grid covariance
  admits no circulant embedding (`nonToeplitz_not_circulant_embeddable`), and a concrete
  `D = 2, M = 4` real-DFT padded circulant embedding has a nonzero off-diagonal entry in
  `Aᵀ * A` (`paddedWhitening_gram_not_diagonal`).

## Section 2 — Student-t-Dominated 3rd-Order Skewness Edgeworth Proposal
* Reflection-symmetric skew tilt `skewTilt δ g u = δ + 2 (1 - δ) σ(2 (1 - δ)⁻¹ g(u))`
  and tilted density `skewDensity t δ g u = t u * skewTilt δ g u` with damped cubic jet
  `dampedCubicJet c3 γ u = c3 u / (1 + γ (u ⬝ᵥ u))`:
  exact reflection symmetry (`skewSigmoid_reflect`, `skewTilt_reflect`), oddness of the
  damped cubic jet (`dampedCubicJet_odd`), strict positivity, and heavy-tail dominance
  envelope `δ * t u ≤ skewDensity t δ g u ≤ (2 - δ) * t u`.
* Exact dimension-free normalization in arbitrary dimension `d` without numerical
  normalizers (`skewDensity_integrable`, `skewDensity_integral_eq`,
  `skewDensity_integral_eq_one`, `skewDensity_lintegral_eq_one`).
* Importance-sampling weight envelope (`skewImportanceWeight_le`) and finite second-moment
  preservation with factor `1 / δ` (`skewImportanceWeight_sq_bound`).
* Exact `O(1)` rejection-free sign-flip sampling law (`skewSignFlipKeepProb_bounds_and_compl`,
  `skewSignFlip_expectation_eq`).
* Exact 3rd-order mode jet match at the origin: value `1` / log `0` (`skewTilt1D_zero`),
  1st derivative cancellation (`hasDerivAt_log_skewTilt1D_zero`), vanishing 2nd derivative
  preserving mode curvature (`dampedCubic_log_skewTilt_second_deriv_zero`), exact 3rd
  derivative `6 c` (`dampedCubic_log_skewTilt_third_deriv_eq`), and `O(s^5)` Taylor remainder
  in 1D and along arbitrary `d`-dimensional rays (`dampedCubic_log_skewTilt_isBigO_pow_five`,
  `dampedCubicJet_log_skewTilt_ray_isBigO_pow_five`).
* Negative control for naive polynomial Edgeworth (`naiveEdgeworth_negative_of_ne_zero`,
  `naiveEdgeworth_witness_neg`) and concrete multivariate Student-t evenness/positivity plus
  a normalized 1D Cauchy (`ν = 1`) non-vacuity witness (`mvStudentTPdf_even_and_pos`,
  `mvStudentT_skewDensity_cauchy_witness`).
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped BigOperators ENNReal Kronecker MatrixOrder

namespace NumenomicsPPL

/-! ## Section 1: Exact 1D & 2D Circulant-Embedding Spectral Whitening & Periodic FAHMC -/

/-- Orthogonal spectral covariance matrix `C = Q * diagonal lam * Qᵀ`. -/
def circulantCov {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Q * diagonal lam * Qᵀ

/-- Orthogonal spectral square-root factor `Q * diagonal (fun k => √(lam k))`. -/
def circulantSqrtFactor {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Q * diagonal (fun k => Real.sqrt (lam k))

/-- Embedded spectral whitening map `A = P * Q * diagonal (fun k => √(lam k))`. -/
def circulantWhiteningMap {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin D) (Fin M) ℝ :=
  P * circulantSqrtFactor Q lam

/-- 2D separable BCCB spectral covariance `(Q₁ ⊗ₖ Q₂) * diagonal lam * (Q₁ ⊗ₖ Q₂)ᵀ`. -/
def circulantEmbed2DCov {M₁ M₂ : ℕ}
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) :
    Matrix (Fin M₁ × Fin M₂) (Fin M₁ × Fin M₂) ℝ :=
  (Q₁ ⊗ₖ Q₂) * diagonal lam * (Q₁ ⊗ₖ Q₂)ᵀ

/-- 2D embedded BTTB spectral whitening map
`A₂ = (P₁ ⊗ₖ P₂) * ((Q₁ ⊗ₖ Q₂) * diagonal (fun p => √(lam p)))`. -/
def circulantWhitening2DMap {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) :
    Matrix (Fin D₁ × Fin D₂) (Fin M₁ × Fin M₂) ℝ :=
  (P₁ ⊗ₖ P₂) * ((Q₁ ⊗ₖ Q₂) * diagonal (fun p => Real.sqrt (lam p)))

/-- Diagonal Fourier-space mass matrix `M_w = 1 + hBar • diagonal lam` for periodic FAHMC. -/
def fahmcFourierMass {M : ℕ} (lam : Fin M → ℝ) (hBar : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 + hBar • diagonal lam

/-- Field-space Hessian-preconditioned mass matrix `M_f = C⁻¹ + hBar • 1` for periodic FAHMC. -/
def fahmcFieldMass {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (hBar : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  C⁻¹ + hBar • 1

/-- Toeplitz stationarity predicate: `K i j` depends only on the signed lag `i - j`. -/
def IsToeplitz {D : ℕ} (K : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i j i' j' : Fin D, (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → K i j = K i' j'

/-- Circulant periodicity predicate: `C i j` depends only on `(i - j) mod M`. -/
def IsCirculant {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ i j i' j' : Fin M,
    ((i : ℕ) + M - (j : ℕ)) % M = ((i' : ℕ) + M - (j' : ℕ)) % M → C i j = C i' j'

/-- Prefix coordinate projection `Fin D ← Fin M` (`D ≤ M`), selecting the first `D` coordinates. -/
def prefixProj (D M : ℕ) (_hDM : D ≤ M) : Matrix (Fin D) (Fin M) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Concrete `3 × 3` non-Toeplitz covariance matrix representing an irregular spatial grid. -/
def irregularGridCov3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, (1 / 2 : ℝ), (1 / 8 : ℝ);
     (1 / 2 : ℝ), 1, (1 / 4 : ℝ);
     (1 / 8 : ℝ), (1 / 4 : ℝ), 1]

/-- Exact `4 × 4` real orthonormal discrete Fourier basis matrix. -/
def realDft4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 1 / Real.sqrt 2, (1 / 2 : ℝ), 0;
     (1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 1 / Real.sqrt 2;
     (1 / 2 : ℝ), -(1 / Real.sqrt 2), (1 / 2 : ℝ), 0;
     (1 / 2 : ℝ), 0, -(1 / 2 : ℝ), -(1 / Real.sqrt 2)]

/-- Strictly positive eigenvalues `(3, 2, 1, 2)` for the concrete `M = 4` circulant covariance. -/
def circulantLam4 : Fin 4 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 2

theorem circulantCov_symm {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    (circulantCov Q lam)ᵀ = circulantCov Q lam := by
  unfold circulantCov
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem circulantCov_posDef {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantCov Q lam).PosDef := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (circulantCov Q lam)ᴴ = circulantCov Q lam
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact circulantCov_symm Q lam
  · intro x hx
    set z := Qᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      calc
        x = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ x := (one_mulVec x).symm
        _ = (Q * Qᵀ) *ᵥ x := by rw [hQQ]
        _ = Q *ᵥ z := by rw [mulVec_mulVec]
        _ = Q *ᵥ 0 := by rw [hz0]
        _ = 0 := mulVec_zero Q
    have hquad : star x ⬝ᵥ (circulantCov Q lam) *ᵥ x = ∑ k : Fin M, lam k * (z k) ^ 2 := by
      simp only [star_trivial, circulantCov]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec]
      change z ⬝ᵥ (diagonal lam *ᵥ z) = _
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hquad]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, z k₀ ≠ 0 := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hlam k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hlam k₀) (sq_pos_of_ne_zero hk₀)⟩

theorem circulantCov_inv {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantCov Q lam)⁻¹ = Q * diagonal (fun k => (lam k)⁻¹) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  apply Matrix.inv_eq_right_inv
  calc
    circulantCov Q lam * (Q * diagonal (fun k => (lam k)⁻¹) * Qᵀ)
        = Q * diagonal lam * (Qᵀ * Q) * diagonal (fun k => (lam k)⁻¹) * Qᵀ := by
          simp only [circulantCov, Matrix.mul_assoc]
    _ = Q * (diagonal lam * diagonal (fun k => (lam k)⁻¹)) * Qᵀ := by
          rw [hQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Q * 1 * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun k => lam k * (lam k)⁻¹) = fun _ => (1 : ℝ) := by
            funext k; exact mul_inv_cancel₀ (hlam k).ne'
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hQQ]

theorem circulantCov_det {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hQ : Qᵀ * Q = 1) :
    (circulantCov Q lam).det = ∏ k : Fin M, lam k := by
  have hQ_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  unfold circulantCov
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  calc
    Q.det * (∏ k : Fin M, lam k) * Q.det = Q.det ^ 2 * ∏ k : Fin M, lam k := by ring
    _ = ∏ k : Fin M, lam k := by rw [hQ_sq, one_mul]

theorem circulantCov_logDet {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    Real.log (circulantCov Q lam).det = ∑ k : Fin M, Real.log (lam k) := by
  rw [circulantCov_det Q lam hQ, Real.log_prod fun k _ => (hlam k).ne']

theorem circulantSqrtFactor_mul_transpose {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    circulantSqrtFactor Q lam * (circulantSqrtFactor Q lam)ᵀ = circulantCov Q lam := by
  unfold circulantSqrtFactor circulantCov
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
  have hsq : (fun k => Real.sqrt (lam k) * Real.sqrt (lam k)) = lam := by
    funext k; exact Real.mul_self_sqrt (hlam k)
  rw [hsq, ← Matrix.mul_assoc]

theorem circulantSqrtFactor_quadForm {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    (circulantSqrtFactor Q lam *ᵥ w) ⬝ᵥ
        ((circulantCov Q lam)⁻¹ *ᵥ (circulantSqrtFactor Q lam *ᵥ w)) = w ⬝ᵥ w := by
  rw [circulantCov_inv Q lam hQ hlam]
  set D := diagonal (fun k => Real.sqrt (lam k))
  set Dinv := diagonal (fun k => (lam k)⁻¹)
  have hmid : (circulantSqrtFactor Q lam)ᵀ * (Q * Dinv * Qᵀ) * circulantSqrtFactor Q lam = 1 := by
    unfold circulantSqrtFactor
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      D * Qᵀ * (Q * Dinv * Qᵀ) * (Q * D)
          = D * (Qᵀ * Q) * Dinv * (Qᵀ * Q) * D := by simp only [Matrix.mul_assoc]
      _ = (D * Dinv) * D := by rw [hQ, Matrix.mul_one, Matrix.mul_one]
      _ = diagonal (fun k => Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)) := by
            simp only [D, Dinv, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun k => Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)) = fun _ => 1 := by
              funext k
              have hk : 0 < lam k := hlam k
              calc
                Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)
                    = (Real.sqrt (lam k) * Real.sqrt (lam k)) * (lam k)⁻¹ := by ring
                _ = lam k * (lam k)⁻¹ := by rw [Real.mul_self_sqrt hk.le]
                _ = 1 := mul_inv_cancel₀ hk.ne'
            rw [h1, Matrix.diagonal_one]
  calc
    (circulantSqrtFactor Q lam *ᵥ w) ⬝ᵥ ((Q * Dinv * Qᵀ) *ᵥ (circulantSqrtFactor Q lam *ᵥ w))
        = w ⬝ᵥ (((circulantSqrtFactor Q lam)ᵀ * (Q * Dinv * Qᵀ) * circulantSqrtFactor Q lam) *ᵥ w) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
            mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = w ⬝ᵥ w := by rw [hmid, one_mulVec]

theorem circulantSqrtFactor_logPdf_jacobian {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    DenseGp.logPdf (circulantCov Q lam) (circulantSqrtFactor Q lam *ᵥ w) +
        Real.log |(circulantSqrtFactor Q lam).det| =
      DenseGp.logPdf (1 : Matrix (Fin M) (Fin M) ℝ) w := by
  have hdet_abs : |(circulantSqrtFactor Q lam).det| = ∏ k : Fin M, Real.sqrt (lam k) := by
    unfold circulantSqrtFactor
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, orthogonal_det_abs_eq_one hQ, one_mul,
      abs_of_pos (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (hlam k))]
  have hlog_det : Real.log |(circulantSqrtFactor Q lam).det| =
      Real.log (circulantCov Q lam).det / 2 := by
    rw [hdet_abs, circulantCov_logDet Q lam hQ hlam,
      Real.log_prod fun k _ => (Real.sqrt_pos.mpr (hlam k)).ne']
    simp_rw [Real.log_sqrt (hlam _).le]
    rw [Finset.sum_div]
  unfold DenseGp.logPdf
  rw [circulantSqrtFactor_quadForm Q lam hQ hlam w, hlog_det]
  simp only [Matrix.det_one, Real.log_one, inv_one, one_mulVec]
  ring

theorem circulantWhiteningMap_mul_transpose {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    circulantWhiteningMap P Q lam * (circulantWhiteningMap P Q lam)ᵀ =
      P * circulantCov Q lam * Pᵀ := by
  unfold circulantWhiteningMap
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circulantSqrtFactor Q lam),
    circulantSqrtFactor_mul_transpose Q lam hlam, Matrix.mul_assoc]

/-- Exact Cholesky covariance parity without `O(D³)` factorization: whenever the embedded
circulant covariance projects to `K` (`P * C * Pᵀ = K`), the spectral whitening map satisfies
`A * Aᵀ = K`. -/
theorem circulantWhiteningMap_cov_parity {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hproj : P * circulantCov Q lam * Pᵀ = K) :
    circulantWhiteningMap P Q lam * (circulantWhiteningMap P Q lam)ᵀ = K := by
  rw [circulantWhiteningMap_mul_transpose P Q lam hlam, hproj]

/-- Exact adjoint-gradient identity: `⟪A w, g⟫ = ⟪w, Aᵀ g⟫`. -/
theorem circulantWhiteningMap_adjoint {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (w : Fin M → ℝ) (g : Fin D → ℝ) :
    (circulantWhiteningMap P Q lam *ᵥ w) ⬝ᵥ g =
      w ⬝ᵥ ((circulantWhiteningMap P Q lam)ᵀ *ᵥ g) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Factored reverse-mode pullback for `A = P * Q * diagonal (√lam)`:
`Aᵀ *ᵥ g = diagonal (√lam) *ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ g))`. -/
theorem circulantWhiteningMap_pullback_factor {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (g : Fin D → ℝ) :
    (circulantWhiteningMap P Q lam)ᵀ *ᵥ g =
      diagonal (fun k => Real.sqrt (lam k)) *ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ g)) := by
  unfold circulantWhiteningMap circulantSqrtFactor
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← mulVec_mulVec, ← mulVec_mulVec]

/-! ### Measure-Theoretic Gaussian Pushforward & `SoundRewrite` for Arbitrary `D ≤ M` -/

private lemma denseGp_pdf_one_eq_stdGauss (n : ℕ) (w : Fin n → ℝ) :
    DenseGp.pdf (1 : Matrix (Fin n) (Fin n) ℝ) w =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq w)) := by
  unfold DenseGp.pdf DenseGp.logPdf euclidNormSq
  simp only [Matrix.det_one, Real.log_one, zero_div, sub_zero, inv_one, one_mulVec]
  congr 1
  rw [Real.exp_sub, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hdot : w ⬝ᵥ w = ∑ i : Fin n, (w i) ^ 2 := by
    simp only [dotProduct, sq]
  rw [hdot, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma stdGaussMeasure_eq_denseGp_one (n : ℕ) :
    stdGaussMeasure n =
      (volume : Measure (Fin n → ℝ)).withDensity (DenseGp.pdf (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  unfold stdGaussMeasure
  congr 1
  funext w
  exact (denseGp_pdf_one_eq_stdGauss n w).symm

private lemma prefixProj_mulVec_apply {D M : ℕ} (hDM : D ≤ M) (z : Fin M → ℝ) (i : Fin D) :
    (prefixProj D M hDM *ᵥ z) i = z (Fin.castLE hDM i) := by
  simp only [mulVec, dotProduct, prefixProj, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.castLE hDM i)]
  · simp
  · intro j _ hne
    have hne_val : (i : ℕ) ≠ (j : ℕ) := by
      intro heq
      apply hne
      exact Fin.ext heq.symm
    simp [hne_val]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma stdGaussMeasure_map_prefixProj {D M : ℕ} (hDM : D ≤ M) :
    (stdGaussMeasure M).map (fun z : Fin M → ℝ => prefixProj D M hDM *ᵥ z) =
      stdGaussMeasure D := by
  have hDM_eq : D + (M - D) = M := Nat.add_sub_of_le hDM
  let pPred : Fin M → Prop := fun i => (i : ℕ) < D
  let eLeft : {i : Fin M // pPred i} ≃ Fin D :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun i => ⟨Fin.castLE hDM i, i.isLt⟩
      left_inv := fun ⟨⟨i, hi⟩, h⟩ => rfl
      right_inv := fun ⟨i, hi⟩ => rfl }
  let eRight : {i : Fin M // ¬ pPred i} ≃ Fin (M - D) :=
    { toFun := fun x => ⟨(x.1 : ℕ) - D, by have := x.1.isLt; have := x.2; dsimp [pPred] at this; omega⟩
      invFun := fun j => ⟨⟨D + j, by have := j.isLt; omega⟩, by dsimp [pPred]; omega⟩
      left_inv := fun ⟨⟨i, hi⟩, h⟩ => by
        dsimp [pPred] at h
        apply Subtype.ext
        exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨j, hj⟩ => Fin.ext (by dsimp; omega) }
  let eSplit : (Fin M → ℝ) ≃ᵐ (Fin D → ℝ) × (Fin (M - D) → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => ℝ) pPred).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) eLeft).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (M - D) => ℝ) eRight))
  let ePi : (Fin D → ℝ) × (Fin (M - D) → ℝ) ≃ᵐ (Fin M → ℝ) := eSplit.symm
  have hmp_split :
      MeasurePreserving eSplit
        (volume : Measure (Fin M → ℝ))
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin (M - D) → ℝ))) := by
    have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin M => ℝ) pPred
    have h2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin D => ℝ) eLeft).prod
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (M - D) => ℝ) eRight)
    exact h2.comp h1
  have hmp_ePi :
      MeasurePreserving ePi
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin (M - D) → ℝ)))
        (volume : Measure (Fin M → ℝ)) := hmp_split.symm
  have heSplit_fst : ∀ (z : Fin M → ℝ) (i : Fin D), (eSplit z).1 i = z (Fin.castLE hDM i) := by
    intro z i
    change ((MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) eLeft)
      (fun x : {k : Fin M // pPred k} => z x.1)) i = z (Fin.castLE hDM i)
    rw [MeasurableEquiv.coe_piCongrLeft]
    rfl
  have hproj_comp : ∀ p : (Fin D → ℝ) × (Fin (M - D) → ℝ),
      prefixProj D M hDM *ᵥ ePi p = p.1 := by
    intro p
    funext i
    rw [prefixProj_mulVec_apply hDM, ← heSplit_fst (ePi p) i]
    simp [ePi]
  have hdens_split : ∀ p : (Fin D → ℝ) × (Fin (M - D) → ℝ),
      DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ) (ePi p) =
        DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) p.1 *
          DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ) p.2 := by
    intro p
    rw [denseGp_pdf_one_eq_stdGauss, denseGp_pdf_one_eq_stdGauss, denseGp_pdf_one_eq_stdGauss,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hnorm : euclidNormSq (ePi p) = euclidNormSq p.1 + euclidNormSq p.2 := by
      unfold euclidNormSq
      set z := ePi p
      have hpart : ∑ i : Fin M, (z i) ^ 2 =
          (∑ x : {i : Fin M // pPred i}, (z x.1) ^ 2) +
            (∑ x : {i : Fin M // ¬ pPred i}, (z x.1) ^ 2) :=
        (Fintype.sum_subtype_add_sum_subtype pPred (fun i => (z i) ^ 2)).symm
      rw [hpart]
      have hleft : ∑ x : {i : Fin M // pPred i}, (z x.1) ^ 2 = ∑ i : Fin D, (p.1 i) ^ 2 := by
        refine Fintype.sum_equiv eLeft _ _ fun x => ?_
        have hx : (eSplit z).1 (eLeft x) = p.1 (eLeft x) := by
          simp [z, ePi]
        rw [← hx]
        change (z x.1) ^ 2 = ((MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) eLeft
          (fun y : {k : Fin M // pPred k} => z y.1)) (eLeft x)) ^ 2
        rw [MeasurableEquiv.coe_piCongrLeft]
        simp
      have hright : ∑ x : {i : Fin M // ¬ pPred i}, (z x.1) ^ 2 =
          ∑ j : Fin (M - D), (p.2 j) ^ 2 := by
        refine Fintype.sum_equiv eRight _ _ fun x => ?_
        have hx : (eSplit z).2 (eRight x) = p.2 (eRight x) := by
          simp [z, ePi]
        rw [← hx]
        change (z x.1) ^ 2 = ((MeasurableEquiv.piCongrLeft (fun _ : Fin (M - D) => ℝ) eRight
          (fun y : {k : Fin M // ¬ pPred k} => z y.1)) (eRight x)) ^ 2
        rw [MeasurableEquiv.coe_piCongrLeft]
        simp
      rw [hleft, hright]
    rw [hnorm]
    have hcast : (M : ℝ) = (D : ℝ) + ((M - D : ℕ) : ℝ) := by exact_mod_cast hDM_eq.symm
    have hpow : (2 * Real.pi) ^ (-(M : ℝ) / 2) =
        (2 * Real.pi) ^ (-(D : ℝ) / 2) * (2 * Real.pi) ^ (-((M - D : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), hcast]
      congr 1
      ring
    rw [hpow, mul_add, Real.exp_add]
    ring
  have hproj_meas : Measurable (fun z : Fin M → ℝ => prefixProj D M hDM *ᵥ z) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (prefixProj D M hDM))).measurable
  have hpdfM_meas : Measurable (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ)) := by
    have hsq : Measurable (euclidNormSq (K := M)) :=
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2
    have h : DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ) = fun w =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(M : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq w)) :=
      funext (denseGp_pdf_one_eq_stdGauss M)
    rw [h]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hsq)))
  have hpdfD_meas : Measurable (DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ)) := by
    have hsq : Measurable (euclidNormSq (K := D)) :=
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2
    have h : DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) = fun w =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(D : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq w)) :=
      funext (denseGp_pdf_one_eq_stdGauss D)
    rw [h]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hsq)))
  have hpdfR_meas : Measurable (DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ)) := by
    have hsq : Measurable (euclidNormSq (K := M - D)) :=
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2
    have h : DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ) = fun w =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-((M - D : ℕ) : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * euclidNormSq w)) :=
      funext (denseGp_pdf_one_eq_stdGauss (M - D))
    rw [h]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hsq)))
  rw [stdGaussMeasure_eq_denseGp_one M, stdGaussMeasure_eq_denseGp_one D]
  ext s hs
  rw [Measure.map_apply hproj_meas hs, withDensity_apply _ (hproj_meas hs),
    withDensity_apply _ hs, ← lintegral_indicator (hproj_meas hs), ← lintegral_indicator hs]
  rw [← hmp_ePi.map_eq, lintegral_map (hpdfM_meas.indicator (hproj_meas hs)) ePi.measurable]
  have hind : ∀ p : (Fin D → ℝ) × (Fin (M - D) → ℝ),
      ((fun z => prefixProj D M hDM *ᵥ z) ⁻¹' s).indicator
          (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ)) (ePi p) =
        s.indicator (DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ)) p.1 *
          DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ) p.2 := by
    intro p
    by_cases hp : p.1 ∈ s
    · have hp' : ePi p ∈ (fun z => prefixProj D M hDM *ᵥ z) ⁻¹' s := by
        simpa [hproj_comp p] using hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp, hdens_split p]
    · have hp' : ePi p ∉ (fun z => prefixProj D M hDM *ᵥ z) ⁻¹' s := by
        simpa [hproj_comp p] using hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp, zero_mul]
  simp_rw [hind]
  have hprod_meas : AEMeasurable
      (fun p : (Fin D → ℝ) × (Fin (M - D) → ℝ) =>
        s.indicator (DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ)) p.1 *
          DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ) p.2)
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin (M - D) → ℝ))) :=
    (((hpdfD_meas.indicator hs).comp measurable_fst).mul
      (hpdfR_meas.comp measurable_snd)).aemeasurable
  rw [lintegral_prod _ hprod_meas]
  simp_rw [lintegral_const_mul _ hpdfR_meas]
  have hnormR : ∫⁻ y : Fin (M - D) → ℝ,
      DenseGp.pdf (1 : Matrix (Fin (M - D)) (Fin (M - D)) ℝ) y = 1 :=
    DenseGp.normalized (Matrix.PosDef.one)
  simp_rw [hnormR, mul_one]

private lemma exists_orthogonal_extension {D M : ℕ} (hDM : D ≤ M)
    (B : Matrix (Fin D) (Fin M) ℝ) (hB : B * Bᵀ = 1) :
    ∃ U : Matrix (Fin M) (Fin M) ℝ, Uᵀ * U = 1 ∧ prefixProj D M hDM * U = B := by
  let v : Fin D → EuclideanSpace ℝ (Fin M) := fun i =>
    (EuclideanSpace.equiv (Fin M) ℝ).symm (fun k => B i k)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : inner ℝ (v i) (v j) = (B * Bᵀ) i j := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, mul_comm]
    rw [hinner, hB, Matrix.one_apply]
  let w : Fin M → EuclideanSpace ℝ (Fin M) := fun i =>
    if h : (i : ℕ) < D then v ⟨i, h⟩ else 0
  let s : Set (Fin M) := {i : Fin M | (i : ℕ) < D}
  have hs_orth : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) < D := hi
    have hj' : (j : ℕ) < D := hj
    have hwi : s.domRestrict w ⟨i, hi⟩ = v ⟨(i : ℕ), hi'⟩ := by
      change (if h : (i : ℕ) < D then v ⟨(i : ℕ), h⟩ else 0) = v ⟨(i : ℕ), hi'⟩
      split_ifs
      rfl
    have hwj : s.domRestrict w ⟨j, hj⟩ = v ⟨(j : ℕ), hj'⟩ := by
      change (if h : (j : ℕ) < D then v ⟨(j : ℕ), h⟩ else 0) = v ⟨(j : ℕ), hj'⟩
      split_ifs
      rfl
    rw [hwi, hwj, orthonormal_iff_ite.mp hv_orth]
    have hiff : (⟨(i : ℕ), hi'⟩ : Fin D) = ⟨(j : ℕ), hj'⟩ ↔ (⟨i, hi⟩ : s) = ⟨j, hj⟩ := by
      constructor
      · intro h
        have hval : (i : ℕ) = (j : ℕ) := congrArg (fun x : Fin D => (x : ℕ)) h
        exact Subtype.ext (Fin.ext hval)
      · intro h
        have hval : (i : ℕ) = (j : ℕ) := congrArg (fun x : s => (x.1 : ℕ)) h
        exact Fin.ext hval
    by_cases h : (⟨(i : ℕ), hi'⟩ : Fin D) = ⟨(j : ℕ), hj'⟩
    · simp only [h, hiff.mp h, ↓reduceIte]
    · have h' : ¬ (⟨i, hi⟩ : s) = ⟨j, hj⟩ := fun he => h (hiff.mpr he)
      simp only [h, h', ↓reduceIte]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = Fintype.card (Fin M) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j => b i j
  have hUU : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin M, U i k * Uᵀ k j = inner ℝ (b i) (b j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [U, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  refine ⟨U, mul_eq_one_comm.mp hUU, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castLE hDM i)]
  · simp only [prefixProj, Matrix.of_apply, Fin.val_castLE, ↓reduceIte, one_mul, U]
    have hmem : Fin.castLE hDM i ∈ s := by
      change (i : ℕ) < D
      exact i.isLt
    have hbi := hb (Fin.castLE hDM i) hmem
    have hwi : w (Fin.castLE hDM i) = v i := by
      change (if h : (Fin.castLE hDM i : ℕ) < D then v ⟨(Fin.castLE hDM i : ℕ), h⟩ else 0) = v i
      split_ifs with h
      · rfl
      · exact absurd i.isLt (by simp at h)
    rw [hbi, hwi]
    rfl
  · intro k _ hne
    have hne_val : (i : ℕ) ≠ (k : ℕ) := by
      intro heq
      apply hne
      exact Fin.ext heq.symm
    simp [prefixProj, hne_val]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma stdGaussMeasure_map_posDef_sqrt {D : ℕ}
    {K L : Matrix (Fin D) (Fin D) ℝ} (hK : K.PosDef) (hL : L * Lᵀ = K) :
    (stdGaussMeasure D).map (fun x : Fin D → ℝ => L *ᵥ x) =
      (volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K) := by
  have hL_det_sq : L.det ^ 2 = K.det := by
    have h := congrArg Matrix.det hL
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h
    exact h
  have hL_det_ne : L.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hL_det_sq
    exact hK.det_pos.ne' hL_det_sq.symm
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det_ne
  have hL_abs_det : |L.det| = Real.sqrt K.det := by
    rw [← Real.sqrt_sq_eq_abs, hL_det_sq]
  have hK_inv : K⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      K * ((L⁻¹)ᵀ * L⁻¹) = (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) := by rw [← hL]
      _ = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [Matrix.transpose_mul]
      _ = L * (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * L⁻¹ := by rw [Matrix.nonsing_inv_mul L hL_unit]
      _ = L * L⁻¹ := by rw [Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hL_unit
  have hL_meas : Measurable (fun x : Fin D → ℝ => L *ᵥ x) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin L)).measurable
  have hLinv_meas : Measurable (fun f : Fin D → ℝ => L⁻¹ *ᵥ f) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin L⁻¹)).measurable
  have hL_detLin_ne : LinearMap.det (Matrix.mulVecLin L) ≠ 0 := by
    rwa [Matrix.det_mulVecLin]
  have hmap_vol :
      (volume : Measure (Fin D → ℝ)).map (fun x => L *ᵥ x) =
        ENNReal.ofReal |L.det|⁻¹ • (volume : Measure (Fin D → ℝ)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Fin D → ℝ)) hL_detLin_ne
    rwa [Matrix.det_mulVecLin, abs_inv] at h
  have hdens_eq : ∀ f : Fin D → ℝ,
      ENNReal.ofReal |L.det|⁻¹ * DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) (L⁻¹ *ᵥ f) =
        DenseGp.pdf K f := by
    intro f
    unfold DenseGp.pdf DenseGp.logPdf
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
    congr 1
    have hquad : (L⁻¹ *ᵥ f) ⬝ᵥ (L⁻¹ *ᵥ f) = f ⬝ᵥ (K⁻¹ *ᵥ f) := by
      rw [hK_inv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
        mulVec_mulVec]
    have hsqrt_eq : Real.sqrt K.det = Real.exp (Real.log K.det / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq hK.det_pos.le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      have h2 : (2 : ℕ) * (Real.log K.det / 2) = Real.log K.det := by push_cast; ring
      rw [h2, Real.exp_log hK.det_pos]
    have hinv_abs : |L.det|⁻¹ = Real.exp (-(Real.log K.det / 2)) := by
      rw [hL_abs_det, hsqrt_eq, Real.exp_neg]
    rw [hinv_abs, ← Real.exp_add, Matrix.det_one, Real.log_one, inv_one, one_mulVec, hquad]
    congr 1
    ring
  have hpdf1_meas : Measurable (DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ)) := by
    have hsq : Measurable (euclidNormSq (K := D)) :=
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2
    have h : DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) = fun w =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(D : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq w)) :=
      funext (denseGp_pdf_one_eq_stdGauss D)
    rw [h]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hsq)))
  rw [stdGaussMeasure_eq_denseGp_one D]
  ext s hs
  rw [Measure.map_apply hL_meas hs, withDensity_apply _ (hL_meas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hL_meas hs), ← lintegral_indicator hs]
  have hind_eq : ∀ x : Fin D → ℝ,
      ((fun x => L *ᵥ x) ⁻¹' s).indicator (DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ)) x =
        (s.indicator (fun f => DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) (L⁻¹ *ᵥ f))) (L *ᵥ x) := by
    intro x
    have hLx : L⁻¹ *ᵥ (L *ᵥ x) = x := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul L hL_unit, one_mulVec]
    by_cases hx : L *ᵥ x ∈ s
    · have hx' : x ∈ (fun x => L *ᵥ x) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hLx]
    · have hx' : x ∉ (fun x => L *ᵥ x) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  simp_rw [hind_eq]
  have hg_meas : Measurable (s.indicator (fun f =>
      DenseGp.pdf (1 : Matrix (Fin D) (Fin D) ℝ) (L⁻¹ *ᵥ f))) :=
    (hpdf1_meas.comp hLinv_meas).indicator hs
  rw [← lintegral_map hg_meas hL_meas, hmap_vol, lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [← lintegral_const_mul _ hg_meas]
  refine lintegral_congr fun f => ?_
  by_cases hf : f ∈ s
  · rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf, hdens_eq f]
  · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hf, mul_zero]

/-- **Exact General Rectangular (`D ≤ M`) Gaussian Pushforward:**
Whenever `A : Matrix (Fin D) (Fin M) ℝ` satisfies `A * Aᵀ = K` with `K.PosDef` and `D ≤ M`,
pushing forward the standard isotropic Gaussian measure `N(0, I_M)` along `w ↦ A *ᵥ w`
yields the exact multivariate Gaussian measure `N(0, K)`. -/
theorem gauss_linear_pushforward_of_gram {D M : ℕ} (hDM : D ≤ M)
    (A : Matrix (Fin D) (Fin M) ℝ) (K : Matrix (Fin D) (Fin D) ℝ)
    (hK : K.PosDef) (hA : A * Aᵀ = K) :
    ((volume : Measure (Fin M → ℝ)).withDensity (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).map
        (fun w : Fin M → ℝ => A *ᵥ w) =
      (volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K) := by
  let L : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt K
  have hL_symm : Lᵀ = L := (CFC.sqrt_nonneg K).posSemidef.isHermitian.isSymm
  have hL_mul : L * Lᵀ = K := by
    rw [hL_symm]
    exact CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hL_det_sq : L.det ^ 2 = K.det := by
    have h := congrArg Matrix.det hL_mul
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h
    exact h
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hL_det_sq
    exact hK.det_pos.ne' hL_det_sq.symm
  let B : Matrix (Fin D) (Fin M) ℝ := L⁻¹ * A
  have hB : B * Bᵀ = 1 := by
    calc
      B * Bᵀ = (L⁻¹ * A) * (Aᵀ * (L⁻¹)ᵀ) := by simp [B, Matrix.transpose_mul]
      _ = L⁻¹ * (A * Aᵀ) * (L⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ := by rw [hA, hL_mul]
      _ = (L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL_unit, Matrix.transpose_one,
              Matrix.mul_one]
  obtain ⟨U, hU_orth, hU_proj⟩ := exists_orthogonal_extension hDM B hB
  have hA_fac : A = L * (prefixProj D M hDM * U) := by
    rw [hU_proj]
    simp only [B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_unit, Matrix.one_mul]
  have hfun_eq : (fun w : Fin M → ℝ => A *ᵥ w) =
      (fun x : Fin D → ℝ => L *ᵥ x) ∘
        ((fun z : Fin M → ℝ => prefixProj D M hDM *ᵥ z) ∘ (fun w : Fin M → ℝ => U *ᵥ w)) := by
    funext w
    simp only [Function.comp_apply, hA_fac, mulVec_mulVec]
  have hL_meas : Measurable (fun x : Fin D → ℝ => L *ᵥ x) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin L)).measurable
  have hP_meas : Measurable (fun z : Fin M → ℝ => prefixProj D M hDM *ᵥ z) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (prefixProj D M hDM))).measurable
  have hU_meas : Measurable (fun w : Fin M → ℝ => U *ᵥ w) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin U)).measurable
  rw [← stdGaussMeasure_eq_denseGp_one M, hfun_eq,
    ← Measure.map_map hL_meas (hP_meas.comp hU_meas),
    ← Measure.map_map hP_meas hU_meas,
    stdGaussMeasure_orthogonal_invariant hU_orth,
    stdGaussMeasure_map_prefixProj hDM,
    stdGaussMeasure_map_posDef_sqrt hK hL_mul]

/-- Exact Gaussian prior pushforward for circulant spectral whitening (`D ≤ M`):
pushing `N(0, I_M)` forward through `f = circulantWhiteningMap P Q lam *ᵥ w` recovers `N(0, K)`
identically whenever `P * circulantCov Q lam * Pᵀ = K`, `K.PosDef`, and `∀ k, 0 ≤ lam k`. -/
theorem circulantWhitening_pushforward_gauss {D M : ℕ} (hDM : D ≤ M)
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hK : K.PosDef) (hproj : P * circulantCov Q lam * Pᵀ = K) :
    ((volume : Measure (Fin M → ℝ)).withDensity (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).map
        (fun w : Fin M → ℝ => circulantWhiteningMap P Q lam *ᵥ w) =
      (volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K) :=
  gauss_linear_pushforward_of_gram hDM (circulantWhiteningMap P Q lam) K hK
    (circulantWhiteningMap_cov_parity P Q lam K hlam hproj)

/-- **`SoundRewrite` for Circulant Spectral Whitening (Arbitrary Non-Gaussian Likelihood):**
For any `D ≤ M`, SPD target covariance `K = P * C * Pᵀ`, nonnegative spectrum `lam`, and
arbitrary measurable likelihood weight `lik : (Fin D → ℝ) → ℝ≥0∞`, reparameterizing
`f = circulantWhiteningMap P Q lam *ᵥ w` under standard Gaussian `w ~ N(0, I_M)` is an exact
`SoundRewrite` preserving the full posterior law and normalizing constant (model evidence). -/
theorem circulantWhitening_posterior_soundRewrite {D M : ℕ} (hDM : D ≤ M)
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hK : K.PosDef) (hproj : P * circulantCov Q lam * Pᵀ = K)
    (lik : (Fin D → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    SoundRewrite
      (((volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K)).withDensity lik)
      (((volume : Measure (Fin M → ℝ)).withDensity
          (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).withDensity
        (fun w => lik (circulantWhiteningMap P Q lam *ᵥ w)))
      (Kernel.deterministic (fun w => circulantWhiteningMap P Q lam *ᵥ w)
        (LinearMap.continuous_of_finiteDimensional
          (Matrix.mulVecLin (circulantWhiteningMap P Q lam))).measurable) := by
  let φ : (Fin M → ℝ) → (Fin D → ℝ) := fun w => circulantWhiteningMap P Q lam *ᵥ w
  have hφ : Measurable φ :=
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin (circulantWhiteningMap P Q lam))).measurable
  refine SoundRewrite.ofDeterministic φ hφ ?_
  have hprior := circulantWhitening_pushforward_gauss hDM P Q lam K hlam hK hproj
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    ← hprior, setLIntegral_map hs hlik hφ]

/-! ### 2D Separable BCCB / BTTB Tensor-Product Embedding -/

theorem circulantEmbed2D_posDef {M₁ M₂ : ℕ}
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hlam : ∀ p, 0 < lam p) :
    (circulantEmbed2DCov Q₁ Q₂ lam).PosDef := by
  set Q := Q₁ ⊗ₖ Q₂
  have hQ_orth : Q * Qᵀ = 1 := kron_orthogonal_mul_transpose Q₁ Q₂ hQ₁ hQ₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (circulantEmbed2DCov Q₁ Q₂ lam)ᴴ = circulantEmbed2DCov Q₁ Q₂ lam
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold circulantEmbed2DCov
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · intro x hx
    set z := Qᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      calc
        x = (1 : Matrix (Fin M₁ × Fin M₂) (Fin M₁ × Fin M₂) ℝ) *ᵥ x := (one_mulVec x).symm
        _ = (Q * Qᵀ) *ᵥ x := by rw [hQ_orth]
        _ = Q *ᵥ z := by rw [mulVec_mulVec]
        _ = Q *ᵥ 0 := by rw [hz0]
        _ = 0 := mulVec_zero Q
    have hquad : star x ⬝ᵥ (circulantEmbed2DCov Q₁ Q₂ lam) *ᵥ x =
        ∑ p : Fin M₁ × Fin M₂, lam p * (z p) ^ 2 := by
      simp only [star_trivial, circulantEmbed2DCov]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec]
      change z ⬝ᵥ (diagonal lam *ᵥ z) = _
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hquad]
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, z p₀ ≠ 0 := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hlam p).le (sq_nonneg _))
      ⟨p₀, Finset.mem_univ p₀, mul_pos (hlam p₀) (sq_pos_of_ne_zero hp₀)⟩

theorem circulantWhitening2D_mul_transpose {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) (hlam : ∀ p, 0 ≤ lam p) :
    circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam * (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ =
      (P₁ ⊗ₖ P₂) * circulantEmbed2DCov Q₁ Q₂ lam * (P₁ ⊗ₖ P₂)ᵀ := by
  unfold circulantWhitening2DMap circulantEmbed2DCov
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hsq : diagonal (fun p => Real.sqrt (lam p)) * diagonal (fun p => Real.sqrt (lam p)) =
      diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    exact Real.mul_self_sqrt (hlam p)
  calc
    (P₁ ⊗ₖ P₂) * ((Q₁ ⊗ₖ Q₂) * diagonal (fun p => Real.sqrt (lam p))) *
        (diagonal (fun p => Real.sqrt (lam p)) * (Q₁ ⊗ₖ Q₂)ᵀ * (P₁ ⊗ₖ P₂)ᵀ)
        = (P₁ ⊗ₖ P₂) * (Q₁ ⊗ₖ Q₂) *
            (diagonal (fun p => Real.sqrt (lam p)) * diagonal (fun p => Real.sqrt (lam p))) *
            (Q₁ ⊗ₖ Q₂)ᵀ * (P₁ ⊗ₖ P₂)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (P₁ ⊗ₖ P₂) * ((Q₁ ⊗ₖ Q₂) * diagonal lam * (Q₁ ⊗ₖ Q₂)ᵀ) * (P₁ ⊗ₖ P₂)ᵀ := by
          rw [hsq]
          simp only [Matrix.mul_assoc]

theorem circulantWhitening2D_cov_parity {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) (K : Matrix (Fin D₁ × Fin D₂) (Fin D₁ × Fin D₂) ℝ)
    (hlam : ∀ p, 0 ≤ lam p)
    (hproj : (P₁ ⊗ₖ P₂) * circulantEmbed2DCov Q₁ Q₂ lam * (P₁ ⊗ₖ P₂)ᵀ = K) :
    circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam * (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ = K := by
  rw [circulantWhitening2D_mul_transpose P₁ P₂ Q₁ Q₂ lam hlam, hproj]

theorem circulantWhitening2D_adjoint {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ)
    (w : Fin M₁ × Fin M₂ → ℝ) (g : Fin D₁ × Fin D₂ → ℝ) :
    (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam *ᵥ w) ⬝ᵥ g =
      w ⬝ᵥ ((circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ *ᵥ g) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-! ### Periodic Lattice-QCD Fourier-Accelerated HMC Mass Matrix (`M = D`, `P = 1`) -/

/-- On periodic embeddings (`P = 1`, `A = circulantSqrtFactor Q lam`), the Gram matrix `Aᵀ * A`
is strictly diagonal: `Aᵀ * A = diagonal lam`. -/
theorem periodicWhitening_gram_diagonal {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 ≤ lam k) :
    (circulantSqrtFactor Q lam)ᵀ * circulantSqrtFactor Q lam = diagonal lam := by
  unfold circulantSqrtFactor
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc
    diagonal (fun k => Real.sqrt (lam k)) * Qᵀ * (Q * diagonal (fun k => Real.sqrt (lam k)))
        = diagonal (fun k => Real.sqrt (lam k)) * (Qᵀ * Q) *
            diagonal (fun k => Real.sqrt (lam k)) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun k => Real.sqrt (lam k)) * diagonal (fun k => Real.sqrt (lam k)) := by
          rw [hQ, Matrix.mul_one]
    _ = diagonal lam := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext k
          exact Real.mul_self_sqrt (hlam k)

theorem fahmcFourierMass_eq_diagonal {M : ℕ} (lam : Fin M → ℝ) (hBar : ℝ) :
    fahmcFourierMass lam hBar = diagonal (fun k => 1 + hBar * lam k) := by
  ext i j
  by_cases h : i = j <;> simp [fahmcFourierMass, Matrix.diagonal, h]

theorem fahmcFourierMass_posDef {M : ℕ} (lam : Fin M → ℝ) {hBar : ℝ}
    (hlam : ∀ k, 0 < lam k) (hhBar : 0 ≤ hBar) :
    (fahmcFourierMass lam hBar).PosDef := by
  rw [fahmcFourierMass_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro k
  have hmul : 0 ≤ hBar * lam k := mul_nonneg hhBar (hlam k).le
  linarith

theorem fahmcFourierMass_inv {M : ℕ} (lam : Fin M → ℝ) {hBar : ℝ}
    (hlam : ∀ k, 0 < lam k) (hhBar : 0 ≤ hBar) :
    (fahmcFourierMass lam hBar)⁻¹ = diagonal (fun k => (1 + hBar * lam k)⁻¹) := by
  rw [fahmcFourierMass_eq_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun k => (1 + hBar * lam k) * (1 + hBar * lam k)⁻¹) = fun _ => (1 : ℝ) := by
    funext k
    have hpos : 0 < 1 + hBar * lam k := by
      have := mul_nonneg hhBar (hlam k).le
      linarith
    exact mul_inv_cancel₀ hpos.ne'
  rw [h1, Matrix.diagonal_one]

/-- **Exact Periodic FAHMC Mass Congruence:**
Under the periodic whitening map `f = A w` (`A = circulantSqrtFactor Q lam`), the field-space
Hessian mass matrix `M_f = C⁻¹ + hBar • 1` pulls back identically to the diagonal Fourier-space
mass matrix `M_w = 1 + hBar • diagonal lam`: `Aᵀ * M_f * A = M_w`. -/
theorem fahmc_mass_congruence {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hBar : ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantSqrtFactor Q lam)ᵀ * fahmcFieldMass (circulantCov Q lam) hBar *
        circulantSqrtFactor Q lam =
      fahmcFourierMass lam hBar := by
  have hCinv : (circulantSqrtFactor Q lam)ᵀ * (circulantCov Q lam)⁻¹ *
      circulantSqrtFactor Q lam = 1 := by
    rw [circulantCov_inv Q lam hQ hlam]
    unfold circulantSqrtFactor
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      diagonal (fun k => Real.sqrt (lam k)) * Qᵀ *
          (Q * diagonal (fun k => (lam k)⁻¹) * Qᵀ) *
          (Q * diagonal (fun k => Real.sqrt (lam k)))
          = diagonal (fun k => Real.sqrt (lam k)) * (Qᵀ * Q) *
              diagonal (fun k => (lam k)⁻¹) * (Qᵀ * Q) *
              diagonal (fun k => Real.sqrt (lam k)) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)) := by
            rw [hQ, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun k => Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)) =
                fun _ => (1 : ℝ) := by
              funext k
              calc
                Real.sqrt (lam k) * (lam k)⁻¹ * Real.sqrt (lam k)
                    = (Real.sqrt (lam k) * Real.sqrt (lam k)) * (lam k)⁻¹ := by ring
                _ = lam k * (lam k)⁻¹ := by rw [Real.mul_self_sqrt (hlam k).le]
                _ = 1 := mul_inv_cancel₀ (hlam k).ne'
            rw [h1, Matrix.diagonal_one]
  unfold fahmcFieldMass fahmcFourierMass
  rw [Matrix.mul_add, Matrix.add_mul, hCinv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, periodicWhitening_gram_diagonal Q lam hQ (fun k => (hlam k).le)]

theorem fahmc_mass_quadForm {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hBar : ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    (circulantSqrtFactor Q lam *ᵥ w) ⬝ᵥ
        (fahmcFieldMass (circulantCov Q lam) hBar *ᵥ (circulantSqrtFactor Q lam *ᵥ w)) =
      w ⬝ᵥ (fahmcFourierMass lam hBar *ᵥ w) := by
  rw [← fahmc_mass_congruence Q lam hBar hQ hlam, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-! ### Negative Controls: Non-Toeplitz Irregular Grids & Padded (`M > D`) Non-Diagonality -/

/-- Every prefix projection `prefixProj D M hDM * C * (prefixProj D M hDM)ᵀ` of a circulant
matrix `C` is Toeplitz. -/
theorem circulant_prefix_isToeplitz {D M : ℕ} (hDM : D ≤ M)
    (C : Matrix (Fin M) (Fin M) ℝ) (hC : IsCirculant C) :
    IsToeplitz (prefixProj D M hDM * C * (prefixProj D M hDM)ᵀ) := by
  have hentry : ∀ i j : Fin D,
      (prefixProj D M hDM * C * (prefixProj D M hDM)ᵀ) i j =
        C (Fin.castLE hDM i) (Fin.castLE hDM j) := by
    intro i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.castLE hDM j)]
    · simp only [Matrix.transpose_apply, prefixProj, Matrix.of_apply, Fin.val_castLE, ↓reduceIte,
        mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.castLE hDM i)]
      · simp
      · intro k _ hne
        have hne_val : (i : ℕ) ≠ (k : ℕ) := fun heq => hne (Fin.ext heq.symm)
        simp [hne_val]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro k _ hne
      have hne_val : (j : ℕ) ≠ (k : ℕ) := fun heq => hne (Fin.ext heq.symm)
      simp [prefixProj, hne_val]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  intro i j i' j' hlag
  rw [hentry i j, hentry i' j']
  apply hC
  have hmod_nat : ((i : ℕ) + M - (j : ℕ)) = ((i' : ℕ) + M - (j' : ℕ)) := by
    have hi : (i : ℕ) < M := lt_of_lt_of_le i.isLt hDM
    have hj : (j : ℕ) < M := lt_of_lt_of_le j.isLt hDM
    have hi' : (i' : ℕ) < M := lt_of_lt_of_le i'.isLt hDM
    have hj' : (j' : ℕ) < M := lt_of_lt_of_le j'.isLt hDM
    omega
  simp only [Fin.val_castLE, hmod_nat]

/-- **Negative Control (Non-Stationary / Irregular Grid):**
The concrete `3 × 3` irregular-grid covariance `irregularGridCov3` (`K 0 1 = 1/2 ≠ 1/4 = K 1 2`)
cannot be realized as `prefixProj 3 M hDM * C * (prefixProj 3 M hDM)ᵀ` for ANY circulant
matrix `C` of ANY size `M ≥ 3`. -/
theorem nonToeplitz_not_circulant_embeddable :
    ¬ ∃ (M : ℕ) (hDM : 3 ≤ M) (C : Matrix (Fin M) (Fin M) ℝ),
        IsCirculant C ∧
          prefixProj 3 M hDM * C * (prefixProj 3 M hDM)ᵀ = irregularGridCov3 := by
  rintro ⟨M, hDM, C, hC, hEq⟩
  have hToep : IsToeplitz irregularGridCov3 := by
    rw [← hEq]
    exact circulant_prefix_isToeplitz hDM C hC
  have h01_12 : irregularGridCov3 0 1 = irregularGridCov3 1 2 :=
    hToep 0 1 1 2 (by norm_num)
  norm_num [irregularGridCov3] at h01_12

/-- Concrete orthogonality of the `4 × 4` real discrete Fourier basis `realDft4`. -/
theorem realDft4_orthogonal : realDft4ᵀ * realDft4 = 1 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, hs2]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, realDft4, hs2_inv] <;>
    norm_num

/-- **Negative Control (Padded `M > D` Breaks FAHMC Diagonality):**
For the concrete padded circulant embedding `D = 2, M = 4` using the real DFT `realDft4`,
strictly positive spectrum `circulantLam4 = (3, 2, 1, 2)`, and `P = prefixProj 2 4`:
1. `circulantCov realDft4 circulantLam4` is circulant and strictly SPD,
2. the whitening map `A = circulantWhiteningMap P realDft4 circulantLam4` has
   off-diagonal Gram entry `(Aᵀ * A) 0 1 = Real.sqrt 3 / 2 ≠ 0`,
so `Aᵀ * A` is NOT diagonal when `M > D`. -/
theorem paddedWhitening_gram_not_diagonal :
    IsCirculant (circulantCov realDft4 circulantLam4) ∧
      (circulantCov realDft4 circulantLam4).PosDef ∧
      ((circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4)ᵀ *
          circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4) 0 1 ≠ 0 := by
  have hlam_pos : ∀ k : Fin 4, 0 < circulantLam4 k := by
    intro k; fin_cases k <;> norm_num [circulantLam4]
  have hpos : (circulantCov realDft4 circulantLam4).PosDef :=
    circulantCov_posDef realDft4 circulantLam4 realDft4_orthogonal hlam_pos
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, hs2]
    norm_num
  have hcov_explicit :
      circulantCov realDft4 circulantLam4 =
        !![(2 : ℝ), (1 / 2 : ℝ), 0, (1 / 2 : ℝ);
           (1 / 2 : ℝ), 2, (1 / 2 : ℝ), 0;
           0, (1 / 2 : ℝ), 2, (1 / 2 : ℝ);
           (1 / 2 : ℝ), 0, (1 / 2 : ℝ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circulantCov, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four,
        realDft4, circulantLam4] <;>
      nlinarith [hs2_inv]
  have hcirc : IsCirculant (circulantCov realDft4 circulantLam4) := by
    rw [hcov_explicit]
    intro i j i' j' hmod
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp_all
  have hoff :
      ((circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4)ᵀ *
          circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4) 0 1 =
        Real.sqrt 3 / 2 := by
    have hA00 : circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4 0 0 =
        Real.sqrt 3 / 2 := by
      simp [circulantWhiteningMap, circulantSqrtFactor, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four, prefixProj, realDft4, circulantLam4]
      ring
    have hA01 : circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4 0 1 = 1 := by
      simp [circulantWhiteningMap, circulantSqrtFactor, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four, prefixProj, realDft4, circulantLam4]
    have hA11 : circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4 1 1 = 0 := by
      simp [circulantWhiteningMap, circulantSqrtFactor, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four, prefixProj, realDft4, circulantLam4]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, hA00, hA01, hA11, mul_one, mul_zero, add_zero]
  refine ⟨hcirc, hpos, ?_⟩
  rw [hoff]
  exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero

/-! ## Section 2: Wang–Boyer–Genton Student-t-Dominated 3rd-Order Skewness Edgeworth Proposal -/

/-- Logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹`. -/
def skewSigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- Reflection-symmetric skew tilt with floor `δ ∈ [0, 1)` and matching scale `τ = (1 - δ)⁻¹`:
`skewTilt δ g u = δ + 2 (1 - δ) σ(2 (1 - δ)⁻¹ g u)`. -/
def skewTilt (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g u)

/-- Skew-symmetric tilted density `q(u) = t(u) * skewTilt δ g u`. -/
def skewDensity {d : ℕ} (t : (Fin d → ℝ) → ℝ) (δ : ℝ) (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  t u * skewTilt δ g u

/-- Damped 3rd-order cubic jet `g(u) = c3(u) / (1 + γ ‖u‖²)`. -/
def dampedCubicJet {d : ℕ} (c3 : (Fin d → ℝ) → ℝ) (γ : ℝ) (u : Fin d → ℝ) : ℝ :=
  c3 u / (1 + γ * (u ⬝ᵥ u))

/-- Sign-flip keep probability `p(u) = skewTilt δ g u / 2` for `O(1)` rejection-free sampling. -/
def skewSignFlipKeepProb (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  skewTilt δ g u / 2

/-- Expectation `E[φ(Y)]` under the `O(1)` sign-flip sampler: draw `U ~ t`, keep `U` with
probability `p(U)` else negate to `-U` with probability `1 - p(U)`. -/
def skewSignFlipExpectation {d : ℕ} (t : (Fin d → ℝ) → ℝ) (δ : ℝ)
    (g : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ u : Fin d → ℝ,
    t u * (skewSignFlipKeepProb δ g u * φ u + (1 - skewSignFlipKeepProb δ g u) * φ (-u))

/-- 1D scalar skew tilt for directional mode-jet derivative analysis. -/
def skewTilt1D (δ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g s)

/-- 1D damped cubic jet `g(s) = c s³ / (1 + γ s²)`. -/
def dampedCubic1D (c γ s : ℝ) : ℝ :=
  c * s ^ 3 / (1 + γ * s ^ 2)

/-- Naive polynomial Gaussian Edgeworth multiplicative factor `1 + c u³`. -/
def naiveEdgeworthFactor (c u : ℝ) : ℝ :=
  1 + c * u ^ 3

/-- Centered multivariate Student-t density `exp (mvStudentTLogPdf ν 0 S u)`. -/
def mvStudentTPdf {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  Real.exp (mvStudentTLogPdf ν 0 S u)

theorem skewSigmoid_pos (z : ℝ) : 0 < skewSigmoid z := by
  unfold skewSigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-z)])

theorem skewSigmoid_lt_one (z : ℝ) : skewSigmoid z < 1 := by
  unfold skewSigmoid
  have hden : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ hden

theorem skewSigmoid_zero : skewSigmoid 0 = 1 / 2 := by
  unfold skewSigmoid
  norm_num

theorem skewSigmoid_reflect (z : ℝ) : skewSigmoid (-z) + skewSigmoid z = 1 := by
  unfold skewSigmoid
  have h1 : 1 + Real.exp z ≠ 0 := by linarith [Real.exp_pos z]
  have h2 : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
  rw [neg_neg]
  field_simp [h1, h2]
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

theorem skewTilt_reflect (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg : ∀ u, g (-u) = -g u) (u : Fin d → ℝ) :
    skewTilt δ g u + skewTilt δ g (-u) = 2 := by
  unfold skewTilt
  rw [hg u, mul_neg]
  have hsig := skewSigmoid_reflect (2 / (1 - δ) * g u)
  calc
    δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g u) +
        (δ + 2 * (1 - δ) * skewSigmoid (-(2 / (1 - δ) * g u)))
        = 2 * δ + 2 * (1 - δ) *
            (skewSigmoid (-(2 / (1 - δ) * g u)) + skewSigmoid (2 / (1 - δ) * g u)) := by ring
    _ = 2 * δ + 2 * (1 - δ) * 1 := by rw [hsig]
    _ = 2 := by ring

theorem dampedCubicJet_odd {d : ℕ} (c3 : (Fin d → ℝ) → ℝ) (γ : ℝ)
    (hc3 : ∀ u, c3 (-u) = -c3 u) (u : Fin d → ℝ) :
    dampedCubicJet c3 γ (-u) = -dampedCubicJet c3 γ u := by
  unfold dampedCubicJet
  rw [hc3 u, neg_dotProduct, dotProduct_neg, neg_neg, neg_div]

theorem skewTilt_bounds {δ : ℝ} (hδ1 : δ < 1) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :
    δ < skewTilt δ g u ∧ skewTilt δ g u < 2 - δ := by
  unfold skewTilt
  have h1 : 0 < 1 - δ := by linarith
  have hs0 : 0 < skewSigmoid (2 / (1 - δ) * g u) := skewSigmoid_pos _
  have hs1 : skewSigmoid (2 / (1 - δ) * g u) < 1 := skewSigmoid_lt_one _
  constructor <;> nlinarith

theorem skewDensity_pos {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ) {u : Fin d → ℝ} (ht : 0 < t u) :
    0 < skewDensity t δ g u := by
  unfold skewDensity
  have hlb : 0 < skewTilt δ g u := lt_of_le_of_lt hδ0 (skewTilt_bounds hδ1 g u).1
  exact mul_pos ht hlb

theorem skewDensity_envelope {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ) {u : Fin d → ℝ} (ht : 0 ≤ t u) :
    δ * t u ≤ skewDensity t δ g u ∧ skewDensity t δ g u ≤ (2 - δ) * t u := by
  unfold skewDensity
  have ⟨hlb, hub⟩ := skewTilt_bounds hδ1 g u
  constructor <;> nlinarith

private lemma measurable_skewSigmoid : Measurable skewSigmoid :=
  (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv

private lemma measurable_skewTilt (δ : ℝ) {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (skewTilt δ g) :=
  measurable_const.add
    (measurable_const.mul (measurable_skewSigmoid.comp (measurable_const.mul hg)))

theorem skewDensity_integrable {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_nn : ∀ u, 0 ≤ t u) (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g) :
    Integrable (skewDensity t δ g) (volume : Measure (Fin d → ℝ)) := by
  refine Integrable.mono' (ht_int.const_mul (2 - δ))
    (ht_int.aestronglyMeasurable.mul (measurable_skewTilt δ hg_meas).aestronglyMeasurable) ?_
  filter_upwards with u
  have hpos : 0 ≤ skewDensity t δ g u :=
    mul_nonneg (ht_nn u) (le_trans hδ0 (skewTilt_bounds hδ1 g u).1.le)
  rw [Real.norm_of_nonneg hpos]
  exact (skewDensity_envelope hδ1 g (ht_nn u)).2

private lemma volume_measurePreserving_neg_fin (d : ℕ) :
    MeasurePreserving (fun u : Fin d → ℝ => -u)
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) := by
  have hQ : (-(1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * (-(1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    simp
  have hmp := orthogonal_mulVec_measurePreserving hQ
  have hfun : (fun u : Fin d → ℝ => (-(1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u) = fun u => -u := by
    funext u
    rw [Matrix.neg_mulVec, one_mulVec]
  rwa [hfun] at hmp

private lemma integral_neg_fin {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    ∫ u : Fin d → ℝ, f (-u) = ∫ u : Fin d → ℝ, f u := by
  have hmp := volume_measurePreserving_neg_fin d
  have h := hmp.integral_comp (Homeomorph.neg (Fin d → ℝ)).measurableEmbedding f
  simpa using h

/-- **Exact Dimension-Free Normalization (Zero Numerical Normalizer):**
For every dimension `d`, floor `δ ∈ [0, 1)`, even integrable base density `t ≥ 0`, and odd
measurable skew function `g`, `∫ u, skewDensity t δ g u = ∫ u, t u`. -/
theorem skewDensity_integral_eq {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫ u : Fin d → ℝ, skewDensity t δ g u = ∫ u : Fin d → ℝ, t u := by
  have hint : Integrable (skewDensity t δ g) (volume : Measure (Fin d → ℝ)) :=
    skewDensity_integrable hδ0 hδ1 ht_nn ht_int hg_meas
  have hint_neg : Integrable (fun u : Fin d → ℝ => skewDensity t δ g (-u))
      (volume : Measure (Fin d → ℝ)) :=
    (volume_measurePreserving_neg_fin d).integrable_comp_of_integrable hint
  have hneg_eq : ∫ u : Fin d → ℝ, skewDensity t δ g (-u) = ∫ u : Fin d → ℝ, skewDensity t δ g u :=
    integral_neg_fin (skewDensity t δ g)
  have hsum :
      ∫ u : Fin d → ℝ, (skewDensity t δ g u + skewDensity t δ g (-u)) =
        2 * ∫ u : Fin d → ℝ, t u := by
    have hpt : ∀ u : Fin d → ℝ, skewDensity t δ g u + skewDensity t δ g (-u) = 2 * t u := by
      intro u
      unfold skewDensity
      rw [ht_even u, ← mul_add, skewTilt_reflect δ g hg_odd u]
      ring
    simp_rw [hpt]
    exact integral_const_mul 2 t
  rw [integral_add hint hint_neg, hneg_eq] at hsum
  linarith

theorem skewDensity_integral_eq_one {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    (ht_one : ∫ u : Fin d → ℝ, t u = 1)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫ u : Fin d → ℝ, skewDensity t δ g u = 1 := by
  rw [skewDensity_integral_eq hδ0 hδ1 ht_even ht_nn ht_int hg_odd hg_meas, ht_one]

theorem skewDensity_lintegral_eq_one {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    (ht_one : ∫ u : Fin d → ℝ, t u = 1)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (skewDensity t δ g u) = 1 := by
  have hint := skewDensity_integrable hδ0 hδ1 ht_nn ht_int hg_meas
  have hnn : 0 ≤ᵐ[(volume : Measure (Fin d → ℝ))] skewDensity t δ g :=
    Filter.Eventually.of_forall fun u =>
      mul_nonneg (ht_nn u) (le_trans hδ0 (skewTilt_bounds hδ1 g u).1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    skewDensity_integral_eq_one hδ0 hδ1 ht_even ht_nn ht_int ht_one hg_odd hg_meas,
    ENNReal.ofReal_one]

/-- **Pointwise Importance-Sampling Weight Envelope:**
With positive floor `0 < δ < 1`, `π(u) / q(u) ≤ (1 / δ) * (π(u) / t(u))` everywhere. -/
theorem skewImportanceWeight_le {d : ℕ} {t π : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ)
    {u : Fin d → ℝ} (ht : 0 < t u) (hπ : 0 ≤ π u) :
    π u / skewDensity t δ g u ≤ (1 / δ) * (π u / t u) := by
  have hq_lb : δ * t u ≤ skewDensity t δ g u := (skewDensity_envelope hδ1 g ht.le).1
  have hδt_pos : 0 < δ * t u := mul_pos hδ0 ht
  calc
    π u / skewDensity t δ g u ≤ π u / (δ * t u) := div_le_div_of_nonneg_left hπ hδt_pos hq_lb
    _ = (1 / δ) * (π u / t u) := by field_simp [hδ0.ne', ht.ne']

/-- **Finite IS Second Moment & Explicit `(1 / δ)` Variance Envelope:**
Whenever Student-t (or any base density `t > 0`) yields a finite importance-sampling second
moment `∫ (π / t)² t < ∞`, the tilted skew proposal `q = skewDensity t δ g` with floor
`δ ∈ (0, 1)` also has finite IS second moment bounded by `(1 / δ) * ∫ (π / t)² t`. -/
theorem skewImportanceWeight_sq_bound {d : ℕ} {t π : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_pos : ∀ u, 0 < t u)
    (ht_meas : Measurable t) (hπ_meas : Measurable π)
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g)
    (hL2 : Integrable (fun u : Fin d → ℝ => (π u / t u) ^ 2 * t u)
      (volume : Measure (Fin d → ℝ))) :
    Integrable (fun u : Fin d → ℝ =>
        (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u)
      (volume : Measure (Fin d → ℝ)) ∧
    ∫ u : Fin d → ℝ, (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u ≤
      (1 / δ) * ∫ u : Fin d → ℝ, (π u / t u) ^ 2 * t u := by
  have hpt : ∀ u : Fin d → ℝ,
      (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u ≤
        (1 / δ) * ((π u / t u) ^ 2 * t u) := by
    intro u
    have hq_pos : 0 < skewDensity t δ g u := skewDensity_pos hδ0.le hδ1 g (ht_pos u)
    have hq_lb : δ * t u ≤ skewDensity t δ g u := (skewDensity_envelope hδ1 g (ht_pos u).le).1
    have h1 : (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u =
        (π u) ^ 2 / skewDensity t δ g u := by
      field_simp [hq_pos.ne']
    have h2 : (1 / δ) * ((π u / t u) ^ 2 * t u) = (π u) ^ 2 / (δ * t u) := by
      field_simp [hδ0.ne', (ht_pos u).ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hδ0 (ht_pos u)) hq_lb
  have hq_meas : Measurable (skewDensity t δ g) :=
    ht_meas.mul (measurable_skewTilt δ hg_meas)
  have hmeas_lhs : Measurable (fun u : Fin d → ℝ =>
      (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u) :=
    ((hπ_meas.div hq_meas).pow_const 2).mul hq_meas
  have hint_lhs : Integrable (fun u : Fin d → ℝ =>
      (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u)
      (volume : Measure (Fin d → ℝ)) := by
    refine Integrable.mono' (hL2.const_mul (1 / δ)) hmeas_lhs.aestronglyMeasurable ?_
    filter_upwards with u
    have hnn : 0 ≤ (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u :=
      mul_nonneg (sq_nonneg _) (skewDensity_pos hδ0.le hδ1 g (ht_pos u)).le
    rw [Real.norm_of_nonneg hnn]
    exact hpt u
  refine ⟨hint_lhs, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hint_lhs (hL2.const_mul (1 / δ)) hpt

theorem skewSignFlipKeepProb_bounds_and_compl {δ : ℝ} (hδ1 : δ < 1) {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) (hg_odd : ∀ u, g (-u) = -g u) (u : Fin d → ℝ) :
    δ / 2 < skewSignFlipKeepProb δ g u ∧
      skewSignFlipKeepProb δ g u < 1 - δ / 2 ∧
      1 - skewSignFlipKeepProb δ g u = skewSignFlipKeepProb δ g (-u) := by
  unfold skewSignFlipKeepProb
  have ⟨hlb, hub⟩ := skewTilt_bounds hδ1 g u
  have href := skewTilt_reflect δ g hg_odd u
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Exact `O(1)` Rejection-Free Sign-Flip Sampling Law:**
Drawing `U ~ t` and outputting `Y = U` with probability `p(U) = skewTilt δ g U / 2` and
`Y = -U` with probability `1 - p(U)` yields exact expectation `E[φ(Y)] = ∫ φ(u) skewDensity t δ g u`
for every measurable test function `φ` with `Integrable (fun u => t u * |φ u|) volume`. -/
theorem skewSignFlip_expectation_eq {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u) (ht_meas : Measurable t)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun u : Fin d → ℝ => t u * |φ u|) (volume : Measure (Fin d → ℝ))) :
    skewSignFlipExpectation t δ g φ =
      ∫ u : Fin d → ℝ, φ u * skewDensity t δ g u := by
  let f1 : (Fin d → ℝ) → ℝ := fun u => t u * skewSignFlipKeepProb δ g u * φ u
  have hp_meas : Measurable (skewSignFlipKeepProb δ g) :=
    (measurable_skewTilt δ hg_meas).div_const 2
  have hf1_int : Integrable f1 (volume : Measure (Fin d → ℝ)) := by
    refine Integrable.mono' hφ_int ((ht_meas.mul hp_meas).mul hφ_meas).aestronglyMeasurable ?_
    filter_upwards with u
    have hp_bounds := skewSignFlipKeepProb_bounds_and_compl hδ1 g hg_odd u
    have hp_nn : 0 ≤ skewSignFlipKeepProb δ g u := by linarith
    have hp_le : skewSignFlipKeepProb δ g u ≤ 1 := by linarith
    have htp_le : t u * skewSignFlipKeepProb δ g u ≤ t u :=
      mul_le_of_le_one_right (ht_nn u) hp_le
    simp only [f1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht_nn u), abs_of_nonneg hp_nn]
    exact mul_le_mul_of_nonneg_right htp_le (abs_nonneg (φ u))
  have hf2_int : Integrable (fun u : Fin d → ℝ => f1 (-u)) (volume : Measure (Fin d → ℝ)) :=
    (volume_measurePreserving_neg_fin d).integrable_comp_of_integrable hf1_int
  have hsplit : ∀ u : Fin d → ℝ,
      t u * (skewSignFlipKeepProb δ g u * φ u + (1 - skewSignFlipKeepProb δ g u) * φ (-u)) =
        f1 u + f1 (-u) := by
    intro u
    have hcompl := (skewSignFlipKeepProb_bounds_and_compl hδ1 g hg_odd u).2.2
    simp only [f1, ht_even u, hcompl]
    ring
  unfold skewSignFlipExpectation
  simp_rw [hsplit]
  rw [integral_add hf1_int hf2_int, integral_neg_fin f1]
  have hdouble : (∫ u : Fin d → ℝ, f1 u) + (∫ u : Fin d → ℝ, f1 u) =
      ∫ u : Fin d → ℝ, (f1 u + f1 u) := (integral_add hf1_int hf1_int).symm
  rw [hdouble]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [f1, skewSignFlipKeepProb, skewDensity]
  ring

/-! ### Exact 3rd-Order Mode Jet Match (0th, 1st, 2nd, 3rd Derivatives & `O(s^5)` Remainder) -/

theorem skewTilt1D_zero (δ : ℝ) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    skewTilt1D δ g 0 = 1 ∧ Real.log (skewTilt1D δ g 0) = 0 := by
  unfold skewTilt1D
  rw [hg0, mul_zero, skewSigmoid_zero]
  have h1 : δ + 2 * (1 - δ) * (1 / 2) = 1 := by ring
  rw [h1]
  exact ⟨rfl, Real.log_one⟩

private theorem hasDerivAt_skewSigmoid (z : ℝ) :
    HasDerivAt skewSigmoid (skewSigmoid z * (1 - skewSigmoid z)) z := by
  have hden_pos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-z) * (-1)) z :=
      (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    exact ((hasDerivAt_const z (1 : ℝ)).fun_add he).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (-(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2) z :=
    h1.fun_inv hden_pos.ne'
  change HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
    (skewSigmoid z * (1 - skewSigmoid z)) z
  exact h2.congr_deriv (by unfold skewSigmoid; field_simp [hden_pos.ne']; ring)

/-- Scalar log-tilt link function `y ↦ log (δ + 2(1 - δ) σ(2(1 - δ)⁻¹ y))`. -/
def skewLogTiltLink (δ y : ℝ) : ℝ :=
  Real.log (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))

private theorem skewLogTiltLink_arg_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : ℝ) :
    0 < δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y) := by
  have h1 : 0 < 1 - δ := by linarith
  have hs : 0 < skewSigmoid (2 / (1 - δ) * y) := skewSigmoid_pos _
  nlinarith

private theorem hasDerivAt_skewLogTiltLink {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : ℝ) :
    HasDerivAt (skewLogTiltLink δ)
      (4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) /
        (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))) y := by
  have h1_ne : 1 - δ ≠ 0 := by linarith
  have harg_pos := skewLogTiltLink_arg_pos hδ0 hδ1 y
  have hlin : HasDerivAt (fun x : ℝ => 2 / (1 - δ) * x) (2 / (1 - δ)) y := by
    simpa using (hasDerivAt_id y).const_mul (2 / (1 - δ))
  have hsig : HasDerivAt (fun x : ℝ => skewSigmoid (2 / (1 - δ) * x))
      (skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) * (2 / (1 - δ))) y :=
    (hasDerivAt_skewSigmoid (2 / (1 - δ) * y)).comp y hlin
  have hinner : HasDerivAt (fun x : ℝ => δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * x))
      (4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y))) y :=
    ((hasDerivAt_const y δ).fun_add (hsig.const_mul (2 * (1 - δ)))).congr_deriv
      (by field_simp [h1_ne]; ring)
  have hlog := (Real.hasDerivAt_log harg_pos.ne').comp y hinner
  change HasDerivAt (fun x : ℝ => Real.log (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * x))) _ y
  exact hlog.congr_deriv (by ring)

/-- **Exact 1st-Derivative Mode Match (Cancellation of `τ = (1 - δ)⁻¹`):**
For any `δ ∈ [0, 1)` and any `g` with `g 0 = 0` and `HasDerivAt g g' 0`,
`HasDerivAt (fun s => Real.log (skewTilt1D δ g s)) g' 0`. -/
theorem hasDerivAt_log_skewTilt1D_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {g : ℝ → ℝ} {g' : ℝ} (hg0 : g 0 = 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun s => Real.log (skewTilt1D δ g s)) g' 0 := by
  have hlink := hasDerivAt_skewLogTiltLink hδ0 hδ1 (g 0)
  have hcomp : HasDerivAt (fun s => skewLogTiltLink δ (g s))
      ((4 * skewSigmoid (2 / (1 - δ) * g 0) * (1 - skewSigmoid (2 / (1 - δ) * g 0)) /
        (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g 0))) * g') 0 :=
    hlink.comp 0 hg
  have heq : (fun s => Real.log (skewTilt1D δ g s)) = fun s => skewLogTiltLink δ (g s) := rfl
  rw [heq]
  convert hcomp using 1
  rw [hg0, mul_zero, skewSigmoid_zero]
  have hden : δ + 2 * (1 - δ) * (1 / 2) = 1 := by ring
  rw [hden]
  ring

private theorem dampedCubic1D_denom_pos {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    0 < 1 + γ * s ^ 2 := by
  have := mul_nonneg hγ (sq_nonneg s)
  linarith

private theorem hasDerivAt_dampedCubic1D (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    HasDerivAt (dampedCubic1D c γ)
      (c * s ^ 2 * (3 + γ * s ^ 2) / (1 + γ * s ^ 2) ^ 2) s := by
  have hden_pos := dampedCubic1D_denom_pos hγ s
  have hnum : HasDerivAt (fun x : ℝ => c * x ^ 3) (3 * c * s ^ 2) s :=
    ((hasDerivAt_pow 3 s).const_mul c).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => 1 + γ * x ^ 2) (2 * γ * s) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_pow 2 s).const_mul γ)).congr_deriv (by ring)
  change HasDerivAt (fun x : ℝ => c * x ^ 3 / (1 + γ * x ^ 2)) _ s
  exact (hnum.fun_div hden hden_pos.ne').congr_deriv (by field_simp [hden_pos.ne']; ring)

private theorem hasDerivAt_dampedCubic1D_deriv (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ 2 * (3 + γ * x ^ 2) / (1 + γ * x ^ 2) ^ 2)
      (2 * c * s * (3 - γ * s ^ 2) / (1 + γ * s ^ 2) ^ 3) s := by
  have hden_pos := dampedCubic1D_denom_pos hγ s
  have hnum : HasDerivAt (fun x : ℝ => c * x ^ 2 * (3 + γ * x ^ 2))
      (c * (6 * s + 4 * γ * s ^ 3)) s := by
    have hrew : (fun x : ℝ => c * x ^ 2 * (3 + γ * x ^ 2)) =
        fun x => 3 * c * x ^ 2 + c * γ * x ^ 4 := by
      funext x; ring
    rw [hrew]
    exact (((hasDerivAt_pow 2 s).const_mul (3 * c)).fun_add
      ((hasDerivAt_pow 4 s).const_mul (c * γ))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (1 + γ * x ^ 2) ^ 2)
      (4 * γ * s * (1 + γ * s ^ 2)) s := by
    have hbase : HasDerivAt (fun x : ℝ => 1 + γ * x ^ 2) (2 * γ * s) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_pow 2 s).const_mul γ)).congr_deriv (by ring)
    exact (hbase.pow 2).congr_deriv (by ring)
  exact (hnum.fun_div hden (pow_ne_zero 2 hden_pos.ne')).congr_deriv
    (by field_simp [hden_pos.ne']; ring)

private theorem hasDerivAt_dampedCubic1D_second_zero (c γ : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * c * x * (3 - γ * x ^ 2) / (1 + γ * x ^ 2) ^ 3)
      (6 * c) 0 := by
  have hden_pos : (0 : ℝ) < 1 + γ * (0 : ℝ) ^ 2 := by norm_num
  have hnum : HasDerivAt (fun x : ℝ => 2 * c * x * (3 - γ * x ^ 2)) (6 * c) 0 := by
    have hrew : (fun x : ℝ => 2 * c * x * (3 - γ * x ^ 2)) =
        fun x => 6 * c * x - 2 * c * γ * x ^ 3 := by
      funext x; ring
    rw [hrew]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (6 * c)).fun_sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 * c * γ))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (1 + γ * x ^ 2) ^ 3) 0 0 := by
    have hbase : HasDerivAt (fun x : ℝ => 1 + γ * x ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul γ)).congr_deriv
        (by ring)
    exact (hbase.pow 3).congr_deriv (by ring)
  exact (hnum.fun_div hden (pow_ne_zero 3 hden_pos.ne')).congr_deriv (by ring)

private theorem differentiable_skewLogTiltLink_deriv {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Differentiable ℝ (fun y : ℝ =>
      4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) /
        (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))) := by
  intro y
  have hsig : DifferentiableAt ℝ (fun x : ℝ => skewSigmoid (2 / (1 - δ) * x)) y :=
    ((hasDerivAt_skewSigmoid (2 / (1 - δ) * y)).comp y
      ((hasDerivAt_id y).const_mul (2 / (1 - δ)))).differentiableAt
  have hnum : DifferentiableAt ℝ
      (fun x : ℝ => 4 * skewSigmoid (2 / (1 - δ) * x) * (1 - skewSigmoid (2 / (1 - δ) * x))) y :=
    (hsig.const_mul 4).mul ((differentiableAt_const (1 : ℝ)).sub hsig)
  have hden : DifferentiableAt ℝ
      (fun x : ℝ => δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * x)) y :=
    (differentiableAt_const δ).add (hsig.const_mul (2 * (1 - δ)))
  exact hnum.div hden (skewLogTiltLink_arg_pos hδ0 hδ1 y).ne'

/-- **Exact Vanishing 2nd Derivative (Mode Curvature / Hessian Preservation):**
For `δ ∈ [0, 1)`, `γ ≥ 0`, and any cubic skewness `c`, the 2nd derivative of
`s ↦ log (skewTilt1D δ (dampedCubic1D c γ) s)` at `s = 0` equals `0`. -/
theorem dampedCubic_log_skewTilt_second_deriv_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s))) 0 0 := by
  let F' : ℝ → ℝ := fun y =>
    4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) /
      (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))
  let g' : ℝ → ℝ := fun s => c * s ^ 2 * (3 + γ * s ^ 2) / (1 + γ * s ^ 2) ^ 2
  have hderiv_eq : deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s)) =
      fun s => F' (dampedCubic1D c γ s) * g' s := by
    funext s
    have hcomp : HasDerivAt (fun x => skewLogTiltLink δ (dampedCubic1D c γ x))
        (F' (dampedCubic1D c γ s) * g' s) s :=
      (hasDerivAt_skewLogTiltLink hδ0 hδ1 (dampedCubic1D c γ s)).comp s
        (hasDerivAt_dampedCubic1D c hγ s)
    exact hcomp.deriv
  rw [hderiv_eq]
  have hF'g : DifferentiableAt ℝ (fun s => F' (dampedCubic1D c γ s)) 0 :=
    (differentiable_skewLogTiltLink_deriv hδ0 hδ1 (dampedCubic1D c γ 0)).comp 0
      (hasDerivAt_dampedCubic1D c hγ 0).differentiableAt
  have hg'0 : HasDerivAt g' 0 0 := by
    simpa [g'] using hasDerivAt_dampedCubic1D_deriv c hγ 0
  have hmul := hF'g.hasDerivAt.fun_mul hg'0
  have hg'val : g' 0 = 0 := by simp [g']
  rw [hg'val] at hmul
  convert hmul using 1
  ring

/-- **Exact 3rd-Derivative Match (`6 c`) at the Mode:**
For `δ ∈ [0, 1)`, `γ ≥ 0`, and any cubic skewness `c`, the 3rd derivative of
`s ↦ log (skewTilt1D δ (dampedCubic1D c γ) s)` at `s = 0` equals `6 * c`. -/
theorem dampedCubic_log_skewTilt_third_deriv_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (deriv (deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s))))
      (6 * c) 0 := by
  let F' : ℝ → ℝ := fun y =>
    4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) /
      (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))
  let F'' : ℝ → ℝ := deriv F'
  let g : ℝ → ℝ := dampedCubic1D c γ
  let g' : ℝ → ℝ := fun s => c * s ^ 2 * (3 + γ * s ^ 2) / (1 + γ * s ^ 2) ^ 2
  let g'' : ℝ → ℝ := fun s => 2 * c * s * (3 - γ * s ^ 2) / (1 + γ * s ^ 2) ^ 3
  have hF'_diff : Differentiable ℝ F' := differentiable_skewLogTiltLink_deriv hδ0 hδ1
  have hderiv1 : deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s)) =
      fun s => F' (g s) * g' s := by
    funext s
    have hcomp : HasDerivAt (fun x => skewLogTiltLink δ (g x)) (F' (g s) * g' s) s :=
      (hasDerivAt_skewLogTiltLink hδ0 hδ1 (g s)).comp s (hasDerivAt_dampedCubic1D c hγ s)
    exact hcomp.deriv
  have hderiv2 : deriv (deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s))) =
      fun s => F'' (g s) * (g' s) ^ 2 + F' (g s) * g'' s := by
    rw [hderiv1]
    funext s
    have h1 : HasDerivAt (fun x => F' (g x)) (F'' (g s) * g' s) s :=
      (hF'_diff (g s)).hasDerivAt.comp s (hasDerivAt_dampedCubic1D c hγ s)
    have h2 : HasDerivAt g' (g'' s) s := hasDerivAt_dampedCubic1D_deriv c hγ s
    have hmul := h1.fun_mul h2
    have hrew : F'' (g s) * g' s * g' s + F' (g s) * g'' s =
        F'' (g s) * (g' s) ^ 2 + F' (g s) * g'' s := by ring
    rw [hrew] at hmul
    exact hmul.deriv
  rw [hderiv2]
  have hterm1 : HasDerivAt (fun s => F'' (g s) * (g' s) ^ 2) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg0 : g 0 = 0 := by simp [g, dampedCubic1D]
    have hg'0 : g' 0 = 0 := by simp [g']
    have hF''_bdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℝ), |F'' (g s)| ≤ C := by
      have hF'_deriv_explicit : ∀ y : ℝ, F'' y =
          (4 * (2 / (1 - δ)) * skewSigmoid (2 / (1 - δ) * y) *
              (1 - skewSigmoid (2 / (1 - δ) * y)) * (1 - 2 * skewSigmoid (2 / (1 - δ) * y)) *
              (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y)) -
            (4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y))) ^ 2) /
          (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y)) ^ 2 := by
        intro y
        have h1_ne : 1 - δ ≠ 0 := by linarith
        have harg_pos := skewLogTiltLink_arg_pos hδ0 hδ1 y
        have hlin : HasDerivAt (fun x : ℝ => 2 / (1 - δ) * x) (2 / (1 - δ)) y := by
          simpa using (hasDerivAt_id y).const_mul (2 / (1 - δ))
        have hsig : HasDerivAt (fun x : ℝ => skewSigmoid (2 / (1 - δ) * x))
            (skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) *
              (2 / (1 - δ))) y :=
          (hasDerivAt_skewSigmoid (2 / (1 - δ) * y)).comp y hlin
        have hnum : HasDerivAt
            (fun x : ℝ => 4 * skewSigmoid (2 / (1 - δ) * x) * (1 - skewSigmoid (2 / (1 - δ) * x)))
            (4 * (2 / (1 - δ)) * skewSigmoid (2 / (1 - δ) * y) *
              (1 - skewSigmoid (2 / (1 - δ) * y)) *
              (1 - 2 * skewSigmoid (2 / (1 - δ) * y))) y := by
          have h := (hsig.const_mul 4).fun_mul ((hasDerivAt_const y (1 : ℝ)).fun_sub hsig)
          convert h using 1
          ring
        have hden : HasDerivAt
            (fun x : ℝ => δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * x))
            (4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y))) y := by
          have h := (hasDerivAt_const y δ).fun_add (hsig.const_mul (2 * (1 - δ)))
          convert h using 1
          field_simp [h1_ne]
          ring
        have hq := hnum.fun_div hden harg_pos.ne'
        have hq' := hq.deriv
        convert hq' using 1
        ring
      have hF''_cont : Continuous F'' := by
        have hsig_cont : Continuous (fun y : ℝ => skewSigmoid (2 / (1 - δ) * y)) := by
          have hden_cont : Continuous (fun y : ℝ => (1 : ℝ) + Real.exp (-(2 / (1 - δ) * y))) :=
            continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
          exact hden_cont.inv₀ fun y => by linarith [Real.exp_pos (-(2 / (1 - δ) * y))]
        have heq : F'' = fun y =>
            (4 * (2 / (1 - δ)) * skewSigmoid (2 / (1 - δ) * y) *
                (1 - skewSigmoid (2 / (1 - δ) * y)) * (1 - 2 * skewSigmoid (2 / (1 - δ) * y)) *
                (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y)) -
              (4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y))) ^ 2) /
            (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y)) ^ 2 :=
          funext hF'_deriv_explicit
        rw [heq]
        refine Continuous.div ?_ ?_ (fun y => pow_ne_zero 2 (skewLogTiltLink_arg_pos hδ0 hδ1 y).ne')
        · refine Continuous.sub ?_ ?_
          · exact (((((continuous_const.mul hsig_cont).mul
              (continuous_const.sub hsig_cont)).mul
              (continuous_const.sub (continuous_const.mul hsig_cont))).mul
              (continuous_const.add (continuous_const.mul hsig_cont))))
          · exact ((continuous_const.mul hsig_cont).mul
              (continuous_const.sub hsig_cont)).pow 2
        · exact (continuous_const.add (continuous_const.mul hsig_cont)).pow 2
      have hg_cont : Continuous g := by
        unfold g dampedCubic1D
        exact (continuous_const.mul (continuous_pow 3)).div
          (continuous_const.add (continuous_const.mul (continuous_pow 2)))
          (fun x => (dampedCubic1D_denom_pos hγ x).ne')
      have hcomp_cont : Continuous (fun s => F'' (g s)) := hF''_cont.comp hg_cont
      have htend : Tendsto (fun s => |F'' (g s)|) (𝓝[≠] (0 : ℝ)) (𝓝 |F'' (g 0)|) :=
        (hcomp_cont.abs.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ⟨|F'' (g 0)| + 1, ?_⟩
      exact (htend.eventually (gt_mem_nhds (by linarith))).mono fun s hs => hs.le
    obtain ⟨C, hC⟩ := hF''_bdd
    have hq_tend : Tendsto (fun s : ℝ => s⁻¹ * (g' s) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hrew : ∀ s : ℝ, s ≠ 0 →
          s⁻¹ * (g' s) ^ 2 = c ^ 2 * s ^ 3 * (3 + γ * s ^ 2) ^ 2 / (1 + γ * s ^ 2) ^ 4 := by
        intro s hs
        simp only [g']
        field_simp [hs, (dampedCubic1D_denom_pos hγ s).ne']
      have hcont : Continuous (fun s : ℝ =>
          c ^ 2 * s ^ 3 * (3 + γ * s ^ 2) ^ 2 / (1 + γ * s ^ 2) ^ 4) :=
        ((continuous_const.mul (continuous_pow 3)).mul
          ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2)).div
          ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 4)
          (fun x => pow_ne_zero 4 (dampedCubic1D_denom_pos hγ x).ne')
      have hlim : Tendsto (fun s : ℝ =>
          c ^ 2 * s ^ 3 * (3 + γ * s ^ 2) ^ 2 / (1 + γ * s ^ 2) ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ =>
            c ^ 2 * s ^ 3 * (3 + γ * s ^ 2) ^ 2 / (1 + γ * s ^ 2) ^ 4) (𝓝[≠] (0 : ℝ))
            (𝓝 (c ^ 2 * (0 : ℝ) ^ 3 * (3 + γ * (0 : ℝ) ^ 2) ^ 2 /
              (1 + γ * (0 : ℝ) ^ 2) ^ 4)) :=
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h0
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hrew s hs).symm
    refine squeeze_zero_norm' ?_ (by simpa using hq_tend.abs.const_mul C)
    filter_upwards [hC] with s hs
    simp only [smul_eq_mul, zero_add, hg'0, sq, mul_zero, sub_zero, Real.norm_eq_abs, abs_mul]
    have hmul_eq : |s⁻¹| * (|F'' (g s)| * (|g' s| * |g' s|)) =
        |F'' (g s)| * (|s⁻¹| * (|g' s| * |g' s|)) := by ring
    rw [hmul_eq]
    have hnn : 0 ≤ |s⁻¹| * (|g' s| * |g' s|) := by positivity
    simpa [abs_mul, sq] using mul_le_mul_of_nonneg_right hs hnn
  have hterm2 : HasDerivAt (fun s => F' (g s) * g'' s) (6 * c) 0 := by
    have h1 : DifferentiableAt ℝ (fun s => F' (g s)) 0 :=
      (hF'_diff (g 0)).comp 0 (hasDerivAt_dampedCubic1D c hγ 0).differentiableAt
    have h2 : HasDerivAt g'' (6 * c) 0 := hasDerivAt_dampedCubic1D_second_zero c γ
    have hmul := h1.hasDerivAt.fun_mul h2
    have hF'0 : F' (g 0) = 1 := by
      have hg0 : g 0 = 0 := by simp [g, dampedCubic1D]
      simp only [F', hg0, mul_zero, skewSigmoid_zero]
      have hden : δ + 2 * (1 - δ) * (1 / 2) = 1 := by ring
      rw [hden]
      ring
    have hg''0 : g'' 0 = 0 := by simp [g'']
    rw [hF'0, hg''0, mul_zero, zero_add, one_mul] at hmul
    exact hmul
  have hsum := hterm1.fun_add hterm2
  simpa using hsum

/-- **Exact 3rd-Order Taylor Remainder (`O(s^5)` in 1D):**
For `δ ∈ [0, 1)`, `γ ≥ 0`, and any `c : ℝ`,
`Real.log (skewTilt1D δ (dampedCubic1D c γ) s) - c * s ^ 3 =O[𝓝 0] (fun s => s ^ 5)`. -/
theorem dampedCubic_log_skewTilt_isBigO_pow_five {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun s : ℝ => Real.log (skewTilt1D δ (dampedCubic1D c γ) s) - c * s ^ 3) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 5) := by
  let F : ℝ → ℝ := skewLogTiltLink δ
  let F' : ℝ → ℝ := fun y =>
    4 * skewSigmoid (2 / (1 - δ) * y) * (1 - skewSigmoid (2 / (1 - δ) * y)) /
      (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))
  have hF_diff : ∀ y : ℝ, HasDerivAt F (F' y) y := hasDerivAt_skewLogTiltLink hδ0 hδ1
  have hF'_diff : Differentiable ℝ F' := differentiable_skewLogTiltLink_deriv hδ0 hδ1
  have hF0 : F 0 = 0 := by
    unfold F skewLogTiltLink
    rw [mul_zero, skewSigmoid_zero]
    have h1 : δ + 2 * (1 - δ) * (1 / 2) = 1 := by ring
    rw [h1, Real.log_one]
  have hF'0 : F' 0 = 1 := by
    simp only [F', mul_zero, skewSigmoid_zero]
    have h1 : δ + 2 * (1 - δ) * (1 / 2) = 1 := by ring
    rw [h1]
    ring
  have hF_lip : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ y in 𝓝 (0 : ℝ), |F' y - 1| ≤ C₁ * |y| := by
    have hbigO : (fun y : ℝ => F' y - F' 0) =O[𝓝 (0 : ℝ)] (fun y : ℝ => y - 0) :=
      (hF'_diff 0).isBigO_sub
    rw [Asymptotics.isBigO_iff] at hbigO
    obtain ⟨C₁, hC₁⟩ := hbigO
    refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
    filter_upwards [hC₁] with y hy
    simp only [hF'0, sub_zero, Real.norm_eq_abs] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨C₁, hC₁_nn, hF'_ev⟩ := hF_lip
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hF'_ev
  have hF_quad : ∀ y : ℝ, |y| < r → |F y - y| ≤ C₁ * y ^ 2 := by
    intro y hy
    have hsub : ∀ z ∈ Set.uIcc (0 : ℝ) y, |F' z - 1| ≤ C₁ * |y| := by
      intro z hz
      have hzbar : |z| ≤ |y| := by
        rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hz_lt : dist z 0 < r := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hzbar hy
      exact (hr_sub hz_lt).trans (mul_le_mul_of_nonneg_left hzbar hC₁_nn)
    have hderiv_diff : ∀ z ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun x : ℝ => F x - x) (F' z - 1) z := fun z _ =>
      (hF_diff z).sub (hasDerivAt_id z)
    have hmv : ‖(F y - y) - (F 0 - 0)‖ ≤ (C₁ * |y|) * ‖y - 0‖ := by
      by_cases hy0 : 0 ≤ y
      · have hIcc : Set.uIcc (0 : ℝ) y = Set.Icc 0 y := Set.uIcc_of_le hy0
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => F x - x) (f' := fun z => F' z - 1)
          (s := Set.Icc 0 y) (C := C₁ * |y|)
          (fun z hz => (hderiv_diff z (hIcc.symm ▸ hz)).hasDerivWithinAt)
          (fun z hz => by simpa [Real.norm_eq_abs] using hsub z (hIcc.symm ▸ hz))
          (convex_Icc 0 y) (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0)
        simpa using h
      · have hy_le : y ≤ 0 := le_of_not_ge hy0
        have hIcc : Set.uIcc (0 : ℝ) y = Set.Icc y 0 := Set.uIcc_of_ge hy_le
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => F x - x) (f' := fun z => F' z - 1)
          (s := Set.Icc y 0) (C := C₁ * |y|)
          (fun z hz => (hderiv_diff z (hIcc.symm ▸ hz)).hasDerivWithinAt)
          (fun z hz => by simpa [Real.norm_eq_abs] using hsub z (hIcc.symm ▸ hz))
          (convex_Icc y 0) (Set.right_mem_Icc.mpr hy_le) (Set.left_mem_Icc.mpr hy_le)
        simpa using h
    simp only [hF0, sub_zero, Real.norm_eq_abs] at hmv
    simpa [mul_assoc, sq, abs_mul_abs_self] using hmv
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₁ * c ^ 2 + |c| * γ, ?_⟩
  have hg_cont : Continuous (dampedCubic1D c γ) :=
    (continuous_const.mul (continuous_pow 3)).div
      (continuous_const.add (continuous_const.mul (continuous_pow 2)))
      (fun x => (dampedCubic1D_denom_pos hγ x).ne')
  have hg_tend : Tendsto (dampedCubic1D c γ) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [dampedCubic1D] using hg_cont.tendsto 0
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), |dampedCubic1D c γ s| < r := by
    filter_upwards [hg_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hr_pos)] with s hs
    simpa [Real.dist_eq] using hs
  have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    have : |s| < 1 := by simpa [Real.dist_eq] using hs
    exact this.le
  filter_upwards [hev1, hev2] with s hs_r hs_le
  have hden_ge : 1 ≤ 1 + γ * s ^ 2 := by
    have := mul_nonneg hγ (sq_nonneg s)
    linarith
  have hden_pos : 0 < 1 + γ * s ^ 2 := by linarith
  have hsplit : Real.log (skewTilt1D δ (dampedCubic1D c γ) s) - c * s ^ 3 =
      (F (dampedCubic1D c γ s) - dampedCubic1D c γ s) +
        (dampedCubic1D c γ s - c * s ^ 3) := by
    change F (dampedCubic1D c γ s) - c * s ^ 3 = _
    ring
  have hpart1 : |F (dampedCubic1D c γ s) - dampedCubic1D c γ s| ≤ C₁ * c ^ 2 * |s ^ 5| := by
    have h1 := hF_quad (dampedCubic1D c γ s) hs_r
    have h2 : (dampedCubic1D c γ s) ^ 2 ≤ c ^ 2 * s ^ 6 := by
      unfold dampedCubic1D
      rw [div_pow, mul_pow, ← pow_mul]
      have hden_sq : 1 ≤ (1 + γ * s ^ 2) ^ 2 := by nlinarith
      have hnum_nn : 0 ≤ c ^ 2 * s ^ (3 * 2) := by
        have hs6 : 0 ≤ s ^ (3 * 2) := by
          rw [show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul]
          exact pow_nonneg (sq_nonneg s) 3
        exact mul_nonneg (sq_nonneg c) hs6
      exact div_le_self hnum_nn hden_sq
    have h3 : s ^ 6 ≤ |s ^ 5| := by
      rw [abs_pow]
      have h6 : s ^ 6 = |s| ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
      rw [h6]
      have h5 : |s| ^ 6 = |s| ^ 5 * |s| := by ring
      rw [h5]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg s) 5) hs_le
    calc
      |F (dampedCubic1D c γ s) - dampedCubic1D c γ s| ≤ C₁ * (dampedCubic1D c γ s) ^ 2 := h1
      _ ≤ C₁ * (c ^ 2 * s ^ 6) := mul_le_mul_of_nonneg_left h2 hC₁_nn
      _ ≤ C₁ * (c ^ 2 * |s ^ 5|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg c)) hC₁_nn
      _ = C₁ * c ^ 2 * |s ^ 5| := by ring
  have hpart2 : |dampedCubic1D c γ s - c * s ^ 3| ≤ |c| * γ * |s ^ 5| := by
    have hdiff : dampedCubic1D c γ s - c * s ^ 3 =
        -(c * γ * s ^ 5) / (1 + γ * s ^ 2) := by
      unfold dampedCubic1D
      field_simp [hden_pos.ne']
      ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_nonneg hγ]
    exact div_le_self (by positivity) hden_ge
  simp only [Real.norm_eq_abs]
  rw [hsplit]
  calc
    |(F (dampedCubic1D c γ s) - dampedCubic1D c γ s) + (dampedCubic1D c γ s - c * s ^ 3)|
        ≤ |F (dampedCubic1D c γ s) - dampedCubic1D c γ s| +
            |dampedCubic1D c γ s - c * s ^ 3| := abs_add_le _ _
    _ ≤ C₁ * c ^ 2 * |s ^ 5| + |c| * γ * |s ^ 5| := add_le_add hpart1 hpart2
    _ = (C₁ * c ^ 2 + |c| * γ) * |s ^ 5| := by ring

/-- **Directional Multi-Dimensional 3rd-Order Mode Jet Match (`O(s^5)` Along Every Ray):**
Along any ray `s ↦ s • v` in `ℝ^d`, for any homogeneous cubic skewness `c3`
(`c3 (s • v) = s^3 * c3 v`) and `γ ≥ 0`,
`Real.log (skewTilt δ (dampedCubicJet c3 γ) (s • v)) - c3 v * s ^ 3 =O[𝓝 0] (fun s => s ^ 5)`. -/
theorem dampedCubicJet_log_skewTilt_ray_isBigO_pow_five {d : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c3 : (Fin d → ℝ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (v : Fin d → ℝ) (hcube : ∀ s : ℝ, c3 (s • v) = s ^ 3 * c3 v) :
    (fun s : ℝ => Real.log (skewTilt δ (dampedCubicJet c3 γ) (s • v)) - c3 v * s ^ 3) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 5) := by
  have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hray : ∀ s : ℝ,
      skewTilt δ (dampedCubicJet c3 γ) (s • v) =
        skewTilt1D δ (dampedCubic1D (c3 v) (γ * (v ⬝ᵥ v))) s := by
    intro s
    unfold skewTilt skewTilt1D dampedCubicJet dampedCubic1D
    rw [hcube s, smul_dotProduct, dotProduct_smul]
    congr 3
    simp only [smul_eq_mul]
    ring
  simp_rw [hray]
  exact dampedCubic_log_skewTilt_isBigO_pow_five hδ0 hδ1 (c3 v) (mul_nonneg hγ hvv_nn)

/-! ### Negative Control (Naive Polynomial Edgeworth) & Concrete Student-t Witnesses -/

/-- **Negative Control (Naive Gaussian Edgeworth Failure):**
For every nonzero skewness `c ≠ 0`, the naive polynomial Edgeworth factor `1 + c * u^3`
attains strictly negative values (invalidating density positivity). -/
theorem naiveEdgeworth_negative_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ∃ u : ℝ, naiveEdgeworthFactor c u < 0 := by
  unfold naiveEdgeworthFactor
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨2 / (-c) + 1, ?_⟩
    have hmc : 0 < -c := by linarith
    have hu1 : 1 ≤ 2 / (-c) + 1 := by
      have : 0 < 2 / (-c) := div_pos two_pos hmc
      linarith
    have hu2 : 2 / (-c) + 1 ≤ (2 / (-c) + 1) ^ 2 := by nlinarith
    have hu3 : 2 / (-c) + 1 ≤ (2 / (-c) + 1) ^ 3 := by nlinarith
    have hprod : (-c) * (2 / (-c) + 1) = 2 + (-c) := by
      field_simp [hmc.ne']
      ring
    nlinarith
  · refine ⟨-(2 / c + 1), ?_⟩
    have hu1 : 1 ≤ 2 / c + 1 := by
      have : 0 < 2 / c := div_pos two_pos hpos
      linarith
    have hu2 : 2 / c + 1 ≤ (2 / c + 1) ^ 2 := by nlinarith
    have hu3 : 2 / c + 1 ≤ (2 / c + 1) ^ 3 := by nlinarith
    have hprod : c * (2 / c + 1) = 2 + c := by
      field_simp [hpos.ne']
    have hneg_cube : (-(2 / c + 1)) ^ 3 = -(2 / c + 1) ^ 3 := by ring
    nlinarith

theorem naiveEdgeworth_witness_neg :
    naiveEdgeworthFactor 1 (-2) = -7 ∧ naiveEdgeworthFactor 1 (-2) < 0 := by
  unfold naiveEdgeworthFactor
  norm_num

/-- Centered multivariate Student-t density `mvStudentTPdf ν S` is strictly positive and even
(`t(-u) = t(u)`) in arbitrary dimension `d` for every `ν` and covariance matrix `S`. -/
theorem mvStudentTPdf_even_and_pos {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) :
    mvStudentTPdf ν S (-u) = mvStudentTPdf ν S u ∧ 0 < mvStudentTPdf ν S u := by
  unfold mvStudentTPdf mvStudentTLogPdf
  refine ⟨?_, Real.exp_pos _⟩
  simp only [sub_zero, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **Concrete Non-Vacuity Witness (1D Cauchy / Student-t with `ν = 1`, `δ = 1/4`):**
Instantiates the Section 2 normalization and envelope stack on the exact normalized 1D
Student-t(`ν = 1`) density `mvStudentTPdf 1 1` with cubic skewness `c3(u) = (u 0)^3`,
damping `γ = 1`, and floor `δ = 1/4`, proving strict positivity, heavy-tail envelope
`(1/4) t ≤ q ≤ (7/4) t`, and exact unit integral `∫ u, q u = 1` (the `O(s^5)` cubic mode-jet
match is proved separately in `dampedCubicJet_log_skewTilt_ray_isBigO_pow_five`). -/
theorem mvStudentT_skewDensity_cauchy_witness :
    let t : (Fin 1 → ℝ) → ℝ := mvStudentTPdf 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let g : (Fin 1 → ℝ) → ℝ := dampedCubicJet (fun u => (u 0) ^ 3) 1
    (∀ u, 0 < skewDensity t (1 / 4) g u) ∧
      (∀ u, (1 / 4 : ℝ) * t u ≤ skewDensity t (1 / 4) g u ∧
        skewDensity t (1 / 4) g u ≤ (7 / 4 : ℝ) * t u) ∧
      ∫ u : Fin 1 → ℝ, skewDensity t (1 / 4) g u = 1 := by
  intro t g
  have ht_formula : ∀ u : Fin 1 → ℝ, t u = (Real.pi * (1 + (u 0) ^ 2))⁻¹ := by
    intro u
    change Real.exp (mvStudentTLogPdf 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) u) = _
    unfold mvStudentTLogPdf
    simp only [Nat.cast_one, Matrix.det_one, Real.log_one, mul_zero, sub_zero, inv_one,
      one_mulVec, one_mul, div_one, Fin.sum_univ_one, dotProduct]
    have hG1 : Real.Gamma ((1 + 1) / 2 : ℝ) = 1 := by
      norm_num [Real.Gamma_one]
    have hGhalf : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    have h1 : (1 + 1) / 2 = (1 : ℝ) := by norm_num
    rw [hG1, Real.log_one, hGhalf, h1, one_mul, Real.log_sqrt Real.pi_pos.le]
    have hcomb :
        0 - Real.log Real.pi / 2 - 1 / 2 * Real.log Real.pi - Real.log (1 + u 0 * u 0) =
          -(Real.log (Real.pi * (1 + (u 0) ^ 2))) := by
      rw [Real.log_mul Real.pi_pos.ne' (by nlinarith : 1 + (u 0) ^ 2 ≠ 0), sq]
      ring
    rw [hcomb, Real.exp_neg, Real.exp_log (mul_pos Real.pi_pos (by positivity))]
  have hequiv : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have h1d_int : Integrable (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) (volume : Measure ℝ) := by
    have hrew : (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) =
        fun x => Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
      funext x; rw [mul_inv]
    rw [hrew]
    exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  have ht_int : Integrable t (volume : Measure (Fin 1 → ℝ)) := by
    have hcomp : t = (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) ∘
        (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
      funext u; exact ht_formula u
    rw [hcomp]
    exact hequiv.integrable_comp_of_integrable h1d_int
  have ht_one : ∫ u : Fin 1 → ℝ, t u = 1 := by
    have hcomp : ∀ u : Fin 1 → ℝ,
        t u = (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) ((MeasurableEquiv.funUnique (Fin 1) ℝ) u) :=
      fun u => ht_formula u
    simp_rw [hcomp]
    rw [hequiv.integral_comp' (g := fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹)]
    have hrew : (fun x : ℝ => (Real.pi * (1 + x ^ 2))⁻¹) =
        fun x => Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
      funext x; rw [mul_inv]
    rw [hrew, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne']
  have hg_odd : ∀ u : Fin 1 → ℝ, g (-u) = -g u :=
    dampedCubicJet_odd (fun u => (u 0) ^ 3) 1 (fun u => by change (-u 0) ^ 3 = -(u 0) ^ 3; ring)
  have hg_meas : Measurable g := by
    unfold g dampedCubicJet
    have hnum : Measurable (fun u : Fin 1 → ℝ => (u 0) ^ 3) := (measurable_pi_apply 0).pow_const 3
    have hden_eq : (fun u : Fin 1 → ℝ => 1 + 1 * (u ⬝ᵥ u)) =
        fun u => 1 + 1 * (u 0 * u 0) := by
      funext u; simp [dotProduct]
    have hden : Measurable (fun u : Fin 1 → ℝ => 1 + 1 * (u ⬝ᵥ u)) := by
      rw [hden_eq]
      exact measurable_const.add (measurable_const.mul
        ((measurable_pi_apply 0).mul (measurable_pi_apply 0)))
    exact hnum.div hden
  refine ⟨fun u => skewDensity_pos (by norm_num) (by norm_num) g (mvStudentTPdf_even_and_pos 1 1 u).2,
    fun u => ?_,
    skewDensity_integral_eq_one (by norm_num) (by norm_num)
      (fun u => (mvStudentTPdf_even_and_pos 1 1 u).1)
      (fun u => (mvStudentTPdf_even_and_pos 1 1 u).2.le)
      ht_int ht_one hg_odd hg_meas⟩
  have ⟨hlb, hub⟩ := skewDensity_envelope (δ := 1 / 4) (by norm_num) g
    (mvStudentTPdf_even_and_pos 1 1 u).2.le
  exact ⟨hlb, by linarith⟩

end NumenomicsPPL

import Cascade.Specs.Milestone3Spec
import Cascade.Transforms.FunnelBasic

/-!
# Track M1 — Multi-Driver Rotation-Equivariant CGTT & Hessian Commutator Subspace Discovery

Formalizes the algebraic and analytic foundations for Track M1:

1. **Exact block-triangular bijectivity & inverse** (`cgtt_left_inverse`, `cgtt_right_inverse`,
   `cgtt_latent_bijective`, and ambient frame composition `cgtt_ambient_left_inverse`,
   `cgtt_ambient_right_inverse`, `cgtt_ambient_bijective`) for arbitrary driver-dependent
   `meanFn` and `logPrecFn` — demonstrating that imperfect driver-conditional fits never break
   bijectivity.
2. **Two-branch `logaddexp` precision interpolation & Jacobian product** (`twoBranchLogPrec_eq_log`,
   `twoBranchPrec_eq_add`, `cgtt_jacobian_prod`, `cgtt_jacobian_prod_pos`) and the conditional
   Gaussian pullback factorization (`B1-T2`, `cgtt_cond_gauss_pullback_factor`).
3. **Generic-anchor Hessian commutator algebra** (`hessian_commutator_transverse_block`,
   `hessian_commutator_transverse_block_of_diagonal`, `hessian_commutator_transverse_kernel`)
   for non-Gaussian diagonal fibers in an orthogonal `[A, Q]` frame.
4. **Gaussian-fiber transverse score-difference identity** (`gaussFiber_second_diff`,
   `hasFDerivAt_gaussFiberPotential_y`, `gaussFiberGradY_second_diff_zero`,
   `gaussFiberGradA_second_diff`) proving that pure fiber second differences annihilate the
   fiber score while isolating driver-coordinate Hessian variation.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace Cascade.MultiDriverCgtt

open Cascade

/-! ## Section 1: Exact Block-Triangular Bijectivity & Ambient Frame Composition -/

/-- Latent-frame forward map of a multi-driver rotation-equivariant Conditional Gaussian
Triangular Transport (CGTT):
`(a, ε) ↦ (a, Q (meanFn(a) + exp(-logPrecFn(a) / 2) ⊙ ε))`. -/
def cgttLatentFwd {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : Vec r × Vec m) : Vec r × Vec m :=
  (x.1, Q *ᵥ (fun j => meanFn x.1 j + Real.exp (-logPrecFn x.1 j / 2) * x.2 j))

/-- Latent-frame inverse map of CGTT:
`(a, b) ↦ (a, exp(logPrecFn(a) / 2) ⊙ (Qᵀ b - meanFn(a)))`. -/
def cgttLatentInv {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (y : Vec r × Vec m) : Vec r × Vec m :=
  (y.1, fun j => Real.exp (logPrecFn y.1 j / 2) * ((Qᵀ *ᵥ y.2) j - meanFn y.1 j))

/-- Exact left inverse of `cgttLatentFwd` for arbitrary `meanFn` and `logPrecFn`. -/
theorem cgtt_left_inverse {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (x : Vec r × Vec m) :
    cgttLatentInv meanFn logPrecFn Q (cgttLatentFwd meanFn logPrecFn Q x) = x := by
  rcases x with ⟨a, eps⟩
  refine Prod.ext rfl ?_
  funext j
  simp only [cgttLatentInv, cgttLatentFwd, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hexp : Real.exp (logPrecFn a j / 2) * Real.exp (-logPrecFn a j / 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : logPrecFn a j / 2 + -logPrecFn a j / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  calc
    Real.exp (logPrecFn a j / 2) *
        (meanFn a j + Real.exp (-logPrecFn a j / 2) * eps j - meanFn a j)
      = (Real.exp (logPrecFn a j / 2) * Real.exp (-logPrecFn a j / 2)) * eps j := by ring
    _ = eps j := by rw [hexp, one_mul]

/-- Exact right inverse of `cgttLatentFwd` for arbitrary `meanFn` and `logPrecFn`. -/
theorem cgtt_right_inverse {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQQt : Q * Qᵀ = 1) (y : Vec r × Vec m) :
    cgttLatentFwd meanFn logPrecFn Q (cgttLatentInv meanFn logPrecFn Q y) = y := by
  rcases y with ⟨a, b⟩
  refine Prod.ext rfl ?_
  simp only [cgttLatentFwd, cgttLatentInv]
  have hinner :
      (fun j => meanFn a j + Real.exp (-logPrecFn a j / 2) *
        (Real.exp (logPrecFn a j / 2) * ((Qᵀ *ᵥ b) j - meanFn a j))) = Qᵀ *ᵥ b := by
    funext j
    have hexp : Real.exp (-logPrecFn a j / 2) * Real.exp (logPrecFn a j / 2) = 1 := by
      rw [← Real.exp_add]
      have h0 : -logPrecFn a j / 2 + logPrecFn a j / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      meanFn a j + Real.exp (-logPrecFn a j / 2) *
          (Real.exp (logPrecFn a j / 2) * ((Qᵀ *ᵥ b) j - meanFn a j))
        = meanFn a j + (Real.exp (-logPrecFn a j / 2) * Real.exp (logPrecFn a j / 2)) *
            ((Qᵀ *ᵥ b) j - meanFn a j) := by ring
      _ = (Qᵀ *ᵥ b) j := by rw [hexp, one_mul]; ring
  rw [hinner, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]

/-- Latent-frame CGTT is a bijection for arbitrary `meanFn`, `logPrecFn`, and orthogonal `Q`. -/
theorem cgtt_latent_bijective {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Function.Bijective (cgttLatentFwd meanFn logPrecFn Q) :=
  Function.bijective_iff_has_inverse.2
    ⟨cgttLatentInv meanFn logPrecFn Q,
      cgtt_left_inverse meanFn logPrecFn Q hQtQ,
      cgtt_right_inverse meanFn logPrecFn Q hQQt⟩

/-- Projection onto the orthogonal block frame `[W_a, W_b]`: `θ ↦ (W_aᵀ θ, W_bᵀ θ)`. -/
def frameDecomp {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (θ : Vec d) : Vec r × Vec m :=
  (W_aᵀ *ᵥ θ, W_bᵀ *ᵥ θ)

/-- Reconstruction from the orthogonal block frame `[W_a, W_b]`: `(a, b) ↦ W_a a + W_b b`. -/
def frameRecomp {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (x : Vec r × Vec m) : Vec d :=
  W_a *ᵥ x.1 + W_b *ᵥ x.2

/-- Ambient forward CGTT map conjugated by the orthogonal block frame `[W_a, W_b]`. -/
def cgttAmbientFwd {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (z : Vec d) : Vec d :=
  frameRecomp W_a W_b (cgttLatentFwd meanFn logPrecFn Q (frameDecomp W_a W_b z))

/-- Ambient inverse CGTT map conjugated by the orthogonal block frame `[W_a, W_b]`. -/
def cgttAmbientInv {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (θ : Vec d) : Vec d :=
  frameRecomp W_a W_b (cgttLatentInv meanFn logPrecFn Q (frameDecomp W_a W_b θ))

theorem frameDecomp_frameRecomp {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (x : Vec r × Vec m) :
    frameDecomp W_a W_b (frameRecomp W_a W_b x) = x := by
  have hOrth' : W_bᵀ * W_a = 0 := by
    have h := congrArg Matrix.transpose hOrth
    simpa [Matrix.transpose_mul] using h
  rcases x with ⟨a, b⟩
  refine Prod.ext ?_ ?_
  · simp [frameDecomp, frameRecomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, hWa, hOrth]
  · simp [frameDecomp, frameRecomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, hWb, hOrth']

theorem frameRecomp_frameDecomp {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (θ : Vec d) :
    frameRecomp W_a W_b (frameDecomp W_a W_b θ) = θ := by
  calc
    frameRecomp W_a W_b (frameDecomp W_a W_b θ)
      = (W_a * W_aᵀ) *ᵥ θ + (W_b * W_bᵀ) *ᵥ θ := by
          simp [frameRecomp, frameDecomp, Matrix.mulVec_mulVec]
    _ = (W_a * W_aᵀ + W_b * W_bᵀ) *ᵥ θ := by rw [Matrix.add_mulVec]
    _ = θ := by rw [hCompl, Matrix.one_mulVec]

theorem cgtt_ambient_left_inverse {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQtQ : Qᵀ * Q = 1) (z : Vec d) :
    cgttAmbientInv W_a W_b meanFn logPrecFn Q
      (cgttAmbientFwd W_a W_b meanFn logPrecFn Q z) = z := by
  simp only [cgttAmbientInv, cgttAmbientFwd]
  rw [frameDecomp_frameRecomp W_a W_b hWa hWb hOrth,
    cgtt_left_inverse meanFn logPrecFn Q hQtQ,
    frameRecomp_frameDecomp W_a W_b hCompl]

theorem cgtt_ambient_right_inverse {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQQt : Q * Qᵀ = 1) (θ : Vec d) :
    cgttAmbientFwd W_a W_b meanFn logPrecFn Q
      (cgttAmbientInv W_a W_b meanFn logPrecFn Q θ) = θ := by
  simp only [cgttAmbientFwd, cgttAmbientInv]
  rw [frameDecomp_frameRecomp W_a W_b hWa hWb hOrth,
    cgtt_right_inverse meanFn logPrecFn Q hQQt,
    frameRecomp_frameDecomp W_a W_b hCompl]

theorem cgtt_ambient_bijective {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Function.Bijective (cgttAmbientFwd W_a W_b meanFn logPrecFn Q) :=
  Function.bijective_iff_has_inverse.2
    ⟨cgttAmbientInv W_a W_b meanFn logPrecFn Q,
      cgtt_ambient_left_inverse W_a W_b meanFn logPrecFn Q hWa hWb hOrth hCompl hQtQ,
      cgtt_ambient_right_inverse W_a W_b meanFn logPrecFn Q hWa hWb hOrth hCompl hQQt⟩

/-! ## Section 2: Two-Branch `logaddexp` Precision Interpolation, Jacobian Product, & B1-T2 -/

/-- Two-branch `logaddexp` precision interpolation combining two positive precision branches
`exp(logPrecA a j) + exp(logPrecB a j)` (e.g., funnel precision plus constant floor). -/
def twoBranchLogPrec {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m) (a : Vec r) : Vec m :=
  fun j => logAddExp (logPrecA a j) (logPrecB a j)

theorem twoBranchLogPrec_eq_log {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    twoBranchLogPrec logPrecA logPrecB a j =
      Real.log (Real.exp (logPrecA a j) + Real.exp (logPrecB a j)) :=
  Cascade.FunnelBasic.logAddExp_eq_log (logPrecA a j) (logPrecB a j)

theorem twoBranchPrec_eq_add {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    Real.exp (twoBranchLogPrec logPrecA logPrecB a j) =
      Real.exp (logPrecA a j) + Real.exp (logPrecB a j) := by
  rw [twoBranchLogPrec_eq_log, Real.exp_log (by positivity)]

theorem twoBranchScale_sq_inv {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    (Real.exp (-twoBranchLogPrec logPrecA logPrecB a j / 2)) ^ 2 =
      (Real.exp (logPrecA a j) + Real.exp (logPrecB a j))⁻¹ := by
  rw [← twoBranchPrec_eq_add, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Exact Jacobian determinant product of the CGTT transverse block:
`∏ j, exp(-logPrecFn a j / 2) = exp(-(∑ j, logPrecFn a j) / 2)`. -/
theorem cgtt_jacobian_prod {r m : ℕ} (logPrecFn : Vec r → Vec m) (a : Vec r) :
    ∏ j : Fin m, Real.exp (-logPrecFn a j / 2) =
      Real.exp (-(∑ j : Fin m, logPrecFn a j) / 2) := by
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-- Strict positivity of the CGTT Jacobian product (independent of `meanFn`). -/
theorem cgtt_jacobian_prod_pos {r m : ℕ} (logPrecFn : Vec r → Vec m) (a : Vec r) :
    0 < ∏ j : Fin m, Real.exp (-logPrecFn a j / 2) := by
  rw [cgtt_jacobian_prod]
  exact Real.exp_pos _

/-- Standard 1D normal probability density `(2π)^{-1/2} exp(-x² / 2)`. -/
def stdNormalPdf (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2)

/-- Product of `m` independent 1D standard normal PDFs equals `Cascade.gaussStd m`. -/
theorem prod_stdNormalPdf_eq_gaussStd {m : ℕ} (eps : Vec m) :
    ∏ j : Fin m, stdNormalPdf (eps j) = gaussStd m eps := by
  simp only [stdNormalPdf, gaussStd, sqn, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Conditional Gaussian density of `b | a ~ N(Q · meanFn(a), Q diag(e^{-logPrecFn(a)}) Qᵀ)`. -/
def condGaussDensity {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (b : Vec m) : ℝ :=
  let u : Vec m := fun j => (Qᵀ *ᵥ b) j - meanFn a j
  (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    Real.exp ((∑ j : Fin m, logPrecFn a j) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, Real.exp (logPrecFn a j) * (u j) ^ 2)

/-- The diagonalized quadratic form in `condGaussDensity` matches the ambient precision matrix
`Q diag(e^{logPrecFn(a)}) Qᵀ` centered at `Q · meanFn(a)`. -/
theorem condGaussQuadForm_eq {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (a : Vec r) (b : Vec m) :
    vecDot (b - Q *ᵥ meanFn a)
        ((Q * diagonal (fun j => Real.exp (logPrecFn a j)) * Qᵀ) *ᵥ (b - Q *ᵥ meanFn a)) =
      ∑ j : Fin m, Real.exp (logPrecFn a j) * ((Qᵀ *ᵥ b) j - meanFn a j) ^ 2 := by
  set d : Vec m := b - Q *ᵥ meanFn a
  set u : Vec m := Qᵀ *ᵥ d
  have hu : u = fun j => (Qᵀ *ᵥ b) j - meanFn a j := by
    funext j
    simp only [u, d, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec,
      Pi.sub_apply]
  have hQdot : ∀ (x : Vec m) (y : Vec m), vecDot x (Q *ᵥ y) = vecDot (Qᵀ *ᵥ x) y := by
    intro x y
    simp only [vecDot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    vecDot d ((Q * diagonal (fun j => Real.exp (logPrecFn a j)) * Qᵀ) *ᵥ d)
      = vecDot d (Q *ᵥ (diagonal (fun j => Real.exp (logPrecFn a j)) *ᵥ u)) := by
          simp only [u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = vecDot u (diagonal (fun j => Real.exp (logPrecFn a j)) *ᵥ u) := hQdot d _
    _ = ∑ j : Fin m, Real.exp (logPrecFn a j) * ((Qᵀ *ᵥ b) j - meanFn a j) ^ 2 := by
          simp only [vecDot, Matrix.mulVec_diagonal, hu]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-- **B1-T2 (Gaussian Conditional Pullback Factorization)**:
Under `b | a ~ N(Q · meanFn(a), Q diag(e^{-logPrecFn(a)}) Qᵀ)`, pulling back the joint
density `p(a) · p(b | a)` through `cgttLatentFwd` yields the exact product density
`p(a) · ∏ j, stdNormalPdf(ε_j)`. -/
theorem cgtt_cond_gauss_pullback_factor {r m : ℕ} (pA : Vec r → ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQtQ : Qᵀ * Q = 1) (a : Vec r) (eps : Vec m) :
    (pA a * condGaussDensity meanFn logPrecFn Q a
        (cgttLatentFwd meanFn logPrecFn Q (a, eps)).2) *
      (∏ j : Fin m, Real.exp (-logPrecFn a j / 2)) =
      pA a * ∏ j : Fin m, stdNormalPdf (eps j) := by
  rw [prod_stdNormalPdf_eq_gaussStd, cgtt_jacobian_prod]
  simp only [condGaussDensity, cgttLatentFwd, gaussStd, sqn]
  have hu : ∀ j : Fin m,
      (Qᵀ *ᵥ (Q *ᵥ (fun k => meanFn a k + Real.exp (-logPrecFn a k / 2) * eps k))) j -
        meanFn a j = Real.exp (-logPrecFn a j / 2) * eps j := by
    intro j
    rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
    ring
  have hsum :
      ∑ j : Fin m, Real.exp (logPrecFn a j) *
          ((Qᵀ *ᵥ (Q *ᵥ (fun k => meanFn a k + Real.exp (-logPrecFn a k / 2) * eps k))) j -
            meanFn a j) ^ 2 =
        ∑ j : Fin m, eps j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu j, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have h0 : logPrecFn a j + (2 : ℕ) * (-logPrecFn a j / 2) = 0 := by push_cast; ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hsum]
  have hjac :
      Real.exp ((∑ j : Fin m, logPrecFn a j) / 2) *
        Real.exp (-(∑ j : Fin m, logPrecFn a j) / 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : (∑ j : Fin m, logPrecFn a j) / 2 + -(∑ j : Fin m, logPrecFn a j) / 2 = 0 := by
      ring
    rw [h0, Real.exp_zero]
  have hhalf : -(1 / 2 : ℝ) * ∑ j : Fin m, eps j ^ 2 = -0.5 * ∑ j : Fin m, eps j ^ 2 := by
    norm_num
  rw [hhalf]
  calc
    pA a * ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp ((∑ j : Fin m, logPrecFn a j) / 2) *
        Real.exp (-0.5 * ∑ j : Fin m, eps j ^ 2)) *
      Real.exp (-(∑ j : Fin m, logPrecFn a j) / 2)
      = pA a * ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-0.5 * ∑ j : Fin m, eps j ^ 2)) *
          (Real.exp ((∑ j : Fin m, logPrecFn a j) / 2) *
            Real.exp (-(∑ j : Fin m, logPrecFn a j) / 2)) := by ring
    _ = pA a * ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-0.5 * ∑ j : Fin m, eps j ^ 2)) := by
          rw [hjac, mul_one]

/-! ## Section 3: Generic-Anchor Hessian Commutator Algebra (Non-Gaussian Diagonal Fibers) -/

/-- Any two diagonal matrices over `ℝ` commute. -/
theorem diagonal_commute {m : ℕ} (d1 d2 : Vec m) :
    Matrix.diagonal d1 * Matrix.diagonal d2 = Matrix.diagonal d2 * Matrix.diagonal d1 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  ring

/-- **Transverse cancellation of Hessian commutators**:
In an orthogonal splitting `A * Aᵀ + Q * Qᵀ = 1`, when two symmetric Hessians `Hi, Hj` have
commuting transverse blocks `Di = Qᵀ Hi Q` and `Dj = Qᵀ Hj Q`, the transverse block of the
commutator `[Hi, Hj]` collapses to the difference of two rank-`≤ r` products through `A`. -/
theorem hessian_commutator_transverse_block {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (Hi Hj : Matrix (Fin d) (Fin d) ℝ)
    (hCompl : A * Aᵀ + Q * Qᵀ = 1)
    (hHi : Hiᵀ = Hi) (hHj : Hjᵀ = Hj)
    (hComm : (Qᵀ * Hi * Q) * (Qᵀ * Hj * Q) = (Qᵀ * Hj * Q) * (Qᵀ * Hi * Q)) :
    Qᵀ * (Hi * Hj - Hj * Hi) * Q =
      (Aᵀ * Hi * Q)ᵀ * (Aᵀ * Hj * Q) - (Aᵀ * Hj * Q)ᵀ * (Aᵀ * Hi * Q) := by
  have hSplit : ∀ X Y : Matrix (Fin d) (Fin d) ℝ, Xᵀ = X →
      Qᵀ * (X * Y) * Q = (Aᵀ * X * Q)ᵀ * (Aᵀ * Y * Q) + (Qᵀ * X * Q) * (Qᵀ * Y * Q) := by
    intro X Y hX
    have hT : (Aᵀ * X * Q)ᵀ = Qᵀ * X * A := by
      simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
    calc
      Qᵀ * (X * Y) * Q = Qᵀ * X * (1 * Y) * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * X * ((A * Aᵀ + Q * Qᵀ) * Y) * Q := by rw [hCompl]
      _ = Qᵀ * X * (A * Aᵀ * Y + Q * Qᵀ * Y) * Q := by rw [Matrix.add_mul]
      _ = (Qᵀ * X * A) * (Aᵀ * Y * Q) + (Qᵀ * X * Q) * (Qᵀ * Y * Q) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (Aᵀ * X * Q)ᵀ * (Aᵀ * Y * Q) + (Qᵀ * X * Q) * (Qᵀ * Y * Q) := by rw [hT]
  rw [Matrix.mul_sub, Matrix.sub_mul, hSplit Hi Hj hHi, hSplit Hj Hi hHj, hComm]
  abel

/-- Corollary of `hessian_commutator_transverse_block` when both transverse blocks are diagonal. -/
theorem hessian_commutator_transverse_block_of_diagonal {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (Hi Hj : Matrix (Fin d) (Fin d) ℝ) (di dj : Vec m)
    (hCompl : A * Aᵀ + Q * Qᵀ = 1)
    (hHi : Hiᵀ = Hi) (hHj : Hjᵀ = Hj)
    (hDi : Qᵀ * Hi * Q = Matrix.diagonal di) (hDj : Qᵀ * Hj * Q = Matrix.diagonal dj) :
    Qᵀ * (Hi * Hj - Hj * Hi) * Q =
      (Aᵀ * Hi * Q)ᵀ * (Aᵀ * Hj * Q) - (Aᵀ * Hj * Q)ᵀ * (Aᵀ * Hi * Q) := by
  refine hessian_commutator_transverse_block A Q Hi Hj hCompl hHi hHj ?_
  rw [hDi, hDj]
  exact diagonal_commute di dj

/-- **Explicit transverse kernel of Hessian commutators**:
Any transverse direction `Q *ᵥ v` annihilated by the driver–fiber cross blocks `Aᵀ Hi Q`,
`Aᵀ Hj Q` and by their compositions with the fiber blocks `Dj = Qᵀ Hj Q`, `Di = Qᵀ Hi Q`
lies in the exact nullspace of the ambient commutator `Hi * Hj - Hj * Hi`. -/
theorem hessian_commutator_transverse_kernel {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (Hi Hj : Matrix (Fin d) (Fin d) ℝ)
    (hCompl : A * Aᵀ + Q * Qᵀ = 1)
    (hHi : Hiᵀ = Hi) (hHj : Hjᵀ = Hj)
    (hComm : (Qᵀ * Hi * Q) * (Qᵀ * Hj * Q) = (Qᵀ * Hj * Q) * (Qᵀ * Hi * Q))
    (v : Vec m)
    (h1 : (Aᵀ * Hi * Q) *ᵥ v = 0)
    (h2 : (Aᵀ * Hj * Q) *ᵥ v = 0)
    (h3 : (Aᵀ * Hi * Q) *ᵥ ((Qᵀ * Hj * Q) *ᵥ v) = 0)
    (h4 : (Aᵀ * Hj * Q) *ᵥ ((Qᵀ * Hi * Q) *ᵥ v) = 0) :
    (Hi * Hj - Hj * Hi) *ᵥ (Q *ᵥ v) = 0 := by
  set w : Vec d := (Hi * Hj - Hj * Hi) *ᵥ (Q *ᵥ v)
  have hQw : Qᵀ *ᵥ w = 0 := by
    have htrans := hessian_commutator_transverse_block A Q Hi Hj hCompl hHi hHj hComm
    calc
      Qᵀ *ᵥ w = (Qᵀ * (Hi * Hj - Hj * Hi) * Q) *ᵥ v := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Aᵀ * Hi * Q)ᵀ * (Aᵀ * Hj * Q) - (Aᵀ * Hj * Q)ᵀ * (Aᵀ * Hi * Q)) *ᵥ v := by
        rw [htrans]
      _ = (Aᵀ * Hi * Q)ᵀ *ᵥ ((Aᵀ * Hj * Q) *ᵥ v) - (Aᵀ * Hj * Q)ᵀ *ᵥ ((Aᵀ * Hi * Q) *ᵥ v) := by
        rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h2, h1, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]
  have hASplit : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      Aᵀ * (X * Y) * Q = (Aᵀ * X * A) * (Aᵀ * Y * Q) + (Aᵀ * X * Q) * (Qᵀ * Y * Q) := by
    intro X Y
    calc
      Aᵀ * (X * Y) * Q = Aᵀ * X * (1 * Y) * Q := by simp [Matrix.mul_assoc]
      _ = Aᵀ * X * ((A * Aᵀ + Q * Qᵀ) * Y) * Q := by rw [hCompl]
      _ = Aᵀ * X * (A * Aᵀ * Y + Q * Qᵀ * Y) * Q := by rw [Matrix.add_mul]
      _ = (Aᵀ * X * A) * (Aᵀ * Y * Q) + (Aᵀ * X * Q) * (Qᵀ * Y * Q) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hAw : Aᵀ *ᵥ w = 0 := by
    have hAmat : Aᵀ * (Hi * Hj - Hj * Hi) * Q =
        ((Aᵀ * Hi * A) * (Aᵀ * Hj * Q) + (Aᵀ * Hi * Q) * (Qᵀ * Hj * Q)) -
        ((Aᵀ * Hj * A) * (Aᵀ * Hi * Q) + (Aᵀ * Hj * Q) * (Qᵀ * Hi * Q)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hASplit Hi Hj, hASplit Hj Hi]
    calc
      Aᵀ *ᵥ w = (Aᵀ * (Hi * Hj - Hj * Hi) * Q) *ᵥ v := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (((Aᵀ * Hi * A) * (Aᵀ * Hj * Q) + (Aᵀ * Hi * Q) * (Qᵀ * Hj * Q)) -
            ((Aᵀ * Hj * A) * (Aᵀ * Hi * Q) + (Aᵀ * Hj * Q) * (Qᵀ * Hi * Q))) *ᵥ v := by
        rw [hAmat]
      _ = ((Aᵀ * Hi * A) *ᵥ ((Aᵀ * Hj * Q) *ᵥ v) +
            (Aᵀ * Hi * Q) *ᵥ ((Qᵀ * Hj * Q) *ᵥ v)) -
          ((Aᵀ * Hj * A) *ᵥ ((Aᵀ * Hi * Q) *ᵥ v) +
            (Aᵀ * Hj * Q) *ᵥ ((Qᵀ * Hi * Q) *ᵥ v)) := by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [h2, h3, h1, h4, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, sub_self]
  calc
    w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := by rw [Matrix.one_mulVec]
    _ = (A * Aᵀ + Q * Qᵀ) *ᵥ w := by rw [hCompl]
    _ = A *ᵥ (Aᵀ *ᵥ w) + Q *ᵥ (Qᵀ *ᵥ w) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec w A Aᵀ, ← Matrix.mulVec_mulVec w Q Qᵀ]
    _ = 0 := by rw [hAw, hQw, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-! ## Section 4: Gaussian-Fiber Transverse Score-Difference Identity -/

/-- Potential of a conditional Gaussian fiber model:
`U(a, y) = φ(a) + ⟨b(a), y⟩ + ½ ⟨y, H_{yy}(a) y⟩`. -/
def gaussFiberPotential {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y : Vec m) : ℝ :=
  φ a + vecDot (b a) y + (1 / 2 : ℝ) * vecDot y (Hyy a *ᵥ y)

/-- Fiber `y`-gradient of `gaussFiberPotential`: `∇_y U(a, y) = b(a) + H_{yy}(a) y`. -/
def gaussFiberGradY {r m : ℕ} (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y : Vec m) : Vec m :=
  b a + Hyy a *ᵥ y

/-- Driver `a`-gradient of `gaussFiberPotential`:
`∂_{a_k} U(a, y) = (∇φ(a))_k + ⟨∂_{a_k} b(a), y⟩ + ½ ⟨y, (∂_{a_k} H_{yy}(a)) y⟩`. -/
def gaussFiberGradA {r m : ℕ} (gradPhi : Vec r → Vec r)
    (dB : Fin r → Vec r → Vec m)
    (dHyy : Fin r → Vec r → Matrix (Fin m) (Fin m) ℝ)
    (a : Vec r) (y : Vec m) : Vec r :=
  fun k => gradPhi a k + vecDot (dB k a) y + (1 / 2 : ℝ) * vecDot y (dHyy k a *ᵥ y)

private lemma vecDot_add_right {m : ℕ} (x y z : Vec m) :
    vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecDot_add_left {m : ℕ} (x y z : Vec m) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma vecDot_sub_right {m : ℕ} (x y z : Vec m) :
    vecDot x (y - z) = vecDot x y - vecDot x z := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma vecDot_sub_left {m : ℕ} (x y z : Vec m) :
    vecDot (x - y) z = vecDot x z - vecDot y z := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma vecDot_symm_mulVec {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : Hᵀ = H)
    (x y : Vec m) :
    vecDot x (H *ᵥ y) = vecDot y (H *ᵥ x) := by
  calc
    vecDot x (H *ᵥ y) = ∑ i : Fin m, ∑ j : Fin m, x i * H i j * y j := by
      simp only [vecDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ j : Fin m, ∑ i : Fin m, y j * H j i * x i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : H i j = H j i := by
        have h := congrFun (congrFun hH j) i
        simpa [Matrix.transpose_apply] using h
      rw [hij]
      ring
    _ = vecDot y (H *ᵥ x) := by
      simp only [vecDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring

/-- **Pure fiber second-difference identity for `gaussFiberPotential`**:
`U(a, y + u) + U(a, y - u) - 2 U(a, y) = ⟨u, H_{yy}(a) u⟩`, completely independent of `y`. -/
theorem gaussFiber_second_diff {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y u : Vec m) :
    gaussFiberPotential φ b Hyy a (y + u) + gaussFiberPotential φ b Hyy a (y - u) -
        2 * gaussFiberPotential φ b Hyy a y =
      vecDot u (Hyy a *ᵥ u) := by
  simp only [gaussFiberPotential, Matrix.mulVec_add, Matrix.mulVec_sub,
    vecDot_add_right, vecDot_sub_right, vecDot_add_left, vecDot_sub_left]
  ring

/-- Continuous linear functional `v ↦ ⟨g, v⟩` on `Vec m`. -/
def vecDotCLM {m : ℕ} (g : Vec m) : Vec m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vecDot g v
      map_add' := fun x y => vecDot_add_right g x y
      map_smul' := fun c x => by
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }

/-- Exact analytic Fréchet derivative of `y ↦ gaussFiberPotential φ b Hyy a y` when `Hyy a`
is symmetric: `D_y U(a, y)[v] = ⟨b(a) + H_{yy}(a) y, v⟩`. -/
theorem hasFDerivAt_gaussFiberPotential_y {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (hSym : (Hyy a)ᵀ = Hyy a)
    (y : Vec m) :
    HasFDerivAt (fun y' => gaussFiberPotential φ b Hyy a y')
      (vecDotCLM (gaussFiberGradY b Hyy a y)) y := by
  have hlin : HasFDerivAt (fun y' : Vec m => vecDot (b a) y') (vecDotCLM (b a)) y :=
    (vecDotCLM (b a)).hasFDerivAt
  have hquad_i : ∀ i : Fin m,
      HasFDerivAt (fun y' : Vec m => y' i * (Hyy a *ᵥ y') i)
        ((y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
            (Matrix.toLin' (Hyy a)).toContinuousLinearMap)) +
          (((Hyy a *ᵥ y) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)) y := by
    intro i
    have h1 : HasFDerivAt (fun y' : Vec m => y' i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt
    have h2 : HasFDerivAt (fun y' : Vec m => (Hyy a *ᵥ y') i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
          (Matrix.toLin' (Hyy a)).toContinuousLinearMap) y := by
      have hM : (fun y' : Vec m => (Hyy a *ᵥ y') i) =
          fun y' => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
            (Matrix.toLin' (Hyy a)).toContinuousLinearMap) y' := by
        funext y'
        simp [Matrix.toLin'_apply]
      rw [hM]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
        (Matrix.toLin' (Hyy a)).toContinuousLinearMap).hasFDerivAt
    exact h1.mul h2
  have hquad : HasFDerivAt (fun y' : Vec m => (1 / 2 : ℝ) * vecDot y' (Hyy a *ᵥ y'))
      ((1 / 2 : ℝ) • ∑ i : Fin m,
        ((y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
            (Matrix.toLin' (Hyy a)).toContinuousLinearMap)) +
          (((Hyy a *ᵥ y) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i))) y := by
    have hsum : HasFDerivAt (fun y' : Vec m => ∑ i : Fin m, y' i * (Hyy a *ᵥ y') i)
        (∑ i : Fin m,
          ((y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
              (Matrix.toLin' (Hyy a)).toContinuousLinearMap)) +
            (((Hyy a *ᵥ y) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i))) y :=
      HasFDerivAt.fun_sum (fun i _ => hquad_i i)
    exact hsum.const_mul (1 / 2 : ℝ)
  have htot := ((hasFDerivAt_const (φ a) y).fun_add hlin).fun_add hquad
  have hderivEq :
      ((0 : Vec m →L[ℝ] ℝ) + vecDotCLM (b a) +
        (1 / 2 : ℝ) • ∑ i : Fin m,
          ((y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
              (Matrix.toLin' (Hyy a)).toContinuousLinearMap)) +
            (((Hyy a *ᵥ y) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i))) =
      vecDotCLM (gaussFiberGradY b Hyy a y) := by
    ext v
    simp [vecDotCLM, gaussFiberGradY, Matrix.toLin'_apply]
    rw [vecDot_add_left]
    congr 1
    have hsum_split :
        (∑ i : Fin m, (y i * (Hyy a *ᵥ v) i + (Hyy a *ᵥ y) i * v i)) =
          vecDot y (Hyy a *ᵥ v) + vecDot (Hyy a *ᵥ y) v := by
      rw [Finset.sum_add_distrib]
      rfl
    rw [hsum_split, vecDot_symm_mulVec (Hyy a) hSym y v]
    have hcomm : vecDot v (Hyy a *ᵥ y) = vecDot (Hyy a *ᵥ y) v := by
      simp only [vecDot]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    ring
  rw [← hderivEq]
  exact htot

/-- The fiber `y`-gradient second difference vanishes identically for every pure fiber
displacement `(0, u)`. -/
theorem gaussFiberGradY_second_diff_zero {r m : ℕ} (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y u : Vec m) :
    gaussFiberGradY b Hyy a (y + u) + gaussFiberGradY b Hyy a (y - u) -
        (2 : ℝ) • gaussFiberGradY b Hyy a y = 0 := by
  ext j
  simp only [gaussFiberGradY, Matrix.mulVec_add, Matrix.mulVec_sub,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

/-- The driver `a`-gradient second difference for a pure fiber displacement `(0, u)` lies
purely in driver coordinates and depends only on `(a, u)` (independent of `y`). -/
theorem gaussFiberGradA_second_diff {r m : ℕ} (gradPhi : Vec r → Vec r)
    (dB : Fin r → Vec r → Vec m)
    (dHyy : Fin r → Vec r → Matrix (Fin m) (Fin m) ℝ)
    (a : Vec r) (y u : Vec m) :
    gaussFiberGradA gradPhi dB dHyy a (y + u) + gaussFiberGradA gradPhi dB dHyy a (y - u) -
        (2 : ℝ) • gaussFiberGradA gradPhi dB dHyy a y =
      fun k => vecDot u (dHyy k a *ᵥ u) := by
  funext k
  simp only [gaussFiberGradA, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_add, Matrix.mulVec_sub, vecDot_add_right, vecDot_sub_right,
    vecDot_add_left, vecDot_sub_left]
  ring

end Cascade.MultiDriverCgtt

import Cascade.Specs.Milestone3Spec

/-!
Statement-only comparator challenge for `Cascade.Transforms.MultiDriverCgtt`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because `Cascade.Specs.Milestone3Spec` is not yet a Lean `module` file.
Note: `vecDotCLM` in `src/Cascade/Transforms/MultiDriverCgtt.lean` references
`private lemma vecDot_add_right`, so direct cross-module comparison against this
file reports a `vecDotCLM` constant mismatch until `vecDot_add_right` is made
public or inlined in a reviewed commit that updates `comparator/baseline.json`.
-/

noncomputable section
open Real Matrix
open scoped BigOperators
namespace Cascade.MultiDriverCgtt
open Cascade

def cgttLatentFwd {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : Vec r × Vec m) : Vec r × Vec m :=
  (x.1, Q *ᵥ (fun j => meanFn x.1 j + Real.exp (-logPrecFn x.1 j / 2) * x.2 j))

def cgttLatentInv {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (y : Vec r × Vec m) : Vec r × Vec m :=
  (y.1, fun j => Real.exp (logPrecFn y.1 j / 2) * ((Qᵀ *ᵥ y.2) j - meanFn y.1 j))

theorem cgtt_left_inverse {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (x : Vec r × Vec m) :
    cgttLatentInv meanFn logPrecFn Q (cgttLatentFwd meanFn logPrecFn Q x) = x := by
  sorry

theorem cgtt_right_inverse {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQQt : Q * Qᵀ = 1) (y : Vec r × Vec m) :
    cgttLatentFwd meanFn logPrecFn Q (cgttLatentInv meanFn logPrecFn Q y) = y := by
  sorry

theorem cgtt_latent_bijective {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Function.Bijective (cgttLatentFwd meanFn logPrecFn Q) := by
  sorry

def frameDecomp {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (θ : Vec d) : Vec r × Vec m :=
  (W_aᵀ *ᵥ θ, W_bᵀ *ᵥ θ)

def frameRecomp {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (x : Vec r × Vec m) : Vec d :=
  W_a *ᵥ x.1 + W_b *ᵥ x.2

def cgttAmbientFwd {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (z : Vec d) : Vec d :=
  frameRecomp W_a W_b (cgttLatentFwd meanFn logPrecFn Q (frameDecomp W_a W_b z))

def cgttAmbientInv {d r m : ℕ} (W_a : Matrix (Fin d) (Fin r) ℝ)
    (W_b : Matrix (Fin d) (Fin m) ℝ) (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (θ : Vec d) : Vec d :=
  frameRecomp W_a W_b (cgttLatentInv meanFn logPrecFn Q (frameDecomp W_a W_b θ))

theorem frameDecomp_frameRecomp {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (x : Vec r × Vec m) :
    frameDecomp W_a W_b (frameRecomp W_a W_b x) = x := by
  sorry

theorem frameRecomp_frameDecomp {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (θ : Vec d) :
    frameRecomp W_a W_b (frameDecomp W_a W_b θ) = θ := by
  sorry

theorem cgtt_ambient_left_inverse {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQtQ : Qᵀ * Q = 1) (z : Vec d) :
    cgttAmbientInv W_a W_b meanFn logPrecFn Q
      (cgttAmbientFwd W_a W_b meanFn logPrecFn Q z) = z := by
  sorry

theorem cgtt_ambient_right_inverse {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQQt : Q * Qᵀ = 1) (θ : Vec d) :
    cgttAmbientFwd W_a W_b meanFn logPrecFn Q
      (cgttAmbientInv W_a W_b meanFn logPrecFn Q θ) = θ := by
  sorry

theorem cgtt_ambient_bijective {d r m : ℕ}
    (W_a : Matrix (Fin d) (Fin r) ℝ) (W_b : Matrix (Fin d) (Fin m) ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hWa : W_aᵀ * W_a = 1) (hWb : W_bᵀ * W_b = 1) (hOrth : W_aᵀ * W_b = 0)
    (hCompl : W_a * W_aᵀ + W_b * W_bᵀ = 1) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Function.Bijective (cgttAmbientFwd W_a W_b meanFn logPrecFn Q) := by
  sorry

def twoBranchLogPrec {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m) (a : Vec r) : Vec m :=
  fun j => logAddExp (logPrecA a j) (logPrecB a j)

theorem twoBranchLogPrec_eq_log {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    twoBranchLogPrec logPrecA logPrecB a j =
      Real.log (Real.exp (logPrecA a j) + Real.exp (logPrecB a j)) := by
  sorry

theorem twoBranchPrec_eq_add {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    Real.exp (twoBranchLogPrec logPrecA logPrecB a j) =
      Real.exp (logPrecA a j) + Real.exp (logPrecB a j) := by
  sorry

theorem twoBranchScale_sq_inv {r m : ℕ} (logPrecA logPrecB : Vec r → Vec m)
    (a : Vec r) (j : Fin m) :
    (Real.exp (-twoBranchLogPrec logPrecA logPrecB a j / 2)) ^ 2 =
      (Real.exp (logPrecA a j) + Real.exp (logPrecB a j))⁻¹ := by
  sorry

theorem cgtt_jacobian_prod {r m : ℕ} (logPrecFn : Vec r → Vec m) (a : Vec r) :
    ∏ j : Fin m, Real.exp (-logPrecFn a j / 2) =
      Real.exp (-(∑ j : Fin m, logPrecFn a j) / 2) := by
  sorry

theorem cgtt_jacobian_prod_pos {r m : ℕ} (logPrecFn : Vec r → Vec m) (a : Vec r) :
    0 < ∏ j : Fin m, Real.exp (-logPrecFn a j / 2) := by
  sorry

def stdNormalPdf (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2)

theorem prod_stdNormalPdf_eq_gaussStd {m : ℕ} (eps : Vec m) :
    ∏ j : Fin m, stdNormalPdf (eps j) = gaussStd m eps := by
  sorry

def condGaussDensity {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (b : Vec m) : ℝ :=
  let u : Vec m := fun j => (Qᵀ *ᵥ b) j - meanFn a j
  (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    Real.exp ((∑ j : Fin m, logPrecFn a j) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, Real.exp (logPrecFn a j) * (u j) ^ 2)

theorem condGaussQuadForm_eq {r m : ℕ} (meanFn logPrecFn : Vec r → Vec m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQtQ : Qᵀ * Q = 1) (a : Vec r) (b : Vec m) :
    vecDot (b - Q *ᵥ meanFn a)
        ((Q * diagonal (fun j => Real.exp (logPrecFn a j)) * Qᵀ) *ᵥ (b - Q *ᵥ meanFn a)) =
      ∑ j : Fin m, Real.exp (logPrecFn a j) * ((Qᵀ *ᵥ b) j - meanFn a j) ^ 2 := by
  sorry

theorem cgtt_cond_gauss_pullback_factor {r m : ℕ} (pA : Vec r → ℝ)
    (meanFn logPrecFn : Vec r → Vec m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQtQ : Qᵀ * Q = 1) (a : Vec r) (eps : Vec m) :
    (pA a * condGaussDensity meanFn logPrecFn Q a
        (cgttLatentFwd meanFn logPrecFn Q (a, eps)).2) *
      (∏ j : Fin m, Real.exp (-logPrecFn a j / 2)) =
      pA a * ∏ j : Fin m, stdNormalPdf (eps j) := by
  sorry

theorem diagonal_commute {m : ℕ} (d1 d2 : Vec m) :
    Matrix.diagonal d1 * Matrix.diagonal d2 = Matrix.diagonal d2 * Matrix.diagonal d1 := by
  sorry

theorem hessian_commutator_transverse_block {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (Hi Hj : Matrix (Fin d) (Fin d) ℝ)
    (hCompl : A * Aᵀ + Q * Qᵀ = 1)
    (hHi : Hiᵀ = Hi) (hHj : Hjᵀ = Hj)
    (hComm : (Qᵀ * Hi * Q) * (Qᵀ * Hj * Q) = (Qᵀ * Hj * Q) * (Qᵀ * Hi * Q)) :
    Qᵀ * (Hi * Hj - Hj * Hi) * Q =
      (Aᵀ * Hi * Q)ᵀ * (Aᵀ * Hj * Q) - (Aᵀ * Hj * Q)ᵀ * (Aᵀ * Hi * Q) := by
  sorry

theorem hessian_commutator_transverse_block_of_diagonal {d r m : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ)
    (Hi Hj : Matrix (Fin d) (Fin d) ℝ) (di dj : Vec m)
    (hCompl : A * Aᵀ + Q * Qᵀ = 1)
    (hHi : Hiᵀ = Hi) (hHj : Hjᵀ = Hj)
    (hDi : Qᵀ * Hi * Q = Matrix.diagonal di) (hDj : Qᵀ * Hj * Q = Matrix.diagonal dj) :
    Qᵀ * (Hi * Hj - Hj * Hi) * Q =
      (Aᵀ * Hi * Q)ᵀ * (Aᵀ * Hj * Q) - (Aᵀ * Hj * Q)ᵀ * (Aᵀ * Hi * Q) := by
  sorry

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
  sorry

def gaussFiberPotential {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y : Vec m) : ℝ :=
  φ a + vecDot (b a) y + (1 / 2 : ℝ) * vecDot y (Hyy a *ᵥ y)

def gaussFiberGradY {r m : ℕ} (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y : Vec m) : Vec m :=
  b a + Hyy a *ᵥ y

def gaussFiberGradA {r m : ℕ} (gradPhi : Vec r → Vec r)
    (dB : Fin r → Vec r → Vec m)
    (dHyy : Fin r → Vec r → Matrix (Fin m) (Fin m) ℝ)
    (a : Vec r) (y : Vec m) : Vec r :=
  fun k => gradPhi a k + vecDot (dB k a) y + (1 / 2 : ℝ) * vecDot y (dHyy k a *ᵥ y)

theorem gaussFiber_second_diff {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y u : Vec m) :
    gaussFiberPotential φ b Hyy a (y + u) + gaussFiberPotential φ b Hyy a (y - u) -
        2 * gaussFiberPotential φ b Hyy a y =
      vecDot u (Hyy a *ᵥ u) := by
  sorry

def vecDotCLM {m : ℕ} (g : Vec m) : Vec m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vecDot g v
      map_add' := fun x y => by
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }

theorem hasFDerivAt_gaussFiberPotential_y {r m : ℕ} (φ : Vec r → ℝ) (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (hSym : (Hyy a)ᵀ = Hyy a)
    (y : Vec m) :
    HasFDerivAt (fun y' => gaussFiberPotential φ b Hyy a y')
      (vecDotCLM (gaussFiberGradY b Hyy a y)) y := by
  sorry

theorem gaussFiberGradY_second_diff_zero {r m : ℕ} (b : Vec r → Vec m)
    (Hyy : Vec r → Matrix (Fin m) (Fin m) ℝ) (a : Vec r) (y u : Vec m) :
    gaussFiberGradY b Hyy a (y + u) + gaussFiberGradY b Hyy a (y - u) -
        (2 : ℝ) • gaussFiberGradY b Hyy a y = 0 := by
  sorry

theorem gaussFiberGradA_second_diff {r m : ℕ} (gradPhi : Vec r → Vec r)
    (dB : Fin r → Vec r → Vec m)
    (dHyy : Fin r → Vec r → Matrix (Fin m) (Fin m) ℝ)
    (a : Vec r) (y u : Vec m) :
    gaussFiberGradA gradPhi dB dHyy a (y + u) + gaussFiberGradA gradPhi dB dHyy a (y - u) -
        (2 : ℝ) • gaussFiberGradA gradPhi dB dHyy a y =
      fun k => vecDot u (dHyy k a *ᵥ u) := by
  sorry
end Cascade.MultiDriverCgtt

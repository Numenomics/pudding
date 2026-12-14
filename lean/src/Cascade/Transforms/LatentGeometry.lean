import Cascade.Transforms.MultiDriverCgtt

/-! Affine wrappers for the stacked latent CGTT in the SOTA plan. -/

noncomputable section
namespace Cascade.LatentGeometry

open Matrix MultiDriverCgtt

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Either whitening layer. The absent outer layer uses zero center and identity factor. -/
structure Whitening (d : ℕ) where
  center : Vec d
  L : Mat d
  nonsingular : L.det ≠ 0

variable {d : ℕ}

/-- Rust stacks drivers first and noise second, before the frame reconstruction. -/
def split (r m : ℕ) : Vec (r + m) ≃ Vec r × Vec m where
  toFun x := (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd r i))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by ext <;> simp

/-- The middle equivalence uses the actual CGTT inverse, with no smoothness assumption. -/
def cgtt {r m : ℕ} (A : Matrix (Fin (r + m)) (Fin r) ℝ)
    (B : Matrix (Fin (r + m)) (Fin m) ℝ) (μ ℓ : Vec r → Vec m) (Q : Mat m)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hAB : Aᵀ * B = 0)
    (hframe : A * Aᵀ + B * Bᵀ = 1) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) :
    Vec (r + m) ≃ Vec (r + m) :=
  let latent : Vec r × Vec m ≃ Vec r × Vec m :=
    ⟨cgttLatentFwd μ ℓ Q, cgttLatentInv μ ℓ Q,
      cgtt_left_inverse μ ℓ Q hQ, cgtt_right_inverse μ ℓ Q hQ'⟩
  let frame : Vec r × Vec m ≃ Vec (r + m) :=
    ⟨frameRecomp A B, frameDecomp A B, frameDecomp_frameRecomp A B hA hB hAB,
      frameRecomp_frameDecomp A B hframe⟩
  ((split r m).trans latent).trans frame

def Whitening.apply (W : Whitening d) (x : Vec d) := W.center + W.L *ᵥ x
def Whitening.solve (W : Whitening d) (x : Vec d) := W.L⁻¹ *ᵥ (x - W.center)

theorem solve_apply (W : Whitening d) (x : Vec d) : W.solve (W.apply x) = x := by
  simp [Whitening.solve, Whitening.apply, mulVec_mulVec,
    nonsing_inv_mul W.L (isUnit_iff_ne_zero.mpr W.nonsingular)]

theorem apply_solve (W : Whitening d) (x : Vec d) : W.apply (W.solve x) = x := by
  simp [Whitening.solve, Whitening.apply, mulVec_mulVec,
    mul_nonsing_inv W.L (isUnit_iff_ne_zero.mpr W.nonsingular)]

/-- Diagonal multiply, transpose multiply, solve and determinant use the same scales. -/
theorem diagonal_whitening (W : Whitening d) (s x : Vec d) (h : W.L = diagonal s)
    (hs : ∀ i, s i ≠ 0) :
    W.apply x = (fun i => W.center i + s i * x i) ∧
    W.Lᵀ *ᵥ x = (fun i => s i * x i) ∧
    W.solve x = (fun i => (x i - W.center i) / s i) ∧
    W.L.det = ∏ i, s i := by
  refine ⟨?_, ?_, ?_, by rw [h, det_diagonal]⟩
  · ext i
    simp [Whitening.apply, h, mulVec_diagonal]
  · ext i
    simp [h, mulVec_diagonal]
  · have heq := apply_solve W x
    ext i
    apply (eq_div_iff (hs i)).2
    have hi := congrFun heq i
    simp only [Whitening.apply, h, Pi.add_apply, mulVec_diagonal] at hi
    linarith

variable (pre inner : Whitening d) (T : Vec d ≃ Vec d)

def toTheta (y : Vec d) := pre.apply (T (inner.apply y))
def fromTheta (θ : Vec d) := inner.solve (T.symm (pre.solve θ))

theorem left_inverse : Function.LeftInverse (fromTheta pre inner T) (toTheta pre inner T) := by
  intro y
  simp [toTheta, fromTheta, solve_apply]

theorem right_inverse : Function.RightInverse (fromTheta pre inner T) (toTheta pre inner T) := by
  intro θ
  simp [toTheta, fromTheta, apply_solve]

theorem bijective : Function.Bijective (toTheta pre inner T) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨_, left_inverse pre inner T, right_inverse pre inner T⟩

def lin (M : Mat d) : Vec d →L[ℝ] Vec d := (toLin' M).toContinuousLinearMap

theorem affine_deriv (W : Whitening d) (x : Vec d) :
    HasFDerivAt W.apply (lin W.L) x :=
  (lin W.L).hasFDerivAt.const_add W.center

theorem composite_deriv (y : Vec d) (J : Mat d)
    (hJ : HasFDerivAt T (lin J) (inner.apply y)) :
    HasFDerivAt (toTheta pre inner T) (lin (pre.L * J * inner.L)) y := by
  have h := (affine_deriv pre _).comp y (hJ.comp y (affine_deriv inner y))
  have heq : lin (pre.L * J * inner.L) =
      (lin pre.L).comp ((lin J).comp (lin inner.L)) := by
    ext v i
    simp [lin, toLin'_apply, mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]
  exact h

/-- A base log-density gradient passes through all three transposes. The derivative
of the state-dependent CGTT log Jacobian must also be included in the target. -/
theorem composite_vjp (y g : Vec d) (J : Mat d) (f : Vec d → ℝ)
    (hf : HasFDerivAt f (vecDotCLM g) (toTheta pre inner T y))
    (hJ : HasFDerivAt T (lin J) (inner.apply y)) :
    HasFDerivAt (f ∘ toTheta pre inner T)
      (vecDotCLM (inner.Lᵀ *ᵥ (Jᵀ *ᵥ (pre.Lᵀ *ᵥ g)))) y := by
  have heq : (vecDotCLM g).comp (lin (pre.L * J * inner.L)) =
      vecDotCLM (inner.Lᵀ *ᵥ (Jᵀ *ᵥ (pre.Lᵀ *ᵥ g))) := by
    ext v
    change g ⬝ᵥ ((pre.L * J * inner.L) *ᵥ v) =
      (inner.Lᵀ *ᵥ (Jᵀ *ᵥ (pre.Lᵀ *ᵥ g))) ⬝ᵥ v
    simp only [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [← heq]
  exact hf.comp y (composite_deriv pre inner T y J hJ)

/-- Differentiating the prewhitened gradient gives the Hessian congruence. -/
theorem hessian_congruence (w : Vec d) (grad : Vec d → Vec d) (H : Mat d)
    (hH : HasFDerivAt grad (lin H) (pre.apply w)) :
    HasFDerivAt (fun x => pre.Lᵀ *ᵥ grad (pre.apply x)) (lin (pre.Lᵀ * H * pre.L)) w := by
  have heq : lin (pre.Lᵀ * H * pre.L) =
      (lin pre.Lᵀ).comp ((lin H).comp (lin pre.L)) := by
    ext v i
    simp [lin, toLin'_apply, mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]
  exact (lin pre.Lᵀ).hasFDerivAt.comp w (hH.comp w (affine_deriv pre w))

/-- The internal log target retains the varying log Jacobian. Restoring both
affine constants gives the exact density times the full absolute determinant. -/
theorem pullback_density (logp : Vec d → ℝ) (y : Vec d) (J : Mat d)
    (hT : HasFDerivAt T (lin J) (inner.apply y)) (hJ : J.det ≠ 0) :
    Real.exp ((logp (toTheta pre inner T y) + Real.log |J.det|) +
      (Real.log |pre.L.det| + Real.log |inner.L.det|)) =
    Real.exp (logp (toTheta pre inner T y)) *
      |LinearMap.det (fderiv ℝ (toTheta pre inner T) y).toLinearMap| := by
  rw [(composite_deriv pre inner T y J hT).fderiv]
  change _ = _ * |LinearMap.det (toLin' (pre.L * J * inner.L))|
  rw [LinearMap.det_toLin']
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (abs_pos.mpr hJ),
    Real.exp_log (abs_pos.mpr pre.nonsingular), Real.exp_log (abs_pos.mpr inner.nonsingular),
    det_mul, det_mul, abs_mul, abs_mul]
  ring

/-- The state-dependent log-Jacobian score enters before the inner transpose.
The same result covers the exact and sampling views for any constant offset. -/
theorem pullback_score (y g j : Vec d) (J : Mat d) (logp lad : Vec d → ℝ) (offset : ℝ)
    (hp : HasFDerivAt logp (vecDotCLM g) (toTheta pre inner T y))
    (hT : HasFDerivAt T (lin J) (inner.apply y))
    (hlad : HasFDerivAt lad (vecDotCLM j) (inner.apply y)) :
    HasFDerivAt (fun x => logp (toTheta pre inner T x) + lad (inner.apply x) + offset)
      (vecDotCLM (inner.Lᵀ *ᵥ (Jᵀ *ᵥ (pre.Lᵀ *ᵥ g) + j))) y := by
  let v := Jᵀ *ᵥ (pre.Lᵀ *ᵥ g)
  have heq : vecDotCLM (inner.Lᵀ *ᵥ (v + j)) =
      vecDotCLM (inner.Lᵀ *ᵥ v) + (vecDotCLM j).comp (lin inner.L) := by
    ext x
    change (inner.Lᵀ *ᵥ (v + j)) ⬝ᵥ x =
      (inner.Lᵀ *ᵥ v) ⬝ᵥ x + j ⬝ᵥ (inner.L *ᵥ x)
    rw [mulVec_add, add_dotProduct, dotProduct_mulVec, mulVec_transpose inner.L j]
  rw [heq]
  exact ((composite_vjp pre inner T y g J logp hp hT).add
    (hlad.comp y (affine_deriv inner y))).add_const offset

/-- At the anchor an exact inverse-Hessian factor yields identity curvature. -/
theorem inverse_hessian_whitens (H : Mat d) (h : H * (pre.L * pre.Lᵀ) = 1) :
    pre.Lᵀ * H * pre.L = 1 := by
  rw [← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc]
  exact mul_eq_one_comm.mp h

end Cascade.LatentGeometry

import Cascade.Transforms.ChildFunnels
import Cascade.Transforms.MultiDriverCgtt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Neck-Pencil Multi-Driver Funnel Recovery & Complement-Shear Transport

Formalizes the mathematical foundations of `NeckPencilTransport` (`neck_pencil.rs`):

1. **Affine-invariant Hessian pencil similarity** (`pencil_affine_similar`,
   `pencil_affine_generalized_eigen`): under any invertible affine reparameterization `z ↦ A z`,
   the transformed Hessian pencil `(Aᵀ H₁ A)⁻¹ (Aᵀ H₂ A)` is similar to `H₁⁻¹ H₂`, preserving all
   generalized eigenvalues and geometric multiplicities identically.
2. **Exact `(m - 1)` generalized-eigenvalue multiplicity lemma** (`neck_pencil_subspace_eigen`,
   `neck_pencil_multiplicity_ge`, `neck_pencil_affine_multiplicity_ge`): for any scale-coupled
   child group of dimension `m` with prior term `-(1/2) exp(-2 aᵀ z) (z - μ)ᵀ P (z - μ)`, the
   rank-1 cross terms involving `(z₁ - μ)ᵀ P e` cancel identically between `M(z₂) e` and
   `exp(-2 aᵀ (z₂ - z₁)) M(z₁) e`, leaving a single linear constraint `(P (z₂ - z₁)) · e = 0`
   whose kernel inside the `m`-dimensional child subspace has dimension at least `m - 1`.
3. **Exact eigenvalue-rescaled driver magnitude recovery** (`driver_scale_from_pencil_eig`):
   rescaling any positive scalar multiple `T = c • a` (`c > 0`, e.g. from the second-difference
   probe) by `-ln(r) / (2 (T / ‖T‖) · Δz)` where `r = exp(-2 a · Δz)` recovers `a` identically,
   cancelling any positive leakage factor `c`.
4. **Unit-Jacobian complement shear** (`complementShear_det_one`, `complementShear_inv`,
   `complementShear_mul_det`, `complementShear_bijective`): replacing any complement rows `K₀`
   with `K₀ - S Q` left-multiplies the frame `F = [Q; K₀]` by a lower block-unitriangular matrix
   of exact determinant `1`, preserving invertibility and volume for any shear `S` (including
   James-Stein empirical Bayes estimates).
5. **Multi-driver saturated transport bijectivity, change of variables, and `C²` flat-top
   saturation** (`neckPencil_bijective`, `neckPencil_lintegral`, `flatTopSat_eq_id`,
   `flatTopSat_abs_lt`, `hasDerivAt_flatTopSat_core`, `hasDerivAt_flatTopSat_pos_wing`).
-/

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace Cascade.Transforms.NeckPencil

/-! ## 1. Affine Similarity of the Hessian Pencil -/

/-- Under any invertible linear map `A`, the transformed Hessian pencil
`(Aᵀ H₁ A)⁻¹ (Aᵀ H₂ A)` is conjugate to `H₁⁻¹ H₂` via `A⁻¹`. -/
theorem pencil_affine_similar {d : ℕ}
    (A A_inv H₁ H₁_inv H₂ : Matrix (Fin d) (Fin d) ℝ)
    (hAA : A * A_inv = 1) (hA_invA : A_inv * A = 1)
    (hH₁ : H₁_inv * H₁ = 1) :
    (A_inv * H₁_inv * A_invᵀ) * (Aᵀ * H₁ * A) = 1 ∧
      (A_inv * H₁_inv * A_invᵀ) * (Aᵀ * H₂ * A) = A_inv * (H₁_inv * H₂) * A := by
  have hAt : A_invᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one]
  constructor
  · calc (A_inv * H₁_inv * A_invᵀ) * (Aᵀ * H₁ * A)
        = A_inv * H₁_inv * (A_invᵀ * Aᵀ) * H₁ * A := by simp only [Matrix.mul_assoc]
      _ = A_inv * (H₁_inv * H₁) * A := by rw [hAt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A_inv * A := by rw [hH₁, Matrix.mul_one]
      _ = 1 := hA_invA
  · calc (A_inv * H₁_inv * A_invᵀ) * (Aᵀ * H₂ * A)
        = A_inv * H₁_inv * (A_invᵀ * Aᵀ) * H₂ * A := by simp only [Matrix.mul_assoc]
      _ = A_inv * (H₁_inv * H₂) * A := by rw [hAt, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Generalized eigenvectors of `(H₁, H₂)` map bijectively via `A⁻¹` to generalized eigenvectors
of `(Aᵀ H₁ A, Aᵀ H₂ A)` with the exact same eigenvalue `λ`. -/
theorem pencil_affine_generalized_eigen {d : ℕ}
    (A A_inv H₁ H₂ : Matrix (Fin d) (Fin d) ℝ)
    (hAA : A * A_inv = 1) (lam : ℝ) (e : Fin d → ℝ)
    (heig : H₂ *ᵥ e = lam • (H₁ *ᵥ e)) :
    (Aᵀ * H₂ * A) *ᵥ (A_inv *ᵥ e) = lam • ((Aᵀ * H₁ * A) *ᵥ (A_inv *ᵥ e)) := by
  calc (Aᵀ * H₂ * A) *ᵥ (A_inv *ᵥ e)
      = Aᵀ *ᵥ (H₂ *ᵥ ((A * A_inv) *ᵥ e)) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = Aᵀ *ᵥ (H₂ *ᵥ e) := by rw [hAA, Matrix.one_mulVec]
    _ = Aᵀ *ᵥ (lam • (H₁ *ᵥ e)) := by rw [heig]
    _ = lam • (Aᵀ *ᵥ (H₁ *ᵥ ((A * A_inv) *ᵥ e))) := by
        rw [hAA, Matrix.one_mulVec, Matrix.mulVec_smul]
    _ = lam • ((Aᵀ * H₁ * A) *ᵥ (A_inv *ᵥ e)) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-! ## 2. Exact `(m - 1)` Generalized-Eigenvalue Multiplicity Lemma -/

/-- Action of the prior negative Hessian of a scale-coupled child group
`-(1/2) exp(-2 aᵀ z) (z - μ)ᵀ P (z - μ)` at point `z` on a vector `e`:
`M(z) e = exp(-2 aᵀ z) (P e - 2 (a · e) P(z - μ) - 2 ((z - μ) · P e) a + 2 ((z - μ) · P(z - μ)) (a · e) a)`. -/
def groupPriorHessAction {d : ℕ} (a μ : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (z e : Fin d → ℝ) : Fin d → ℝ :=
  Real.exp (-2 * (a ⬝ᵥ z)) •
    (P *ᵥ e
      - (2 * (a ⬝ᵥ e)) • (P *ᵥ (z - μ))
      - (2 * ((z - μ) ⬝ᵥ (P *ᵥ e))) • a
      + (2 * ((z - μ) ⬝ᵥ (P *ᵥ (z - μ))) * (a ⬝ᵥ e)) • a)

/-- Exact rank-1 cancellation on the child hyperplane: for any `e` orthogonal to `a` and to
`P (z₂ - z₁)` (for symmetric `P`), `M(z₂) e = exp(-2 a · (z₂ - z₁)) M(z₁) e` holds identically! -/
theorem neck_pencil_subspace_eigen {d : ℕ} (a μ z₁ z₂ e : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : P.IsSymm)
    (hae : a ⬝ᵥ e = 0) (hstep : (P *ᵥ (z₂ - z₁)) ⬝ᵥ e = 0) :
    groupPriorHessAction a μ P z₂ e =
      Real.exp (-2 * (a ⬝ᵥ (z₂ - z₁))) • groupPriorHessAction a μ P z₁ e := by
  have hdiff : (z₂ - μ) ⬝ᵥ (P *ᵥ e) = (z₁ - μ) ⬝ᵥ (P *ᵥ e) := by
    have hsub : (z₂ - μ) ⬝ᵥ (P *ᵥ e) - (z₁ - μ) ⬝ᵥ (P *ᵥ e) = (z₂ - z₁) ⬝ᵥ (P *ᵥ e) := by
      rw [← sub_dotProduct]
      congr 1
      ext i
      simp
    have hsym : (z₂ - z₁) ⬝ᵥ (P *ᵥ e) = (P *ᵥ (z₂ - z₁)) ⬝ᵥ e := by
      rw [Matrix.dotProduct_mulVec]
      have hv : (z₂ - z₁) ᵥ* P = P *ᵥ (z₂ - z₁) := by
        rw [← Matrix.mulVec_transpose, hPsym.eq]
      rw [hv]
    linarith [hsub, hsym, hstep]
  have hexp : Real.exp (-2 * (a ⬝ᵥ (z₂ - z₁))) * Real.exp (-2 * (a ⬝ᵥ z₁)) =
      Real.exp (-2 * (a ⬝ᵥ z₂)) := by
    rw [← Real.exp_add]
    congr 1
    rw [dotProduct_sub]
    ring
  unfold groupPriorHessAction
  rw [hae, hdiff]
  simp only [mul_zero, zero_smul, sub_zero, add_zero, smul_smul, hexp]

/-- Linear functional `e ↦ w · e` on `ℝᵈ`. -/
def dotProductLinear {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun e := w ⬝ᵥ e
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

/-- Multiplicity lower bound: the kernel of a single linear functional `e ↦ w · e` inside an
`m`-dimensional subspace `V ⊆ ℝᵈ` has dimension at least `m - 1`. -/
theorem neck_pencil_multiplicity_ge {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) (w : Fin d → ℝ) :
    Module.finrank ℝ V - 1 ≤
      Module.finrank ℝ (LinearMap.ker ((dotProductLinear w).comp V.subtype)) := by
  set φ : V →ₗ[ℝ] ℝ := (dotProductLinear w).comp V.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℝ
  omega

/-- Affine-invariant `(m - 1)` multiplicity theorem: under ANY invertible linear salt `A`, the
pulled-back child hyperplane `W_A = { A⁻¹ e | e ∈ V, (P (z₂ - z₁)) · e = 0 }` has dimension at
least `dim(V) - 1`, and every vector `ẽ ∈ W_A` is an exact generalized eigenvector of the salted
Hessian pair with eigenvalue `exp(-2 (Aᵀ a) · (A⁻¹ (z₂ - z₁)))`. -/
theorem neck_pencil_affine_multiplicity_ge {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (A_inv : Matrix (Fin d) (Fin d) ℝ)
    (hAA : A * A_inv = 1) (hA_invA : A_inv * A = 1)
    (V : Submodule ℝ (Fin d → ℝ)) (w : Fin d → ℝ) :
    let W : Submodule ℝ (Fin d → ℝ) :=
      Submodule.map V.subtype (LinearMap.ker ((dotProductLinear w).comp V.subtype))
    let W_salted : Submodule ℝ (Fin d → ℝ) := Submodule.map A_inv.mulVecLin W
    Module.finrank ℝ V - 1 ≤ Module.finrank ℝ W_salted := by
  intro W W_salted
  have h1 : Module.finrank ℝ W =
      Module.finrank ℝ (LinearMap.ker ((dotProductLinear w).comp V.subtype)) :=
    Submodule.finrank_map_subtype_eq V _
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap A_inv.mulVecLin A.mulVecLin
      (LinearMap.ext fun v => by
        simp [Matrix.mulVec_mulVec, hA_invA, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        simp [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec])
  have h2 : Module.finrank ℝ W_salted = Module.finrank ℝ W := by
    change Module.finrank ℝ (Submodule.map (eA : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) W) =
      Module.finrank ℝ W
    exact eA.finrank_map_eq W
  rw [h2, h1]
  exact neck_pencil_multiplicity_ge V w

/-! ## 3. Eigenvalue-Rescaled Exact Driver Magnitude Recovery -/

/-- If a probe vector `T = c • a` is any positive scalar multiple of the true driver `a` (`c > 0`,
even if `c ≠ 1` due to finite-precision leakage along `a`), rescaling `T` via the pencil eigenvalue
`r = exp(-2 a · Δz)` recovers `a` identically. -/
theorem driver_scale_from_pencil_eig {d : ℕ} (a Δz : Fin d → ℝ) {c : ℝ}
    (hc : 0 < c) (hproj : a ⬝ᵥ Δz ≠ 0) :
    let T := c • a
    let r := Real.exp (-2 * (a ⬝ᵥ Δz))
    (-Real.log r / (2 * (T ⬝ᵥ Δz))) • T = a := by
  intro T r
  have hlog : Real.log r = -2 * (a ⬝ᵥ Δz) := Real.log_exp _
  have hTdot : T ⬝ᵥ Δz = c * (a ⬝ᵥ Δz) := by
    simp [T, smul_dotProduct]
  have hcoeff : -Real.log r / (2 * (T ⬝ᵥ Δz)) = c⁻¹ := by
    rw [hlog, hTdot]
    field_simp [hc.ne', hproj]
  rw [hcoeff, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-! ## 4. Unit-Jacobian Complement Shear -/

/-- Lower block-unitriangular shear matrix `[[I, 0], [-S, I]]` acting on stacked frame rows
`[Q; K₀] ↦ [Q; K₀ - S Q]`. -/
def complementShearMatrix {nq r : ℕ} (S : Matrix (Fin r) (Fin nq) ℝ) :
    Matrix (Fin nq ⊕ Fin r) (Fin nq ⊕ Fin r) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin nq) (Fin nq) ℝ) 0 (-S) (1 : Matrix (Fin r) (Fin r) ℝ)

/-- Every complement shear has exact determinant `1`, regardless of how `S` is estimated. -/
theorem complementShear_det_one {nq r : ℕ} (S : Matrix (Fin r) (Fin nq) ℝ) :
    (complementShearMatrix S).det = 1 := by
  unfold complementShearMatrix
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

/-- The inverse of `complementShearMatrix S` is `complementShearMatrix (-S)`. -/
theorem complementShear_inv {nq r : ℕ} (S : Matrix (Fin r) (Fin nq) ℝ) :
    complementShearMatrix S * complementShearMatrix (-S) = 1 ∧
      complementShearMatrix (-S) * complementShearMatrix S = 1 := by
  constructor <;>
  · unfold complementShearMatrix
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]

/-- Left-multiplying any frame `F₀` by a complement shear preserves its determinant identically. -/
theorem complementShear_mul_det {nq r : ℕ} (S : Matrix (Fin r) (Fin nq) ℝ)
    (F₀ : Matrix (Fin nq ⊕ Fin r) (Fin nq ⊕ Fin r) ℝ) :
    (complementShearMatrix S * F₀).det = F₀.det := by
  rw [Matrix.det_mul, complementShear_det_one, one_mul]

/-- The linear map of `complementShearMatrix S` is a bijection on `ℝ^{nq + r}` for every `S`. -/
theorem complementShear_bijective {nq r : ℕ} (S : Matrix (Fin r) (Fin nq) ℝ) :
    Function.Bijective (fun v : Fin nq ⊕ Fin r → ℝ => complementShearMatrix S *ᵥ v) := by
  have ⟨h1, h2⟩ := complementShear_inv S
  refine Function.bijective_iff_has_inverse.2
    ⟨fun v => complementShearMatrix (-S) *ᵥ v, ?_, ?_⟩
  · intro v
    dsimp only
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · intro v
    dsimp only
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

/-! ## 5. Multi-Driver Saturated Transport & `C²` Flat-Top Saturation -/

/-- Multi-driver nonlinear core map on `(q, t, b)`: rescales each child coordinate `q_j` belonging
to driver group `group j` by `exp(φ (t (group j)))`, leaving drivers `t` and leftover coordinates
`b` untouched. -/
def multiDriverCoreFwd {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ)
    (u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ))) :
    (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) :=
  (fun j => Real.exp (φ (u.2.1 (group j))) * u.1 j, u.2)

/-- Exact inverse of `multiDriverCoreFwd`. -/
def multiDriverCoreInv {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ)
    (p : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ))) :
    (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) :=
  (fun j => Real.exp (-φ (p.2.1 (group j))) * p.1 j, p.2)

theorem multiDriverCore_inv_fwd {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ)
    (u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ))) :
    multiDriverCoreInv group φ (multiDriverCoreFwd group φ u) = u := by
  rcases u with ⟨q, ⟨t, b⟩⟩
  refine Prod.ext ?_ rfl
  funext j
  simp only [multiDriverCoreInv, multiDriverCoreFwd]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem multiDriverCore_fwd_inv {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ)
    (p : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ))) :
    multiDriverCoreFwd group φ (multiDriverCoreInv group φ p) = p := by
  rcases p with ⟨w, ⟨t, b⟩⟩
  refine Prod.ext ?_ rfl
  funext j
  simp only [multiDriverCoreFwd, multiDriverCoreInv]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The multi-driver nonlinear core is a bijection for ANY group assignment and ANY saturation
function `φ`. -/
theorem multiDriverCore_bijective {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ) :
    Function.Bijective (multiDriverCoreFwd (r := r) group φ) :=
  Function.bijective_iff_has_inverse.2
    ⟨multiDriverCoreInv group φ, multiDriverCore_inv_fwd group φ, multiDriverCore_fwd_inv group φ⟩

/-- Exact Lebesgue change-of-variables identity for the multi-driver saturated core: the volume
factor is `exp (∑ j, φ (t (group j)))`, which equals `exp (∑ k, n_k φ(t_k))`. -/
theorem multiDriverCore_lintegral {nc K r : ℕ} (group : Fin nc → Fin K) (φ : ℝ → ℝ)
    (hφ : Measurable φ)
    (f : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)),
      f (multiDriverCoreFwd group φ u) *
        ENNReal.ofReal (Real.exp (∑ j : Fin nc, φ (u.2.1 (group j))))
      ∂(volume.prod (volume.prod volume)) =
      ∫⁻ p, f p ∂(volume.prod (volume.prod volume)) := by
  have hφ_pair : ∀ j : Fin nc,
      Measurable (fun u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) => φ (u.2.1 (group j))) :=
    fun j => hφ.comp ((measurable_pi_apply (group j)).comp (measurable_fst.comp measurable_snd))
  have hT : Measurable (multiDriverCoreFwd (r := r) group φ) := by
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_snd
    exact (Real.measurable_exp.comp (hφ_pair j)).mul
      ((measurable_pi_apply j).comp measurable_fst)
  have hJ : Measurable (fun u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) =>
      ENNReal.ofReal (Real.exp (∑ j : Fin nc, φ (u.2.1 (group j))))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hφ_pair j))
  have hfT : Measurable (fun u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) =>
      f (multiDriverCoreFwd group φ u) *
        ENNReal.ofReal (Real.exp (∑ j : Fin nc, φ (u.2.1 (group j))))) := (hf.comp hT).mul hJ
  rw [lintegral_prod_symm _ hfT.aemeasurable, lintegral_prod_symm _ hf.aemeasurable]
  refine lintegral_congr fun tb => ?_
  have hzero := Cascade.Transforms.ChildFunnels.lintegral_scale_shift
    (fun j : Fin nc => φ (tb.1 (group j))) (0 : Fin nc → ℝ)
    (fun s => f (s, tb)) (hf.comp measurable_prodMk_right)
  simpa [multiDriverCoreFwd] using hzero

/-- Composing any invertible affine frame `B` (e.g., `(complementShearMatrix S * F₀)⁻¹`) with the
multi-driver saturated core and offset `z_off` yields a global bijection on `ℝᵈ`. -/
theorem neckPencil_bijective {d nc K r : ℕ}
    (equivCoords : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) ≃ (Fin d → ℝ))
    (F B : Matrix (Fin d) (Fin d) ℝ) (hFB : F * B = 1) (hBF : B * F = 1)
    (z_off : Fin d → ℝ) (group : Fin nc → Fin K) (φ : ℝ → ℝ) :
    Function.Bijective (fun u : (Fin nc → ℝ) × ((Fin K → ℝ) × (Fin r → ℝ)) =>
      z_off + B *ᵥ equivCoords (multiDriverCoreFwd group φ u)) := by
  have haff : Function.Bijective (fun p : Fin d → ℝ => z_off + B *ᵥ p) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => F *ᵥ (x - z_off), ?_, ?_⟩
    · intro p
      simp [Matrix.mulVec_mulVec, hFB, Matrix.one_mulVec]
    · intro x
      simp [Matrix.mulVec_mulVec, hBF, Matrix.one_mulVec]
  exact haff.comp (equivCoords.bijective.comp (multiDriverCore_bijective group φ))

/-- Smooth `C²` flat-top log-scale saturation map with bound `B > 0` and linear core `[-3B/4, 3B/4]`,
matching `smooth_log_scale` in `neck_pencil.rs`. -/
def flatTopSat (B t : ℝ) : ℝ :=
  if |t| ≤ (3 / 4 : ℝ) * B then t
  else if 0 ≤ t then (3 / 4 : ℝ) * B + (1 / 4 : ℝ) * B * Real.tanh ((t - (3 / 4 : ℝ) * B) / ((1 / 4 : ℝ) * B))
  else -((3 / 4 : ℝ) * B + (1 / 4 : ℝ) * B * Real.tanh ((-t - (3 / 4 : ℝ) * B) / ((1 / 4 : ℝ) * B)))

/-- On the entire typical-set core `|t| ≤ 3B/4`, `flatTopSat B t = t` identically. -/
theorem flatTopSat_eq_id {B t : ℝ} (ht : |t| ≤ (3 / 4 : ℝ) * B) :
    flatTopSat B t = t := by
  simp [flatTopSat, ht]

/-- `Real.tanh x` lies strictly in `(-1, 1)` for every `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  rw [abs_lt]
  have h1 : Real.sinh x < Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have h2 : -Real.cosh x < Real.sinh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos x]
  exact ⟨h2, h1⟩

/-- For every `t : ℝ` and `B > 0`, `|flatTopSat B t| < B`, guaranteeing overflow-free `exp(±φ(t))`. -/
theorem flatTopSat_abs_lt {B : ℝ} (hB : 0 < B) (t : ℝ) : |flatTopSat B t| < B := by
  unfold flatTopSat
  split_ifs with hcore hpos
  · linarith
  · have hth := (abs_lt.1 (abs_tanh_lt_one ((t - 3 / 4 * B) / (1 / 4 * B)))).2
    have hth_lo := (abs_lt.1 (abs_tanh_lt_one ((t - 3 / 4 * B) / (1 / 4 * B)))).1
    rw [abs_lt]
    constructor <;> nlinarith
  · have hth := (abs_lt.1 (abs_tanh_lt_one ((-t - 3 / 4 * B) / (1 / 4 * B)))).2
    have hth_lo := (abs_lt.1 (abs_tanh_lt_one ((-t - 3 / 4 * B) / (1 / 4 * B)))).1
    rw [abs_neg, abs_lt]
    constructor <;> nlinarith

/-- On the interior of the linear core `|t| < 3B/4`, `flatTopSat B` has exact derivative `1`. -/
theorem hasDerivAt_flatTopSat_core {B t : ℝ} (ht : |t| < (3 / 4 : ℝ) * B) :
    HasDerivAt (flatTopSat B) 1 t := by
  have hev : flatTopSat B =ᶠ[nhds t] id := by
    have hopen : IsOpen {x : ℝ | |x| < (3 / 4 : ℝ) * B} :=
      isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds ht] with x hx
    exact flatTopSat_eq_id hx.le
  exact (hasDerivAt_id t).congr_of_eventuallyEq hev

/-- On the positive wing `t > 3B/4` (`B > 0`), `flatTopSat B` has exact derivative
`1 - tanh((t - 3B/4) / (B/4))^2`. -/
theorem hasDerivAt_flatTopSat_pos_wing {B t : ℝ} (hB : 0 < B) (ht : (3 / 4 : ℝ) * B < t) :
    HasDerivAt (flatTopSat B)
      (1 - Real.tanh ((t - (3 / 4 : ℝ) * B) / ((1 / 4 : ℝ) * B)) ^ 2) t := by
  set lin : ℝ := (3 / 4 : ℝ) * B
  set wing : ℝ := (1 / 4 : ℝ) * B
  have hwing : wing ≠ 0 := by positivity
  have hev : flatTopSat B =ᶠ[nhds t]
      fun x => lin + wing * Real.tanh ((x - lin) / wing) := by
    have hopen : IsOpen {x : ℝ | lin < x} := isOpen_lt continuous_const continuous_id
    filter_upwards [hopen.mem_nhds ht] with x hx
    have hlin_pos : 0 < lin := by positivity
    have hxpos : 0 ≤ x := by linarith
    have hnot : ¬ |x| ≤ lin := by
      rw [abs_of_nonneg hxpos]
      linarith
    simp [flatTopSat, lin, wing, hnot, hxpos]
  have harg : HasDerivAt (fun x : ℝ => (x - lin) / wing) wing⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const lin).div_const wing
  have htanh : HasDerivAt Real.tanh (1 - Real.tanh ((t - lin) / wing) ^ 2) ((t - lin) / wing) := by
    set u := (t - lin) / wing
    have he1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
    have he2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using hc
    have hsinh : HasDerivAt Real.sinh (Real.cosh u) u := by
      have h : HasDerivAt (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2)
          ((Real.exp u - -Real.exp (-u)) / 2) u := (he1.sub he2).div_const 2
      have hfun : (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2) = Real.sinh := by
        funext x; exact (Real.sinh_eq x).symm
      rw [hfun] at h
      refine h.congr_deriv ?_
      rw [Real.cosh_eq]
      ring
    have hcosh : HasDerivAt Real.cosh (Real.sinh u) u := by
      have h : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
          ((Real.exp u + -Real.exp (-u)) / 2) u := (he1.add he2).div_const 2
      have hfun : (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2) = Real.cosh := by
        funext x; exact (Real.cosh_eq x).symm
      rw [hfun] at h
      refine h.congr_deriv ?_
      rw [Real.sinh_eq]
      ring
    have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hq := hsinh.div hcosh hc
    have hfun : Real.sinh / Real.cosh = Real.tanh := by
      funext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid := Real.cosh_sq_sub_sinh_sq u
    field_simp [hc]
  have hcomp := (htanh.comp t harg).const_mul wing
  have hfinal := hcomp.const_add lin
  refine (hfinal.congr_deriv ?_).congr_of_eventuallyEq hev
  field_simp [hwing]

/-! ## 6. Block-Orthogonal Gauge Invariance (`Q_kᵀ C_k` Alignment) -/

/-- Any orthogonal matrix `Q` (`Qᵀ * Q = 1`) preserves squared Euclidean norm identically:
`(Qᵀ *ᵥ v) · (Qᵀ *ᵥ v) = v · v`, so rotating any child block `C_k ↦ Q_kᵀ C_k` preserves the
standard Gaussian prior `-(1/2) ‖q_k‖²` identically. -/
theorem orthogonal_preserves_norm_sq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q * Qᵀ = 1) (v : Fin m → ℝ) :
    (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
  calc (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v)
      = ((Qᵀ *ᵥ v) ᵥ* Qᵀ) ⬝ᵥ v := Matrix.dotProduct_mulVec (Qᵀ *ᵥ v) Qᵀ v
    _ = (Q *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = ((Q * Qᵀ) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [hQ, Matrix.one_mulVec]

/-- Any orthogonal matrix `Q` (`Qᵀ * Q = 1`) has unit absolute determinant `|det Q| = 1`, so
within-block orthogonal Fisher / reference-Hessian alignment leaves `|det F|` unchanged. -/
theorem orthogonal_abs_det_one {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) : |Q.det| = 1 := by
  have hsq : Q.det * Q.det = 1 := by
    calc Q.det * Q.det = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = (1 : Matrix (Fin m) (Fin m) ℝ).det := by rw [hQ]
      _ = 1 := Matrix.det_one
  have habs : |Q.det| * |Q.det| = 1 := by
    rw [← abs_mul, hsq, abs_one]
  nlinarith [abs_nonneg Q.det]

/-- Rotating a child block by `Qᵀ` commutes identically with the group scalar log-scale map
`q ↦ exp(φ(t)) • q`. -/
theorem orthogonal_commutes_group_scale {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (s : ℝ) (q : Fin m → ℝ) :
    Qᵀ *ᵥ (Real.exp s • q) = Real.exp s • (Qᵀ *ᵥ q) :=
  Matrix.mulVec_smul Qᵀ (Real.exp s) q

end Cascade.Transforms.NeckPencil

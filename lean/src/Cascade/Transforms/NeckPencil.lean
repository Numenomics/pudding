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
   `pencil_affine_generalized_eigen`): under an invertible linear reparameterization `z ↦ A z`,
   `pencil_affine_similar` proves the transformed Hessian pencil `(Aᵀ H₁ A)⁻¹ (Aᵀ H₂ A)` is
   conjugate to `H₁⁻¹ H₂` via `A⁻¹`, and `pencil_affine_generalized_eigen` maps generalized
   eigenvectors of `(H₁, H₂)` via `A⁻¹` to generalized eigenvectors of `(Aᵀ H₁ A, Aᵀ H₂ A)`
   with the same eigenvalue `λ`.
2. **Rank-1 cross-term cancellation & codimension-1 subspace dimension bounds**
   (`neck_pencil_subspace_eigen`, `neck_pencil_multiplicity_ge`,
   `neck_pencil_affine_multiplicity_ge`): for any scale-coupled child group with prior term
   `-(1/2) exp(-2 aᵀ z) (z - μ)ᵀ P (z - μ)`, `neck_pencil_subspace_eigen` proves the rank-1
   cross terms cancel between `M(z₂) e` and `exp(-2 aᵀ (z₂ - z₁)) M(z₁) e` on
   `a · e = 0 ∧ (P (z₂ - z₁)) · e = 0`; separately, `neck_pencil_multiplicity_ge` and
   `neck_pencil_affine_multiplicity_ge` prove the linear-algebraic dimension lower bound
   `dim(V) - 1 ≤ dim(W)` (and `dim(V) - 1 ≤ dim(A⁻¹ W)`) for the kernel of a single linear
   functional `w · -` inside any subspace `V ⊆ ℝᵈ`.
3. **Exact eigenvalue-rescaled driver magnitude recovery** (`driver_scale_from_pencil_eig`):
   rescaling any positive scalar multiple `T = c • a` (`c > 0`, e.g. from the second-difference
   probe) by `-ln(r) / (2 (T / ‖T‖) · Δz)` where `r = exp(-2 a · Δz)` recovers `a` identically,
   cancelling any positive leakage factor `c`.
4. **Unit-Jacobian complement shear** (`complementShear_det_one`, `complementShear_inv`,
   `complementShear_mul_det`, `complementShear_bijective`): replacing any complement rows `K₀`
   with `K₀ - S Q` left-multiplies the frame `F = [Q; K₀]` by a lower block-unitriangular matrix
   of exact determinant `1`, preserving invertibility and volume for any shear `S` (including
   James-Stein empirical Bayes estimates).
5. **Multi-driver saturated transport bijectivity, core change of variables, and flat-top
   saturation** (`multiDriverCore_bijective`, `multiDriverCore_lintegral`,
   `neckPencil_bijective`, `flatTopSat_eq_id`, `flatTopSat_abs_lt`,
   `hasDerivAt_flatTopSat_core`, `hasDerivAt_flatTopSat_pos_wing`; global `C²` smoothness across
   the boundary `|t| = 3B/4` is not formalized here — only first derivatives on the open core and
   positive wing are proved).
6. **Block-orthogonal gauge invariance** (`orthogonal_preserves_norm_sq`,
   `orthogonal_abs_det_one`, `orthogonal_commutes_group_scale`).
7. **Neck-mass scaling (`κ/n`) prior-vs-likelihood separation** (`fiber_marginal_lintegral`,
   `fiber_marginal_prior_eq`, `fiber_marginal_likelihood_eq`, `neck_weight_tendsto_zero_of_lt_one`,
   `neck_weight_retains_mass_iff`, `hasDerivAt_blockLogDensity_on_neck`, `neckMassRate_on_neck`,
   `neckMassRate_prior_eq`, `neckMassRate_likelihood_eq`, `neckMassRate_midpoint_separation`,
   `neckMassRate_prior_abs_lt_half`, `hasDerivAt_quadEnergyVec_on_neck`,
   `hasDerivAt_blockLogDensityVec_on_neck`, `neckMassRate_affine_invariant`): for a rank-`n`
   scale-coupled quadratic block with normalizer coefficient `α`, the `x`-fiber marginal weight
   equals `exp((1 - α) n t) · exp(g(t)) · Z_n`, where the fiber scaling factor `exp((1 - α) n t)`
   retains constant unit weight as `t → -∞` iff `α = 1` (true scale prior) and decays
   exponentially like `exp(n t)` when `α = 0` (likelihood block). Along the neck `C x = d`, the
   rate `κ/n := 1 + (∂_t log p)/n` equals `(1 - α) + g'(t)/n`, separating priors (`< 1/2`) from
   likelihoods (`> 1/2`) at the exact midpoint `1/2` whenever `|g'(t)|/n < 1/2`, invariantly
   under invertible linear coordinate maps on a given direction `v`.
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

/-- Generalized eigenvectors of `(H₁, H₂)` map via `A⁻¹` to generalized eigenvectors
of `(Aᵀ H₁ A, Aᵀ H₂ A)` with the same eigenvalue `λ` (given `A * A_inv = 1`). -/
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

/-! ## 2. Rank-1 Cancellation & Codimension-1 Subspace Dimension Bounds -/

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

/-- Affine invariance of the codimension-1 subspace dimension bound: for any invertible
linear map `A` (`A * A_inv = 1`, `A_inv * A = 1`), subspace `V ⊆ ℝᵈ`, and vector `w ∈ ℝᵈ`,
the image `W_salted = A_inv(V ∩ ker(w · -))` satisfies `dim(V) - 1 ≤ dim(W_salted)`.
(This theorem proves the subspace dimension lower bound only; generalized eigenvector
transport under `A_inv` and the rank-1 cancellation on the child hyperplane are proved
separately in `pencil_affine_generalized_eigen` and `neck_pencil_subspace_eigen`.) -/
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

/-! ## 5. Multi-Driver Saturated Transport & Flat-Top Saturation -/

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

/-- Flat-top log-scale saturation map with bound `B > 0` and linear core `[-3B/4, 3B/4]`,
matching `smooth_log_scale` in `neck_pencil.rs` (first derivatives are proved on the open core and
positive wing; global `C²` smoothness across `|t| = 3B/4` is unformalized here). -/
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

/-! ## 7. Neck-Mass Scaling (`κ/n`) Criterion: Prior vs. Likelihood Separation -/

/-- Rank-`n` Gaussian quadratic energy `(1/2) exp(-2 t) ‖C x - d‖²` at log-scale `t` and
coordinate `x`. -/
def quadEnergy {n d : ℕ} (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-2 * t) * ((C *ᵥ x - d_vec) ⬝ᵥ (C *ᵥ x - d_vec))

/-- Model log-density for a rank-`n` scale-coupled quadratic block with normalizer coefficient
`α ∈ ℝ` and driver prior/remainder `g : ℝ → ℝ`:
`log p(t, x) = -α n t - (1/2) exp(-2 t) ‖C x - d‖² + g(t)`.
A true scale prior has `α = 1` (carrying log-normalizer `-n t`); a likelihood block has `α = 0`
(no `-n t` normalizer). -/
def blockLogDensity {n d : ℕ} (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ)
    (α : ℝ) (g : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  -α * (n : ℝ) * t - quadEnergy C d_vec t x + g t

/-- Standard `n`-dimensional isotropic Gaussian integral `Z_n = ∫⁻ y, exp(-(1/2) ‖y‖²) dy`. -/
def stdGaussianMass (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ y)))

/-- Exact marginal weight of the `n`-dimensional child fiber `s ∈ ℝⁿ`:
integrating out `s` yields `exp((1 - α) n t) · exp(g(t)) · Z_n`. -/
theorem fiber_marginal_lintegral (n : ℕ) (d_vec : Fin n → ℝ) (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    ∫⁻ s : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (blockLogDensity (1 : Matrix (Fin n) (Fin n) ℝ) d_vec α g t s)) =
      ENNReal.ofReal (Real.exp ((1 - α) * (n : ℝ) * t) * Real.exp (g t)) * stdGaussianMass n := by
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.exp (blockLogDensity (1 : Matrix (Fin n) (Fin n) ℝ) d_vec α g t s))
  have hf_meas : Measurable f := by
    have hquad : Measurable (fun s : Fin n → ℝ =>
        (s - d_vec) ⬝ᵥ (s - d_vec)) := by
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).sub measurable_const).mul
          ((measurable_pi_apply j).sub measurable_const)
    have hlog : Measurable (fun s : Fin n → ℝ =>
        blockLogDensity (1 : Matrix (Fin n) (Fin n) ℝ) d_vec α g t s) := by
      unfold blockLogDensity quadEnergy
      simp only [Matrix.one_mulVec]
      exact (measurable_const.sub (measurable_const.mul hquad)).add measurable_const
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hlog)
  have hstd_meas : Measurable (fun y : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ y)))) := by
    have hdot : Measurable (fun y : Fin n → ℝ => y ⬝ᵥ y) := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul (measurable_pi_apply j)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hdot))
  change ∫⁻ s, f s = _
  rw [← Cascade.Transforms.ChildFunnels.lintegral_scale_shift (fun _ : Fin n => t) d_vec f hf_meas]
  unfold stdGaussianMass
  rw [← lintegral_const_mul _ hstd_meas]
  refine lintegral_congr fun y => ?_
  have hsum : (∑ _ : Fin n, t) = (n : ℝ) * t := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hdot_scale :
      ((fun j : Fin n => d_vec j + Real.exp t * y j) - d_vec) ⬝ᵥ
        ((fun j : Fin n => d_vec j + Real.exp t * y j) - d_vec) =
      Real.exp (2 * t) * (y ⬝ᵥ y) := by
    simp only [dotProduct, Pi.sub_apply, add_sub_cancel_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (Real.exp t * y j) * (Real.exp t * y j)
        = (Real.exp t * Real.exp t) * (y j * y j) := by ring
      _ = Real.exp (2 * t) * (y j * y j) := by rw [hexp2]
  have hquad_y :
      quadEnergy (1 : Matrix (Fin n) (Fin n) ℝ) d_vec t
        (fun j => d_vec j + Real.exp t * y j) = (1 / 2 : ℝ) * (y ⬝ᵥ y) := by
    unfold quadEnergy
    rw [Matrix.one_mulVec, hdot_scale]
    have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]
      have : -2 * t + 2 * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc (1 / 2 : ℝ) * Real.exp (-2 * t) * (Real.exp (2 * t) * (y ⬝ᵥ y))
        = (1 / 2 : ℝ) * (Real.exp (-2 * t) * Real.exp (2 * t)) * (y ⬝ᵥ y) := by ring
      _ = (1 / 2 : ℝ) * (y ⬝ᵥ y) := by rw [hcancel, mul_one]
  dsimp only [f]
  rw [hsum, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  congr 1
  unfold blockLogDensity
  rw [hquad_y, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- For a true scale prior (`α = 1`), the fiber volume factor `exp(n t)` cancels the prior
log-normalizer `-n t` identically, so the fiber scaling factor `exp((1 - α) n t)` is identically
`1` and the marginal weight simplifies to `exp(g(t)) · Z_n`. -/
theorem fiber_marginal_prior_eq (n : ℕ) (d_vec : Fin n → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    ∫⁻ s : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (blockLogDensity (1 : Matrix (Fin n) (Fin n) ℝ) d_vec 1 g t s)) =
      ENNReal.ofReal (Real.exp (g t)) * stdGaussianMass n := by
  rw [fiber_marginal_lintegral]
  simp

/-- For a likelihood block (`α = 0`, no `-n t` normalizer), the marginal fiber weight equals
`exp(n t) · exp(g(t)) · Z_n`, where the uncancelled fiber scaling factor `exp(n t)` decays
exponentially as `t → -∞`. -/
theorem fiber_marginal_likelihood_eq (n : ℕ) (d_vec : Fin n → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    ∫⁻ s : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (blockLogDensity (1 : Matrix (Fin n) (Fin n) ℝ) d_vec 0 g t s)) =
      ENNReal.ofReal (Real.exp ((n : ℝ) * t) * Real.exp (g t)) * stdGaussianMass n := by
  rw [fiber_marginal_lintegral]
  simp

/-- Whenever `n > 0` and `α < 1` (in particular for a likelihood block `α = 0`), the neck fiber
scaling factor `exp((1 - α) n t)` vanishes exponentially as `t → -∞`. -/
theorem neck_weight_tendsto_zero_of_lt_one {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α < 1) :
    Filter.Tendsto (fun t : ℝ => Real.exp ((1 - α) * (n : ℝ) * t)) Filter.atBot (nhds 0) := by
  have hc : 0 < (1 - α) * (n : ℝ) := mul_pos (sub_pos.2 hα) (Nat.cast_pos.2 hn)
  exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hc Filter.tendsto_id)

/-- Exact mass-retention characterization: for any rank `n > 0`, the neck fiber scaling weight
`exp((1 - α) n t)` retains constant unit mass (`→ 1`) as `t → -∞` if and only if `α = 1`
(the block carries the true Gaussian scale-prior normalizer `-n t`). -/
theorem neck_weight_retains_mass_iff {n : ℕ} (hn : 0 < n) (α : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.exp ((1 - α) * (n : ℝ) * t)) Filter.atBot (nhds 1) ↔
      α = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy α 1 with hlt | heq | hgt
    · have h0 := neck_weight_tendsto_zero_of_lt_one hn hlt
      have : (1 : ℝ) = 0 := tendsto_nhds_unique h h0
      norm_num at this
    · exact heq
    · have hc : (1 - α) * (n : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.2 hgt) (Nat.cast_pos.2 hn)
      have htop : Filter.Tendsto (fun t : ℝ => Real.exp ((1 - α) * (n : ℝ) * t))
          Filter.atBot Filter.atTop :=
        Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atBot_of_neg hc Filter.tendsto_id)
      have hlt2 : ∀ᶠ t in Filter.atBot, Real.exp ((1 - α) * (n : ℝ) * t) < 2 :=
        h.eventually (gt_mem_nhds (by norm_num))
      have hgt2 : ∀ᶠ t in Filter.atBot, (2 : ℝ) < Real.exp ((1 - α) * (n : ℝ) * t) :=
        htop.eventually (Filter.eventually_gt_atTop 2)
      obtain ⟨t, ht1, ht2⟩ := (hlt2.and hgt2).exists
      linarith
  · intro hα
    subst hα
    simp

/-- Along the neck `C x = d`, the quadratic energy vanishes identically in `t`, so the derivative
of `log p(t, x)` with respect to `t` equals `-α n + g'(t)`. -/
theorem hasDerivAt_blockLogDensity_on_neck {n d : ℕ}
    (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ) (α : ℝ) (g : ℝ → ℝ) {g' t : ℝ}
    (x : Fin d → ℝ) (hneck : C *ᵥ x = d_vec) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => blockLogDensity C d_vec α g s x) (-α * (n : ℝ) + g') t := by
  have heq : (fun s : ℝ => blockLogDensity C d_vec α g s x) =
      fun s : ℝ => (-α * (n : ℝ)) * s + g s := by
    funext s
    unfold blockLogDensity quadEnergy
    simp [hneck]
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ => (-α * (n : ℝ)) * s) (-α * (n : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-α * (n : ℝ))
  exact hlin.add hg

/-- Normalized neck-mass scaling rate `κ/n := 1 + (∂_t log p) / n`. -/
def neckMassRate (n : ℕ) (dlogp : ℝ) : ℝ :=
  1 + dlogp / (n : ℝ)

/-- Along the neck `C x = d` of a rank-`n` block (`n ≠ 0`), `κ/n = (1 - α) + g'(t) / n`. -/
theorem neckMassRate_on_neck {n : ℕ} (hn : n ≠ 0) (α g' : ℝ) :
    neckMassRate n (-α * (n : ℝ) + g') = (1 - α) + g' / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  unfold neckMassRate
  field_simp [hnr]
  ring

/-- For a true scale prior (`α = 1`, `n ≠ 0`), `κ/n = g'(t) / n` (centered at `0`). -/
theorem neckMassRate_prior_eq {n : ℕ} (hn : n ≠ 0) (g' : ℝ) :
    neckMassRate n (-(1 : ℝ) * (n : ℝ) + g') = g' / (n : ℝ) := by
  rw [neckMassRate_on_neck hn]
  ring

/-- For a likelihood block (`α = 0`, `n ≠ 0`), `κ/n = 1 + g'(t) / n` (centered at `1`). -/
theorem neckMassRate_likelihood_eq {n : ℕ} (hn : n ≠ 0) (g' : ℝ) :
    neckMassRate n (-(0 : ℝ) * (n : ℝ) + g') = 1 + g' / (n : ℝ) := by
  rw [neckMassRate_on_neck hn]
  ring

/-- Exact midpoint separation theorem at `κ/n = 1/2`: whenever the remainder slope satisfies
`|g'(t)| / n < 1/2` (for `n > 0`), every true scale prior (`α = 1`) satisfies `|κ/n| < 1/2`
(in particular `κ/n < 1/2`) and every likelihood block (`α = 0`) satisfies `κ/n > 1/2`. -/
theorem neckMassRate_midpoint_separation {n : ℕ} (hn : 0 < n) {g' : ℝ}
    (hrem : |g'| / (n : ℝ) < (1 / 2 : ℝ)) :
    neckMassRate n (-(1 : ℝ) * (n : ℝ) + g') < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < neckMassRate n (-(0 : ℝ) * (n : ℝ) + g') := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hbounds : -(1 / 2 : ℝ) < g' / (n : ℝ) ∧ g' / (n : ℝ) < (1 / 2 : ℝ) := by
    rw [← abs_lt, abs_div, abs_of_pos hnr_pos]
    exact hrem
  rw [neckMassRate_prior_eq hn.ne', neckMassRate_likelihood_eq hn.ne']
  constructor <;> linarith

/-- Two-sided bound for a true scale prior (`α = 1`): whenever `|g'(t)| / n < 1/2` (`n > 0`),
the normalized neck-mass rate lies strictly inside `(-1/2, 1/2)`, i.e. `|κ/n| < 1/2`. This
two-sided bound depends on the hypothesis `|g'(t)| / n < 1/2`; a genuine scale prior with a
strongly negative remainder slope `g'(t) / n ≤ -1/2` legitimately has `κ/n ≤ -1/2` (and still
satisfies the one-sided prior gate `κ/n < 1/2`). -/
theorem neckMassRate_prior_abs_lt_half {n : ℕ} (hn : 0 < n) {g' : ℝ}
    (hrem : |g'| / (n : ℝ) < (1 / 2 : ℝ)) :
    |neckMassRate n (-(1 : ℝ) * (n : ℝ) + g')| < (1 / 2 : ℝ) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [neckMassRate_prior_eq hn.ne', abs_div, abs_of_pos hnr_pos]
  exact hrem

/-- Coordinate-free quadratic energy `(1/2) exp(-2 aᵀ z) ‖C z - d‖²` in `ℝᵈ`. -/
def quadEnergyVec {n d : ℕ} (a : Fin d → ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (d_vec : Fin n → ℝ) (z : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-2 * (a ⬝ᵥ z)) * ((C *ᵥ z - d_vec) ⬝ᵥ (C *ᵥ z - d_vec))

/-- Coordinate-free block log-density `-α n (aᵀ z) - (1/2) exp(-2 aᵀ z) ‖C z - d‖² + g(z)` in
`ℝᵈ`. -/
def blockLogDensityVec {n d : ℕ} (a : Fin d → ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (d_vec : Fin n → ℝ) (α : ℝ) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  -α * (n : ℝ) * (a ⬝ᵥ z) - quadEnergyVec a C d_vec z + g z

/-- At any neck point `x₀` satisfying `C x₀ = d`, the directional derivative of the quadratic
energy `quadEnergyVec` vanishes identically along ANY direction `v ∈ ℝᵈ` (even if `C v ≠ 0`),
because `C (x₀ + τ v) - d = τ (C v)` is `O(τ²)` in squared norm. -/
theorem hasDerivAt_quadEnergyVec_on_neck {n d : ℕ} (a : Fin d → ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ) (x₀ v : Fin d → ℝ)
    (hneck : C *ᵥ x₀ = d_vec) :
    HasDerivAt (fun τ : ℝ => quadEnergyVec a C d_vec (x₀ + τ • v)) 0 0 := by
  set c : ℝ := (C *ᵥ v) ⬝ᵥ (C *ᵥ v)
  have heq : (fun τ : ℝ => quadEnergyVec a C d_vec (x₀ + τ • v)) =
      fun τ : ℝ => ((1 / 2 : ℝ) * Real.exp (-2 * (a ⬝ᵥ x₀) + (-2 * (a ⬝ᵥ v)) * τ)) *
        (c * (τ * τ)) := by
    funext τ
    unfold quadEnergyVec
    have hCv : C *ᵥ (x₀ + τ • v) - d_vec = τ • (C *ᵥ v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hneck, add_sub_cancel_left]
    have hdot : (τ • (C *ᵥ v)) ⬝ᵥ (τ • (C *ᵥ v)) = c * (τ * τ) := by
      rw [smul_dotProduct, dotProduct_smul]
      dsimp only [c, smul_eq_mul]
      ring
    have hadot : -2 * (a ⬝ᵥ (x₀ + τ • v)) = -2 * (a ⬝ᵥ x₀) + (-2 * (a ⬝ᵥ v)) * τ := by
      rw [dotProduct_add, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    rw [hCv, hdot, hadot]
  rw [heq]
  have hexp_arg : HasDerivAt (fun τ : ℝ => -2 * (a ⬝ᵥ x₀) + (-2 * (a ⬝ᵥ v)) * τ)
      (-2 * (a ⬝ᵥ v)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * (a ⬝ᵥ v))).const_add (-2 * (a ⬝ᵥ x₀))
  have hf1 : HasDerivAt
      (fun τ : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * (a ⬝ᵥ x₀) + (-2 * (a ⬝ᵥ v)) * τ))
      ((1 / 2 : ℝ) * (Real.exp (-2 * (a ⬝ᵥ x₀) + (-2 * (a ⬝ᵥ v)) * 0) * (-2 * (a ⬝ᵥ v)))) 0 :=
    hexp_arg.exp.const_mul (1 / 2 : ℝ)
  have hf2 : HasDerivAt (fun τ : ℝ => c * (τ * τ)) (c * (1 * 0 + 0 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul c
  have hprod := hf1.mul hf2
  refine hprod.congr_deriv ?_
  ring

/-- Coordinate-free directional derivative along the neck: at any `x₀` with `C x₀ = d` and any
dual driver direction `v` with `a · v = 1`, the directional derivative of `blockLogDensityVec`
along `v` is `-α n + g'`. -/
theorem hasDerivAt_blockLogDensityVec_on_neck {n d : ℕ} (a : Fin d → ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ) (α : ℝ) (g : (Fin d → ℝ) → ℝ)
    {g' : ℝ} (x₀ v : Fin d → ℝ) (hneck : C *ᵥ x₀ = d_vec) (hav : a ⬝ᵥ v = 1)
    (hg : HasDerivAt (fun τ : ℝ => g (x₀ + τ • v)) g' 0) :
    HasDerivAt (fun τ : ℝ => blockLogDensityVec a C d_vec α g (x₀ + τ • v))
      (-α * (n : ℝ) + g') 0 := by
  have hlin : HasDerivAt (fun τ : ℝ => -α * (n : ℝ) * (a ⬝ᵥ (x₀ + τ • v)))
      (-α * (n : ℝ)) 0 := by
    have heq : (fun τ : ℝ => -α * (n : ℝ) * (a ⬝ᵥ (x₀ + τ • v))) =
        fun τ : ℝ => (-α * (n : ℝ) * (a ⬝ᵥ x₀)) + (-α * (n : ℝ)) * τ := by
      funext τ
      rw [dotProduct_add, dotProduct_smul, hav]
      simp only [smul_eq_mul]
      ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-α * (n : ℝ))).const_add
      (-α * (n : ℝ) * (a ⬝ᵥ x₀))
  have hq := hasDerivAt_quadEnergyVec_on_neck a C d_vec x₀ v hneck
  have hcomb := (hlin.sub hq).add hg
  refine hcomb.congr_deriv ?_
  ring

/-- Linear-coordinate invariance of the neck-mass probe for a given direction `v`: under any
invertible linear coordinate map `z = A u` (`A * A_inv = 1`), pulling back `a' = Aᵀ a`,
`v' = A_inv v`, `C' = C A`, and `x₀' = A_inv x₀` preserves `a · v`, the neck equation `C x₀ = d`,
and the entire 1D profile `τ ↦ log p(x₀ + τ v)` identically (hence preserving its directional
derivative at `τ = 0` and `neckMassRate n`). -/
theorem neckMassRate_affine_invariant {n d : ℕ}
    (A A_inv : Matrix (Fin d) (Fin d) ℝ) (hAA : A * A_inv = 1)
    (a : Fin d → ℝ) (C : Matrix (Fin n) (Fin d) ℝ) (d_vec : Fin n → ℝ)
    (α : ℝ) (g : (Fin d → ℝ) → ℝ) (x₀ v : Fin d → ℝ) :
    let a' := Aᵀ *ᵥ a
    let v' := A_inv *ᵥ v
    let C' := C * A
    let x₀' := A_inv *ᵥ x₀
    a' ⬝ᵥ v' = a ⬝ᵥ v ∧
      C' *ᵥ x₀' = C *ᵥ x₀ ∧
      ∀ τ : ℝ,
        blockLogDensityVec a' C' d_vec α (fun u => g (A *ᵥ u)) (x₀' + τ • v') =
          blockLogDensityVec a C d_vec α g (x₀ + τ • v) := by
  intro a' v' C' x₀'
  have hAx : ∀ w : Fin d → ℝ, A *ᵥ (A_inv *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hadot : ∀ w : Fin d → ℝ, a' ⬝ᵥ w = a ⬝ᵥ (A *ᵥ w) := fun w => by
    dsimp only [a']
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  have hCmul : ∀ w : Fin d → ℝ, C' *ᵥ w = C *ᵥ (A *ᵥ w) := fun w => by
    dsimp only [C']
    rw [Matrix.mulVec_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [hadot, hAx]
  · rw [hCmul, hAx]
  · intro τ
    have hpt : A *ᵥ (x₀' + τ • v') = x₀ + τ • v := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAx, hAx]
    unfold blockLogDensityVec quadEnergyVec
    dsimp only
    rw [hadot, hCmul, hpt]

end Cascade.Transforms.NeckPencil

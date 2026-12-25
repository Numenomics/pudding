import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `AffinePeel` inverse uniqueness, LU equivalence, direct `(A, b)` reuse, and residual certificate

Formalizes the mathematical soundness of Win #45 (`numenomics-ir/src/stan_mir.rs`):

1. **Matrix inverse uniqueness & partial-pivoting LU equivalence**
   (`matrix_inv_unique`, `matrix_right_inv_unique`, `lu_partial_piv_inv_eq`,
   `lu_partial_piv_log_abs_det`): any certified inverse `A_inv` (whether computed by
   `faer` partial-pivoting LU or scalar Gauss-Jordan) is mathematically identical, and
   `log |det A| = ∑ i, log |U_{ii}|` from `P A = L U`.
2. **Direct `(A, b)` peel verification equivalence** (`affine_peel_cert_eq_of_Ab`,
   `affine_peel_compose`): matching `(A, b)` directly in `O(d²)` during `lift_density_peeled`
   uniquely determines `A_inv` and `log |det A|`, eliminating the redundant second `O(d³)`
   matrix inversion.
3. **`AffinePeel` roundtrip bijectivity & change-of-variables Jacobian**
   (`affine_peel_roundtrip_iff`, `affine_peel_bijective`, `affine_peel_jacobian_log_abs_det`,
   `affine_peel_pullback_density`): `u = A z + b ↔ z = A⁻¹ (u - b)` (and its symmetric dual)
   with exact Jacobian `log |det J| = log |det A|`.
4. **Residual certificate bound** (`residual_row_sum_certifies_invertible`,
   `is_inverse_entrywise_certifies_invertible`, `residual_inverse_error_bound`):
   `‖A * A_inv - I‖_∞ ≤ tol < 1` (and Rust's entrywise max-norm check `|E_{ij}| ≤ tol` with
   `d * tol < 1`) certifies non-singularity of both `A` and `A_inv` and bounds the forward
   inverse error `‖(A_inv - A⁻¹) y‖_∞ ≤ (tol / (1 - tol)) ‖A_inv‖_∞ ‖y‖_∞`.
-/

noncomputable section

open Matrix BigOperators

namespace Cascade.Transforms.AffinePeelInverse

variable {d : ℕ}

/-! ## 1. Matrix inverse uniqueness & partial-pivoting LU equivalence -/

/-- Any left inverse `C` and right inverse `B` of `A` are equal. -/
theorem matrix_inv_unique (A B C : Matrix (Fin d) (Fin d) ℝ)
    (hR : A * B = 1) (hL : C * A = 1) : B = C := by
  calc
    B = 1 * B := (Matrix.one_mul B).symm
    _ = (C * A) * B := by rw [hL]
    _ = C * (A * B) := Matrix.mul_assoc C A B
    _ = C * 1 := by rw [hR]
    _ = C := Matrix.mul_one C

/-- Any two right inverses of a square matrix over `ℝ` are identical. -/
theorem matrix_right_inv_unique (A B C : Matrix (Fin d) (Fin d) ℝ)
    (hB : A * B = 1) (hC : A * C = 1) : B = C :=
  matrix_inv_unique A B C hB (mul_eq_one_comm.mp hC)

/-- A certified right inverse `A * B = 1` implies `A.det ≠ 0` and `B = A⁻¹`. -/
theorem matrix_right_inv_eq_nonsing_inv (A B : Matrix (Fin d) (Fin d) ℝ)
    (hB : A * B = 1) : IsUnit A.det ∧ B = A⁻¹ := by
  have hdet : A.det * B.det = 1 := by
    have := congrArg Matrix.det hB
    rwa [det_mul, det_one] at this
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  refine ⟨hA, matrix_right_inv_unique A B A⁻¹ hB (mul_nonsing_inv A hA)⟩

/-- If `P * A = L * U` with `L`, `U` invertible (as produced by partial-pivoting LU),
then `U⁻¹ * L⁻¹ * P` is the unique inverse of `A` and equals any certified inverse `B`
(such as one computed by Gauss-Jordan). -/
theorem lu_partial_piv_inv_eq (A B P L U : Matrix (Fin d) (Fin d) ℝ)
    (hPA : P * A = L * U)
    (hL : IsUnit L.det) (hU : IsUnit U.det)
    (hB : A * B = 1) :
    A * (U⁻¹ * L⁻¹ * P) = 1 ∧ B = U⁻¹ * L⁻¹ * P := by
  have hleft : (U⁻¹ * L⁻¹ * P) * A = 1 := by
    calc
      (U⁻¹ * L⁻¹ * P) * A = U⁻¹ * (L⁻¹ * (P * A)) := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (L⁻¹ * (L * U)) := by rw [hPA]
      _ = U⁻¹ * ((L⁻¹ * L) * U) := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (1 * U) := by rw [nonsing_inv_mul L hL]
      _ = U⁻¹ * U := by rw [Matrix.one_mul]
      _ = 1 := nonsing_inv_mul U hU
  have hright : A * (U⁻¹ * L⁻¹ * P) = 1 := mul_eq_one_comm.mp hleft
  exact ⟨hright, matrix_inv_unique A B (U⁻¹ * L⁻¹ * P) hB hleft⟩

/-- Under partial-pivoting LU `P * A = L * U` with `|det P| = 1`, `det L = 1`, and upper
triangular `U` having nonzero diagonal pivots `U i i ≠ 0`, `log |det A| = ∑ i, log |U i i|`. -/
theorem lu_partial_piv_log_abs_det (A P L U : Matrix (Fin d) (Fin d) ℝ)
    (hPA : P * A = L * U)
    (hP : |P.det| = 1) (hL : L.det = 1)
    (hU_tri : U.BlockTriangular id)
    (hU_diag : ∀ i : Fin d, U i i ≠ 0) :
    Real.log |A.det| = ∑ i : Fin d, Real.log |U i i| := by
  have hdet_eq : P.det * A.det = L.det * U.det := by
    have := congrArg Matrix.det hPA
    rwa [det_mul, det_mul] at this
  have hU_det : U.det = ∏ i : Fin d, U i i := Matrix.det_of_isUpperTriangular hU_tri
  have habs_eq : |A.det| = ∏ i : Fin d, |U i i| := by
    have h1 : |P.det * A.det| = |L.det * U.det| := congrArg abs hdet_eq
    rw [abs_mul, hP, one_mul, abs_mul, hL, abs_one, one_mul, hU_det,
      Finset.abs_prod] at h1
    exact h1
  rw [habs_eq, Real.log_prod fun i _ => abs_ne_zero.mpr (hU_diag i)]

/-- Row-major / column-major duality used by `invert_matrix_row_major_faer`:
inverting `Aᵀ` in column-major order yields `(A⁻¹)ᵀ` (row-major `A⁻¹`) and preserves `|det A|`. -/
theorem transpose_inv_and_log_abs_det (A B : Matrix (Fin d) (Fin d) ℝ)
    (hB : Aᵀ * B = 1) :
    A * Bᵀ = 1 ∧ Real.log |Aᵀ.det| = Real.log |A.det| := by
  have h1 : A * Bᵀ = 1 := by
    have h := congrArg Matrix.transpose hB
    rw [transpose_mul, transpose_transpose, transpose_one] at h
    exact mul_eq_one_comm.mp h
  exact ⟨h1, by rw [det_transpose]⟩

/-! ## 2. `AffinePeel` certificate, direct `(A, b)` reuse, and composition -/

/-- Certified affine peel parameters `(A, A_inv, b, log_abs_det)` matching `stan_mir::AffinePeel`. -/
structure AffinePeelCert (d : ℕ) where
  A : Matrix (Fin d) (Fin d) ℝ
  A_inv : Matrix (Fin d) (Fin d) ℝ
  b : Fin d → ℝ
  log_abs_det : ℝ
  h_inv : A * A_inv = 1
  h_log_det : log_abs_det = Real.log |A.det|

/-- Direct `(A, b)` verification equivalence: if two certified peels share the same linear map
`A` and shift `b`, they necessarily have the exact same inverse `A_inv` and `log_abs_det`.
Thus `lift_density_peeled` only needs to verify `(A, b)` in `O(d²)` and reuse `A_inv` and
`log_abs_det` without repeating `O(d³)` inversion. -/
theorem affine_peel_cert_eq_of_Ab (p₁ p₂ : AffinePeelCert d)
    (hA : p₁.A = p₂.A) (hb : p₁.b = p₂.b) :
    p₁.A_inv = p₂.A_inv ∧ p₁.log_abs_det = p₂.log_abs_det ∧ p₁ = p₂ := by
  have hinv : p₁.A_inv = p₂.A_inv :=
    matrix_right_inv_unique p₁.A p₁.A_inv p₂.A_inv p₁.h_inv (hA ▸ p₂.h_inv)
  have hld : p₁.log_abs_det = p₂.log_abs_det := by
    rw [p₁.h_log_det, p₂.h_log_det, hA]
  have heq : p₁ = p₂ := by
    cases p₁
    cases p₂
    simp only at hA hb hinv hld
    subst hA; subst hb; subst hinv; subst hld
    rfl
  exact ⟨hinv, hld, heq⟩

/-- Composition of two certified affine peels (`AffinePeel::after`):
`(A₂ A₁)(A₁⁻¹ A₂⁻¹) = I` and `log |det(A₂ A₁)| = log |det A₂| + log |det A₁|`. -/
theorem affine_peel_compose (p₂ p₁ : AffinePeelCert d) :
    (p₂.A * p₁.A) * (p₁.A_inv * p₂.A_inv) = 1 ∧
    Real.log |(p₂.A * p₁.A).det| = p₂.log_abs_det + p₁.log_abs_det := by
  have hmul : (p₂.A * p₁.A) * (p₁.A_inv * p₂.A_inv) = 1 := by
    calc
      (p₂.A * p₁.A) * (p₁.A_inv * p₂.A_inv)
          = p₂.A * ((p₁.A * p₁.A_inv) * p₂.A_inv) := by simp only [Matrix.mul_assoc]
      _ = p₂.A * (1 * p₂.A_inv) := by rw [p₁.h_inv]
      _ = p₂.A * p₂.A_inv := by rw [Matrix.one_mul]
      _ = 1 := p₂.h_inv
  have hdet₁ : p₁.A.det ≠ 0 := isUnit_iff_ne_zero.mp (matrix_right_inv_eq_nonsing_inv p₁.A p₁.A_inv p₁.h_inv).1
  have hdet₂ : p₂.A.det ≠ 0 := isUnit_iff_ne_zero.mp (matrix_right_inv_eq_nonsing_inv p₂.A p₂.A_inv p₂.h_inv).1
  refine ⟨hmul, ?_⟩
  rw [det_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hdet₂) (abs_ne_zero.mpr hdet₁),
    p₂.h_log_det, p₁.h_log_det]

/-! ## 3. Roundtrip bijectivity & change-of-variables Jacobian (`log |det A|`) -/

/-- Forward affine peel map `z ↦ A z + b`. -/
def affinePeelFwd (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  A *ᵥ z + b

/-- Inverse affine peel map `u ↦ A_inv (u - b)`. -/
def affinePeelInv (A_inv : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  A_inv *ᵥ (u - b)

/-- Left inverse: `A_inv (A z + b - b) = z`. -/
theorem affine_peel_left_inv (A A_inv : Matrix (Fin d) (Fin d) ℝ) (b z : Fin d → ℝ)
    (hinv : A * A_inv = 1) :
    affinePeelInv A_inv b (affinePeelFwd A b z) = z := by
  unfold affinePeelInv affinePeelFwd
  rw [add_sub_cancel_right, mulVec_mulVec, mul_eq_one_comm.mp hinv, one_mulVec]

/-- Right inverse: `A (A_inv (u - b)) + b = u`. -/
theorem affine_peel_right_inv (A A_inv : Matrix (Fin d) (Fin d) ℝ) (b u : Fin d → ℝ)
    (hinv : A * A_inv = 1) :
    affinePeelFwd A b (affinePeelInv A_inv b u) = u := by
  unfold affinePeelFwd affinePeelInv
  rw [mulVec_mulVec, hinv, one_mulVec, sub_add_cancel]

/-- Roundtrip equivalence `u = A_inv (z - b) ↔ z = A u + b`. -/
theorem affine_peel_roundtrip_iff (A A_inv : Matrix (Fin d) (Fin d) ℝ) (b u z : Fin d → ℝ)
    (hinv : A * A_inv = 1) :
    u = affinePeelInv A_inv b z ↔ z = affinePeelFwd A b u := by
  constructor
  · intro hu
    rw [hu]
    exact (affine_peel_right_inv A A_inv b z hinv).symm
  · intro hz
    rw [hz]
    exact (affine_peel_left_inv A A_inv b u hinv).symm

/-- `z ↦ A z + b` is a bijection on `ℝ^d` whenever `A * A_inv = 1`. -/
theorem affine_peel_bijective (A A_inv : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (hinv : A * A_inv = 1) :
    Function.Bijective (affinePeelFwd A b) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨affinePeelInv A_inv b,
      fun z => affine_peel_left_inv A A_inv b z hinv,
      fun u => affine_peel_right_inv A A_inv b u hinv⟩

/-- Fréchet derivative of `z ↦ A z + b` at any point `z` is the linear map `A`. -/
theorem affine_peel_hasFDerivAt (A : Matrix (Fin d) (Fin d) ℝ) (b z : Fin d → ℝ) :
    HasFDerivAt (affinePeelFwd A b) (toLin' A).toContinuousLinearMap z :=
  (toLin' A).toContinuousLinearMap.hasFDerivAt.add_const b

/-- Exact log-Jacobian determinant of `z ↦ A z + b`: `log |det J(z)| = log |det A|`. -/
theorem affine_peel_jacobian_log_abs_det (A : Matrix (Fin d) (Fin d) ℝ) (b z : Fin d → ℝ) :
    Real.log |LinearMap.det (fderiv ℝ (affinePeelFwd A b) z).toLinearMap| =
      Real.log |A.det| := by
  rw [(affine_peel_hasFDerivAt A b z).fderiv]
  change Real.log |A.mulVecLin.det| = Real.log |A.det|
  rw [Matrix.det_mulVecLin]

/-- Change-of-variables pullback density identity: adding `log |det A|` to `logp (A z + b)`
multiplies `exp (logp (A z + b))` by `|det J(z)|`. -/
theorem affine_peel_pullback_density (logp : (Fin d → ℝ) → ℝ)
    (A A_inv : Matrix (Fin d) (Fin d) ℝ) (b z : Fin d → ℝ)
    (hinv : A * A_inv = 1) :
    Real.exp (logp (affinePeelFwd A b z) + Real.log |A.det|) =
      Real.exp (logp (affinePeelFwd A b z)) *
        |LinearMap.det (fderiv ℝ (affinePeelFwd A b) z).toLinearMap| := by
  have hdet : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (matrix_right_inv_eq_nonsing_inv A A_inv hinv).1
  rw [(affine_peel_hasFDerivAt A b z).fderiv]
  change Real.exp (logp (affinePeelFwd A b z) + Real.log |A.det|) =
    Real.exp (logp (affinePeelFwd A b z)) * |A.mulVecLin.det|
  rw [Matrix.det_mulVecLin, Real.exp_add, Real.exp_log (abs_pos.mpr hdet)]

/-! ## 4. Residual certificate bound (`‖A * A_inv - I‖_∞ ≤ tol < 1`) -/

/-- Row-sum (`ℓ∞` operator) norm bound on `E = M - I`: if every row of `M - I` has `ℓ₁` norm
strictly less than `1`, then `M` has trivial kernel (Levy-Desplanques / Neumann bound). -/
theorem residual_row_sum_ker_trivial (M : Matrix (Fin d) (Fin d) ℝ)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, |(M - 1) i j| < 1) :
    ∀ x : Fin d → ℝ, M *ᵥ x = 0 → x = 0 := by
  intro x hMx
  by_contra hx
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hne with ⟨i₁, hi₁⟩
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) huniv
  have hpos : 0 < |x i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁))
  have hcoord : x i₀ + ((M - 1) *ᵥ x) i₀ = 0 := by
    have hMsub : (M - 1) *ᵥ x = M *ᵥ x - x := by
      rw [Matrix.sub_mulVec, one_mulVec]
    have h0 : (M *ᵥ x) i₀ = 0 := congrFun hMx i₀
    have h1 := congrFun hMsub i₀
    simp only [Pi.sub_apply, h0, zero_sub] at h1
    linarith
  have hxi0 : |x i₀| = |((M - 1) *ᵥ x) i₀| := by
    have : x i₀ = -((M - 1) *ᵥ x) i₀ := by linarith
    rw [this, abs_neg]
  have htri : |((M - 1) *ᵥ x) i₀| ≤ (∑ j : Fin d, |(M - 1) i₀ j|) * |x i₀| := by
    change |∑ j : Fin d, (M - 1) i₀ j * x j| ≤ _
    calc
      |∑ j : Fin d, (M - 1) i₀ j * x j|
          ≤ ∑ j : Fin d, |(M - 1) i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(M - 1) i₀ j| * |x j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin d, |(M - 1) i₀ j| * |x i₀| := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin d, |(M - 1) i₀ j|) * |x i₀| := (Finset.sum_mul _ _ _).symm
  have hstrict : (∑ j : Fin d, |(M - 1) i₀ j|) * |x i₀| < 1 * |x i₀| :=
    mul_lt_mul_of_pos_right (hrow i₀) hpos
  linarith

/-- If `‖A * A_inv - I‖_{∞,op} ≤ tol < 1`, then `A * A_inv`, `A`, and `A_inv` are all
non-singular (`IsUnit det`). -/
theorem residual_row_sum_certifies_invertible
    (A A_inv : Matrix (Fin d) (Fin d) ℝ) (tol : ℝ)
    (htol : tol < 1)
    (hres : ∀ i : Fin d, ∑ j : Fin d, |(A * A_inv - 1) i j| ≤ tol) :
    IsUnit (A * A_inv).det ∧ IsUnit A.det ∧ IsUnit A_inv.det := by
  have hrow : ∀ i : Fin d, ∑ j : Fin d, |(A * A_inv - 1) i j| < 1 :=
    fun i => lt_of_le_of_lt (hres i) htol
  have hinj : Function.Injective (A * A_inv).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact residual_row_sum_ker_trivial (A * A_inv) hrow x hx
  have hbij : Function.Bijective (A * A_inv).mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hM_unit : IsUnit (A * A_inv).det := by
    rw [← Matrix.det_mulVecLin]
    let e := LinearEquiv.ofBijective (A * A_inv).mulVecLin hbij
    have hmul_det : e.toLinearMap.det * e.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v => e.apply_symm_apply v
      rw [hcomp, LinearMap.det_id]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul_det)
  have hM_ne : A.det * A_inv.det ≠ 0 := by
    rw [← det_mul]
    exact isUnit_iff_ne_zero.mp hM_unit
  exact ⟨hM_unit,
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hM_ne),
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hM_ne)⟩

/-- Rust's `is_inverse` entrywise max-norm certificate: if `|(A * A_inv - I)_{ij}| ≤ tol`
for all `i, j` and `d * tol < 1`, then `A` and `A_inv` are guaranteed invertible. -/
theorem is_inverse_entrywise_certifies_invertible
    (A A_inv : Matrix (Fin d) (Fin d) ℝ) (tol : ℝ)
    (hdtol : (d : ℝ) * tol < 1)
    (hres : ∀ i j : Fin d, |(A * A_inv - 1) i j| ≤ tol) :
    IsUnit (A * A_inv).det ∧ IsUnit A.det ∧ IsUnit A_inv.det := by
  refine residual_row_sum_certifies_invertible A A_inv ((d : ℝ) * tol) hdtol fun i => ?_
  calc
    ∑ j : Fin d, |(A * A_inv - 1) i j|
        ≤ ∑ _j : Fin d, tol := Finset.sum_le_sum fun j _ => hres i j
    _ = (d : ℝ) * tol := by simp [Finset.sum_const, Finset.card_univ]

/-- Forward inverse accuracy bound from the residual certificate:
if `‖A * A_inv - I‖_{∞,op} ≤ tol < 1`, then for any vector `y` bounded by `|y k| ≤ B`,
every coordinate `i` satisfies
`|(A_inv *ᵥ y - A⁻¹ *ᵥ y) i| ≤ (∑ j, |A_inv i j|) * (tol / (1 - tol)) * B`. -/
theorem residual_inverse_error_bound
    (A A_inv : Matrix (Fin d) (Fin d) ℝ) (tol B : ℝ) (y : Fin d → ℝ)
    (htol_nonneg : 0 ≤ tol) (htol_lt : tol < 1)
    (hres : ∀ i : Fin d, ∑ j : Fin d, |(A * A_inv - 1) i j| ≤ tol)
    (hy : ∀ k : Fin d, |y k| ≤ B) :
    ∀ i : Fin d,
      |(A_inv *ᵥ y - A⁻¹ *ᵥ y) i| ≤
        (∑ j : Fin d, |A_inv i j|) * (tol / (1 - tol)) * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · intro i; exact Fin.elim0 i
  obtain ⟨hM_unit, hA_unit, _⟩ :=
    residual_row_sum_certifies_invertible A A_inv tol htol_lt hres
  set M : Matrix (Fin d) (Fin d) ℝ := A * A_inv with hMdef
  set E : Matrix (Fin d) (Fin d) ℝ := M - 1 with hEdef
  set v : Fin d → ℝ := M⁻¹ *ᵥ y with hvdef
  have hMv : M *ᵥ v = y := by
    rw [hvdef, mulVec_mulVec, mul_nonsing_inv M hM_unit, one_mulVec]
  have hAinv_eq : A⁻¹ = A_inv * M⁻¹ := by
    have hprod : A * (A_inv * M⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← hMdef, mul_nonsing_inv M hM_unit]
    exact (matrix_right_inv_eq_nonsing_inv A (A_inv * M⁻¹) hprod).2.symm
  have hdiff_vec : A_inv *ᵥ y - A⁻¹ *ᵥ y = A_inv *ᵥ (E *ᵥ v) := by
    have hy_sub_v : y - v = E *ᵥ v := by
      rw [hEdef, Matrix.sub_mulVec, one_mulVec, hMv]
    rw [hAinv_eq, ← mulVec_mulVec, ← hvdef, ← Matrix.mulVec_sub, hy_sub_v]
  -- Bound max_k |v k| ≤ B / (1 - tol).
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) huniv
  have hvk₀_tri : |v k₀| ≤ |y k₀| + |(E *ᵥ v) k₀| := by
    have heq : v k₀ = y k₀ - (E *ᵥ v) k₀ := by
      have h1 : (E *ᵥ v) k₀ = (M *ᵥ v) k₀ - v k₀ := by
        rw [hEdef, Matrix.sub_mulVec, one_mulVec]; rfl
      rw [hMv] at h1
      linarith
    rw [heq]
    exact abs_sub _ _
  have hEv_bound : ∀ k : Fin d, |(E *ᵥ v) k| ≤ tol * |v k₀| := by
    intro k
    change |∑ j : Fin d, E k j * v j| ≤ _
    calc
      |∑ j : Fin d, E k j * v j|
          ≤ ∑ j : Fin d, |E k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |E k j| * |v j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin d, |E k j| * |v k₀| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hk₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin d, |E k j|) * |v k₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ tol * |v k₀| :=
          mul_le_mul_of_nonneg_right (hres k) (abs_nonneg _)
  have h1sub_pos : 0 < 1 - tol := sub_pos.mpr htol_lt
  have hv_max_le : |v k₀| ≤ B / (1 - tol) := by
    have hstep : (1 - tol) * |v k₀| ≤ B := by
      have h1 := hEv_bound k₀
      have h2 := hy k₀
      nlinarith
    exact (le_div_iff₀ h1sub_pos).mpr (by linarith)
  have hEv_B : ∀ k : Fin d, |(E *ᵥ v) k| ≤ (tol / (1 - tol)) * B := by
    intro k
    calc
      |(E *ᵥ v) k| ≤ tol * |v k₀| := hEv_bound k
      _ ≤ tol * (B / (1 - tol)) := mul_le_mul_of_nonneg_left hv_max_le htol_nonneg
      _ = (tol / (1 - tol)) * B := by ring
  intro i
  rw [hdiff_vec]
  change |∑ j : Fin d, A_inv i j * (E *ᵥ v) j| ≤ _
  calc
    |∑ j : Fin d, A_inv i j * (E *ᵥ v) j|
        ≤ ∑ j : Fin d, |A_inv i j * (E *ᵥ v) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |A_inv i j| * |(E *ᵥ v) j| :=
        Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin d, |A_inv i j| * ((tol / (1 - tol)) * B) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hEv_B j) (abs_nonneg _)
    _ = (∑ j : Fin d, |A_inv i j|) * ((tol / (1 - tol)) * B) := (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin d, |A_inv i j|) * (tol / (1 - tol)) * B := by ring

end Cascade.Transforms.AffinePeelInverse

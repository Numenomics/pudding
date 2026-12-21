import Cascade.Transforms.SchurCollapseV06
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Cascade v0.6 M3 — Structural Pass, Horseshoe Bijection, CPR Superset & OutputContract

Formalizes the mathematical invariants for the v0.6 M3 structural pass and contract layer:

1. **Structural hierarchical non-centering & regularized (Finnish) horseshoe bijection**:
   - General triangular non-centering bijection `T(u, v) = (u, μ u + exp(φ u) * v)` with exact
     pointwise left/right inverses, bijectivity, algebraic block lower-triangular matrix
     determinant `∏ j, exp(φ u j)`, log-determinant `∑ j, φ u j`, and algebraic pullback
     log-density identity. (Does not formalize a measure-theoretic change-of-variables theorem
     for the pushforward measure on `ℝ^{m+n}`.)
   - Regularized (Finnish) horseshoe log-scale `horseshoeLogScale`: exact equivalence to the
     harmonic-mean slab-regularized variance `(c² · τ²λ²) / (c² + τ²λ²)`, strict positivity,
     strict upper bounds `< c²` and `< τ²λ²`, and exact prior-plus-Jacobian cancellation.
   - Composition with Pass 0 affine peeling (`SchurCollapseV06.peel` / `unpeel`): exact
     pointwise left/right inverses, bijectivity, algebraic additive block-triangular log-Jacobian,
     and exact cancellation `-log |det A| + log |det A| = 0`.

2. **Structural-support superset CPR coloring & IR admission soundness (Astra §2.1)**:
   - `IsSupportSuperset S H` and `IsStructuralCprColoring S color` imply `IsCprColoring H color`
     (bridging to `SchurCollapseV06`) and exact masked decoding
     `maskedCprDecode S H color i j = H i j` for every `(i, j)` (zero and nonzero entries alike),
     in exact real arithmetic given exact HVPs and a valid support superset `S`.
   - Global quadratic admission soundness: any finite sum of structurally quadratic factors in `w`
     equals a single global `quadPotential` with summed constant, linear vector, and symmetric
     precision matrix; closed under arbitrary linear pullback `w ↦ L *ᵥ w`.

3. **`OutputContract` separation & finite-grid digital-shift RQMC unbiasedness (Astra §1, §2.3)**:
   - Antithetic vs i.i.d. pair laws on a finite state space: `P_anti(X₁ + X₂ = 2μ) = 1`,
     `P_iid(X₁ + X₂ = 2μ) < 1`, total-variation event lower bound, and constructive `Fin 2`
     witness with exact `TV = 1 / 2 > 0`.
   - Digital-shift RQMC on the finite `BitVec k` dyadic grid: `x ↦ x ^^^ s` is an involution /
     bijection for every shift `s`; averaging over all uniform shifts `s : BitVec k` yields exact
     discrete marginal uniformity for every fixed net point and exact unbiasedness for any point
     set `pts : Fin N → BitVec k` (`N > 0`) without any independence assumption between net points.
     (Establishes exact finite-grid unbiasedness on `BitVec k`; continuous `[0, 1)^d` proposals
     and IEEE-754 floating-point conversions are approximated by this discrete grid model.)
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.StructuralPassAndContractV06

open Cascade.Transforms.SchurCollapseV06

/-! ## 1. Structural Hierarchical Non-Centering & Horseshoe Scale-Location Bijection -/

/-- Forward triangular hierarchical non-centering map `(u, v) ↦ (u, μ u + exp(φ u) * v)`. -/
def nonCenterFwd {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (x.1, fun j => μ x.1 j + Real.exp (φ x.1 j) * x.2 j)

/-- Inverse triangular hierarchical non-centering map `(u, θ) ↦ (u, exp(-φ u) * (θ - μ u))`. -/
def nonCenterInv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (y.1, fun j => Real.exp (-(φ y.1 j)) * (y.2 j - μ y.1 j))

/-- Block lower-triangular Jacobian matrix of `nonCenterFwd` with arbitrary lower-left
cross-derivative block `C`. -/
def nonCenterJacobian {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks 1 0 C (diagonal fun j => Real.exp (φu j))

/-- Exact left inverse of `nonCenterFwd`. -/
theorem nonCenter_left_inv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterInv μ φ (nonCenterFwd μ φ x) = x := by
  ext i
  · rfl
  · simp only [nonCenterInv, nonCenterFwd, add_sub_cancel_left]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Exact right inverse of `nonCenterFwd`. -/
theorem nonCenter_right_inv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterFwd μ φ (nonCenterInv μ φ y) = y := by
  ext i
  · rfl
  · simp only [nonCenterFwd, nonCenterInv]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, add_sub_cancel]

/-- Every triangular hierarchical non-centering map is a bijection. -/
theorem nonCenter_bijective {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ)) :
    Function.Bijective (nonCenterFwd μ φ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨nonCenterInv μ φ, nonCenter_left_inv μ φ, nonCenter_right_inv μ φ⟩

/-- Exact algebraic determinant of the block lower-triangular matrix `nonCenterJacobian`
equals `∏ j, exp(φu j)`. (Algebraic matrix determinant only; does not prove a measure-theoretic
change-of-variables formula for the pushforward measure.) -/
theorem nonCenterJacobian_det {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    (nonCenterJacobian C φu).det = ∏ j : Fin n, Real.exp (φu j) := by
  unfold nonCenterJacobian
  rw [Matrix.det_fromBlocks_zero₁₂, det_one, one_mul, det_diagonal]

/-- The determinant of `nonCenterJacobian` is strictly positive. -/
theorem nonCenterJacobian_det_pos {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    0 < (nonCenterJacobian C φu).det := by
  rw [nonCenterJacobian_det]
  exact Finset.prod_pos fun j _ => Real.exp_pos (φu j)

/-- Exact Jacobian log-determinant of the triangular non-centering map: `∑ j, φu j`. -/
theorem nonCenterJacobian_logDet {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    Real.log (nonCenterJacobian C φu).det = ∑ j : Fin n, φu j := by
  rw [nonCenterJacobian_det, ← Real.exp_sum, Real.log_exp]

/-- Exact algebraic pullback log-density identity combining the target log-density evaluated at
`nonCenterFwd μ φ x` with the block-triangular matrix log-determinant (and pointwise round-trip
recovery from `y`). Does not formalize measure-theoretic Lebesgue change of variables. -/
theorem nonCenter_pullback_logDensity {m n : ℕ}
    (logP : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin n) (Fin m) ℝ)
    (x y : (Fin m → ℝ) × (Fin n → ℝ)) :
    (logP (nonCenterFwd μ φ x) + Real.log |(nonCenterJacobian C (φ x.1)).det| =
      logP (nonCenterFwd μ φ x) + ∑ j : Fin n, φ x.1 j) ∧
    (logP (nonCenterFwd μ φ (nonCenterInv μ φ y)) + ∑ j : Fin n, φ (nonCenterInv μ φ y).1 j -
      ∑ j : Fin n, φ y.1 j = logP y) := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (nonCenterJacobian_det_pos C (φ x.1)), nonCenterJacobian_logDet]
  · rw [nonCenter_right_inv]
    change logP y + ∑ j : Fin n, φ y.1 j - ∑ j : Fin n, φ y.1 j = logP y
    ring

/-- Numerically stable log-scale for the regularized (Finnish) horseshoe:
`log(τ̃_j) = (1 / 2) * (min(log c², 2(log τ + log λ_j)) - log(1 + exp(-|log c² - 2(log τ + log λ_j)|)))`. -/
def horseshoeLogScale (logTau logC2 logLam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (min logC2 (2 * (logTau + logLam)) -
    Real.log (1 + Real.exp (-|logC2 - 2 * (logTau + logLam)|)))

/-- Exact algebraic equivalence between `exp(2 * horseshoeLogScale)` and the textbook
harmonic-mean slab-regularized horseshoe variance `(c² · τ²λ²) / (c² + τ²λ²)`. -/
theorem horseshoe_scale_eq_harmonic (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) =
      (Real.exp logC2 * Real.exp (2 * (logTau + logLam))) /
        (Real.exp logC2 + Real.exp (2 * (logTau + logLam))) := by
  set a : ℝ := logC2
  set b : ℝ := 2 * (logTau + logLam)
  have h2 : 2 * horseshoeLogScale logTau logC2 logLam =
      min a b - Real.log (1 + Real.exp (-|a - b|)) := by
    unfold horseshoeLogScale
    change 2 * ((1 / 2 : ℝ) * (min a b - Real.log (1 + Real.exp (-|a - b|)))) = _
    ring
  rw [h2, Real.exp_sub, Real.exp_log (by positivity : 0 < 1 + Real.exp (-|a - b|))]
  have hea_pos : 0 < Real.exp a := Real.exp_pos a
  have heb_pos : 0 < Real.exp b := Real.exp_pos b
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_neg, Real.exp_sub]
    field_simp [hea_pos.ne', heb_pos.ne']
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba),
      show -(a - b) = b - a by ring, Real.exp_sub]
    field_simp [hea_pos.ne', heb_pos.ne']

/-- Strict positivity of the regularized horseshoe variance `exp(2 * horseshoeLogScale)`. -/
theorem horseshoe_scale_pos (logTau logC2 logLam : ℝ) :
    0 < Real.exp (2 * horseshoeLogScale logTau logC2 logLam) :=
  Real.exp_pos _

/-- The regularized horseshoe variance is strictly bounded above by the slab variance `exp logC2`. -/
theorem horseshoe_scale_lt_slab (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) < Real.exp logC2 := by
  rw [horseshoe_scale_eq_harmonic]
  have hc : 0 < Real.exp logC2 := Real.exp_pos _
  have hl : 0 < Real.exp (2 * (logTau + logLam)) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- The regularized horseshoe variance is strictly bounded above by the unregularized local
variance `exp (2 * (logTau + logLam))`. -/
theorem horseshoe_scale_lt_local (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) < Real.exp (2 * (logTau + logLam)) := by
  rw [horseshoe_scale_eq_harmonic]
  have hc : 0 < Real.exp logC2 := Real.exp_pos _
  have hl : 0 < Real.exp (2 * (logTau + logLam)) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Exact centered-to-non-centered Gaussian scale-mixture prior cancellation:
when `θ j = exp (φ j) * v j`, the centered quadratic log-prior minus its normalizing
log-scale term plus the non-centering Jacobian log-determinant reduces to `-(1/2) ∑ j, v_j²`. -/
theorem horseshoe_prior_cancellation {n : ℕ}
    (φ v θ : Fin n → ℝ)
    (hθ : ∀ j, θ j = Real.exp (φ j) * v j) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, (θ j / Real.exp (φ j)) ^ 2 -
        ∑ j : Fin n, φ j + ∑ j : Fin n, φ j =
      -(1 / 2 : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
  have hdiv : ∀ j, θ j / Real.exp (φ j) = v j := by
    intro j
    rw [hθ j, mul_div_cancel_left₀ _ (Real.exp_pos (φ j)).ne']
  simp_rw [hdiv]
  ring

/-- Regularized (Finnish) horseshoe instance of `horseshoe_prior_cancellation`. -/
theorem horseshoe_prior_cancellation_regularized {n : ℕ}
    (logTau logC2 : ℝ) (logLam v θ : Fin n → ℝ)
    (hθ : ∀ j, θ j = Real.exp (horseshoeLogScale logTau logC2 (logLam j)) * v j) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, (θ j / Real.exp (horseshoeLogScale logTau logC2 (logLam j))) ^ 2 -
        ∑ j : Fin n, horseshoeLogScale logTau logC2 (logLam j) +
        ∑ j : Fin n, horseshoeLogScale logTau logC2 (logLam j) =
      -(1 / 2 : ℝ) * ∑ j : Fin n, (v j) ^ 2 :=
  horseshoe_prior_cancellation (fun j => horseshoeLogScale logTau logC2 (logLam j)) v θ hθ

/-- Composition of Pass 0 affine peeling `u = peel A b z` with triangular non-centering. -/
def peelThenNonCenter {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  nonCenterFwd μ φ (peel A b x.1, x.2)

/-- Inverse of `peelThenNonCenter`: non-centering inverse followed by `unpeel A b`. -/
def nonCenterThenUnpeel {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let x := nonCenterInv μ φ y
  (unpeel A b x.1, x.2)

/-- Exact left inverse of `peelThenNonCenter`. -/
theorem affinePeel_nonCenter_left_inv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det)
    (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterThenUnpeel A b μ φ (peelThenNonCenter A b μ φ x) = x := by
  unfold nonCenterThenUnpeel peelThenNonCenter
  rw [nonCenter_left_inv]
  dsimp only
  rw [unpeel_peel A b x.1 hA]

/-- Exact right inverse of `peelThenNonCenter`. -/
theorem affinePeel_nonCenter_right_inv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det)
    (y : (Fin m → ℝ) × (Fin n → ℝ)) :
    peelThenNonCenter A b μ φ (nonCenterThenUnpeel A b μ φ y) = y := by
  unfold peelThenNonCenter nonCenterThenUnpeel
  dsimp only
  rw [peel_unpeel A b (nonCenterInv μ φ y).1 hA]
  exact nonCenter_right_inv μ φ y

/-- Composing an invertible Pass 0 affine peeling map with triangular non-centering is bijective. -/
theorem affinePeel_nonCenter_bijective {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det) :
    Function.Bijective (peelThenNonCenter A b μ φ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨nonCenterThenUnpeel A b μ φ,
      affinePeel_nonCenter_left_inv A b μ φ hA,
      affinePeel_nonCenter_right_inv A b μ φ hA⟩

/-- Additive log-Jacobian of the composed affine-peeling + triangular non-centering Jacobian. -/
theorem affinePeel_nonCenter_logJacobian {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ)
    (hA : IsUnit A.det) :
    Real.log |(fromBlocks A 0 C (diagonal fun j => Real.exp (φu j))).det| =
      Real.log |A.det| + ∑ j : Fin n, φu j := by
  have hAdet_ne : A.det ≠ 0 := hA.ne_zero
  have hprod_pos : 0 < ∏ j : Fin n, Real.exp (φu j) :=
    Finset.prod_pos fun j _ => Real.exp_pos (φu j)
  rw [Matrix.det_fromBlocks_zero₁₂, det_diagonal, abs_mul,
    abs_of_pos hprod_pos,
    Real.log_mul (abs_ne_zero.mpr hAdet_ne) hprod_pos.ne',
    ← Real.exp_sum, Real.log_exp]

/-- Exact additive log-Jacobian cancellation when composing inverse affine peeling
`z = A⁻¹ *ᵥ (u - b)` with forward affine peeling `u = A *ᵥ z + b` and non-centering. -/
theorem affinePeel_nonCenter_logJacobian_cancel {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (φu : Fin n → ℝ) (hA : IsUnit A.det) :
    Real.log |A⁻¹.det| + Real.log |A.det| = 0 ∧
      (-Real.log |A.det| + ∑ j : Fin n, φu j) + Real.log |A.det| = ∑ j : Fin n, φu j := by
  have hinv_det : A⁻¹.det = A.det⁻¹ := by
    have hmul : A⁻¹.det * A.det = 1 := by
      rw [← det_mul, nonsing_inv_mul A hA, det_one]
    exact eq_inv_of_mul_eq_one_left hmul
  refine ⟨?_, by ring⟩
  rw [hinv_det, abs_inv, Real.log_inv, neg_add_cancel]

/-! ### Inverse-Direction Pass 0 + Pass 1 Composite Jacobian (`whitebox.rs` convention) -/

/-- Inverse-direction Pass 1 + Pass 0 map matching `whitebox.rs`:
first apply a Pass 1 transformation `u = T₁(v)`, then apply the inverse affine peel
`z = unpeel A δ u = A⁻¹ *ᵥ (u - δ)`. -/
def pass1ThenUnpeel {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ)
    (T₁ : (Fin d → ℝ) → (Fin d → ℝ)) (v : Fin d → ℝ) : Fin d → ℝ :=
  unpeel A δ (T₁ v)

/-- Inverse of `pass1ThenUnpeel`: forward peel `u = peel A δ z = A *ᵥ z + δ` followed by `T₁⁻¹`. -/
def peelThenPass1Inv {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ)
    (T₁Inv : (Fin d → ℝ) → (Fin d → ℝ)) (z : Fin d → ℝ) : Fin d → ℝ :=
  T₁Inv (peel A δ z)

/-- Bijectivity of the inverse-direction composite map `v ↦ A⁻¹(T₁(v) - δ)`. -/
theorem pass1ThenUnpeel_bijective {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ)
    (T₁ T₁Inv : (Fin d → ℝ) → (Fin d → ℝ))
    (hA : IsUnit A.det)
    (hL : Function.LeftInverse T₁Inv T₁)
    (hR : Function.RightInverse T₁Inv T₁) :
    Function.Bijective (pass1ThenUnpeel A δ T₁) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨peelThenPass1Inv A δ T₁Inv, ?_, ?_⟩
  · intro v
    unfold peelThenPass1Inv pass1ThenUnpeel
    rw [peel_unpeel A δ (T₁ v) hA, hL v]
  · intro z
    unfold pass1ThenUnpeel peelThenPass1Inv
    rw [hR (peel A δ z), unpeel_peel A δ z hA]

/-- Exact composite determinant identity for `D T = A⁻¹ * D` matching `whitebox.rs`:
`det(A⁻¹ * D) = (det A)⁻¹ * det D` for any nonsingular `A` and arbitrary matrix `D`. -/
theorem inv_peel_composite_det {d : ℕ}
    (A D : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) :
    (A⁻¹ * D).det = A.det⁻¹ * D.det := by
  have _ := hA
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- Exact log-determinant identity for the inverse-direction composite Jacobian
`D T = A⁻¹ * D`: `log |det(A⁻¹ * D)| = -log |det A| + log |det D|` whenever
`A` is nonsingular and `det D ≠ 0`. -/
theorem inv_peel_composite_logDet {d : ℕ}
    (A D : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) (hD : D.det ≠ 0) :
    Real.log |(A⁻¹ * D).det| = -Real.log |A.det| + Real.log |D.det| := by
  rw [inv_peel_composite_det A D hA, abs_mul, abs_inv,
    Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hA.ne_zero)) (abs_ne_zero.mpr hD),
    Real.log_inv]

/-- Inverse-direction composite Jacobian determinant and log-determinant for a nonsingular
peeling matrix `A` composed with any lower-triangular Pass 1 Jacobian `D` having positive
diagonal entries `D i i = exp (φ i)` (with `φ i = 0` on non-child coordinates):
`log |det(A⁻¹ * D)| = -log |det A| + ∑ i, φ i`. -/
theorem inv_peel_lowerTriangular_logDet {d : ℕ}
    (A D : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ)
    (hA : IsUnit A.det)
    (hD_tri : ∀ i j, i < j → D i j = 0)
    (hD_diag : ∀ i, D i i = Real.exp (φ i)) :
    (A⁻¹ * D).det = A.det⁻¹ * ∏ i : Fin d, Real.exp (φ i) ∧
      Real.log |(A⁻¹ * D).det| = -Real.log |A.det| + ∑ i : Fin d, φ i := by
  have hD_det : D.det = ∏ i : Fin d, Real.exp (φ i) := by
    rw [Matrix.det_of_isLowerTriangular D hD_tri]
    exact Finset.prod_congr rfl fun i _ => hD_diag i
  have hprod_pos : 0 < ∏ i : Fin d, Real.exp (φ i) :=
    Finset.prod_pos fun i _ => Real.exp_pos (φ i)
  refine ⟨?_, ?_⟩
  · rw [inv_peel_composite_det A D hA, hD_det]
  · rw [inv_peel_composite_logDet A D hA (by rw [hD_det]; exact hprod_pos.ne'),
      hD_det, abs_of_pos hprod_pos, ← Real.exp_sum, Real.log_exp]

/-- Block-matrix specialization for inverse peeling `A⁻¹` composed with the hierarchical
non-centering Jacobian `nonCenterJacobian C φu` on `Fin m ⊕ Fin n`:
`det(A⁻¹ * J₁) = (det A)⁻¹ * ∏ j, exp(φu j)` and
`log |det(A⁻¹ * J₁)| = -log |det A| + ∑ j, φu j`. -/
theorem inv_peel_nonCenter_logDet {m n : ℕ}
    (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ)
    (hA : IsUnit A.det) :
    (A⁻¹ * nonCenterJacobian C φu).det = A.det⁻¹ * ∏ j : Fin n, Real.exp (φu j) ∧
      Real.log |(A⁻¹ * nonCenterJacobian C φu).det| =
        -Real.log |A.det| + ∑ j : Fin n, φu j := by
  have hdet_mul : (A⁻¹ * nonCenterJacobian C φu).det =
      A.det⁻¹ * (nonCenterJacobian C φu).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hJ_pos : 0 < (nonCenterJacobian C φu).det := nonCenterJacobian_det_pos C φu
  refine ⟨?_, ?_⟩
  · rw [hdet_mul, nonCenterJacobian_det]
  · rw [hdet_mul, abs_mul, abs_inv,
      Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hA.ne_zero)) (abs_ne_zero.mpr hJ_pos.ne'),
      Real.log_inv, abs_of_pos hJ_pos, nonCenterJacobian_logDet]

/-- Concrete 2×2 counterexample (Astra review §1.3) showing the composite Jacobian
`A⁻¹ * D` is NOT generally lower triangular even when `D = 1` (i.e., `T₁ = id`) and `A`
is a nonsingular plane rotation (`A = !![0, -1; 1, 0]`, `A⁻¹ = !![0, 1; -1, 0]`). -/
theorem inv_peel_composite_not_triangular_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsUnit A.det ∧
      (∀ i j : Fin 2, i < j → D i j = 0) ∧
      (A⁻¹ * D) 0 1 ≠ 0 ∧
      Real.log |(A⁻¹ * D).det| = -Real.log |A.det| + Real.log |D.det| := by
  dsimp only
  have hdetA : (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    simp [Matrix.det_fin_two]
  have hunitA : IsUnit (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [hdetA]; exact isUnit_one
  have hinv_eq : (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; -1, 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hunitA, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [Matrix.mul_one, hinv_eq]
    norm_num
  · exact inv_peel_composite_logDet _ _ hunitA (by simp [Matrix.det_one])

/-! ## 2. Structural-Support Superset CPR Coloring & IR Admission Soundness -/

/-- `S` is a structural-support superset of matrix `H` if it contains the diagonal and
every nonzero entry of `H`. -/
def IsSupportSuperset {d : ℕ}
    (S : Fin d → Fin d → Prop) (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, S i i) ∧ (∀ i j, H i j ≠ 0 → S i j)

/-- Structural Curtis–Powell–Reid column coloring relative to a support superset `S`:
distinct columns sharing a row in `S` receive distinct colors. -/
def IsStructuralCprColoring {d K : ℕ}
    (S : Fin d → Fin d → Prop) (color : Fin d → Fin K) : Prop :=
  ∀ i j₁ j₂, j₁ ≠ j₂ → S i j₁ → S i j₂ → color j₁ ≠ color j₂

/-- Support-masked CPR decoding: retains entry `(H *ᵥ colorVec color (color j)) i`
when `S i j` holds and zeroes entries outside `S`. -/
def maskedCprDecode {d K : ℕ}
    (S : Fin d → Fin d → Prop) [DecidableRel S]
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (i j : Fin d) : ℝ :=
  if S i j then (H *ᵥ colorVec color (color j)) i else 0

/-- Any structural CPR coloring of a support superset `S` of `H` is a valid
`SchurCollapseV06.IsCprColoring` of `H`. -/
theorem isCprColoring_of_structural {d K : ℕ}
    (S : Fin d → Fin d → Prop) (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hS : IsSupportSuperset S H) (hcol : IsStructuralCprColoring S color) :
    IsCprColoring H color := by
  intro i j₁ j₂ hne h1 h2
  exact hcol i j₁ j₂ hne (hS.2 i j₁ h1) (hS.2 i j₂ h2)

/-- Exact masked CPR decoding: for a support superset `S` of `H` and a structural CPR
coloring `color`, `maskedCprDecode S H color i j = H i j` for ALL `(i, j)` (both zero
and nonzero entries, including structural-superset positions where `S i j` holds with `H i j = 0`). -/
theorem masked_cpr_decode_eq_entry {d K : ℕ}
    (S : Fin d → Fin d → Prop) [DecidableRel S]
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hS : IsSupportSuperset S H) (hcol : IsStructuralCprColoring S color)
    (i j : Fin d) :
    maskedCprDecode S H color i j = H i j := by
  unfold maskedCprDecode
  split_ifs with hSij
  · rw [hvp_colorVec_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      split_ifs with hck
      · by_contra hne
        exact hcol i k j hkj (hS.2 i k hne) hSij hck
      · rfl
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · symm
    by_contra hne
    exact hSij (hS.2 i j hne)

/-- Any finite sum of exact quadratic factors in `w` equals a single global `quadPotential`
with summed constant, linear term, and precision matrix. -/
theorem global_quadratic_sum_sound {ι : Type*} {d : ℕ}
    (s : Finset ι) (c : ι → ℝ) (b : ι → Fin d → ℝ)
    (P : ι → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ∑ k ∈ s, quadPotential (c k) (b k) (P k) w =
      quadPotential (∑ k ∈ s, c k) (∑ k ∈ s, b k) (∑ k ∈ s, P k) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [quadPotential]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
        ih]
      unfold quadPotential
      rw [add_dotProduct, add_mulVec, dotProduct_add]
      ring

/-- Combined global quadratic admission soundness: a finite sum of structurally quadratic
factors with symmetric `w`-free precision matrices equals a single global `quadPotential`
for all `w : Fin d → ℝ`, with symmetric combined precision matrix. -/
theorem global_quadratic_admission_sound {ι : Type*} {d : ℕ}
    (s : Finset ι) (c : ι → ℝ) (b : ι → Fin d → ℝ)
    (P : ι → Matrix (Fin d) (Fin d) ℝ)
    (hP_symm : ∀ k ∈ s, (P k)ᵀ = P k) :
    (∑ k ∈ s, P k)ᵀ = ∑ k ∈ s, P k ∧
      ∀ w : Fin d → ℝ,
        ∑ k ∈ s, quadPotential (c k) (b k) (P k) w =
          quadPotential (∑ k ∈ s, c k) (∑ k ∈ s, b k) (∑ k ∈ s, P k) w := by
  refine ⟨?_, fun w => global_quadratic_sum_sound s c b P w⟩
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k hk => hP_symm k hk

/-- Pulling back a quadratic factor along any linear loading map `w ↦ L *ᵥ w` preserves
global quadratic form and symmetry of the precision matrix. -/
theorem quadPotential_linear_pullback {d r : ℕ}
    (c : ℝ) (b : Fin r → ℝ) (P : Matrix (Fin r) (Fin r) ℝ)
    (L : Matrix (Fin r) (Fin d) ℝ)
    (hP : Pᵀ = P) :
    (Lᵀ * P * L)ᵀ = Lᵀ * P * L ∧
      ∀ w : Fin d → ℝ,
        quadPotential c b P (L *ᵥ w) =
          quadPotential c (Lᵀ *ᵥ b) (Lᵀ * P * L) w := by
  refine ⟨?_, ?_⟩
  · simp only [transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  · intro w
    unfold quadPotential
    have hlin : dotProduct (Lᵀ *ᵥ b) w = dotProduct b (L *ᵥ w) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm]
    have hquad : dotProduct w ((Lᵀ * P * L) *ᵥ w) = dotProduct (L *ᵥ w) (P *ᵥ (L *ᵥ w)) := by
      calc dotProduct w ((Lᵀ * P * L) *ᵥ w)
          = dotProduct w (Lᵀ *ᵥ (P *ᵥ (L *ᵥ w))) := by rw [mulVec_mulVec, mulVec_mulVec]
        _ = dotProduct (L *ᵥ w) (P *ᵥ (L *ᵥ w)) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [hlin, hquad]

/-! ## 3. `OutputContract` Separation & Digital-Shift RQMC Unbiasedness -/

/-- Total variation distance `(1 / 2) * ∑ x, |p x - q x|` between finite distributions. -/
def finTV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Joint law of an antithetic pair `(X, σ X)` where `X ~ p`. -/
def antitheticPairLaw {α : Type*} [DecidableEq α]
    (p : α → ℝ) (σ : α → α) (z : α × α) : ℝ :=
  if z.2 = σ z.1 then p z.1 else 0

/-- Joint law of an i.i.d. pair `(X₁, X₂)` where `X₁, X₂ ~ p`. -/
def iidPairLaw {α : Type*} (p : α → ℝ) (z : α × α) : ℝ :=
  p z.1 * p z.2

/-- `antitheticPairLaw p σ` is a valid probability mass function whenever `p` is. -/
theorem antitheticPairLaw_valid {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (σ : α → α)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1) :
    (∀ z, 0 ≤ antitheticPairLaw p σ z) ∧ ∑ z : α × α, antitheticPairLaw p σ z = 1 := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold antitheticPairLaw
    split_ifs <;> [exact hp_nn z.1; exact le_rfl]
  · rw [Fintype.sum_prod_type]
    simp only [antitheticPairLaw, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp_sum]

/-- `iidPairLaw p` is a valid probability mass function whenever `p` is. -/
theorem iidPairLaw_valid {α : Type*} [Fintype α]
    (p : α → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1) :
    (∀ z, 0 ≤ iidPairLaw p z) ∧ ∑ z : α × α, iidPairLaw p z = 1 := by
  refine ⟨fun z => mul_nonneg (hp_nn z.1) (hp_nn z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [iidPairLaw, ← Finset.mul_sum, hp_sum, mul_one]

/-- Under an antithetic pair `(X, σ X)` satisfying `val x + val (σ x) = 2 * μ`,
the pair sum equals `2 * μ` with probability `1`. -/
theorem antithetic_pair_sum_prob_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (σ : α → α) (val : α → ℝ) (μ : ℝ)
    (hp_sum : ∑ x : α, p x = 1)
    (hsym : ∀ x, val x + val (σ x) = 2 * μ) :
    ∑ z : α × α, (if val z.1 + val z.2 = 2 * μ then antitheticPairLaw p σ z else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : α,
      ∑ y : α, (if val x + val y = 2 * μ then antitheticPairLaw p σ (x, y) else 0) = p x := by
    intro x
    rw [Finset.sum_eq_single (σ x)]
    · simp [antitheticPairLaw, hsym x]
    · intro y _ hy
      simp [antitheticPairLaw, hy]
    · intro h
      exact absurd (Finset.mem_univ (σ x)) h
  simp_rw [hrow, hp_sum]

/-- Under an i.i.d. pair from a nondegenerate law containing a pair `(x₀, y₀)` with
positive mass and `val x₀ + val y₀ ≠ 2 * μ`, the probability that `X₁ + X₂ = 2 * μ`
is strictly less than `1`. -/
theorem iid_pair_sum_prob_lt_one {α : Type*} [Fintype α]
    (p : α → ℝ) (val : α → ℝ) (μ : ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1)
    (x₀ y₀ : α) (hx₀ : 0 < p x₀) (hy₀ : 0 < p y₀)
    (hne : val x₀ + val y₀ ≠ 2 * μ) :
    ∑ z : α × α, (if val z.1 + val z.2 = 2 * μ then iidPairLaw p z else 0) < 1 := by
  have htot : ∑ z : α × α, iidPairLaw p z = 1 := (iidPairLaw_valid p hp_nn hp_sum).2
  rw [← htot]
  apply Finset.sum_lt_sum
  · intro z _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp_nn z.1) (hp_nn z.2)
  · refine ⟨(x₀, y₀), Finset.mem_univ _, ?_⟩
    simp [hne, iidPairLaw, mul_pos hx₀ hy₀]

/-- For any two finite probability laws `P, Q` and any event `E`,
`|P(E) - Q(E)| ≤ finTV P Q`. -/
theorem finTV_event_lower_bound {β : Type*} [Fintype β]
    (P Q : β → ℝ) (E : β → Prop) [DecidablePred E]
    (hP_sum : ∑ z : β, P z = 1) (hQ_sum : ∑ z : β, Q z = 1) :
    |(∑ z : β, if E z then P z else 0) - (∑ z : β, if E z then Q z else 0)| ≤ finTV P Q := by
  classical
  unfold finTV
  set sE : Finset β := Finset.univ.filter E
  set sEc : Finset β := sEᶜ
  have hdiff_E : (∑ z : β, if E z then P z else 0) - (∑ z : β, if E z then Q z else 0) =
      ∑ z ∈ sE, (P z - Q z) := by
    rw [Finset.sum_sub_distrib]
    simp [sE, Finset.sum_filter]
  have hsum_zero : ∑ z ∈ sE, (P z - Q z) + ∑ z ∈ sEc, (P z - Q z) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hP_sum, hQ_sum, sub_self]
  have hdiff_Ec : ∑ z ∈ sEc, (P z - Q z) = -∑ z ∈ sE, (P z - Q z) := by linarith
  have h1 : |∑ z ∈ sE, (P z - Q z)| ≤ ∑ z ∈ sE, |P z - Q z| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ z ∈ sE, (P z - Q z)| ≤ ∑ z ∈ sEc, |P z - Q z| := by
    rw [← abs_neg, ← hdiff_Ec]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsplit : ∑ z ∈ sE, |P z - Q z| + ∑ z ∈ sEc, |P z - Q z| = ∑ z : β, |P z - Q z| :=
    Finset.sum_add_sum_compl sE (fun z => |P z - Q z|)
  rw [hdiff_E]
  linarith

/-- Constructive `OutputContract` separation witness on uniform `{−1, +1}` (`Fin 2`):
the antithetic pair law concentrates on `X₁ + X₂ = 0` with probability `1`, the i.i.d.
pair law hits `X₁ + X₂ = 0` with probability `1 / 2 < 1`, and their total variation
distance equals `1 / 2 > 0`. -/
theorem antithetic_vs_iid_separation_witness :
    let p : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
    let σ : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
    let val : Fin 2 → ℝ := fun i => if i = 0 then -1 else 1
    let P_anti := antitheticPairLaw p σ
    let P_iid := iidPairLaw p
    (∑ z : Fin 2 × Fin 2, if val z.1 + val z.2 = 0 then P_anti z else 0) = 1 ∧
    (∑ z : Fin 2 × Fin 2, if val z.1 + val z.2 = 0 then P_iid z else 0) = 1 / 2 ∧
    finTV P_anti P_iid = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ finTV P_anti P_iid ∧
    0 < finTV P_anti P_iid := by
  dsimp only
  have h1 : (∑ z : Fin 2 × Fin 2,
      if (if z.1 = 0 then (-1 : ℝ) else 1) + (if z.2 = 0 then (-1 : ℝ) else 1) = 0
      then antitheticPairLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i : Fin 2 => if i = 0 then 1 else 0) z
      else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, antitheticPairLaw]
    norm_num
  have h2 : (∑ z : Fin 2 × Fin 2,
      if (if z.1 = 0 then (-1 : ℝ) else 1) + (if z.2 = 0 then (-1 : ℝ) else 1) = 0
      then iidPairLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) z
      else 0) = 1 / 2 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, iidPairLaw]
    norm_num
  have htv : finTV
      (antitheticPairLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i : Fin 2 => if i = 0 then 1 else 0))
      (iidPairLaw (fun _ : Fin 2 => (1 / 2 : ℝ))) = 1 / 2 := by
    unfold finTV
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, antitheticPairLaw, iidPairLaw]
    norm_num
  exact ⟨h1, h2, htv, by linarith, by linarith⟩

/-- Equivalence between `BitVec k` and `Fin (2 ^ k)`. -/
def bitVecEquivFin (k : ℕ) : BitVec k ≃ Fin (2 ^ k) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

instance instFintypeBitVec (k : ℕ) : Fintype (BitVec k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) (bitVecEquivFin k).symm

/-- Digital shift (bitwise XOR) on `BitVec k`. -/
def digitalShift {k : ℕ} (s x : BitVec k) : BitVec k :=
  x ^^^ s

/-- Digital-shift RQMC sample mean over an arbitrary point set `pts : Fin N → BitVec k`. -/
def rqmcEstimator {k N : ℕ} (f : BitVec k → ℝ) (pts : Fin N → BitVec k) (s : BitVec k) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, f (digitalShift s (pts i))

/-- Every digital shift `x ↦ x ^^^ s` is an involution on `BitVec k`. -/
theorem digitalShift_involutive {k : ℕ} (s : BitVec k) :
    Function.Involutive (digitalShift s) := by
  intro x
  unfold digitalShift
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Every digital shift `x ↦ x ^^^ s` is a bijection on `BitVec k`. -/
theorem digitalShift_bijective {k : ℕ} (s : BitVec k) :
    Function.Bijective (digitalShift s) :=
  (digitalShift_involutive s).bijective

/-- Exact marginal uniformity under a uniform random digital shift `s : BitVec k`:
for any fixed net point `x` and any function `g : BitVec k → ℝ`, the shift-average
of `g (x ^^^ s)` equals the uniform average of `g` over `BitVec k`. -/
theorem digitalShift_uniform_marginal {k : ℕ}
    (x : BitVec k) (g : BitVec k → ℝ) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, g (digitalShift s x) =
      (1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, g y := by
  congr 1
  have hinv : Function.Involutive (fun s : BitVec k => digitalShift s x) := by
    intro s
    dsimp only [digitalShift]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  exact Finset.sum_equiv hinv.toPerm (fun _ => by simp) (fun _ _ => rfl)

/-- For every fixed net point `x` and every target point `y₀ : BitVec k`,
`P_s(x ^^^ s = y₀) = 1 / 2 ^ k`. -/
theorem digitalShift_marginal_prob {k : ℕ} (x y₀ : BitVec k) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, (if digitalShift s x = y₀ then (1 : ℝ) else 0) =
      1 / (2 ^ k : ℝ) := by
  rw [digitalShift_uniform_marginal x (fun y => if y = y₀ then (1 : ℝ) else 0)]
  simp

/-- Exact unbiasedness of digital-shift RQMC on the finite `BitVec k` dyadic grid for ANY
point set `pts : Fin N → BitVec k` (`N > 0`) and ANY function `f : BitVec k → ℝ`, requiring
NO independence assumption between net points. (Models the continuous proposal stream as a
finite `2^k`-point XOR grid; does not formalize continuous Lebesgue unbiasedness or IEEE-754
rounding.) -/
theorem digitalShift_rqmc_unbiased {k N : ℕ} (hN : 0 < N)
    (f : BitVec k → ℝ) (pts : Fin N → BitVec k) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, rqmcEstimator f pts s =
      (1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, f y := by
  unfold rqmcEstimator
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    (1 / (2 ^ k : ℝ)) * ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : BitVec k, f (digitalShift s (pts i)))
        = (1 / (N : ℝ)) * ((1 / (2 ^ k : ℝ)) *
            ∑ i : Fin N, ∑ s : BitVec k, f (digitalShift s (pts i))) := by ring
    _ = (1 / (N : ℝ)) * ∑ i : Fin N,
          ((1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, f (digitalShift s (pts i))) := by
            rw [Finset.mul_sum]
    _ = (1 / (N : ℝ)) * ∑ _i : Fin N, ((1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, f y) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => digitalShift_uniform_marginal (pts i) f
    _ = (1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, f y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_ne]

end Cascade.Transforms.StructuralPassAndContractV06

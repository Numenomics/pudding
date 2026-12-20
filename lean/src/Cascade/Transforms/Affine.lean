import Cascade.Specs.PilotSpec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# `T_aff`: dense SPD and DPLR whitening

Proofs of the `T_aff` targets of `Cascade.Spec`.

The DPLR proofs all go through the "core" matrix `β • 1 + V * E` with
`E = diagonal δ * Vᵀ`, so that `S = diagonal D * core` and `gram = β • 1 + E * V`.
Two general identities about `β • 1 + V * E` do the work:

* `det_smul_one_add_mul` (Sylvester / Weinstein–Aronszajn, rescaled);
* `smul_one_add_mul_mul_woodbury` (Woodbury push-through).
-/

noncomputable section

open Matrix

namespace Cascade.Affine

open Cascade

/-! ## General scalar helpers -/

/-- `log (√x)⁻¹ = -(1/2) log x` for `x ≥ 0`. -/
lemma log_inv_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (Real.sqrt x)⁻¹ = -(1 / 2 * Real.log x) := by
  rw [Real.log_inv, Real.log_sqrt hx]; ring

lemma inv_sqrt_pos {x : ℝ} (hx : 0 < x) : 0 < (Real.sqrt x)⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr hx)

/-- `log |∏ i, f i| = Σ log (f i)` for positive factors. -/
lemma log_abs_prod_of_pos {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    Real.log |∏ i, f i| = ∑ i, Real.log (f i) := by
  rw [abs_of_pos (Finset.prod_pos fun i _ => hf i)]
  exact Real.log_prod fun i _ => (hf i).ne'

/-! ## General matrix helpers -/

section General

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Conjugating diagonals by an orthogonal matrix turns products into products. -/
lemma conj_diagonal_mul_conj_diagonal {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (a b : n → ℝ) :
    (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal (fun i => a i * b i) * Uᵀ := by
  calc (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
        = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => a i * b i) * Uᵀ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

/-- Rescaled Weinstein–Aronszajn identity:
`det (β1 + VE) · β^|n| = β^|m| · det (β1 + EV)`. -/
lemma det_smul_one_add_mul {β : ℝ} (hβ : β ≠ 0) (V : Matrix m n ℝ) (E : Matrix n m ℝ) :
    (β • (1 : Matrix m m ℝ) + V * E).det * β ^ Fintype.card n =
      β ^ Fintype.card m * (β • (1 : Matrix n n ℝ) + E * V).det := by
  have h1 : β • (1 : Matrix m m ℝ) + V * E = β • (1 + (β⁻¹ • V) * E) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  have h2 : β • (1 : Matrix n n ℝ) + E * V = β • (1 + E * (β⁻¹ • V)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  rw [h1, h2, det_smul, det_smul, det_one_add_mul_comm]
  ring

/-- Woodbury push-through: with `M = β1 + EV` invertible,
`(β1 + VE)(1 - V M⁻¹ E) = β1`. -/
lemma smul_one_add_mul_mul_woodbury {β : ℝ} (V : Matrix m n ℝ) (E : Matrix n m ℝ)
    (hM : (β • (1 : Matrix n n ℝ) + E * V).det ≠ 0) :
    (β • (1 : Matrix m m ℝ) + V * E) * (1 - V * (β • (1 : Matrix n n ℝ) + E * V)⁻¹ * E) =
      β • 1 := by
  set M := β • (1 : Matrix n n ℝ) + E * V with hMdef
  have hAV : (β • (1 : Matrix m m ℝ) + V * E) * V = V * M := by
    simp only [hMdef, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  calc (β • (1 : Matrix m m ℝ) + V * E) * (1 - V * M⁻¹ * E)
        = (β • (1 : Matrix m m ℝ) + V * E) - (β • (1 : Matrix m m ℝ) + V * E) * V * M⁻¹ * E := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (β • (1 : Matrix m m ℝ) + V * E) - V * (M * M⁻¹) * E := by
          rw [hAV]; simp only [Matrix.mul_assoc]
    _ = β • 1 := by rw [hMM, Matrix.mul_one]; abel

/-- `diagonal D * diagonal D⁻¹ = 1` when `D` has no zero entry. -/
lemma diagonal_mul_diagonal_inv {D : m → ℝ} (hD : ∀ i, D i ≠ 0) :
    diagonal D * diagonal (fun i => (D i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (hD i)

/-- Product of two "identity + low rank diagonal" matrices for orthonormal `V`. -/
lemma lowRank_mul_lowRank {V : Matrix m n ℝ} (hV : Vᵀ * V = 1) (β c : ℝ) (a b : n → ℝ) :
    (β • (1 : Matrix m m ℝ) + V * diagonal a * Vᵀ) * (c • 1 + V * diagonal b * Vᵀ) =
      (β * c) • 1 + V * diagonal (fun j => β * b j + c * a j + a j * b j) * Vᵀ := by
  have hdiag : diagonal (fun j => β * b j + c * a j + a j * b j) =
      β • diagonal b + c • diagonal a + diagonal a * diagonal b := by
    rw [diagonal_mul_diagonal, ← diagonal_smul, ← diagonal_smul, ← diagonal_add, ← diagonal_add]
    rfl
  have hmid : V * diagonal a * Vᵀ * (V * diagonal b * Vᵀ) =
      V * (diagonal a * diagonal b) * Vᵀ := by
    calc V * diagonal a * Vᵀ * (V * diagonal b * Vᵀ)
          = V * diagonal a * (Vᵀ * V) * diagonal b * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hdiag, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hmid]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, Matrix.mul_assoc]
  rw [mul_comm c β]
  abel

end General

/-! ## Dense whitening -/

theorem dense_whitening : Cascade.Spec.dense_whitening := by
  intro d U lam hU hlam
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hapos : ∀ k, 0 < (Real.sqrt (lam k))⁻¹ := fun k => inv_sqrt_pos (hlam k)
  have hsq : ∀ k, 0 < Real.sqrt (lam k) := fun k => Real.sqrt_pos.mpr (hlam k)
  have hSSinv : denseS U lam * denseSInv U lam = 1 := by
    rw [denseS, denseSInv, conj_diagonal_mul_conj_diagonal hU]
    have : (fun k => (Real.sqrt (lam k))⁻¹ * Real.sqrt (lam k)) = fun _ => (1 : ℝ) := by
      funext k; exact inv_mul_cancel₀ (hsq k).ne'
    rw [this, diagonal_one, Matrix.mul_one, hUU]
  refine ⟨?_, ?_, hSSinv, mul_eq_one_comm.mp hSSinv, ?_⟩
  · simp [denseS, Matrix.transpose_mul, Matrix.mul_assoc]
  · have hD : (diagonal fun k => (Real.sqrt (lam k))⁻¹).PosDef :=
      Matrix.posDef_diagonal_iff.mpr hapos
    have := hD.mul_mul_conjTranspose_same (B := U)
      (vecMul_injective_of_isUnit (IsUnit.of_mul_eq_one_right Uᵀ hU))
    simpa [denseS, conjTranspose_eq_transpose_of_trivial] using this
  · have hdetU : U.det * U.det = 1 := by
      have := congrArg Matrix.det hU
      rwa [det_mul, det_transpose, det_one] at this
    have hdet : (denseS U lam).det = ∏ k, (Real.sqrt (lam k))⁻¹ := by
      rw [denseS, det_mul, det_mul, det_transpose, det_diagonal]
      linear_combination (∏ k, (Real.sqrt (lam k))⁻¹) * hdetU
    rw [hdet, log_abs_prod_of_pos hapos, denseLogDet]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [log_inv_sqrt (hlam k).le]; norm_num

/-! ## DPLR -/

namespace DplrAux

variable {d k : ℕ} (P : Cascade.Dplr d k)

/-- The low-rank factor `E = diagonal δ * Vᵀ`. -/
def E : Matrix (Fin k) (Fin d) ℝ := diagonal P.delta * P.Vᵀ

lemma S_eq :
    P.S = diagonal P.dInvSqrt * (P.beta • (1 : Matrix (Fin d) (Fin d) ℝ) + P.V * DplrAux.E P) := by
  rw [Cascade.Dplr.S, E, Matrix.mul_assoc P.V]

lemma gram_eq : P.gram = P.beta • (1 : Matrix (Fin k) (Fin k) ℝ) + (DplrAux.E P) * P.V := by
  rw [Cascade.Dplr.gram, E, Matrix.mul_assoc]

lemma beta_pos (hP : P.Pos) : 0 < P.beta := inv_sqrt_pos hP.bulk_pos

lemma prod_dInvSqrt_pos (hP : P.Pos) : 0 < ∏ i, P.dInvSqrt i :=
  Finset.prod_pos fun i _ => hP.dInvSqrt_pos i

/-- Matrix determinant lemma for the DPLR operator. -/
lemma det_S_mul (hP : P.Pos) :
    P.S.det * P.beta ^ k = (∏ i, P.dInvSqrt i) * P.beta ^ d * P.gram.det := by
  have h := det_smul_one_add_mul (beta_pos P hP).ne' P.V (DplrAux.E P)
  simp only [Fintype.card_fin] at h
  rw [S_eq P, gram_eq P, det_mul, det_diagonal, mul_assoc, h, mul_assoc]

lemma log_abs_det_S (hP : P.Pos) (hg : P.gram.det ≠ 0) :
    Real.log |P.S.det| = P.logDetStored := by
  have hβ := beta_pos P hP
  have hpD := prod_dInvSqrt_pos P hP
  have hdet : P.S.det = (∏ i, P.dInvSqrt i) * P.beta ^ d * P.gram.det / P.beta ^ k := by
    rw [← DplrAux.det_S_mul P hP, mul_div_cancel_right₀ _ (pow_pos hβ k).ne']
  rw [hdet, abs_div, abs_mul, abs_mul, abs_of_pos hpD, abs_of_pos (pow_pos hβ d),
    abs_of_pos (pow_pos hβ k), Real.log_div, Real.log_mul, Real.log_mul, Real.log_pow,
    Real.log_pow, Real.log_prod fun i _ => (hP.dInvSqrt_pos i).ne', Cascade.Dplr.logDetStored]
  · ring
  all_goals first
    | exact hpD.ne' | exact (pow_pos hβ _).ne' | exact abs_ne_zero.mpr hg
    | exact (mul_pos hpD (pow_pos hβ _)).ne'
    | exact mul_ne_zero (mul_pos hpD (pow_pos hβ _)).ne' (abs_ne_zero.mpr hg)

end DplrAux

theorem dplr_forward_eq : Cascade.Spec.dplr_forward_eq := by
  intro d k P shift w
  ext i
  rw [affApply, Cascade.Dplr.S, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal, add_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Cascade.Dplr.forwardRust]
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, diagonal_apply,
    transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dplr_inverseRust_eq : Cascade.Spec.dplr_inverseRust_eq := by
  intro d k P shift u
  ext i
  rw [Cascade.Dplr.SInvRust, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, Cascade.Dplr.inverseRust]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, diagonal_apply,
    transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Pi.sub_apply, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dplr_det_lemma : Cascade.Spec.dplr_det_lemma := fun _ _ P hP =>
  ⟨DplrAux.det_S_mul P hP, DplrAux.log_abs_det_S P hP⟩

theorem dplr_woodbury : Cascade.Spec.dplr_woodbury := by
  intro d k P hP
  have hβ := DplrAux.beta_pos P hP
  have hpD := DplrAux.prod_dInvSqrt_pos P hP
  have hdet := DplrAux.det_S_mul P hP
  refine ⟨⟨fun hS hg => ?_, fun hg hS => ?_⟩, fun hg => ?_⟩
  · rw [hg, mul_zero] at hdet
    exact hS ((mul_eq_zero.mp hdet).resolve_right (pow_pos hβ k).ne')
  · rw [hS, zero_mul] at hdet
    exact hg ((mul_eq_zero.mp hdet.symm).resolve_left (mul_pos hpD (pow_pos hβ d)).ne')
  · have hW := smul_one_add_mul_mul_woodbury (β := P.beta) P.V (DplrAux.E P)
      (by rwa [← DplrAux.gram_eq P])
    rw [← DplrAux.gram_eq P] at hW
    have hSW : P.S * P.SInvWoodbury = 1 := by
      rw [DplrAux.S_eq P, Cascade.Dplr.SInvWoodbury]
      have : P.V * P.gram⁻¹ * diagonal P.delta * P.Vᵀ = P.V * P.gram⁻¹ * (DplrAux.E P) := by
        rw [DplrAux.E]; simp only [Matrix.mul_assoc]
      rw [this]
      calc diagonal P.dInvSqrt * (P.beta • 1 + P.V * (DplrAux.E P)) *
            (P.beta⁻¹ • (1 - P.V * P.gram⁻¹ * (DplrAux.E P)) * diagonal fun i => (P.dInvSqrt i)⁻¹)
          = P.beta⁻¹ • (diagonal P.dInvSqrt * ((P.beta • 1 + P.V * (DplrAux.E P)) *
              (1 - P.V * P.gram⁻¹ * (DplrAux.E P))) * diagonal fun i => (P.dInvSqrt i)⁻¹) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = 1 := by
            rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
              inv_mul_cancel₀ hβ.ne', one_smul,
              diagonal_mul_diagonal_inv fun i => (hP.dInvSqrt_pos i).ne']
    exact ⟨hSW, mul_eq_one_comm.mp hSW⟩

theorem dplr_orthonormal : Cascade.Spec.dplr_orthonormal := by
  intro d k P hP hV
  have hβ := DplrAux.beta_pos P hP
  have hb : 0 < Real.sqrt P.bulk := Real.sqrt_pos.mpr hP.bulk_pos
  have hl : ∀ j, 0 < Real.sqrt (P.ritzVals j) := fun j => Real.sqrt_pos.mpr (hP.ritz_pos j)
  -- `gram` is the positive diagonal `λ^{-1/2}`.
  have hgram : P.gram = diagonal fun j => (Real.sqrt (P.ritzVals j))⁻¹ := by
    rw [Cascade.Dplr.gram, hV, Matrix.mul_one, ← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1; funext j; simp [Cascade.Dplr.delta]
  have hgpos : 0 < P.gram.det := by
    rw [hgram, det_diagonal]; exact Finset.prod_pos fun j _ => inv_sqrt_pos (hP.ritz_pos j)
  -- the Rust inverse
  have hcore : (P.beta • (1 : Matrix (Fin d) (Fin d) ℝ) + P.V * diagonal P.delta * P.Vᵀ) *
      (Real.sqrt P.bulk • 1 +
        P.V * diagonal (fun j => Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) * P.Vᵀ) = 1 := by
    rw [lowRank_mul_lowRank hV]
    have h1 : P.beta * Real.sqrt P.bulk = 1 := inv_mul_cancel₀ hb.ne'
    have h0 : (fun j => P.beta * (Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) +
        Real.sqrt P.bulk * P.delta j +
        P.delta j * (Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk)) = 0 := by
      funext j
      have hlj := (hl j).ne'
      have hbj := hb.ne'
      simp only [Cascade.Dplr.delta, Cascade.Dplr.beta, Pi.zero_apply]
      field_simp
      ring
    rw [h1, h0, one_smul, show (diagonal (0 : Fin k → ℝ)) = 0 from diagonal_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hSR : P.S * P.SInvRust = 1 := by
    rw [Cascade.Dplr.S, Cascade.Dplr.SInvRust]
    calc diagonal P.dInvSqrt * (P.beta • 1 + P.V * diagonal P.delta * P.Vᵀ) *
          ((Real.sqrt P.bulk • 1 +
            P.V * diagonal (fun j => Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) * P.Vᵀ) *
            diagonal fun i => (P.dInvSqrt i)⁻¹)
        = diagonal P.dInvSqrt * ((P.beta • 1 + P.V * diagonal P.delta * P.Vᵀ) *
          (Real.sqrt P.bulk • 1 +
            P.V * diagonal (fun j => Real.sqrt (P.ritzVals j) - Real.sqrt P.bulk) * P.Vᵀ)) *
            diagonal (fun i => (P.dInvSqrt i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hcore, Matrix.mul_one, diagonal_mul_diagonal_inv fun i => (hP.dInvSqrt_pos i).ne']
  refine ⟨hSR, mul_eq_one_comm.mp hSR, hgpos, ?_⟩
  rw [DplrAux.log_abs_det_S P hP hgpos.ne', Cascade.Dplr.logDetStored, hgram, det_diagonal,
    log_abs_prod_of_pos fun j => inv_sqrt_pos (hP.ritz_pos j), Cascade.Dplr.beta,
    log_inv_sqrt hP.bulk_pos.le]
  simp only [log_inv_sqrt (hP.ritz_pos _).le, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Witness `d = k = 1`, `D = 1`, `b = 1`, `λ = 4`, `V = 2`: `β = 1`, `Δ = -1/2`, `S = -1`,
`gram = -1`, `SInvRust = 5`, so `SInvRust * S = -5 ≠ 1`. -/
theorem dplr_rust_inverse_needs_orthonormal :
    Cascade.Spec.dplr_rust_inverse_needs_orthonormal := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨fun _ => 1, 1, fun _ => 4, Matrix.of fun _ _ => 2⟩,
    ⟨fun _ => one_pos, one_pos, fun _ => by norm_num⟩, ?_, ?_⟩
  · simp [Cascade.Dplr.gram, Cascade.Dplr.delta, Cascade.Dplr.beta, h4, Matrix.mul_apply,
      Function.swap]
    norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Cascade.Dplr.SInvRust, Cascade.Dplr.S, Cascade.Dplr.delta, Cascade.Dplr.beta, h4,
      Matrix.mul_apply, diagonal_apply, Function.swap] at this
    norm_num at this

end Cascade.Affine


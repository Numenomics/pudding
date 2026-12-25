import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cascade.Transforms.CascadeV070

/-!
# Cholesky Congruence Identity for the SPD Fisher Geometric Mean

For symmetric positive definite position covariance `C_q = L_q L_qᵀ` (with `L_q` invertible)
and symmetric positive definite gradient covariance `C_g`, the symmetric matrix geometric mean
`C_q # C_g⁻¹ = C_q^{1/2} (C_q^{1/2} C_g C_q^{1/2})^{-1/2} C_q^{1/2}` is the unique SPD
solution `M` to the algebraic Riccati equation `M C_g M = C_q`.

Replacing the symmetric square root `C_q^{1/2}` (one full eigendecomposition + GEMM) with
any invertible factor `L_q` satisfying `L_q L_qᵀ = C_q` (such as the lower Cholesky factor)
forms the SPD congruence `S = L_qᵀ C_g L_q` and sets `M = L_q S^{-1/2} L_qᵀ`.

This module proves:
1. `congruence_posDef`, `congruence_transpose_posDef`: invertible congruence preserves SPD.
2. `cholesky_congruence_riccati`: `M = L_q R⁻¹ L_qᵀ` (with `R > 0`, `R² = L_qᵀ C_g L_q`) is SPD
   and satisfies `M C_g M = C_q`.
3. `cholesky_congruence_factorized`: from the spectral decomposition `S = U diag(λ) Uᵀ` with
   `λ_i > 0`, the single-factor product `B = L_q U diag(λ^{-1/4})` satisfies `B Bᵀ = L_q R⁻¹ L_qᵀ`.
4. `posDef_sqrt_unique`: SPD square roots are unique (`A > 0, B > 0, A² = B² → A = B`).
5. `riccati_posDef_unique`: the SPD Riccati equation `M C_g M = C_q` has at most one SPD solution.
6. `cholesky_congruence_eq_symmetric_geom_mean`: the Cholesky congruence formula `L_q R⁻¹ L_qᵀ`
   is identically equal to the symmetric-square-root formula `C_q^{1/2} (C_q^{1/2} C_g C_q^{1/2})^{-1/2} C_q^{1/2}`.
7. `cholesky_congruence_det_sq`: `(det M)² * det C_g = det C_q`.
-/

noncomputable section

namespace Cascade.Transforms.FisherCongruence

open Matrix

/-- Invertible congruence `Lᵀ A L` preserves symmetric positive definiteness. -/
theorem congruence_posDef {d : ℕ} (A L : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) (hL : IsUnit L.det) :
    (Lᵀ * A * L).PosDef := by
  have hAsymm : Aᵀ = A := hA.isHermitian
  have hSymm : (Lᵀ * A * L).IsHermitian := by
    change (Lᵀ * A * L)ᵀ = Lᵀ * A * L
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm,
      Matrix.mul_assoc]
  have hAdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun x hx => ?_⟩
  set y := L *ᵥ x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have := congr_arg (L⁻¹ *ᵥ ·) h0
    simpa [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL] using this
  have hq : dotProduct x ((Lᵀ * A * L) *ᵥ x) = dotProduct y (A *ᵥ y) := by
    dsimp only [y]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  change 0 < dotProduct x ((Lᵀ * A * L) *ᵥ x)
  rw [hq]
  simpa using hAdot hy

/-- Dual invertible congruence `L A Lᵀ` preserves symmetric positive definiteness. -/
theorem congruence_transpose_posDef {d : ℕ} (A L : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) (hL : IsUnit L.det) :
    (L * A * Lᵀ).PosDef := by
  have hLt : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hL
  simpa [Matrix.transpose_transpose] using congruence_posDef A Lᵀ hA hLt

/-- Cholesky congruence Riccati identity: for invertible `L_q` with `L_q L_qᵀ = C_q` and
SPD `R` with `R² = L_qᵀ C_g L_q`, the matrix `M = L_q R⁻¹ L_qᵀ` is symmetric positive definite
and satisfies `M C_g M = C_q`. -/
theorem cholesky_congruence_riccati {d : ℕ} (C_q C_g L_q R : Matrix (Fin d) (Fin d) ℝ)
    (hLq : IsUnit L_q.det) (hCq : L_q * L_qᵀ = C_q)
    (hR : R.PosDef) (hR_sq : R * R = L_qᵀ * C_g * L_q) :
    let M := L_q * R⁻¹ * L_qᵀ
    M.PosDef ∧ M * C_g * M = C_q := by
  intro M
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hR_inv_pos : R⁻¹.PosDef := by
    have hR_symm : Rᵀ = R := hR.isHermitian
    have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hR_symm]
    have hR_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hR_inv_symm, fun x hx => ?_⟩
    set z := R⁻¹ *ᵥ x
    have hz : z ≠ 0 := by
      intro h0
      apply hx
      have := congr_arg (R *ᵥ ·) h0
      simpa [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR_unit] using this
    have hRz : R *ᵥ z = x := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR_unit, Matrix.one_mulVec]
    change 0 < dotProduct x z
    rw [← hRz, dotProduct_comm]
    simpa using hR_dot hz
  have hM_pos : M.PosDef := congruence_transpose_posDef R⁻¹ L_q hR_inv_pos hLq
  have hRic : M * C_g * M = C_q := by
    calc M * C_g * M
        = L_q * R⁻¹ * (L_qᵀ * C_g * L_q) * R⁻¹ * L_qᵀ := by
          dsimp only [M]; simp only [Matrix.mul_assoc]
      _ = L_q * R⁻¹ * (R * R) * R⁻¹ * L_qᵀ := by rw [← hR_sq]
      _ = L_q * ((R⁻¹ * R) * (R * R⁻¹)) * L_qᵀ := by simp only [Matrix.mul_assoc]
      _ = L_q * L_qᵀ := by
          rw [Matrix.nonsing_inv_mul _ hR_unit, Matrix.mul_nonsing_inv _ hR_unit,
            Matrix.one_mul, Matrix.mul_one]
      _ = C_q := hCq
  exact ⟨hM_pos, hRic⟩

private theorem posDef_diagonal_of_pos {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 < f i) :
    (diagonal f).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], fun x hx => ?_⟩
  change 0 < dotProduct x (diagonal f *ᵥ x)
  have hq : dotProduct x (diagonal f *ᵥ x) = ∑ i, f i * (x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hq]
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Factorized spectral realization of the Cholesky congruence:
if `L_qᵀ C_g L_q = U diag(λ) Uᵀ` with orthogonal `U` and strictly positive `λ`, then
`R = U diag(√λ) Uᵀ` is an SPD square root of `L_qᵀ C_g L_q` and the single-factor product
`B = L_q U diag(λ^{-1/4})` satisfies `B Bᵀ = L_q R⁻¹ L_qᵀ`. -/
theorem cholesky_congruence_factorized {d : ℕ}
    (C_q C_g L_q U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hLq : IsUnit L_q.det) (hCq : L_q * L_qᵀ = C_q)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hlam : ∀ i, 0 < lam i)
    (hS : L_qᵀ * C_g * L_q = U * diagonal lam * Uᵀ) :
    let R := U * diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
    let B := L_q * U * diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹)
    R.PosDef ∧ R * R = L_qᵀ * C_g * L_q ∧ B * Bᵀ = L_q * R⁻¹ * L_qᵀ ∧
      (B * Bᵀ).PosDef ∧ (B * Bᵀ) * C_g * (B * Bᵀ) = C_q := by
  intro R B
  have hU_unit : IsUnit U.det := by
    have hdet : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hU1, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hsqrt_pos : ∀ i, 0 < Real.sqrt (lam i) := fun i => Real.sqrt_pos.mpr (hlam i)
  have hD_pos : (diagonal (fun i => Real.sqrt (lam i))).PosDef :=
    posDef_diagonal_of_pos _ hsqrt_pos
  have hR_pos : R.PosDef := congruence_transpose_posDef _ U hD_pos hU_unit
  have hR_sq : R * R = L_qᵀ * C_g * L_q := by
    have hdsq :
        diagonal (fun i => Real.sqrt (lam i)) * diagonal (fun i => Real.sqrt (lam i)) =
          diagonal lam := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hlam i).le
    calc R * R
        = U * diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
            diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
          dsimp only [R]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (lam i)) *
            diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by rw [hdsq]
      _ = L_qᵀ * C_g * L_q := hS.symm
  have hR_inv : R⁻¹ = U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ := by
    set Rinv := U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ
    have hmul : R * Rinv = 1 := by
      calc R * Rinv
          = U * diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
              diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ := by
            dsimp only [R, Rinv]; simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => Real.sqrt (lam i)) *
              diagonal (fun i => (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun i => Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) = fun _ => (1 : ℝ) := by
              ext i
              exact mul_inv_cancel₀ (hsqrt_pos i).ne'
            rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hU1]
    exact Matrix.inv_eq_right_inv hmul
  have hBBt : B * Bᵀ = L_q * R⁻¹ * L_qᵀ := by
    have hdiag_sq :
        diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹) *
          diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹) =
        diagonal (fun i => (Real.sqrt (lam i))⁻¹) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      rw [← mul_inv, Real.mul_self_sqrt (hsqrt_pos i).le]
    calc B * Bᵀ
        = (L_q * U * diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹)) *
            (diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ * L_qᵀ) := by
          dsimp only [B]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
      _ = L_q * U *
            (diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹) *
              diagonal (fun i => (Real.sqrt (Real.sqrt (lam i)))⁻¹)) *
            Uᵀ * L_qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = L_q * (U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ) * L_qᵀ := by
          rw [hdiag_sq]; simp only [Matrix.mul_assoc]
      _ = L_q * R⁻¹ * L_qᵀ := by rw [← hR_inv]
  have hRic := cholesky_congruence_riccati C_q C_g L_q R hLq hCq hR_pos hR_sq
  refine ⟨hR_pos, hR_sq, hBBt, ?_, ?_⟩
  · rw [hBBt]; exact hRic.1
  · rw [hBBt]; exact hRic.2

/-- Existence of an SPD square root for any real symmetric positive definite matrix,
via the spectral decomposition of symmetric matrices. -/
theorem exists_posDef_sqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosDef ∧ S * S = A := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U.det := by
    have hdet : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hU1, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hspec : A = U * diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have heig_pos : ∀ i, 0 < hH.eigenvalues i := by
    intro i
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_ne : v ≠ 0 := fun h0 =>
      hH.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    have hpos : 0 < dotProduct v (A *ᵥ v) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv_ne
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at hpos
    have hvv : 0 < dotProduct v v := by
      have hex : ∃ k, v k ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨k₀, hk₀⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (v k))
        ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
    exact pos_of_mul_pos_left hpos hvv.le
  let S := U * diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ
  have hS_pos : S.PosDef :=
    congruence_transpose_posDef _ U
      (posDef_diagonal_of_pos _ fun i => Real.sqrt_pos.mpr (heig_pos i)) hU_unit
  have hS_sq : S * S = A := by
    have hdsq :
        diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
          diagonal (fun i => Real.sqrt (hH.eigenvalues i)) =
          diagonal hH.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (heig_pos i).le
    calc S * S
        = U * diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
            diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ := by
          dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
            diagonal (fun i => Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal hH.eigenvalues * Uᵀ := by rw [hdsq]
      _ = A := hspec.symm
  exact ⟨S, hS_pos, hS_sq⟩

/-- Uniqueness of the SPD matrix square root: if `A, B` are SPD and `A² = B²`, then `A = B`. -/
theorem posDef_sqrt_unique {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) (hB : B.PosDef) (hsq : A * A = B * B) :
    A = B := by
  let D := A - B
  have hD_herm : D.IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hD_symm : Dᵀ = D := hD_herm
  have hAD_DB : A * D + D * B = 0 := by
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.sub_mul, hsq]
    abel
  have hAdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  have hBdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  have heig_zero : ∀ i : Fin d, hD_herm.eigenvalues i = 0 := by
    intro i
    let v : Fin d → ℝ := hD_herm.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      have hne := hD_herm.eigenvectorBasis.orthonormal.ne_zero i
      intro h0
      apply hne
      exact WithLp.ofLp_injective 2 h0
    have hDv : D *ᵥ v = hD_herm.eigenvalues i • v :=
      hD_herm.mulVec_eigenvectorBasis i
    have h0 : dotProduct v ((A * D + D * B) *ᵥ v) = 0 := by
      rw [hAD_DB, Matrix.zero_mulVec, dotProduct_zero]
    have hexpand : dotProduct v ((A * D + D * B) *ᵥ v) =
        hD_herm.eigenvalues i * (dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v)) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 : dotProduct v ((A * D) *ᵥ v) =
          hD_herm.eigenvalues i * dotProduct v (A *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct v ((D * B) *ᵥ v) =
          hD_herm.eigenvalues i * dotProduct v (B *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hD_symm, hDv, smul_dotProduct, smul_eq_mul]
      rw [h1, h2]
      ring
    rw [hexpand] at h0
    have hsum_pos : 0 < dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v) := by
      have ha : 0 < dotProduct v (A *ᵥ v) := by simpa using hAdot hv_ne
      have hb : 0 < dotProduct v (B *ᵥ v) := by simpa using hBdot hv_ne
      linarith
    exact (mul_eq_zero.mp h0).resolve_right hsum_pos.ne'
  have hD_zero : D = 0 := by
    have hs := hD_herm.spectral_theorem
    have hdiag : diagonal (RCLike.ofReal ∘ hD_herm.eigenvalues) = (0 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig_zero]
      · simp [hij]
    rw [hdiag, map_zero] at hs
    exact hs
  exact sub_eq_zero.mp hD_zero

/-- Uniqueness of the SPD solution to the Riccati equation `M C_g M = C_q`. -/
theorem riccati_posDef_unique {d : ℕ} (C_q C_g M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (hCg : C_g.PosDef) (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    (h₁ : M₁ * C_g * M₁ = C_q) (h₂ : M₂ * C_g * M₂ = C_q) :
    M₁ = M₂ := by
  obtain ⟨G, hG, hG_sq⟩ := exists_posDef_sqrt C_g hCg
  have hG_symm : Gᵀ = G := hG.isHermitian
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hA₁ : (G * M₁ * G).PosDef := by
    simpa [hG_symm] using congruence_posDef M₁ G hM₁ hG_unit
  have hA₂ : (G * M₂ * G).PosDef := by
    simpa [hG_symm] using congruence_posDef M₂ G hM₂ hG_unit
  have hsq : (G * M₁ * G) * (G * M₁ * G) = (G * M₂ * G) * (G * M₂ * G) := by
    calc (G * M₁ * G) * (G * M₁ * G)
        = G * M₁ * (G * G) * M₁ * G := by simp only [Matrix.mul_assoc]
      _ = G * (M₁ * C_g * M₁) * G := by rw [hG_sq]; simp only [Matrix.mul_assoc]
      _ = G * C_q * G := by rw [h₁]
      _ = G * (M₂ * C_g * M₂) * G := by rw [h₂]
      _ = G * M₂ * (G * G) * M₂ * G := by rw [← hG_sq]; simp only [Matrix.mul_assoc]
      _ = (G * M₂ * G) * (G * M₂ * G) := by simp only [Matrix.mul_assoc]
  have hGM : G * M₁ * G = G * M₂ * G := posDef_sqrt_unique _ _ hA₁ hA₂ hsq
  calc M₁
      = (G⁻¹ * G) * M₁ * (G * G⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hG_unit, Matrix.mul_nonsing_inv _ hG_unit,
          Matrix.one_mul, Matrix.mul_one]
    _ = G⁻¹ * (G * M₁ * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
    _ = G⁻¹ * (G * M₂ * G) * G⁻¹ := by rw [hGM]
    _ = (G⁻¹ * G) * M₂ * (G * G⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M₂ := by
        rw [Matrix.nonsing_inv_mul _ hG_unit, Matrix.mul_nonsing_inv _ hG_unit,
          Matrix.one_mul, Matrix.mul_one]

/-- Exact equivalence between the Cholesky congruence formula `L_q R⁻¹ L_qᵀ` and the
symmetric-square-root geometric mean `SC SM⁻¹ SC` (`C_q^{1/2} (C_q^{1/2} C_g C_q^{1/2})^{-1/2} C_q^{1/2}`). -/
theorem cholesky_congruence_eq_symmetric_geom_mean {d : ℕ}
    (C_q C_g L_q R SC SM : Matrix (Fin d) (Fin d) ℝ)
    (hCg : C_g.PosDef)
    (hLq : IsUnit L_q.det) (hCq_chol : L_q * L_qᵀ = C_q)
    (hR : R.PosDef) (hR_sq : R * R = L_qᵀ * C_g * L_q)
    (hSC : SC.PosDef) (hSM : SM.PosDef)
    (hSC_sq : SC * SC = C_q) (hSM_sq : SM * SM = SC * C_g * SC) :
    L_q * R⁻¹ * L_qᵀ = SC * SM⁻¹ * SC := by
  have h1 := cholesky_congruence_riccati C_q C_g L_q R hLq hCq_chol hR hR_sq
  have h2 := Cascade.Transforms.CascadeV070.subspaceGeometricMean_riccati C_q C_g SC SM
    hSC hSM hSC_sq hSM_sq
  exact riccati_posDef_unique C_q C_g (L_q * R⁻¹ * L_qᵀ) (SC * SM⁻¹ * SC)
    hCg h1.1 h2.1 h1.2 h2.2

/-- Exact determinant geometric-mean identity: `(det M)² * det C_g = det C_q`. -/
theorem cholesky_congruence_det_sq {d : ℕ} (C_q C_g L_q R : Matrix (Fin d) (Fin d) ℝ)
    (hLq : IsUnit L_q.det) (hCq : L_q * L_qᵀ = C_q)
    (hR : R.PosDef) (hR_sq : R * R = L_qᵀ * C_g * L_q) :
    let M := L_q * R⁻¹ * L_qᵀ
    M.det ^ 2 * C_g.det = C_q.det := by
  intro M
  have hRic := (cholesky_congruence_riccati C_q C_g L_q R hLq hCq hR hR_sq).2
  have hdet := congr_arg Matrix.det hRic
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  nlinarith

end Cascade.Transforms.FisherCongruence

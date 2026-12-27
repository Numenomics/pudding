import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Win #20 (`10WH`): Formal Algebraic Identities for BLAS-3 Kernels in `numenomics-algo`

Proves the five exact matrix-algebra identities backing the `Par::Seq` BLAS-3 rewrites across
`genbayes.rs`, `polished_inla.rs`, `compiler_reparam.rs`, `fep_graph.rs`, and `cascade_opt.rs`:

1. **GenBayes cyclic trace, weighted Gram, and MBAR identities**:
   - Cyclic trace elimination of dual matrix inversions:
     `tr(Σ⁻¹ H⁻¹ (w² J) H⁻¹) = w² · tr(Xᵀ J X) = w² · ⟨X, J X⟩_F` where `Σ = L_p L_pᵀ`,
     `H = L_h L_hᵀ`, `B = L_p⁻¹`, `X = H⁻¹ Bᵀ`.
   - Weighted Gram sum `∑_m w_m d_m d_mᵀ = X_wᵀ X_w` for `w_m ≥ 0`, `(X_w)_{m,j} = √w_m d_{m,j}`.
   - Single-pass MBAR fixed-point update `f_new[k] = f_cur[k] + ln N_k - ln(∑_n W_{n,k})` and
     symmetry/entry formula for the reduced Fisher Hessian `H = (1/N)(diag(Wᵀ 1) - Wᵀ W)`.
2. **Polished INLA Cholesky Schur complement & batched TRSM**:
   - `P_xx = L Lᵀ ∧ Y = L⁻¹ P_xh → P_hh - P_xhᵀ P_xx⁻¹ P_xh = P_hh - Yᵀ Y`,
     `P_xx⁻¹ P_xh = L⁻ᵀ Y`, symmetry of `P_hh - Yᵀ Y`, and PSDness `vᵀ (Yᵀ Y) v = ‖Y v‖₂² ≥ 0`.
   - Columnwise TRSM batching invariance: `(L⁻ᵀ Z)_{:,b} = L⁻ᵀ z_b`.
3. **FlatteningBijection spectral reconstruction**:
   - `(U · diag(α)) · Uᵀ = ∑_k α_k u_k u_kᵀ` and symmetry `((U · diag(α)) · Uᵀ)ᵀ = (U · diag(α)) · Uᵀ`.
4. **FEP Graph `ConditionalStudentT` block regression & residual Gram**:
   - `R = X_p - X_s Aᵀ → Rᵀ R = X_pᵀ X_p - A X_sᵀ X_p - X_pᵀ X_s Aᵀ + A (X_sᵀ X_s) Aᵀ` and
     PSDness `vᵀ (Rᵀ R) v = ‖R v‖₂² ≥ 0`.
5. **CascadeOpt cyclic trace/Frobenius duality & rank-`μ` covariance update**:
   - For `C = α G_cᵀ G_c`: `tr(C) = α ‖G_c‖_F²` and
     `‖C‖_F² = tr(C²) = α² tr((G_c G_cᵀ)²) = α² ‖G_c G_cᵀ‖_F²`.
   - Rank-`μ` covariance update: `∑_r (c_μ w_r) y_r y_rᵀ = Y_wᵀ Y_w`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.AlgoBlas3Identities

/-! ## Shared Frobenius & Gram Helpers -/

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} A_{ij}²`. -/
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Frobenius inner product equals `tr(Aᵀ B)`. -/
theorem frobInner_eq_trace_transpose_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  unfold frobInner
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- Squared Frobenius norm equals `tr(Aᵀ A)`. -/
theorem frobSq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = (Aᵀ * A).trace := by
  rw [← frobInner_eq_trace_transpose_mul]
  unfold frobSq frobInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Quadratic form of any Gram matrix `Gᵀ G` equals the squared Euclidean norm `‖G v‖₂² ≥ 0`. -/
theorem gram_quadForm_eq_sum_sq {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    dotProduct v ((Gᵀ * G) *ᵥ v) = ∑ i : Fin m, (G *ᵥ v) i ^ 2 ∧
      0 ≤ dotProduct v ((Gᵀ * G) *ᵥ v) := by
  have hquad : dotProduct v ((Gᵀ * G) *ᵥ v) = ∑ i : Fin m, (G *ᵥ v) i ^ 2 := by
    calc
      dotProduct v ((Gᵀ * G) *ᵥ v)
          = dotProduct v (Gᵀ *ᵥ (G *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (G *ᵥ v) (G *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ∑ i : Fin m, (G *ᵥ v) i ^ 2 := by
            unfold dotProduct
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  refine ⟨hquad, ?_⟩
  rw [hquad]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Inverse of a symmetric factorization `A = L Lᵀ` with invertible `L` equals `(L⁻¹)ᵀ L⁻¹`. -/
private lemma inv_mul_transpose_eq {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) :
    (L * Lᵀ)⁻¹ = L⁻¹ᵀ * L⁻¹ := by
  have hLt : IsUnit (Lᵀ).det := by simpa [Matrix.det_transpose] using hL
  have hprod : IsUnit (L * Lᵀ).det := by
    rw [Matrix.det_mul]
    exact hL.mul hLt
  apply Matrix.inv_eq_right_inv
  calc
    (L * Lᵀ) * (L⁻¹ᵀ * L⁻¹) = L * (Lᵀ * L⁻¹ᵀ) * L⁻¹ := by simp [Matrix.mul_assoc]
    _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [Matrix.transpose_mul]
    _ = L * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * L⁻¹ := by rw [Matrix.nonsing_inv_mul L hL]
    _ = L * L⁻¹ := by simp
    _ = 1 := Matrix.mul_nonsing_inv L hL

/-- Inverse of a symmetric invertible matrix `H = L Lᵀ` is symmetric. -/
private lemma inv_chol_symm {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det) :
    ((L * Lᵀ)⁻¹)ᵀ = (L * Lᵀ)⁻¹ := by
  rw [inv_mul_transpose_eq L hL, Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ## 1. GenBayes Cyclic Trace, Weighted Gram, and MBAR Identities -/

/-- **GenBayes cyclic trace identity**:
For `Σ = L_p L_pᵀ` and `H = L_h L_hᵀ` with invertible Cholesky factors `L_p, L_h`,
setting `B = L_p⁻¹` and `X = H⁻¹ Bᵀ`, the Mahalanobis sandwich trace satisfies
`tr(Σ⁻¹ H⁻¹ (w² J) H⁻¹) = w² · tr(Xᵀ J X) = w² · ⟨X, J X⟩_F`. -/
theorem genbayes_cyclic_trace {d : ℕ}
    (S H L_p L_h J : Matrix (Fin d) (Fin d) ℝ) (w : ℝ)
    (hLp : IsUnit L_p.det) (hLh : IsUnit L_h.det)
    (hS : S = L_p * L_pᵀ) (hH : H = L_h * L_hᵀ) :
    let B := L_p⁻¹
    let X := H⁻¹ * Bᵀ
    (S⁻¹ * (H⁻¹ * ((w ^ 2) • J) * H⁻¹)).trace = w ^ 2 * (Xᵀ * J * X).trace ∧
      w ^ 2 * (Xᵀ * J * X).trace = w ^ 2 * frobInner X (J * X) := by
  intro B X
  have hSinv : S⁻¹ = Bᵀ * B := by
    rw [hS, inv_mul_transpose_eq L_p hLp]
  have hHinvSym : (H⁻¹)ᵀ = H⁻¹ := by
    rw [hH]
    exact inv_chol_symm L_h hLh
  have hXt : Xᵀ = B * H⁻¹ := by
    change (H⁻¹ * Bᵀ)ᵀ = B * H⁻¹
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hHinvSym]
  have h1 : (S⁻¹ * (H⁻¹ * ((w ^ 2) • J) * H⁻¹)).trace = w ^ 2 * (Xᵀ * J * X).trace := by
    calc
      (S⁻¹ * (H⁻¹ * ((w ^ 2) • J) * H⁻¹)).trace
          = ((w ^ 2) • ((Bᵀ * B) * (H⁻¹ * J * H⁻¹))).trace := by
              rw [hSinv]
              simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = w ^ 2 * ((Bᵀ * B) * (H⁻¹ * J * H⁻¹)).trace := by
            rw [Matrix.trace_smul, smul_eq_mul]
      _ = w ^ 2 * (Bᵀ * (B * H⁻¹ * J * H⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
      _ = w ^ 2 * ((B * H⁻¹ * J * H⁻¹) * Bᵀ).trace := by
            rw [Matrix.trace_mul_comm]
      _ = w ^ 2 * (Xᵀ * J * X).trace := by
            rw [hXt]
            simp only [X, Matrix.mul_assoc]
  have h2 : w ^ 2 * (Xᵀ * J * X).trace = w ^ 2 * frobInner X (J * X) := by
    rw [frobInner_eq_trace_transpose_mul, Matrix.mul_assoc]
  exact ⟨h1, h2⟩

/-- **Weighted Gram sum identity**:
For nonnegative weights `w_m ≥ 0` and row matrix `D`, the weighted outer-product sum
`∑_m w_m d_m d_mᵀ` equals the BLAS-3 Gram matrix `X_wᵀ X_w` where `(X_w)_{m,j} = √w_m D_{m,j}`. -/
theorem genbayes_weighted_gram {M d : ℕ}
    (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m) (D : Matrix (Fin M) (Fin d) ℝ) :
    let Xw : Matrix (Fin M) (Fin d) ℝ := Matrix.of fun m j => Real.sqrt (w m) * D m j
    (Xwᵀ * Xw = ∑ m : Fin M, w m • Matrix.vecMulVec (D m) (D m)) ∧
      (Xwᵀ * Xw)ᵀ = Xwᵀ * Xw := by
  intro Xw
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Xw, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    have hsq : Real.sqrt (w m) * Real.sqrt (w m) = w m := Real.mul_self_sqrt (hw m)
    calc
      Real.sqrt (w m) * D m i * (Real.sqrt (w m) * D m j)
          = (Real.sqrt (w m) * Real.sqrt (w m)) * (D m i * D m j) := by ring
      _ = w m * (D m i * D m j) := by rw [hsq]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Single-pass MBAR fixed-point identity**:
Given `N_k > 0`, positive denominators `D_n > 0`, and responsibilities
`W_{n,k} = N_k exp(u_{n,k} + f_k) / D_n`, the MBAR fixed-point update
`-ln(∑_n exp(u_{n,k}) / D_n)` equals `f_k + ln N_k - ln(∑_n W_{n,k})`. -/
theorem genbayes_mbar_fixed_point {N : ℕ} [Nonempty (Fin N)]
    (N_k f_k : ℝ) (u D : Fin N → ℝ)
    (hNk : 0 < N_k) (hD : ∀ n, 0 < D n) :
    let W : Fin N → ℝ := fun n => N_k * Real.exp (u n + f_k) / D n;
    -Real.log (∑ n : Fin N, Real.exp (u n) / D n) =
      f_k + Real.log N_k - Real.log (∑ n : Fin N, W n) := by
  intro W
  set S : ℝ := ∑ n : Fin N, Real.exp (u n) / D n
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun n _ => div_pos (Real.exp_pos _) (hD n)) Finset.univ_nonempty
  have hW_sum : (∑ n : Fin N, W n) = N_k * Real.exp f_k * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [W, Real.exp_add]
    ring
  rw [hW_sum, Real.log_mul (mul_pos hNk (Real.exp_pos f_k)).ne' hS_pos.ne',
    Real.log_mul hNk.ne' (Real.exp_pos f_k).ne', Real.log_exp]
  ring

/-- **MBAR Fisher Hessian symmetry and entry formula**:
The MBAR Hessian `H = (1 / N) • (diag(Wᵀ 1) - Wᵀ W)` is symmetric and matches the
explicit per-draw outer-product accumulation `(1 / N) ∑_n (δ_{ij} W_{n,i} - W_{n,i} W_{n,j})`. -/
theorem genbayes_mbar_hessian_symm {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ) :
    let H : Matrix (Fin M) (Fin M) ℝ :=
      (1 / (N : ℝ)) • (Matrix.diagonal (fun k => ∑ n : Fin N, W n k) - Wᵀ * W)
    Hᵀ = H ∧
      ∀ i j : Fin M,
        H i j = (1 / (N : ℝ)) *
          ((if i = j then ∑ n : Fin N, W n i else 0) - ∑ n : Fin N, W n i * W n j) := by
  intro H
  refine ⟨?_, ?_⟩
  · simp only [H, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.diagonal_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro i j
    simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.transpose_apply]

/-! ## 2. Polished INLA Cholesky Schur Complement & Batched TRSM -/

/-- **Polished INLA Cholesky Schur complement identity**:
For `P_xx = L Lᵀ` with invertible `L`, `Y = L⁻¹ P_xh`, and symmetric `P_hh`:
1. `P_hh - P_xhᵀ P_xx⁻¹ P_xh = P_hh - Yᵀ Y`,
2. `P_xx⁻¹ P_xh = (Lᵀ)⁻¹ Y`,
3. `(P_hh - Yᵀ Y)ᵀ = P_hh - Yᵀ Y`,
4. `vᵀ (Yᵀ Y) v = ‖Y v‖₂² ≥ 0`. -/
theorem inla_schur_cholesky {nx nh : ℕ}
    (P_xx L : Matrix (Fin nx) (Fin nx) ℝ)
    (P_xh : Matrix (Fin nx) (Fin nh) ℝ)
    (P_hh : Matrix (Fin nh) (Fin nh) ℝ)
    (hL : IsUnit L.det) (hPxx : P_xx = L * Lᵀ) (hPhh : P_hhᵀ = P_hh) :
    let Y := L⁻¹ * P_xh
    (P_hh - P_xhᵀ * P_xx⁻¹ * P_xh = P_hh - Yᵀ * Y) ∧
      (P_xx⁻¹ * P_xh = (Lᵀ)⁻¹ * Y) ∧
      (P_hh - Yᵀ * Y)ᵀ = P_hh - Yᵀ * Y ∧
      (∀ v : Fin nh → ℝ,
        dotProduct v ((Yᵀ * Y) *ᵥ v) = ∑ i : Fin nx, (Y *ᵥ v) i ^ 2 ∧
          0 ≤ dotProduct v ((Yᵀ * Y) *ᵥ v)) := by
  intro Y
  have hPxx_inv : P_xx⁻¹ = L⁻¹ᵀ * L⁻¹ := by
    rw [hPxx]
    exact inv_mul_transpose_eq L hL
  have hLt_inv : (Lᵀ)⁻¹ = L⁻¹ᵀ := by
    have hLt : IsUnit (Lᵀ).det := by simpa [Matrix.det_transpose] using hL
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL, Matrix.transpose_one]
  refine ⟨?_, ?_, ?_, fun v => gram_quadForm_eq_sum_sq Y v⟩
  · have hterm : P_xhᵀ * P_xx⁻¹ * P_xh = Yᵀ * Y := by
      rw [hPxx_inv]
      change P_xhᵀ * (L⁻¹ᵀ * L⁻¹) * P_xh = (L⁻¹ * P_xh)ᵀ * (L⁻¹ * P_xh)
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hterm]
  · rw [hPxx_inv, ← hLt_inv]
    simp only [Y, Matrix.mul_assoc]
  · rw [Matrix.transpose_sub, hPhh, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Batched TRSM columnwise invariance**:
Solving `Lᵀ X = Z` on a `d × B` block matrix `Z` yields the exact same column `b` as solving
`Lᵀ x_b = z_b` on each column vector `z_b = Z_{:,b}` independently. -/
theorem inla_batched_trsm_col {d B : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin B) ℝ) (b : Fin B) :
    (fun i => ((Lᵀ)⁻¹ * Z) i b) = (Lᵀ)⁻¹ *ᵥ (fun r => Z r b) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ## 3. FlatteningBijection Spectral Reconstruction -/

/-- **Spectral reconstruction identity & symmetry**:
The BLAS-3 product `(U · diag(α)) · Uᵀ` equals the rank-one spectral sum `∑_k α_k u_k u_kᵀ`
and is identically symmetric. -/
theorem spectral_reconstruction {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (α : Fin d → ℝ) :
    ((U * Matrix.diagonal α) * Uᵀ =
      ∑ k : Fin d, α k • Matrix.vecMulVec (fun i => U i k) (fun j => U j k)) ∧
      ((U * Matrix.diagonal α) * Uᵀ)ᵀ = (U * Matrix.diagonal α) * Uᵀ := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    ring
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]

/-! ## 4. FEP Graph `ConditionalStudentT` Block Regression & Residual Gram -/

/-- **FEP Graph block residual Gram expansion & PSDness**:
For centered shared/private draw blocks `X_s`, `X_p` and regression slope `A`, setting
`R = X_p - X_s Aᵀ` gives:
1. `Rᵀ R = X_pᵀ X_p - A X_sᵀ X_p - X_pᵀ X_s Aᵀ + A (X_sᵀ X_s) Aᵀ`,
2. `(Rᵀ R)ᵀ = Rᵀ R`,
3. `vᵀ (Rᵀ R) v = ‖R v‖₂² ≥ 0`. -/
theorem fep_residual_gram {N ds dp : ℕ}
    (X_s : Matrix (Fin N) (Fin ds) ℝ)
    (X_p : Matrix (Fin N) (Fin dp) ℝ)
    (A : Matrix (Fin dp) (Fin ds) ℝ) :
    let R := X_p - X_s * Aᵀ
    (Rᵀ * R = X_pᵀ * X_p - A * (X_sᵀ * X_p) - (X_pᵀ * X_s) * Aᵀ + A * (X_sᵀ * X_s) * Aᵀ) ∧
      (Rᵀ * R)ᵀ = Rᵀ * R ∧
      (∀ v : Fin dp → ℝ,
        dotProduct v ((Rᵀ * R) *ᵥ v) = ∑ t : Fin N, (R *ᵥ v) t ^ 2 ∧
          0 ≤ dotProduct v ((Rᵀ * R) *ᵥ v)) := by
  intro R
  refine ⟨?_, ?_, fun v => gram_quadForm_eq_sum_sq R v⟩
  · change (X_p - X_s * Aᵀ)ᵀ * (X_p - X_s * Aᵀ) = _
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ## 5. CascadeOpt Cyclic Trace / Frobenius Duality & Rank-`μ` Update -/

/-- **CascadeOpt trace & Frobenius duality**:
For `C = α (G_cᵀ G_c)` with `G_c ∈ ℝ^{m × d}`:
1. `tr(C) = α ‖G_c‖_F²` (computable in `O(m d)` without forming `C`),
2. `‖C‖_F² = tr(C²) = α² tr((G_c G_cᵀ)²) = α² ‖G_c G_cᵀ‖_F²` (enabling `O(m² d)` BLAS-3
   when `m < d`). -/
theorem cascade_opt_trace_frob_duality {m d : ℕ}
    (G : Matrix (Fin m) (Fin d) ℝ) (α : ℝ) :
    let C := α • (Gᵀ * G)
    C.trace = α * frobSq G ∧
      frobSq C = (C * C).trace ∧
      (C * C).trace = α ^ 2 * ((G * Gᵀ) * (G * Gᵀ)).trace ∧
      α ^ 2 * ((G * Gᵀ) * (G * Gᵀ)).trace = α ^ 2 * frobSq (G * Gᵀ) := by
  intro C
  have hCsym : Cᵀ = C := by
    simp [C, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGGsym : (G * Gᵀ)ᵀ = G * Gᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : C.trace = α * frobSq G := by
    rw [frobSq_eq_trace_transpose_mul]
    simp [C, Matrix.trace_smul, smul_eq_mul]
  have hfrobC : frobSq C = (C * C).trace := by
    rw [frobSq_eq_trace_transpose_mul, hCsym]
  have hdual : (C * C).trace = α ^ 2 * ((G * Gᵀ) * (G * Gᵀ)).trace := by
    have hCC : C * C = (α ^ 2) • (Gᵀ * (G * Gᵀ * G)) := by
      simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, Matrix.mul_assoc]
    rw [hCC, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hfrobGG : α ^ 2 * ((G * Gᵀ) * (G * Gᵀ)).trace = α ^ 2 * frobSq (G * Gᵀ) := by
    rw [frobSq_eq_trace_transpose_mul, hGGsym]
  exact ⟨htr, hfrobC, hdual, hfrobGG⟩

/-- **CascadeOpt CMA-ES rank-`μ` covariance update identity**:
For `c_μ ≥ 0` and nonnegative recombination weights `w_r ≥ 0`,
`∑_r (c_μ w_r) y_r y_rᵀ = Y_wᵀ Y_w` where `(Y_w)_{r,j} = √(c_μ w_r) Y_{r,j}`. -/
theorem cascade_opt_rank_mu_update {mu n : ℕ}
    (c_mu : ℝ) (hc : 0 ≤ c_mu)
    (w : Fin mu → ℝ) (hw : ∀ r, 0 ≤ w r)
    (Y : Matrix (Fin mu) (Fin n) ℝ) :
    let Yw : Matrix (Fin mu) (Fin n) ℝ := Matrix.of fun r j => Real.sqrt (c_mu * w r) * Y r j
    (Ywᵀ * Yw = ∑ r : Fin mu, (c_mu * w r) • Matrix.vecMulVec (Y r) (Y r)) ∧
      (Ywᵀ * Yw)ᵀ = Ywᵀ * Yw := by
  exact genbayes_weighted_gram (fun r => c_mu * w r) (fun r => mul_nonneg hc (hw r)) Y

end Cascade.Transforms.AlgoBlas3Identities

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Algebraic and reverse-mode identities for `stan_mir` BLAS-3, Cholesky, and math ops

This module formalizes the mathematical identities underlying Win #46 (`stan_mir` / `CompiledDensity`
matrix, GLM, batched triangular solve, blocked Cholesky, and missing-op lowering in
`crates/numenomics-ir/src/array_map.rs`, `stan_mir.rs`, and `stan_mir/density.rs`):

1. **`ConstMatMul` GLM lowering**: equivalence between dense matrix-vector linear predictors
   `(X *ᵥ β) i + α i` and row-wise dot products, and exactness of the reverse-mode adjoint `Xᵀ *ᵥ g`.
2. **Batched lower-triangular solve (`SolveLowerMulti`)**: column-wise equivalence of `L * Y = B`
   and the exact single-sweep BLAS-3 reverse-mode VJP (`dB = L⁻ᵀ dY`, `dL = -tril(dB * Yᵀ)`).
3. **Blocked Cholesky VJP**: exactness of the Murray / Smith blocked reverse-mode Cholesky pullback
   `tr(L̄ᵀ dL) = tr((L⁻ᵀ Φ(Lᵀ L̄) L⁻¹)ᵀ dA)` and its packed symmetric form
   `W = L⁻ᵀ (Φ(Lᵀ L̄) + Φ(Lᵀ L̄)ᵀ) L⁻¹`.
4. **`softmax`, `log_softmax`, and `hypot`**: shift invariance, normalization, Jacobian symmetry,
   positive-homogeneous scaling invariance (justifying overflow/underflow-safe rescaling), and
   exact first derivatives of `hypot`.
-/

noncomputable section

open Matrix Finset Real
open scoped BigOperators

namespace Cascade.Transforms.StanMirBlas3Ops

/-! ## 1. `ConstMatMul` GLM equivalence and adjoint -/

/-- Matrix-vector GLM linear predictor `(X *ᵥ β) i + α i` equals the row-wise inner product
`∑ k, X i k * β k + α i`. -/
theorem constMatMul_glm_eta_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (α : Fin n → ℝ) (β : Fin k → ℝ) (i : Fin n) :
    (X *ᵥ β) i + α i = (∑ j : Fin k, X i j * β j) + α i := by
  simp [Matrix.mulVec, dotProduct]

/-- Reverse-mode adjoint of `β ↦ X *ᵥ β`: `⟨g, X β⟩ = ⟨Xᵀ g, β⟩`. -/
theorem constMatMul_adjoint {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin n → ℝ) (β : Fin k → ℝ) :
    ∑ i : Fin n, g i * (X *ᵥ β) i = ∑ j : Fin k, (Xᵀ *ᵥ g) j * β j := by
  calc
    ∑ i : Fin n, g i * (X *ᵥ β) i
        = ∑ i : Fin n, g i * ∑ j : Fin k, X i j * β j := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ i : Fin n, ∑ j : Fin k, g i * (X i j * β j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    _ = ∑ j : Fin k, ∑ i : Fin n, g i * (X i j * β j) := Finset.sum_comm
    _ = ∑ j : Fin k, (∑ i : Fin n, Xᵀ j i * g i) * β j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.transpose_apply]
          ring
    _ = ∑ j : Fin k, (Xᵀ *ᵥ g) j * β j := by
          simp [Matrix.mulVec, dotProduct]

/-! ## 2. Batched lower-triangular solve (`SolveLowerMulti`) equivalence and VJP -/

/-- Batched solve `L * Y = B` is equivalent to solving `L *ᵥ Y_{:,r} = B_{:,r}` for every column `r`. -/
theorem solveLowerMulti_col_equiv {n r : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (Y B : Matrix (Fin n) (Fin r) ℝ) :
    L * Y = B ↔ ∀ c : Fin r, L *ᵥ (fun i => Y i c) = (fun i => B i c) := by
  constructor
  · intro h c
    ext i
    have hi := congr_fun (congr_fun h i) c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  · intro h
    ext i c
    have hi := congr_fun (h c) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- Lower-triangular projection of a square matrix (`0` strictly above the diagonal). -/
def tril {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then M i j else 0

/-- A square matrix is lower triangular if every strictly upper entry vanishes. -/
def IsLowerTri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i < j → M i j = 0

/-- Restricting the gradient matrix to its lower triangle preserves the Frobenius inner product
with any lower-triangular perturbation `dL`. -/
theorem trace_transpose_mul_tril {n : ℕ} (dL M : Matrix (Fin n) (Fin n) ℝ)
    (hdL : IsLowerTri dL) :
    Matrix.trace (dLᵀ * M) = Matrix.trace (dLᵀ * tril M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, tril,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hji : j ≤ i
  · simp [hji]
  · have hij : i < j := lt_of_not_ge hji
    simp [hji, hdL i j hij]

/-- Single-sweep BLAS-3 VJP for `L * Y = B`: given `L * L_inv = 1` and `L_inv * L = 1`,
the tangent `dY = L_inv * dB - L_inv * dL * Y` satisfies
`tr(dY_barᵀ * dY) = tr(dBᵀ * (L_invᵀ * dY_bar)) - tr(dLᵀ * ((L_invᵀ * dY_bar) * Yᵀ))`. -/
theorem solveLowerMulti_vjp_identity {n r : ℕ}
    (L_inv dL : Matrix (Fin n) (Fin n) ℝ)
    (Y dB dY_bar : Matrix (Fin n) (Fin r) ℝ) :
    Matrix.trace (dY_barᵀ * (L_inv * dB - L_inv * dL * Y)) =
      Matrix.trace (dBᵀ * (L_invᵀ * dY_bar)) -
        Matrix.trace (dLᵀ * ((L_invᵀ * dY_bar) * Yᵀ)) := by
  have h1 : Matrix.trace (dY_barᵀ * (L_inv * dB)) =
      Matrix.trace (dBᵀ * (L_invᵀ * dY_bar)) := by
    calc
      Matrix.trace (dY_barᵀ * (L_inv * dB))
          = Matrix.trace ((dY_barᵀ * (L_inv * dB))ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (dBᵀ * (L_invᵀ * dY_bar)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : Matrix.trace (dY_barᵀ * (L_inv * dL * Y)) =
      Matrix.trace (dLᵀ * ((L_invᵀ * dY_bar) * Yᵀ)) := by
    calc
      Matrix.trace (dY_barᵀ * (L_inv * dL * Y))
          = Matrix.trace ((dY_barᵀ * L_inv * dL) * Y) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Y * (dY_barᵀ * L_inv * dL)) := Matrix.trace_mul_comm _ Y
      _ = Matrix.trace ((Y * (dY_barᵀ * L_inv)) * dL) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (((Y * (dY_barᵀ * L_inv)) * dL)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (dLᵀ * ((L_invᵀ * dY_bar) * Yᵀ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]

/-- Lower-triangular restriction of `solveLowerMulti_vjp_identity`: when `dL` is lower triangular,
the gradient wrt `L` only depends on `tril((L_invᵀ * dY_bar) * Yᵀ)`. -/
theorem solveLowerMulti_vjp_tril {n r : ℕ}
    (L_inv dL : Matrix (Fin n) (Fin n) ℝ)
    (Y dB dY_bar : Matrix (Fin n) (Fin r) ℝ)
    (hdL : IsLowerTri dL) :
    Matrix.trace (dY_barᵀ * (L_inv * dB - L_inv * dL * Y)) =
      Matrix.trace (dBᵀ * (L_invᵀ * dY_bar)) -
        Matrix.trace (dLᵀ * tril ((L_invᵀ * dY_bar) * Yᵀ)) := by
  rw [solveLowerMulti_vjp_identity, trace_transpose_mul_tril dL _ hdL]

/-! ## 3. Blocked Cholesky VJP identity -/

/-- The Murray / Smith `Φ` operator: strict lower triangle unchanged, diagonal halved, strict upper
triangle zeroed. -/
def phi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j < i then M i j
    else if i = j then (1 / 2 : ℝ) * M i j
    else 0

/-- For any lower-triangular matrix `T`, `Φ(T + Tᵀ) = T`. -/
theorem phi_add_transpose_of_isLowerTri {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : IsLowerTri T) :
    phi (T + Tᵀ) = T := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply]
  by_cases hlt : j < i
  · have hji : T j i = 0 := hT j i hlt
    simp [hlt, hji]
  · by_cases heq : i = j
    · subst heq
      simp
      ring
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hlt) heq
      simp [hlt, heq, hT i j hij]

/-- Adjointness of `Φ` against symmetric matrices: `tr(Pᵀ Φ(S)) = tr(Φ(P)ᵀ S)` whenever `Sᵀ = S`. -/
theorem trace_phi_symm {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    Matrix.trace (Pᵀ * phi S) = Matrix.trace ((phi P)ᵀ * S) := by
  have hSij : ∀ i j, S i j = S j i := fun i j => by
    have := congr_fun (congr_fun hS j) i
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, phi,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : j < i
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq
      simp
      ring
    · simp [hlt, heq]

/-- Lower-triangular matrices are closed under matrix multiplication. -/
theorem isLowerTri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsLowerTri A) (hB : IsLowerTri B) : IsLowerTri (A * B) := by
  intro i j hij
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i < k
  · simp [hA i k hik]
  · have hkj : k < j := lt_of_le_of_lt (le_of_not_gt hik) hij
    simp [hB k j hkj]

/-- Blocked Cholesky reverse-mode VJP identity:
if `A = L Lᵀ` is perturbed by `dA = dL Lᵀ + L dLᵀ` with `L⁻¹` and `dL` lower triangular and
`L * L_inv = 1`, `L_inv * L = 1`, then
`tr(L_barᵀ * dL) = tr((L_invᵀ * Φ(Lᵀ * L_bar) * L_inv)ᵀ * dA)`. -/
theorem blocked_cholesky_vjp_identity {n : ℕ}
    (L L_inv dL L_bar : Matrix (Fin n) (Fin n) ℝ)
    (hLinv_l : L_inv * L = 1) (hLinv_r : L * L_inv = 1)
    (hLinv_tri : IsLowerTri L_inv) (hdL_tri : IsLowerTri dL) :
    Matrix.trace (L_barᵀ * dL) =
      Matrix.trace ((L_invᵀ * phi (Lᵀ * L_bar) * L_inv)ᵀ * (dL * Lᵀ + L * dLᵀ)) := by
  set dA := dL * Lᵀ + L * dLᵀ
  set T := L_inv * dL
  have hT_tri : IsLowerTri T := isLowerTri_mul hLinv_tri hdL_tri
  have hS_eq : L_inv * dA * L_invᵀ = T + Tᵀ := by
    have h1 : L_inv * (dL * Lᵀ) * L_invᵀ = T := by
      calc
        L_inv * (dL * Lᵀ) * L_invᵀ
            = (L_inv * dL) * (Lᵀ * L_invᵀ) := by simp [Matrix.mul_assoc]
        _ = (L_inv * dL) * (L_inv * L)ᵀ := by rw [Matrix.transpose_mul]
        _ = T := by simp [T, hLinv_l]
    have h2 : L_inv * (L * dLᵀ) * L_invᵀ = Tᵀ := by
      calc
        L_inv * (L * dLᵀ) * L_invᵀ
            = (L_inv * L) * (dLᵀ * L_invᵀ) := by simp [Matrix.mul_assoc]
        _ = dLᵀ * L_invᵀ := by simp [hLinv_l]
        _ = Tᵀ := by simp [T, Matrix.transpose_mul]
    simp only [dA, Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hS_symm : (L_inv * dA * L_invᵀ)ᵀ = L_inv * dA * L_invᵀ := by
    rw [hS_eq, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hdL_eq : dL = L * phi (L_inv * dA * L_invᵀ) := by
    rw [hS_eq, phi_add_transpose_of_isLowerTri T hT_tri]
    simp [T, ← Matrix.mul_assoc, hLinv_r]
  calc
    Matrix.trace (L_barᵀ * dL)
        = Matrix.trace (L_barᵀ * (L * phi (L_inv * dA * L_invᵀ))) := by rw [hdL_eq]
    _ = Matrix.trace ((Lᵀ * L_bar)ᵀ * phi (L_inv * dA * L_invᵀ)) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace ((phi (Lᵀ * L_bar))ᵀ * (L_inv * dA * L_invᵀ)) :=
        trace_phi_symm (Lᵀ * L_bar) (L_inv * dA * L_invᵀ) hS_symm
    _ = Matrix.trace (((phi (Lᵀ * L_bar))ᵀ * (L_inv * dA)) * L_invᵀ) := by
        simp [Matrix.mul_assoc]
    _ = Matrix.trace (L_invᵀ * ((phi (Lᵀ * L_bar))ᵀ * (L_inv * dA))) :=
        Matrix.trace_mul_comm _ L_invᵀ
    _ = Matrix.trace ((L_invᵀ * (phi (Lᵀ * L_bar))ᵀ * L_inv) * dA) := by
        simp [Matrix.mul_assoc]
    _ = Matrix.trace ((L_invᵀ * phi (Lᵀ * L_bar) * L_inv)ᵀ * dA) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetric-matrix form used by the packed BLAS-3 Cholesky VJP:
letting `W = L_invᵀ * (Φ(Lᵀ L_bar) + Φ(Lᵀ L_bar)ᵀ) * L_inv`, `W` is symmetric and
`tr(L_barᵀ * dL) = (1 / 2) * tr(Wᵀ * dA)` for symmetric `dA = dL Lᵀ + L dLᵀ`. -/
theorem blocked_cholesky_vjp_symm_form {n : ℕ}
    (L L_inv dL L_bar : Matrix (Fin n) (Fin n) ℝ)
    (hLinv_l : L_inv * L = 1) (hLinv_r : L * L_inv = 1)
    (hLinv_tri : IsLowerTri L_inv) (hdL_tri : IsLowerTri dL) :
    let P := Lᵀ * L_bar
    let W := L_invᵀ * (phi P + (phi P)ᵀ) * L_inv
    let dA := dL * Lᵀ + L * dLᵀ
    Wᵀ = W ∧ Matrix.trace (L_barᵀ * dL) = (1 / 2 : ℝ) * Matrix.trace (Wᵀ * dA) := by
  intro P W dA
  have hW_symm : Wᵀ = W := by
    simp [W, Matrix.transpose_mul, Matrix.transpose_add, Matrix.mul_assoc, add_comm]
  have hdA_symm : dAᵀ = dA := by
    simp [dA, Matrix.transpose_add, Matrix.transpose_mul, add_comm]
  have hG : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (Mᵀ * dA) = Matrix.trace (M * dA) := by
    intro M
    calc
      Matrix.trace (Mᵀ * dA)
          = Matrix.trace ((Mᵀ * dA)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (dA * M) := by simp [Matrix.transpose_mul, hdA_symm]
      _ = Matrix.trace (M * dA) := Matrix.trace_mul_comm dA M
  set G := L_invᵀ * phi P * L_inv
  have hW_eq : W = G + Gᵀ := by
    simp [W, G, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨hW_symm, ?_⟩
  rw [blocked_cholesky_vjp_identity L L_inv dL L_bar hLinv_l hLinv_r hLinv_tri hdL_tri]
  have hsum : Matrix.trace (Wᵀ * dA) = 2 * Matrix.trace (Gᵀ * dA) := by
    rw [hW_symm, hW_eq, Matrix.add_mul, Matrix.trace_add, ← hG G]
    ring
  rw [hsum]
  ring

/-! ## 4. `softmax`, `log_softmax`, and `hypot` identities -/

/-- Numerically stable `log_softmax` on `Fin n` (`n ≥ 1`). -/
def logSoftmax {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - Real.log (∑ j : Fin n, Real.exp (x j))

/-- `softmax` on `Fin n` (`n ≥ 1`). -/
def softmax {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (x i) / ∑ j : Fin n, Real.exp (x j)

/-- Sum of exponentials is strictly positive on any nonempty finite index set. -/
theorem sum_exp_pos {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (x j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (x j)) Finset.univ_nonempty

/-- `log_softmax` is invariant under uniform shifts `x ↦ x + c · 1`. -/
theorem logSoftmax_shift_invariant {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    logSoftmax (fun j => x j + c) i = logSoftmax x i := by
  unfold logSoftmax
  have hsum : ∑ j : Fin n, Real.exp (x j + c) = Real.exp c * ∑ j : Fin n, Real.exp (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_add, mul_comm]
  rw [hsum, Real.log_mul (ne_of_gt (Real.exp_pos c)) (ne_of_gt (sum_exp_pos x)), Real.log_exp]
  ring

/-- `softmax` is invariant under uniform shifts `x ↦ x + c · 1`. -/
theorem softmax_shift_invariant {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    softmax (fun j => x j + c) i = softmax x i := by
  unfold softmax
  have hsum : ∑ j : Fin n, Real.exp (x j + c) = Real.exp c * ∑ j : Fin n, Real.exp (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_add, mul_comm]
  rw [Real.exp_add, hsum, mul_comm (Real.exp (x i)) (Real.exp c)]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))

/-- `softmax` is the exponential of `log_softmax`. -/
theorem exp_logSoftmax_eq_softmax {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    Real.exp (logSoftmax x i) = softmax x i := by
  unfold logSoftmax softmax
  rw [Real.exp_sub, Real.exp_log (sum_exp_pos x)]

/-- `softmax` entries sum to `1`. -/
theorem softmax_sum_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∑ i : Fin n, softmax x i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos x))

/-- Jacobian matrix of `softmax`: `J i j = p i * (δ_{i,j} - p j)`. -/
def softmaxJacobian {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    softmax x i * ((if i = j then (1 : ℝ) else 0) - softmax x j)

/-- The `softmax` Jacobian is symmetric (`Jᵀ = J`). -/
theorem softmaxJacobian_symm {n : ℕ} (x : Fin n → ℝ) :
    (softmaxJacobian x)ᵀ = softmaxJacobian x := by
  ext i j
  simp only [Matrix.transpose_apply, softmaxJacobian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']
    ring

/-- Euclidean hypotenuse `hypot(x, y) = √(x² + y²)`. -/
def hypot (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2)

/-- `hypot` is nonnegative. -/
theorem hypot_nonneg (x y : ℝ) : 0 ≤ hypot x y :=
  Real.sqrt_nonneg _

/-- `hypot` is symmetric. -/
theorem hypot_comm (x y : ℝ) : hypot x y = hypot y x := by
  unfold hypot
  rw [add_comm]

/-- Positive-homogeneous scaling invariance of `hypot`: for `s ≥ 0`,
`hypot(s x, s y) = s * hypot(x, y)`. This justifies overflow/underflow-safe rescaling
by `m = max(|x|, |y|)`. -/
theorem hypot_scale {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    hypot (s * x) (s * y) = s * hypot x y := by
  unfold hypot
  have h : (s * x) ^ 2 + (s * y) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- Exact partial derivative of `hypot(x, y)` with respect to `x` away from `(0, 0)`:
`∂/∂x hypot(x, y) = x / hypot(x, y)`. -/
theorem hypot_hasDerivAt_left {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => hypot t y) (x / hypot x y) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (x ^ 2 + y ^ 2))) (x ^ 2 + y ^ 2) := by
    have hr := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl h)
    have hfun : Real.sqrt = fun u : ℝ => u ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [hfun]
    have hval : 1 / 2 * (x ^ 2 + y ^ 2) ^ ((1 / 2 : ℝ) - 1) =
        1 / (2 * (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ)) := by
      have hneg : (x ^ 2 + y ^ 2) ^ ((1 / 2 : ℝ) - 1) = ((x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
        have : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [this, Real.rpow_neg hpos.le]
      rw [hneg]
      have hp : (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos _)
      field_simp
    rwa [← hval]
  have hcomp := hsqrt.comp x hinner
  have hval2 : 1 / (2 * Real.sqrt (x ^ 2 + y ^ 2)) * (2 * x) = x / hypot x y := by
    unfold hypot
    have hsne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    field_simp
  rw [hval2] at hcomp
  exact hcomp

/-- Exact partial derivative of `hypot(x, y)` with respect to `y` away from `(0, 0)`:
`∂/∂y hypot(x, y) = y / hypot(x, y)`. -/
theorem hypot_hasDerivAt_right {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => hypot x t) (y / hypot x y) y := by
  have h' : y ^ 2 + x ^ 2 ≠ 0 := by rwa [add_comm]
  have hd := hypot_hasDerivAt_left (x := y) (y := x) h'
  have hfun : (fun t => hypot x t) = (fun t => hypot t x) := by
    funext t; exact hypot_comm x t
  rw [hfun, hypot_comm x y]
  exact hd

end Cascade.Transforms.StanMirBlas3Ops

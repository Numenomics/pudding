import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 Stage-1 Schur Collapse, CPR HVPs, Gaussian Detection, and Affine Peeling

Self-contained algebraic foundations for `numenomics#76` and `numenomics#77` Pass 0:

1. **Stabilized Cholesky Schur quadratic decomposition** — exact completion of the square
   centered at the mode `θStar` with `H *ᵥ (θStar - θ₀) = g`, avoiding direct
   `-½ gᵀ H⁻¹ g` cancellation; Cholesky determinant and log-determinant formulas; and
   exact Schur-complement block marginalization for `Matrix.fromBlocks A B Bᵀ D`.
2. **Curtis–Powell–Reid graph-colored HVP recovery** — exact entry recovery under a
   structurally orthogonal (distance-2) column coloring, zero-conflict vanishing, a
   bridge from symmetric graph distance-2 coloring, and the `K = 1` diagonal leaf-block
   corollary.
3. **Exact full-Gaussian quadratic detection** — gradient difference equals
   `-H *ᵥ (x - x₀)`, coordinate probes recover every column of `H`, and the trapezoidal
   quadratic discrepancy vanishes identically on exact quadratics.
4. **Leading invertible affine-bijection peeling** — bijectivity and exact inverses of
   `peel M c z = M *ᵥ z + c`, exact pullback of quadratic potentials with symmetric
   Hessian `Mᵀ * H * M`, chain-rule gradient pullback, and determinant scaling
   `(Mᵀ * H * M).det = M.det ^ 2 * H.det`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.SchurCollapseV06

/-! ## Shared matrix/vector helpers -/

/-- Symmetry of the bilinear form induced by a symmetric matrix `Hᵀ = H`. -/
lemma symm_dotProduct_mulVec_comm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : Hᵀ = H) (u v : Fin d → ℝ) :
    dotProduct u (H *ᵥ v) = dotProduct v (H *ᵥ u) := by
  calc dotProduct u (H *ᵥ v)
      = dotProduct (u ᵥ* H) v := dotProduct_mulVec u H v
    _ = dotProduct (Hᵀ *ᵥ u) v := by rw [← mulVec_transpose]
    _ = dotProduct (H *ᵥ u) v := by rw [hH]
    _ = dotProduct v (H *ᵥ u) := dotProduct_comm _ _

/-- Symmetry of the quadratic form expansion `dotProduct (u + v) (H *ᵥ (u + v))`. -/
lemma symm_quad_add {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : Hᵀ = H) (u v : Fin d → ℝ) :
    dotProduct (u + v) (H *ᵥ (u + v)) =
      dotProduct u (H *ᵥ u) + 2 * dotProduct u (H *ᵥ v) + dotProduct v (H *ᵥ v) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    symm_dotProduct_mulVec_comm hH v u]
  ring

/-! ## 1. Stabilized Cholesky Schur Quadratic Decomposition -/

/-- Conditional quadratic log-density anchored at `θ₀`:
`c₀ + gᵀ (θ - θ₀) - (1/2) (θ - θ₀)ᵀ H (θ - θ₀)`. -/
def condQuad {d : ℕ} (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θ : Fin d → ℝ) : ℝ :=
  c₀ + dotProduct g (θ - θ₀) - (1 / 2 : ℝ) * dotProduct (θ - θ₀) (H *ᵥ (θ - θ₀))

/-- Exact completion of the square around a stationary point `θStar` with
`H *ᵥ (θStar - θ₀) = g`. -/
theorem stabilized_schur_quadratic_decomp {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar θ : Fin d → ℝ)
    (hH : Hᵀ = H) (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θ =
      condQuad c₀ g H θ₀ θStar -
        (1 / 2 : ℝ) * dotProduct (θ - θStar) (H *ᵥ (θ - θStar)) := by
  have hsplit : θ - θ₀ = (θ - θStar) + (θStar - θ₀) := by abel
  unfold condQuad
  rw [hsplit, dotProduct_add, symm_quad_add hH, hstar, dotProduct_comm (θ - θStar) g]
  ring

/-- Mode value identity: evaluating `condQuad` at `θStar` with `H *ᵥ (θStar - θ₀) = g`
equals `c₀ + (1/2) gᵀ (θStar - θ₀)`, eliminating direct `-½ gᵀ H⁻¹ g` cancellation. -/
theorem stabilized_schur_mode_identity {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar : Fin d → ℝ)
    (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θStar = c₀ + (1 / 2 : ℝ) * dotProduct g (θStar - θ₀) := by
  unfold condQuad
  rw [hstar, dotProduct_comm (θStar - θ₀) g]
  ring

/-- Combined stabilized quadratic evaluation centered at `θStar`. -/
theorem stabilized_schur_quadratic_at_mode {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar θ : Fin d → ℝ)
    (hH : Hᵀ = H) (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θ =
      c₀ + (1 / 2 : ℝ) * dotProduct g (θStar - θ₀) -
        (1 / 2 : ℝ) * dotProduct (θ - θStar) (H *ᵥ (θ - θStar)) := by
  rw [stabilized_schur_quadratic_decomp c₀ g H θ₀ θStar θ hH hstar,
    stabilized_schur_mode_identity c₀ g H θ₀ θStar hstar]

/-- For a lower-triangular Cholesky factor `L` with positive diagonal and `H = L * Lᵀ`,
`H.det = (∏ i, L i i) ^ 2` and `0 < H.det`. -/
theorem cholesky_det_sq {d : ℕ}
    (H L : Matrix (Fin d) (Fin d) ℝ)
    (hL_tri : ∀ i j, i < j → L i j = 0)
    (hL_pos : ∀ i, 0 < L i i)
    (hH : H = L * Lᵀ) :
    H.det = (∏ i, L i i) ^ 2 ∧ 0 < H.det := by
  have hdetL : L.det = ∏ i, L i i := Matrix.det_of_isLowerTriangular L hL_tri
  have hdetH : H.det = (∏ i, L i i) ^ 2 := by
    rw [hH, det_mul, det_transpose, hdetL, sq]
  refine ⟨hdetH, ?_⟩
  rw [hdetH]
  exact pow_pos (Finset.prod_pos fun i _ => hL_pos i) 2

/-- Log-determinant formula from a lower-triangular Cholesky factor `L` with positive diagonal. -/
theorem cholesky_log_det {d : ℕ}
    (H L : Matrix (Fin d) (Fin d) ℝ)
    (hL_tri : ∀ i j, i < j → L i j = 0)
    (hL_pos : ∀ i, 0 < L i i)
    (hH : H = L * Lᵀ) :
    Real.log H.det = 2 * ∑ i, Real.log (L i i) := by
  have hdet := (cholesky_det_sq H L hL_tri hL_pos hH).1
  rw [hdet, Real.log_pow, Real.log_prod fun i _ => (hL_pos i).ne']
  push_cast
  rfl

/-- Schur complement `A - B * D⁻¹ * Bᵀ` of block `D` in `[A, B; Bᵀ, D]`. -/
def schurComplement {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A - B * D⁻¹ * Bᵀ

/-- The Schur complement of a symmetric pair `(A, D)` is symmetric. -/
theorem schur_complement_symm {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = A) (hD : Dᵀ = D) :
    (schurComplement A B D)ᵀ = schurComplement A B D := by
  unfold schurComplement
  have hDinv : (D⁻¹)ᵀ = D⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD]
  simp only [transpose_sub, transpose_mul, transpose_transpose, hA, hDinv, Matrix.mul_assoc]

/-- Exact block quadratic Schur-complement completion of the square for
`fromBlocks A B Bᵀ D` with symmetric invertible `D`. -/
theorem schur_block_quadratic_decomp {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hD : Dᵀ = D) (hD_unit : IsUnit D.det) :
    dotProduct (Sum.elim u v) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u v) =
      dotProduct u (schurComplement A B D *ᵥ u) +
        dotProduct (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u)) (D *ᵥ (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u))) := by
  set w : Fin n → ℝ := D⁻¹ *ᵥ (Bᵀ *ᵥ u)
  have hDw : D *ᵥ w = Bᵀ *ᵥ u := by
    change D *ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) = Bᵀ *ᵥ u
    rw [mulVec_mulVec, mul_nonsing_inv D hD_unit, one_mulVec]
  have hcross1 : dotProduct v (Bᵀ *ᵥ u) = dotProduct u (B *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have hcross2 : dotProduct w (Bᵀ *ᵥ u) = dotProduct u ((B * D⁻¹ * Bᵀ) *ᵥ u) := by
    calc dotProduct w (Bᵀ *ᵥ u)
        = dotProduct u (B *ᵥ w) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      _ = dotProduct u ((B * D⁻¹ * Bᵀ) *ᵥ u) := by
          change dotProduct u (B *ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ u))) = _
          rw [mulVec_mulVec, mulVec_mulVec]
  have hblock :
      dotProduct (Sum.elim u v) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u v) =
        dotProduct u (A *ᵥ u) + 2 * dotProduct u (B *ᵥ v) + dotProduct v (D *ᵥ v) := by
    have hmul : fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
        Sum.elim (A *ᵥ u + B *ᵥ v) (Bᵀ *ᵥ u + D *ᵥ v) := by
      ext (i | j) <;>
        simp [mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
    rw [hmul, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    change dotProduct u (A *ᵥ u + B *ᵥ v) + dotProduct v (Bᵀ *ᵥ u + D *ᵥ v) = _
    rw [dotProduct_add, dotProduct_add, hcross1]
    ring
  have hschur :
      dotProduct u (schurComplement A B D *ᵥ u) =
        dotProduct u (A *ᵥ u) - dotProduct u ((B * D⁻¹ * Bᵀ) *ᵥ u) := by
    unfold schurComplement
    rw [sub_mulVec, dotProduct_sub]
  rw [hblock, hschur, symm_quad_add hD v w, hDw, hcross1, hcross2]
  ring

/-- Evaluating the block quadratic at the optimal conditional shift
`vStar = -(D⁻¹ *ᵥ (Bᵀ *ᵥ u))` recovers the exact Schur-complement quadratic in `u`. -/
theorem schur_block_at_opt {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → ℝ)
    (hD : Dᵀ = D) (hD_unit : IsUnit D.det) :
    let vStar := -(D⁻¹ *ᵥ (Bᵀ *ᵥ u))
    dotProduct (Sum.elim u vStar) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u vStar) =
      dotProduct u (schurComplement A B D *ᵥ u) := by
  intro vStar
  rw [schur_block_quadratic_decomp A B D u vStar hD hD_unit]
  simp [vStar]

/-! ## 2. Curtis–Powell–Reid Graph-Colored HVP Recovery -/

/-- Curtis–Powell–Reid column-coloring condition (distance-2 coloring in the adjacency
graph, equivalently distance-1 in `Hᵀ H`): distinct columns sharing a nonzero row
must receive distinct colors. -/
def IsCprColoring {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K) : Prop :=
  ∀ i j₁ j₂, j₁ ≠ j₂ → H i j₁ ≠ 0 → H i j₂ ≠ 0 → color j₁ ≠ color j₂

/-- Binary indicator vector selecting all coordinates assigned color `c`. -/
def colorVec {d K : ℕ} (color : Fin d → Fin K) (c : Fin K) : Fin d → ℝ :=
  fun j => if color j = c then 1 else 0

/-- Expansion of a colored Hessian-vector product into the sum over same-color columns. -/
lemma hvp_colorVec_apply {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K) (c : Fin K) (i : Fin d) :
    (H *ᵥ colorVec color c) i = ∑ k : Fin d, if color k = c then H i k else 0 := by
  simp only [mulVec, dotProduct, colorVec, mul_ite, mul_one, mul_zero]

/-- Under a valid CPR coloring, probing `colorVec color (color j)` recovers every
nonzero entry `H i j` without interference. -/
theorem cpr_hvp_recovers_entry {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hcol : IsCprColoring H color)
    (i j : Fin d) (hnz : H i j ≠ 0) :
    (H *ᵥ colorVec color (color j)) i = H i j := by
  rw [hvp_colorVec_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    split_ifs with hck
    · by_contra hne
      exact hcol i k j hkj hne hnz hck
    · rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- If no column of color `color j` is nonzero in row `i`, the colored HVP vanishes
at entry `i`. -/
theorem cpr_hvp_zero_of_no_row_conflict {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (i j : Fin d) (hzero : ∀ k, color k = color j → H i k = 0) :
    (H *ᵥ colorVec color (color j)) i = 0 := by
  rw [hvp_colorVec_apply]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hck
  · exact hzero k hck
  · rfl

/-- Given a symmetric matrix `H`, any coloring assigning distinct colors to distinct
vertices sharing a common neighbor satisfies `IsCprColoring`. -/
theorem isCprColoring_of_dist2_symm {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hH : Hᵀ = H)
    (hdist2 : ∀ j₁ j₂, j₁ ≠ j₂ → (∃ i, H j₁ i ≠ 0 ∧ H j₂ i ≠ 0) → color j₁ ≠ color j₂) :
    IsCprColoring H color := by
  intro i j₁ j₂ hne h1 h2
  have h1' : H j₁ i ≠ 0 := by
    have := congrFun (congrFun hH i) j₁
    rw [transpose_apply] at this
    rwa [this]
  have h2' : H j₂ i ≠ 0 := by
    have := congrFun (congrFun hH i) j₂
    rw [transpose_apply] at this
    rwa [this]
  exact hdist2 j₁ j₂ hne ⟨i, h1', h2'⟩

/-- Diagonal leaf-block corollary (`K = 1`): a single all-ones HVP recovers every
diagonal entry of a diagonal matrix. -/
theorem diagonal_block_single_hvp {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (hdiag : ∀ i j, i ≠ j → H i j = 0) :
    IsCprColoring H (fun _ => (0 : Fin 1)) ∧
      ∀ i, (H *ᵥ fun _ => (1 : ℝ)) i = H i i := by
  refine ⟨?_, ?_⟩
  · intro i j₁ j₂ hne h1 h2
    have hj₁ : i = j₁ := by_contra fun h => h1 (hdiag i j₁ h)
    have hj₂ : i = j₂ := by_contra fun h => h2 (hdiag i j₂ h)
    exact absurd (hj₁.symm.trans hj₂) hne
  · intro i
    simp only [mulVec, dotProduct, mul_one]
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      exact hdiag i k hki.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-! ## 3. Exact Full-Gaussian Quadratic Detection -/

/-- Exact quadratic log-potential `c + bᵀ x - (1/2) xᵀ H x`. -/
def quadPotential {d : ℕ} (c : ℝ) (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  c + dotProduct b x - (1 / 2 : ℝ) * dotProduct x (H *ᵥ x)

/-- Analytic gradient `b - H x` of `quadPotential c b H` (for symmetric `H`). -/
def quadGrad {d : ℕ} (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  b - H *ᵥ x

/-- Gradient differences of a quadratic potential are exactly linear in `x - x₀`. -/
theorem quadratic_grad_diff {d : ℕ}
    (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (x x₀ : Fin d → ℝ) :
    quadGrad b H x - quadGrad b H x₀ = -(H *ᵥ (x - x₀)) := by
  unfold quadGrad
  rw [mulVec_sub]
  abel

/-- Evaluating the gradient difference along each standard basis vector `Pi.single j 1`
recovers column `j` of `H` exactly. -/
theorem quadratic_grad_diff_recovers_hessian {d : ℕ}
    (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (i j : Fin d) :
    -(quadGrad b H (x₀ + Pi.single j (1 : ℝ)) - quadGrad b H x₀) i = H i j := by
  rw [quadratic_grad_diff, Pi.neg_apply, neg_neg, add_sub_cancel_left]
  simp [mulVec_single]

/-- Exact trapezoidal quadratic identity: for any symmetric `H` and all `x, x₀`,
`f x - f x₀ = (1/2) * (grad f x + grad f x₀)ᵀ (x - x₀)`. -/
theorem quadratic_trapezoidal_identity {d : ℕ}
    (c : ℝ) (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : Hᵀ = H) (x x₀ : Fin d → ℝ) :
    quadPotential c b H x - quadPotential c b H x₀ =
      (1 / 2 : ℝ) * dotProduct (quadGrad b H x + quadGrad b H x₀) (x - x₀) := by
  unfold quadPotential quadGrad
  have hsum : (b - H *ᵥ x) + (b - H *ᵥ x₀) = (2 : ℝ) • b - H *ᵥ x - H *ᵥ x₀ := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_sub, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (H *ᵥ x) x, dotProduct_comm (H *ᵥ x) x₀,
    dotProduct_comm (H *ᵥ x₀) x, dotProduct_comm (H *ᵥ x₀) x₀,
    symm_dotProduct_mulVec_comm hH x₀ x]
  ring

/-- Trapezoidal discrepancy residual vanishes identically on exact Gaussian quadratics. -/
def trapezoidalResidual {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → Fin d → ℝ)
    (x x₀ : Fin d → ℝ) : ℝ :=
  f x - f x₀ - (1 / 2 : ℝ) * dotProduct (grad x + grad x₀) (x - x₀)

theorem quadratic_trapezoidal_residual_zero {d : ℕ}
    (c : ℝ) (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : Hᵀ = H) (x x₀ : Fin d → ℝ) :
    trapezoidalResidual (quadPotential c b H) (quadGrad b H) x x₀ = 0 := by
  unfold trapezoidalResidual
  rw [quadratic_trapezoidal_identity c b H hH x x₀, sub_self]

/-! ## 4. Leading Invertible Affine-Bijection Peeling -/

/-- Leading affine map `z ↦ M z + c`. -/
def peel {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c z : Fin d → ℝ) : Fin d → ℝ :=
  M *ᵥ z + c

/-- Inverse affine map `w ↦ M⁻¹ (w - c)`. -/
def unpeel {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c w : Fin d → ℝ) : Fin d → ℝ :=
  M⁻¹ *ᵥ (w - c)

/-- Exact left inverse of `peel`. -/
theorem unpeel_peel {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (c z : Fin d → ℝ) (hM : IsUnit M.det) :
    unpeel M c (peel M c z) = z := by
  unfold unpeel peel
  rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]

/-- Exact right inverse of `peel`. -/
theorem peel_unpeel {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (c w : Fin d → ℝ) (hM : IsUnit M.det) :
    peel M c (unpeel M c w) = w := by
  unfold peel unpeel
  rw [mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec, sub_add_cancel]

/-- Every invertible affine peeling map `z ↦ M z + c` is a bijection on `ℝ^d`. -/
theorem affine_peel_bijective {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (hM : IsUnit M.det) :
    Function.Bijective (peel M c) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨unpeel M c, fun z => unpeel_peel M c z hM, fun w => peel_unpeel M c w hM⟩

/-- The pulled-back Hessian `Mᵀ * H * M` remains symmetric when `H` is symmetric. -/
theorem affine_peel_hessian_symm {d : ℕ}
    (H M : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ = H) :
    (Mᵀ * H * M)ᵀ = Mᵀ * H * M := by
  simp only [transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]

/-- Exact determinant scaling under affine pullback:
`(Mᵀ * H * M).det = M.det ^ 2 * H.det`. -/
theorem affine_peel_det_scaling {d : ℕ}
    (H M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * H * M).det = M.det ^ 2 * H.det := by
  rw [det_mul, det_mul, det_transpose]
  ring

/-- Pulling back an exact quadratic potential along `peel M c` produces an exact
quadratic potential in `z` with constant `quadPotential c₀ g H c`, linear term
`Mᵀ *ᵥ (g - H *ᵥ c)`, and symmetric Hessian `Mᵀ * H * M`. -/
theorem affine_peel_preserves_quadratic {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H M : Matrix (Fin d) (Fin d) ℝ)
    (c z : Fin d → ℝ) (hH : Hᵀ = H) :
    quadPotential c₀ g H (peel M c z) =
      quadPotential (quadPotential c₀ g H c) (Mᵀ *ᵥ (g - H *ᵥ c)) (Mᵀ * H * M) z := by
  unfold quadPotential peel
  have hlin : dotProduct (Mᵀ *ᵥ (g - H *ᵥ c)) z =
      dotProduct g (M *ᵥ z) - dotProduct (M *ᵥ z) (H *ᵥ c) := by
    calc dotProduct (Mᵀ *ᵥ (g - H *ᵥ c)) z
        = dotProduct (g - H *ᵥ c) (M *ᵥ z) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
            dotProduct_comm]
      _ = dotProduct g (M *ᵥ z) - dotProduct (H *ᵥ c) (M *ᵥ z) := sub_dotProduct _ _ _
      _ = dotProduct g (M *ᵥ z) - dotProduct (M *ᵥ z) (H *ᵥ c) := by
          rw [dotProduct_comm (H *ᵥ c) (M *ᵥ z)]
  have hquad : dotProduct z ((Mᵀ * H * M) *ᵥ z) =
      dotProduct (M *ᵥ z) (H *ᵥ (M *ᵥ z)) := by
    calc dotProduct z ((Mᵀ * H * M) *ᵥ z)
        = dotProduct z (Mᵀ *ᵥ (H *ᵥ (M *ᵥ z))) := by
          rw [mulVec_mulVec, mulVec_mulVec]
      _ = dotProduct (M *ᵥ z) (H *ᵥ (M *ᵥ z)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  rw [dotProduct_add, symm_quad_add hH, hlin, hquad]
  ring

/-- Chain rule for the gradient of a pulled-back quadratic potential. -/
theorem affine_peel_grad_pullback {d : ℕ}
    (g : Fin d → ℝ) (H M : Matrix (Fin d) (Fin d) ℝ) (c z : Fin d → ℝ) :
    quadGrad (Mᵀ *ᵥ (g - H *ᵥ c)) (Mᵀ * H * M) z =
      Mᵀ *ᵥ quadGrad g H (peel M c z) := by
  unfold quadGrad peel
  rw [mulVec_sub, mulVec_sub, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec]
  abel

/-! ## 5. Schur Marginal Envelope-Theorem Gradient & Grouped-Diagonal Log-Determinant Derivative -/

/-- Conditional quadratic log-density parameterized by a scalar core slice `t : ℝ`
(e.g. a coordinate slice or directional slice `u₀ + t • v`):
`ℓ(t, w) = ℓ₀(t) + g(t)ᵀ w - (1 / 2) wᵀ H(t) w`. -/
def quadCondAt {b : ℕ} (ℓ₀ : ℝ → ℝ) (g : ℝ → Fin b → ℝ)
    (H : ℝ → Matrix (Fin b) (Fin b) ℝ) (t : ℝ) (w : Fin b → ℝ) : ℝ :=
  ℓ₀ t + dotProduct (g t) w - (1 / 2 : ℝ) * dotProduct w (H t *ᵥ w)

/-- Partial derivative with respect to `t` of `quadCondAt ℓ₀ g H t w` holding `w` fixed. -/
theorem schur_quadCond_partial_hasDerivAt {b : ℕ}
    (ℓ₀ : ℝ → ℝ) (g : ℝ → Fin b → ℝ) (H : ℝ → Matrix (Fin b) (Fin b) ℝ)
    (ℓ₀' : ℝ) (g' : Fin b → ℝ) (H' : Matrix (Fin b) (Fin b) ℝ)
    (w : Fin b → ℝ) (t₀ : ℝ)
    (hℓ₀ : HasDerivAt ℓ₀ ℓ₀' t₀)
    (hg : ∀ i : Fin b, HasDerivAt (fun t => g t i) (g' i) t₀)
    (hH : ∀ i j : Fin b, HasDerivAt (fun t => H t i j) (H' i j) t₀) :
    HasDerivAt (fun t => quadCondAt ℓ₀ g H t w)
      (ℓ₀' + dotProduct g' w - (1 / 2 : ℝ) * dotProduct w (H' *ᵥ w)) t₀ := by
  have hlin : HasDerivAt (fun t => dotProduct (g t) w) (dotProduct g' w) t₀ := by
    have : (fun t => dotProduct (g t) w) = fun t => ∑ i : Fin b, g t i * w i := rfl
    rw [this]
    simpa [dotProduct] using
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b)))
        fun i _ => (hg i).mul_const (w i)
  have hquad : HasDerivAt (fun t => dotProduct w (H t *ᵥ w)) (dotProduct w (H' *ᵥ w)) t₀ := by
    have : (fun t => dotProduct w (H t *ᵥ w)) =
        fun t => ∑ i : Fin b, w i * ∑ j : Fin b, H t i j * w j := rfl
    rw [this]
    simpa [dotProduct, mulVec] using
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b))) fun i _ =>
        (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b)))
          fun j _ => (hH i j).mul_const (w j)).const_mul (w i)
  exact (hℓ₀.add hlin).sub (hquad.const_mul (1 / 2 : ℝ))

/-- Total directional derivative of `t ↦ quadCondAt ℓ₀ g H t (wStar t)` explicitly decomposing
into the partial derivative at `w = wStar t₀` plus the indirect term
`∇_w ℓ(t₀, wStar t₀)ᵀ wStar'(t₀) = (g t₀ - H t₀ *ᵥ wStar t₀)ᵀ wStar'(t₀)`. -/
theorem schur_quadCond_total_hasDerivAt {b : ℕ}
    (ℓ₀ : ℝ → ℝ) (g : ℝ → Fin b → ℝ) (H : ℝ → Matrix (Fin b) (Fin b) ℝ)
    (wStar : ℝ → Fin b → ℝ)
    (ℓ₀' : ℝ) (g' : Fin b → ℝ) (H' : Matrix (Fin b) (Fin b) ℝ)
    (wStar' : Fin b → ℝ) (t₀ : ℝ)
    (hH_symm : (H t₀)ᵀ = H t₀)
    (hℓ₀ : HasDerivAt ℓ₀ ℓ₀' t₀)
    (hg : ∀ i : Fin b, HasDerivAt (fun t => g t i) (g' i) t₀)
    (hH : ∀ i j : Fin b, HasDerivAt (fun t => H t i j) (H' i j) t₀)
    (hw : ∀ i : Fin b, HasDerivAt (fun t => wStar t i) (wStar' i) t₀) :
    HasDerivAt (fun t => quadCondAt ℓ₀ g H t (wStar t))
      ((ℓ₀' + dotProduct g' (wStar t₀) - (1 / 2 : ℝ) * dotProduct (wStar t₀) (H' *ᵥ wStar t₀)) +
        dotProduct (g t₀ - H t₀ *ᵥ wStar t₀) wStar') t₀ := by
  have hlin : HasDerivAt (fun t => dotProduct (g t) (wStar t))
      (dotProduct g' (wStar t₀) + dotProduct (g t₀) wStar') t₀ := by
    have : (fun t => dotProduct (g t) (wStar t)) = fun t => ∑ i : Fin b, g t i * wStar t i := rfl
    rw [this]
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b)))
      fun i _ => (hg i).fun_mul (hw i)
    convert hs using 1
    simp only [dotProduct, ← Finset.sum_add_distrib]
  have hquad : HasDerivAt (fun t => dotProduct (wStar t) (H t *ᵥ wStar t))
      (dotProduct wStar' (H t₀ *ᵥ wStar t₀) +
        dotProduct (wStar t₀) (H' *ᵥ wStar t₀) +
        dotProduct (wStar t₀) (H t₀ *ᵥ wStar')) t₀ := by
    have : (fun t => dotProduct (wStar t) (H t *ᵥ wStar t)) =
        fun t => ∑ i : Fin b, wStar t i * ∑ j : Fin b, H t i j * wStar t j := rfl
    rw [this]
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b))) fun i _ =>
      (hw i).fun_mul (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin b)))
        fun j _ => (hH i j).fun_mul (hw j))
    refine hs.congr_deriv ?_
    simp only [dotProduct, mulVec, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [add_assoc]
  have hraw := (hℓ₀.fun_add hlin).fun_sub (hquad.const_mul (1 / 2 : ℝ))
  have hsym : dotProduct wStar' (H t₀ *ᵥ wStar t₀) = dotProduct (wStar t₀) (H t₀ *ᵥ wStar') :=
    symm_dotProduct_mulVec_comm hH_symm wStar' (wStar t₀)
  refine hraw.congr_deriv ?_
  rw [sub_dotProduct, dotProduct_comm (H t₀ *ᵥ wStar t₀) wStar', hsym]
  ring

/-- Envelope-theorem cancellation for Schur marginalization (Astra review §1.4):
when `wStar t₀` satisfies conditional stationarity `g t₀ - H t₀ *ᵥ wStar t₀ = 0`,
the indirect term `∇_w ℓ(t₀, wStar t₀)ᵀ wStar'(t₀)` vanishes identically, so the total
directional derivative of `t ↦ ℓ(t, wStar t)` equals the partial derivative
`∂_t ℓ(t, w)|_{w = wStar t₀}`. -/
theorem schur_envelope_theorem {b : ℕ}
    (ℓ₀ : ℝ → ℝ) (g : ℝ → Fin b → ℝ) (H : ℝ → Matrix (Fin b) (Fin b) ℝ)
    (wStar : ℝ → Fin b → ℝ)
    (ℓ₀' : ℝ) (g' : Fin b → ℝ) (H' : Matrix (Fin b) (Fin b) ℝ)
    (wStar' : Fin b → ℝ) (t₀ : ℝ)
    (hH_symm : (H t₀)ᵀ = H t₀)
    (hstat : g t₀ - H t₀ *ᵥ wStar t₀ = 0)
    (hℓ₀ : HasDerivAt ℓ₀ ℓ₀' t₀)
    (hg : ∀ i : Fin b, HasDerivAt (fun t => g t i) (g' i) t₀)
    (hH : ∀ i j : Fin b, HasDerivAt (fun t => H t i j) (H' i j) t₀)
    (hw : ∀ i : Fin b, HasDerivAt (fun t => wStar t i) (wStar' i) t₀) :
    HasDerivAt (fun t => quadCondAt ℓ₀ g H t (wStar t))
      (ℓ₀' + dotProduct g' (wStar t₀) - (1 / 2 : ℝ) * dotProduct (wStar t₀) (H' *ᵥ wStar t₀)) t₀ ∧
    deriv (fun t => quadCondAt ℓ₀ g H t (wStar t)) t₀ =
      deriv (fun t => quadCondAt ℓ₀ g H t (wStar t₀)) t₀ := by
  have htot := schur_quadCond_total_hasDerivAt ℓ₀ g H wStar ℓ₀' g' H' wStar' t₀
    hH_symm hℓ₀ hg hH hw
  rw [hstat, zero_dotProduct, add_zero] at htot
  have hpart := schur_quadCond_partial_hasDerivAt ℓ₀ g H ℓ₀' g' H' (wStar t₀) t₀ hℓ₀ hg hH
  exact ⟨htot, by rw [htot.deriv, hpart.deriv]⟩

/-- Multiplicity (number of eliminated coordinates) assigned to precision group `grpIdx`. -/
def groupMult {b G : ℕ} (grp : Fin b → Fin G) (grpIdx : Fin G) : ℕ :=
  (Finset.univ.filter (fun i : Fin b => grp i = grpIdx)).card

/-- Determinant of a grouped equal-diagonal precision matrix equals `∏ g, (h g) ^ (groupMult g)`. -/
theorem grouped_diag_det_eq {b G : ℕ}
    (grp : Fin b → Fin G) (h : Fin G → ℝ) :
    (diagonal fun i : Fin b => h (grp i)).det = ∏ g : Fin G, (h g) ^ groupMult grp g := by
  rw [Matrix.det_diagonal]
  rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin G)))
    (g := grp) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun g _ => ?_
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin b => grp i = g), h (grp i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin b => grp i = g), h g :=
            Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = h g ^ groupMult grp g := by rw [Finset.prod_const]; rfl

/-- Exact grouped-diagonal log-determinant formula matching `schur.rs`:
`-(1 / 2) * log det(diag(h (grp i))) = -(1 / 2) * ∑ g, m_g * log(h g)`. -/
theorem grouped_diag_logDet_eq {b G : ℕ}
    (grp : Fin b → Fin G) (h : Fin G → ℝ) (hpos : ∀ g : Fin G, 0 < h g) :
    -(1 / 2 : ℝ) * Real.log (diagonal fun i : Fin b => h (grp i)).det =
      -(1 / 2 : ℝ) * ∑ g : Fin G, (groupMult grp g : ℝ) * Real.log (h g) := by
  rw [grouped_diag_det_eq,
    Real.log_prod fun g _ => pow_ne_zero _ (hpos g).ne']
  congr 1
  exact Finset.sum_congr rfl fun g _ => by rw [Real.log_pow]

/-- Exact derivative of `-(1 / 2) * log det H(t)` for a grouped equal-diagonal positive
precision matrix matching `schur.rs`:
`d/dt [-(1 / 2) * log det H(t)]|_{t₀} = -(1 / 2) * ∑ g, m_g * (h'_g / h_g(t₀))`. -/
theorem grouped_diag_neg_half_logDet_hasDerivAt {b G : ℕ}
    (grp : Fin b → Fin G) (h : Fin G → ℝ → ℝ) (h' : Fin G → ℝ) (t₀ : ℝ)
    (hpos : ∀ g : Fin G, 0 < h g t₀)
    (hh : ∀ g : Fin G, HasDerivAt (h g) (h' g) t₀) :
    HasDerivAt
      (fun t => -(1 / 2 : ℝ) * Real.log (diagonal fun i : Fin b => h (grp i) t).det)
      (-(1 / 2 : ℝ) * ∑ g : Fin G, (groupMult grp g : ℝ) * (h' g / h g t₀)) t₀ := by
  have hev_all : ∀ᶠ t in nhds t₀, ∀ g : Fin G, 0 < h g t := by
    rw [Filter.eventually_all]
    intro g
    exact (hh g).continuousAt.eventually (lt_mem_nhds (hpos g))
  have heq : (fun t => -(1 / 2 : ℝ) * Real.log (diagonal fun i : Fin b => h (grp i) t).det)
      =ᶠ[nhds t₀]
      (fun t => -(1 / 2 : ℝ) * ∑ g : Fin G, (groupMult grp g : ℝ) * Real.log (h g t)) := by
    filter_upwards [hev_all] with t ht
    exact grouped_diag_logDet_eq grp (fun g => h g t) ht
  have hsum : HasDerivAt
      (fun t => ∑ g : Fin G, (groupMult grp g : ℝ) * Real.log (h g t))
      (∑ g : Fin G, (groupMult grp g : ℝ) * (h' g / h g t₀)) t₀ :=
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin G))) fun g _ =>
      ((hh g).log (hpos g).ne').const_mul (groupMult grp g : ℝ)
  exact (hsum.const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq heq

/-- Combined Schur marginal gradient for grouped equal-diagonal precision matching `schur.rs`
(`eval_symbolic_diag_fast`):
`d/dt [ℓ(t, w*(t)) + (b / 2) log(2π) - (1 / 2) log det H(t)] =
   ∂_t ℓ(t, w)|_{w = w*(t₀)} - (1 / 2) ∑_g m_g (h'_g / h_g(t₀))`. -/
theorem schur_grouped_diag_marginal_hasDerivAt {b G : ℕ}
    (ℓ₀ : ℝ → ℝ) (g : ℝ → Fin b → ℝ) (grp : Fin b → Fin G)
    (h : Fin G → ℝ → ℝ) (wStar : ℝ → Fin b → ℝ)
    (ℓ₀' : ℝ) (g' : Fin b → ℝ) (h' : Fin G → ℝ) (wStar' : Fin b → ℝ) (t₀ : ℝ)
    (hpos : ∀ grpIdx : Fin G, 0 < h grpIdx t₀)
    (hstat : g t₀ - (diagonal fun i : Fin b => h (grp i) t₀) *ᵥ wStar t₀ = 0)
    (hℓ₀ : HasDerivAt ℓ₀ ℓ₀' t₀)
    (hg : ∀ i : Fin b, HasDerivAt (fun t => g t i) (g' i) t₀)
    (hh : ∀ grpIdx : Fin G, HasDerivAt (h grpIdx) (h' grpIdx) t₀)
    (hw : ∀ i : Fin b, HasDerivAt (fun t => wStar t i) (wStar' i) t₀) :
    let H : ℝ → Matrix (Fin b) (Fin b) ℝ := fun t => diagonal fun i : Fin b => h (grp i) t
    let H' : Matrix (Fin b) (Fin b) ℝ := diagonal fun i : Fin b => h' (grp i)
    HasDerivAt
      (fun t => quadCondAt ℓ₀ g H t (wStar t) + ((b : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (H t).det)
      ((ℓ₀' + dotProduct g' (wStar t₀) - (1 / 2 : ℝ) * dotProduct (wStar t₀) (H' *ᵥ wStar t₀)) -
        (1 / 2 : ℝ) * ∑ grpIdx : Fin G, (groupMult grp grpIdx : ℝ) * (h' grpIdx / h grpIdx t₀))
      t₀ := by
  dsimp only
  have hH_deriv : ∀ i j : Fin b,
      HasDerivAt (fun t => diagonal (fun k : Fin b => h (grp k) t) i j)
        (diagonal (fun k : Fin b => h' (grp k)) i j) t₀ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using hh (grp i)
    · simpa [Matrix.diagonal_apply_ne _ hij] using hasDerivAt_const t₀ (0 : ℝ)
  have henv := (schur_envelope_theorem ℓ₀ g
    (fun t => diagonal fun k : Fin b => h (grp k) t) wStar
    ℓ₀' g' (diagonal fun k : Fin b => h' (grp k)) wStar' t₀
    (Matrix.diagonal_transpose _) hstat hℓ₀ hg hH_deriv hw).1
  have hlog := grouped_diag_neg_half_logDet_hasDerivAt grp h h' t₀ hpos hh
  have hcomb := (henv.add_const (((b : ℝ) / 2) * Real.log (2 * Real.pi))).fun_add hlog
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · ring
  · ring

end Cascade.Transforms.SchurCollapseV06

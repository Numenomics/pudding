import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Statement-only comparator challenge for `Cascade.Transforms.SchurCollapseV06`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because Lean v4.37.0 computes a different
`ReducibilityHints.regular` height for `peel` under `module` (`22` vs `23`),
causing `lake comparator`'s strict `ConstantInfo` equality check to reject it.
-/

noncomputable section
open Matrix
open scoped BigOperators
namespace Cascade.Transforms.SchurCollapseV06

def condQuad {d : ℕ} (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θ : Fin d → ℝ) : ℝ :=
  c₀ + dotProduct g (θ - θ₀) - (1 / 2 : ℝ) * dotProduct (θ - θ₀) (H *ᵥ (θ - θ₀))

theorem stabilized_schur_quadratic_decomp {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar θ : Fin d → ℝ)
    (hH : Hᵀ = H) (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θ =
      condQuad c₀ g H θ₀ θStar -
        (1 / 2 : ℝ) * dotProduct (θ - θStar) (H *ᵥ (θ - θStar)) := by
  sorry

theorem stabilized_schur_mode_identity {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar : Fin d → ℝ)
    (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θStar = c₀ + (1 / 2 : ℝ) * dotProduct g (θStar - θ₀) := by
  sorry

theorem stabilized_schur_quadratic_at_mode {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (θ₀ θStar θ : Fin d → ℝ)
    (hH : Hᵀ = H) (hstar : H *ᵥ (θStar - θ₀) = g) :
    condQuad c₀ g H θ₀ θ =
      c₀ + (1 / 2 : ℝ) * dotProduct g (θStar - θ₀) -
        (1 / 2 : ℝ) * dotProduct (θ - θStar) (H *ᵥ (θ - θStar)) := by
  sorry

theorem cholesky_det_sq {d : ℕ}
    (H L : Matrix (Fin d) (Fin d) ℝ)
    (hL_tri : ∀ i j, i < j → L i j = 0)
    (hL_pos : ∀ i, 0 < L i i)
    (hH : H = L * Lᵀ) :
    H.det = (∏ i, L i i) ^ 2 ∧ 0 < H.det := by
  sorry

theorem cholesky_log_det {d : ℕ}
    (H L : Matrix (Fin d) (Fin d) ℝ)
    (hL_tri : ∀ i j, i < j → L i j = 0)
    (hL_pos : ∀ i, 0 < L i i)
    (hH : H = L * Lᵀ) :
    Real.log H.det = 2 * ∑ i, Real.log (L i i) := by
  sorry

def schurComplement {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A - B * D⁻¹ * Bᵀ

theorem schur_block_quadratic_decomp {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hD : Dᵀ = D) (hD_unit : IsUnit D.det) :
    dotProduct (Sum.elim u v) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u v) =
      dotProduct u (schurComplement A B D *ᵥ u) +
        dotProduct (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u)) (D *ᵥ (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u))) := by
  sorry

theorem schur_block_at_opt {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → ℝ)
    (hD : Dᵀ = D) (hD_unit : IsUnit D.det) :
    let vStar := -(D⁻¹ *ᵥ (Bᵀ *ᵥ u))
    dotProduct (Sum.elim u vStar) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u vStar) =
      dotProduct u (schurComplement A B D *ᵥ u) := by
  sorry

def IsCprColoring {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K) : Prop :=
  ∀ i j₁ j₂, j₁ ≠ j₂ → H i j₁ ≠ 0 → H i j₂ ≠ 0 → color j₁ ≠ color j₂

def colorVec {d K : ℕ} (color : Fin d → Fin K) (c : Fin K) : Fin d → ℝ :=
  fun j => if color j = c then 1 else 0

theorem cpr_hvp_recovers_entry {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hcol : IsCprColoring H color)
    (i j : Fin d) (hnz : H i j ≠ 0) :
    (H *ᵥ colorVec color (color j)) i = H i j := by
  sorry

theorem isCprColoring_of_dist2_symm {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hH : Hᵀ = H)
    (hdist2 : ∀ j₁ j₂, j₁ ≠ j₂ → (∃ i, H j₁ i ≠ 0 ∧ H j₂ i ≠ 0) → color j₁ ≠ color j₂) :
    IsCprColoring H color := by
  sorry

theorem diagonal_block_single_hvp {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ)
    (hdiag : ∀ i j, i ≠ j → H i j = 0) :
    IsCprColoring H (fun _ => (0 : Fin 1)) ∧
      ∀ i, (H *ᵥ fun _ => (1 : ℝ)) i = H i i := by
  sorry

def quadPotential {d : ℕ} (c : ℝ) (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  c + dotProduct b x - (1 / 2 : ℝ) * dotProduct x (H *ᵥ x)

def quadGrad {d : ℕ} (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  b - H *ᵥ x

theorem quadratic_grad_diff_recovers_hessian {d : ℕ}
    (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (i j : Fin d) :
    -(quadGrad b H (x₀ + Pi.single j (1 : ℝ)) - quadGrad b H x₀) i = H i j := by
  sorry

theorem quadratic_trapezoidal_identity {d : ℕ}
    (c : ℝ) (b : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : Hᵀ = H) (x x₀ : Fin d → ℝ) :
    quadPotential c b H x - quadPotential c b H x₀ =
      (1 / 2 : ℝ) * dotProduct (quadGrad b H x + quadGrad b H x₀) (x - x₀) := by
  sorry

def trapezoidalResidual {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → Fin d → ℝ)
    (x x₀ : Fin d → ℝ) : ℝ :=
  f x - f x₀ - (1 / 2 : ℝ) * dotProduct (grad x + grad x₀) (x - x₀)

def peel {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c z : Fin d → ℝ) : Fin d → ℝ :=
  M *ᵥ z + c

def unpeel {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c w : Fin d → ℝ) : Fin d → ℝ :=
  M⁻¹ *ᵥ (w - c)

theorem affine_peel_bijective {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (hM : IsUnit M.det) :
    Function.Bijective (peel M c) := by
  sorry

theorem affine_peel_det_scaling {d : ℕ}
    (H M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * H * M).det = M.det ^ 2 * H.det := by
  sorry

theorem affine_peel_preserves_quadratic {d : ℕ}
    (c₀ : ℝ) (g : Fin d → ℝ) (H M : Matrix (Fin d) (Fin d) ℝ)
    (c z : Fin d → ℝ) (hH : Hᵀ = H) :
    quadPotential c₀ g H (peel M c z) =
      quadPotential (quadPotential c₀ g H c) (Mᵀ *ᵥ (g - H *ᵥ c)) (Mᵀ * H * M) z := by
  sorry
end Cascade.Transforms.SchurCollapseV06

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic

/-!
# Cascade v0.8 Envelope & Symmetry-Derived Plate-Shared Block Metric

Formally verifies the three mathematical pillars of the Cascade v0.8 envelope and symmetry-metric
upgrades:

1. **Signed-block Reynolds averaging (`S_H ⋉ (Z/2)^H`):**
   For a block matrix `M` indexed by `Fin H × Fin m` (`H ≥ 1` hidden units of size `m`),
   averaging over the sign-flip subgroup `(Z/2)^H` zeroes every off-diagonal block (`a ≠ b`)
   while preserving every diagonal block (`a = b`). Subsequently averaging over the block
   permutation group `S_H` sets every diagonal block to the common average
   `M̄ = H⁻¹ ∑_h M_{hh}`. If every diagonal block `M_{hh}` is symmetric strictly positive
   definite, then `M̄` is symmetric SPD and `plateBlockDiag M̄ = I_H ⊗ M̄` is symmetric SPD
   and exactly invariant under all signed block permutations `Q ∈ S_H ⋉ (Z/2)^H`.

2. **Cholesky precision-inversion & exact Hessian whitening (`try_exact_hessian_whitening`):**
   If `P = L_P L_Pᵀ` with invertible `L_P`, then `S = L_P⁻ᵀ L_P⁻¹` is the exact symmetric SPD
   inverse `P⁻¹`. Any factor `L` with `S = L Lᵀ` satisfies `Lᵀ P L = I` (exact whitening),
   and a single Newton step `x₀ + S g(x₀)` recovers the exact Gaussian mode `μ`.

3. **Overflow-free integer gate soundness (`v06_row_exact_hessian_affordable` &
   `v06_cond_gauss_affordable`):**
   Proves exact equivalence of the overflow-free `u64` predicates to
   `1 ≤ dim ≤ maxDim ∧ 2 * dim + 128 ≤ warmLeft` and
   `2 ≤ dim ≤ 256 ∧ 80 + 6 * dim ≤ warmLeft / 4`, together with monotonicity and budget bounds.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Transforms.CascadeV08EnvelopeAndSymBlock

/-! ## 1. Signed-block Reynolds averaging (`S_H ⋉ (Z/2)^H`) -/

/-- Sign factor `±1` associated with a boolean flip bit. -/
def signVal (b : Bool) : ℝ := if b then -1 else 1

theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num [signVal]

theorem signVal_xor (a b : Bool) : signVal (xor a b) = signVal a * signVal b := by
  cases a <;> cases b <;> norm_num [signVal]

/-- Diagonal sign-flip matrix acting uniformly as `±I_m` on each of the `H` blocks. -/
def signFlipMat {H m : ℕ} (σ : Fin H → Bool) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  Matrix.diagonal fun p => signVal (σ p.1)

theorem signFlipMat_transpose {H m : ℕ} (σ : Fin H → Bool) :
    (signFlipMat (m := m) σ).transpose = signFlipMat σ := by
  simp [signFlipMat]

theorem signFlipMat_orthogonal {H m : ℕ} (σ : Fin H → Bool) :
    signFlipMat (m := m) σ * (signFlipMat (m := m) σ).transpose = 1 := by
  rw [signFlipMat_transpose]
  ext p q
  simp only [signFlipMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp [signVal_mul_self]
  · simp [h]

theorem signFlipMat_conj_entry {H m : ℕ} (σ : Fin H → Bool)
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) (p q : Fin H × Fin m) :
    (signFlipMat (m := m) σ * M * (signFlipMat (m := m) σ).transpose) p q =
      signVal (σ p.1) * signVal (σ q.1) * M p q := by
  rw [signFlipMat_transpose]
  simp only [signFlipMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Reynolds average over the sign-flip subgroup `(Z/2)^H`. -/
def signFlipAvg {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  ((Fintype.card (Fin H → Bool) : ℝ)⁻¹) •
    ∑ σ : Fin H → Bool, signFlipMat (m := m) σ * M * (signFlipMat (m := m) σ).transpose

/-- Averaging over `(Z/2)^H` zeroes every off-diagonal block `a ≠ b`. -/
theorem signFlipAvg_offDiag_zero {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ)
    {a b : Fin H} (hab : a ≠ b) (r s : Fin m) :
    signFlipAvg M (a, r) (b, s) = 0 := by
  classical
  unfold signFlipAvg
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hrew :
      (∑ σ : Fin H → Bool,
        (signFlipMat (m := m) σ * M * (signFlipMat (m := m) σ).transpose) (a, r) (b, s)) =
      ∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s) :=
    Finset.sum_congr rfl fun σ _ => signFlipMat_conj_entry σ M (a, r) (b, s)
  rw [hrew]
  have hsum :
      ∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s) = 0 := by
    let flipA : Equiv.Perm (Fin H → Bool) :=
      { toFun := fun σ => Function.update σ a (!σ a)
        invFun := fun σ => Function.update σ a (!σ a)
        left_inv := fun σ => by
          funext k
          by_cases hk : k = a
          · subst hk; simp
          · simp [hk]
        right_inv := fun σ => by
          funext k
          by_cases hk : k = a
          · subst hk; simp
          · simp [hk] }
    have hneg :
        ∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s) =
          -∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s) := by
      calc ∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s)
          = ∑ σ : Fin H → Bool,
              signVal ((flipA σ) a) * signVal ((flipA σ) b) * M (a, r) (b, s) :=
              (Equiv.sum_comp flipA _).symm
        _ = ∑ σ : Fin H → Bool, -(signVal (σ a) * signVal (σ b) * M (a, r) (b, s)) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hba : b ≠ a := hab.symm
              simp only [flipA, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hba,
                signVal_not]
              ring
        _ = -∑ σ : Fin H → Bool, signVal (σ a) * signVal (σ b) * M (a, r) (b, s) := by
              rw [Finset.sum_neg_distrib]
    linarith
  rw [hsum, mul_zero]

/-- Averaging over `(Z/2)^H` preserves every diagonal block `a = b`. -/
theorem signFlipAvg_diag_eq {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ)
    (a : Fin H) (r s : Fin m) :
    signFlipAvg M (a, r) (a, s) = M (a, r) (a, s) := by
  unfold signFlipAvg
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hrew :
      (∑ σ : Fin H → Bool,
        (signFlipMat (m := m) σ * M * (signFlipMat (m := m) σ).transpose) (a, r) (a, s)) =
      ∑ _σ : Fin H → Bool, M (a, r) (a, s) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [signFlipMat_conj_entry, signVal_mul_self, one_mul]
  rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin H → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Block-permutation matrix acting on `Fin H × Fin m` by permuting the `H` blocks while
preserving intra-block coordinate order. -/
def blockPermMat {H m : ℕ} (π : Equiv.Perm (Fin H)) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  Matrix.of fun p q => if π.symm p.1 = q.1 ∧ p.2 = q.2 then 1 else 0

theorem blockPermMat_mulVec_entry {H m : ℕ} (π : Equiv.Perm (Fin H))
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) (p q : Fin H × Fin m) :
    (blockPermMat (m := m) π * M) p q = M (π.symm p.1, p.2) q := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (π.symm p.1, p.2)]
  · simp [blockPermMat]
  · intro x _ hx
    have hne : ¬(π.symm p.1 = x.1 ∧ p.2 = x.2) := by
      intro ⟨h1, h2⟩
      exact hx (Prod.ext h1.symm h2.symm)
    simp [blockPermMat, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockPermMat_conj_entry {H m : ℕ} (π : Equiv.Perm (Fin H))
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) (p q : Fin H × Fin m) :
    (blockPermMat (m := m) π * M * (blockPermMat (m := m) π).transpose) p q =
      M (π.symm p.1, p.2) (π.symm q.1, q.2) := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (π.symm q.1, q.2)]
  · rw [blockPermMat_mulVec_entry]
    simp [blockPermMat]
  · intro x _ hx
    have hne : ¬(π.symm q.1 = x.1 ∧ q.2 = x.2) := by
      intro ⟨h1, h2⟩
      exact hx (Prod.ext h1.symm h2.symm)
    simp [blockPermMat, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockPermMat_orthogonal {H m : ℕ} (π : Equiv.Perm (Fin H)) :
    blockPermMat (m := m) π * (blockPermMat (m := m) π).transpose = 1 := by
  ext ⟨a, r⟩ ⟨b, s⟩
  have h := blockPermMat_conj_entry (m := m) π
    (1 : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) (a, r) (b, s)
  rw [Matrix.mul_one] at h
  rw [h]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : r = s <;> simp [h2]
  · have hne : π.symm a ≠ π.symm b := fun heq => h1 (π.symm.injective heq)
    simp [h1, hne]

/-- Signed block-permutation matrix representing `(π, σ) ∈ S_H ⋉ (Z/2)^H`. -/
def signedBlockMat {H m : ℕ} (π : Equiv.Perm (Fin H)) (σ : Fin H → Bool) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  blockPermMat (m := m) π * signFlipMat (m := m) σ

theorem signedBlockMat_orthogonal {H m : ℕ} (π : Equiv.Perm (Fin H)) (σ : Fin H → Bool) :
    signedBlockMat (m := m) π σ * (signedBlockMat (m := m) π σ).transpose = 1 := by
  unfold signedBlockMat
  rw [Matrix.transpose_mul]
  calc blockPermMat π * signFlipMat σ * ((signFlipMat σ).transpose * (blockPermMat π).transpose)
      = blockPermMat π * (signFlipMat σ * (signFlipMat σ).transpose) *
          (blockPermMat π).transpose := by simp only [Matrix.mul_assoc]
    _ = blockPermMat π * 1 * (blockPermMat π).transpose := by rw [signFlipMat_orthogonal]
    _ = blockPermMat π * (blockPermMat π).transpose := by rw [Matrix.mul_one]
    _ = 1 := blockPermMat_orthogonal π

/-- Reynolds average over the block permutation group `S_H`. -/
def blockPermAvg {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin H)) : ℝ)⁻¹) •
    ∑ π : Equiv.Perm (Fin H), blockPermMat (m := m) π * M * (blockPermMat (m := m) π).transpose

/-- Full Reynolds average over `S_H ⋉ (Z/2)^H`. -/
def signedBlockAvg {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin H) × (Fin H → Bool)) : ℝ)⁻¹) •
    ∑ g : Equiv.Perm (Fin H) × (Fin H → Bool),
      signedBlockMat (m := m) g.1 g.2 * M * (signedBlockMat (m := m) g.1 g.2).transpose

/-- Diagonal `m × m` block `M_{hh}` of a block matrix `M`. -/
def diagBlock {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) (h : Fin H) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => M (h, r) (h, s)

/-- Common average `m × m` diagonal block `M̄ = H⁻¹ ∑_h M_{hh}`. -/
def avgDiagBlock {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => (H : ℝ)⁻¹ * ∑ h : Fin H, M (h, r) (h, s)

/-- Plate-shared block-diagonal matrix `I_H ⊗ B = diag(B, …, B)`. -/
def plateBlockDiag {H m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then B p.2 q.2 else 0

/-- Helper: averaging a function of `π⁻¹ a` over all `π ∈ S_H` equals the uniform average over
`h : Fin H`. -/
private theorem sum_perm_symm_apply {H : ℕ} (hH : 0 < H) (f : Fin H → ℝ) (a : Fin H) :
    ((Fintype.card (Equiv.Perm (Fin H)) : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin H), f (π.symm a) =
      (H : ℝ)⁻¹ * ∑ h : Fin H, f h := by
  classical
  have hconst : ∀ b : Fin H,
      ∑ π : Equiv.Perm (Fin H), f (π.symm b) = ∑ π : Equiv.Perm (Fin H), f (π.symm a) := by
    intro b
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Equiv.Perm.mul_def]
  have hdouble :
      (H : ℝ) * ∑ π : Equiv.Perm (Fin H), f (π.symm a) =
        (Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ∑ h : Fin H, f h := by
    calc (H : ℝ) * ∑ π : Equiv.Perm (Fin H), f (π.symm a)
        = ∑ _b : Fin H, ∑ π : Equiv.Perm (Fin H), f (π.symm a) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ b : Fin H, ∑ π : Equiv.Perm (Fin H), f (π.symm b) := by
            refine Finset.sum_congr rfl fun b _ => (hconst b).symm
      _ = ∑ π : Equiv.Perm (Fin H), ∑ b : Fin H, f (π.symm b) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin H), ∑ h : Fin H, f h := by
            refine Finset.sum_congr rfl fun π _ => Equiv.sum_comp π.symm f
      _ = (Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ∑ h : Fin H, f h := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH)
  have hP_ne : (Fintype.card (Equiv.Perm (Fin H)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hP_ne
  apply mul_left_cancel₀ hH_ne
  calc (H : ℝ) * ((Fintype.card (Equiv.Perm (Fin H)) : ℝ) *
          ((Fintype.card (Equiv.Perm (Fin H)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin H), f (π.symm a)))
      = (H : ℝ) * (((Fintype.card (Equiv.Perm (Fin H)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin H)) : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin H), f (π.symm a)) := by
          ring
    _ = (H : ℝ) * ∑ π : Equiv.Perm (Fin H), f (π.symm a) := by
          rw [mul_inv_cancel₀ hP_ne, one_mul]
    _ = (Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ∑ h : Fin H, f h := hdouble
    _ = (H : ℝ) * ((Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ((H : ℝ)⁻¹ * ∑ h : Fin H, f h)) := by
          have : (H : ℝ) * (H : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hH_ne
          calc (Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ∑ h : Fin H, f h
              = ((H : ℝ) * (H : ℝ)⁻¹) *
                  ((Fintype.card (Equiv.Perm (Fin H)) : ℝ) * ∑ h : Fin H, f h) := by
                  rw [this, one_mul]
            _ = (H : ℝ) * ((Fintype.card (Equiv.Perm (Fin H)) : ℝ) *
                  ((H : ℝ)⁻¹ * ∑ h : Fin H, f h)) := by ring

/-- Averaging `signFlipAvg M` over `S_H` produces the exact plate-shared block-diagonal matrix
`diag(M̄, …, M̄)` with `M̄ = H⁻¹ ∑_h M_{hh}`. -/
theorem blockPermAvg_signFlipAvg_eq_plateBlockDiag {H m : ℕ} (hH : 0 < H)
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    blockPermAvg (signFlipAvg M) = plateBlockDiag (avgDiagBlock M) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  unfold blockPermAvg plateBlockDiag avgDiagBlock
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.of_apply]
  have hrew :
      (∑ π : Equiv.Perm (Fin H),
        (blockPermMat (m := m) π * signFlipAvg M * (blockPermMat (m := m) π).transpose)
          (a, r) (b, s)) =
      ∑ π : Equiv.Perm (Fin H), signFlipAvg M (π.symm a, r) (π.symm b, s) :=
    Finset.sum_congr rfl fun π _ => blockPermMat_conj_entry π (signFlipAvg M) (a, r) (b, s)
  rw [hrew]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have hdiag : ∀ π : Equiv.Perm (Fin H),
        signFlipAvg M (π.symm a, r) (π.symm a, s) = M (π.symm a, r) (π.symm a, s) :=
      fun π => signFlipAvg_diag_eq M (π.symm a) r s
    simp only [hdiag]
    exact sum_perm_symm_apply hH (fun h => M (h, r) (h, s)) a
  · simp only [hab, ite_false]
    have hoff : ∀ π : Equiv.Perm (Fin H),
        signFlipAvg M (π.symm a, r) (π.symm b, s) = 0 := fun π =>
      signFlipAvg_offDiag_zero M (fun h => hab (π.symm.injective h)) r s
    simp [hoff]

/-- The full Reynolds average over `S_H ⋉ (Z/2)^H` equals the sequential average
`blockPermAvg (signFlipAvg M)` and therefore equals `plateBlockDiag (avgDiagBlock M)`. -/
theorem signedBlockAvg_eq_plateBlockDiag {H m : ℕ} (hH : 0 < H)
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ) :
    signedBlockAvg M = plateBlockDiag (avgDiagBlock M) := by
  rw [← blockPermAvg_signFlipAvg_eq_plateBlockDiag hH M]
  unfold signedBlockAvg blockPermAvg signFlipAvg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  have hmat : ∀ π : Equiv.Perm (Fin H),
      blockPermMat (m := m) π *
        (((Fintype.card (Fin H → Bool) : ℝ)⁻¹) •
          ∑ σ : Fin H → Bool, signFlipMat (m := m) σ * M * (signFlipMat (m := m) σ).transpose) *
        (blockPermMat (m := m) π).transpose =
      ((Fintype.card (Fin H → Bool) : ℝ)⁻¹) •
        ∑ σ : Fin H → Bool,
          signedBlockMat (m := m) π σ * M * (signedBlockMat (m := m) π σ).transpose := by
    intro π
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold signedBlockMat
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hmat, ← Finset.smul_sum, smul_smul]

/-- If every diagonal block `M_{hh}` is symmetric, then the average block `M̄` is symmetric. -/
theorem avgDiagBlock_isSymm {H m : ℕ} (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ)
    (hsym : ∀ h : Fin H, (diagBlock M h).IsSymm) :
    (avgDiagBlock M).IsSymm := by
  ext r s
  unfold avgDiagBlock
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have hh := congrFun (congrFun (hsym h) r) s
  simpa [diagBlock, Matrix.transpose_apply] using hh

/-- If every diagonal block `M_{hh}` is strictly positive definite, then the average block
`M̄` is strictly positive definite. -/
theorem avgDiagBlock_posDef {H m : ℕ} (hH : 0 < H)
    (M : Matrix (Fin H × Fin m) (Fin H × Fin m) ℝ)
    (hpd : ∀ h : Fin H, ∀ v : Fin m → ℝ, v ≠ 0 →
      0 < dotProduct v ((diagBlock M h).mulVec v))
    (v : Fin m → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((avgDiagBlock M).mulVec v) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnonempty : (Finset.univ : Finset (Fin H)).Nonempty :=
    ⟨⟨0, hH⟩, Finset.mem_univ _⟩
  have hexpand :
      dotProduct v ((avgDiagBlock M).mulVec v) =
        (H : ℝ)⁻¹ * ∑ h : Fin H, dotProduct v ((diagBlock M h).mulVec v) := by
    calc dotProduct v ((avgDiagBlock M).mulVec v)
        = ∑ r : Fin m, v r * ∑ s : Fin m, ((H : ℝ)⁻¹ * ∑ h : Fin H, M (h, r) (h, s)) * v s := by
            rfl
      _ = ∑ r : Fin m, ∑ s : Fin m, ∑ h : Fin H, (H : ℝ)⁻¹ * (v r * (M (h, r) (h, s) * v s)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            ring
      _ = ∑ r : Fin m, ∑ h : Fin H, ∑ s : Fin m, (H : ℝ)⁻¹ * (v r * (M (h, r) (h, s) * v s)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ h : Fin H, ∑ r : Fin m, ∑ s : Fin m, (H : ℝ)⁻¹ * (v r * (M (h, r) (h, s) * v s)) :=
            Finset.sum_comm
      _ = (H : ℝ)⁻¹ * ∑ h : Fin H, dotProduct v ((diagBlock M h).mulVec v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            simp only [dotProduct, Matrix.mulVec, diagBlock, Matrix.of_apply, Finset.mul_sum]
  rw [hexpand]
  exact mul_pos (inv_pos.mpr hH_pos)
    (Finset.sum_pos (fun h _ => hpd h v hv) hnonempty)

/-- `plateBlockDiag B` is symmetric whenever `B` is symmetric. -/
theorem plateBlockDiag_isSymm {H m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm) :
    (plateBlockDiag (H := H) B).IsSymm := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.transpose_apply, plateBlockDiag, Matrix.of_apply]
  by_cases h : b = a
  · subst h
    simp only [ite_true]
    exact congrFun (congrFun hB r) s
  · have h' : a ≠ b := Ne.symm h
    simp [h, h']

/-- `plateBlockDiag B` is strictly positive definite whenever `B` is strictly positive definite. -/
theorem plateBlockDiag_posDef {H m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ u : Fin m → ℝ, u ≠ 0 → 0 < dotProduct u (B.mulVec u))
    (v : Fin H × Fin m → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((plateBlockDiag B).mulVec v) := by
  classical
  have hsum :
      dotProduct v ((plateBlockDiag B).mulVec v) =
        ∑ h : Fin H, dotProduct (fun r => v (h, r)) (B.mulVec (fun r => v (h, r))) := by
    simp only [dotProduct, Matrix.mulVec, plateBlockDiag, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single h]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hm
      exact absurd (Finset.mem_univ h) hm
  rw [hsum]
  have hex : ∃ h₀ : Fin H, (fun r => v (h₀, r)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    funext ⟨h, r⟩
    exact congrFun (hall h) r
  obtain ⟨h₀, hh₀⟩ := hex
  have hnonneg : ∀ h : Fin H,
      0 ≤ dotProduct (fun r => v (h, r)) (B.mulVec (fun r => v (h, r))) := by
    intro h
    by_cases hz : (fun r => v (h, r)) = 0
    · simp [hz]
    · exact le_of_lt (hB _ hz)
  have hpos : 0 < dotProduct (fun r => v (h₀, r)) (B.mulVec (fun r => v (h₀, r))) := hB _ hh₀
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun h _ => hnonneg h) (Finset.mem_univ h₀))

/-- `plateBlockDiag B` is invariant under every signed block permutation `Q ∈ S_H ⋉ (Z/2)^H`. -/
theorem plateBlockDiag_signedBlock_invariant {H m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (π : Equiv.Perm (Fin H)) (σ : Fin H → Bool) :
    signedBlockMat (m := m) π σ * plateBlockDiag B * (signedBlockMat (m := m) π σ).transpose =
      plateBlockDiag B := by
  unfold signedBlockMat
  rw [Matrix.transpose_mul]
  have h1 : signFlipMat (m := m) σ * plateBlockDiag B * (signFlipMat (m := m) σ).transpose =
      plateBlockDiag B := by
    ext ⟨a, r⟩ ⟨b, s⟩
    rw [signFlipMat_conj_entry]
    unfold plateBlockDiag
    simp only [Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp [signVal_mul_self]
    · simp [hab]
  calc blockPermMat π * signFlipMat σ * plateBlockDiag B *
          ((signFlipMat σ).transpose * (blockPermMat π).transpose)
      = blockPermMat π * (signFlipMat σ * plateBlockDiag B * (signFlipMat σ).transpose) *
          (blockPermMat π).transpose := by simp only [Matrix.mul_assoc]
    _ = blockPermMat π * plateBlockDiag B * (blockPermMat π).transpose := by rw [h1]
    _ = plateBlockDiag B := by
          ext ⟨a, r⟩ ⟨b, s⟩
          rw [blockPermMat_conj_entry]
          unfold plateBlockDiag
          simp only [Matrix.of_apply]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
            simp [hab, hne]

/-! ## 2. Cholesky precision inversion & exact Hessian whitening -/

/-- If `P = L_P L_Pᵀ` and `L_P * L_P_inv = 1`, then `S = L_P_invᵀ * L_P_inv` is the exact
two-sided matrix inverse of `P`. -/
theorem cholesky_precision_inv_mul_eq_one {d : ℕ}
    (P L_P L_P_inv : Matrix (Fin d) (Fin d) ℝ)
    (hP : P = L_P * L_P.transpose) (hinv : L_P * L_P_inv = 1) :
    P * (L_P_inv.transpose * L_P_inv) = 1 ∧ (L_P_inv.transpose * L_P_inv) * P = 1 := by
  have hinv_t : L_P_inv.transpose * L_P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hinv_l : L_P_inv * L_P = 1 := mul_eq_one_comm.mp hinv
  have hinv_tl : L_P.transpose * L_P_inv.transpose = 1 := mul_eq_one_comm.mp hinv_t
  constructor
  · rw [hP]
    calc L_P * L_P.transpose * (L_P_inv.transpose * L_P_inv)
        = L_P * (L_P.transpose * L_P_inv.transpose) * L_P_inv := by simp only [Matrix.mul_assoc]
      _ = L_P * 1 * L_P_inv := by rw [hinv_tl]
      _ = L_P * L_P_inv := by rw [Matrix.mul_one]
      _ = 1 := hinv
  · rw [hP]
    calc L_P_inv.transpose * L_P_inv * (L_P * L_P.transpose)
        = L_P_inv.transpose * (L_P_inv * L_P) * L_P.transpose := by simp only [Matrix.mul_assoc]
      _ = L_P_inv.transpose * 1 * L_P.transpose := by rw [hinv_l]
      _ = L_P_inv.transpose * L_P.transpose := by rw [Matrix.mul_one]
      _ = 1 := hinv_t

/-- `S = L_P_invᵀ * L_P_inv` is symmetric and strictly positive definite whenever
`L_P * L_P_inv = 1`. -/
theorem cholesky_precision_inv_symm_posDef {d : ℕ}
    (L_P L_P_inv : Matrix (Fin d) (Fin d) ℝ) (hinv : L_P * L_P_inv = 1) :
    (L_P_inv.transpose * L_P_inv).IsSymm ∧
      ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v ((L_P_inv.transpose * L_P_inv).mulVec v) := by
  constructor
  · show (L_P_inv.transpose * L_P_inv).transpose = L_P_inv.transpose * L_P_inv
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro v hv
    have hne : L_P_inv.mulVec v ≠ 0 := by
      intro hzero
      apply hv
      calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (L_P * L_P_inv).mulVec v := by rw [hinv]
        _ = L_P.mulVec (L_P_inv.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    have hquad :
        dotProduct v ((L_P_inv.transpose * L_P_inv).mulVec v) =
          dotProduct (L_P_inv.mulVec v) (L_P_inv.mulVec v) := by
      calc dotProduct v ((L_P_inv.transpose * L_P_inv).mulVec v)
          = dotProduct v (L_P_inv.transpose.mulVec (L_P_inv.mulVec v)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct (Matrix.vecMul v L_P_inv.transpose) (L_P_inv.mulVec v) := by
              rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (L_P_inv.mulVec v) (L_P_inv.mulVec v) := by
              rw [Matrix.vecMul_transpose]
    rw [hquad]
    unfold dotProduct
    have hex : ∃ i : Fin d, L_P_inv.mulVec v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < L_P_inv.mulVec v i₀ * L_P_inv.mulVec v i₀ := mul_self_pos.mpr hi₀
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun i _ => mul_self_nonneg (L_P_inv.mulVec v i)) (Finset.mem_univ i₀))

/-- Exact whitening identity: if `S = L Lᵀ` satisfies `P * S = 1`, then `Lᵀ P L = 1`. -/
theorem cholesky_whitening_exact {d : ℕ}
    (P L : Matrix (Fin d) (Fin d) ℝ) (hinv : P * (L * L.transpose) = 1) :
    L.transpose * P * L = 1 := by
  have h1 : (P * L) * L.transpose = 1 := by rwa [Matrix.mul_assoc]
  have h2 : L.transpose * (P * L) = 1 := mul_eq_one_comm.mp h1
  rwa [← Matrix.mul_assoc] at h2

/-- Whitened quadratic form identity: `(L y)ᵀ P (L y) = yᵀ y` when `P (L Lᵀ) = 1`. -/
theorem cholesky_whitening_quadForm {d : ℕ}
    (P L : Matrix (Fin d) (Fin d) ℝ) (hinv : P * (L * L.transpose) = 1) (y : Fin d → ℝ) :
    dotProduct (L.mulVec y) (P.mulVec (L.mulVec y)) = dotProduct y y := by
  have hw := cholesky_whitening_exact P L hinv
  calc dotProduct (L.mulVec y) (P.mulVec (L.mulVec y))
      = dotProduct (Matrix.vecMul y L.transpose) (P.mulVec (L.mulVec y)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct y (L.transpose.mulVec (P.mulVec (L.mulVec y))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct y ((L.transpose * P * L).mulVec y) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct y ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec y) := by rw [hw]
    _ = dotProduct y y := by rw [Matrix.one_mulVec]

/-- Single Newton step recovers the exact Gaussian mode `μ` for a quadratic potential with
gradient `g(x₀) = -P (x₀ - μ)` and exact inverse precision `S = P⁻¹`. -/
theorem newton_step_exact_gaussian_mode {d : ℕ}
    (P S : Matrix (Fin d) (Fin d) ℝ) (hinv : S * P = 1) (x₀ μ : Fin d → ℝ) :
    x₀ + S.mulVec (-(P.mulVec (x₀ - μ))) = μ := by
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  ext i
  simp [Pi.add_apply, Pi.sub_apply]

/-! ## 3. Overflow-free integer gate soundness -/

/-- Exact mathematical mirror of `v06_row_exact_hessian_affordable(dim, warm_left, max_dim)`. -/
def rowExactHessianAffordable (dim warmLeft maxDim : ℕ) : ℕ :=
  if 1 ≤ dim ∧ dim ≤ maxDim ∧ 128 ≤ warmLeft ∧ dim ≤ (warmLeft - 128) / 2 then 1 else 0

/-- Exact mathematical mirror of `v06_cond_gauss_affordable(dim, warm_left)`. -/
def condGaussAffordable (dim warmLeft : ℕ) : ℕ :=
  if 2 ≤ dim ∧ dim ≤ 256 ∧ 80 + 6 * dim ≤ warmLeft / 4 then 1 else 0

/-- Exact equivalence of the overflow-free formula to `1 ≤ dim ≤ maxDim ∧ 2 * dim + 128 ≤ warmLeft`. -/
theorem rowExactHessianAffordable_iff (dim warmLeft maxDim : ℕ) :
    rowExactHessianAffordable dim warmLeft maxDim = 1 ↔
      1 ≤ dim ∧ dim ≤ maxDim ∧ 2 * dim + 128 ≤ warmLeft := by
  unfold rowExactHessianAffordable
  split_ifs with h
  · constructor
    · intro _; omega
    · intro _; rfl
  · constructor
    · intro h0; cases h0
    · intro h'; exact False.elim (h ⟨h'.1, h'.2.1, by omega, by omega⟩)

/-- `rowExactHessianAffordable` is always boolean (`0` or `1`). -/
theorem rowExactHessianAffordable_zero_or_one (dim warmLeft maxDim : ℕ) :
    rowExactHessianAffordable dim warmLeft maxDim = 0 ∨
      rowExactHessianAffordable dim warmLeft maxDim = 1 := by
  unfold rowExactHessianAffordable
  split_ifs <;> simp

/-- For `maxDim ≤ 1024`, any admitted `dim` satisfies `2 * dim + 128 ≤ 2176 < 2^64`. -/
theorem rowExactHessianAffordable_overflow_free {dim warmLeft maxDim : ℕ}
    (hmax : maxDim ≤ 1024) (h : rowExactHessianAffordable dim warmLeft maxDim = 1) :
    2 * dim + 128 ≤ 2176 ∧ 2 * dim + 128 < 2 ^ 64 := by
  have hiff := (rowExactHessianAffordable_iff dim warmLeft maxDim).mp h
  omega

/-- Monotonicity of `rowExactHessianAffordable` in the remaining warmup budget `warmLeft`. -/
theorem rowExactHessianAffordable_mono_warm {dim warm₁ warm₂ maxDim : ℕ} (hle : warm₁ ≤ warm₂) :
    rowExactHessianAffordable dim warm₁ maxDim ≤ rowExactHessianAffordable dim warm₂ maxDim := by
  unfold rowExactHessianAffordable
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1, h1.2.1, by omega, by omega⟩)
  · omega
  · exact le_rfl

/-- Exact equivalence of `condGaussAffordable` to `2 ≤ dim ≤ 256 ∧ 80 + 6 * dim ≤ warmLeft / 4`. -/
theorem condGaussAffordable_iff (dim warmLeft : ℕ) :
    condGaussAffordable dim warmLeft = 1 ↔
      2 ≤ dim ∧ dim ≤ 256 ∧ 80 + 6 * dim ≤ warmLeft / 4 := by
  unfold condGaussAffordable
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; rfl
  · constructor
    · intro h0; cases h0
    · intro h'; exact False.elim (h h')

/-- `condGaussAffordable` is always boolean (`0` or `1`). -/
theorem condGaussAffordable_zero_or_one (dim warmLeft : ℕ) :
    condGaussAffordable dim warmLeft = 0 ∨ condGaussAffordable dim warmLeft = 1 := by
  unfold condGaussAffordable
  split_ifs <;> simp

/-- Overflow-free arithmetic bound: any admitted `dim` has `80 + 6 * dim ≤ 1616 < 2^64`. -/
theorem condGaussAffordable_overflow_free {dim warmLeft : ℕ}
    (h : condGaussAffordable dim warmLeft = 1) :
    80 + 6 * dim ≤ 1616 ∧ 80 + 6 * dim < 2 ^ 64 := by
  have hiff := (condGaussAffordable_iff dim warmLeft).mp h
  omega

/-- Any admitted `CondGaussianTransport` probe consumes at most one quarter of `warmLeft`. -/
theorem condGaussAffordable_budget_quarter {dim warmLeft : ℕ}
    (h : condGaussAffordable dim warmLeft = 1) :
    4 * (80 + 6 * dim) ≤ warmLeft := by
  have hiff := (condGaussAffordable_iff dim warmLeft).mp h
  omega

end Cascade.Transforms.CascadeV08EnvelopeAndSymBlock

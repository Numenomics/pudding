import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Algebraic & Spectral Identities for vNext SYRK, Diagnostics, and Stationary Kernels

Formal proofs backing Win #21 of the 10x Win Hunt (`numenomics-vnext`):

1. **Weighted & block-partitioned Gram / covariance SYRK identity** (`fit_dplr`,
   `Metric::from_deviations`, funnel covariance): weighted outer-product sums equal
   `Y_w * Y_wᵀ` with `Y_w_{i,t} = √w_t y_{t,i}`, which is symmetric, positive semidefinite,
   and additive over row/sample block partitions.
2. **Coordinate-wise `max`/`min` order-independence & fused rank/median** (`convergence`,
   `rank_split_rhat_and_bulk_ess`): permutation invariance of finite `max`/`min` reductions
   (guaranteeing bit-identical `par_map` vs serial collection), uniqueness of sorted order
   statistics (allowing a single sort to serve both `z_bulk` and `median`), and exact
   order-preservation of quarter-scaled folding `|(x/4 - lo/4) + (x/4 - hi/4)|`.
3. **Rayleigh-Ritz / Block Lanczos spectral projection** (`metric_to_low_rank_diag`):
   projected Gram `T = (L̃ᵀ Q)ᵀ (L̃ᵀ Q) = Qᵀ R Q` is symmetric PSD, lifted Ritz vectors
   `V = Q U` are orthonormal with `Vᵀ R V = Λ`, and every Ritz value lies inside the
   numerical range `[λ_min(R), λ_max(R)]`.
4. **Algebraic cross-product variance identity** (`moments_agree`): centered sum of squares
   of `u_t = z_{ti} z_{tj}` equals `(W Wᵀ)_{ij} - n m²` where `W_{it} = z_{ti}²`, and is
   non-negative.
5. **Affine mode teleportation exact involution** (`affine_mode_teleport_step`):
   `L_j⁻¹ (y_j - c_j) = w`, so the forward and reverse transported candidate sets
   `{c_m + L_m w}` coincide identically.
6. **Gaussian diagonal log-density hoisting** (`basin_labels`): separating constant
   log-variance terms and reciprocal variances from the quadratic sum is algebraically exact.
-/

noncomputable section

open Matrix Finset
open scoped BigOperators

namespace Cascade.Transforms.StationaryAndMomentsIdentities

/-! ## 1. Weighted & block-partitioned Gram / covariance SYRK identity -/

/-- Weighted outer-product sum `∑_t w_t y_t y_tᵀ`. -/
def weightedGram {d n : ℕ} (y : Fin n → Fin d → ℝ) (w : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑ t : Fin n, w t * y t i * y t j

/-- Scaled sample matrix `Y_w` with entries `(Y_w)_{i,t} = √w_t · y_{t,i}`. -/
def scaledDataMatrix {d n : ℕ} (y : Fin n → Fin d → ℝ) (w : Fin n → ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i t => Real.sqrt (w t) * y t i

/-- Weighted outer-product sum equals the SYRK product `Y_w * Y_wᵀ` for non-negative weights. -/
theorem weightedGram_eq_syrk {d n : ℕ} (y : Fin n → Fin d → ℝ) (w : Fin n → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    weightedGram y w = scaledDataMatrix y w * (scaledDataMatrix y w)ᵀ := by
  ext i j
  simp only [weightedGram, scaledDataMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsq : Real.sqrt (w t) * Real.sqrt (w t) = w t := Real.mul_self_sqrt (hw t)
  calc
    w t * y t i * y t j
        = (Real.sqrt (w t) * Real.sqrt (w t)) * y t i * y t j := by rw [hsq]
    _ = Real.sqrt (w t) * y t i * (Real.sqrt (w t) * y t j) := by ring

/-- Any SYRK Gram matrix `Y * Yᵀ` is symmetric. -/
theorem syrk_transpose {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    (Y * Yᵀ)ᵀ = Y * Yᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic form of `Y * Yᵀ` equals the squared Euclidean norm `‖Yᵀ v‖₂²`. -/
theorem syrk_quadForm_eq_sum_sq {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (v : Fin d → ℝ) :
    dotProduct v ((Y * Yᵀ) *ᵥ v) = ∑ t : Fin n, (Yᵀ *ᵥ v) t ^ 2 := by
  have h1 : dotProduct v ((Y * Yᵀ) *ᵥ v) = dotProduct (Yᵀ *ᵥ v) (Yᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1]
  simp only [dotProduct, sq]

/-- Any SYRK Gram matrix `Y * Yᵀ` is positive semidefinite (quadratic form `≥ 0`). -/
theorem syrk_quadForm_nonneg {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (v : Fin d → ℝ) :
    0 ≤ dotProduct v ((Y * Yᵀ) *ᵥ v) := by
  rw [syrk_quadForm_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Any SYRK Gram matrix `Y * Yᵀ` satisfies Mathlib's `Matrix.PosSemidef`. -/
theorem syrk_posSemidef {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    (Y * Yᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨syrk_transpose Y, fun v => ?_⟩
  simpa [star_trivial] using syrk_quadForm_nonneg Y v

/-- Block-partition additivity: splitting columns of `Y : d × (n₁ + n₂)` into `Y₁` and `Y₂`
yields `Y * Yᵀ = Y₁ * Y₁ᵀ + Y₂ * Y₂ᵀ`. -/
theorem syrk_block_add {d n₁ n₂ : ℕ} (Y : Matrix (Fin d) (Fin (n₁ + n₂)) ℝ) :
    let Y₁ : Matrix (Fin d) (Fin n₁) ℝ := Matrix.of fun i t => Y i (Fin.castAdd n₂ t)
    let Y₂ : Matrix (Fin d) (Fin n₂) ℝ := Matrix.of fun i t => Y i (Fin.natAdd n₁ t)
    Y * Yᵀ = Y₁ * Y₁ᵀ + Y₂ * Y₂ᵀ := by
  intro Y₁ Y₂
  ext i j
  simp only [Y₁, Y₂, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Fin.sum_univ_add (fun t => Y i t * Y j t)

/-! ## 2. Coordinate-wise `max`/`min` order-independence & fused rank/median -/

/-- Any permutation of a list yields the same `max` fold. -/
theorem foldl_max_perm {α : Type*} [LinearOrder α] {l₁ l₂ : List α} (h : l₁.Perm l₂) (init : α) :
    l₁.foldl max init = l₂.foldl max init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (max init x)
  | swap x y l =>
    simp only [List.foldl_cons]
    have hcomm : max (max init y) x = max (max init x) y := by
      rw [max_assoc, max_comm y x, ← max_assoc]
    rw [hcomm]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ init).trans (ih₂ init)

/-- Any permutation of a list yields the same `min` fold. -/
theorem foldl_min_perm {α : Type*} [LinearOrder α] {l₁ l₂ : List α} (h : l₁.Perm l₂) (init : α) :
    l₁.foldl min init = l₂.foldl min init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (min init x)
  | swap x y l =>
    simp only [List.foldl_cons]
    have hcomm : min (min init y) x = min (min init x) y := by
      rw [min_assoc, min_comm y x, ← min_assoc]
    rw [hcomm]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ init).trans (ih₂ init)

/-- Finite `max` reduction across coordinates is invariant under any coordinate permutation. -/
theorem coord_sup_perm_invariant {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (f ∘ σ) = Finset.univ.sup' hne f := by
  intro hne
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact Finset.le_sup' f (Finset.mem_univ (σ i))
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [Finset.le_sup'_iff]
    exact ⟨σ.symm i, Finset.mem_univ _, by simp [Function.comp]⟩

/-- Finite `min` reduction across coordinates is invariant under any coordinate permutation. -/
theorem coord_inf_perm_invariant {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    Finset.univ.inf' hne (f ∘ σ) = Finset.univ.inf' hne f := by
  intro hne
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [Finset.inf'_le_iff]
    exact ⟨σ.symm i, Finset.mem_univ _, by simp [Function.comp]⟩
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.inf'_le f (Finset.mem_univ (σ i))

/-- Two monotone permutations of the same finite vector produce the identical sorted order
statistics (hence the identical median and identical midranks). -/
theorem sorted_order_stats_unique {n : ℕ} (x : Fin n → ℝ) (π₁ π₂ : Equiv.Perm (Fin n))
    (h₁ : Monotone (x ∘ π₁)) (h₂ : Monotone (x ∘ π₂)) :
    x ∘ π₁ = x ∘ π₂ := by
  have hle : ∀ (σ₁ σ₂ : Equiv.Perm (Fin n)),
      Monotone (x ∘ σ₁) → Monotone (x ∘ σ₂) → ∀ k, x (σ₁ k) ≤ x (σ₂ k) := by
    intro σ₁ σ₂ hs₁ hs₂ k
    by_contra hlt
    push Not at hlt
    -- Every index `j ≤ k` satisfies `x (σ₂ j) ≤ x (σ₂ k) < x (σ₁ k)`, so `σ₁.symm (σ₂ j) < k`.
    let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≤ k)
    let T : Finset (Fin n) := Finset.univ.filter (fun i => i < k)
    have hmaps : ∀ j ∈ S, σ₁.symm (σ₂ j) ∈ T := by
      intro j hj
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      have h_le2 : x (σ₂ j) ≤ x (σ₂ k) := hs₂ hj
      have h_le1 : x (σ₁ k) ≤ x (σ₁ (σ₁.symm (σ₂ j))) := hs₁ hge
      simp only [Equiv.apply_symm_apply] at h_le1
      linarith
    have hinj : Set.InjOn (fun j => σ₁.symm (σ₂ j)) (S : Set (Fin n)) := by
      intro a _ b _ hab
      exact σ₂.injective (σ₁.symm.injective hab)
    have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hST : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq => ?_⟩
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_of_lt hj
      · have hkS : k ∈ S := by simp [S]
        rw [← heq] at hkS
        simp [T] at hkS
    exact absurd hcard (not_le_of_gt (Finset.card_lt_card hST))
  funext k
  exact le_antisymm (hle π₁ π₂ h₁ h₂ k) (hle π₂ π₁ h₂ h₁ k)

/-- Median extracted from a sorting permutation `π` of `x` (`n > 0`). -/
def sortedMedian {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  if n % 2 = 1 then
    x (π ⟨n / 2, Nat.div_lt_self hn (by decide)⟩)
  else
    (x (π ⟨n / 2 - 1, by omega⟩) + x (π ⟨n / 2, Nat.div_lt_self hn (by decide)⟩)) / 2

/-- Reusing the `rank_normalize` sorting permutation `π₁` gives the exact same median as any
other sorting permutation `π₂`. -/
theorem sortedMedian_unique {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (π₁ π₂ : Equiv.Perm (Fin n))
    (h₁ : Monotone (x ∘ π₁)) (h₂ : Monotone (x ∘ π₂)) :
    sortedMedian hn x π₁ = sortedMedian hn x π₂ := by
  have hEq := sorted_order_stats_unique x π₁ π₂ h₁ h₂
  unfold sortedMedian
  split_ifs
  · exact congrFun hEq _
  · have hA : x (π₁ ⟨n / 2 - 1, by omega⟩) = x (π₂ ⟨n / 2 - 1, by omega⟩) := congrFun hEq _
    have hB : x (π₁ ⟨n / 2, Nat.div_lt_self hn (by decide)⟩) =
        x (π₂ ⟨n / 2, Nat.div_lt_self hn (by decide)⟩) := congrFun hEq _
    rw [hA, hB]

/-- Quarter-scaled folding identity: `|(x/4 - lo/4) + (x/4 - hi/4)| = (1/2) |x - (lo + hi)/2|`.
Used in fused rank-split-Rhat to avoid floating-point overflow on extreme values while
preserving exact rank ordering. -/
theorem quarter_scaled_fold_eq (x lo hi : ℝ) :
    |(x / 4 - lo / 4) + (x / 4 - hi / 4)| = (1 / 2) * |x - (lo + hi) / 2| := by
  have h : (x / 4 - lo / 4) + (x / 4 - hi / 4) = (1 / 2) * (x - (lo + hi) / 2) := by ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Positive scaling preserves pairwise order identically, so quarter-scaled folded draws have
the exact same ranks as unscaled folded draws `|x - (lo + hi)/2|`. -/
theorem quarter_scaled_fold_order_iff (x y lo hi : ℝ) :
    |(x / 4 - lo / 4) + (x / 4 - hi / 4)| ≤ |(y / 4 - lo / 4) + (y / 4 - hi / 4)| ↔
      |x - (lo + hi) / 2| ≤ |y - (lo + hi) / 2| := by
  rw [quarter_scaled_fold_eq, quarter_scaled_fold_eq]
  exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)

/-! ## 3. Rayleigh-Ritz / Block Lanczos spectral projection (`metric_to_low_rank_diag`) -/

/-- Projected matrix identity: for `R = L̃ * L̃ᵀ`, `T = (L̃ᵀ * Q)ᵀ * (L̃ᵀ * Q) = Qᵀ * R * Q`. -/
theorem rayleigh_ritz_gram_eq {d m : ℕ} (Ltilde : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) :
    (Ltildeᵀ * Q)ᵀ * (Ltildeᵀ * Q) = Qᵀ * (Ltilde * Ltildeᵀ) * Q := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- The projected Rayleigh-Ritz matrix `T = (L̃ᵀ * Q)ᵀ * (L̃ᵀ * Q)` is symmetric. -/
theorem rayleigh_ritz_symm {d m : ℕ} (Ltilde : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) :
    ((Ltildeᵀ * Q)ᵀ * (Ltildeᵀ * Q))ᵀ = (Ltildeᵀ * Q)ᵀ * (Ltildeᵀ * Q) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The projected Rayleigh-Ritz matrix `T = (L̃ᵀ * Q)ᵀ * (L̃ᵀ * Q)` is positive semidefinite. -/
theorem rayleigh_ritz_posSemidef {d m : ℕ} (Ltilde : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) :
    ((Ltildeᵀ * Q)ᵀ * (Ltildeᵀ * Q)).PosSemidef := by
  have h := syrk_posSemidef ((Ltildeᵀ * Q)ᵀ)
  rwa [Matrix.transpose_transpose] at h

/-- Lifted Ritz directions `V = Q * U` are orthonormal whenever `Qᵀ * Q = 1` and `Uᵀ * U = 1`. -/
theorem ritz_lifted_orthonormal {d m : ℕ} (Q : Matrix (Fin d) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1) (hU : Uᵀ * U = 1) :
    (Q * U)ᵀ * (Q * U) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q U, hQ, Matrix.one_mul, hU]

/-- Lifted Ritz directions `V = Q * U` diagonalize `R` to the Ritz values `Λ`:
`Vᵀ * R * V = diagonal lam`. -/
theorem ritz_lifted_diagonalizes {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hU : Uᵀ * U = 1) (heig : (Qᵀ * R * Q) * U = U * Matrix.diagonal lam) :
    (Q * U)ᵀ * R * (Q * U) = Matrix.diagonal lam := by
  calc
    (Q * U)ᵀ * R * (Q * U)
        = Uᵀ * ((Qᵀ * R * Q) * U) := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
    _ = Uᵀ * (U * Matrix.diagonal lam) := by rw [heig]
    _ = (Uᵀ * U) * Matrix.diagonal lam := by rw [Matrix.mul_assoc]
    _ = Matrix.diagonal lam := by rw [hU, Matrix.one_mul]

/-- Every Ritz value `lam k` lies in `[λ_min, λ_max]` whenever `R`'s Rayleigh quotient is
bounded by `[λ_min, λ_max]`. -/
theorem ritz_value_bounds {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (lmin lmax : ℝ)
    (hQ : Qᵀ * Q = 1) (hU : Uᵀ * U = 1)
    (heig : (Qᵀ * R * Q) * U = U * Matrix.diagonal lam)
    (hR : ∀ v : Fin d → ℝ,
      lmin * dotProduct v v ≤ dotProduct v (R *ᵥ v) ∧
        dotProduct v (R *ᵥ v) ≤ lmax * dotProduct v v)
    (k : Fin m) :
    lmin ≤ lam k ∧ lam k ≤ lmax := by
  set V : Matrix (Fin d) (Fin m) ℝ := Q * U
  let ek : Fin m → ℝ := Pi.single k 1
  set vk : Fin d → ℝ := V *ᵥ ek
  have hV : Vᵀ * V = 1 := ritz_lifted_orthonormal Q U hQ hU
  have hdiag : Vᵀ * R * V = Matrix.diagonal lam := ritz_lifted_diagonalizes R Q U lam hU heig
  have hnorm : dotProduct vk vk = 1 := by
    have h1 : dotProduct vk vk = dotProduct ek ((Vᵀ * V) *ᵥ ek) := by
      calc
        dotProduct (V *ᵥ ek) (V *ᵥ ek)
            = dotProduct ((V *ᵥ ek) ᵥ* V) ek := Matrix.dotProduct_mulVec (V *ᵥ ek) V ek
        _ = dotProduct (Vᵀ *ᵥ (V *ᵥ ek)) ek := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ek (Vᵀ *ᵥ (V *ᵥ ek)) := dotProduct_comm _ _
        _ = dotProduct ek ((Vᵀ * V) *ᵥ ek) := by rw [Matrix.mulVec_mulVec]
    rw [h1, hV, Matrix.one_mulVec]
    simp [ek, dotProduct, Pi.single_apply]
  have hray : dotProduct vk (R *ᵥ vk) = lam k := by
    have h1 : dotProduct vk (R *ᵥ vk) = dotProduct ek ((Vᵀ * R * V) *ᵥ ek) := by
      calc
        dotProduct (V *ᵥ ek) (R *ᵥ (V *ᵥ ek))
            = dotProduct (R *ᵥ (V *ᵥ ek)) (V *ᵥ ek) := dotProduct_comm _ _
        _ = dotProduct ((R *ᵥ (V *ᵥ ek)) ᵥ* V) ek := Matrix.dotProduct_mulVec _ V ek
        _ = dotProduct (Vᵀ *ᵥ (R *ᵥ (V *ᵥ ek))) ek := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ek (Vᵀ *ᵥ (R *ᵥ (V *ᵥ ek))) := dotProduct_comm _ _
        _ = dotProduct ek ((Vᵀ * R * V) *ᵥ ek) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hdiag]
    simp [ek, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  have hb := hR vk
  rw [hnorm, mul_one, mul_one, hray] at hb
  exact hb

/-! ## 4. Algebraic cross-product variance identity (`moments_agree`) -/

/-- Squared-coordinate matrix `W_{i,t} = z_{t,i}²` for standardized draws `z`. -/
def sqDataMatrix {d n : ℕ} (z : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i t => (z t i) ^ 2

/-- Entry `(i, j)` of `W * Wᵀ` equals `∑_t (z_{t,i} z_{t,j})²`. -/
theorem sqGram_apply {d n : ℕ} (z : Fin n → Fin d → ℝ) (i j : Fin d) :
    (sqDataMatrix z * (sqDataMatrix z)ᵀ) i j = ∑ t : Fin n, (z t i * z t j) ^ 2 := by
  simp only [sqDataMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Centered sum of squares equals uncentered sum of squares minus `n m²`. -/
theorem sum_sq_centered_eq {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    let m : ℝ := (∑ t : Fin n, u t) / (n : ℝ)
    ∑ t : Fin n, (u t - m) ^ 2 = (∑ t : Fin n, (u t) ^ 2) - (n : ℝ) * m ^ 2 := by
  intro m
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum : ∑ t : Fin n, u t = (n : ℝ) * m := by
    dsimp [m]
    field_simp [hn0]
  have hexp :
      ∑ t : Fin n, (u t - m) ^ 2 =
        (∑ t : Fin n, (u t) ^ 2) - 2 * m * (∑ t : Fin n, u t) +
          ∑ _t : Fin n, m ^ 2 := by
    have h1 : ∀ t : Fin n, (u t - m) ^ 2 = (u t) ^ 2 - 2 * m * u t + m ^ 2 := fun t => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Cross-product variance identity via `W * Wᵀ`: for `u_t = z_{t,i} z_{t,j}` and
`m = (1/n) ∑_t u_t`, `∑_t (u_t - m)² = (W Wᵀ)_{i,j} - n m²`. -/
theorem cross_product_sse_eq_sqGram {d n : ℕ} (hn : 0 < n) (z : Fin n → Fin d → ℝ) (i j : Fin d) :
    let m : ℝ := (∑ t : Fin n, z t i * z t j) / (n : ℝ)
    ∑ t : Fin n, (z t i * z t j - m) ^ 2 =
      (sqDataMatrix z * (sqDataMatrix z)ᵀ) i j - (n : ℝ) * m ^ 2 := by
  intro m
  rw [sqGram_apply]
  exact sum_sq_centered_eq hn (fun t => z t i * z t j)

/-- Non-negativity of the cross-product SYRK variance expression `(W Wᵀ)_{i,j} - n m² ≥ 0`. -/
theorem cross_product_sqGram_nonneg {d n : ℕ} (hn : 0 < n) (z : Fin n → Fin d → ℝ) (i j : Fin d) :
    let m : ℝ := (∑ t : Fin n, z t i * z t j) / (n : ℝ)
    0 ≤ (sqDataMatrix z * (sqDataMatrix z)ᵀ) i j - (n : ℝ) * m ^ 2 := by
  intro m
  rw [← cross_product_sse_eq_sqGram hn z i j]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## 5. Affine mode teleportation exact involution (`affine_mode_teleport_step`) -/

/-- Reverse whitened coordinate equals the forward whitened coordinate:
for `w = L_i⁻¹ (x - c_i)` and `y_j = c_j + L_j w`, `L_j⁻¹ (y_j - c_j) = w`. -/
theorem affine_teleport_reverse_whiten {d : ℕ} (L_i L_j : Matrix (Fin d) (Fin d) ℝ)
    (c_i c_j x : Fin d → ℝ) (hLj : L_j.det ≠ 0) :
    let w := L_i⁻¹ *ᵥ (x - c_i)
    let y_j := c_j + L_j *ᵥ w
    L_j⁻¹ *ᵥ (y_j - c_j) = w := by
  intro w y_j
  change L_j⁻¹ *ᵥ ((c_j + L_j *ᵥ w) - c_j) = w
  rw [add_sub_cancel_left, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul L_j (isUnit_iff_ne_zero.mpr hLj), Matrix.one_mulVec]

/-- Exact involution of affine mode teleportation: transporting `y_j` from `j` back to `i`
recovers `x`. -/
theorem affine_teleport_involution {d : ℕ} (L_i L_j : Matrix (Fin d) (Fin d) ℝ)
    (c_i c_j x : Fin d → ℝ) (hLi : L_i.det ≠ 0) (hLj : L_j.det ≠ 0) :
    let w := L_i⁻¹ *ᵥ (x - c_i)
    let y_j := c_j + L_j *ᵥ w
    c_i + L_i *ᵥ (L_j⁻¹ *ᵥ (y_j - c_j)) = x := by
  intro w y_j
  rw [affine_teleport_reverse_whiten L_i L_j c_i c_j x hLj]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L_i (isUnit_iff_ne_zero.mpr hLi),
    Matrix.one_mulVec, add_sub_cancel]

/-- Forward and reverse transported candidate sets are algebraically identical: for every
target basin `m`, `c_m + L_m (L_j⁻¹ (y_j - c_j)) = c_m + L_m w`. -/
theorem affine_teleport_candidates_invariant {d : ℕ}
    (L_i L_j L_m : Matrix (Fin d) (Fin d) ℝ) (c_i c_j c_m x : Fin d → ℝ) (hLj : L_j.det ≠ 0) :
    let w := L_i⁻¹ *ᵥ (x - c_i)
    let y_j := c_j + L_j *ᵥ w
    c_m + L_m *ᵥ (L_j⁻¹ *ᵥ (y_j - c_j)) = c_m + L_m *ᵥ w := by
  intro w y_j
  rw [affine_teleport_reverse_whiten L_i L_j c_i c_j x hLj]

/-! ## 6. Gaussian diagonal log-density hoisting (`basin_labels`) -/

/-- Full Gaussian diagonal log-density hoisting: separating `-1/2 ∑_j ln(2π v_j)` and using
precomputed reciprocal variances `v_j⁻¹` is algebraically exact. -/
theorem gaussian_diag_logDensity_hoist {d : ℕ} (x μ v : Fin d → ℝ) :
    -(1 / 2 : ℝ) * ∑ j : Fin d, (Real.log (2 * Real.pi * v j) + (x j - μ j) ^ 2 / v j) =
      (-(1 / 2 : ℝ) * ∑ j : Fin d, Real.log (2 * Real.pi * v j)) -
        (1 / 2 : ℝ) * ∑ j : Fin d, (x j - μ j) ^ 2 * (v j)⁻¹ := by
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  ring

/-- Basin-label classification-EM score hoisting: `lm - 1/2 ∑_j (ln v_j + (x_j - μ_j)² / v_j)`
equals `(lm - 1/2 ∑_j ln v_j) - 1/2 ∑_j (x_j - μ_j)² * v_j⁻¹`. -/
theorem basin_label_score_hoist {d : ℕ} (lm : ℝ) (x μ v : Fin d → ℝ) :
    lm - (1 / 2 : ℝ) * ∑ j : Fin d, (Real.log (v j) + (x j - μ j) ^ 2 / v j) =
      (lm - (1 / 2 : ℝ) * ∑ j : Fin d, Real.log (v j)) -
        (1 / 2 : ℝ) * ∑ j : Fin d, (x j - μ j) ^ 2 * (v j)⁻¹ := by
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  ring

end Cascade.Transforms.StationaryAndMomentsIdentities

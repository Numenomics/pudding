import Cascade.Transforms.SchurCollapseV06
import Cascade.Bridges.FactorizedLiftAndFrozenIsV06
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

/-!
# Cascade v0.8 — Multi-Color & Sub-Block Schur Collapse Admission

Formalizes the mathematical foundations for Win #49 (Multi-Color & Sub-Block Schur Collapse
Admission, `numenomics` `model_graph.rs` + `v06/mod.rs` + `v06/schur.rs`):

1. **Sub-block admission monotonicity & non-shadowing**:
   - Models `select_schur_block` with symbolic vs HVP priority and `max_colors` gating.
   - Proves that emitting both a wider multi-color block and its feasible 1-color sub-block
     guarantees `selectBlock` NEVER returns `none` whenever a feasible sub-block exists,
     prefers the wider block when both are feasible, prefers zero-HVP symbolic blocks over
     HVP blocks, and is monotone in `max_colors`.
2. **Block-arrowhead (`H = fromBlocks A B Bᵀ D`) exact Gaussian Schur marginalization**:
   - Exact block LDU factorization `H = L_U * blockDiag(S, D) * L_Uᵀ` where
     `S = A - B D⁻¹ Bᵀ`.
   - Exact determinant and log-determinant formulas:
     `det H = det S * det D` and `log det H = log det D + log det S`.
   - Exact block inverse `H⁻¹` formula and verification `H * H_inv = 1`, `H_inv * H = 1`.
   - Exact two-stage linear solve `H *ᵥ (w_A, w_D) = (g_A, g_D)` matching `SymSparsePrec::solve`.
   - Exact conditional square-root covariance factorization `M * Mᵀ = H⁻¹` matching
     `SymSparsePrec::apply_sqrt_cov` (`δ_A = L_S⁻ᵀ ξ_A`, `δ_D = D⁻¹/² ξ_D - D⁻¹ Bᵀ δ_A`).
   - Exact SPD preservation: `D ≻ 0` and `S ≻ 0` implies `fromBlocks A B Bᵀ D ≻ 0`.
3. **Grounded 2-variable graph-Laplacian SPD certification**:
   - Any sum of nonnegative terms containing strictly positive solo diagonal terms on a
     grounded set `G` and strictly positive 2-variable factors `w_e (c₁ x_a + c₂ x_b)²`
     reaching all vertices via BFS from `G` is strictly positive definite (`Q(x) = 0 → x = 0`).
4. **Distance-2 coloring & 2-probe symmetric arrowhead recovery**:
   - Distance-2 coloring recovers every nonzero entry of `H` in `K` HVPs without conflict.
   - A 1-hub arrowhead matrix is uniquely recovered in 2 probes (`e_hub`, `e_leaves`) via symmetry.
5. **Exact Schur log-density decomposition & finite-discrete conditional lift preservation**:
   - `arrowhead_schur_joint_log_density_exact`: exact algebraic decomposition of the
     block-arrowhead quadratic log-density into the Schur marginal log-density plus the
     conditional Gaussian log-density.
   - `schur_lift_preserves_joint_and_divergences`: on finite discrete index sets
     `[Fintype U] [Fintype V]`, lifting a discrete core pmf `π_U` (or core approximation `q_U`)
     through a normalized discrete conditional kernel `K : U → V → ℝ` preserves the marginal
     pmf, total mass, finite-sum TV, and finite-sum KL divergence identically.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.MultiColorSchurAdmission

open Cascade.Transforms.SchurCollapseV06
open Cascade.Bridges.FactorizedLiftAndFrozenIsV06

/-! ## 1. Sub-Block Admission Monotonicity & Non-Shadowing -/

/-- Candidate certified Schur block metadata mirroring `CertifiedSchurBlock` in `model_graph.rs`. -/
structure SchurCandidate where
  elimDim : ℕ
  nColors : ℕ
  isDiagonal : Bool
  hasSymbolic : Bool
  structuralValid : Bool
  deriving DecidableEq, Repr

/-- Feasibility predicate matching `select_schur_block(mg, max_colors)` in `v06/mod.rs`. -/
def SchurCandidate.feasible (c : SchurCandidate) (maxColors : ℕ) : Bool :=
  c.structuralValid &&
    decide (1 ≤ c.nColors) &&
    decide (1 ≤ maxColors) &&
    (if maxColors = 1 then
      decide (c.nColors = 1)
    else if c.hasSymbolic then
      true
    else
      decide (c.nColors ≤ maxColors))

/-- Priority comparison matching `select_schur_block`'s lexicographic key:
symbolic (0-HVP) first, then larger `elimDim`, then diagonal, then fewer colors. -/
def SchurCandidate.beats (a b : SchurCandidate) : Bool :=
  if a.hasSymbolic != b.hasSymbolic then a.hasSymbolic
  else if a.elimDim != b.elimDim then decide (b.elimDim < a.elimDim)
  else if a.isDiagonal != b.isDiagonal then a.isDiagonal
  else decide (a.nColors < b.nColors)

/-- Select the highest-priority feasible candidate from a list (deterministic fold). -/
def selectBlock (cands : List SchurCandidate) (maxColors : ℕ) : Option SchurCandidate :=
  cands.foldl
    (fun acc c =>
      if c.feasible maxColors then
        match acc with
        | none => some c
        | some best => if c.beats best then some c else some best
      else
        acc)
    none

private lemma foldl_select_isSome_of_init {l : List SchurCandidate} {maxColors : ℕ}
    {init : SchurCandidate} :
    (l.foldl
      (fun acc c =>
        if c.feasible maxColors then
          match acc with
          | none => some c
          | some best => if c.beats best then some c else some best
        else
          acc)
      (some init)).isSome = true := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    by_cases hf : hd.feasible maxColors = true
    · simp only [hf, ↓reduceIte]
      by_cases hb : hd.beats init = true
      · simp only [hb, ↓reduceIte]; exact ih
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [hf]; exact ih

/-- If ANY candidate in `cands` is feasible at `maxColors`, `selectBlock` NEVER returns `none`. -/
theorem selectBlock_isSome_of_mem_feasible
    (cands : List SchurCandidate) (maxColors : ℕ) (c : SchurCandidate)
    (hmem : c ∈ cands) (hfeas : c.feasible maxColors = true) :
    (selectBlock cands maxColors).isSome = true := by
  unfold selectBlock
  induction cands with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [hfeas, ↓reduceIte]
      exact foldl_select_isSome_of_init
    · by_cases hhd : hd.feasible maxColors = true
      · simp only [hhd, ↓reduceIte]
        exact foldl_select_isSome_of_init
      · simp only [hhd]
        exact ih htl

/-- Sub-block non-shadowing theorem: when a wider block `big` is infeasible at `maxColors`
(e.g. `big.nColors > maxColors = 1`) and a valid sub-block `sub` is feasible, emitting both
`[big, sub]` guarantees `selectBlock [big, sub] maxColors = some sub`. -/
theorem subblock_admission_non_shadowing
    (big sub : SchurCandidate) (maxColors : ℕ)
    (hbig : big.feasible maxColors = false)
    (hsub : sub.feasible maxColors = true) :
    selectBlock [big, sub] maxColors = some sub := by
  simp [selectBlock, hbig, hsub]

/-- When both `big` and `sub` are feasible with the same symbolic tier and `sub.elimDim < big.elimDim`,
`selectBlock` selects the wider block `big` regardless of candidate order. -/
theorem selectBlock_prefers_larger_when_both_feasible
    (big sub : SchurCandidate) (maxColors : ℕ)
    (hbig : big.feasible maxColors = true)
    (hsub : sub.feasible maxColors = true)
    (hsym : big.hasSymbolic = sub.hasSymbolic)
    (hdim : sub.elimDim < big.elimDim) :
    selectBlock [big, sub] maxColors = some big ∧
    selectBlock [sub, big] maxColors = some big := by
  have h1 : sub.beats big = false := by
    unfold SchurCandidate.beats
    have hne : (sub.elimDim != big.elimDim) = true := by simp [Nat.ne_of_lt hdim]
    have hnot : ¬(big.elimDim < sub.elimDim) := Nat.not_lt_of_ge (Nat.le_of_lt hdim)
    simp [hsym, hne, hnot]
  have h2 : big.beats sub = true := by
    unfold SchurCandidate.beats
    have hne : (big.elimDim != sub.elimDim) = true := by simp [Nat.ne_of_gt hdim]
    simp [hsym, hne, hdim]
  constructor
  · simp [selectBlock, hbig, hsub, h1]
  · simp [selectBlock, hbig, hsub, h2]

/-- When a zero-HVP symbolic candidate and a non-symbolic candidate are both feasible,
`selectBlock` always prefers the symbolic candidate. -/
theorem selectBlock_prefers_symbolic_over_hvp
    (sym hvp : SchurCandidate) (maxColors : ℕ)
    (hsym_f : sym.feasible maxColors = true)
    (hhvp_f : hvp.feasible maxColors = true)
    (hsym : sym.hasSymbolic = true)
    (hhvp : hvp.hasSymbolic = false) :
    selectBlock [hvp, sym] maxColors = some sym ∧
    selectBlock [sym, hvp] maxColors = some sym := by
  have h1 : sym.beats hvp = true := by simp [SchurCandidate.beats, hsym, hhvp]
  have h2 : hvp.beats sym = false := by simp [SchurCandidate.beats, hsym, hhvp]
  constructor
  · simp [selectBlock, hsym_f, hhvp_f, h1]
  · simp [selectBlock, hsym_f, hhvp_f, h2]

/-- Feasibility is monotone in `maxColors`: relaxing `maxColors` never drops a feasible block. -/
theorem feasible_mono_maxColors (c : SchurCandidate) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (hf : c.feasible m₁ = true) :
    c.feasible m₂ = true := by
  unfold SchurCandidate.feasible at hf ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  rcases hf with ⟨⟨⟨hvalid, hnc⟩, hm1⟩, hgate⟩
  refine ⟨⟨⟨hvalid, hnc⟩, Nat.le_trans hm1 hle⟩, ?_⟩
  by_cases hm2 : m₂ = 1
  · have hm1_eq : m₁ = 1 := Nat.le_antisymm (hm2 ▸ hle) hm1
    simpa [hm1_eq, hm2] using hgate
  · simp only [hm2, ↓reduceIte]
    by_cases hsym : c.hasSymbolic = true
    · simp [hsym]
    · simp only [hsym, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases hm1_eq : m₁ = 1
      · simp only [hm1_eq, ↓reduceIte, decide_eq_true_eq] at hgate
        omega
      · simp only [hm1_eq, hsym, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hgate
        exact Nat.le_trans hgate hle

/-- Monotonicity of non-empty selection in `maxColors`. -/
theorem selectBlock_mono_maxColors (cands : List SchurCandidate) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (hsome : (selectBlock cands m₁).isSome = true) :
    (selectBlock cands m₂).isSome = true := by
  have hex : ∃ c ∈ cands, c.feasible m₁ = true := by
    by_contra hnone
    push Not at hnone
    have hfold : ∀ l : List SchurCandidate, (∀ x ∈ l, x.feasible m₁ ≠ true) →
        selectBlock l m₁ = none := by
      intro l hl
      unfold selectBlock
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        have hhd : hd.feasible m₁ = false := by
          have := hl hd (List.mem_cons_self ..)
          cases h : hd.feasible m₁ <;> simp_all
        simp only [List.foldl_cons, hhd, Bool.false_eq_true, ↓reduceIte]
        exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp [hfold cands hnone] at hsome
  rcases hex with ⟨c, hmem, hf⟩
  exact selectBlock_isSome_of_mem_feasible cands m₂ c hmem (feasible_mono_maxColors c hle hf)

/-! ## 2. Block-Arrowhead Exact Gaussian Schur Marginalization -/

/-- Exact block-arrowhead LDU factorization:
`fromBlocks A B Bᵀ D = fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks S 0 0 D * fromBlocks 1 0 (D⁻¹ * Bᵀ) 1`
where `S = schurComplement A B D = A - B * D⁻¹ * Bᵀ`. -/
theorem arrowhead_ldu_factor {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_unit : IsUnit D.det) :
    fromBlocks A B Bᵀ D =
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (B * D⁻¹) 0 1 *
        fromBlocks (schurComplement A B D) 0 0 D *
        fromBlocks 1 0 (D⁻¹ * Bᵀ) 1 := by
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD_unit
  have hDD' : D⁻¹ * D = 1 := nonsing_inv_mul D hD_unit
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · -- Top-left: `S + B * D⁻¹ * D * (D⁻¹ * Bᵀ) = A`
    unfold schurComplement
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc B D⁻¹ D, hDD', Matrix.mul_one, ← Matrix.mul_assoc B D⁻¹ Bᵀ,
      sub_add_cancel]
  · -- Top-right: `B * D⁻¹ * D = B`
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc B D⁻¹ D, hDD', Matrix.mul_one]
  · -- Bottom-left: `D * (D⁻¹ * Bᵀ) = Bᵀ`
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
  · -- Bottom-right: `D`
    simp

/-- Exact block-arrowhead determinant identity:
`det (fromBlocks A B Bᵀ D) = det (schurComplement A B D) * det D`. -/
theorem arrowhead_det_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_unit : IsUnit D.det) :
    (fromBlocks A B Bᵀ D).det = (schurComplement A B D).det * D.det := by
  rw [arrowhead_ldu_factor A B D hD_unit, det_mul, det_mul,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp [det_one]

/-- Exact block-arrowhead log-determinant identity:
`log det (fromBlocks A B Bᵀ D) = log det D + log det S` when `0 < D.det` and `0 < S.det`. -/
theorem arrowhead_log_det_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_pos : 0 < D.det)
    (hS_pos : 0 < (schurComplement A B D).det) :
    Real.log (fromBlocks A B Bᵀ D).det =
      Real.log D.det + Real.log (schurComplement A B D).det := by
  have hD_unit : IsUnit D.det := hD_pos.ne'.isUnit
  rw [arrowhead_det_eq A B D hD_unit, Real.log_mul hS_pos.ne' hD_pos.ne', add_comm]

/-- Explicit block-arrowhead inverse matrix
`[[S⁻¹, -S⁻¹ B D⁻¹], [-D⁻¹ Bᵀ S⁻¹, D⁻¹ + D⁻¹ Bᵀ S⁻¹ B D⁻¹]]`. -/
def arrowheadInv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let S := schurComplement A B D
  fromBlocks
    S⁻¹
    (-(S⁻¹ * B * D⁻¹))
    (-(D⁻¹ * Bᵀ * S⁻¹))
    (D⁻¹ + D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹)

/-- Exact right-inverse verification `H * arrowheadInv A B D = 1`. -/
theorem arrowhead_mul_inv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_unit : IsUnit D.det)
    (hS_unit : IsUnit (schurComplement A B D).det) :
    fromBlocks A B Bᵀ D * arrowheadInv A B D = 1 := by
  set S := schurComplement A B D
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD_unit
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S hS_unit
  have hA : A = S + B * D⁻¹ * Bᵀ := by
    change A = (A - B * D⁻¹ * Bᵀ) + B * D⁻¹ * Bᵀ
    abel
  unfold arrowheadInv
  change fromBlocks A B Bᵀ D *
      fromBlocks S⁻¹ (-(S⁻¹ * B * D⁻¹)) (-(D⁻¹ * Bᵀ * S⁻¹))
        (D⁻¹ + D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) = 1
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · -- Top-left: `A * S⁻¹ + B * (-(D⁻¹ * Bᵀ * S⁻¹)) = 1`
    rw [hA, Matrix.add_mul, Matrix.mul_neg, hSS]
    simp only [Matrix.mul_assoc]
    abel
  · -- Top-right: `A * (-(S⁻¹ * B * D⁻¹)) + B * (D⁻¹ + D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) = 0`
    rw [hA, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add]
    have h1 : S * (S⁻¹ * B * D⁻¹) = B * D⁻¹ := by
      simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.mul_assoc]
    abel
  · -- Bottom-left: `Bᵀ * S⁻¹ + D * (-(D⁻¹ * Bᵀ * S⁻¹)) = 0`
    rw [Matrix.mul_neg]
    have h2 : D * (D⁻¹ * Bᵀ * S⁻¹) = Bᵀ * S⁻¹ := by
      simp only [← Matrix.mul_assoc, hDD, Matrix.one_mul]
    rw [h2, add_neg_cancel]
  · -- Bottom-right: `Bᵀ * (-(S⁻¹ * B * D⁻¹)) + D * (D⁻¹ + D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) = 1`
    rw [Matrix.mul_neg, Matrix.mul_add, hDD]
    have h3 : D * (D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) = Bᵀ * S⁻¹ * B * D⁻¹ := by
      simp only [← Matrix.mul_assoc, hDD, Matrix.one_mul]
    rw [h3]
    simp only [Matrix.mul_assoc]
    abel

/-- Exact left-inverse verification `arrowheadInv A B D * H = 1` and equality with `H⁻¹`. -/
theorem arrowhead_inv_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_unit : IsUnit D.det)
    (hS_unit : IsUnit (schurComplement A B D).det) :
    (fromBlocks A B Bᵀ D)⁻¹ = arrowheadInv A B D := by
  have hH_unit : IsUnit (fromBlocks A B Bᵀ D).det := by
    rw [arrowhead_det_eq A B D hD_unit]
    exact hS_unit.mul hD_unit
  have hmul := arrowhead_mul_inv A B D hD_unit hS_unit
  calc
    (fromBlocks A B Bᵀ D)⁻¹
        = (fromBlocks A B Bᵀ D)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (fromBlocks A B Bᵀ D)⁻¹ * (fromBlocks A B Bᵀ D * arrowheadInv A B D) := by rw [hmul]
    _ = ((fromBlocks A B Bᵀ D)⁻¹ * fromBlocks A B Bᵀ D) * arrowheadInv A B D :=
          (Matrix.mul_assoc _ _ _).symm
    _ = 1 * arrowheadInv A B D := by rw [nonsing_inv_mul _ hH_unit]
    _ = arrowheadInv A B D := Matrix.one_mul _

/-- Exact two-stage block-arrowhead linear solve matching `SymSparsePrec::solve`:
`w_A = S⁻¹ (g_A - B D⁻¹ g_D)` and `w_D = D⁻¹ (g_D - Bᵀ w_A)` satisfies
`fromBlocks A B Bᵀ D *ᵥ Sum.elim w_A w_D = Sum.elim g_A g_D`. -/
theorem arrowhead_solve_exact {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (gA : Fin m → ℝ) (gD : Fin n → ℝ)
    (hD_unit : IsUnit D.det)
    (hS_unit : IsUnit (schurComplement A B D).det) :
    let S := schurComplement A B D
    let wA := S⁻¹ *ᵥ (gA - B *ᵥ (D⁻¹ *ᵥ gD))
    let wD := D⁻¹ *ᵥ (gD - Bᵀ *ᵥ wA)
    fromBlocks A B Bᵀ D *ᵥ Sum.elim wA wD = Sum.elim gA gD := by
  intro S wA wD
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD_unit
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S hS_unit
  have hmul : fromBlocks A B Bᵀ D *ᵥ Sum.elim wA wD =
      Sum.elim (A *ᵥ wA + B *ᵥ wD) (Bᵀ *ᵥ wA + D *ᵥ wD) := by
    ext (i | j) <;>
      simp [mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
  rw [hmul]
  congr 1
  · -- Top block: `A wA + B D⁻¹ (gD - Bᵀ wA) = S wA + B D⁻¹ gD = gA`
    have hwD : B *ᵥ wD = B *ᵥ (D⁻¹ *ᵥ gD) - (B * D⁻¹ * Bᵀ) *ᵥ wA := by
      change B *ᵥ (D⁻¹ *ᵥ (gD - Bᵀ *ᵥ wA)) = _
      rw [mulVec_sub, mulVec_sub, ← mulVec_mulVec (M := B * D⁻¹), ← mulVec_mulVec (M := B)]
    have hSwA : S *ᵥ wA = gA - B *ᵥ (D⁻¹ *ᵥ gD) := by
      change S *ᵥ (S⁻¹ *ᵥ (gA - B *ᵥ (D⁻¹ *ᵥ gD))) = _
      rw [mulVec_mulVec, hSS, one_mulVec]
    have hA_eq : A *ᵥ wA - (B * D⁻¹ * Bᵀ) *ᵥ wA = S *ᵥ wA := by
      unfold S schurComplement
      rw [sub_mulVec]
    rw [hwD]
    ext i
    have h1 := congrFun hA_eq i
    have h2 := congrFun hSwA i
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    linarith
  · -- Bottom block: `Bᵀ wA + D (D⁻¹ (gD - Bᵀ wA)) = gD`
    have hDwD : D *ᵥ wD = gD - Bᵀ *ᵥ wA := by
      change D *ᵥ (D⁻¹ *ᵥ (gD - Bᵀ *ᵥ wA)) = _
      rw [mulVec_mulVec, hDD, one_mulVec]
    rw [hDwD, add_sub_cancel]

/-- Exact block-arrowhead square-root covariance factorization matching
`SymSparsePrec::apply_sqrt_cov` (`δ_A = L_S⁻ᵀ ξ_A`, `δ_D = L_D⁻ᵀ ξ_D - D⁻¹ Bᵀ δ_A`):
if `S = L_S * L_Sᵀ` and `D = L_D * L_Dᵀ` with invertible factors, then
`M * Mᵀ = arrowheadInv A B D` for
`M = fromBlocks (L_S⁻¹)ᵀ 0 (-(D⁻¹ * Bᵀ * (L_S⁻¹)ᵀ)) (L_D⁻¹)ᵀ`. -/
theorem arrowhead_cov_sqrt_factor {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (LS : Matrix (Fin m) (Fin m) ℝ)
    (LD : Matrix (Fin n) (Fin n) ℝ)
    (hS : schurComplement A B D = LS * LSᵀ)
    (hD : D = LD * LDᵀ)
    (hLS_unit : IsUnit LS.det)
    (hLD_unit : IsUnit LD.det) :
    let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
      fromBlocks LS⁻¹ᵀ 0 (-(D⁻¹ * Bᵀ * LS⁻¹ᵀ)) LD⁻¹ᵀ
    M * Mᵀ = arrowheadInv A B D := by
  intro M
  have hD_symm : Dᵀ = D := by rw [hD, transpose_mul, transpose_transpose]
  have hD_unit : IsUnit D.det := by
    rw [hD, det_mul, det_transpose]; exact hLD_unit.mul hLD_unit
  have hS_unit : IsUnit (schurComplement A B D).det := by
    rw [hS, det_mul, det_transpose]; exact hLS_unit.mul hLS_unit
  have hDinv_symm : (D⁻¹)ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hD_symm]
  have hLS_inv : LS⁻¹ᵀ * LS⁻¹ = (schurComplement A B D)⁻¹ := by
    have hmul : schurComplement A B D * (LS⁻¹ᵀ * LS⁻¹) = 1 := by
      rw [hS, Matrix.mul_assoc, ← Matrix.mul_assoc LSᵀ LS⁻¹ᵀ LS⁻¹,
        ← transpose_mul, nonsing_inv_mul LS hLS_unit, transpose_one, Matrix.one_mul,
        mul_nonsing_inv LS hLS_unit]
    calc
      LS⁻¹ᵀ * LS⁻¹ = (schurComplement A B D)⁻¹ * (schurComplement A B D * (LS⁻¹ᵀ * LS⁻¹)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hS_unit, Matrix.one_mul]
      _ = (schurComplement A B D)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hLD_inv : LD⁻¹ᵀ * LD⁻¹ = D⁻¹ := by
    have hmul : D * (LD⁻¹ᵀ * LD⁻¹) = 1 := by
      rw [hD, Matrix.mul_assoc, ← Matrix.mul_assoc LDᵀ LD⁻¹ᵀ LD⁻¹,
        ← transpose_mul, nonsing_inv_mul LD hLD_unit, transpose_one, Matrix.one_mul,
        mul_nonsing_inv LD hLD_unit]
    calc
      LD⁻¹ᵀ * LD⁻¹ = D⁻¹ * (D * (LD⁻¹ᵀ * LD⁻¹)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hD_unit, Matrix.one_mul]
      _ = D⁻¹ := by rw [hmul, Matrix.mul_one]
  have hMT : Mᵀ = fromBlocks LS⁻¹ (-(LS⁻¹ * B * D⁻¹)) 0 LD⁻¹ := by
    unfold M
    rw [fromBlocks_transpose]
    simp only [transpose_zero, transpose_transpose, transpose_neg, transpose_mul, hDinv_symm,
      Matrix.mul_assoc]
  rw [hMT]
  unfold M arrowheadInv
  rw [fromBlocks_multiply]
  congr 1
  · simp [hLS_inv]
  · simp only [Matrix.zero_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, hLS_inv]
  · simp only [Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc, hLS_inv]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hLD_inv]
    have hterm :
        D⁻¹ * Bᵀ * LS⁻¹ᵀ * (LS⁻¹ * B * D⁻¹) =
          D⁻¹ * Bᵀ * (schurComplement A B D)⁻¹ * B * D⁻¹ := by
      calc
        D⁻¹ * Bᵀ * LS⁻¹ᵀ * (LS⁻¹ * B * D⁻¹)
            = D⁻¹ * Bᵀ * (LS⁻¹ᵀ * LS⁻¹) * B * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = D⁻¹ * Bᵀ * (schurComplement A B D)⁻¹ * B * D⁻¹ := by rw [hLS_inv]
    rw [hterm, add_comm]

/-- Positive definiteness of a symmetric block-arrowhead matrix: if `D` is SPD and the
Schur complement `S = A - B D⁻¹ Bᵀ` is SPD, then `fromBlocks A B Bᵀ D` is strictly SPD. -/
theorem arrowhead_spd_of_spd_schur {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ = D) (hD_unit : IsUnit D.det)
    (hD_pd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (D *ᵥ v))
    (hS_pd : ∀ u : Fin m → ℝ, u ≠ 0 → 0 < dotProduct u (schurComplement A B D *ᵥ u))
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < dotProduct (Sum.elim u v) (fromBlocks A B Bᵀ D *ᵥ Sum.elim u v) := by
  rw [schur_block_quadratic_decomp A B D u v hD hD_unit]
  set r : Fin n → ℝ := v + D⁻¹ *ᵥ (Bᵀ *ᵥ u)
  have hr_nonneg : 0 ≤ dotProduct r (D *ᵥ r) := by
    by_cases hr : r = 0
    · simp [hr]
    · exact le_of_lt (hD_pd r hr)
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    have hr_eq : r = v := by simp [r]
    rw [hr_eq]
    simpa using hD_pd v hv
  · exact add_pos_of_pos_of_nonneg (hS_pd u hu) hr_nonneg

/-! ## 3. Grounded 2-Variable Graph-Laplacian SPD Certification -/

/-- Reachability from a grounded vertex set `G` along undirected edges `E` in at most `k` hops. -/
inductive GroundedReach {d : ℕ} (G : Fin d → Prop) (E : Fin d → Fin d → Prop) : Fin d → Prop
  | base {v : Fin d} : G v → GroundedReach G E v
  | step {u v : Fin d} : GroundedReach G E u → E u v → GroundedReach G E v

/-- Soundness of BFS SPD grounding (`certify_schur_block` in `model_graph.rs`):
if every grounded coordinate `v ∈ G` implies `x v = 0`, and every strictly-positive 2-variable
edge `E u v` propagates `x u = 0 → x v = 0` (via `c₁ x_u + c₂ x_v = 0` with `c₂ ≠ 0`),
then every vertex reachable from `G` has `x v = 0`. -/
theorem grounded_reach_vanishes {d : ℕ}
    (G : Fin d → Prop) (E : Fin d → Fin d → Prop) (x : Fin d → ℝ)
    (hG : ∀ v, G v → x v = 0)
    (hE : ∀ u v, E u v → x u = 0 → x v = 0) :
    ∀ v, GroundedReach G E v → x v = 0 := by
  intro v hreach
  induction hreach with
  | base hg => exact hG _ hg
  | step _ he ih => exact hE _ _ he ih

/-- Concrete quadratic-form SPD theorem for grounded hierarchical models (e.g. `few_group`,
`eight_schools`, `measerr199` with missing observations):
if `Q(x) = ∑_{v} d_v x_v² + ∑_{e} w_e (c₁ e * x (a e) + c₂ e * x (b e))² + R(x)` with
`d_v ≥ 0`, `w_e > 0`, `c₁ e ≠ 0`, `c₂ e ≠ 0`, `R(x) ≥ 0`, and every coordinate `v : Fin d` is
reachable from `{v | 0 < d v}` via the 2-variable factor edges, then `Q(x) = 0 → x = 0`. -/
theorem grounded_quadratic_spd {d k : ℕ}
    (diag : Fin d → ℝ)
    (w : Fin k → ℝ) (a b : Fin k → Fin d) (c₁ c₂ : Fin k → ℝ)
    (R : (Fin d → ℝ) → ℝ)
    (hdiag : ∀ v, 0 ≤ diag v)
    (hw : ∀ e, 0 < w e)
    (hc₁ : ∀ e, c₁ e ≠ 0)
    (hc₂ : ∀ e, c₂ e ≠ 0)
    (hR : ∀ x, 0 ≤ R x)
    (hreach : ∀ v : Fin d,
      GroundedReach (fun u => 0 < diag u)
        (fun u wv => ∃ e : Fin k, (a e = u ∧ b e = wv) ∨ (b e = u ∧ a e = wv)) v)
    (x : Fin d → ℝ)
    (hQ : (∑ v : Fin d, diag v * (x v) ^ 2) +
          (∑ e : Fin k, w e * (c₁ e * x (a e) + c₂ e * x (b e)) ^ 2) + R x = 0) :
    x = 0 := by
  have hsum1_nonneg : 0 ≤ ∑ v : Fin d, diag v * (x v) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hdiag v) (sq_nonneg _)
  have hsum2_nonneg : 0 ≤ ∑ e : Fin k, w e * (c₁ e * x (a e) + c₂ e * x (b e)) ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (le_of_lt (hw e)) (sq_nonneg _)
  have hsum1_zero : ∑ v : Fin d, diag v * (x v) ^ 2 = 0 := by linarith [hR x]
  have hsum2_zero : ∑ e : Fin k, w e * (c₁ e * x (a e) + c₂ e * x (b e)) ^ 2 = 0 := by
    linarith [hR x]
  have hG : ∀ v, 0 < diag v → x v = 0 := by
    intro v hpos
    have hv_zero : diag v * (x v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hdiag i) (sq_nonneg _)).mp hsum1_zero v (Finset.mem_univ v)
    have hsq : (x v) ^ 2 = 0 := (mul_eq_zero.mp hv_zero).resolve_left hpos.ne'
    exact sq_eq_zero_iff.mp hsq
  have hE : ∀ u wv, (∃ e : Fin k, (a e = u ∧ b e = wv) ∨ (b e = u ∧ a e = wv)) →
      x u = 0 → x wv = 0 := by
    intro u wv ⟨e, hor⟩ hxu
    have he_zero : w e * (c₁ e * x (a e) + c₂ e * x (b e)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hw j)) (sq_nonneg _)).mp hsum2_zero e (Finset.mem_univ e)
    have hlin : c₁ e * x (a e) + c₂ e * x (b e) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp he_zero).resolve_left (hw e).ne')
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hxu, mul_zero, zero_add] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left (hc₂ e)
    · rw [hxu, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left (hc₁ e)
  ext v
  exact grounded_reach_vanishes _ _ x hG hE v (hreach v)

/-! ## 4. Distance-2 Coloring & 2-Probe Symmetric Arrowhead Recovery -/

/-- Distance-2 coloring recovery across all nonzero entries of a symmetric matrix `H`
in `K` Hessian-vector products `H *ᵥ colorVec color c`. -/
theorem dist2_coloring_recovers_all_support_entries {d K : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hH : Hᵀ = H)
    (hdist2 : ∀ j₁ j₂, j₁ ≠ j₂ → (∃ i, H j₁ i ≠ 0 ∧ H j₂ i ≠ 0) → color j₁ ≠ color j₂) :
    ∀ i j : Fin d, H i j ≠ 0 → (H *ᵥ colorVec color (color j)) i = H i j := by
  have hcpr := isCprColoring_of_dist2_symm H color hH hdist2
  exact fun i j hnz => cpr_hvp_recovers_entry H color hcpr i j hnz

/-- 2-probe symmetric arrowhead recovery: for a 1-hub arrowhead matrix
`H = fromBlocks A B Bᵀ (diagonal d)` (e.g. `few_group` / `eight_schools`), probing with
the hub indicator `e_hub = Sum.elim 1 0` and the leaf indicator `e_leaves = Sum.elim 0 1`
recovers EVERY entry of `H` (`A`, `B`, `Bᵀ`, and `d`) in strictly 2 matrix-vector products! -/
theorem arrowhead_two_probe_recovery {n : ℕ}
    (a : ℝ) (b d : Fin n → ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a
    let B : Matrix (Fin 1) (Fin n) ℝ := fun _ j => b j
    let H : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ := fromBlocks A B Bᵀ (diagonal d)
    let eHub : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
    let eLeaves : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
    (H *ᵥ eHub) (Sum.inl 0) = a ∧
    (∀ j : Fin n, (H *ᵥ eHub) (Sum.inr j) = b j) ∧
    (∀ j : Fin n, (H *ᵥ eLeaves) (Sum.inr j) = d j) := by
  intro A B H eHub eLeaves
  refine ⟨?_, ?_, ?_⟩
  · simp [H, A, B, eHub, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
  · intro j
    simp [H, A, B, eHub, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
    rfl
  · intro j
    simp [H, A, B, eLeaves, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type,
      Matrix.diagonal_apply]

/-! ## 5. Exact Schur Log-Density Decomposition & Finite-Discrete Conditional Lift Preservation -/

/-- Exact joint posterior density factorization under Schur marginalization:
for any symmetric block-arrowhead precision `H = fromBlocks A B Bᵀ D` with `0 < D.det` and
`0 < S.det`, the joint log-density `ℓ(u, w)` decomposes exactly as the Schur marginal
log-density `ℓ_marg(u) = ℓ(u, w*) + (b / 2) log(2π) - (1 / 2) (log det D + log det S)` plus
the exact conditional Gaussian log-density `log N(w; w*, H⁻¹)`. -/
theorem arrowhead_schur_joint_log_density_exact {m n : ℕ}
    (c₀ : ℝ) (g : Fin m ⊕ Fin n → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (wStar w : Fin m ⊕ Fin n → ℝ)
    (hA : Aᵀ = A) (hD : Dᵀ = D)
    (hD_pos : 0 < D.det)
    (hS_pos : 0 < (schurComplement A B D).det)
    (hstar : fromBlocks A B Bᵀ D *ᵥ wStar = g) :
    let H := fromBlocks A B Bᵀ D
    let b : ℕ := m + n
    let lpJoint := c₀ + dotProduct g w - (1 / 2 : ℝ) * dotProduct w (H *ᵥ w)
    let lpAtMode := c₀ + dotProduct g wStar - (1 / 2 : ℝ) * dotProduct wStar (H *ᵥ wStar)
    let lpMarg :=
      lpAtMode + ((b : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * (Real.log D.det + Real.log (schurComplement A B D).det)
    let lpCond :=
      -((b : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log H.det -
        (1 / 2 : ℝ) * dotProduct (w - wStar) (H *ᵥ (w - wStar))
    lpJoint = lpMarg + lpCond := by
  intro H b lpJoint lpAtMode lpMarg lpCond
  have hH_symm : Hᵀ = H := by
    unfold H
    rw [fromBlocks_transpose, hA, hD, transpose_transpose]
  have hlog : Real.log H.det = Real.log D.det + Real.log (schurComplement A B D).det :=
    arrowhead_log_det_eq A B D hD_pos hS_pos
  have hquad : lpJoint = lpAtMode - (1 / 2 : ℝ) * dotProduct (w - wStar) (H *ᵥ (w - wStar)) := by
    have hsplit : w = (w - wStar) + wStar := by abel
    have hsym_comm : ∀ x y : Fin m ⊕ Fin n → ℝ,
        dotProduct x (H *ᵥ y) = dotProduct y (H *ᵥ x) := fun x y => by
      calc dotProduct x (H *ᵥ y)
          = dotProduct (x ᵥ* H) y := dotProduct_mulVec x H y
        _ = dotProduct (Hᵀ *ᵥ x) y := by rw [← mulVec_transpose]
        _ = dotProduct (H *ᵥ x) y := by rw [hH_symm]
        _ = dotProduct y (H *ᵥ x) := dotProduct_comm _ _
    unfold lpJoint lpAtMode
    conv_lhs => rw [hsplit]
    rw [dotProduct_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsym_comm wStar (w - wStar), hstar, dotProduct_comm (w - wStar) g]
    ring
  unfold lpMarg lpCond
  rw [hquad, hlog]
  ring

/-- Exact conditional lift preservation of target joint pmf, TV, and KL on finite discrete
index sets `[Fintype U] [Fintype V]`: given a discrete core pmf `π_U : U → ℝ` and a
normalized discrete conditional kernel `K : U → V → ℝ`, the product lift
`lift π_U K (u, v) = π_U u * K u v` recovers marginal `π_U` and total mass `1`, and lifting
any discrete core approximation `q_U : U → ℝ` satisfying `π_U u = 0 → q_U u = 0` through `K`
preserves finite-sum TV and KL divergence identically. (Formalized for finite discrete spaces
`[Fintype U] [Fintype V]`, not continuous Gaussian measures.) -/
theorem schur_lift_preserves_joint_and_divergences
    {U V : Type*} [Fintype U] [Fintype V]
    (π_U q_U : U → ℝ) (K : U → V → ℝ)
    (hπ_sum : ∑ u : U, π_U u = 1)
    (hK_nonneg : ∀ u v, 0 ≤ K u v)
    (hK_sum : ∀ u, ∑ v : V, K u v = 1)
    (h_ac : ∀ u, π_U u = 0 → q_U u = 0) :
    (∀ u, ∑ v : V, lift π_U K (u, v) = π_U u) ∧
    (∑ p : U × V, lift π_U K p = 1) ∧
    tv (lift q_U K) (lift π_U K) = tv q_U π_U ∧
    kl (lift q_U K) (lift π_U K) = kl q_U π_U :=
  ⟨lift_marginal_eq π_U K hK_sum,
   lift_sum_one π_U K hπ_sum hK_sum,
   lift_preserves_tv q_U π_U K hK_nonneg hK_sum,
   lift_preserves_kl q_U π_U K hK_nonneg hK_sum h_ac⟩

end Cascade.Transforms.MultiColorSchurAdmission

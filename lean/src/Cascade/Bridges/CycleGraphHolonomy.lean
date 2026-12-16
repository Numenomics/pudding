import Cascade.Bridges.StateGraphGls

/-!
# Cycle residuals, imperfect anchors, and edge attribution

The weighted normal equations are gauge independent. Only the Fiedler estimate
uses the constant null mode of an incidence matrix.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace CascadeVNext

variable {V Ed : Type*} [Fintype V] [Fintype Ed]

namespace Gls

/-- GLS loss for edge data `δ` and vertex potentials `x`. -/
def weightedLoss (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (δ : Ed → ℝ) (x : V → ℝ) : ℝ :=
  (δ - B *ᵥ x) ⬝ᵥ (Ω *ᵥ (δ - B *ᵥ x))

private theorem symmetric_pairing {Ω : Matrix Ed Ed ℝ} (hΩ : Ω.PosDef) (u v : Ed → ℝ) :
    u ⬝ᵥ (Ω *ᵥ v) = v ⬝ᵥ (Ω *ᵥ u) := by
  have ht := hΩ.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at ht
  rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, ht]

private theorem cycle_orthogonal {B : Matrix Ed V ℝ} {c : Ed → ℝ}
    (hc : Bᵀ *ᵥ c = 0) (x : V → ℝ) : (B *ᵥ x) ⬝ᵥ c = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hc, zero_dotProduct]

end Gls

open Gls

/-- At a weighted normal solution the excess loss is the energy of the fitted change. -/
theorem weighted_gls_pythagorean (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ)
    (hΩ : Ω.PosDef) (δ : Ed → ℝ) (x₀ : V → ℝ)
    (hn : Bᵀ *ᵥ (Ω *ᵥ (δ - B *ᵥ x₀)) = 0) (x : V → ℝ) :
    weightedLoss B Ω δ x = weightedLoss B Ω δ x₀ +
      (B *ᵥ (x - x₀)) ⬝ᵥ (Ω *ᵥ (B *ᵥ (x - x₀))) := by
  have hs : δ - B *ᵥ x = (δ - B *ᵥ x₀) - B *ᵥ (x - x₀) := by
    rw [mulVec_sub]
    abel
  unfold weightedLoss
  rw [hs, mulVec_sub Ω, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    symmetric_pairing hΩ (δ - B *ᵥ x₀) (B *ᵥ (x - x₀)), cycle_orthogonal hn]
  ring

/-- Every coherent shift is fitted exactly, even when the vertex gauge is singular. -/
theorem coherent_shift_zero_cycle_residual (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ)
    (hΩ : Ω.PosDef) (b : V → ℝ) :
    weightedLoss B Ω (B *ᵥ b) b = 0 ∧ IsLeast (Set.range (weightedLoss B Ω (B *ᵥ b))) 0 := by
  have hz : weightedLoss B Ω (B *ᵥ b) b = 0 := by simp [weightedLoss]
  refine ⟨hz, ⟨b, hz⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [star_trivial, weightedLoss] using hΩ.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ b - B *ᵥ x)

/-- A missing fraction `p` at vertex `m` shifts its log potential by `-log (1-p)`. -/
def Gls.modeDrop [DecidableEq V] (m : V) (p : ℝ) : V → ℝ :=
  Pi.single m (-Real.log (1 - p))

theorem single_vertex_modedrop_invisible [DecidableEq V] (B : Matrix Ed V ℝ)
    (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef) (m : V) (p : ℝ) :
    IsLeast (Set.range (weightedLoss B Ω (B *ᵥ modeDrop m p))) 0 :=
  (coherent_shift_zero_cycle_residual B Ω hΩ (modeDrop m p)).2

/-- The error against any other vertex can exceed any threshold within any left
neighborhood of one, while the cycle statistic remains zero. -/
theorem single_vertex_modedrop_unbounded [DecidableEq V] (B : Matrix Ed V ℝ)
    (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef) (m n : V) (hne : n ≠ m)
    (ε K : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 1 - p < ε ∧
      K < |modeDrop m p m - modeDrop m p n| ∧
      IsLeast (Set.range (weightedLoss B Ω (B *ᵥ modeDrop m p))) 0 := by
  obtain ⟨t, ht, hlt⟩ := exists_between (show 0 < min 1 (min ε (Real.exp (-K))) by positivity)
  obtain ⟨ht1, htε, htK⟩ := (lt_min_iff.mp hlt).imp_right lt_min_iff.mp
  refine ⟨1 - t, sub_pos.mpr ht1, sub_lt_self _ ht, by simpa, ?_,
    single_vertex_modedrop_invisible B Ω hΩ m _⟩
  rw [modeDrop, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, sub_sub_cancel]
  have hlog := (Real.log_lt_iff_lt_exp ht).mpr htK
  exact lt_of_lt_of_le (by linarith : K < -Real.log t) (le_abs_self _)

namespace Gls

/-- Unit precision on candidate edges and common precision `w` on vertex anchors. -/
def anchorLoss (B : Matrix Ed V ℝ) (w : ℝ) (b e x : V → ℝ) : ℝ :=
  (B *ᵥ (b - x)) ⬝ᵥ (B *ᵥ (b - x)) + w * ((e - x) ⬝ᵥ (e - x))

private theorem gram_pairing (B : Matrix Ed V ℝ) (u v : V → ℝ) :
    u ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ u) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem anchor_completion [DecidableEq V] (B : Matrix Ed V ℝ) (w : ℝ)
    (b e y d : V → ℝ) (hy : (Bᵀ * B) *ᵥ y + w • y = b - e) :
    anchorLoss B w b e (b - w • y + d) = w * ((b - e) ⬝ᵥ ((Bᵀ * B) *ᵥ y)) +
      d ⬝ᵥ ((Bᵀ * B + w • (1 : Matrix V V ℝ)) *ᵥ d) := by
  have hb : b - (b - w • y + d) = w • y - d := by abel
  have he : e - (b - w • y + d) = -((Bᵀ * B) *ᵥ y) - d := by
    rw [eq_sub_iff_add_eq.mpr hy]
    abel
  unfold anchorLoss
  rw [hb, he, ← hy, add_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
  simp only [sub_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_neg, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, gram_pairing,
    dotProduct_comm ((Bᵀ * B) *ᵥ y) d, dotProduct_comm (B *ᵥ y) (B *ᵥ d)]
  ring

end Gls

/-- The ridge system is invertible even before fixing a gauge. Its unique solution
strictly minimizes the anchored loss, with the displayed resolvent value. -/
theorem imperfect_anchor_exact_residual [DecidableEq V] (B : Matrix Ed V ℝ)
    (w : ℝ) (hw : 0 < w) (b e : V → ℝ) :
    let L := Bᵀ * B
    let A := L + w • (1 : Matrix V V ℝ)
    let y := A⁻¹ *ᵥ (b - e)
    let x₀ := b - w • y
    (∀ x, A *ᵥ x = L *ᵥ b + w • e ↔ x = x₀) ∧
      anchorLoss B w b e x₀ = w * ((b - e) ⬝ᵥ (L *ᵥ y)) ∧
      ∀ x, x ≠ x₀ → anchorLoss B w b e x₀ < anchorLoss B w b e x := by
  intro L A y x₀
  have hL : L.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hA : A.PosDef := PosDef.posSemidef_add hL (PosDef.one.smul hw)
  have hy : A *ᵥ y = b - e := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have hx : A *ᵥ x₀ = L *ᵥ b + w • e := by
    unfold x₀
    rw [mulVec_sub, mulVec_smul, hy, smul_sub]
    unfold A
    rw [add_mulVec, smul_mulVec, one_mulVec]
    abel
  have hy' : L *ᵥ y + w • y = b - e := by
    simpa only [A, add_mulVec, smul_mulVec, one_mulVec] using hy
  have hval : anchorLoss B w b e x₀ = w * ((b - e) ⬝ᵥ (L *ᵥ y)) := by
    simpa only [add_zero, mulVec_zero, zero_dotProduct] using anchor_completion B w b e y 0 hy'
  refine ⟨fun x => ⟨fun h => hA.mulVec_injective (h.trans hx.symm), fun h => h ▸ hx⟩, hval, ?_⟩
  intro x hne
  have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hpos
  have hcomp := anchor_completion B w b e y (x - x₀) hy'
  rw [show b - w • y + (x - x₀) = x from add_sub_cancel ..] at hcomp
  rw [hval, hcomp]
  exact lt_add_of_pos_right _ hpos

namespace Gls

/-- Subtract the constant component in the Euclidean inner product. -/
def centered (v : V → ℝ) : V → ℝ :=
  v - ((v ⬝ᵥ 1) / (Fintype.card V : ℝ)) • (1 : V → ℝ)

/-- The Euclidean norm, as opposed to the sup norm on functions. -/
def euclideanNorm (v : V → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

omit [Fintype Ed] in
theorem incidence_constant [DecidableEq V] (src dst : Ed → V) :
    (Matrix.of (inc src dst)) *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [mulVec, dotProduct, inc, Finset.sum_sub_distrib]

private theorem centered_orthogonal (v : V → ℝ) : centered v ⬝ᵥ 1 = 0 := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [dotProduct]
  | inr h =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [centered, sub_dotProduct, smul_dotProduct, smul_eq_mul, one_dotProduct_one,
      div_mul_cancel₀ _ hn, sub_self]

private theorem centered_sub (u v : V → ℝ) : centered (u - v) = centered u - centered v := by
  simp only [centered, sub_dotProduct, sub_div, sub_smul]
  abel

private theorem sq_nonneg_vec (v : V → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

private theorem centered_sq_le (v : V → ℝ) : centered v ⬝ᵥ centered v ≤ v ⬝ᵥ v := by
  have hp : centered v ⬝ᵥ v = centered v ⬝ᵥ centered v := by
    conv => rhs; arg 2; unfold centered
    rw [dotProduct_sub, dotProduct_smul, centered_orthogonal, smul_zero, sub_zero]
  have h := sq_nonneg_vec (v - centered v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v (centered v), hp] at h
  linarith

private theorem norm_gap_sq_le (u v : V → ℝ) :
    (max 0 (euclideanNorm u - euclideanNorm v)) ^ 2 ≤ (u - v) ⬝ᵥ (u - v) := by
  have h : max 0 (euclideanNorm u - euclideanNorm v) ≤ ‖WithLp.toLp 2 (u - v)‖ := by
    rw [WithLp.toLp_sub]
    exact max_le (norm_nonneg _) (norm_sub_norm_le _ _)
  have hs := pow_le_pow_left₀ (le_max_left _ _) h 2
  rw [EuclideanSpace.real_norm_sq_eq] at hs
  simpa only [dotProduct, pow_two, WithLp.ofLp_toLp] using hs

/-- After clearing the denominator the slack is the square of `lam₂ u + w v`. -/
private theorem weighted_gap_le (u v : V → ℝ) (lam₂ w : ℝ) (hlam : 0 < lam₂) (hw : 0 < w) :
    w * lam₂ / (lam₂ + w) * ((u - v) ⬝ᵥ (u - v)) ≤ lam₂ * (u ⬝ᵥ u) + w * (v ⬝ᵥ v) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hlam hw)]
  have h := sq_nonneg_vec (lam₂ • u + w • v)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    sub_dotProduct, dotProduct_sub, dotProduct_comm v u] at h ⊢
  linarith only [h]

end Gls

/-- The gap assumption on mean-zero potentials bounds every trial loss, in
particular the minimum in `imperfect_anchor_exact_residual`. -/
theorem imperfect_anchor_fiedler_lower_bound (B : Matrix Ed V ℝ)
    (hconst : B *ᵥ (1 : V → ℝ) = 0) (lam₂ w : ℝ) (hlam : 0 < lam₂) (hw : 0 < w)
    (hgap : ∀ v : V → ℝ, v ⬝ᵥ 1 = 0 → lam₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v))
    (b e x : V → ℝ) :
    w * lam₂ / (lam₂ + w) * (max 0 (euclideanNorm (centered b) - euclideanNorm (centered e))) ^ 2
      ≤ anchorLoss B w b e x := by
  have he := hgap _ (centered_orthogonal (b - x))
  have hB : B *ᵥ centered (b - x) = B *ᵥ (b - x) := by
    rw [centered, mulVec_sub, mulVec_smul, hconst, smul_zero, sub_zero]
  rw [gram_pairing, hB] at he
  have hdiff : centered b - centered e = centered (b - x) - centered (e - x) := by
    rw [centered_sub, centered_sub]
    abel
  refine le_trans (mul_le_mul_of_nonneg_left (norm_gap_sq_le _ _) (by positivity)) ?_
  rw [hdiff]
  exact (weighted_gap_le _ _ lam₂ w hlam hw).trans
    (add_le_add he (mul_le_mul_of_nonneg_left (centered_sq_le _) hw.le))

namespace Gls

/-- A normal solution exists without deleting any gauge columns. The normal
matrix has the same kernel as `B`, hence its range is all of `range Bᵀ`. -/
theorem exists_weighted_fit (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef)
    (δ : Ed → ℝ) : ∃ x, Bᵀ *ᵥ (Ω *ᵥ (δ - B *ᵥ x)) = 0 := by
  let N := Bᵀ * (Ω * B)
  have hk : LinearMap.ker N.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, N, ← mulVec_mulVec]
    constructor
    · intro h
      by_contra hn
      have hp := hΩ.dotProduct_mulVec_pos hn
      rw [star_trivial, cycle_orthogonal h] at hp
      exact lt_irrefl _ hp
    · intro h
      rw [h, mulVec_zero, mulVec_zero]
  have hr : LinearMap.range N.mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [show N = Bᵀ * (Ω * B) from rfl, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [finrank_range_mulVecLin Bᵀ, rank_transpose, ← finrank_range_mulVecLin B]
      have h := N.mulVecLin.finrank_range_add_finrank_ker
      rw [hk] at h
      exact Nat.add_right_cancel (h.trans B.mulVecLin.finrank_range_add_finrank_ker.symm)
  have hm : Bᵀ *ᵥ (Ω *ᵥ δ) ∈ LinearMap.range N.mulVecLin := by
    rw [hr]
    exact ⟨Ω *ᵥ δ, rfl⟩
  obtain ⟨x, hx⟩ := hm
  refine ⟨x, ?_⟩
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  simpa only [mulVecLin_apply, N, ← mulVec_mulVec] using hx.symm

/-- Choose any one fit. Its potential need not be unique. -/
def weightedFit (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef)
    (δ : Ed → ℝ) : V → ℝ :=
  (exists_weighted_fit B Ω hΩ δ).choose

theorem weightedFit_normal (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ)
    (hΩ : Ω.PosDef) (δ : Ed → ℝ) :
    Bᵀ *ᵥ (Ω *ᵥ (δ - B *ᵥ weightedFit B Ω hΩ δ)) = 0 :=
  (exists_weighted_fit B Ω hΩ δ).choose_spec

variable [DecidableEq Ed]

/-- Profile precision `M`. Each row is the weighted residual for a unit edge
perturbation. Reciprocity below shows that this represents the full GLS map. -/
def profileMatrix (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef) : Matrix Ed Ed ℝ :=
  Matrix.of fun i => Ω *ᵥ (Pi.single i 1 - B *ᵥ weightedFit B Ω hΩ (Pi.single i 1))

/-- The profile matrix produces the same weighted residual for any choice of
normal solution, independently of gauge. -/
theorem profileMatrix_mulVec (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef)
    (δ : Ed → ℝ) (x : V → ℝ) (hn : Bᵀ *ᵥ (Ω *ᵥ (δ - B *ᵥ x)) = 0) :
    profileMatrix B Ω hΩ *ᵥ δ = Ω *ᵥ (δ - B *ᵥ x) := by
  ext i
  let u : Ed → ℝ := Pi.single i 1
  let q := u - B *ᵥ weightedFit B Ω hΩ u
  change (Ω *ᵥ q) ⬝ᵥ δ = _
  calc
    _ = (δ - B *ᵥ x) ⬝ᵥ (Ω *ᵥ q) := by
      rw [sub_dotProduct, cycle_orthogonal (weightedFit_normal B Ω hΩ u), sub_zero,
        dotProduct_comm]
    _ = q ⬝ᵥ (Ω *ᵥ (δ - B *ᵥ x)) := symmetric_pairing hΩ _ _
    _ = _ := by
      unfold q u
      rw [sub_dotProduct, cycle_orthogonal hn, sub_zero, single_one_dotProduct]

theorem profileMatrix_symmetric (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef) :
    (profileMatrix B Ω hΩ)ᵀ = profileMatrix B Ω hΩ := by
  ext i j
  have h := profileMatrix_mulVec B Ω hΩ (Pi.single i 1) _ (weightedFit_normal B Ω hΩ _)
  rw [mulVec_single_one] at h
  exact congrFun h j

end Gls

/-- On a two-edge cut, the common orientation sign relates both the scores
and the rows of the profile precision. Symmetry then forces equal diagonals.
Here `r` is a fitted residual, so `Ω r` belongs to the cycle space. -/
theorem two_edge_cut_equal_cycle_projection [DecidableEq Ed]
    (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef)
    (i j : Ed) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hcut : ∀ c : Ed → ℝ, Bᵀ *ᵥ c = 0 → c i = σ * c j)
    (r : Ed → ℝ) (hr : Bᵀ *ᵥ (Ω *ᵥ r) = 0) :
    let M := profileMatrix B Ω hΩ
    0 < M i i → 0 < M j j ∧
      (Ω *ᵥ r) i ^ 2 / M i i = (Ω *ᵥ r) j ^ 2 / M j j := by
  intro M hi
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrow (k : Ed) : M k i = σ * M k j :=
    hcut _ (weightedFit_normal B Ω hΩ (Pi.single k 1))
  have hsym : M i j = M j i := congrArg (fun A => A j i) (profileMatrix_symmetric B Ω hΩ)
  have heq : M i i = M j j := by
    rw [hrow i, hsym, hrow j, ← mul_assoc, ← sq, hs, one_mul]
  rw [heq] at hi ⊢
  exact ⟨hi, by rw [hcut _ hr, mul_pow, hs, one_mul]⟩

/-- For unrestricted edge data the score is `M δ`, the precision-weighted
residual after fitting the vertex potentials. -/
theorem two_edge_cut_equal_profile_scores [DecidableEq Ed]
    (B : Matrix Ed V ℝ) (Ω : Matrix Ed Ed ℝ) (hΩ : Ω.PosDef)
    (i j : Ed) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hcut : ∀ c : Ed → ℝ, Bᵀ *ᵥ c = 0 → c i = σ * c j) (δ : Ed → ℝ) :
    let M := profileMatrix B Ω hΩ
    0 < M i i → 0 < M j j ∧
      (M *ᵥ δ) i ^ 2 / M i i = (M *ᵥ δ) j ^ 2 / M j j := by
  intro M hi
  have hn := weightedFit_normal B Ω hΩ δ
  rw [profileMatrix_mulVec B Ω hΩ δ _ hn]
  exact two_edge_cut_equal_cycle_projection B Ω hΩ i j σ hσ hcut _ hn hi

end CascadeVNext

#print axioms CascadeVNext.weighted_gls_pythagorean
#print axioms CascadeVNext.coherent_shift_zero_cycle_residual
#print axioms CascadeVNext.single_vertex_modedrop_invisible
#print axioms CascadeVNext.single_vertex_modedrop_unbounded
#print axioms CascadeVNext.imperfect_anchor_exact_residual
#print axioms CascadeVNext.imperfect_anchor_fiedler_lower_bound
#print axioms CascadeVNext.two_edge_cut_equal_cycle_projection
#print axioms CascadeVNext.two_edge_cut_equal_profile_scores

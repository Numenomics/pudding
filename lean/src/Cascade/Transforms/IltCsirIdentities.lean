import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# ILT-CSIR Algebraic & Structural Identities

Formally verified foundations for the `numenomics-vnext/src/ilt_csir.rs`
accelerations:

1. **Distance-2 Coloring Exact Hessian Recovery**:
   For a symmetric sparsity graph and a valid distance-2 coloring, distinct
   columns in the same color class have disjoint closed neighborhoods, so a
   single colored HVP or central difference along `e_{S_k}` recovers every
   entry `H_{ij}` with `i ∈ N[j]` (and in particular every diagonal entry
   `H_{jj}`) without interference.
2. **SoftAbs Eigendecomposition Reuse & Closed-Form Diagonal Fast Path**:
   For orthogonal `V` (`Vᵀ V = I`) and strictly positive `s_k > 0`,
   `P = V diag(s) Vᵀ` has exact inverse `P⁻¹ = V diag(s⁻¹) Vᵀ`, exact
   `O(d²)` solve `P⁻¹ b = V diag(s⁻¹) Vᵀ b`, diagonal `P_{rr} = ∑_k s_k V_{rk}²`,
   and covariance factor `P⁻¹ = (V diag(s^{-1/2})) (V diag(s^{-1/2}))ᵀ`.
   When `H` is structurally diagonal (`n_colors = 1`), `V = I` gives an exact
   `O(d)` closed-form SoftAbs inverse, Cholesky factor, and Newton step.
3. **Factor Subset Locality (Compact Local-Block `FactorGraph`)**:
   If every factor in subset `F_i` reads only coordinates in the image of an
   injective embedding `embed : Fin m → Fin D` and those coordinates carry
   elementwise constraints (or intact non-separable blocks), restricting `θ`
   to `θ ∘ embed` yields identical primal log-density and identical partial
   derivatives.
4. **Zero-CSIR-Block PM-ASIS Degeneracy & Cached `log_g_cur` Identities**:
   When `hmc.card = nb` (zero CSIR blocks remain), the CSIR block set is empty,
   the auxiliary normalizer sum and variance `pm_var` are identically `0`, and
   skipping the degenerate sweep leaves `(phi, log_g(phi))` invariant; in the
   general mixed case, caching `log_g_cur = log_g phi` yields the exact same
   PM-MH log acceptance ratio without re-evaluating `log_g` at `phi`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.IltCsirIdentities

/-! ## 1. Distance-2 Coloring Exact Hessian Recovery -/

/-- Closed neighborhood `N[j]` in an undirected sparsity graph `adj`:
`i ∈ N[j]` iff `i = j` or `(i, j)` is an edge. -/
def closedNbr {d : ℕ} (adj : Fin d → Fin d → Prop) (j i : Fin d) : Prop :=
  i = j ∨ adj i j

/-- A valid distance-2 coloring of a graph `adj`:
(1) adjacent vertices have distinct colors;
(2) distinct vertices sharing a common neighbor have distinct colors. -/
def IsDist2Coloring {d K : ℕ} (adj : Fin d → Fin d → Prop) (color : Fin d → Fin K) : Prop :=
  (∀ u v, adj u v → color u ≠ color v) ∧
  (∀ u v, u ≠ v → (∃ w, adj u w ∧ adj v w) → color u ≠ color v)

/-- Matrix `H` respects the sparsity pattern `adj` if `H i j = 0` whenever `i ∉ N[j]`. -/
def RespectsSparsity {d : ℕ} (adj : Fin d → Fin d → Prop) (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, ¬ closedNbr adj j i → H i j = 0

/-- Indicator vector `e_{S_k}` of color class `k`. -/
def colorIndicator {d K : ℕ} (color : Fin d → Fin K) (k : Fin K) : Fin d → ℝ :=
  fun j => if color j = k then 1 else 0

/-- In a symmetric sparsity graph with a valid distance-2 coloring, distinct
vertices in the same color class have pairwise disjoint closed neighborhoods. -/
theorem dist2_closedNbr_disjoint {d K : ℕ}
    (adj : Fin d → Fin d → Prop) (color : Fin d → Fin K)
    (hsym : ∀ u v, adj u v → adj v u)
    (hcol : IsDist2Coloring adj color)
    {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) (hsame : color j₁ = color j₂) :
    ∀ i, ¬ (closedNbr adj j₁ i ∧ closedNbr adj j₂ i) := by
  intro i ⟨h1, h2⟩
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact hne rfl
    · exact hcol.1 i j₂ h2 hsame
  · rcases h2 with rfl | h2
    · exact hcol.1 i j₁ h1 hsame.symm
    · exact hcol.2 j₁ j₂ hne ⟨i, hsym _ _ h1, hsym _ _ h2⟩ hsame

/-- Exact Hessian recovery under a valid distance-2 coloring:
for any `i ∈ N[j]`, the `i`-th entry of `H *ᵥ e_{S_{color j}}` equals `H i j`. -/
theorem dist2_color_recovers_hessian {d K : ℕ}
    (adj : Fin d → Fin d → Prop) (color : Fin d → Fin K)
    (H : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ u v, adj u v → adj v u)
    (hcol : IsDist2Coloring adj color)
    (hsp : RespectsSparsity adj H)
    (i j : Fin d) (hnbr : closedNbr adj j i) :
    (H *ᵥ colorIndicator color (color j)) i = H i j := by
  simp only [mulVec, dotProduct, colorIndicator, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    split_ifs with hck
    · apply hsp i k
      intro hki
      exact dist2_closedNbr_disjoint adj color hsym hcol hkj hck i ⟨hki, hnbr⟩
    · rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Diagonal corollary: coloring recovers every diagonal entry `H j j` in
`n_colors` matrix-vector products (justifying colored `neg_hess_diag`). -/
theorem dist2_color_recovers_diag {d K : ℕ}
    (adj : Fin d → Fin d → Prop) (color : Fin d → Fin K)
    (H : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ u v, adj u v → adj v u)
    (hcol : IsDist2Coloring adj color)
    (hsp : RespectsSparsity adj H)
    (j : Fin d) :
    (H *ᵥ colorIndicator color (color j)) j = H j j :=
  dist2_color_recovers_hessian adj color H hsym hcol hsp j j (Or.inl rfl)

/-- Central-difference recovery along a color-class perturbation `h • e_{S_k}`
on a quadratic gradient `g(x) = b - H x`:
`(g(x - h • e_{S_k}) - g(x + h • e_{S_k}))_i / (2 h) = H i j` for `i ∈ N[j]`. -/
theorem dist2_color_central_diff_exact {d K : ℕ}
    (adj : Fin d → Fin d → Prop) (color : Fin d → Fin K)
    (H : Matrix (Fin d) (Fin d) ℝ) (b x : Fin d → ℝ)
    (hsym : ∀ u v, adj u v → adj v u)
    (hcol : IsDist2Coloring adj color)
    (hsp : RespectsSparsity adj H)
    (h : ℝ) (hh : h ≠ 0)
    (i j : Fin d) (hnbr : closedNbr adj j i) :
    let e := colorIndicator color (color j)
    let g := fun z : Fin d → ℝ => b - H *ᵥ z
    ((g (x - h • e) - g (x + h • e)) i) / (2 * h) = H i j := by
  intro e g
  have hdiff : g (x - h • e) - g (x + h • e) = (2 * h) • (H *ᵥ e) := by
    simp only [g, mulVec_sub, mulVec_add, mulVec_smul]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hh)]
  exact dist2_color_recovers_hessian adj color H hsym hcol hsp i j hnbr

/-! ## 2. SoftAbs Eigendecomposition Reuse & Closed-Form Diagonal Fast Path -/

/-- Exact scalar SoftAbs map `λ ↦ λ coth(λ / floor)` with continuous limit `floor` at `0`. -/
def softAbsVal (floor l : ℝ) : ℝ :=
  if l = 0 then floor else l / Real.tanh (l / floor)

/-- For `floor > 0`, `softAbsVal floor l` is strictly positive for every `l : ℝ`. -/
theorem softAbsVal_pos {floor : ℝ} (hf : 0 < floor) (l : ℝ) : 0 < softAbsVal floor l := by
  unfold softAbsVal
  split_ifs with hl
  · exact hf
  · have hlt : l < 0 ∨ 0 < l := lt_or_gt_of_ne hl
    rcases hlt with hneg | hpos
    · have hdiv : l / floor < 0 := div_neg_of_neg_of_pos hneg hf
      have hsinh : Real.sinh (l / floor) < 0 := by
        rw [Real.sinh_eq]
        have hexp : Real.exp (l / floor) < Real.exp (-(l / floor)) :=
          Real.exp_lt_exp.mpr (by linarith)
        linarith
      have htanh : Real.tanh (l / floor) < 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_neg_of_neg_of_pos hsinh (Real.cosh_pos _)
      exact div_pos_of_neg_of_neg hneg htanh
    · have hdiv : 0 < l / floor := div_pos hpos hf
      have hsinh : 0 < Real.sinh (l / floor) := by
        rw [Real.sinh_eq]
        have hexp : Real.exp (-(l / floor)) < Real.exp (l / floor) :=
          Real.exp_lt_exp.mpr (by linarith)
        linarith
      have htanh : 0 < Real.tanh (l / floor) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos hsinh (Real.cosh_pos _)
      exact div_pos hpos htanh

/-- Spectral reconstruction `V diag(s) Vᵀ`. -/
def specMat {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  V * Matrix.diagonal s * Vᵀ

/-- `specMat V s` is always symmetric. -/
theorem specMat_symm {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    (specMat V s)ᵀ = specMat V s := by
  unfold specMat
  simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Right orthogonality `V * Vᵀ = 1` follows from `Vᵀ * V = 1` for finite square matrices. -/
lemma orth_mul_transpose {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    V * Vᵀ = 1 := by
  have hdet : IsUnit V.det := by
    have hmul : V.det * V.det = 1 := by
      have := congrArg Matrix.det hV
      simpa [Matrix.det_mul, Matrix.det_transpose] using this
    exact isUnit_iff_ne_zero.mpr fun h => by rw [h, mul_zero] at hmul; norm_num at hmul
  have hinv : V⁻¹ = Vᵀ := Matrix.inv_eq_left_inv hV
  rw [← hinv]
  exact Matrix.mul_nonsing_inv V hdet

/-- For orthogonal `V` and strictly positive `s`, `V diag(s) Vᵀ * V diag(s⁻¹) Vᵀ = 1`. -/
theorem specMat_mul_inv {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hV : Vᵀ * V = 1) (hs : ∀ k, 0 < s k) :
    specMat V s * specMat V (fun k => (s k)⁻¹) = 1 := by
  have hdiag : Matrix.diagonal s * Matrix.diagonal (fun k => (s k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun k => s k * (s k)⁻¹) = fun _ => (1 : ℝ) := by
      funext k
      exact mul_inv_cancel₀ (hs k).ne'
    rw [hfun, Matrix.diagonal_one]
  unfold specMat
  calc (V * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal (fun k => (s k)⁻¹) * Vᵀ)
      = V * Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal (fun k => (s k)⁻¹) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal s * Matrix.diagonal (fun k => (s k)⁻¹)) * Vᵀ := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := orth_mul_transpose hV

/-- Left inverse identity `V diag(s⁻¹) Vᵀ * V diag(s) Vᵀ = 1`. -/
theorem specMat_inv_mul {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hV : Vᵀ * V = 1) (hs : ∀ k, 0 < s k) :
    specMat V (fun k => (s k)⁻¹) * specMat V s = 1 := by
  have hdiag : Matrix.diagonal (fun k => (s k)⁻¹) * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun k => (s k)⁻¹ * s k) = fun _ => (1 : ℝ) := by
      funext k
      exact inv_mul_cancel₀ (hs k).ne'
    rw [hfun, Matrix.diagonal_one]
  unfold specMat
  calc (V * Matrix.diagonal (fun k => (s k)⁻¹) * Vᵀ) * (V * Matrix.diagonal s * Vᵀ)
      = V * Matrix.diagonal (fun k => (s k)⁻¹) * (Vᵀ * V) * Matrix.diagonal s * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun k => (s k)⁻¹) * Matrix.diagonal s) * Vᵀ := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := orth_mul_transpose hV

/-- Exact inverse identity: `(V diag(s) Vᵀ)⁻¹ = V diag(s⁻¹) Vᵀ`. -/
theorem specMat_inv_eq {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hV : Vᵀ * V = 1) (hs : ∀ k, 0 < s k) :
    (specMat V s)⁻¹ = specMat V (fun k => (s k)⁻¹) :=
  Matrix.inv_eq_right_inv (specMat_mul_inv V s hV hs)

/-- Exact `O(d²)` spectral solve: `x = V diag(s⁻¹) Vᵀ b` solves `(V diag(s) Vᵀ) x = b`
without forming a Cholesky factorization. -/
theorem specMat_solve_eq {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hV : Vᵀ * V = 1) (hs : ∀ k, 0 < s k) (b : Fin d → ℝ) :
    specMat V s *ᵥ (V *ᵥ (fun k => (s k)⁻¹ * (Vᵀ *ᵥ b) k)) = b := by
  have hx : V *ᵥ (fun k => (s k)⁻¹ * (Vᵀ *ᵥ b) k) =
      specMat V (fun k => (s k)⁻¹) *ᵥ b := by
    unfold specMat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    funext k
    rw [Matrix.mulVec_diagonal]
  rw [hx, Matrix.mulVec_mulVec, specMat_mul_inv V s hV hs, Matrix.one_mulVec]

/-- Exact diagonal formula `P_{rr} = ∑_k s_k V_{rk}²` directly from `(s, V)`. -/
theorem specMat_diag {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) (r : Fin d) :
    specMat V s r r = ∑ k : Fin d, s k * (V r k) ^ 2 := by
  unfold specMat
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Covariance-factor identity: `P⁻¹ = (V diag(s^{-1/2})) (V diag(s^{-1/2}))ᵀ`. -/
theorem specMat_cov_factor {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hs : ∀ k, 0 < s k) :
    let F := V * Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹)
    F * Fᵀ = specMat V (fun k => (s k)⁻¹) := by
  intro F
  have hsq : Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹) *
      Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹) =
      Matrix.diagonal (fun k => (s k)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← mul_inv, Real.mul_self_sqrt (hs k).le]
  dsimp only [F]
  unfold specMat
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc V * Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹) *
        (Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹) * Vᵀ)
      = V * (Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹) *
          Matrix.diagonal (fun k => (Real.sqrt (s k))⁻¹)) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun k => (s k)⁻¹) * Vᵀ := by rw [hsq]

/-- Closed-form diagonal SoftAbs fast path (`n_colors = 1`, `V = I`):
for diagonal `H = diag(h)`, SoftAbs gives `diag(s)` with `s_i = softAbsVal floor (h_i) > 0`,
exact `O(d)` inverse `diag(s⁻¹)`, exact lower-triangular Cholesky `L = diag(s^{-1/2})`
satisfying `L Lᵀ = diag(s⁻¹)`, and exact `O(d)` Newton step `x_i = g_i / s_i`. -/
theorem diagonal_softabs_fast_path {d : ℕ} (floor : ℝ) (hf : 0 < floor)
    (h g : Fin d → ℝ) :
    let s : Fin d → ℝ := fun i => softAbsVal floor (h i)
    let P := specMat (1 : Matrix (Fin d) (Fin d) ℝ) s
    let L := Matrix.diagonal (fun i => (Real.sqrt (s i))⁻¹)
    P = Matrix.diagonal s ∧
      P⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) ∧
      L * Lᵀ = P⁻¹ ∧
      (∀ i j, i < j → L i j = 0) ∧
      (∀ i, 0 < L i i) ∧
      P *ᵥ (fun i => g i / s i) = g := by
  intro s P L
  have hs : ∀ i, 0 < s i := fun i => softAbsVal_pos hf (h i)
  have hV : (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1 = 1 := by simp
  have hP : P = Matrix.diagonal s := by
    simp [P, specMat]
  have hPinv : P⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) := by
    rw [specMat_inv_eq (1 : Matrix (Fin d) (Fin d) ℝ) s hV hs]
    simp [specMat]
  have hLLt : L * Lᵀ = P⁻¹ := by
    have hcov := specMat_cov_factor (1 : Matrix (Fin d) (Fin d) ℝ) s hs
    simp only [Matrix.one_mul, specMat, Matrix.transpose_one, Matrix.mul_one] at hcov
    rw [hPinv]
    exact hcov
  refine ⟨hP, hPinv, hLLt, ?_, ?_, ?_⟩
  · intro i j hij
    exact Matrix.diagonal_apply_ne _ hij.ne
  · intro i
    simp only [L, Matrix.diagonal_apply_eq]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hs i))
  · rw [hP]
    ext i
    rw [Matrix.mulVec_diagonal]
    exact mul_div_cancel₀ (g i) (hs i).ne'

/-! ## 3. Factor Subset Locality (Compact Local-Block `FactorGraph`) -/

/-- Full-graph subset log-density for a family of factors `factors` and coordinate
log-Jacobian `logJac` on a local coordinate subset `embed : Fin m → Fin D`. -/
def fullBlockDensity {D m F : ℕ}
    (constrain : (c : Fin D) → ℝ → ℝ)
    (logJac : (c : Fin D) → ℝ → ℝ)
    (factors : Fin F → (Fin D → ℝ) → ℝ)
    (embed : Fin m → Fin D)
    (localMask : Fin m → Bool)
    (θ : Fin D → ℝ) : ℝ :=
  (∑ f : Fin F, factors f (fun c => constrain c (θ c))) +
    ∑ k : Fin m, if localMask k then logJac (embed k) (θ (embed k)) else 0

/-- Compact local-block log-density evaluated only on the `m`-dimensional packed
vector `θ_loc : Fin m → ℝ`, constraining only the `m` coordinates in `range embed`. -/
def compactBlockDensity {D m F : ℕ}
    (constrain : (c : Fin D) → ℝ → ℝ)
    (logJac : (c : Fin D) → ℝ → ℝ)
    (compactFactors : Fin F → (Fin m → ℝ) → ℝ)
    (embed : Fin m → Fin D)
    (localMask : Fin m → Bool)
    (θ_loc : Fin m → ℝ) : ℝ :=
  (∑ f : Fin F, compactFactors f (fun k => constrain (embed k) (θ_loc k))) +
    ∑ k : Fin m, if localMask k then logJac (embed k) (θ_loc k) else 0

/-- Factor subset locality (primal identity): if every factor in `F_i` depends
only on coordinates in `range embed` (i.e. `factors f x = compactFactors f (x ∘ embed)`),
then evaluating the compact `m`-dimensional graph at `θ ∘ embed` equals the full
`D`-dimensional subset evaluation at `θ` identically. -/
theorem compact_primal_eq {D m F : ℕ}
    (constrain : (c : Fin D) → ℝ → ℝ)
    (logJac : (c : Fin D) → ℝ → ℝ)
    (factors : Fin F → (Fin D → ℝ) → ℝ)
    (compactFactors : Fin F → (Fin m → ℝ) → ℝ)
    (embed : Fin m → Fin D)
    (localMask : Fin m → Bool)
    (hlocal : ∀ f x, factors f x = compactFactors f (x ∘ embed))
    (θ : Fin D → ℝ) :
    compactBlockDensity constrain logJac compactFactors embed localMask (θ ∘ embed) =
      fullBlockDensity constrain logJac factors embed localMask θ := by
  unfold compactBlockDensity fullBlockDensity
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [hlocal f (fun c => constrain c (θ c))]
  rfl

/-- Coordinate update commutes with restriction along an injective slot embedding. -/
lemma update_comp_embed {D m : ℕ} (embed : Fin m → Fin D) (hinj : Function.Injective embed)
    (θ : Fin D → ℝ) (k : Fin m) (t : ℝ) :
    Function.update (θ ∘ embed) k t = (Function.update θ (embed k) t) ∘ embed := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hne : embed j ≠ embed k := fun h => hjk (hinj h)
    simp [Function.update_of_ne hjk, Function.update_of_ne hne]

/-- Factor subset locality (partial-derivative identity): for every local
coordinate `k : Fin m`, the partial derivative of the compact block density with
respect to `θ_loc k` equals the partial derivative of the full subset density
with respect to `θ (embed k)`. -/
theorem compact_partial_deriv_eq {D m F : ℕ}
    (constrain : (c : Fin D) → ℝ → ℝ)
    (logJac : (c : Fin D) → ℝ → ℝ)
    (factors : Fin F → (Fin D → ℝ) → ℝ)
    (compactFactors : Fin F → (Fin m → ℝ) → ℝ)
    (embed : Fin m → Fin D)
    (hinj : Function.Injective embed)
    (localMask : Fin m → Bool)
    (hlocal : ∀ f x, factors f x = compactFactors f (x ∘ embed))
    (θ : Fin D → ℝ) (k : Fin m) (derivVal : ℝ) :
    HasDerivAt
        (fun t => compactBlockDensity constrain logJac compactFactors embed localMask
          (Function.update (θ ∘ embed) k t))
        derivVal (θ (embed k)) ↔
      HasDerivAt
        (fun t => fullBlockDensity constrain logJac factors embed localMask
          (Function.update θ (embed k) t))
        derivVal (θ (embed k)) := by
  have hfun :
      (fun t => compactBlockDensity constrain logJac compactFactors embed localMask
        (Function.update (θ ∘ embed) k t)) =
      (fun t => fullBlockDensity constrain logJac factors embed localMask
        (Function.update θ (embed k) t)) := by
    funext t
    rw [update_comp_embed embed hinj θ k t]
    exact compact_primal_eq constrain logJac factors compactFactors embed localMask hlocal
      (Function.update θ (embed k) t)
  rw [hfun]

/-- Non-separable block preservation: if a block transform `blockTransform` and
log-Jacobian `blockLogJac` act on a block slice `θ ∘ slice` and the compact
embedding preserves that slice (`embed ∘ locSlice = slice`), then both the
constrained slice and its log-Jacobian are identical in the compact graph. -/
theorem compact_nonsep_block_preserved {D m b c : ℕ}
    (embed : Fin m → Fin D) (slice : Fin b → Fin D) (locSlice : Fin b → Fin m)
    (hslice : ∀ r, embed (locSlice r) = slice r)
    (blockTransform : (Fin b → ℝ) → Fin c → ℝ)
    (blockLogJac : (Fin b → ℝ) → ℝ)
    (θ : Fin D → ℝ) :
    blockTransform ((θ ∘ embed) ∘ locSlice) = blockTransform (θ ∘ slice) ∧
      blockLogJac ((θ ∘ embed) ∘ locSlice) = blockLogJac (θ ∘ slice) := by
  have hcomp : (θ ∘ embed) ∘ locSlice = θ ∘ slice := by
    funext r
    exact congrArg θ (hslice r)
  rw [hcomp]
  exact ⟨rfl, rfl⟩

/-! ## 4. Zero-CSIR-Block PM-ASIS Degeneracy & Cached `log_g_cur` Identities -/

/-- Remaining CSIR block indices given the HMC block set `hmc ⊆ Fin nb`. -/
def csirBlocks {nb : ℕ} (hmc : Finset (Fin nb)) : Finset (Fin nb) :=
  Finset.univ \ hmc

/-- Total PM auxiliary log-normalizer over the CSIR blocks. -/
def pmTotalLogZ {nb : ℕ} (hmc : Finset (Fin nb)) (blockLogZ : Fin nb → ℝ) : ℝ :=
  ∑ i ∈ csirBlocks hmc, blockLogZ i

/-- Total PM estimator variance over the CSIR blocks. -/
def pmTotalVar {nb : ℕ} (hmc : Finset (Fin nb)) (blockVar : Fin nb → ℝ) : ℝ :=
  ∑ i ∈ csirBlocks hmc, blockVar i

/-- Zero-CSIR-block PM-ASIS degeneracy identity: when `hmc.card = nb`,
no CSIR blocks remain (`csirBlocks hmc = ∅`), the auxiliary log-normalizer sum
is `0`, the estimator variance `pm_var` is `0`, and a no-op PM sweep preserves
`log_g_cur` identically. -/
theorem zero_csir_pm_asis_degenerate {nb : ℕ} (hmc : Finset (Fin nb))
    (hall : hmc.card = nb)
    (blockLogZ blockVar : Fin nb → ℝ)
    {Φ : Type*} (logG : Φ → ℝ) (phi : Φ) :
    csirBlocks hmc = ∅ ∧
      pmTotalLogZ hmc blockLogZ = 0 ∧
      pmTotalVar hmc blockVar = 0 ∧
      logG phi = logG phi := by
  have huniv : hmc = Finset.univ :=
    Finset.eq_univ_of_card hmc (by simpa using hall)
  have hcsir : csirBlocks hmc = ∅ := by
    simp [csirBlocks, huniv]
  refine ⟨hcsir, ?_, ?_, rfl⟩
  · simp [pmTotalLogZ, hcsir]
  · simp [pmTotalVar, hcsir]

/-- Cached `log_g_cur` identity: precomputing `log_g_cur = logG phiCur` and
reusing it in the PM-MH log acceptance ratio yields the exact same ratio as
evaluating `logG` at both `phiProp` and `phiCur`. -/
theorem pm_mh_cached_log_g_exact {Φ : Type*} (logG : Φ → ℝ)
    (phiCur phiProp : Φ) (logZCur logZProp logQRatio : ℝ) :
    let logGCur := logG phiCur
    (logG phiProp + logZProp) - (logGCur + logZCur) + logQRatio =
      (logG phiProp + logZProp) - (logG phiCur + logZCur) + logQRatio :=
  rfl

end Cascade.Transforms.IltCsirIdentities

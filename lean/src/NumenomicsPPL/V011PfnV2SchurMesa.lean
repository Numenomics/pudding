import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DependentBijector
import NumenomicsPPL.SoundRewrite

/-!
# `NumenomicsPPL.V011PfnV2SchurMesa` — PFN v2 Mesa-Newton, Bounded-Tail Coupling, & Schur Student-t

Formalizes exact algebraic, differential, measure-theoretic, and finite-sample properties matching
`crates/numenomics-sbi/src/pfn_v2/` (`numenomics#448`):

## Part 1 — Row-Permutation-Invariant Mesa-Newton Operator & SPD Cholesky Whitening (`mesa_newton.rs`)
* **Masked Cauchy robust scale estimator** `mesaRobustScaleStep` & `mesaRobustScale`:
  strict positivity (`≥ 1 / 1000 > 0`) and exact invariance under any row permutation
  `σ : Equiv.Perm (Fin N)`.
* **Weighted Mesa precision & score gradient** `mesaPrecision`, `mesaScoreGrad`, damped Newton
  step `mesaStep`, and `K`-step fixed-point operator `mesaIterate`:
  exact `σ`-invariance under every row permutation `σ : Equiv.Perm (Fin N)`; exact
  row-masking semantics for `mesaPrecision` and `mesaScoreGrad` (invalid rows with `valid i = 0`
  contribute identically `0`).
* **Strict SPD & Cholesky whitening:**
  `priorPrecision L0 ε = L0 * L0ᵀ + ε • 1` (`ε > 0`) is strictly `PosDef`, and `mesaPrecision`
  is strictly `PosDef` for `Λ.PosDef` and nonnegative `ε, τ, valid, ω`;
  any lower-triangular Cholesky factor `L` with positive diagonal satisfying `P = L * Lᵀ` yields
  `L.det = ∏ i, L i i > 0`, `P.PosDef`, exact whitening `L⁻¹ * P * (L⁻¹)ᵀ = 1`,
  `P⁻¹ = (L⁻¹)ᵀ * L⁻¹` strictly `PosDef`, `P.det = (∏ i, L i i) ^ 2`, and
  `log P.det = 2 * ∑ i, log (L i i)`.
* **Negative control:** explicit `N = 2` position-weighted row encoder witness breaking
  row-permutation invariance.

## Part 2 — `asinh`-Bounded Bijective Affine Coupling Layer (`bijective_flow.rs`)
* **Exact global bijectivity:** single coupling map (`boundedCouplingFwd`/`boundedCouplingInv`),
  orthogonal-rotated coupling layer (`couplingLayerFwd`/`couplingLayerInv`, `Qᵀ * Q = 1`), and
  arbitrary finite `List` composition (`flowFwd`/`flowInv`) satisfy exact left/right inverses
  for all inputs and arbitrary conditioners.
* **Genuine Fréchet derivative (`HasFDerivAt`) & exact log-determinant Jacobian:**
  exact `HasFDerivAt` for `boundedTanh`, `maskedAsinh`, `boundedCouplingFwd`, and
  `couplingLayerFwd`; two-block triangular determinant `det J_coup = exp(∑ s_j) > 0`;
  orthogonal-layer `|det J_layer| = exp(∑ s_j)` and `log |det J_layer| = ∑ s_j`;
  single-layer and `L`-layer inverse log-det cancellation; Lebesgue change of variables
  (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), pushforward density normalization,
  and `SoundRewrite` equivalence.
* **Bounded-tail & finite-log-density preservation:**
  strict parameter bounds `|s_j| < s_max` and `|t_j| < t_max`, uniform log-det bound
  `|log |det J_layer|| ≤ D * s_max`, two-sided linear coordinate growth envelope, Euclidean norm
  linear envelope, and iterated `L`-layer norm envelope ruling out super-exponential blowup.
* **Negative control:** explicit `D = 2` unbounded linear-scale coupling (`s(x₀) = x₀`) exhibiting
  unbounded `log |det J|` and super-linear exponential coordinate blowup.

## Part 3 — Exact Schur-Complement Student-t Predictive Law (`lofi_schur.rs`) & Dyadic Conformal Coverage
* **Schur complement & Sherman–Morrison–Woodbury:**
  symmetric block LDU congruence, `PosDef` preservation from `A.PosDef` and `S.PosDef`,
  exact block determinant `det = det(A) * det(S)`, general rank-`k` Woodbury inverse & matrix
  determinant lemma, and rank-1 Sherman–Morrison specialization with strict denominator positivity.
* **Exact finite scale-mixture of MVNs (`SchurStudentTLaw`):**
  component SPD `Σ_q = Σ_e + λ_q • diag(σ²)`, exact joint Lebesgue normalization `∫⁻ = 1`,
  and exact 1D coordinate marginal-mixture density properties (positive component variance
  `(Σ_e)_{jj} + λ_q σ_j²`, unit 1D integral, exact mean `μ_j`, and exact positive mixture
  variance `(Σ_e)_{jj} + (∑ w_q λ_q) σ_j²`).
* **Exact dyadic split-conformal rank & ceiling-ratio bound:**
  `conformalRank m a M = ((m + 1) * (M - a) + M - 1) / M`, exact ceiling inequalities,
  deterministic finite-sample rank-ratio bound `conformalRank m a M / (m + 1) ≥ 1 - a / M`,
  and exact `InsufficientData` boundary `conformalRank m a M ≤ m ↔ M ≤ (m + 1) * a`.

## Part 4 — Concrete Non-Vacuity Witnesses
* Concrete `N = 2, p = 2` Mesa-Newton & Cholesky witness, concrete `D = 2` `asinh`-bounded
  coupling witness, and concrete `m = 2, Q = 2` Schur scale-mixture + `M = 2^24` dyadic
  conformal-rank witness.
-/

noncomputable section

open Real Matrix MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal

namespace NumenomicsPPL

/-! ## Shared Helpers -/

/-- Squared Euclidean norm `∑ i, (u i)^2` on `Fin d → ℝ`. -/
def pfnVecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (u i) ^ 2

private lemma pfnVecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ pfnVecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma pfnVecNormSq_eq_dot {d : ℕ} (u : Fin d → ℝ) : pfnVecNormSq u = u ⬝ᵥ u := by
  unfold pfnVecNormSq dotProduct
  exact Finset.sum_congr rfl fun _ _ => sq _

private lemma pfnVecNormSq_orth_mulVec {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin d → ℝ) :
    pfnVecNormSq (Q *ᵥ z) = pfnVecNormSq z := by
  rw [pfnVecNormSq_eq_dot, pfnVecNormSq_eq_dot, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, hQ, one_mulVec]

private lemma toLin'_clm_det' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ((Matrix.toLin' M).toContinuousLinearMap).det = M.det := by
  change LinearMap.det (Matrix.mulVecLin M) = M.det
  exact Matrix.det_mulVecLin M

private lemma outer_posSemidef {p : ℕ} (x : Fin p → ℝ) :
    (Matrix.of fun a b : Fin p => x a * x b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, mul_comm]
  · intro v
    have hquad : star v ⬝ᵥ (Matrix.of fun a b : Fin p => x a * x b) *ᵥ v = (x ⬝ᵥ v) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hquad]
    exact sq_nonneg _

/-! ## Part 1: Row-Permutation-Invariant Mesa-Newton Operator & SPD Cholesky Whitening -/

/-- Cauchy IRLS weight `1 / (1 + (|r| / s)^2)` used in `masked_robust_scale`. -/
def mesaCauchyWeight (r s : ℝ) : ℝ :=
  (1 + (|r| / s) ^ 2)⁻¹

/-- Single masked Cauchy robust scale update matching `masked_robust_scale` in `mesa_newton.rs`:
`max (1 / 1000) ((14826 / 10000) * (num / max den (1 / 1000000)))`. -/
def mesaRobustScaleStep {N : ℕ} (valid resid : Fin N → ℝ) (s : ℝ) : ℝ :=
  let num := ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s * |resid i|
  let den := ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s
  max (1 / 1000 : ℝ) ((14826 / 10000 : ℝ) * (num / max den (1 / 1000000 : ℝ)))

/-- `K`-step iterated masked Cauchy robust scale estimator `mesaRobustScale`. -/
def mesaRobustScale {N : ℕ} : ℕ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ
  | 0, _, _, s0 => s0
  | k + 1, valid, resid, s0 =>
      mesaRobustScaleStep valid resid (mesaRobustScale k valid resid s0)

/-- Row-wise rank-1 outer product `x xᵀ`. -/
def mesaRowPrecTerm {p : ℕ} (x : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => x a * x b

/-- Weighted Mesa precision matrix `H(w) = Λ + ε I + ∑_i (valid_i * τ * ω_i) x_i x_iᵀ`. -/
def mesaPrecision {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega : Fin N → ℝ) (X : Fin N → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Λ + ε • (1 : Matrix (Fin p) (Fin p) ℝ) +
    ∑ i : Fin N, (valid i * τ * omega i) • mesaRowPrecTerm (X i)

/-- Weighted Mesa score gradient `g(w) = ∑_i (valid_i * τ * s_i) x_i`. -/
def mesaScoreGrad {N p : ℕ}
    (τ : ℝ) (valid score : Fin N → ℝ) (X : Fin N → Fin p → ℝ) : Fin p → ℝ :=
  ∑ i : Fin N, (valid i * τ * score i) • X i

/-- Row-wise linear-predictor residual `r_i(w) = y_i - x_i ⬝ᵥ w`. -/
def mesaResidual {N p : ℕ} (X : Fin N → Fin p → ℝ) (y : Fin N → ℝ) (w : Fin p → ℝ) : Fin N → ℝ :=
  fun i => y i - X i ⬝ᵥ w

/-- Single damped Mesa-Newton update `w' = w + γ H(w)⁻¹ (g(w) - Λ (w - μ₀))` with row-wise
likelihood kernels `(rowOmega, rowScore)` depending only on row `i`'s `(x_i, y_i, valid_i, obs_i)`,
current weights `w`, and the permutation-invariant robust scale `robSd`. -/
def mesaStep {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (w : Fin p → ℝ) : Fin p → ℝ :=
  let robSd := mesaRobustScale scaleSteps valid (mesaResidual X y w) s0
  let H := mesaPrecision Λ ε τ valid
    (fun i => rowOmega (X i) (y i) (valid i) (obs i) w robSd) X
  let g := mesaScoreGrad τ valid
    (fun i => rowScore (X i) (y i) (valid i) (obs i) w robSd) X
  w + γ • (H⁻¹ *ᵥ (g - Λ *ᵥ (w - μ0)))

/-- `K`-step iterated Mesa-Newton fixed-point operator `mesaIterate K`. -/
def mesaIterate {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ) :
    ℕ → (Fin p → ℝ) → (Fin p → ℝ)
  | 0, w => w
  | k + 1, w =>
      mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs
        (mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs k w)

/-- Prior precision matrix `Λ = L₀ L₀ᵀ + ε I`. -/
def priorPrecision {p : ℕ} (L0 : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  L0 * L0ᵀ + ε • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Non-symmetric position-weighted row aggregator `∑_i (i + 1) x_i` (negative control). -/
def posWeightedScore {N p : ℕ} (X : Fin N → Fin p → ℝ) : Fin p → ℝ :=
  ∑ i : Fin N, (((i : ℕ) + 1 : ℝ)) • X i

theorem mesaCauchyWeight_pos (r s : ℝ) : 0 < mesaCauchyWeight r s := by
  unfold mesaCauchyWeight
  have h : 0 < 1 + (|r| / s) ^ 2 := by positivity
  exact inv_pos.mpr h

theorem mesaCauchyWeight_le_one (r s : ℝ) : mesaCauchyWeight r s ≤ 1 := by
  unfold mesaCauchyWeight
  have h1 : 1 ≤ 1 + (|r| / s) ^ 2 := by linarith [sq_nonneg (|r| / s)]
  exact inv_le_one_of_one_le₀ h1

theorem mesaRobustScaleStep_pos {N : ℕ} (valid resid : Fin N → ℝ) (s : ℝ) :
    0 < mesaRobustScaleStep valid resid s := by
  unfold mesaRobustScaleStep
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1000) (le_max_left _ _)

theorem mesaRobustScale_pos {N : ℕ} (K : ℕ) (valid resid : Fin N → ℝ) {s0 : ℝ}
    (hs0 : 0 < s0) :
    0 < mesaRobustScale K valid resid s0 := by
  cases K with
  | zero => exact hs0
  | succ k => exact mesaRobustScaleStep_pos valid resid _

theorem mesaRobustScaleStep_perm_invariant {N : ℕ}
    (valid resid : Fin N → ℝ) (s : ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaRobustScaleStep (valid ∘ σ) (resid ∘ σ) s = mesaRobustScaleStep valid resid s := by
  unfold mesaRobustScaleStep
  have hnum :
      (∑ i : Fin N, (valid ∘ σ) i * mesaCauchyWeight ((resid ∘ σ) i) s * |(resid ∘ σ) i|) =
        ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s * |resid i| :=
    Equiv.sum_comp σ (fun i => valid i * mesaCauchyWeight (resid i) s * |resid i|)
  have hden :
      (∑ i : Fin N, (valid ∘ σ) i * mesaCauchyWeight ((resid ∘ σ) i) s) =
        ∑ i : Fin N, valid i * mesaCauchyWeight (resid i) s :=
    Equiv.sum_comp σ (fun i => valid i * mesaCauchyWeight (resid i) s)
  simp only [hnum, hden]

theorem mesaRobustScale_perm_invariant {N : ℕ}
    (K : ℕ) (valid resid : Fin N → ℝ) (s0 : ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaRobustScale K (valid ∘ σ) (resid ∘ σ) s0 = mesaRobustScale K valid resid s0 := by
  induction K with
  | zero => rfl
  | succ k ih =>
      simp only [mesaRobustScale, ih]
      exact mesaRobustScaleStep_perm_invariant valid resid _ σ

theorem mesaPrecision_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega : Fin N → ℝ) (X : Fin N → Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaPrecision Λ ε τ (valid ∘ σ) (omega ∘ σ) (X ∘ σ) =
      mesaPrecision Λ ε τ valid omega X := by
  unfold mesaPrecision
  congr 1
  exact Equiv.sum_comp σ (fun i => (valid i * τ * omega i) • mesaRowPrecTerm (X i))

theorem mesaScoreGrad_perm_invariant {N p : ℕ}
    (τ : ℝ) (valid score : Fin N → ℝ) (X : Fin N → Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaScoreGrad τ (valid ∘ σ) (score ∘ σ) (X ∘ σ) =
      mesaScoreGrad τ valid score X := by
  unfold mesaScoreGrad
  exact Equiv.sum_comp σ (fun i => (valid i * τ * score i) • X i)

theorem mesaStep_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (w : Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore (X ∘ σ) (y ∘ σ) (valid ∘ σ) (obs ∘ σ) w =
      mesaStep Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs w := by
  have hres : mesaResidual (X ∘ σ) (y ∘ σ) w = mesaResidual X y w ∘ σ := rfl
  have hsd :
      mesaRobustScale scaleSteps (valid ∘ σ) (mesaResidual (X ∘ σ) (y ∘ σ) w) s0 =
        mesaRobustScale scaleSteps valid (mesaResidual X y w) s0 := by
    rw [hres]
    exact mesaRobustScale_perm_invariant scaleSteps valid (mesaResidual X y w) s0 σ
  unfold mesaStep
  dsimp only
  rw [hsd]
  set sd := mesaRobustScale scaleSteps valid (mesaResidual X y w) s0
  have hH :
      mesaPrecision Λ ε τ (valid ∘ σ)
          (fun i => rowOmega ((X ∘ σ) i) ((y ∘ σ) i) ((valid ∘ σ) i) ((obs ∘ σ) i) w sd)
          (X ∘ σ) =
        mesaPrecision Λ ε τ valid
          (fun i => rowOmega (X i) (y i) (valid i) (obs i) w sd) X :=
    mesaPrecision_perm_invariant Λ ε τ valid
      (fun i => rowOmega (X i) (y i) (valid i) (obs i) w sd) X σ
  have hg :
      mesaScoreGrad τ (valid ∘ σ)
          (fun i => rowScore ((X ∘ σ) i) ((y ∘ σ) i) ((valid ∘ σ) i) ((obs ∘ σ) i) w sd)
          (X ∘ σ) =
        mesaScoreGrad τ valid
          (fun i => rowScore (X i) (y i) (valid i) (obs i) w sd) X :=
    mesaScoreGrad_perm_invariant τ valid
      (fun i => rowScore (X i) (y i) (valid i) (obs i) w sd) X σ
  rw [hH, hg]

theorem mesaIterate_perm_invariant {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (μ0 : Fin p → ℝ)
    (ε τ γ s0 : ℝ) (scaleSteps : ℕ)
    (rowOmega rowScore : (Fin p → ℝ) → ℝ → ℝ → ℝ → (Fin p → ℝ) → ℝ → ℝ)
    (X : Fin N → Fin p → ℝ) (y valid obs : Fin N → ℝ)
    (K : ℕ) (w : Fin p → ℝ) (σ : Equiv.Perm (Fin N)) :
    mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore (X ∘ σ) (y ∘ σ) (valid ∘ σ) (obs ∘ σ) K w =
      mesaIterate Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs K w := by
  induction K with
  | zero => rfl
  | succ k ih =>
      simp only [mesaIterate, ih]
      exact mesaStep_perm_invariant Λ μ0 ε τ γ s0 scaleSteps rowOmega rowScore X y valid obs _ σ

theorem mesaPrecision_mask_invariance {N p : ℕ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (ε τ : ℝ)
    (valid omega omega' : Fin N → ℝ) (X X' : Fin N → Fin p → ℝ)
    (hmask : ∀ i, valid i ≠ 0 → omega i = omega' i ∧ X i = X' i) :
    mesaPrecision Λ ε τ valid omega X = mesaPrecision Λ ε τ valid omega' X' := by
  unfold mesaPrecision
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : valid i = 0
  · simp [hv]
  · obtain ⟨hω, hX⟩ := hmask i hv
    rw [hω, hX]

theorem mesaScoreGrad_mask_invariance {N p : ℕ}
    (τ : ℝ) (valid score score' : Fin N → ℝ) (X X' : Fin N → Fin p → ℝ)
    (hmask : ∀ i, valid i ≠ 0 → score i = score' i ∧ X i = X' i) :
    mesaScoreGrad τ valid score X = mesaScoreGrad τ valid score' X' := by
  unfold mesaScoreGrad
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : valid i = 0
  · simp [hv]
  · obtain ⟨hs, hX⟩ := hmask i hv
    rw [hs, hX]

theorem priorPrecision_posDef {p : ℕ} (L0 : Matrix (Fin p) (Fin p) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (priorPrecision L0 ε).PosDef := by
  unfold priorPrecision
  have h1 : (L0 * L0ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L0
  have h2 : (ε • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hε
  simpa [add_comm] using h2.add_posSemidef h1

theorem mesaPrecision_posDef {N p : ℕ}
    {Λ : Matrix (Fin p) (Fin p) ℝ} {ε τ : ℝ}
    {valid omega : Fin N → ℝ} {X : Fin N → Fin p → ℝ}
    (hΛ : Λ.PosDef) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hvalid : ∀ i, 0 ≤ valid i) (homega : ∀ i, 0 ≤ omega i) :
    (mesaPrecision Λ ε τ valid omega X).PosDef := by
  unfold mesaPrecision
  have hεI : (ε • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hε
  have hsum : (∑ i : Fin N, (valid i * τ * omega i) • mesaRowPrecTerm (X i)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have hsymm : ∀ i : Fin N, ((valid i * τ * omega i) • mesaRowPrecTerm (X i))ᴴ =
          (valid i * τ * omega i) • mesaRowPrecTerm (X i) := fun i => by
        ext a b
        simp [mesaRowPrecTerm, Matrix.conjTranspose_apply, mul_comm]
      show (∑ i : Fin N, (valid i * τ * omega i) • mesaRowPrecTerm (X i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => hsymm i
    · intro v
      have hlin : (∑ i : Fin N, (valid i * τ * omega i) • mesaRowPrecTerm (X i)) *ᵥ v =
          ∑ i : Fin N, ((valid i * τ * omega i) • mesaRowPrecTerm (X i)) *ᵥ v := by
        ext a
        simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_apply]
        rw [Finset.sum_comm]
      rw [hlin, dotProduct_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hcoeff : 0 ≤ valid i * τ * omega i := mul_nonneg (mul_nonneg (hvalid i) hτ) (homega i)
      have hterm := (outer_posSemidef (X i)).smul hcoeff
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hterm).2 v
  exact (hΛ.add_posSemidef hεI).add_posSemidef hsum

theorem cholesky_lower_det_pos {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i) :
    L.det = (∏ i : Fin p, L i i) ∧ 0 < L.det := by
  have hdet : L.det = ∏ i : Fin p, L i i := lower_triangular_det_eq_prod L hlow
  exact ⟨hdet, hdet.symm ▸ Finset.prod_pos fun i _ => hdiag i⟩

theorem cholesky_posDef_of_factor {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    P.PosDef := by
  have hdet_pos : 0 < L.det := (cholesky_lower_det_pos hlow hdiag).2
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  rw [hP, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (L * Lᵀ)ᴴ = L * Lᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro x hx
    set z := Lᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      have hunitT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
      calc
        x = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ x := (one_mulVec x).symm
        _ = (Lᵀ⁻¹ * Lᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul Lᵀ hunitT]
        _ = Lᵀ⁻¹ *ᵥ z := by rw [mulVec_mulVec]
        _ = Lᵀ⁻¹ *ᵥ 0 := by rw [hz0]
        _ = 0 := mulVec_zero _
    have hquad : star x ⬝ᵥ (L * Lᵀ) *ᵥ x = ∑ i : Fin p, (z i) ^ 2 := by
      simp only [star_trivial]
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      change z ⬝ᵥ z = _
      unfold dotProduct
      exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, z i₀ ≠ 0 := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun i _ => sq_nonneg (z i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

theorem cholesky_whitening_exact {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    L⁻¹ * P * (L⁻¹)ᵀ = 1 ∧ P⁻¹ = (L⁻¹)ᵀ * L⁻¹ ∧ P⁻¹.PosDef := by
  have hdet_pos : 0 < L.det := (cholesky_lower_det_pos hlow hdiag).2
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hPpos : P.PosDef := cholesky_posDef_of_factor hlow hdiag hP
  have hwhite : L⁻¹ * P * (L⁻¹)ᵀ = 1 := by
    calc
      L⁻¹ * P * (L⁻¹)ᵀ = L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ := by rw [hP]
      _ = (L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (L⁻¹ * L) * (L⁻¹ * L)ᵀ := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul L hunit, Matrix.transpose_one, Matrix.one_mul]
  have hPinv : P⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      P * ((L⁻¹)ᵀ * L⁻¹) = (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) := by rw [hP]
      _ = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [← Matrix.transpose_mul]
      _ = L * L⁻¹ := by rw [Matrix.nonsing_inv_mul L hunit, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hunit
  exact ⟨hwhite, hPinv, hPpos.inv⟩

theorem cholesky_det_and_logDet {p : ℕ} {P L : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ i j : Fin p, i < j → L i j = 0)
    (hdiag : ∀ i : Fin p, 0 < L i i)
    (hP : P = L * Lᵀ) :
    P.det = (∏ i : Fin p, L i i) ^ 2 ∧
      Real.log P.det = 2 * ∑ i : Fin p, Real.log (L i i) := by
  obtain ⟨hLdet, hLpos⟩ := cholesky_lower_det_pos hlow hdiag
  have hPdet : P.det = (∏ i : Fin p, L i i) ^ 2 := by
    rw [hP, Matrix.det_mul, Matrix.det_transpose, hLdet, sq]
  have hlog : Real.log P.det = 2 * ∑ i : Fin p, Real.log (L i i) := by
    rw [hPdet, Real.log_pow, Real.log_prod fun i _ => (hdiag i).ne']
    push_cast
    ring
  exact ⟨hPdet, hlog⟩

/-- Negative control: an index-dependent row weight (`i + 1`) strictly breaks row-permutation
invariance on `N = 2, p = 1`. -/
theorem posWeightedScore_breaks_perm_invariance :
    ∃ (X : Fin 2 → Fin 1 → ℝ) (σ : Equiv.Perm (Fin 2)),
      posWeightedScore (X ∘ σ) ≠ posWeightedScore X := by
  refine ⟨fun i _ => if i = 0 then (1 : ℝ) else 0, Equiv.swap 0 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp [posWeightedScore, Fin.sum_univ_two] at h0

/-! ## Part 2: `asinh`-Bounded Bijective Affine Coupling Layer (`bijective_flow.rs`) -/

/-- Smooth bounded squashing `B * tanh(u / B)` used for coupling scales (`s_max`) and shifts
(`t_max`) in `BoundedTailBijectiveFlow`. -/
def boundedTanh (bound u : ℝ) : ℝ :=
  bound * Real.tanh (u / bound)

/-- Masked `asinh` conditioner input: applies `Real.arsinh` to masked (`m j = true`) coordinates
and zeroes active (`m j = false`) coordinates. -/
def maskedAsinh {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j => if m j then Real.arsinh (x j) else 0

/-- Exact Fréchet derivative of `maskedAsinh m` at `x`. -/
def maskedAsinhCLM {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) :
    (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if m j then (Real.sqrt (1 + (x j) ^ 2))⁻¹ • ContinuousLinearMap.proj (R := ℝ) j else 0

/-- Bounded affine coupling log-scale `s_j(x) = s_max * tanh(rawS(asinh(x_m))_j / s_max) * (1 - m_j)`. -/
def couplingScale {D : ℕ} (sMax : ℝ) (m : Fin D → Bool)
    (rawS : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) : ℝ :=
  if m j then 0 else boundedTanh sMax (rawS (maskedAsinh m x) j)

/-- Bounded affine coupling shift `t_j(x) = t_max * tanh(rawT(asinh(x_m))_j / t_max) * (1 - m_j)`. -/
def couplingShift {D : ℕ} (tMax : ℝ) (m : Fin D → Bool)
    (rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) : ℝ :=
  if m j then 0 else boundedTanh tMax (rawT (maskedAsinh m x) j)

/-- Forward `asinh`-bounded affine coupling map: masked coordinates pass through identically,
active coordinates undergo `x_j * exp(s_j) + t_j`. -/
def boundedCouplingFwd {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j =>
    if m j then x j
    else x j * Real.exp (couplingScale sMax m rawS x j) + couplingShift tMax m rawT x j

/-- Exact analytical inverse of `boundedCouplingFwd`. -/
def boundedCouplingInv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (y : Fin D → ℝ) : Fin D → ℝ :=
  fun j =>
    if m j then y j
    else (y j - couplingShift tMax m rawT y j) * Real.exp (-(couplingScale sMax m rawS y j))

/-- Parameters of a single orthogonal-rotated `asinh`-bounded coupling layer. -/
structure CouplingLayerParams (D : ℕ) where
  sMax : ℝ
  tMax : ℝ
  m : Fin D → Bool
  Q : Matrix (Fin D) (Fin D) ℝ
  rawS : (Fin D → ℝ) → Fin D → ℝ
  rawT : (Fin D → ℝ) → Fin D → ℝ

/-- Forward map of a single orthogonal-rotated coupling layer `z ↦ coupling(Q z)`. -/
def couplingLayerFwd {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) : Fin D → ℝ :=
  boundedCouplingFwd L.sMax L.tMax L.m L.rawS L.rawT (L.Q *ᵥ z)

/-- Exact inverse of a single orthogonal-rotated coupling layer `y ↦ Qᵀ coupling⁻¹(y)`. -/
def couplingLayerInv {D : ℕ} (L : CouplingLayerParams D) (y : Fin D → ℝ) : Fin D → ℝ :=
  L.Qᵀ *ᵥ boundedCouplingInv L.sMax L.tMax L.m L.rawS L.rawT y

/-- Forward log-abs-det Jacobian `∑_j s_j(Q z)` of a single orthogonal-rotated coupling layer. -/
def couplingLayerLogDetFwd {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, couplingScale L.sMax L.m L.rawS (L.Q *ᵥ z) j

/-- Inverse log-abs-det Jacobian `-∑_j s_j(y)` of a single orthogonal-rotated coupling layer. -/
def couplingLayerLogDetInv {D : ℕ} (L : CouplingLayerParams D) (y : Fin D → ℝ) : ℝ :=
  -(∑ j : Fin D, couplingScale L.sMax L.m L.rawS y j)

/-- Multi-layer forward composition `flowFwd` over a finite `List` of coupling layers. -/
def flowFwd {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], z => z
  | L :: Ls, z => flowFwd Ls (couplingLayerFwd L z)

/-- Multi-layer inverse composition `flowInv` over a finite `List` of coupling layers. -/
def flowInv {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], y => y
  | L :: Ls, y => couplingLayerInv L (flowInv Ls y)

/-- Multi-layer additive forward log-abs-det Jacobian `flowLogDetFwd`. -/
def flowLogDetFwd {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → ℝ
  | [], _ => 0
  | L :: Ls, z => couplingLayerLogDetFwd L z + flowLogDetFwd Ls (couplingLayerFwd L z)

/-- Multi-layer additive inverse log-abs-det Jacobian `flowLogDetInv`. -/
def flowLogDetInv {D : ℕ} : List (CouplingLayerParams D) → (Fin D → ℝ) → ℝ
  | [], _ => 0
  | L :: Ls, y => flowLogDetInv Ls y + couplingLayerLogDetInv L (flowInv Ls y)

/-- Exact Fréchet derivative CLM of `boundedCouplingFwd` at `x` given conditioner derivatives
`dRawS`, `dRawT` at `maskedAsinh m x`. -/
def boundedCouplingFDeriv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
  let u := maskedAsinh m x
  let dU := maskedAsinhCLM m x
  ContinuousLinearMap.pi fun j =>
    if m j then
      ContinuousLinearMap.proj (R := ℝ) j
    else
      let sj := boundedTanh sMax (rawS u j)
      let dsj := ((Real.cosh (rawS u j / sMax))⁻¹ ^ 2) • (dRawS j).comp dU
      let dtj := ((Real.cosh (rawT u j / tMax))⁻¹ ^ 2) • (dRawT j).comp dU
      Real.exp sj • ContinuousLinearMap.proj (R := ℝ) j +
        (x j * Real.exp sj) • dsj + dtj

/-- Jacobian matrix `(J)_{i, j} = (DF (e_j))_i` of `boundedCouplingFwd`. -/
def boundedCouplingJac {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  jacobianMatrix (boundedCouplingFDeriv sMax tMax m rawS rawT dRawS dRawT x)

/-- Jacobian matrix of a full orthogonal-rotated coupling layer `J_coup(Q z) * Q`. -/
def couplingLayerJac {D : ℕ} (L : CouplingLayerParams D)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  boundedCouplingJac L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z) * L.Q

/-- Iterated `L`-layer linear norm-envelope additive constant `C_L`. -/
def flowNormEnvelopeConst (D : ℕ) (sMax tMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.exp sMax * flowNormEnvelopeConst D sMax tMax n + Real.sqrt (D : ℝ) * tMax

/-- Unbounded-scale `D = 2` coupling map `(x₀, x₁) ↦ (x₀, x₁ exp(x₀))` (negative control). -/
def unboundedCoupling2 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 1 * Real.exp (x 0)]

/-- Exact Jacobian matrix of `unboundedCoupling2`. -/
def unboundedCoupling2Jac (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; x 1 * Real.exp (x 0), Real.exp (x 0)]

private lemma abs_tanh_lt_one' (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hlt : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x]

private lemma hasDerivAt_tanh' (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [hfun]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  convert hdiv using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]
  nlinarith

theorem boundedTanh_abs_lt {bound : ℝ} (hb : 0 < bound) (u : ℝ) :
    |boundedTanh bound u| < bound := by
  unfold boundedTanh
  rw [abs_mul, abs_of_pos hb]
  simpa using mul_lt_mul_of_pos_left (abs_tanh_lt_one' (u / bound)) hb

theorem hasDerivAt_boundedTanh {bound : ℝ} (hb : bound ≠ 0) (u : ℝ) :
    HasDerivAt (boundedTanh bound) ((Real.cosh (u / bound))⁻¹ ^ 2) u := by
  unfold boundedTanh
  have hlin : HasDerivAt (fun y : ℝ => y / bound) bound⁻¹ u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const bound⁻¹
  have hcomp := (hasDerivAt_tanh' (u / bound)).comp u hlin
  have hmul : HasDerivAt (fun y : ℝ => bound * Real.tanh (y / bound))
      (bound * ((Real.cosh (u / bound))⁻¹ ^ 2 * bound⁻¹)) u :=
    hcomp.const_mul bound
  convert hmul using 1
  field_simp [hb]

theorem maskedAsinh_eq_arsinh_mul_mask {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) (j : Fin D) :
    maskedAsinh m x j = Real.arsinh (if m j then x j else 0) := by
  unfold maskedAsinh
  cases m j <;> simp [Real.arsinh_zero]

theorem maskedAsinh_hasFDerivAt {D : ℕ} (m : Fin D → Bool) (x : Fin D → ℝ) :
    HasFDerivAt (maskedAsinh m) (maskedAsinhCLM m x) x := by
  refine hasFDerivAt_pi.mpr fun j => ?_
  unfold maskedAsinh
  cases hm : m j
  · simpa using hasFDerivAt_const (0 : ℝ) x
  · have hproj : HasFDerivAt (fun y : Fin D → ℝ => y j) (ContinuousLinearMap.proj (R := ℝ) j) x :=
      hasFDerivAt_apply j x
    simpa [Function.comp_def] using (Real.hasDerivAt_arsinh (x j)).comp_hasFDerivAt x hproj

theorem boundedCouplingFwd_preserves_masked {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) :
    (∀ j, m j = true → boundedCouplingFwd sMax tMax m rawS rawT x j = x j) ∧
      maskedAsinh m (boundedCouplingFwd sMax tMax m rawS rawT x) = maskedAsinh m x := by
  have hcoord : ∀ j, m j = true → boundedCouplingFwd sMax tMax m rawS rawT x j = x j := by
    intro j hj
    simp [boundedCouplingFwd, hj]
  refine ⟨hcoord, ?_⟩
  funext j
  unfold maskedAsinh
  cases hm : m j
  · simp
  · simp [hcoord j hm]

theorem boundedCouplingInv_boundedCouplingFwd {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) :
    boundedCouplingInv sMax tMax m rawS rawT (boundedCouplingFwd sMax tMax m rawS rawT x) = x := by
  have hmask := (boundedCouplingFwd_preserves_masked sMax tMax m rawS rawT x).2
  set y := boundedCouplingFwd sMax tMax m rawS rawT x
  funext j
  change (if m j then y j
    else (y j - couplingShift tMax m rawT y j) * Real.exp (-(couplingScale sMax m rawS y j))) = x j
  have hs : couplingScale sMax m rawS y j = couplingScale sMax m rawS x j := by
    unfold couplingScale; rw [hmask]
  have ht : couplingShift tMax m rawT y j = couplingShift tMax m rawT x j := by
    unfold couplingShift; rw [hmask]
  rw [hs, ht]
  cases hm : m j
  · simp only [Bool.false_eq_true, ↓reduceIte, y, boundedCouplingFwd, hm, add_sub_cancel_right]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · simp [y, boundedCouplingFwd, hm]

theorem boundedCouplingFwd_boundedCouplingInv {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (y : Fin D → ℝ) :
    boundedCouplingFwd sMax tMax m rawS rawT (boundedCouplingInv sMax tMax m rawS rawT y) = y := by
  have hmask : maskedAsinh m (boundedCouplingInv sMax tMax m rawS rawT y) = maskedAsinh m y := by
    funext j
    unfold maskedAsinh boundedCouplingInv
    cases hm : m j <;> simp
  set x := boundedCouplingInv sMax tMax m rawS rawT y
  funext j
  change (if m j then x j
    else x j * Real.exp (couplingScale sMax m rawS x j) + couplingShift tMax m rawT x j) = y j
  have hs : couplingScale sMax m rawS x j = couplingScale sMax m rawS y j := by
    unfold couplingScale; rw [hmask]
  have ht : couplingShift tMax m rawT x j = couplingShift tMax m rawT y j := by
    unfold couplingShift; rw [hmask]
  rw [hs, ht]
  cases hm : m j
  · simp only [Bool.false_eq_true, ↓reduceIte, x, boundedCouplingInv, hm]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, sub_add_cancel]
  · simp [x, boundedCouplingInv, hm]

theorem couplingLayerInv_couplingLayerFwd {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    couplingLayerInv L (couplingLayerFwd L z) = z := by
  unfold couplingLayerInv couplingLayerFwd
  rw [boundedCouplingInv_boundedCouplingFwd, mulVec_mulVec, hQ, one_mulVec]

theorem couplingLayerFwd_couplingLayerInv {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1) (y : Fin D → ℝ) :
    couplingLayerFwd L (couplingLayerInv L y) = y := by
  have hQQ : L.Q * L.Qᵀ = 1 := mul_eq_one_comm.mp hQ
  unfold couplingLayerFwd couplingLayerInv
  rw [mulVec_mulVec, hQQ, one_mulVec, boundedCouplingFwd_boundedCouplingInv]

theorem flowInv_flowFwd {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    flowInv layers (flowFwd layers z) = z := by
  induction layers generalizing z with
  | nil => rfl
  | cons L Ls ih =>
      simp only [flowFwd, flowInv]
      rw [ih (fun M hM => hQ M (List.mem_cons_of_mem L hM)) (couplingLayerFwd L z)]
      exact couplingLayerInv_couplingLayerFwd L (hQ L List.mem_cons_self) z

theorem flowFwd_flowInv {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (y : Fin D → ℝ) :
    flowFwd layers (flowInv layers y) = y := by
  induction layers generalizing y with
  | nil => rfl
  | cons L Ls ih =>
      simp only [flowInv, flowFwd]
      rw [couplingLayerFwd_couplingLayerInv L (hQ L List.mem_cons_self)]
      exact ih (fun M hM => hQ M (List.mem_cons_of_mem L hM)) y

theorem boundedCouplingFwd_hasFDerivAt {D : ℕ} {sMax tMax : ℝ}
    (hsMax : sMax ≠ 0) (htMax : tMax ≠ 0)
    (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ)
    (hS : ∀ j, HasFDerivAt (fun u => rawS u j) (dRawS j) (maskedAsinh m x))
    (hT : ∀ j, HasFDerivAt (fun u => rawT u j) (dRawT j) (maskedAsinh m x)) :
    HasFDerivAt (boundedCouplingFwd sMax tMax m rawS rawT)
      (boundedCouplingFDeriv sMax tMax m rawS rawT dRawS dRawT x) x := by
  have hU := maskedAsinh_hasFDerivAt m x
  refine hasFDerivAt_pi.mpr fun j => ?_
  unfold boundedCouplingFwd couplingScale couplingShift
  cases hm : m j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hproj : HasFDerivAt (fun y : Fin D → ℝ => y j) (ContinuousLinearMap.proj (R := ℝ) j) x :=
      hasFDerivAt_apply j x
    have hrawS : HasFDerivAt (fun y => rawS (maskedAsinh m y) j)
        ((dRawS j).comp (maskedAsinhCLM m x)) x :=
      (hS j).comp x hU
    have hrawT : HasFDerivAt (fun y => rawT (maskedAsinh m y) j)
        ((dRawT j).comp (maskedAsinhCLM m x)) x :=
      (hT j).comp x hU
    have hs : HasFDerivAt (fun y => boundedTanh sMax (rawS (maskedAsinh m y) j))
        (((Real.cosh (rawS (maskedAsinh m x) j / sMax))⁻¹ ^ 2) •
          ((dRawS j).comp (maskedAsinhCLM m x))) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_boundedTanh hsMax (rawS (maskedAsinh m x) j)).comp_hasFDerivAt
          (h₂ := boundedTanh sMax) x hrawS
    have ht : HasFDerivAt (fun y => boundedTanh tMax (rawT (maskedAsinh m y) j))
        (((Real.cosh (rawT (maskedAsinh m x) j / tMax))⁻¹ ^ 2) •
          ((dRawT j).comp (maskedAsinhCLM m x))) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_boundedTanh htMax (rawT (maskedAsinh m x) j)).comp_hasFDerivAt
          (h₂ := boundedTanh tMax) x hrawT
    have hexp : HasFDerivAt (fun y => Real.exp (boundedTanh sMax (rawS (maskedAsinh m y) j)))
        (Real.exp (boundedTanh sMax (rawS (maskedAsinh m x) j)) •
          (((Real.cosh (rawS (maskedAsinh m x) j / sMax))⁻¹ ^ 2) •
            ((dRawS j).comp (maskedAsinhCLM m x)))) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp_hasFDerivAt x hs
    have hprod := hproj.mul hexp
    have hsum := hprod.add ht
    refine hsum.congr_fderiv ?_
    ext v
    simp
    ring
  · simp only [↓reduceIte]
    exact hasFDerivAt_apply j x

private lemma clm_eq_toLin'_jacobianMatrix {D : ℕ}
    (DF : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) :
    DF = (Matrix.toLin' (jacobianMatrix DF)).toContinuousLinearMap := by
  ext v i
  change DF v i = (jacobianMatrix DF *ᵥ v) i
  have hv : v = ∑ j : Fin D, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, jacobianMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem boundedCouplingJac_det {D : ℕ} (sMax tMax : ℝ) (m : Fin D → Bool)
    (rawS rawT : (Fin D → ℝ) → Fin D → ℝ)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (x : Fin D → ℝ) :
    (boundedCouplingJac sMax tMax m rawS rawT dRawS dRawT x).det =
        Real.exp (∑ j : Fin D, couplingScale sMax m rawS x j) ∧
      0 < (boundedCouplingJac sMax tMax m rawS rawT dRawS dRawT x).det := by
  set J := boundedCouplingJac sMax tMax m rawS rawT dRawS dRawT x
  have hCLM_false : ∀ k : Fin D, m k = false → maskedAsinhCLM m x (Pi.single k (1 : ℝ)) = 0 := by
    intro k hk
    ext r
    unfold maskedAsinhCLM
    simp only [ContinuousLinearMap.pi_apply, Pi.zero_apply]
    cases hr : m r
    · simp
    · have hne : r ≠ k := by intro h; subst h; simp [hk] at hr
      simp [Pi.single_eq_of_ne hne]
  have hblock_zero : ∀ i : Fin D, m i = true → ∀ j : Fin D, ¬(m j = true) → J i j = 0 := by
    intro i hi j hj
    have hne : i ≠ j := by intro h; subst h; exact hj hi
    simp [J, boundedCouplingJac, jacobianMatrix, boundedCouplingFDeriv, hi,
      Pi.single_eq_of_ne hne]
  have hdet_split := Matrix.twoBlockTriangular_det' J (fun i => m i = true) hblock_zero
  have htop : Matrix.toBlock J (fun i => m i = true) (fun i => m i = true) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.toBlock_apply, Matrix.one_apply, Subtype.mk.injEq]
    simp [J, boundedCouplingJac, jacobianMatrix, boundedCouplingFDeriv, hi, Pi.single_apply]
  have hbot :
      Matrix.toBlock J (fun i => ¬(m i = true)) (fun i => ¬(m i = true)) =
        Matrix.diagonal (fun i : {k : Fin D // ¬(m k = true)} =>
          Real.exp (couplingScale sMax m rawS x i.1)) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hiF : m i = false := Bool.eq_false_iff.mpr hi
    have hjF : m j = false := Bool.eq_false_iff.mpr hj
    have h0 := hCLM_false j hjF
    simp only [Matrix.toBlock_apply, Matrix.diagonal_apply, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp [J, boundedCouplingJac, jacobianMatrix, boundedCouplingFDeriv, couplingScale,
        hiF, h0, Pi.single_eq_same]
    · simp [J, boundedCouplingJac, jacobianMatrix, boundedCouplingFDeriv,
        hiF, h0, hij]
  have hdet_eq : J.det = Real.exp (∑ j : Fin D, couplingScale sMax m rawS x j) := by
    rw [hdet_split, htop, hbot, Matrix.det_one, one_mul, Matrix.det_diagonal, Real.exp_sum]
    have hprod_eq :
        (∏ i : {k : Fin D // ¬(m k = true)}, Real.exp (couplingScale sMax m rawS x i.1)) =
          ∏ j : Fin D, Real.exp (couplingScale sMax m rawS x j) := by
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun k : Fin D => m k = true)
        (fun k => Real.exp (couplingScale sMax m rawS x k))
      have htrue_one :
          (∏ i : {k : Fin D // m k = true}, Real.exp (couplingScale sMax m rawS x i.1)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        simp [couplingScale, i.2]
      rw [htrue_one, one_mul] at hsplit
      exact hsplit
    exact hprod_eq
  exact ⟨hdet_eq, hdet_eq.symm ▸ Real.exp_pos _⟩

theorem couplingLayerFwd_hasFDerivAt {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ)
    (hS : ∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z)))
    (hT : ∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))) :
    HasFDerivAt (couplingLayerFwd L)
      (Matrix.toLin' (couplingLayerJac L dRawS dRawT z)).toContinuousLinearMap z := by
  have hcoup := boundedCouplingFwd_hasFDerivAt hsMax htMax L.m L.rawS L.rawT dRawS dRawT
    (L.Q *ᵥ z) hS hT
  have hlin : HasFDerivAt (fun w : Fin D → ℝ => L.Q *ᵥ w)
      (Matrix.toLin' L.Q).toContinuousLinearMap z :=
    (Matrix.toLin' L.Q).toContinuousLinearMap.hasFDerivAt
  have hcomp := hcoup.comp z hlin
  refine hcomp.congr_fderiv ?_
  rw [clm_eq_toLin'_jacobianMatrix
    (boundedCouplingFDeriv L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z))]
  ext v i
  change (boundedCouplingJac L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z) *ᵥ (L.Q *ᵥ v)) i =
    ((boundedCouplingJac L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z) * L.Q) *ᵥ v) i
  rw [Matrix.mulVec_mulVec]

theorem couplingLayerJac_abs_det_and_log {D : ℕ} (L : CouplingLayerParams D)
    (hQ : L.Qᵀ * L.Q = 1)
    (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ)
    (z : Fin D → ℝ) :
    |(couplingLayerJac L dRawS dRawT z).det| = Real.exp (couplingLayerLogDetFwd L z) ∧
      Real.log |(couplingLayerJac L dRawS dRawT z).det| = couplingLayerLogDetFwd L z := by
  have hQdet_sq : L.Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  have hQabs : |L.Q.det| = 1 := by
    have h : |L.Q.det| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using hQdet_sq
    nlinarith [abs_nonneg L.Q.det]
  obtain ⟨hcoup_det, hcoup_pos⟩ :=
    boundedCouplingJac_det L.sMax L.tMax L.m L.rawS L.rawT dRawS dRawT (L.Q *ᵥ z)
  have habs : |(couplingLayerJac L dRawS dRawT z).det| = Real.exp (couplingLayerLogDetFwd L z) := by
    unfold couplingLayerJac couplingLayerLogDetFwd
    rw [Matrix.det_mul, abs_mul, hQabs, mul_one, hcoup_det, abs_of_pos (Real.exp_pos _)]
  exact ⟨habs, by rw [habs, Real.log_exp]⟩

theorem couplingLayer_logDet_inv_cancel {D : ℕ} (L : CouplingLayerParams D) (z : Fin D → ℝ) :
    couplingLayerLogDetInv L (couplingLayerFwd L z) + couplingLayerLogDetFwd L z = 0 := by
  have hmask := (boundedCouplingFwd_preserves_masked L.sMax L.tMax L.m L.rawS L.rawT (L.Q *ᵥ z)).2
  unfold couplingLayerLogDetInv couplingLayerLogDetFwd couplingLayerFwd couplingScale
  rw [hmask]
  ring

theorem flow_logDet_inv_cancel {D : ℕ} (layers : List (CouplingLayerParams D))
    (hQ : ∀ L ∈ layers, L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    flowLogDetInv layers (flowFwd layers z) + flowLogDetFwd layers z = 0 := by
  induction layers generalizing z with
  | nil => simp [flowLogDetInv, flowLogDetFwd]
  | cons L Ls ih =>
      have hLsQ : ∀ M ∈ Ls, M.Qᵀ * M.Q = 1 := fun M hM => hQ M (List.mem_cons_of_mem L hM)
      have hinv := flowInv_flowFwd Ls hLsQ (couplingLayerFwd L z)
      have hih := ih hLsQ (couplingLayerFwd L z)
      have hstep := couplingLayer_logDet_inv_cancel L z
      simp only [flowFwd, flowLogDetInv, flowLogDetFwd, hinv]
      linarith

theorem couplingLayer_change_of_variables {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (g : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ y : Fin D → ℝ, g y ∂volume =
      ∫⁻ z : Fin D → ℝ,
        ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z)) *
          g (couplingLayerFwd L z) ∂volume := by
  choose dRawS dRawT hS hT using hDiff
  have himg : couplingLayerFwd L '' (Set.univ : Set (Fin D → ℝ)) = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨couplingLayerInv L y, couplingLayerFwd_couplingLayerInv L hQ y⟩
  have hinj : Set.InjOn (couplingLayerFwd L) Set.univ := by
    intro z₁ _ z₂ _ h
    calc
      z₁ = couplingLayerInv L (couplingLayerFwd L z₁) :=
        (couplingLayerInv_couplingLayerFwd L hQ z₁).symm
      _ = couplingLayerInv L (couplingLayerFwd L z₂) := by rw [h]
      _ = z₂ := couplingLayerInv_couplingLayerFwd L hQ z₂
  have hf' : ∀ z ∈ (Set.univ : Set (Fin D → ℝ)),
      HasFDerivWithinAt (couplingLayerFwd L)
        (Matrix.toLin' (couplingLayerJac L (dRawS z) (dRawT z) z)).toContinuousLinearMap
        Set.univ z :=
    fun z _ => (couplingLayerFwd_hasFDerivAt L hsMax htMax (dRawS z) (dRawT z) z
      (hS z) (hT z)).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin D → ℝ))) MeasurableSet.univ hf' hinj g
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov]
  refine lintegral_congr fun z => ?_
  rw [toLin'_clm_det', (couplingLayerJac_abs_det_and_log L hQ (dRawS z) (dRawT z) z).1]

theorem couplingLayer_pushforward_density_norm {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (p : (Fin D → ℝ) → ℝ≥0∞) :
    ∫⁻ y : Fin D → ℝ,
        p (couplingLayerInv L y) * ENNReal.ofReal (Real.exp (couplingLayerLogDetInv L y)) ∂volume =
      ∫⁻ z : Fin D → ℝ, p z ∂volume := by
  have hcov := couplingLayer_change_of_variables L hsMax htMax hQ hDiff
    (fun y => p (couplingLayerInv L y) * ENNReal.ofReal (Real.exp (couplingLayerLogDetInv L y)))
  rw [hcov]
  refine lintegral_congr fun z => ?_
  rw [couplingLayerInv_couplingLayerFwd L hQ z]
  have hcancel : couplingLayerLogDetInv L (couplingLayerFwd L z) = -(couplingLayerLogDetFwd L z) := by
    linarith [couplingLayer_logDet_inv_cancel L z]
  rw [hcancel]
  calc
    ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z)) *
        (p z * ENNReal.ofReal (Real.exp (-couplingLayerLogDetFwd L z)))
        = p z * (ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z)) *
            ENNReal.ofReal (Real.exp (-couplingLayerLogDetFwd L z))) := by ring
    _ = p z * ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z) *
            Real.exp (-couplingLayerLogDetFwd L z)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = p z * ENNReal.ofReal 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ = p z := by simp

theorem couplingLayer_soundRewrite {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : L.sMax ≠ 0) (htMax : L.tMax ≠ 0) (hQ : L.Qᵀ * L.Q = 1)
    (hDiff : ∀ z : Fin D → ℝ,
      ∃ (dRawS dRawT : Fin D → (Fin D → ℝ) →L[ℝ] ℝ),
        (∀ j, HasFDerivAt (fun u => L.rawS u j) (dRawS j) (maskedAsinh L.m (L.Q *ᵥ z))) ∧
        (∀ j, HasFDerivAt (fun u => L.rawT u j) (dRawT j) (maskedAsinh L.m (L.Q *ᵥ z))))
    (target : (Fin D → ℝ) → ℝ≥0∞) :
    SoundRewrite
      ((volume : Measure (Fin D → ℝ)).withDensity target)
      ((volume : Measure (Fin D → ℝ)).withDensity
        (fun z => target (couplingLayerFwd L z) *
          ENNReal.ofReal (Real.exp (couplingLayerLogDetFwd L z))))
      (ProbabilityTheory.Kernel.deterministic (couplingLayerFwd L)
        (continuous_iff_continuousAt.mpr fun z => by
          obtain ⟨dS, dT, hS, hT⟩ := hDiff z
          exact (couplingLayerFwd_hasFDerivAt L hsMax htMax dS dT z hS hT).continuousAt).measurable) := by
  have hmeas : Measurable (couplingLayerFwd L) :=
    (continuous_iff_continuousAt.mpr fun z => by
      obtain ⟨dS, dT, hS, hT⟩ := hDiff z
      exact (couplingLayerFwd_hasFDerivAt L hsMax htMax dS dT z hS hT).continuousAt).measurable
  refine SoundRewrite.ofDeterministic (couplingLayerFwd L) hmeas ?_
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hcov := couplingLayer_change_of_variables L hsMax htMax hQ hDiff (s.indicator target)
  rw [hcov]
  refine lintegral_congr fun z => ?_
  by_cases hz : couplingLayerFwd L z ∈ s
  · have hz' : z ∈ couplingLayerFwd L ⁻¹' s := hz
    rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz, mul_comm]
  · have hz' : z ∉ couplingLayerFwd L ⁻¹' s := hz
    rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, mul_zero]

theorem couplingScale_and_shift_abs_lt {D : ℕ} {sMax tMax : ℝ}
    (hsMax : 0 < sMax) (htMax : 0 < tMax)
    (m : Fin D → Bool) (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    |couplingScale sMax m rawS x j| < sMax ∧ |couplingShift tMax m rawT x j| < tMax := by
  unfold couplingScale couplingShift
  cases m j
  · exact ⟨boundedTanh_abs_lt hsMax _, boundedTanh_abs_lt htMax _⟩
  · simpa using ⟨hsMax, htMax⟩

theorem couplingLayer_logDet_uniform_bound {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : 0 < L.sMax) (z : Fin D → ℝ) :
    |couplingLayerLogDetFwd L z| ≤ (D : ℝ) * L.sMax := by
  unfold couplingLayerLogDetFwd
  calc
    |∑ j : Fin D, couplingScale L.sMax L.m L.rawS (L.Q *ᵥ z) j|
        ≤ ∑ j : Fin D, |couplingScale L.sMax L.m L.rawS (L.Q *ᵥ z) j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin D, L.sMax :=
          Finset.sum_le_sum fun j _ =>
            (couplingScale_and_shift_abs_lt hsMax zero_lt_one L.m L.rawS L.rawT (L.Q *ᵥ z) j).1.le
    _ = (D : ℝ) * L.sMax := by simp

theorem boundedCoupling_coord_linear_bounds {D : ℕ} {sMax tMax : ℝ}
    (hsMax : 0 < sMax) (htMax : 0 < tMax)
    (m : Fin D → Bool) (rawS rawT : (Fin D → ℝ) → Fin D → ℝ) (x : Fin D → ℝ) (j : Fin D) :
    Real.exp (-sMax) * |x j| - tMax ≤ |boundedCouplingFwd sMax tMax m rawS rawT x j| ∧
      |boundedCouplingFwd sMax tMax m rawS rawT x j| ≤ Real.exp sMax * |x j| + tMax := by
  unfold boundedCouplingFwd
  cases hm : m j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set s := couplingScale sMax m rawS x j
    set t := couplingShift tMax m rawT x j
    have ⟨hs, ht⟩ := couplingScale_and_shift_abs_lt hsMax htMax m rawS rawT x j
    have hs_lo : -sMax ≤ s := by linarith [(abs_lt.mp hs).1]
    have hs_hi : s ≤ sMax := (abs_lt.mp hs).2.le
    have hexp_lo : Real.exp (-sMax) ≤ Real.exp s := Real.exp_le_exp.mpr hs_lo
    have hexp_hi : Real.exp s ≤ Real.exp sMax := Real.exp_le_exp.mpr hs_hi
    have hhi : |x j * Real.exp s + t| ≤ Real.exp sMax * |x j| + tMax := by
      calc
        |x j * Real.exp s + t| ≤ |x j * Real.exp s| + |t| := abs_add_le _ _
        _ = |x j| * Real.exp s + |t| := by rw [abs_mul, abs_of_pos (Real.exp_pos s)]
        _ ≤ |x j| * Real.exp sMax + tMax := by
              nlinarith [abs_nonneg (x j), ht.le]
        _ = Real.exp sMax * |x j| + tMax := by ring
    have hlo : Real.exp (-sMax) * |x j| - tMax ≤ |x j * Real.exp s + t| := by
      have hrev := abs_sub_abs_le_abs_add (x j * Real.exp s) t
      rw [abs_mul, abs_of_pos (Real.exp_pos s)] at hrev
      have h1 : Real.exp (-sMax) * |x j| ≤ |x j| * Real.exp s := by
        nlinarith [abs_nonneg (x j)]
      linarith [ht.le]
    exact ⟨hlo, hhi⟩
  · simp only [↓reduceIte]
    have hle1 : Real.exp (-sMax) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hge1 : 1 ≤ Real.exp sMax := Real.one_le_exp hsMax.le
    constructor
    · nlinarith [abs_nonneg (x j)]
    · nlinarith [abs_nonneg (x j)]

theorem couplingLayer_norm_envelope {D : ℕ} (L : CouplingLayerParams D)
    (hsMax : 0 < L.sMax) (htMax : 0 < L.tMax) (hQ : L.Qᵀ * L.Q = 1) (z : Fin D → ℝ) :
    Real.sqrt (pfnVecNormSq (couplingLayerFwd L z)) ≤
      Real.exp L.sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * L.tMax := by
  set x := L.Q *ᵥ z
  set y := couplingLayerFwd L z
  have hcoord : ∀ j : Fin D, |y j| ≤ Real.exp L.sMax * |x j| + L.tMax :=
    fun j => (boundedCoupling_coord_linear_bounds hsMax htMax L.m L.rawS L.rawT x j).2
  have hx_norm : pfnVecNormSq x = pfnVecNormSq z := pfnVecNormSq_orth_mulVec hQ z
  have hcs :
      (∑ j : Fin D, |x j|) ≤ Real.sqrt (D : ℝ) * Real.sqrt (pfnVecNormSq x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ => (1 : ℝ)) (fun j => |x j|)
    have hsum1 : ∑ _j : Fin D, (1 : ℝ) ^ 2 = (D : ℝ) := by simp
    have hsumx : ∑ j : Fin D, |x j| ^ 2 = pfnVecNormSq x := by
      unfold pfnVecNormSq
      exact Finset.sum_congr rfl fun j _ => sq_abs (x j)
    have hsum1x : ∑ j : Fin D, (1 : ℝ) * |x j| = ∑ j : Fin D, |x j| := by simp
    rw [hsum1, hsumx, hsum1x] at h
    have hrhs : 0 ≤ Real.sqrt (D : ℝ) * Real.sqrt (pfnVecNormSq x) := by positivity
    have hsq : (∑ j : Fin D, |x j|) ^ 2 ≤ (Real.sqrt (D : ℝ) * Real.sqrt (pfnVecNormSq x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), Real.sq_sqrt (pfnVecNormSq_nonneg x)]
      exact h
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin D)))
      (fun j _ => abs_nonneg (x j))]
  have hy_sq :
      pfnVecNormSq y ≤
        (Real.exp L.sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * L.tMax) ^ 2 := by
    calc
      pfnVecNormSq y = ∑ j : Fin D, |y j| ^ 2 := by
            unfold pfnVecNormSq
            exact Finset.sum_congr rfl fun j _ => (sq_abs (y j)).symm
      _ ≤ ∑ j : Fin D, (Real.exp L.sMax * |x j| + L.tMax) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h0 : 0 ≤ |y j| := abs_nonneg _
            nlinarith [hcoord j]
      _ = Real.exp L.sMax ^ 2 * pfnVecNormSq x +
            2 * Real.exp L.sMax * L.tMax * (∑ j : Fin D, |x j|) + (D : ℝ) * L.tMax ^ 2 := by
            have hexp :
                ∀ j : Fin D, (Real.exp L.sMax * |x j| + L.tMax) ^ 2 =
                  Real.exp L.sMax ^ 2 * (x j) ^ 2 +
                    2 * Real.exp L.sMax * L.tMax * |x j| + L.tMax ^ 2 := fun j => by
              have hsq : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
              nlinarith
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pfnVecNormSq]
      _ ≤ Real.exp L.sMax ^ 2 * pfnVecNormSq x +
            2 * Real.exp L.sMax * L.tMax * (Real.sqrt (D : ℝ) * Real.sqrt (pfnVecNormSq x)) +
            (D : ℝ) * L.tMax ^ 2 := by
            have hpos : 0 ≤ 2 * Real.exp L.sMax * L.tMax := by positivity
            nlinarith
      _ = (Real.exp L.sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * L.tMax) ^ 2 := by
            rw [hx_norm]
            have h1 : Real.sqrt (pfnVecNormSq z) ^ 2 = pfnVecNormSq z :=
              Real.sq_sqrt (pfnVecNormSq_nonneg z)
            have h2 : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
            nlinarith
  have hrhs_nonneg : 0 ≤ Real.exp L.sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * L.tMax := by
    positivity
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, hy_sq⟩

theorem flow_norm_envelope {D : ℕ} (layers : List (CouplingLayerParams D))
    {sMax tMax : ℝ} (_hsMax : 0 < sMax) (_htMax : 0 < tMax)
    (hL : ∀ L ∈ layers, 0 < L.sMax ∧ L.sMax ≤ sMax ∧ 0 < L.tMax ∧ L.tMax ≤ tMax ∧ L.Qᵀ * L.Q = 1)
    (z : Fin D → ℝ) :
    Real.sqrt (pfnVecNormSq (flowFwd layers z)) ≤
      Real.exp ((layers.length : ℝ) * sMax) * Real.sqrt (pfnVecNormSq z) +
        flowNormEnvelopeConst D sMax tMax layers.length := by
  induction layers generalizing z with
  | nil =>
      simp [flowFwd, flowNormEnvelopeConst]
  | cons L Ls ih =>
      obtain ⟨hLs0, hLs_le, hLt0, hLt_le, hLQ⟩ := hL L List.mem_cons_self
      have h1 := couplingLayer_norm_envelope L hLs0 hLt0 hLQ z
      have h1' : Real.sqrt (pfnVecNormSq (couplingLayerFwd L z)) ≤
          Real.exp sMax * Real.sqrt (pfnVecNormSq z) + Real.sqrt (D : ℝ) * tMax := by
        have he : Real.exp L.sMax ≤ Real.exp sMax := Real.exp_le_exp.mpr hLs_le
        have hsq : 0 ≤ Real.sqrt (pfnVecNormSq z) := Real.sqrt_nonneg _
        have hD : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
        nlinarith
      have h2 := ih (fun M hM => hL M (List.mem_cons_of_mem L hM)) (couplingLayerFwd L z)
      simp only [flowFwd, List.length_cons, Nat.cast_add, Nat.cast_one, flowNormEnvelopeConst]
      have hexp_split :
          Real.exp (((Ls.length : ℝ) + 1) * sMax) =
            Real.exp ((Ls.length : ℝ) * sMax) * Real.exp sMax := by
        rw [add_mul, one_mul, Real.exp_add]
      have hconst_le :
          Real.exp ((Ls.length : ℝ) * sMax) * (Real.sqrt (D : ℝ) * tMax) +
              flowNormEnvelopeConst D sMax tMax Ls.length ≤
            Real.exp sMax * flowNormEnvelopeConst D sMax tMax Ls.length +
              Real.sqrt (D : ℝ) * tMax := by
        clear h1 h1' h2 ih hL z
        induction Ls.length with
        | zero => simp [flowNormEnvelopeConst]
        | succ n ihn =>
            simp only [Nat.cast_add, Nat.cast_one, flowNormEnvelopeConst] at ihn ⊢
            have hstep : Real.exp (((n : ℝ) + 1) * sMax) =
                Real.exp sMax * Real.exp ((n : ℝ) * sMax) := by
              rw [add_mul, one_mul, Real.exp_add, mul_comm]
            rw [hstep]
            nlinarith [Real.exp_pos sMax]
      have hpos : 0 ≤ Real.exp ((Ls.length : ℝ) * sMax) := (Real.exp_pos _).le
      rw [hexp_split]
      nlinarith

/-- Negative control: an unbounded linear-scale coupling (`s(x₀) = x₀`) has unbounded
`log |det J|` and exhibits super-linear exponential coordinate blowup exceeding every linear
envelope `C * (1 + |x₀|)`. -/
theorem unboundedCoupling2_blowup :
    (∀ x : Fin 2 → ℝ,
      HasFDerivAt unboundedCoupling2
        (Matrix.toLin' (unboundedCoupling2Jac x)).toContinuousLinearMap x ∧
      (unboundedCoupling2Jac x).det = Real.exp (x 0) ∧
      Real.log |(unboundedCoupling2Jac x).det| = x 0) ∧
    (∀ M : ℝ, ∃ x : Fin 2 → ℝ, M < Real.log |(unboundedCoupling2Jac x).det|) ∧
    (∀ C : ℝ, ∃ x0 : ℝ, 0 ≤ x0 ∧ C * (1 + |x0|) < |unboundedCoupling2 ![x0, 1] 1|) := by
  have hjac : ∀ x : Fin 2 → ℝ,
      HasFDerivAt unboundedCoupling2
        (Matrix.toLin' (unboundedCoupling2Jac x)).toContinuousLinearMap x ∧
      (unboundedCoupling2Jac x).det = Real.exp (x 0) ∧
      Real.log |(unboundedCoupling2Jac x).det| = x 0 := by
    intro x
    have hf : HasFDerivAt unboundedCoupling2
        (Matrix.toLin' (unboundedCoupling2Jac x)).toContinuousLinearMap x := by
      have hpi : HasFDerivAt unboundedCoupling2
          (ContinuousLinearMap.pi fun i =>
            (ContinuousLinearMap.proj (R := ℝ) i).comp
              (Matrix.toLin' (unboundedCoupling2Jac x)).toContinuousLinearMap) x := by
        refine hasFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
            hasFDerivAt_apply 0 x
          refine h0.congr_fderiv ?_
          ext v
          simp [unboundedCoupling2Jac, dotProduct, Fin.sum_univ_two]
        · have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
            hasFDerivAt_apply 0 x
          have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) (ContinuousLinearMap.proj (R := ℝ) 1) x :=
            hasFDerivAt_apply 1 x
          have hexp : HasFDerivAt (fun y : Fin 2 → ℝ => Real.exp (y 0))
              (Real.exp (x 0) • ContinuousLinearMap.proj (R := ℝ) 0) x := by
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x h0
          have hmul := h1.mul hexp
          refine hmul.congr_fderiv ?_
          ext v
          simp [unboundedCoupling2Jac, dotProduct, Fin.sum_univ_two]
          ring
      refine hpi.congr_fderiv ?_
      ext v i
      rfl
    have hdet : (unboundedCoupling2Jac x).det = Real.exp (x 0) := by
      simp [unboundedCoupling2Jac, Matrix.det_fin_two]
    have hlog : Real.log |(unboundedCoupling2Jac x).det| = x 0 := by
      rw [hdet, abs_of_pos (Real.exp_pos _), Real.log_exp]
    exact ⟨hf, hdet, hlog⟩
  refine ⟨hjac, ?_, ?_⟩
  · intro M
    refine ⟨![M + 1, 0], ?_⟩
    rw [(hjac ![M + 1, 0]).2.2]
    simp
  · intro C
    set x0 := max 2 (2 * |C| + 2)
    have hx0_ge2 : 2 ≤ x0 := le_max_left _ _
    have hx0_pos : 0 ≤ x0 := by linarith
    have hx0_C : 2 * |C| + 2 ≤ x0 := le_max_right _ _
    refine ⟨x0, hx0_pos, ?_⟩
    have hexp_quad : 1 + x0 + x0 ^ 2 / 2 ≤ Real.exp x0 := by
      have h := Real.sum_le_exp_of_nonneg hx0_pos 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hval : |unboundedCoupling2 ![x0, 1] 1| = Real.exp x0 := by
      simp [unboundedCoupling2, abs_of_pos (Real.exp_pos x0)]
    rw [hval, abs_of_nonneg hx0_pos]
    have hC_le : C ≤ |C| := le_abs_self C
    have h1 : C * (1 + x0) ≤ |C| * (1 + x0) :=
      mul_le_mul_of_nonneg_right hC_le (by linarith)
    nlinarith [abs_nonneg C]

/-! ## Part 3: Exact Schur-Complement Student-t Predictive Law & Dyadic Split-Conformal Coverage -/

/-- Block Schur complement `S = D - C A⁻¹ B`. -/
def schurComp {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  D - C * A⁻¹ * B

/-- Symmetric `2 × 2` block matrix `[A, B; Bᵀ, D]`. -/
def symBlockMat {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A B Bᵀ D

/-- Unit block-lower-triangular LDU factor `[I, 0; Bᵀ A⁻¹, I]`. -/
def schurLowerFactor {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (Bᵀ * A⁻¹) 1

/-- Component covariance `Σ_q = Σ_e + λ_q • diag(σ²)` of `SchurStudentTLaw`. -/
def schurCompCov {m : ℕ} (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  SigmaE + lam • Matrix.diagonal (fun j => σ j ^ 2)

/-- Exact finite scale-mixture joint predictive density on `Fin m → ℝ` matching
`SchurStudentTLaw::joint_log_prob`. -/
def schurMixturePdf {m Q : ℕ}
    (w : Fin Q → ℝ) (μ : Fin m → ℝ)
    (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : Fin Q → ℝ)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ q : Fin Q, ENNReal.ofReal (w q) * DenseGp.pdf (schurCompCov SigmaE σ (lam q)) (y - μ)

/-- Coordinate `j` variance `(Σ_e)_{jj} + λ σ_j²` in component `λ`. -/
def schurMarginalVar {m : ℕ} (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ)
    (lam : ℝ) (j : Fin m) : ℝ :=
  SigmaE j j + lam * σ j ^ 2

/-- Exact 1D coordinate marginal scale-mixture density matching `SchurStudentTLaw::marginal_log_prob_all`. -/
def schurMarginalMixPdfReal {m Q : ℕ}
    (w : Fin Q → ℝ) (μ : Fin m → ℝ)
    (SigmaE : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ) (lam : Fin Q → ℝ)
    (j : Fin m) (x : ℝ) : ℝ :=
  ∑ q : Fin Q,
    w q * ProbabilityTheory.gaussianPDFReal (μ j)
      (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x

/-- Exact dyadic split-conformal order-statistic rank `⌈(m + 1)(1 - a / M)⌉` matching
`pfn_kernels::conformal_rank` (`M = 2^24`). -/
def conformalRank (m a M : ℕ) : ℕ :=
  ((m + 1) * (M - a) + M - 1) / M

theorem schur_ldu_congruence {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hAsymm : Aᵀ = A) (hAunit : IsUnit A.det) :
    symBlockMat A B D =
      schurLowerFactor A B *
        Matrix.fromBlocks A 0 0 (schurComp A B Bᵀ D) *
        (schurLowerFactor A B)ᵀ := by
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsymm]
  unfold symBlockMat schurLowerFactor schurComp
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1 : Bᵀ * A⁻¹ * A = Bᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]
  have h2 : A * (A⁻¹ * B) = B := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAunit, Matrix.one_mul]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  rw [h2, h1]
  have h4 : Bᵀ * (A⁻¹ * B) + (D - Bᵀ * A⁻¹ * B) = D := by
    rw [← Matrix.mul_assoc, add_sub_cancel]
  rw [h4]

theorem symBlockMat_posDef_of_schur {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hS : (schurComp A B Bᵀ D).PosDef) :
    (symBlockMat A B D).PosDef := by
  have hAsymm : Aᵀ = A := hA.isHermitian.isSymm
  have hSsymm : (schurComp A B Bᵀ D)ᵀ = schurComp A B Bᵀ D := hS.isHermitian.isSymm
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAsymm]
  have hDsymm : Dᵀ = D := by
    have h : (D - Bᵀ * A⁻¹ * B)ᵀ = D - Bᵀ * A⁻¹ * B := hSsymm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hAinv_symm, Matrix.mul_assoc] at h
    have h2 : Dᵀ - Bᵀ * A⁻¹ * B = D - Bᵀ * A⁻¹ * B := by
      simpa [Matrix.mul_assoc] using h
    exact sub_left_inj.mp h2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (symBlockMat A B D)ᴴ = symBlockMat A B D
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold symBlockMat
    rw [Matrix.fromBlocks_transpose, hAsymm, Matrix.transpose_transpose, hDsymm]
  · intro x hx
    set u : Fin m → ℝ := x ∘ Sum.inl
    set v : Fin n → ℝ := x ∘ Sum.inr
    have hx_eq : x = Sum.elim u v := by ext i; cases i <;> rfl
    set w : Fin m → ℝ := u + (A⁻¹ * B) *ᵥ v
    have hquad :
        star x ⬝ᵥ symBlockMat A B D *ᵥ x =
          w ⬝ᵥ A *ᵥ w + v ⬝ᵥ (schurComp A B Bᵀ D) *ᵥ v := by
      rw [schur_ldu_congruence B D hAsymm hAunit]
      set L := schurLowerFactor A B
      set M := Matrix.fromBlocks A 0 0 (schurComp A B Bᵀ D)
      have hLTx : Lᵀ *ᵥ x = Sum.elim w v := by
        ext i
        rw [hx_eq]
        unfold L schurLowerFactor
        rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm,
          Matrix.fromBlocks_mulVec]
        cases i <;> simp [w]
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec, hLTx]
      unfold M
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hquad]
    have h1 : 0 ≤ w ⬝ᵥ A *ᵥ w := by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 w
    have h2 : 0 ≤ v ⬝ᵥ (schurComp A B Bᵀ D) *ᵥ v := by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.posSemidef).2 v
    by_cases hv : v = 0
    · have hw_ne : w ≠ 0 := by
        intro hw0
        apply hx
        rw [hx_eq, hv]
        have hu0 : u = 0 := by
          simpa [w, hv] using hw0
        ext i; cases i <;> simp [hu0]
      have h1pos : 0 < w ⬝ᵥ A *ᵥ w := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hw_ne
      linarith
    · have h2pos : 0 < v ⬝ᵥ (schurComp A B Bᵀ D) *ᵥ v := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hv
      linarith

theorem symBlockMat_det_eq_schur {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hAunit : IsUnit A.det) :
    (symBlockMat A B D).det = A.det * (schurComp A B Bᵀ D).det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hAunit
  have hinv : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
  unfold symBlockMat schurComp
  rw [Matrix.det_fromBlocks₁₁ A B Bᵀ D, hinv]

theorem woodbury_rankK_inv {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin k) (Fin m) ℝ}
    (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U).det) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  set K := C⁻¹ + V * A⁻¹ * U
  apply Matrix.inv_eq_right_inv
  have h1 : (A + U * C * V) * A⁻¹ = 1 + U * C * (V * A⁻¹) := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (A + U * C * V) * (A⁻¹ * U) = U * C * K := by
    calc
      (A + U * C * V) * (A⁻¹ * U)
          = (A * A⁻¹) * U + U * C * (V * A⁻¹ * U) := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = U + U * C * (V * A⁻¹ * U) := by
            rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
      _ = U * (C * C⁻¹) + U * C * (V * A⁻¹ * U) := by
            rw [Matrix.mul_nonsing_inv C hC, Matrix.mul_one]
      _ = U * C * (C⁻¹ + V * A⁻¹ * U) := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
  calc
    (A + U * C * V) * (A⁻¹ - A⁻¹ * U * K⁻¹ * V * A⁻¹)
        = (A + U * C * V) * A⁻¹ - ((A + U * C * V) * (A⁻¹ * U)) * K⁻¹ * V * A⁻¹ := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = (1 + U * C * (V * A⁻¹)) - (U * C * K) * K⁻¹ * V * A⁻¹ := by rw [h1, h2]
    _ = (1 + U * C * (V * A⁻¹)) - U * C * (K * K⁻¹) * (V * A⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (1 + U * C * (V * A⁻¹)) - U * C * (V * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv K hCap, Matrix.mul_one]
    _ = 1 := add_sub_cancel_right _ _

theorem woodbury_rankK_det {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin k) (Fin m) ℝ}
    (hA : IsUnit A.det) (hC : IsUnit C.det) :
    (A + U * C * V).det = A.det * C.det * (C⁻¹ + V * A⁻¹ * U).det := by
  have h1 : A + U * C * V = A * (1 + A⁻¹ * U * C * V) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have h2 : (1 + A⁻¹ * U * C * V).det = (1 + C * V * A⁻¹ * U).det := by
    have hcomm := Matrix.det_one_add_mul_comm (A⁻¹ * U) (C * V)
    simpa only [Matrix.mul_assoc] using hcomm
  have h3 : 1 + C * V * A⁻¹ * U = C * (C⁻¹ + V * A⁻¹ * U) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv C hC]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.det_mul, h2, h3, Matrix.det_mul, mul_assoc]

theorem sherman_morrison_rank1_denom_pos {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    0 < 1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u) := by
  have hq : 0 ≤ u ⬝ᵥ A⁻¹ *ᵥ u := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.inv.posSemidef).2 u
  linarith [mul_nonneg hc hq]

theorem sherman_morrison_rank1_inv {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    (A + c • Matrix.of fun i j => u i * u j)⁻¹ =
      A⁻¹ - (c / (1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u))) •
        Matrix.of fun i j => (A⁻¹ *ᵥ u) i * (A⁻¹ *ᵥ u) j := by
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAsymm : Aᵀ = A := hA.isHermitian.isSymm
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAsymm]
  have hden : 0 < 1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u) := sherman_morrison_rank1_denom_pos hA hc u
  set α := 1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u)
  set v := A⁻¹ *ᵥ u
  set O1 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => u i * u j
  set O2 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => v i * v j
  apply Matrix.inv_eq_right_inv
  have hAO2 : A * O2 = Matrix.of fun i j => u i * v j := by
    ext i j
    simp only [Matrix.mul_apply, O2, Matrix.of_apply]
    have hmul : ∑ k : Fin m, A i k * (v k * v j) = (∑ k : Fin m, A i k * v k) * v j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    have hAv : (A *ᵥ v) i = u i := by
      dsimp only [v]
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit, one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrArg (· * v j) hAv
  have hO1Ainv : O1 * A⁻¹ = Matrix.of fun i j => u i * v j := by
    ext i j
    simp only [Matrix.mul_apply, O1, Matrix.of_apply]
    have hmul : ∑ k : Fin m, u i * u k * A⁻¹ k j = u i * ∑ k : Fin m, A⁻¹ j k * u k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs : A⁻¹ k j = A⁻¹ j k := by
        have := congrFun (congrFun hAinv_symm j) k
        simpa [Matrix.transpose_apply] using this
      rw [hs]; ring
    rw [hmul]
    rfl
  have hO1O2 : O1 * O2 = (u ⬝ᵥ v) • Matrix.of fun i j => u i * v j := by
    ext i j
    simp only [Matrix.mul_apply, O1, O2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_nonsing_inv A hAunit,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    hO1Ainv, hAO2, hO1O2, smul_smul, smul_add, smul_smul]
  have hcoeff : c - (c / α + c / α * (c * (u ⬝ᵥ v))) = 0 := by
    have hαne : α ≠ 0 := hden.ne'
    dsimp only [α, v] at hαne ⊢
    field_simp [hαne]
    ring
  rw [add_sub_assoc, ← add_smul, ← sub_smul, hcoeff, zero_smul, add_zero]

theorem sherman_morrison_rank1_det {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (c : ℝ) (u : Fin m → ℝ) :
    (A + c • Matrix.of fun i j => u i * u j).det =
      A.det * (1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u)) := by
  let U : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let V : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j => c * u j
  have houter : c • Matrix.of (fun i j : Fin m => u i * u j) = U * V := by
    ext i j
    simp [U, V, Matrix.mul_apply, smul_eq_mul]
    ring
  have h1 : A + U * V = A * (1 + A⁻¹ * U * V) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have hcomm := Matrix.det_one_add_mul_comm (A⁻¹ * U) V
  have h1x1 : (1 + V * (A⁻¹ * U)).det = 1 + c * (u ⬝ᵥ A⁻¹ *ᵥ u) := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, V, Matrix.of_apply]
    have hsum :
        (∑ k : Fin m, c * u k * (∑ j : Fin m, A⁻¹ k j * u j)) =
          c * (u ⬝ᵥ A⁻¹ *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
  rw [houter, h1, Matrix.det_mul, hcomm, h1x1]

theorem schurCompCov_posDef {m : ℕ}
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : ℝ}
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : 0 < lam) :
    (schurCompCov SigmaE σ lam).PosDef := by
  unfold schurCompCov
  have hD : (lam • Matrix.diagonal (fun j : Fin m => σ j ^ 2)).PosDef :=
    (Matrix.PosDef.diagonal fun j => pow_pos (hσ j) 2).smul hlam
  simpa [add_comm] using hD.add_posSemidef hSigmaE

theorem schurMixturePdf_lintegral_eq_one {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw : ∀ q, 0 < w q) (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) :
    ∫⁻ y : Fin m → ℝ, schurMixturePdf w μ SigmaE σ lam y ∂volume = 1 := by
  unfold schurMixturePdf
  have hmeas_pdf : ∀ q : Fin Q,
      Measurable (fun y : Fin m → ℝ => DenseGp.pdf (schurCompCov SigmaE σ (lam q)) (y - μ)) :=
    fun q => by
      unfold DenseGp.pdf DenseGp.logPdf
      have hcont : Continuous (fun y : Fin m → ℝ =>
          -(m : ℝ) / 2 * Real.log (2 * Real.pi) -
            Real.log (schurCompCov SigmaE σ (lam q)).det / 2 -
            ((y - μ) ⬝ᵥ (schurCompCov SigmaE σ (lam q))⁻¹ *ᵥ (y - μ)) / 2) := by
        have hsub : Continuous (fun y : Fin m → ℝ => y - μ) := continuous_id.sub continuous_const
        have hquad : Continuous (fun y : Fin m → ℝ =>
            (y - μ) ⬝ᵥ (schurCompCov SigmaE σ (lam q))⁻¹ *ᵥ (y - μ)) := by
          simp only [dotProduct, Matrix.mulVec]
          fun_prop
        exact continuous_const.sub (hquad.div_const 2)
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hcont.measurable)
  rw [lintegral_finsetSum _ fun q _ => (hmeas_pdf q).const_mul _]
  have hterm : ∀ q : Fin Q,
      ∫⁻ y : Fin m → ℝ,
        ENNReal.ofReal (w q) * DenseGp.pdf (schurCompCov SigmaE σ (lam q)) (y - μ) ∂volume =
        ENNReal.ofReal (w q) := fun q => by
    rw [lintegral_const_mul _ (hmeas_pdf q),
      lintegral_sub_right_eq_self
        (fun z : Fin m → ℝ => DenseGp.pdf (schurCompCov SigmaE σ (lam q)) z) μ,
      DenseGp.normalized (schurCompCov_posDef hSigmaE hσ (hlam q)), mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => (hw q).le), hw_sum, ENNReal.ofReal_one]

theorem schurMarginalVar_eq_diag_and_pos {m : ℕ}
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : ℝ}
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : 0 < lam) (j : Fin m) :
    schurMarginalVar SigmaE σ lam j = schurCompCov SigmaE σ lam j j ∧
      0 < schurMarginalVar SigmaE σ lam j := by
  have hdiag_nonneg : 0 ≤ SigmaE j j := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigmaE).2 (Pi.single j (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have heq : schurMarginalVar SigmaE σ lam j = schurCompCov SigmaE σ lam j j := by
    simp [schurMarginalVar, schurCompCov]
  have hpos : 0 < schurMarginalVar SigmaE σ lam j := by
    unfold schurMarginalVar
    have h2 : 0 < lam * σ j ^ 2 := mul_pos hlam (pow_pos (hσ j) 2)
    linarith
  exact ⟨heq, hpos⟩

private lemma gaussianPDFReal_integral_id (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal μ v x) = μ ∧
      Integrable (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal μ v x) volume := by
  have hmem : MemLp (id : ℝ → ℝ) 1 (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 1
  have hint_g : Integrable (fun x : ℝ => x) (ProbabilityTheory.gaussianReal μ v) :=
    memLp_one_iff_integrable.mp hmem
  have hint : Integrable (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal μ v x) volume := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv] at hint_g
    have hpdf_eq : ProbabilityTheory.gaussianPDF μ v =
        fun x => ((Real.toNNReal (ProbabilityTheory.gaussianPDFReal μ v x) : ℝ≥0) : ℝ≥0∞) := by
      funext x
      rw [ProbabilityTheory.gaussianPDF, ENNReal.ofReal]
    rw [hpdf_eq] at hint_g
    have hmeas_nn : Measurable (fun x => Real.toNNReal (ProbabilityTheory.gaussianPDFReal μ v x)) :=
      (ProbabilityTheory.measurable_gaussianPDFReal μ v).real_toNNReal
    have h := (integrable_withDensity_iff_integrable_smul₀ hmeas_nn.aemeasurable).mp hint_g
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (ProbabilityTheory.gaussianPDFReal_nonneg μ v x), mul_comm]
  have heq : (∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal μ v x) = μ := by
    have h1 := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := μ) (v := v)
      (f := fun x : ℝ => x) hv
    have h2 := ProbabilityTheory.integral_id_gaussianReal (μ := μ) (v := v)
    change (∫ x : ℝ, x ∂ProbabilityTheory.gaussianReal μ v) = μ at h2
    rw [h1] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  exact ⟨heq, hint⟩

private lemma gaussianPDFReal_integral_centered_sq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, (x - μ) ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) = (v : ℝ) ∧
      Integrable (fun x : ℝ => (x - μ) ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) volume := by
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hmem_sub : MemLp (fun x : ℝ => x - μ) 2 (ProbabilityTheory.gaussianReal μ v) :=
    hmem2.sub (memLp_const μ)
  have hint_g : Integrable (fun x : ℝ => (x - μ) ^ 2) (ProbabilityTheory.gaussianReal μ v) :=
    (hmem_sub.integrable_mul hmem_sub).congr (ae_of_all _ fun x => by simp [sq])
  have hint : Integrable (fun x : ℝ => (x - μ) ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) volume := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv] at hint_g
    have hpdf_eq : ProbabilityTheory.gaussianPDF μ v =
        fun x => ((Real.toNNReal (ProbabilityTheory.gaussianPDFReal μ v x) : ℝ≥0) : ℝ≥0∞) := by
      funext x
      rw [ProbabilityTheory.gaussianPDF, ENNReal.ofReal]
    rw [hpdf_eq] at hint_g
    have hmeas_nn : Measurable (fun x => Real.toNNReal (ProbabilityTheory.gaussianPDFReal μ v x)) :=
      (ProbabilityTheory.measurable_gaussianPDFReal μ v).real_toNNReal
    have h := (integrable_withDensity_iff_integrable_smul₀ hmeas_nn.aemeasurable).mp hint_g
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (ProbabilityTheory.gaussianPDFReal_nonneg μ v x), mul_comm]
  have heq : (∫ x : ℝ, (x - μ) ^ 2 * ProbabilityTheory.gaussianPDFReal μ v x) = (v : ℝ) := by
    have h1 := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := μ) (v := v)
      (f := fun x : ℝ => (x - μ) ^ 2) hv
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := μ) (v := v)
    rw [ProbabilityTheory.variance_eq_integral
      (ProbabilityTheory.memLp_id_gaussianReal 2).aemeasurable] at hvar
    have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := μ) (v := v)
    simp only [id_eq, hmean] at hvar
    rw [h1] at hvar
    simpa [smul_eq_mul, mul_comm] using hvar
  exact ⟨heq, hint⟩

theorem schurMarginalMixPdf_integral_eq_one {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    ∫ x : ℝ, schurMarginalMixPdfReal w μ SigmaE σ lam j x = 1 := by
  unfold schurMarginalMixPdfReal
  rw [integral_finsetSum _ fun q _ =>
    (ProbabilityTheory.integrable_gaussianPDFReal _ _).const_mul (w q)]
  have hterm : ∀ q : Fin Q,
      (∫ x : ℝ, w q * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x) = w q := fun q => by
    have hv_pos : 0 < schurMarginalVar SigmaE σ (lam q) j :=
      (schurMarginalVar_eq_diag_and_pos hSigmaE hσ (hlam q) j).2
    have hv_ne : Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j) ≠ 0 := by
      intro h0
      have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h0
      rw [Real.coe_toNNReal _ hv_pos.le] at this
      simp at this
      linarith
    rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ j) hv_ne, mul_one]
  simp_rw [hterm]
  exact hw_sum

theorem schurMarginalMixPdf_mean_eq {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    ∫ x : ℝ, x * schurMarginalMixPdfReal w μ SigmaE σ lam j x = μ j := by
  unfold schurMarginalMixPdfReal
  have hrew : ∀ x : ℝ,
      x * (∑ q : Fin Q, w q * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x) =
      ∑ q : Fin Q, w q * (x * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x) := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hrew]
  have hv_ne : ∀ q : Fin Q, Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j) ≠ 0 := fun q => by
    have hv_pos := (schurMarginalVar_eq_diag_and_pos hSigmaE hσ (hlam q) j).2
    intro h0
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h0
    rw [Real.coe_toNNReal _ hv_pos.le] at this
    simp at this
    linarith
  rw [integral_finsetSum _ fun q _ =>
    (gaussianPDFReal_integral_id (μ j) (hv_ne q)).2.const_mul (w q)]
  have hterm : ∀ q : Fin Q,
      (∫ x : ℝ, w q * (x * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x)) = w q * μ j := fun q => by
    rw [integral_const_mul, (gaussianPDFReal_integral_id (μ j) (hv_ne q)).1]
  simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]

theorem schurMarginalMixPdf_var_eq {m Q : ℕ}
    {w : Fin Q → ℝ} (μ : Fin m → ℝ)
    {SigmaE : Matrix (Fin m) (Fin m) ℝ} {σ : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hw : ∀ q, 0 < w q) (hw_sum : ∑ q : Fin Q, w q = 1)
    (hSigmaE : SigmaE.PosSemidef) (hσ : ∀ j, 0 < σ j) (hlam : ∀ q, 0 < lam q) (j : Fin m) :
    (∫ x : ℝ, (x - μ j) ^ 2 * schurMarginalMixPdfReal w μ SigmaE σ lam j x) =
        SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 ∧
      0 < SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 := by
  unfold schurMarginalMixPdfReal
  have hrew : ∀ x : ℝ,
      (x - μ j) ^ 2 * (∑ q : Fin Q, w q * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x) =
      ∑ q : Fin Q, w q * ((x - μ j) ^ 2 * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x) := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hrew]
  have hv_pos : ∀ q : Fin Q, 0 < schurMarginalVar SigmaE σ (lam q) j :=
    fun q => (schurMarginalVar_eq_diag_and_pos hSigmaE hσ (hlam q) j).2
  have hv_ne : ∀ q : Fin Q, Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j) ≠ 0 := fun q => by
    intro h0
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h0
    rw [Real.coe_toNNReal _ (hv_pos q).le] at this
    simp at this
    linarith [hv_pos q]
  rw [integral_finsetSum _ fun q _ =>
    (gaussianPDFReal_integral_centered_sq (μ j) (hv_ne q)).2.const_mul (w q)]
  have hterm : ∀ q : Fin Q,
      (∫ x : ℝ, w q * ((x - μ j) ^ 2 * ProbabilityTheory.gaussianPDFReal (μ j)
        (Real.toNNReal (schurMarginalVar SigmaE σ (lam q) j)) x)) =
        w q * schurMarginalVar SigmaE σ (lam q) j := fun q => by
    rw [integral_const_mul, (gaussianPDFReal_integral_centered_sq (μ j) (hv_ne q)).1,
      Real.coe_toNNReal _ (hv_pos q).le]
  simp_rw [hterm]
  have hsum_eq :
      (∑ q : Fin Q, w q * schurMarginalVar SigmaE σ (lam q) j) =
        SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 := by
    unfold schurMarginalVar
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hpos : 0 < SigmaE j j + (∑ q : Fin Q, w q * lam q) * σ j ^ 2 := by
    rw [← hsum_eq]
    have hQne : Nonempty (Fin Q) := by
      by_contra h
      have : IsEmpty (Fin Q) := not_nonempty_iff.mp h
      simp at hw_sum
    obtain ⟨q₀⟩ := hQne
    exact Finset.sum_pos' (fun q _ => mul_nonneg (hw q).le (hv_pos q).le)
      ⟨q₀, Finset.mem_univ q₀, mul_pos (hw q₀) (hv_pos q₀)⟩
  exact ⟨hsum_eq, hpos⟩

theorem conformalRank_pos (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    1 ≤ conformalRank m a M := by
  unfold conformalRank
  have h1 : 1 ≤ M - a := by omega
  have h2 : M ≤ (m + 1) * (M - a) + M - 1 := by
    have : 1 ≤ (m + 1) * (M - a) := Nat.mul_pos (Nat.succ_pos m) (by omega)
    omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by simpa using h2)

theorem conformalRank_ceil_ge (m : ℕ) {a M : ℕ} (_ha : 0 < a) (hM : a < M) :
    ((m : ℝ) + 1) * (1 - (a : ℝ) / (M : ℝ)) ≤ (conformalRank m a M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_nat : (m + 1) * (M - a) ≤ conformalRank m a M * M := by
    unfold conformalRank
    have hmod := Nat.div_add_mod ((m + 1) * (M - a) + M - 1) M
    have hlt : ((m + 1) * (M - a) + M - 1) % M < M := Nat.mod_lt _ (by omega)
    have h1 : 1 ≤ (m + 1) * (M - a) := Nat.mul_pos (Nat.succ_pos m) (by omega)
    rw [mul_comm M] at hmod
    omega
  have hdiv_real : (((m + 1) * (M - a) : ℕ) : ℝ) ≤ (conformalRank m a M : ℝ) * (M : ℝ) := by
    exact_mod_cast hdiv_nat
  have hsub : ((M - a : ℕ) : ℝ) = (M : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hM)
  push_cast [hsub] at hdiv_real
  rw [show 1 - (a : ℝ) / (M : ℝ) = ((M : ℝ) - (a : ℝ)) / (M : ℝ) by field_simp [hMpos.ne']]
  rw [mul_div_assoc', div_le_iff₀ hMpos]
  exact hdiv_real

theorem conformalRank_ceil_lt (m : ℕ) {a M : ℕ} (_ha : 0 < a) (hM : a < M) :
    (conformalRank m a M : ℝ) < ((m : ℝ) + 1) * (1 - (a : ℝ) / (M : ℝ)) + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat : conformalRank m a M * M ≤ (m + 1) * (M - a) + M - 1 := by
    unfold conformalRank
    simpa [mul_comm] using Nat.mul_div_le ((m + 1) * (M - a) + M - 1) M
  have hlt_nat : conformalRank m a M * M < (m + 1) * (M - a) + M := by omega
  have hlt_real : (conformalRank m a M : ℝ) * (M : ℝ) < (((m + 1) * (M - a) + M : ℕ) : ℝ) := by
    exact_mod_cast hlt_nat
  have hsub : ((M - a : ℕ) : ℝ) = (M : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hM)
  push_cast [hsub] at hlt_real
  have hrhs :
      (((m : ℝ) + 1) * (1 - (a : ℝ) / (M : ℝ)) + 1) * (M : ℝ) =
        ((m : ℝ) + 1) * ((M : ℝ) - (a : ℝ)) + (M : ℝ) := by
    field_simp [hMpos.ne']
  rw [← mul_lt_mul_iff_left₀ hMpos, hrhs]
  exact hlt_real

theorem conformalRank_coverage_bound (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    1 - (a : ℝ) / (M : ℝ) ≤ (conformalRank m a M : ℝ) / ((m : ℝ) + 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm1, mul_comm]
  exact conformalRank_ceil_ge m ha hM

theorem conformalRank_le_iff_sufficient (m : ℕ) {a M : ℕ} (ha : 0 < a) (hM : a < M) :
    conformalRank m a M ≤ m ↔ M ≤ (m + 1) * a := by
  unfold conformalRank
  have hMpos : 0 < M := by omega
  have h1 : 1 ≤ (m + 1) * (M - a) := Nat.mul_pos (Nat.succ_pos m) (by omega)
  have hdist : (m + 1) * M = m * M + M := by ring
  have hdiv_iff : ((m + 1) * (M - a) + M - 1) / M ≤ m ↔ (m + 1) * (M - a) ≤ m * M := by
    constructor
    · intro h
      have hlt : ((m + 1) * (M - a) + M - 1) < (m + 1) * M := by
        exact (Nat.div_lt_iff_lt_mul hMpos).mp (Nat.lt_succ_of_le h)
      omega
    · intro h
      have hlt : (m + 1) * (M - a) + M - 1 < (m + 1) * M := by omega
      have hdiv := (Nat.div_lt_iff_lt_mul hMpos).mpr hlt
      omega
  rw [hdiv_iff]
  have hmul_sub : (m + 1) * (M - a) + (m + 1) * a = (m + 1) * M := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hM)]
  omega

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

/-- Witness 1: concrete `N = 2, p = 2` Mesa-Newton precision matrix, exact permutation invariance
under `swap 0 1`, strict SPD, and Cholesky whitening with exact `log det`. -/
theorem witness_mesa_perm_invariant_and_spd :
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
    let X : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![-1, 1]]
    let valid : Fin 2 → ℝ := ![1, 1]
    let omega : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    P.PosDef ∧
      L⁻¹ * P * (L⁻¹)ᵀ = 1 ∧
      Real.log P.det = 2 * (Real.log 2 + Real.log 3) ∧
      (mesaPrecision P (1 / 10) 1 valid omega X).PosDef ∧
      mesaPrecision P (1 / 10) 1 (valid ∘ σ) (omega ∘ σ) (X ∘ σ) =
        mesaPrecision P (1 / 10) 1 valid omega X := by
  intro L P X valid omega σ
  have hlow : ∀ i j : Fin 2, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hdiag : ∀ i : Fin 2, 0 < L i i := by
    intro i
    fin_cases i <;> norm_num [L]
  have hPpos : P.PosDef := cholesky_posDef_of_factor hlow hdiag rfl
  have hwhite := (cholesky_whitening_exact hlow hdiag rfl).1
  have hlog : Real.log P.det = 2 * (Real.log 2 + Real.log 3) := by
    rw [(cholesky_det_and_logDet hlow hdiag rfl).2]
    simp [L, Fin.sum_univ_two]
  have hHpos : (mesaPrecision P (1 / 10) 1 valid omega X).PosDef :=
    mesaPrecision_posDef hPpos (by norm_num) (by norm_num)
      (fun i => by fin_cases i <;> norm_num [valid])
      (fun i => by fin_cases i <;> norm_num [omega])
  have hperm := mesaPrecision_perm_invariant P (1 / 10) 1 valid omega X σ
  exact ⟨hPpos, hwhite, hlog, hHpos, hperm⟩

/-- Witness 2: concrete `D = 2` `asinh`-bounded affine coupling layer (`s_max = 12/10, t_max = 6`)
with exact analytical inverse, inverse log-det cancellation, uniform bound
`|couplingLayerLogDetFwd L z| ≤ 24/10`, and coordinate linear growth envelope. -/
theorem witness_bounded_coupling_invertible_and_bounded :
    let L : CouplingLayerParams 2 := {
      sMax := 12 / 10
      tMax := 6
      m := ![true, false]
      Q := 1
      rawS := fun u => ![0, u 0]
      rawT := fun u => ![0, 2 * u 0]
    }
    let z : Fin 2 → ℝ := ![1, -2]
    couplingLayerInv L (couplingLayerFwd L z) = z ∧
      couplingLayerLogDetInv L (couplingLayerFwd L z) + couplingLayerLogDetFwd L z = 0 ∧
      |couplingLayerLogDetFwd L z| ≤ 24 / 10 ∧
      Real.exp (-(12 / 10 : ℝ)) * |z 1| - 6 ≤ |couplingLayerFwd L z 1| ∧
      |couplingLayerFwd L z 1| ≤ Real.exp (12 / 10 : ℝ) * |z 1| + 6 := by
  intro L z
  have hQ : L.Qᵀ * L.Q = 1 := by simp [L]
  have hs0 : 0 < L.sMax := by show (0 : ℝ) < 12 / 10; norm_num
  have ht0 : 0 < L.tMax := by show (0 : ℝ) < 6; norm_num
  have hinv := couplingLayerInv_couplingLayerFwd L hQ z
  have hcancel := couplingLayer_logDet_inv_cancel L z
  have hbound : |couplingLayerLogDetFwd L z| ≤ 24 / 10 := by
    have h := couplingLayer_logDet_uniform_bound L hs0 z
    have hval : ((2 : ℕ) : ℝ) * L.sMax = 24 / 10 := by
      show ((2 : ℕ) : ℝ) * (12 / 10 : ℝ) = 24 / 10
      norm_num
    exact h.trans hval.le
  have hlin := boundedCoupling_coord_linear_bounds hs0 ht0 L.m L.rawS L.rawT (L.Q *ᵥ z) 1
  have hQz : L.Q *ᵥ z = z := by
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z = z
    exact one_mulVec z
  have hfwd_eq : couplingLayerFwd L z 1 = boundedCouplingFwd L.sMax L.tMax L.m L.rawS L.rawT z 1 := by
    unfold couplingLayerFwd
    rw [hQz]
  rw [hQz] at hlin
  rw [hfwd_eq]
  exact ⟨hinv, hcancel, hbound, hlin.1, hlin.2⟩

/-- Witness 3: concrete `m = 2, Q = 2` Schur scale-mixture joint normalization & positive marginal
variance, plus `M = 2^24, a = 1677722` (`≈ 0.1 * 2^24`) exact dyadic conformal rank witness
separating sufficient (`m = 9`) and insufficient (`m = 8`) calibration set sizes. -/
theorem witness_schur_mixture_and_conformal_rank :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → ℝ := ![0, 1]
    let SigmaE : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 2 → ℝ := ![1, 3]
    (∫⁻ y : Fin 2 → ℝ, schurMixturePdf w μ SigmaE σ lam y ∂volume = 1) ∧
      (∫ x : ℝ, (x - μ 1) ^ 2 * schurMarginalMixPdfReal w μ SigmaE σ lam 1 x = 9) ∧
      conformalRank 9 1677722 (2 ^ 24) = 9 ∧
      conformalRank 9 1677722 (2 ^ 24) ≤ 9 ∧
      1 - (1677722 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) ≤ (conformalRank 9 1677722 (2 ^ 24) : ℝ) / 10 ∧
      ¬ (conformalRank 8 1677722 (2 ^ 24) ≤ 8) := by
  intro w μ SigmaE σ lam
  have hw : ∀ q : Fin 2, 0 < w q := fun q => by fin_cases q <;> norm_num [w]
  have hw_sum : ∑ q : Fin 2, w q = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hSigmaE : SigmaE.PosSemidef := Matrix.PosSemidef.one
  have hσ : ∀ j : Fin 2, 0 < σ j := fun j => by fin_cases j <;> norm_num [σ]
  have hlam : ∀ q : Fin 2, 0 < lam q := fun q => by fin_cases q <;> norm_num [lam]
  have hjoint := schurMixturePdf_lintegral_eq_one μ hw hw_sum hSigmaE hσ hlam
  have hvar : (∫ x : ℝ, (x - μ 1) ^ 2 * schurMarginalMixPdfReal w μ SigmaE σ lam 1 x) = 9 := by
    have h := (schurMarginalMixPdf_var_eq μ hw hw_sum hSigmaE hσ hlam 1).1
    rw [h]
    simp [SigmaE, w, lam, σ, Fin.sum_univ_two]
    norm_num
  have hrank9 : conformalRank 9 1677722 (2 ^ 24) = 9 := by
    unfold conformalRank; norm_num
  have hle9 : conformalRank 9 1677722 (2 ^ 24) ≤ 9 := by
    rw [conformalRank_le_iff_sufficient 9 (by norm_num) (by norm_num)]
    norm_num
  have hcov : 1 - (1677722 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) ≤
      (conformalRank 9 1677722 (2 ^ 24) : ℝ) / 10 := by
    have h := conformalRank_coverage_bound 9 (a := 1677722) (M := 2 ^ 24)
      (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  have hnot8 : ¬ (conformalRank 8 1677722 (2 ^ 24) ≤ 8) := by
    rw [conformalRank_le_iff_sufficient 8 (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hjoint, hvar, hrank9, hle9, hcov, hnot8⟩

end NumenomicsPPL

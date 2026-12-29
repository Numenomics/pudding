import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Fisher Metric Promotion, Generalized-Eigenvalue Spectral Damping & Capped Warmup Guard

Formalizes the mathematical foundations for statistical Fisher metric promotion with
Ledoit-Wolf / ridge shrinkage, clipped generalized-eigenvalue spectral damping, and a
capped disagreement-guarded warmup scheduler:

1. **Ledoit-Wolf / Ridge-Shrunk Empirical Fisher SPD Preservation:**
   - `empiricalFisher grads` is `(m : ℝ)⁻¹ • ∑ k, g_k g_kᵀ`; it is symmetric (`IsHermitian`)
     and positive semidefinite (`PosSemidef`) for all sample counts `m` and dimensions `d`.
   - `shrunkFisher α τ F = (1 - α) • F + (α * τ) • 1` is strictly positive definite
     (`Matrix.PosDef`) for `α ∈ (0, 1]` and `τ > 0`, with explicit quadratic-form floor
     `α * τ * ∑ i, (x i)^2 ≤ xᵀ (shrunkFisher α τ F) x`, and preserves `trace F` when
     `τ = F.trace / d` (`d > 0`).

2. **Clipped Generalized-Eigenvalue Spectral Damping & Congruence Sandwich:**
   - `clampEigen lo hi γ lam = max lo (min hi ((max lam 0) ^ γ))` lies strictly in `[lo, hi]`
     and is strictly positive and monotone for `0 < lo ≤ hi` and `0 < γ`.
   - Given any Hermitian matrix `A` with orthogonal eigenbasis `Q = eigenBasis hA`,
     `dampedMatrix A hA lo hi γ = Q * diagonal (clampEigen lo hi γ ∘ hA.eigenvalues) * Qᵀ`
     is strictly SPD, satisfies `lo ‖x‖₂² ≤ xᵀ M x ≤ hi ‖x‖₂²`, has exact inverse
     `M⁻¹ = Q * diagonal (φ(λ_i)⁻¹) * Qᵀ` satisfying `hi⁻¹ ‖x‖₂² ≤ xᵀ M⁻¹ x ≤ lo⁻¹ ‖x‖₂²`
     (condition number cap `κ(M) ≤ hi / lo`), and satisfies
     `log (det M) = ∑ i, log (φ(λ_i)) ∈ [d log lo, d log hi]`.
   - **Metric convention for precision-side generalized Fisher pencil damping:**
     This module formalizes the mathematical foundations for precision-side generalized Fisher
     pencil damping. Let `L` be an invertible factor (e.g., lower-triangular Cholesky factor)
     of the base SPD precision metric `B = baseMetric L = L * Lᵀ`. Given a Hermitian Fisher
     matrix `F`, the whitened Fisher matrix `A = whitenedFisher L F = L⁻¹ * F * (L⁻¹)ᵀ` has
     the generalized eigenvalues of the pencil `(F, B)` (since `F v = λ B v ↔ A (Lᵀ v) = λ (Lᵀ v)`).
     The pulled-back damped metric
     `M_full = generalizedDampedMetric L F hF lo hi γ = L * dampedMatrix A hA lo hi γ * Lᵀ`
     is strictly SPD and satisfies BOTH the exact primal relative Rayleigh sandwich
     `lo * (xᵀ B x) ≤ xᵀ M_full x ≤ hi * (xᵀ B x)` AND the exact inverse pullback sandwich
     `hi⁻¹ * (xᵀ B⁻¹ x) ≤ xᵀ M_full⁻¹ x ≤ lo⁻¹ * (xᵀ B⁻¹ x)` (so with `B = Σ_base⁻¹`, the
     inverse sandwich gives exact inverse-mass bounds relative to `Σ_base`; exact equivalence
     to Cascade's current `C_q # C_g⁻¹` estimator in `nuts.rs` is not formalized here), with
     `M_full = B` when `F = B` and `lo ≤ 1 ≤ hi`.

3. **Capped Warmup Disagreement Guard (Termination + Post-Warmup Invariance):**
   - Formalizes `disagrees rhat rhatMax scaleRatio ratioMax := rhat > rhatMax ∨ scaleRatio > ratioMax`
     together with the computable rational decision function `disagreesRat` and default thresholds
     `defaultDisagreesRat` (`rhat > 1.03 || scale_ratio > 1.5`).
   - Formalizes the capped warmup scheduler `runWarmup` with `baseWindows` and `maxExtraWindows`
     and proves bounded termination (`≤ baseWindows + maxExtraWindows` for any oracle),
     zero overhead when clean (`extraWindows = 0` when `¬ disagrees` after `baseWindows`), and
     post-warmup target invariance for all `n` steps of any family of `π`-invariant Markov
     kernels `K : SPDMetric d → ProbabilityTheory.Kernel X X` frozen after warmup.

4. **Non-Vacuity Witnesses:**
   - Concrete `2×2` singular rank-1 empirical Fisher matrix, non-diagonal lower-triangular
     base factor `L = !![2, 0; 1, 1]`, shrunk & generalized-damped metric witness, and concrete
     clean vs. adversarial warmup scheduler witnesses.
-/

namespace Cascade.Metrics.FisherDamping

open Matrix
open scoped BigOperators

/-! ## Computable Disagreement Decision & Capped Warmup Scheduler -/

/-- Computable rational disagreement check matching `rhat > rhatMax || scaleRatio > ratioMax`. -/
def disagreesRat (rhat rhatMax scaleRatio ratioMax : ℚ) : Bool :=
  decide (rhat > rhatMax) || decide (scaleRatio > ratioMax)

/-- Computable default warmup disagreement veto for the Rank #4 Arm 3 warmup disagreement
guard specification (`rhat > 1.03 || scale_ratio > 1.5`; distinct from `origin/main`
`adaptive_walnuts.rs`, which currently combines split `R̂` with ESS). -/
def defaultDisagreesRat (rhat scaleRatio : ℚ) : Bool :=
  disagreesRat rhat (103 / 100) scaleRatio (3 / 2)

/-- Result of executing the capped disagreement-guarded warmup scheduler. -/
structure WarmupResult (H : Type*) where
  totalWindows : ℕ
  extraWindows : ℕ
  finalHistory : H

/-- Execute `n` mandatory base adaptation windows starting at index `startWindow`. -/
def runBaseWindows {H : Type*} (step : ℕ → H → H) (startWindow : ℕ) (hist : H) : ℕ → H
  | 0 => hist
  | n + 1 => runBaseWindows step (startWindow + 1) (step startWindow hist) n

/-- Execute up to `remaining` extra adaptation windows while `checkDisagrees` still fires. -/
def runExtraWindows {H : Type*} (step : ℕ → H → H) (checkDisagrees : H → Bool)
    (currentWindow extraDone : ℕ) (hist : H) : ℕ → WarmupResult H
  | 0 => ⟨currentWindow, extraDone, hist⟩
  | remaining + 1 =>
      if checkDisagrees hist then
        runExtraWindows step checkDisagrees (currentWindow + 1) (extraDone + 1)
          (step currentWindow hist) remaining
      else
        ⟨currentWindow, extraDone, hist⟩

/-- Capped warmup scheduler: runs `baseWindows` mandatory windows, then at most
`maxExtraWindows` additional windows gated by `checkDisagrees`. -/
def runWarmup {H : Type*} (step : ℕ → H → H) (checkDisagrees : H → Bool)
    (baseWindows maxExtraWindows : ℕ) (initHist : H) : WarmupResult H :=
  let baseHist := runBaseWindows step 0 initHist baseWindows
  runExtraWindows step checkDisagrees baseWindows 0 baseHist maxExtraWindows

end Cascade.Metrics.FisherDamping

noncomputable section

namespace Cascade.Metrics.FisherDamping

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ## 1. Ledoit-Wolf / Ridge-Shrunk Empirical Fisher SPD Preservation -/

/-- Unnormalized empirical Fisher outer-product sum `∑_k g_k g_kᵀ`. -/
def empiricalFisherSum {m d : ℕ} (grads : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin m, Matrix.vecMulVec (grads k) (grads k)

/-- Empirical Fisher score-covariance matrix `(1 / m) ∑_k g_k g_kᵀ`
(evaluates to `0` when `m = 0` since `(0 : ℝ)⁻¹ = 0`). -/
def empiricalFisher {m d : ℕ} (grads : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((m : ℝ)⁻¹) • empiricalFisherSum grads

/-- Ledoit-Wolf / ridge-shrunk Fisher matrix `(1 - α) • F + (α * τ) • I`. -/
def shrunkFisher {d : ℕ} (α τ : ℝ) (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - α) • F + (α * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)

private lemma dotProduct_self_eq_sum_sq {d : ℕ} (x : Fin d → ℝ) :
    dotProduct x x = ∑ i : Fin d, (x i) ^ 2 := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sum_sq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin d, (x i) ^ 2 := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Quadratic form of a rank-one outer product `g gᵀ`: `xᵀ (g gᵀ) x = (gᵀ x)²`. -/
theorem outerProduct_quadForm {d : ℕ} (g x : Fin d → ℝ) :
    dotProduct x (Matrix.vecMulVec g g *ᵥ x) = (dotProduct g x) ^ 2 := by
  unfold dotProduct Matrix.mulVec Matrix.vecMulVec
  simp only [Matrix.of_apply, dotProduct]
  calc
    ∑ i : Fin d, x i * ∑ j : Fin d, g i * g j * x j
        = ∑ i : Fin d, (g i * x i) * ∑ j : Fin d, g j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    _ = (∑ i : Fin d, g i * x i) * (∑ j : Fin d, g j * x j) := by
            rw [← Finset.sum_mul]
    _ = (∑ i : Fin d, g i * x i) ^ 2 := by ring

/-- Quadratic form of the unnormalized empirical Fisher sum. -/
theorem empiricalFisherSum_quadForm {m d : ℕ} (grads : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    dotProduct x (empiricalFisherSum grads *ᵥ x) =
      ∑ k : Fin m, (dotProduct (grads k) x) ^ 2 := by
  unfold empiricalFisherSum
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => outerProduct_quadForm (grads k) x

/-- Quadratic form of the normalized empirical Fisher matrix. -/
theorem empiricalFisher_quadForm {m d : ℕ} (grads : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    dotProduct x (empiricalFisher grads *ᵥ x) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, (dotProduct (grads k) x) ^ 2 := by
  unfold empiricalFisher
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, empiricalFisherSum_quadForm]

/-- The unnormalized empirical Fisher sum is symmetric (`IsHermitian`). -/
theorem empiricalFisherSum_isHermitian {m d : ℕ} (grads : Fin m → Fin d → ℝ) :
    (empiricalFisherSum grads).IsHermitian := by
  change (empiricalFisherSum grads)ᵀ = empiricalFisherSum grads
  unfold empiricalFisherSum
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i j
  simp [Matrix.vecMulVec, mul_comm]

/-- The unnormalized empirical Fisher sum is positive semidefinite. -/
theorem empiricalFisherSum_posSemidef {m d : ℕ} (grads : Fin m → Fin d → ℝ) :
    (empiricalFisherSum grads).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨empiricalFisherSum_isHermitian grads, fun x => ?_⟩
  change 0 ≤ dotProduct x (empiricalFisherSum grads *ᵥ x)
  rw [empiricalFisherSum_quadForm]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The empirical Fisher matrix `(1 / m) ∑_k g_k g_kᵀ` is symmetric (`IsHermitian`). -/
theorem empiricalFisher_isHermitian {m d : ℕ} (grads : Fin m → Fin d → ℝ) :
    (empiricalFisher grads).IsHermitian := by
  have hsum : (empiricalFisherSum grads)ᵀ = empiricalFisherSum grads :=
    empiricalFisherSum_isHermitian grads
  change (empiricalFisher grads)ᵀ = empiricalFisher grads
  unfold empiricalFisher
  rw [Matrix.transpose_smul, hsum]

/-- The empirical Fisher matrix `(1 / m) ∑_k g_k g_kᵀ` is positive semidefinite. -/
theorem empiricalFisher_posSemidef {m d : ℕ} (grads : Fin m → Fin d → ℝ) :
    (empiricalFisher grads).PosSemidef := by
  unfold empiricalFisher
  exact (empiricalFisherSum_posSemidef grads).smul (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Shrinking a symmetric matrix toward a multiple of the identity preserves symmetry. -/
theorem shrunkFisher_isHermitian {d : ℕ} (α τ : ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F.IsHermitian) :
    (shrunkFisher α τ F).IsHermitian := by
  have hFt : Fᵀ = F := hF
  change (shrunkFisher α τ F)ᵀ = shrunkFisher α τ F
  unfold shrunkFisher
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, hFt]

/-- Exact quadratic-form decomposition of `shrunkFisher α τ F`. -/
theorem shrunkFisher_quad_eq {d : ℕ} (α τ : ℝ) (F : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dotProduct x (shrunkFisher α τ F *ᵥ x) =
      (1 - α) * dotProduct x (F *ᵥ x) + (α * τ) * ∑ i : Fin d, (x i) ^ 2 := by
  unfold shrunkFisher
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_self_eq_sum_sq]

/-- Explicit quadratic-form lower bound for `shrunkFisher α τ F`:
for `α ≤ 1` and PSD `F`, `α * τ * ‖x‖₂² ≤ xᵀ (shrunkFisher α τ F) x`. -/
theorem shrunkFisher_quad_lower {d : ℕ} {α τ : ℝ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hα1 : α ≤ 1) (hF : F.PosSemidef) (x : Fin d → ℝ) :
    α * τ * ∑ i : Fin d, (x i) ^ 2 ≤ dotProduct x (shrunkFisher α τ F *ᵥ x) := by
  rw [shrunkFisher_quad_eq]
  have hFx : 0 ≤ dotProduct x (F *ᵥ x) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF).2 x
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hterm : 0 ≤ (1 - α) * dotProduct x (F *ᵥ x) := mul_nonneg h1α hFx
  linarith

/-- Ledoit-Wolf / ridge-shrunk Fisher matrix is strictly positive definite for any PSD `F`,
`α ∈ (0, 1]`, and `τ > 0`. -/
theorem shrunkFisher_posDef {d : ℕ} {α τ : ℝ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (hF : F.PosSemidef) :
    (shrunkFisher α τ F).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨shrunkFisher_isHermitian α τ F hF.isHermitian, fun x hx => ?_⟩
  change 0 < dotProduct x (shrunkFisher α τ F *ᵥ x)
  have hlb := shrunkFisher_quad_lower (τ := τ) hα1 hF x
  have hpos : 0 < α * τ * ∑ i : Fin d, (x i) ^ 2 :=
    mul_pos (mul_pos hα0 hτ) (sum_sq_pos_of_ne_zero hx)
  exact lt_of_lt_of_le hpos hlb

/-- Direct corollary: shrinking the empirical Fisher matrix of any sample of gradients yields
a strictly positive definite matrix. -/
theorem shrunkEmpiricalFisher_posDef {m d : ℕ} {α τ : ℝ}
    (grads : Fin m → Fin d → ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    (shrunkFisher α τ (empiricalFisher grads)).PosDef :=
  shrunkFisher_posDef hα0 hα1 hτ (empiricalFisher_posSemidef grads)

/-- Exact trace of `shrunkFisher α τ F`. -/
theorem shrunkFisher_trace {d : ℕ} (α τ : ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (shrunkFisher α τ F) = (1 - α) * Matrix.trace F + α * τ * (d : ℝ) := by
  unfold shrunkFisher
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, smul_eq_mul, Fintype.card_fin]

/-- Ledoit-Wolf trace-preservation identity: shrinking toward `(trace F / d) • I` preserves
the exact trace of `F` for every `d > 0`. -/
theorem shrunkFisher_trace_preserved {d : ℕ} (hd : 0 < d) (α : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (shrunkFisher α (Matrix.trace F / (d : ℝ)) F) = Matrix.trace F := by
  rw [shrunkFisher_trace]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]
  ring

/-! ## 2. Clipped Generalized-Eigenvalue Spectral Damping & Congruence Sandwich -/

/-- Clipped power-law eigenvalue damping map `φ(λ) = max lo (min hi ((max λ 0)^γ))`. -/
def clampEigen (lo hi γ lam : ℝ) : ℝ :=
  max lo (min hi (Real.rpow (max lam 0) γ))

/-- Orthonormal eigenvector matrix `Q` of a real symmetric matrix `A`, extracted from
Mathlib's chosen `hA.eigenvectorUnitary`. -/
def eigenBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

/-- Spectrally damped matrix `Q * diag(clampEigen lo hi γ (λ_i)) * Qᵀ` constructed using
Mathlib's chosen orthonormal eigenbasis `Q = eigenBasis hA`. While scalar spectral
transformation is mathematically basis-independent (including on repeated eigenvalues),
independence across arbitrary alternative diagonalizations is not separately formalized here. -/
def dampedMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (lo hi γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  eigenBasis hA * diagonal (fun i => clampEigen lo hi γ (hA.eigenvalues i)) * (eigenBasis hA)ᵀ

/-- Closed-form spectral inverse `Q * diag((clampEigen lo hi γ (λ_i))⁻¹) * Qᵀ`. -/
def dampedMatrixInv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (lo hi γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  eigenBasis hA * diagonal (fun i => (clampEigen lo hi γ (hA.eigenvalues i))⁻¹) *
    (eigenBasis hA)ᵀ

/-- Base SPD metric `B = L * Lᵀ` factored by an invertible matrix `L`
(e.g., lower-triangular Cholesky factor). -/
def baseMetric {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  L * Lᵀ

/-- Whitened Fisher matrix `A = L⁻¹ * F * (L⁻¹)ᵀ`, whose eigenvalues are the generalized
eigenvalues of the pencil `(F, B)` where `B = L * Lᵀ`. -/
def whitenedFisher {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  L⁻¹ * F * (L⁻¹)ᵀ

/-- Clipped eigenvalue damping lies inside `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clampEigen_bounds {lo hi γ lam : ℝ} (hlo_hi : lo ≤ hi) :
    lo ≤ clampEigen lo hi γ lam ∧ clampEigen lo hi γ lam ≤ hi :=
  ⟨le_max_left _ _, max_le hlo_hi (min_le_left _ _)⟩

/-- Clipped eigenvalue damping is strictly positive whenever `0 < lo ≤ hi`. -/
theorem clampEigen_pos {lo hi γ lam : ℝ} (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    0 < clampEigen lo hi γ lam :=
  lt_of_lt_of_le hlo (clampEigen_bounds hlo_hi).1

/-- Clipped eigenvalue damping is monotone in `lam` for any `γ ≥ 0`. -/
theorem clampEigen_mono {lo hi γ lam₁ lam₂ : ℝ} (hγ : 0 ≤ γ) (h : lam₁ ≤ lam₂) :
    clampEigen lo hi γ lam₁ ≤ clampEigen lo hi γ lam₂ := by
  unfold clampEigen
  have hmax : max lam₁ 0 ≤ max lam₂ 0 := max_le_max_right 0 h
  have hrpow : Real.rpow (max lam₁ 0) γ ≤ Real.rpow (max lam₂ 0) γ :=
    Real.rpow_le_rpow (le_max_right _ _) hmax hγ
  exact max_le_max_left lo (min_le_min_left hi hrpow)

/-- Inside the unclamped band, `clampEigen lo hi γ lam = lam ^ γ`. -/
theorem clampEigen_eq_rpow {lo hi γ lam : ℝ} (hlam : 0 ≤ lam)
    (hlo : lo ≤ Real.rpow lam γ) (hhi : Real.rpow lam γ ≤ hi) :
    clampEigen lo hi γ lam = Real.rpow lam γ := by
  unfold clampEigen
  rw [max_eq_left hlam, min_eq_right hhi, max_eq_right hlo]

/-- At unit generalized eigenvalue `λ = 1`, `clampEigen lo hi γ 1 = 1` whenever `lo ≤ 1 ≤ hi`. -/
theorem clampEigen_one {lo hi γ : ℝ} (hlo : lo ≤ 1) (hhi : 1 ≤ hi) :
    clampEigen lo hi γ 1 = 1 := by
  have h1 : Real.rpow (1 : ℝ) γ = 1 := Real.one_rpow γ
  rw [clampEigen_eq_rpow zero_le_one (by rw [h1]; exact hlo) (by rw [h1]; exact hhi), h1]

private lemma eigenBasis_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    eigenBasis hA * (eigenBasis hA)ᵀ = 1 := by
  simpa [eigenBasis, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma eigenBasis_transpose_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    (eigenBasis hA)ᵀ * eigenBasis hA = 1 := by
  simpa [eigenBasis, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigenBasis_det_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (eigenBasis hA).det ^ 2 = 1 := by
  have h := congr_arg Matrix.det (eigenBasis_mul_transpose hA)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  simpa [sq] using h

private lemma eigenBasis_isUnit_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    IsUnit (eigenBasis hA).det := by
  have h : (eigenBasis hA).det * (eigenBasis hA).det = 1 := by
    simpa [sq] using eigenBasis_det_sq hA
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

private lemma quadForm_conj_transpose {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dotProduct x ((C * M * Cᵀ) *ᵥ x) = dotProduct (Cᵀ *ᵥ x) (M *ᵥ (Cᵀ *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma quadForm_diagonal {d : ℕ} (f x : Fin d → ℝ) :
    dotProduct x (diagonal f *ᵥ x) = ∑ i : Fin d, f i * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sum_sq_eigenBasis_transpose_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    ∑ i : Fin d, ((eigenBasis hA)ᵀ *ᵥ x) i ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← dotProduct_self_eq_sum_sq, ← dotProduct_self_eq_sum_sq]
  calc
    dotProduct ((eigenBasis hA)ᵀ *ᵥ x) ((eigenBasis hA)ᵀ *ᵥ x)
        = dotProduct (x ᵥ* eigenBasis hA) ((eigenBasis hA)ᵀ *ᵥ x) := by
            rw [← Matrix.mulVec_transpose]
    _ = dotProduct x ((eigenBasis hA * (eigenBasis hA)ᵀ) *ᵥ x) := by
            rw [← dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct x x := by
            rw [eigenBasis_mul_transpose hA, Matrix.one_mulVec]

private lemma posDef_diagonal_of_pos {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 < f i) :
    (diagonal f).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], fun x hx => ?_⟩
  change 0 < dotProduct x (diagonal f *ᵥ x)
  rw [quadForm_diagonal]
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma congruence_transpose_posDef {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.PosDef) (hC : IsUnit C.det) :
    (C * M * Cᵀ).PosDef := by
  have hMsymm : Mᵀ = M := hM.isHermitian
  have hSymm : (C * M * Cᵀ).IsHermitian := by
    change (C * M * Cᵀ)ᵀ = C * M * Cᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMsymm,
      Matrix.mul_assoc]
  have hMdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun x hx => ?_⟩
  change 0 < dotProduct x ((C * M * Cᵀ) *ᵥ x)
  rw [quadForm_conj_transpose]
  have hCt_unit : IsUnit Cᵀ.det := by simpa [Matrix.det_transpose] using hC
  have hy : Cᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have := congr_arg ((Cᵀ)⁻¹ *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCt_unit] using this
  simpa using hMdot hy

/-- `dampedMatrix A hA lo hi γ` is symmetric (`IsHermitian`). -/
theorem dampedMatrix_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (lo hi γ : ℝ) :
    (dampedMatrix A hA lo hi γ).IsHermitian := by
  change (dampedMatrix A hA lo hi γ)ᵀ = dampedMatrix A hA lo hi γ
  unfold dampedMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `dampedMatrix A hA lo hi γ` is strictly symmetric positive definite for `0 < lo ≤ hi`. -/
theorem dampedMatrix_posDef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    (dampedMatrix A hA lo hi γ).PosDef := by
  unfold dampedMatrix
  exact congruence_transpose_posDef _ (eigenBasis hA)
    (posDef_diagonal_of_pos _ fun i => clampEigen_pos hlo hlo_hi)
    (eigenBasis_isUnit_det hA)

/-- Exact quadratic-form spectral sandwich for `dampedMatrix`:
`lo * ‖x‖₂² ≤ xᵀ (dampedMatrix A) x ≤ hi * ‖x‖₂²` for all `x`. -/
theorem dampedMatrix_quad_bounds {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo_hi : lo ≤ hi) (x : Fin d → ℝ) :
    lo * ∑ i : Fin d, (x i) ^ 2 ≤ dotProduct x (dampedMatrix A hA lo hi γ *ᵥ x) ∧
      dotProduct x (dampedMatrix A hA lo hi γ *ᵥ x) ≤ hi * ∑ i : Fin d, (x i) ^ 2 := by
  unfold dampedMatrix
  rw [quadForm_conj_transpose, quadForm_diagonal,
    ← sum_sq_eigenBasis_transpose_mulVec hA x]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (clampEigen_bounds hlo_hi).1 (sq_nonneg _)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (clampEigen_bounds hlo_hi).2 (sq_nonneg _)

/-- Exact closed-form inverse of `dampedMatrix`: `(dampedMatrix A)⁻¹ = Q diag(φ(λ_i)⁻¹) Qᵀ`. -/
theorem dampedMatrix_inv_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    (dampedMatrix A hA lo hi γ)⁻¹ = dampedMatrixInv A hA lo hi γ := by
  have hmul : dampedMatrix A hA lo hi γ * dampedMatrixInv A hA lo hi γ = 1 := by
    unfold dampedMatrix dampedMatrixInv
    calc
      eigenBasis hA * diagonal (fun i => clampEigen lo hi γ (hA.eigenvalues i)) *
            (eigenBasis hA)ᵀ *
          (eigenBasis hA * diagonal (fun i => (clampEigen lo hi γ (hA.eigenvalues i))⁻¹) *
            (eigenBasis hA)ᵀ)
          = eigenBasis hA * diagonal (fun i => clampEigen lo hi γ (hA.eigenvalues i)) *
              ((eigenBasis hA)ᵀ * eigenBasis hA) *
              diagonal (fun i => (clampEigen lo hi γ (hA.eigenvalues i))⁻¹) *
              (eigenBasis hA)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = eigenBasis hA *
            (diagonal (fun i => clampEigen lo hi γ (hA.eigenvalues i)) *
              diagonal (fun i => (clampEigen lo hi γ (hA.eigenvalues i))⁻¹)) *
            (eigenBasis hA)ᵀ := by
            rw [eigenBasis_transpose_mul hA, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = eigenBasis hA * 1 * (eigenBasis hA)ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 :
                (fun i => clampEigen lo hi γ (hA.eigenvalues i) *
                  (clampEigen lo hi γ (hA.eigenvalues i))⁻¹) = fun _ => (1 : ℝ) := by
              ext i
              exact mul_inv_cancel₀ (clampEigen_pos hlo hlo_hi).ne'
            rw [h1, Matrix.diagonal_one]
      _ = 1 := by
            rw [Matrix.mul_one, eigenBasis_mul_transpose hA]
  exact Matrix.inv_eq_right_inv hmul

/-- The inverse of `dampedMatrix` is strictly positive definite. -/
theorem dampedMatrix_inv_posDef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    (dampedMatrix A hA lo hi γ)⁻¹.PosDef := by
  rw [dampedMatrix_inv_eq A hA γ hlo hlo_hi]
  unfold dampedMatrixInv
  exact congruence_transpose_posDef _ (eigenBasis hA)
    (posDef_diagonal_of_pos _ fun i => inv_pos.mpr (clampEigen_pos hlo hlo_hi))
    (eigenBasis_isUnit_det hA)

/-- Exact quadratic-form spectral sandwich for `(dampedMatrix A)⁻¹`:
`hi⁻¹ * ‖x‖₂² ≤ xᵀ (dampedMatrix A)⁻¹ x ≤ lo⁻¹ * ‖x‖₂²`. -/
theorem dampedMatrix_inv_quad_bounds {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) (x : Fin d → ℝ) :
    hi⁻¹ * ∑ i : Fin d, (x i) ^ 2 ≤ dotProduct x ((dampedMatrix A hA lo hi γ)⁻¹ *ᵥ x) ∧
      dotProduct x ((dampedMatrix A hA lo hi γ)⁻¹ *ᵥ x) ≤ lo⁻¹ * ∑ i : Fin d, (x i) ^ 2 := by
  rw [dampedMatrix_inv_eq A hA γ hlo hlo_hi]
  unfold dampedMatrixInv
  rw [quadForm_conj_transpose, quadForm_diagonal,
    ← sum_sq_eigenBasis_transpose_mulVec hA x]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < clampEigen lo hi γ (hA.eigenvalues i) := clampEigen_pos hlo hlo_hi
    have hle : hi⁻¹ ≤ (clampEigen lo hi γ (hA.eigenvalues i))⁻¹ :=
      inv_anti₀ hpos (clampEigen_bounds hlo_hi).2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : (clampEigen lo hi γ (hA.eigenvalues i))⁻¹ ≤ lo⁻¹ :=
      inv_anti₀ hlo (clampEigen_bounds hlo_hi).1
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Exact condition-number cap `κ(dampedMatrix A) ≤ hi / lo`: for any nonzero `x, y`,
the ratio of Rayleigh quotients is at most `hi / lo`. -/
theorem dampedMatrix_condition_cap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi)
    {x y : Fin d → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (dotProduct x (dampedMatrix A hA lo hi γ *ᵥ x) / ∑ i : Fin d, (x i) ^ 2) /
      (dotProduct y (dampedMatrix A hA lo hi γ *ᵥ y) / ∑ i : Fin d, (y i) ^ 2) ≤
      hi / lo := by
  have hx_pos : 0 < ∑ i : Fin d, (x i) ^ 2 := sum_sq_pos_of_ne_zero hx
  have hy_pos : 0 < ∑ i : Fin d, (y i) ^ 2 := sum_sq_pos_of_ne_zero hy
  have hbx := (dampedMatrix_quad_bounds A hA γ hlo_hi x).2
  have hby := (dampedMatrix_quad_bounds A hA γ hlo_hi y).1
  have hrx : dotProduct x (dampedMatrix A hA lo hi γ *ᵥ x) / ∑ i : Fin d, (x i) ^ 2 ≤ hi :=
    (div_le_iff₀ hx_pos).mpr hbx
  have hry : lo ≤ dotProduct y (dampedMatrix A hA lo hi γ *ᵥ y) / ∑ i : Fin d, (y i) ^ 2 :=
    (le_div_iff₀ hy_pos).mpr hby
  have hry_pos :
      0 < dotProduct y (dampedMatrix A hA lo hi γ *ᵥ y) / ∑ i : Fin d, (y i) ^ 2 :=
    lt_of_lt_of_le hlo hry
  have hhi_nn : 0 ≤ hi := le_trans hlo.le hlo_hi
  calc
    (dotProduct x (dampedMatrix A hA lo hi γ *ᵥ x) / ∑ i : Fin d, (x i) ^ 2) /
        (dotProduct y (dampedMatrix A hA lo hi γ *ᵥ y) / ∑ i : Fin d, (y i) ^ 2)
        ≤ hi / (dotProduct y (dampedMatrix A hA lo hi γ *ᵥ y) / ∑ i : Fin d, (y i) ^ 2) :=
          div_le_div_of_nonneg_right hrx hry_pos.le
    _ ≤ hi / lo := div_le_div_of_nonneg_left hhi_nn hlo hry

/-- Exact determinant formula for `dampedMatrix`: product of clipped damped eigenvalues. -/
theorem dampedMatrix_det_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (lo hi γ : ℝ) :
    (dampedMatrix A hA lo hi γ).det =
      ∏ i : Fin d, clampEigen lo hi γ (hA.eigenvalues i) := by
  unfold dampedMatrix
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hq : (eigenBasis hA).det * (eigenBasis hA).det = 1 := by
    simpa [sq] using eigenBasis_det_sq hA
  calc
    (eigenBasis hA).det * (∏ i : Fin d, clampEigen lo hi γ (hA.eigenvalues i)) *
        (eigenBasis hA).det
        = ((eigenBasis hA).det * (eigenBasis hA).det) *
            ∏ i : Fin d, clampEigen lo hi γ (hA.eigenvalues i) := by ring
    _ = ∏ i : Fin d, clampEigen lo hi γ (hA.eigenvalues i) := by rw [hq, one_mul]

/-- The determinant of `dampedMatrix` is strictly positive for `0 < lo ≤ hi`. -/
theorem dampedMatrix_det_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    0 < (dampedMatrix A hA lo hi γ).det := by
  rw [dampedMatrix_det_eq]
  exact Finset.prod_pos fun i _ => clampEigen_pos hlo hlo_hi

/-- Exact log-determinant formula for `dampedMatrix`:
`log (det (dampedMatrix A)) = ∑ i, log (clampEigen lo hi γ (λ_i))`. -/
theorem dampedMatrix_logDet_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    Real.log (dampedMatrix A hA lo hi γ).det =
      ∑ i : Fin d, Real.log (clampEigen lo hi γ (hA.eigenvalues i)) := by
  rw [dampedMatrix_det_eq, Real.log_prod fun i _ => (clampEigen_pos hlo hlo_hi).ne']

/-- Log-determinant sandwich: `d * log lo ≤ log (det (dampedMatrix A)) ≤ d * log hi`. -/
theorem dampedMatrix_logDet_bounds {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (γ : ℝ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    (d : ℝ) * Real.log lo ≤ Real.log (dampedMatrix A hA lo hi γ).det ∧
      Real.log (dampedMatrix A hA lo hi γ).det ≤ (d : ℝ) * Real.log hi := by
  rw [dampedMatrix_logDet_eq A hA γ hlo hlo_hi]
  have hlo_sum : (d : ℝ) * Real.log lo = ∑ _i : Fin d, Real.log lo := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hhi_sum : (d : ℝ) * Real.log hi = ∑ _i : Fin d, Real.log hi := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hlo_sum, hhi_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      Real.log_le_log hlo (clampEigen_bounds hlo_hi).1
  · exact Finset.sum_le_sum fun i _ =>
      Real.log_le_log (clampEigen_pos hlo hlo_hi) (clampEigen_bounds hlo_hi).2

/-! ### Generalized-Eigenvalue Congruence Pullback -/

/-- The base metric `B = L * Lᵀ` is strictly SPD whenever `L` is invertible. -/
theorem baseMetric_posDef {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det) :
    (baseMetric L).PosDef := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  simpa [baseMetric, Matrix.mul_one] using congruence_transpose_posDef 1 L h1 hL

/-- Whitening a symmetric Fisher matrix `F` by `L⁻¹` preserves symmetry (`IsHermitian`). -/
theorem whitenedFisher_isHermitian {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ) (hF : F.IsHermitian) :
    (whitenedFisher L F).IsHermitian := by
  have hFt : Fᵀ = F := hF
  change (whitenedFisher L F)ᵀ = whitenedFisher L F
  unfold whitenedFisher
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hFt,
    Matrix.mul_assoc]

/-- Whitening a PSD Fisher matrix `F` preserves positive semidefiniteness. -/
theorem whitenedFisher_posSemidef {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F.PosSemidef) :
    (whitenedFisher L F).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨whitenedFisher_isHermitian L F hF.isHermitian, fun x => ?_⟩
  change 0 ≤ dotProduct x ((L⁻¹ * F * (L⁻¹)ᵀ) *ᵥ x)
  rw [quadForm_conj_transpose]
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF).2 ((L⁻¹)ᵀ *ᵥ x)

/-- Whitening an SPD Fisher matrix `F` by an invertible factor `L` yields an SPD matrix. -/
theorem whitenedFisher_posDef {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.PosDef) :
    (whitenedFisher L F).PosDef := by
  have hLinv : IsUnit (L⁻¹).det := by
    have hmul : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
    have hdet : (L⁻¹).det * L.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  exact congruence_transpose_posDef F L⁻¹ hF hLinv

/-- Every eigenvalue of `whitenedFisher L F = L⁻¹ * F * (L⁻¹)ᵀ` is an exact generalized
eigenvalue of the matrix pencil `(F, baseMetric L)` with `baseMetric L = L * Lᵀ`:
pulling back eigenvector `u_i` via `v_i = (L⁻¹)ᵀ *ᵥ u_i` yields `v_i ≠ 0` and
`F *ᵥ v_i = λ_i • (baseMetric L *ᵥ v_i)`. -/
theorem whitenedFisher_generalized_eigenvalue {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.IsHermitian) (i : Fin d) :
    let hA := whitenedFisher_isHermitian L F hF
    let v : Fin d → ℝ := (L⁻¹)ᵀ *ᵥ (hA.eigenvectorBasis i).ofLp
    v ≠ 0 ∧ F *ᵥ v = hA.eigenvalues i • (baseMetric L *ᵥ v) := by
  intro hA v
  set u : Fin d → ℝ := (hA.eigenvectorBasis i).ofLp
  have hu_ne : u ≠ 0 := fun h0 =>
    hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hLtLinv : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL, Matrix.transpose_one]
  have hLtv : Lᵀ *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hLtLinv, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    rw [← hLtv, hv0, Matrix.mulVec_zero]
  have heig : whitenedFisher L F *ᵥ u = hA.eigenvalues i • u :=
    hA.mulVec_eigenvectorBasis i
  have hgen : F *ᵥ v = hA.eigenvalues i • (baseMetric L *ᵥ v) := by
    calc
      F *ᵥ v
          = (L * L⁻¹) *ᵥ (F *ᵥ v) := by rw [Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
      _ = L *ᵥ (whitenedFisher L F *ᵥ u) := by
          unfold whitenedFisher
          dsimp only [v, u]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = L *ᵥ (hA.eigenvalues i • u) := by rw [heig]
      _ = hA.eigenvalues i • (L *ᵥ u) := Matrix.mulVec_smul _ _ _
      _ = hA.eigenvalues i • (baseMetric L *ᵥ v) := by
          unfold baseMetric
          rw [← hLtv, Matrix.mulVec_mulVec]
  exact ⟨hv_ne, hgen⟩

/-- Pulled-back generalized-eigenvalue spectrally damped metric:
`M_full = L * dampedMatrix (L⁻¹ * F * (L⁻¹)ᵀ) lo hi γ * Lᵀ`,
matching base SPD metric `B = L * Lᵀ`. -/
def generalizedDampedMetric {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ) (hF : F.IsHermitian)
    (lo hi γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  L * dampedMatrix (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) lo hi γ * Lᵀ

/-- `generalizedDampedMetric` is symmetric (`IsHermitian`). -/
theorem generalizedDampedMetric_isHermitian {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F.IsHermitian) (lo hi γ : ℝ) :
    (generalizedDampedMetric L F hF lo hi γ).IsHermitian := by
  change (generalizedDampedMetric L F hF lo hi γ)ᵀ = generalizedDampedMetric L F hF lo hi γ
  unfold generalizedDampedMetric
  have hD : (dampedMatrix (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) lo hi γ)ᵀ =
      dampedMatrix (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) lo hi γ :=
    dampedMatrix_isHermitian _ _ _ _ _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
    Matrix.mul_assoc]

/-- `generalizedDampedMetric` is strictly symmetric positive definite whenever `L` is invertible
and `0 < lo ≤ hi`. -/
theorem generalizedDampedMetric_posDef {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.IsHermitian) {lo hi : ℝ} (γ : ℝ)
    (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    (generalizedDampedMetric L F hF lo hi γ).PosDef := by
  unfold generalizedDampedMetric
  exact congruence_transpose_posDef _ L
    (dampedMatrix_posDef _ _ γ hlo hlo_hi) hL

/-- Exact primal relative Rayleigh sandwich against the base metric `B = L * Lᵀ`:
for all `x : Fin d → ℝ`, `lo * (xᵀ B x) ≤ xᵀ M_full x ≤ hi * (xᵀ B x)`. -/
theorem generalizedDampedMetric_quad_sandwich {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F.IsHermitian) {lo hi : ℝ} (γ : ℝ) (hlo_hi : lo ≤ hi) (x : Fin d → ℝ) :
    lo * dotProduct x (baseMetric L *ᵥ x) ≤
        dotProduct x (generalizedDampedMetric L F hF lo hi γ *ᵥ x) ∧
      dotProduct x (generalizedDampedMetric L F hF lo hi γ *ᵥ x) ≤
        hi * dotProduct x (baseMetric L *ᵥ x) := by
  have hB : dotProduct x (baseMetric L *ᵥ x) = ∑ i : Fin d, (Lᵀ *ᵥ x) i ^ 2 := by
    unfold baseMetric
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_self_eq_sum_sq]
  rw [hB]
  unfold generalizedDampedMetric
  rw [quadForm_conj_transpose]
  exact dampedMatrix_quad_bounds (whitenedFisher L F) (whitenedFisher_isHermitian L F hF)
    γ hlo_hi (Lᵀ *ᵥ x)

/-- Exact inverse pullback Rayleigh sandwich against `B⁻¹ = (L * Lᵀ)⁻¹`:
for invertible `L`, `0 < lo ≤ hi`, and all `x : Fin d → ℝ`,
`hi⁻¹ * (xᵀ B⁻¹ x) ≤ xᵀ M_full⁻¹ x ≤ lo⁻¹ * (xᵀ B⁻¹ x)`. -/
theorem generalizedDampedMetric_inv_quad_sandwich {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.IsHermitian) {lo hi : ℝ} (γ : ℝ)
    (hlo : 0 < lo) (hlo_hi : lo ≤ hi) (x : Fin d → ℝ) :
    hi⁻¹ * dotProduct x ((baseMetric L)⁻¹ *ᵥ x) ≤
        dotProduct x ((generalizedDampedMetric L F hF lo hi γ)⁻¹ *ᵥ x) ∧
      dotProduct x ((generalizedDampedMetric L F hF lo hi γ)⁻¹ *ᵥ x) ≤
        lo⁻¹ * dotProduct x ((baseMetric L)⁻¹ *ᵥ x) := by
  set D := dampedMatrix (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) lo hi γ
  have hD_pos : D.PosDef := dampedMatrix_posDef _ _ γ hlo hlo_hi
  have hD_unit : IsUnit D.det := isUnit_iff_ne_zero.mpr hD_pos.det_pos.ne'
  have hBinv : (baseMetric L)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    have hmul : baseMetric L * ((L⁻¹)ᵀ * L⁻¹) = 1 := by
      unfold baseMetric
      calc
        L * Lᵀ * ((L⁻¹)ᵀ * L⁻¹)
            = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [Matrix.transpose_mul]
        _ = L * L⁻¹ := by
            rw [Matrix.nonsing_inv_mul L hL, Matrix.transpose_one, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv L hL
    exact Matrix.inv_eq_right_inv hmul
  have hMinv : (generalizedDampedMetric L F hF lo hi γ)⁻¹ = (L⁻¹)ᵀ * D⁻¹ * L⁻¹ := by
    have hmul : generalizedDampedMetric L F hF lo hi γ * ((L⁻¹)ᵀ * D⁻¹ * L⁻¹) = 1 := by
      change (L * D * Lᵀ) * ((L⁻¹)ᵀ * D⁻¹ * L⁻¹) = 1
      calc
        L * D * Lᵀ * ((L⁻¹)ᵀ * D⁻¹ * L⁻¹)
            = L * D * (Lᵀ * (L⁻¹)ᵀ) * D⁻¹ * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L * (D * D⁻¹) * L⁻¹ := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL, Matrix.transpose_one,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = L * L⁻¹ := by rw [Matrix.mul_nonsing_inv D hD_unit, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv L hL
    exact Matrix.inv_eq_right_inv hmul
  have hBquad : dotProduct x ((baseMetric L)⁻¹ *ᵥ x) = ∑ i : Fin d, (L⁻¹ *ᵥ x) i ^ 2 := by
    rw [hBinv, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_self_eq_sum_sq]
  have hMquad :
      dotProduct x ((generalizedDampedMetric L F hF lo hi γ)⁻¹ *ᵥ x) =
        dotProduct (L⁻¹ *ᵥ x) (D⁻¹ *ᵥ (L⁻¹ *ᵥ x)) := by
    rw [hMinv]
    simpa [Matrix.transpose_transpose] using quadForm_conj_transpose D⁻¹ (L⁻¹)ᵀ x
  rw [hBquad, hMquad]
  exact dampedMatrix_inv_quad_bounds (whitenedFisher L F) (whitenedFisher_isHermitian L F hF)
    γ hlo hlo_hi (L⁻¹ *ᵥ x)

/-- Exact determinant of `generalizedDampedMetric`:
`det M_full = det B * ∏ i, clampEigen lo hi γ (λ_i)`. -/
theorem generalizedDampedMetric_det_eq {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F.IsHermitian) (lo hi γ : ℝ) :
    (generalizedDampedMetric L F hF lo hi γ).det =
      (baseMetric L).det *
        ∏ i : Fin d, clampEigen lo hi γ
          ((whitenedFisher_isHermitian L F hF).eigenvalues i) := by
  unfold generalizedDampedMetric baseMetric
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, dampedMatrix_det_eq]
  ring

/-- Exact log-determinant of `generalizedDampedMetric`:
`log (det M_full) = log (det B) + ∑ i, log (clampEigen lo hi γ (λ_i))`. -/
theorem generalizedDampedMetric_logDet_eq {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.IsHermitian) {lo hi : ℝ} (γ : ℝ)
    (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    Real.log (generalizedDampedMetric L F hF lo hi γ).det =
      Real.log (baseMetric L).det +
        ∑ i : Fin d, Real.log (clampEigen lo hi γ
          ((whitenedFisher_isHermitian L F hF).eigenvalues i)) := by
  have hB_pos : 0 < (baseMetric L).det := (baseMetric_posDef L hL).det_pos
  have hD_pos :
      0 < (dampedMatrix (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) lo hi γ).det :=
    dampedMatrix_det_pos _ _ γ hlo hlo_hi
  rw [generalizedDampedMetric_det_eq, ← dampedMatrix_det_eq,
    Real.log_mul hB_pos.ne' hD_pos.ne', dampedMatrix_logDet_eq _ _ γ hlo hlo_hi]

/-- Log-determinant sandwich relative to the base metric `B = L * Lᵀ`. -/
theorem generalizedDampedMetric_logDet_bounds {d : ℕ} (L F : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) (hF : F.IsHermitian) {lo hi : ℝ} (γ : ℝ)
    (hlo : 0 < lo) (hlo_hi : lo ≤ hi) :
    Real.log (baseMetric L).det + (d : ℝ) * Real.log lo ≤
        Real.log (generalizedDampedMetric L F hF lo hi γ).det ∧
      Real.log (generalizedDampedMetric L F hF lo hi γ).det ≤
        Real.log (baseMetric L).det + (d : ℝ) * Real.log hi := by
  rw [generalizedDampedMetric_logDet_eq L F hL hF γ hlo hlo_hi,
    ← dampedMatrix_logDet_eq (whitenedFisher L F) (whitenedFisher_isHermitian L F hF) γ hlo hlo_hi]
  have hb := dampedMatrix_logDet_bounds (whitenedFisher L F) (whitenedFisher_isHermitian L F hF)
    γ hlo hlo_hi
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Fixed-point consistency: when the Fisher matrix already agrees with the base metric
(`F = B = L * Lᵀ`) and `lo ≤ 1 ≤ hi`, generalized spectral damping returns `B` identically. -/
theorem generalizedDampedMetric_base_fixedPoint {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : IsUnit L.det) {lo hi : ℝ} (γ : ℝ) (hlo : lo ≤ 1) (hhi : 1 ≤ hi) :
    generalizedDampedMetric L (baseMetric L) (baseMetric_posDef L hL).isHermitian lo hi γ =
      baseMetric L := by
  have hW : whitenedFisher L (baseMetric L) = 1 := by
    unfold whitenedFisher baseMetric
    calc
      L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ
          = (L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL, Matrix.transpose_one,
            Matrix.one_mul]
  have hWh : (whitenedFisher L (baseMetric L)).IsHermitian :=
    whitenedFisher_isHermitian L (baseMetric L) (baseMetric_posDef L hL).isHermitian
  have heig : ∀ i : Fin d, hWh.eigenvalues i = 1 := by
    intro i
    let v : Fin d → ℝ := hWh.eigenvectorBasis i
    have hv_ne : v ≠ 0 := fun h0 =>
      hWh.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    have hmul : v = hWh.eigenvalues i • v := by
      calc
        v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = whitenedFisher L (baseMetric L) *ᵥ v := by rw [← hW]
        _ = hWh.eigenvalues i • v := hWh.mulVec_eigenvectorBasis i
    have hex : ∃ k : Fin d, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨k, hk⟩ := hex
    have hk_eq : v k = hWh.eigenvalues i * v k := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hmul k
    have hsub : (1 - hWh.eigenvalues i) * v k = 0 := by linarith
    have h1 : 1 - hWh.eigenvalues i = 0 := (mul_eq_zero.mp hsub).resolve_right hk
    linarith
  have hD : dampedMatrix (whitenedFisher L (baseMetric L)) hWh lo hi γ = 1 := by
    unfold dampedMatrix
    have hdiag : (fun i => clampEigen lo hi γ (hWh.eigenvalues i)) = fun _ => (1 : ℝ) := by
      ext i
      rw [heig i, clampEigen_one hlo hhi]
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, eigenBasis_mul_transpose hWh]
  unfold generalizedDampedMetric
  rw [hD, Matrix.mul_one]
  rfl

/-! ## 3. Capped Warmup Disagreement Guard & Post-Warmup Invariance -/

/-- Real-valued warmup disagreement veto predicate: triggers when either split `R̂` exceeds
`rhatMax` or the cross-chain scale ratio exceeds `ratioMax`. -/
def disagrees (rhat rhatMax scaleRatio ratioMax : ℝ) : Prop :=
  rhat > rhatMax ∨ scaleRatio > ratioMax

/-- Exact equivalence between the computable rational check `disagreesRat` and the real-valued
disagreement predicate `disagrees`. -/
theorem disagreesRat_eq_true_iff (rhat rhatMax scaleRatio ratioMax : ℚ) :
    disagreesRat rhat rhatMax scaleRatio ratioMax = true ↔
      disagrees (rhat : ℝ) (rhatMax : ℝ) (scaleRatio : ℝ) (ratioMax : ℝ) := by
  unfold disagreesRat disagrees
  simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
  norm_cast

/-- Exact equivalence for the Rank #4 Arm 3 warmup disagreement guard specification thresholds
`rhat > 1.03 || scale_ratio > 1.5` (distinct from `origin/main` `adaptive_walnuts.rs`, which
currently combines split `R̂` with ESS). -/
theorem defaultDisagreesRat_eq_true_iff (rhat scaleRatio : ℚ) :
    defaultDisagreesRat rhat scaleRatio = true ↔
      disagrees (rhat : ℝ) (1.03 : ℝ) (scaleRatio : ℝ) (1.5 : ℝ) := by
  unfold defaultDisagreesRat
  rw [disagreesRat_eq_true_iff]
  norm_num

private lemma runExtraWindows_total_eq {H : Type*} (step : ℕ → H → H) (check : H → Bool) :
    ∀ (remaining currentWindow extraDone : ℕ) (hist : H),
      (runExtraWindows step check currentWindow extraDone hist remaining).totalWindows + extraDone =
        currentWindow +
          (runExtraWindows step check currentWindow extraDone hist remaining).extraWindows
  | 0, _, _, _ => by simp [runExtraWindows]
  | remaining + 1, currentWindow, extraDone, hist => by
      simp only [runExtraWindows]
      split_ifs
      · have ih := runExtraWindows_total_eq step check remaining
          (currentWindow + 1) (extraDone + 1) (step currentWindow hist)
        omega
      · rfl

private lemma runExtraWindows_extra_le {H : Type*} (step : ℕ → H → H) (check : H → Bool) :
    ∀ (remaining currentWindow extraDone : ℕ) (hist : H),
      (runExtraWindows step check currentWindow extraDone hist remaining).extraWindows ≤
        extraDone + remaining
  | 0, _, _, _ => by simp [runExtraWindows]
  | remaining + 1, currentWindow, extraDone, hist => by
      simp only [runExtraWindows]
      split_ifs
      · have ih := runExtraWindows_extra_le step check remaining
          (currentWindow + 1) (extraDone + 1) (step currentWindow hist)
        omega
      · exact Nat.le_add_right _ _

private lemma runExtraWindows_stops_clean_or_cap {H : Type*} (step : ℕ → H → H)
    (check : H → Bool) :
    ∀ (remaining currentWindow extraDone : ℕ) (hist : H),
      check (runExtraWindows step check currentWindow extraDone hist remaining).finalHistory =
          false ∨
        (runExtraWindows step check currentWindow extraDone hist remaining).extraWindows =
          extraDone + remaining
  | 0, _, _, _ => Or.inr (by simp [runExtraWindows])
  | remaining + 1, currentWindow, extraDone, hist => by
      simp only [runExtraWindows]
      cases h : check hist
      · exact Or.inl (by simp [h])
      · simp only [ite_true]
        have ih := runExtraWindows_stops_clean_or_cap step check remaining
          (currentWindow + 1) (extraDone + 1) (step currentWindow hist)
        rcases ih with hclean | hcap
        · exact Or.inl hclean
        · exact Or.inr (by omega)

private lemma runExtraWindows_always_true {H : Type*} (step : ℕ → H → H) :
    ∀ (remaining currentWindow extraDone : ℕ) (hist : H),
      (runExtraWindows step (fun _ => true) currentWindow extraDone hist remaining).extraWindows =
        extraDone + remaining
  | 0, _, _, _ => by simp [runExtraWindows]
  | remaining + 1, currentWindow, extraDone, hist => by
      simp only [runExtraWindows, ite_true]
      have ih := runExtraWindows_always_true step remaining
        (currentWindow + 1) (extraDone + 1) (step currentWindow hist)
      omega

/-- Exact decomposition `totalWindows = baseWindows + extraWindows` for `runWarmup`. -/
theorem warmup_total_eq_base_add_extra {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (baseWindows maxExtraWindows : ℕ) (initHist : H) :
    (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).totalWindows =
      baseWindows +
        (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).extraWindows := by
  unfold runWarmup
  have h := runExtraWindows_total_eq step checkDisagrees maxExtraWindows baseWindows 0
    (runBaseWindows step 0 initHist baseWindows)
  omega

/-- Extra adaptation windows executed never exceed `maxExtraWindows`. -/
theorem warmup_extra_le_max {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (baseWindows maxExtraWindows : ℕ) (initHist : H) :
    (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).extraWindows ≤
      maxExtraWindows := by
  unfold runWarmup
  simpa using runExtraWindows_extra_le step checkDisagrees maxExtraWindows baseWindows 0
    (runBaseWindows step 0 initHist baseWindows)

/-- Bounded termination of the capped warmup scheduler: total executed adaptation windows
never exceed `baseWindows + maxExtraWindows` for ANY disagreement oracle (including an
adversarially always-disagreeing oracle). -/
theorem warmup_terminates_bounded {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (baseWindows maxExtraWindows : ℕ) (initHist : H) :
    (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).totalWindows ≤
      baseWindows + maxExtraWindows := by
  rw [warmup_total_eq_base_add_extra]
  exact Nat.add_le_add_left (warmup_extra_le_max step checkDisagrees baseWindows maxExtraWindows
    initHist) baseWindows

/-- Under an adversarially always-disagreeing oracle (`fun _ => true`), `runWarmup` hits
the exact cap `baseWindows + maxExtraWindows` and terminates. -/
theorem warmup_adversarial_hits_cap {H : Type*} (step : ℕ → H → H)
    (baseWindows maxExtraWindows : ℕ) (initHist : H) :
    (runWarmup step (fun _ => true) baseWindows maxExtraWindows initHist).extraWindows =
        maxExtraWindows ∧
      (runWarmup step (fun _ => true) baseWindows maxExtraWindows initHist).totalWindows =
        baseWindows + maxExtraWindows := by
  have hextra :
      (runWarmup step (fun _ => true) baseWindows maxExtraWindows initHist).extraWindows =
        maxExtraWindows := by
    unfold runWarmup
    simpa using runExtraWindows_always_true step maxExtraWindows baseWindows 0
      (runBaseWindows step 0 initHist baseWindows)
  refine ⟨hextra, ?_⟩
  rw [warmup_total_eq_base_add_extra, hextra]

/-- Zero overhead when clean: if the disagreement guard does not fire at the end of
`baseWindows`, then zero extra windows are executed, `totalWindows = baseWindows`, and the
final history equals the post-base history unchanged. -/
theorem warmup_no_overhead_when_clean {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (baseWindows maxExtraWindows : ℕ) (initHist : H)
    (hclean : checkDisagrees (runBaseWindows step 0 initHist baseWindows) = false) :
    (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).extraWindows = 0 ∧
      (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).totalWindows =
        baseWindows ∧
      (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).finalHistory =
        runBaseWindows step 0 initHist baseWindows := by
  cases maxExtraWindows with
  | zero =>
      simp [runWarmup, runExtraWindows]
  | succ k =>
      simp [runWarmup, runExtraWindows, hclean]

/-- Zero overhead bridged directly to the real-valued predicate `¬ disagrees`: if
`checkDisagrees` reflects `disagrees (rhat h) rhatMax (scaleRatio h) ratioMax` and the base
warmup finishes without disagreement, zero extra windows are executed. -/
theorem warmup_no_overhead_when_clean_real {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (rhat scaleRatio : H → ℝ) (rhatMax ratioMax : ℝ)
    (hspec : ∀ h : H,
      checkDisagrees h = true ↔ disagrees (rhat h) rhatMax (scaleRatio h) ratioMax)
    (baseWindows maxExtraWindows : ℕ) (initHist : H)
    (hclean : ¬ disagrees (rhat (runBaseWindows step 0 initHist baseWindows)) rhatMax
      (scaleRatio (runBaseWindows step 0 initHist baseWindows)) ratioMax) :
    (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).extraWindows = 0 ∧
      (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).totalWindows =
        baseWindows := by
  have hfalse : checkDisagrees (runBaseWindows step 0 initHist baseWindows) = false := by
    cases h : checkDisagrees (runBaseWindows step 0 initHist baseWindows)
    · rfl
    · exact (hclean ((hspec _).mp h)).elim
  have hres := warmup_no_overhead_when_clean step checkDisagrees baseWindows maxExtraWindows
    initHist hfalse
  exact ⟨hres.1, hres.2.1⟩

/-- Loop postcondition: on termination, either the final warmup history is clean or the
extra-window cap `maxExtraWindows` was reached. -/
theorem warmup_stops_clean_or_at_cap {H : Type*} (step : ℕ → H → H)
    (checkDisagrees : H → Bool) (baseWindows maxExtraWindows : ℕ) (initHist : H) :
    checkDisagrees (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).finalHistory =
        false ∨
      (runWarmup step checkDisagrees baseWindows maxExtraWindows initHist).extraWindows =
        maxExtraWindows := by
  unfold runWarmup
  simpa using runExtraWindows_stops_clean_or_cap step checkDisagrees maxExtraWindows baseWindows 0
    (runBaseWindows step 0 initHist baseWindows)

/-- Certified `d × d` symmetric positive definite metric matrix. -/
structure SPDMetric (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℝ
  posDef : mat.PosDef

/-- `n`-step composition of a Markov kernel `K : Kernel X X`. -/
def kernelPow {X : Type*} [MeasurableSpace X] (K : ProbabilityTheory.Kernel X X) :
    ℕ → ProbabilityTheory.Kernel X X
  | 0 => ProbabilityTheory.Kernel.id
  | n + 1 => K ∘ₖ kernelPow K n

/-- `n`-step measure evolution `μ ↦ μ.bind K ⋯ .bind K` of a Markov kernel `K`. -/
def sampleChain {X : Type*} [MeasurableSpace X] (K : ProbabilityTheory.Kernel X X) :
    ℕ → Measure X → Measure X
  | 0, μ => μ
  | n + 1, μ => (sampleChain K n μ).bind K

private lemma kernel_id_invariant {X : Type*} [MeasurableSpace X] (π : Measure X) :
    (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel X X).Invariant π := by
  unfold ProbabilityTheory.Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
  simp [ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hs, lintegral_indicator_one hs]

/-- Every `n`-step power of a `π`-invariant Markov kernel preserves `π`. -/
theorem kernelPow_invariant {X : Type*} [MeasurableSpace X]
    (K : ProbabilityTheory.Kernel X X) (π : Measure X) (hK : K.Invariant π) :
    ∀ n : ℕ, (kernelPow K n).Invariant π
  | 0 => kernel_id_invariant π
  | n + 1 => hK.comp (kernelPow_invariant K π hK n)

/-- Post-warmup target stationarity (kernel-power form): for the fixed frozen SPD metric
`M := freezeMetric res.finalHistory` selected at the end of the capped disagreement-guarded
warmup, the `n`-step post-warmup kernel `kernelPow (K M) n` preserves `π` for all `n : ℕ`
under the explicit per-metric invariance hypothesis `hK`. (Proves target stationarity of the
post-warmup chain for each fixed frozen metric; does not prove stationarity of the warmup
endpoint or convergence from arbitrary non-stationary initializations.) -/
theorem frozen_metric_sampling_invariant {X H : Type*} [MeasurableSpace X] {d : ℕ}
    (K : SPDMetric d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ M : SPDMetric d, π.bind (K M) = π)
    (step : ℕ → H → H) (checkDisagrees : H → Bool)
    (baseWindows maxExtraWindows : ℕ) (initHist : H)
    (freezeMetric : H → SPDMetric d) (n : ℕ) :
    let res := runWarmup step checkDisagrees baseWindows maxExtraWindows initHist
    let M := freezeMetric res.finalHistory
    π.bind (kernelPow (K M) n) = π := by
  intro res M
  exact kernelPow_invariant (K M) π (hK M) n

/-- Post-warmup sampling invariance (iterated-bind chain form): starting from `π` and iterating
`μ ↦ μ.bind (K M)` for any `n : ℕ` steps with the frozen post-warmup metric `M` preserves `π`
identically. -/
theorem frozen_metric_sampling_bind_invariant {X H : Type*} [MeasurableSpace X] {d : ℕ}
    (K : SPDMetric d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ M : SPDMetric d, π.bind (K M) = π)
    (step : ℕ → H → H) (checkDisagrees : H → Bool)
    (baseWindows maxExtraWindows : ℕ) (initHist : H)
    (freezeMetric : H → SPDMetric d) :
    let res := runWarmup step checkDisagrees baseWindows maxExtraWindows initHist
    let M := freezeMetric res.finalHistory
    ∀ n : ℕ, sampleChain (K M) n π = π := by
  intro res M n
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sampleChain, ih]
      exact hK M

/-- End-to-end composition: shrinking the empirical Fisher matrix from the final warmup window,
applying clipped generalized-eigenvalue spectral damping relative to an invertible base factor `L`,
and freezing the resulting `SPDMetric d` after the capped disagreement-guarded warmup guarantees
bounded warmup, SPD metric preservation, exact relative Rayleigh sandwich, and target
stationarity `π.bind (kernelPow (K M) n) = π` of the post-warmup chain for every `n : ℕ`
under the explicit per-metric invariance hypothesis `hK` (not stationarity of the warmup
endpoint or convergence from arbitrary non-stationary initializations). -/
theorem end_to_end_fisher_damped_warmup_invariant {X H : Type*} [MeasurableSpace X] {m d : ℕ}
    (K : SPDMetric d → ProbabilityTheory.Kernel X X) (π : Measure X)
    (hK : ∀ M : SPDMetric d, π.bind (K M) = π)
    (step : ℕ → H → H) (checkDisagrees : H → Bool)
    (baseWindows maxExtraWindows : ℕ) (initHist : H)
    (L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (extractGrads : H → Fin m → Fin d → ℝ)
    {α τ lo hi : ℝ} (γ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (hlo : 0 < lo) (hlo_hi : lo ≤ hi) (n : ℕ) :
    let res := runWarmup step checkDisagrees baseWindows maxExtraWindows initHist
    let F := shrunkFisher α τ (empiricalFisher (extractGrads res.finalHistory))
    let hF : F.IsHermitian := (shrunkEmpiricalFisher_posDef _ hα0 hα1 hτ).isHermitian
    let M_mat := generalizedDampedMetric L F hF lo hi γ
    let M : SPDMetric d := ⟨M_mat, generalizedDampedMetric_posDef L F hL hF γ hlo hlo_hi⟩
    res.totalWindows ≤ baseWindows + maxExtraWindows ∧
      M.mat.PosDef ∧
      (∀ x : Fin d → ℝ,
        lo * dotProduct x (baseMetric L *ᵥ x) ≤ dotProduct x (M.mat *ᵥ x) ∧
          dotProduct x (M.mat *ᵥ x) ≤ hi * dotProduct x (baseMetric L *ᵥ x)) ∧
      π.bind (kernelPow (K M) n) = π := by
  intro res F hF M_mat M
  refine ⟨warmup_terminates_bounded step checkDisagrees baseWindows maxExtraWindows initHist,
    M.posDef, fun x => generalizedDampedMetric_quad_sandwich L F hF γ hlo_hi x,
    kernelPow_invariant (K M) π (hK M) n⟩

/-! ## 4. Concrete 2×2 Non-Vacuity Witnesses -/

/-- Concrete `2`-sample gradient set in `ℝ²` producing a rank-1 singular empirical Fisher
matrix `!![2, 0; 0, 0]`. -/
def witnessGrads2 : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![2, 0]
  | ⟨1, _⟩ => ![0, 0]

/-- Concrete non-diagonal invertible lower-triangular Cholesky base factor `L = !![2, 0; 1, 1]`
with `det L = 2`. -/
def witnessBaseL2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 0; 1, 1]

/-- Non-vacuity witness 1: `empiricalFisher witnessGrads2` is positive semidefinite and
genuinely rank-deficient (`det = 0`), confirming shrinkage is genuinely needed for SPD. -/
theorem witness_2x2_empiricalFisher_singular_and_psd :
    (empiricalFisher witnessGrads2).PosSemidef ∧
      (empiricalFisher witnessGrads2).det = 0 := by
  refine ⟨empiricalFisher_posSemidef witnessGrads2, ?_⟩
  rw [Matrix.det_fin_two]
  simp [empiricalFisher, empiricalFisherSum, witnessGrads2, Matrix.vecMulVec, Fin.sum_univ_two]

/-- Non-vacuity witness 2: shrinking `empiricalFisher witnessGrads2` with `α = 1/2, τ = 1`
yields a strictly SPD matrix, and applying generalized-eigenvalue spectral damping with
`L = !![2, 0; 1, 1]`, `lo = 1/4`, `hi = 4`, `γ = 1/2` produces a concrete strictly SPD
`2×2` metric satisfying the exact relative Rayleigh sandwich and log-det bounds. -/
theorem witness_2x2_shrunk_and_generalizedDamped_nonvacuous :
    let F := shrunkFisher (1 / 2 : ℝ) 1 (empiricalFisher witnessGrads2)
    let hF : F.IsHermitian :=
      (shrunkEmpiricalFisher_posDef witnessGrads2 (by norm_num) (by norm_num) (by norm_num)).isHermitian
    let M := generalizedDampedMetric witnessBaseL2 F hF (1 / 4 : ℝ) 4 (1 / 2 : ℝ)
    F.PosDef ∧
      M.PosDef ∧
      (∀ x : Fin 2 → ℝ,
        (1 / 4 : ℝ) * dotProduct x (baseMetric witnessBaseL2 *ᵥ x) ≤ dotProduct x (M *ᵥ x) ∧
          dotProduct x (M *ᵥ x) ≤ 4 * dotProduct x (baseMetric witnessBaseL2 *ᵥ x)) ∧
      Real.log (baseMetric witnessBaseL2).det + (2 : ℝ) * Real.log (1 / 4 : ℝ) ≤
        Real.log M.det ∧
      Real.log M.det ≤ Real.log (baseMetric witnessBaseL2).det + (2 : ℝ) * Real.log 4 := by
  intro F hF M
  have hL : IsUnit witnessBaseL2.det := by
    have hdet : witnessBaseL2.det = 2 := by
      rw [Matrix.det_fin_two]
      norm_num [witnessBaseL2]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hF_pos : F.PosDef :=
    shrunkEmpiricalFisher_posDef witnessGrads2 (by norm_num) (by norm_num) (by norm_num)
  have hM_pos : M.PosDef :=
    generalizedDampedMetric_posDef witnessBaseL2 F hL hF (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hlog :=
    generalizedDampedMetric_logDet_bounds witnessBaseL2 F hL hF (lo := (1 / 4 : ℝ)) (hi := (4 : ℝ))
      (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hlog1 :
      Real.log (baseMetric witnessBaseL2).det + (2 : ℝ) * Real.log (1 / 4 : ℝ) ≤ Real.log M.det := by
    simpa only [Nat.cast_ofNat] using hlog.1
  have hlog2 :
      Real.log M.det ≤ Real.log (baseMetric witnessBaseL2).det + (2 : ℝ) * Real.log 4 := by
    simpa only [Nat.cast_ofNat] using hlog.2
  refine ⟨hF_pos, hM_pos, fun x =>
    generalizedDampedMetric_quad_sandwich witnessBaseL2 F hF (lo := (1 / 4 : ℝ)) (hi := (4 : ℝ))
      (1 / 2 : ℝ) (by norm_num) x, hlog1, hlog2⟩

/-- Non-vacuity witness 3: concrete `defaultDisagreesRat` execution for clean diagnostics
(`rhat = 1.01, scaleRatio = 1.2` → `0` extra windows) and adversarial diagnostics
(`rhat = 1.10, scaleRatio = 2.0` → capped at `base + maxExtra`). -/
theorem witness_warmup_clean_and_adversarial :
    let cleanOracle : ℕ → Bool := fun _ => defaultDisagreesRat (101 / 100) (6 / 5)
    let advOracle : ℕ → Bool := fun _ => defaultDisagreesRat (11 / 10) 2
    (runWarmup (fun w _ => w + 1) cleanOracle 3 2 0).extraWindows = 0 ∧
      (runWarmup (fun w _ => w + 1) cleanOracle 3 2 0).totalWindows = 3 ∧
      (runWarmup (fun w _ => w + 1) advOracle 3 2 0).extraWindows = 2 ∧
      (runWarmup (fun w _ => w + 1) advOracle 3 2 0).totalWindows = 5 := by
  have hclean : defaultDisagreesRat (101 / 100) (6 / 5) = false := by
    norm_num [defaultDisagreesRat, disagreesRat]
  have hadv : defaultDisagreesRat (11 / 10) 2 = true := by
    norm_num [defaultDisagreesRat, disagreesRat]
  simp [runWarmup, runBaseWindows, runExtraWindows, hclean, hadv]

end Cascade.Metrics.FisherDamping

end

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 M2 — Layer-1 Multi-Parent Funnel Non-Centering & Entropy-Adjusted Basin Escape

Formalizes the mathematical invariants for Layer-1 black-box multi-parent funnel
non-centering and entropy-adjusted basin escape:

1. **Multi-parent bounded-log-scale triangular funnel diffeomorphism**:
   - `TriangularFunnel d`: strictly lower-triangular affine-scale map on `Fin d → ℝ` with
     `θ_i = μ_i + locShift_i(prev) + exp(logScale_i(prev)) * z_i` and `|logScale_i| ≤ B`.
   - `forward_eq`, `inverse_forward`, and `forward_inverse`: exact global bijectivity on all
     of `Fin d → ℝ`.
   - `forward_strict_lower_triangular` and `forward_diag_deriv`: exact lower-triangular
     coordinate structure and coordinatewise diagonal partial derivative
     `exp(logScale_i(forward z))`.
   - `logDetJ_eq_sum_log_diag`, `scale_bounds`, and `abs_logDetJ_le`: exact algebraic
     log-product of diagonal entries `∑_i φ_i(forward z)` and overflow-proof bound
     `|logDetJ(z)| ≤ d * B`. (Does not formalize a measure-theoretic change-of-variables
     theorem for the pushforward measure on `ℝ^d`.)

2. **Noise-canceling local log-scale and Newton location recovery**:
   - `local_log_scale_cancel`: `(1/4) * (log((θ - μ)²) - log(g²)) = log s` (and
     `local_log_scale_cancel_abs`: `(1/2) * (log |θ - μ| - log |g|) = log s`) with exact
     cancellation of the noise factor `ξ ≠ 0` (exact algebraic identity for a local isotropic
     Gaussian score `g = -ξ / s`).
   - `local_newton_location_recovery`: `θ + s² * g = μ` identically.

3. **Entropy-adjusted basin ELBO scale invariance (exact isotropic Gaussian algebra)**:
   - `entropyAdjustedElbo_eq_log_Z`: exact algebraic cancellation of `σ` and Gaussian entropy
     constants given the exact isotropic Gaussian expected log-density `expectedLogDensity Z σ d`.
     (Runtime basin-ELBO probes are finite-sample / approximate Gaussian estimates, not exact
     closed-form expectations.)
   - `equal_mass_basins_elbo_eq` and `equal_mass_basins_raw_gap`: equal-mass isotropic Gaussian
     basins of different widths have equal ELBO even though their raw expected log-density differs
     by `d * log(σ₂ / σ₁)`.
   - `higher_mass_basin_elbo_gap`: `elbo₁ - elbo₂ = log(Z₁ / Z₂) > 0` whenever `0 < Z₂ < Z₁`.

4. **Warmup-only basin selection (conditional invariance) vs post-selection bias**:
   - `warmup_basin_preserves_pi` and `iter_preserves_mass`: conditional invariance of any
     `π`-invariant kernel when initialized at `π`, and total mass conservation from any warmup
     distribution `μ₀`. (Does not prove ergodicity, convergence from arbitrary warmup states, or
     that the runtime warmup basin selector yields a `π`-invariant kernel.)
   - `post_selection_unbiased_of_prob_one`, `post_selection_unbiased_of_const`,
     `post_selection_bias_decomp`, and `post_selection_strict_bias_witness`: exact bias
     decomposition and concrete `Fin 2` witness proving post-selection reweighting by `1_A`
     strictly shifts expectations when `P(A) < 1`.
-/

noncomputable section

namespace Cascade.Transforms.MultiParentFunnelAndBasinV06

open scoped BigOperators

/-! ## 1. Multi-Parent Bounded-Log-Scale Triangular Funnel Diffeomorphism -/

/-- A strictly lower-triangular affine-scale funnel diffeomorphism on `Fin d → ℝ`
with uniformly bounded log-scales `|logScale i x| ≤ B`. -/
structure TriangularFunnel (d : ℕ) where
  mu : Fin d → ℝ
  locShift : (i : Fin d) → (Fin d → ℝ) → ℝ
  logScale : (i : Fin d) → (Fin d → ℝ) → ℝ
  B : ℝ
  B_nonneg : 0 ≤ B
  locShift_strict : ∀ (i : Fin d) (x y : Fin d → ℝ),
    (∀ j : Fin d, j < i → x j = y j) → locShift i x = locShift i y
  logScale_strict : ∀ (i : Fin d) (x y : Fin d → ℝ),
    (∀ j : Fin d, j < i → x j = y j) → logScale i x = logScale i y
  logScale_bound : ∀ (i : Fin d) (x : Fin d → ℝ), |logScale i x| ≤ B

section TriangularFunnelOps

variable {d : ℕ}

/-- Forward triangular map `z ↦ θ` computed recursively in coordinate order. -/
def forward (F : TriangularFunnel d) (z : Fin d → ℝ) (i : Fin d) : ℝ :=
  let prev : Fin d → ℝ := fun j => if j.val < i.val then forward F z j else 0
  F.mu i + F.locShift i prev + Real.exp (F.logScale i prev) * z i
termination_by i.val

/-- Closed-form inverse triangular map `θ ↦ z`. -/
def inverse (F : TriangularFunnel d) (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.exp (-F.logScale i θ) * (θ i - F.mu i - F.locShift i θ)

/-- Exact Jacobian log-determinant `∑ i, φ i (forward F z)`. -/
def logDetJ (F : TriangularFunnel d) (z : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, F.logScale i (forward F z)

/-- Unfolded coordinate equation for `forward F z`. -/
theorem forward_eq (F : TriangularFunnel d) (z : Fin d → ℝ) (i : Fin d) :
    forward F z i =
      F.mu i + F.locShift i (forward F z) + Real.exp (F.logScale i (forward F z)) * z i := by
  rw [forward]
  dsimp only
  have hprev : ∀ j : Fin d, j < i →
      (if j.val < i.val then forward F z j else 0) = forward F z j := by
    intro j hj
    exact ite_eq_left hj
  rw [F.locShift_strict i _ (forward F z) hprev, F.logScale_strict i _ (forward F z) hprev]

/-- Exact left-inverse identity: `inverse F (forward F z) = z` for all `z : Fin d → ℝ`. -/
theorem inverse_forward (F : TriangularFunnel d) (z : Fin d → ℝ) :
    inverse F (forward F z) = z := by
  funext i
  unfold inverse
  rw [forward_eq F z i]
  have hcancel :
      F.mu i + F.locShift i (forward F z) + Real.exp (F.logScale i (forward F z)) * z i -
          F.mu i - F.locShift i (forward F z) =
        Real.exp (F.logScale i (forward F z)) * z i := by ring
  rw [hcancel, ← mul_assoc, ← Real.exp_add]
  simp

/-- Exact right-inverse identity: `forward F (inverse F θ) = θ` for all `θ : Fin d → ℝ`. -/
theorem forward_inverse (F : TriangularFunnel d) (θ : Fin d → ℝ) :
    forward F (inverse F θ) = θ := by
  funext i
  suffices h : ∀ k : ℕ, ∀ (j : Fin d), j.val = k → forward F (inverse F θ) j = θ j from
    h i.val i rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro j hj
      have hprev : ∀ l : Fin d, l < j → forward F (inverse F θ) l = θ l := by
        intro l hl
        exact ih l.val (hj ▸ hl) l rfl
      rw [forward_eq F (inverse F θ) j]
      rw [F.locShift_strict j (forward F (inverse F θ)) θ hprev]
      rw [F.logScale_strict j (forward F (inverse F θ)) θ hprev]
      unfold inverse
      rw [← mul_assoc, ← Real.exp_add]
      simp

/-- Strict lower-triangularity: perturbing coordinate `k` leaves all coordinates `j < k` unchanged. -/
theorem forward_strict_lower_triangular (F : TriangularFunnel d) (z : Fin d → ℝ)
    (k : Fin d) (t : ℝ) {j : Fin d} (hj : j < k) :
    forward F (Function.update z k t) j = forward F z j := by
  suffices h : ∀ r : ℕ, ∀ (l : Fin d), l.val = r → l < k →
      forward F (Function.update z k t) l = forward F z l from
    h j.val j rfl hj
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro l hl hlk
      have hprev : ∀ q : Fin d, q < l →
          forward F (Function.update z k t) q = forward F z q := by
        intro q hq
        exact ih q.val (hl ▸ hq) q rfl (lt_trans hq hlk)
      rw [forward_eq F (Function.update z k t) l, forward_eq F z l]
      rw [F.locShift_strict l _ _ hprev, F.logScale_strict l _ _ hprev]
      have hne : l ≠ k := ne_of_lt hlk
      simp [hne]

/-- Exact diagonal partial derivative of the triangular map at coordinate `k`. -/
theorem forward_diag_deriv (F : TriangularFunnel d) (z : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun t => forward F (Function.update z k t) k)
      (Real.exp (F.logScale k (forward F z))) (z k) := by
  have heq : (fun t => forward F (Function.update z k t) k) =
      (fun t => F.mu k + F.locShift k (forward F z) +
        Real.exp (F.logScale k (forward F z)) * t) := by
    funext t
    rw [forward_eq F (Function.update z k t) k]
    have hprev : ∀ j : Fin d, j < k →
        forward F (Function.update z k t) j = forward F z j :=
      fun j hj => forward_strict_lower_triangular F z k t hj
    rw [F.locShift_strict k _ _ hprev, F.logScale_strict k _ _ hprev]
    simp
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ => Real.exp (F.logScale k (forward F z)) * t)
      (Real.exp (F.logScale k (forward F z)) * 1) (z k) :=
    (hasDerivAt_id (z k)).const_mul (Real.exp (F.logScale k (forward F z)))
  simpa using hlin.const_add (F.mu k + F.locShift k (forward F z))

/-- The log of the product of diagonal Jacobian entries equals `logDetJ F z`. -/
theorem logDetJ_eq_sum_log_diag (F : TriangularFunnel d) (z : Fin d → ℝ) :
    Real.log (∏ i : Fin d, Real.exp (F.logScale i (forward F z))) = logDetJ F z := by
  rw [← Real.exp_sum, Real.log_exp]
  rfl

/-- Uniform overflow-proof bounds on every local scale factor `exp(logScale i x)`. -/
theorem scale_bounds (F : TriangularFunnel d) (i : Fin d) (x : Fin d → ℝ) :
    Real.exp (-F.B) ≤ Real.exp (F.logScale i x) ∧
      Real.exp (F.logScale i x) ≤ Real.exp F.B := by
  have hbd := abs_le.mp (F.logScale_bound i x)
  exact ⟨Real.exp_le_exp.mpr hbd.1, Real.exp_le_exp.mpr hbd.2⟩

/-- Uniform overflow-proof bound on the total Jacobian log-determinant: `|logDetJ F z| ≤ d * B`. -/
theorem abs_logDetJ_le (F : TriangularFunnel d) (z : Fin d → ℝ) :
    |logDetJ F z| ≤ (d : ℝ) * F.B := by
  unfold logDetJ
  calc
    |∑ i : Fin d, F.logScale i (forward F z)|
        ≤ ∑ i : Fin d, |F.logScale i (forward F z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, F.B := Finset.sum_le_sum fun i _ => F.logScale_bound i (forward F z)
    _ = (d : ℝ) * F.B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TriangularFunnelOps

/-! ## 2. Noise-Canceling Local Log-Scale & Single-Step Newton Location Recovery -/

/-- Exact noise cancellation for a local Gaussian child `θ - μ = s * ξ` with score `g = -ξ / s`:
`(1 / 4) * (log ((θ - μ)²) - log (g²)) = log s`.
(Because `(θ - μ)² / g² = s⁴`, the coefficient on log-squares is `1 / 4`, not `1 / 2`.) -/
theorem local_log_scale_cancel {θ μ s ξ : ℝ}
    (hs : 0 < s) (hξ : ξ ≠ 0) (hθ : θ - μ = s * ξ) :
    (1 / 4) * (Real.log ((θ - μ) ^ 2) - Real.log ((-ξ / s) ^ 2)) = Real.log s := by
  have hs_ne : s ≠ 0 := hs.ne'
  have h1 : (θ - μ) ^ 2 = s ^ 2 * ξ ^ 2 := by rw [hθ]; ring
  have h2 : (-ξ / s) ^ 2 = ξ ^ 2 / s ^ 2 := by ring
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  rw [h1, h2]
  rw [Real.log_mul hs2_pos.ne' hξ2_pos.ne']
  rw [Real.log_div hξ2_pos.ne' hs2_pos.ne']
  rw [Real.log_pow]
  norm_num
  ring

/-- Equivalent absolute-value form of noise-canceling local log-scale recovery:
`(1 / 2) * (log |θ - μ| - log |-ξ / s|) = log s`. -/
theorem local_log_scale_cancel_abs {θ μ s ξ : ℝ}
    (hs : 0 < s) (hξ : ξ ≠ 0) (hθ : θ - μ = s * ξ) :
    (1 / 2) * (Real.log |θ - μ| - Real.log |-ξ / s|) = Real.log s := by
  have hs_ne : s ≠ 0 := hs.ne'
  have h1 : |θ - μ| = s * |ξ| := by rw [hθ, abs_mul, abs_of_pos hs]
  have h2 : |-ξ / s| = |ξ| / s := by rw [abs_div, abs_neg, abs_of_pos hs]
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  rw [h1, h2, Real.log_mul hs_ne hξ_pos.ne', Real.log_div hξ_pos.ne' hs_ne]
  ring

/-- Single-step Newton location recovery: `θ + s² * (-ξ / s) = μ` identically. -/
theorem local_newton_location_recovery {θ μ s ξ : ℝ}
    (hs : 0 < s) (hθ : θ - μ = s * ξ) :
    θ + s ^ 2 * (-ξ / s) = μ := by
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]
  linarith

/-! ## 3. Entropy-Adjusted Basin ELBO Scale Invariance -/

/-- Expected log-unnormalized-density of a `d`-dimensional isotropic Gaussian basin with
total mass `Z` and width `σ`. -/
def expectedLogDensity (Z σ d : ℝ) : ℝ :=
  Real.log Z - (d / 2) * Real.log (2 * Real.pi) - d * Real.log σ - d / 2

/-- Entropy-adjusted ELBO for a `d`-dimensional isotropic Gaussian basin of width `σ`. -/
def entropyAdjustedElbo (E_lp σ d : ℝ) : ℝ :=
  E_lp + d * Real.log σ + (d / 2) * (Real.log (2 * Real.pi) + 1)

/-- The entropy-adjusted ELBO recovers `log Z` independently of basin width `σ`.
This is an exact algebraic identity for an isotropic `d`-dimensional Gaussian basin given
its exact expected log-density `expectedLogDensity Z σ d`; runtime probes approximate it. -/
theorem entropyAdjustedElbo_eq_log_Z (Z σ d : ℝ) :
    entropyAdjustedElbo (expectedLogDensity Z σ d) σ d = Real.log Z := by
  unfold entropyAdjustedElbo expectedLogDensity
  ring

/-- Two equal-mass basins (`Z₁ = Z₂`) with arbitrary widths have identical ELBO. -/
theorem equal_mass_basins_elbo_eq (Z σ₁ σ₂ d : ℝ) :
    entropyAdjustedElbo (expectedLogDensity Z σ₁ d) σ₁ d =
      entropyAdjustedElbo (expectedLogDensity Z σ₂ d) σ₂ d := by
  rw [entropyAdjustedElbo_eq_log_Z, entropyAdjustedElbo_eq_log_Z]

/-- Raw expected log-density gap between equal-mass basins of widths `σ₁` and `σ₂` is
`d * log (σ₂ / σ₁)`. -/
theorem equal_mass_basins_raw_gap (Z σ₁ σ₂ d : ℝ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    expectedLogDensity Z σ₁ d - expectedLogDensity Z σ₂ d = d * Real.log (σ₂ / σ₁) := by
  unfold expectedLogDensity
  rw [Real.log_div hσ₂.ne' hσ₁.ne']
  ring

/-- Higher-mass basins strictly beat lower-mass basins under entropy-adjusted ELBO:
`elbo₁ - elbo₂ = log (Z₁ / Z₂) > 0` for `0 < Z₂ < Z₁`, independent of `σ₁` and `σ₂`. -/
theorem higher_mass_basin_elbo_gap {Z₁ Z₂ σ₁ σ₂ d : ℝ}
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hlt : Z₂ < Z₁) :
    entropyAdjustedElbo (expectedLogDensity Z₁ σ₁ d) σ₁ d -
        entropyAdjustedElbo (expectedLogDensity Z₂ σ₂ d) σ₂ d = Real.log (Z₁ / Z₂) ∧
      0 < Real.log (Z₁ / Z₂) := by
  rw [entropyAdjustedElbo_eq_log_Z, entropyAdjustedElbo_eq_log_Z]
  refine ⟨(Real.log_div hZ₁.ne' hZ₂.ne').symm, ?_⟩
  exact Real.log_pos ((one_lt_div hZ₂).mpr hlt)

/-! ### Arbitrary-SPD Gaussian Laplace Identity vs. General Non-Lower-Bound Counterexample -/

/-- Log-density of an unnormalized `d`-dimensional Gaussian with normalizing constant `Z`
(`logZ = log Z`) and covariance matrix `S` evaluated at its mode `μ`:
`ℓ(μ) = log Z - (d / 2) * log(2π) - (1 / 2) * log det S`. -/
def gaussianModeLogDensity {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  logZ - ((d : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S.det

/-- Log Laplace approximation given mode log-density `ellMu` and negative Hessian (precision)
matrix `H` at the mode: `ℓ(μ) + (d / 2) * log(2π) - (1 / 2) * log det H`.
This equals `log Z` identically for an exact Gaussian with `H = S⁻¹`, but for a general
non-Gaussian density it is an approximation and need NOT be a lower bound on `log Z`
(unlike a variational ELBO `E_q[ℓ] + H(q)`). -/
def laplaceLogEvidence {d : ℕ} (ellMu : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ellMu + ((d : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det

/-- Exact arbitrary-SPD Gaussian Laplace identity: for any `S : Matrix (Fin d) (Fin d) ℝ` with
`0 < S.det` and precision `H = S⁻¹`,
`ℓ(μ) + (d / 2) * log(2π) - (1 / 2) * log det(S⁻¹) = log Z`. -/
theorem gaussian_laplace_eq_log_Z {d : ℕ}
    (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (hdet : 0 < S.det) :
    laplaceLogEvidence (gaussianModeLogDensity logZ S) S⁻¹ = logZ := by
  unfold laplaceLogEvidence gaussianModeLogDensity
  have hinv : S⁻¹.det = S.det⁻¹ := by
    have _ : S.det ≠ 0 := hdet.ne'
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hinv, Real.log_inv]
  ring

/-- Equivalent form parameterized by any pair `(S, H)` with `H * S = 1` and `0 < S.det`:
`det H = (det S)⁻¹` and `laplaceLogEvidence (gaussianModeLogDensity logZ S) H = logZ`. -/
theorem gaussian_laplace_eq_log_Z_of_mul_eq_one {d : ℕ}
    (logZ : ℝ) (S H : Matrix (Fin d) (Fin d) ℝ)
    (hdet : 0 < S.det) (hmul : H * S = 1) :
    laplaceLogEvidence (gaussianModeLogDensity logZ S) H = logZ := by
  have hH_eq : H = S⁻¹ := by
    have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet.ne'
    calc
      H = H * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hunit, Matrix.mul_one]
      _ = (H * S) * S⁻¹ := by rw [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [hmul, Matrix.one_mul]
  rw [hH_eq]
  exact gaussian_laplace_eq_log_Z logZ S hdet

/-- Isotropic specialization linking `gaussian_laplace_eq_log_Z` to `entropyAdjustedElbo`:
for `S = σ² • 1` with `0 < σ`, `gaussianModeLogDensity (Real.log Z) S` equals
`expectedLogDensity Z σ d + d / 2` (since the expected log-density subtracts the average
quadratic term `d / 2`), and its precision inverse is `(σ ^ 2)⁻¹ • 1`. -/
theorem gaussianModeLogDensity_isotropic {d : ℕ} (Z σ : ℝ) (hσ : 0 < σ) :
    gaussianModeLogDensity (Real.log Z) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      expectedLogDensity Z σ d + (d : ℝ) / 2 := by
  unfold gaussianModeLogDensity expectedLogDensity
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpow : (σ ^ 2) ^ d = σ ^ (2 * d) := by rw [← pow_mul]
  have _ : 0 < σ := hσ
  rw [hpow, Real.log_pow]
  push_cast
  ring

/-- Concrete counterexample showing the general Laplace approximation is NOT always a lower
bound on `log Z` (Astra review §1.2): for `ℓ(x) = -x²/2 - x⁴` on `ℝ`, `x̂ = 0` is the unique
strict global maximum with `ℓ(0) = 0`, `ℓ'(0) = 0`, `ℓ''(0) = -1` (precision `H = 1`),
yet `Z = ∫ x, exp(ℓ(x)) < √(2π)` and therefore
`log Z < (1 / 2) * log(2π) = laplaceLogEvidence (ℓ 0) 1`. -/
theorem laplace_not_lower_bound_counterexample :
    let ℓ : ℝ → ℝ := fun x => -(x ^ 2) / 2 - x ^ 4
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : ℝ := ∫ x : ℝ, Real.exp (ℓ x)
    ℓ 0 = 0 ∧
      HasDerivAt ℓ 0 0 ∧
      HasDerivAt (deriv ℓ) (-1) 0 ∧
      (∀ x : ℝ, x ≠ 0 → ℓ x < ℓ 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => Real.exp (ℓ x)) ∧
      0 < Z ∧
      Z < Real.sqrt (2 * Real.pi) ∧
      laplaceLogEvidence (ℓ 0) H = (1 / 2 : ℝ) * Real.log (2 * Real.pi) ∧
      Real.log Z < laplaceLogEvidence (ℓ 0) H := by
  dsimp only
  have hℓ0 : -((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4 = 0 := by norm_num
  have hderiv_eq : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) (-x - 4 * x ^ 3) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-(2 * x ^ 1) / 2) x :=
      ((hasDerivAt_pow 2 x).neg).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := hasDerivAt_pow 4 x
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hd0 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) 0 0 := by
    simpa using hderiv_eq 0
  have hd_fun : deriv (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) = fun x => -x - 4 * x ^ 3 :=
    funext fun x => (hderiv_eq x).deriv
  have hd2_0 : HasDerivAt (deriv (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4)) (-1) 0 := by
    rw [hd_fun]
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id 0).neg
    have h2 : HasDerivAt (fun x : ℝ => 4 * x ^ 3) (4 * (3 * (0 : ℝ) ^ 2)) 0 :=
      (hasDerivAt_pow 3 0).const_mul 4
    simpa using h1.fun_sub h2
  have hstrict_max : ∀ x : ℝ, x ≠ 0 → -(x ^ 2) / 2 - x ^ 4 < -((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4 := by
    intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hx4 : 0 ≤ x ^ 4 := by positivity
    linarith
  have hgauss_int : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hgauss_val : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have hle_gauss : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    intro x
    apply Real.exp_le_exp.mpr
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  have hcont_f : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
    continuity
  have hcont_g : Continuous (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    continuity
  have hint_f : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
    refine hgauss_int.mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle_gauss x
  have hZ_pos : 0 < ∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hint_f]
    have hsup : Function.support (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) = Set.univ := by
      ext x
      simp [(Real.exp_pos _).ne']
    rw [hsup]
    simp
  have hZ_lt : ∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) < Real.sqrt (2 * Real.pi) := by
    rw [← hgauss_val]
    have hdiff_int : MeasureTheory.Integrable
        (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) :=
      hgauss_int.sub hint_f
    have hdiff_pos :
        0 < ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun x => sub_nonneg.mpr (hle_gauss x)) hdiff_int]
      have hsub_open : IsOpen (Function.support
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4))) :=
        isOpen_ne_fun (hcont_g.sub hcont_f) continuous_const
      have h1_mem : (1 : ℝ) ∈ Function.support
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
        simp only [Function.mem_support, ne_eq, sub_eq_zero]
        apply ne_of_gt
        apply Real.exp_lt_exp.mpr
        norm_num
      exact hsub_open.measure_pos MeasureTheory.volume ⟨1, h1_mem⟩
    rw [MeasureTheory.integral_sub hgauss_int hint_f] at hdiff_pos
    linarith
  have hlap : laplaceLogEvidence (-((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    unfold laplaceLogEvidence
    simp
  have hlog_lt : Real.log (∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4)) <
      laplaceLogEvidence (-((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hlap]
    have hsqrt_eq : (1 / 2 : ℝ) * Real.log (2 * Real.pi) = Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    rw [hsqrt_eq]
    exact Real.log_lt_log hZ_pos hZ_lt
  exact ⟨hℓ0, hd0, hd2_0, hstrict_max, hint_f, hZ_pos, hZ_lt, hlap, hlog_lt⟩

/-! ## 4. Warmup-Only Basin Selection vs Post-Selection Bias -/

section BasinSelection

variable {n : ℕ}

/-- One transition step of a finite-state Markov kernel `K`. -/
def step (K : Fin n → Fin n → ℝ) (μ : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, μ i * K i j

/-- `t`-step production iterate of a finite-state Markov kernel `K`. -/
def iter (K : Fin n → Fin n → ℝ) : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, μ => μ
  | t + 1, μ => step K (iter K t μ)

/-- Finite expectation `∑ i, μ i * f i`. -/
def expect (μ f : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, μ i * f i

/-- Post-selection expectation conditioned on the event `A` via indicator `1_A`. -/
def postSelectExpect (π : Fin n → ℝ) (A : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  (∑ i ∈ A, π i * f i) / (∑ i ∈ A, π i)

/-- Total probability mass is conserved by every row-stochastic production step. -/
theorem iter_preserves_mass (K : Fin n → Fin n → ℝ) (μ₀ : Fin n → ℝ)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, K i j = 1) :
    ∀ t : ℕ, ∑ j : Fin n, iter K t μ₀ j = ∑ i : Fin n, μ₀ i
  | 0 => rfl
  | t + 1 => by
      simp only [iter, step]
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin n, ∑ j : Fin n, iter K t μ₀ i * K i j
            = ∑ i : Fin n, iter K t μ₀ i * ∑ j : Fin n, K i j :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, iter K t μ₀ i := by simp_rw [hrow, mul_one]
        _ = ∑ i : Fin n, μ₀ i := iter_preserves_mass K μ₀ hrow t

/-- Conditional invariance: any `π`-stationary production kernel keeps `π` invariant across
every production step `t` when initialized at `π`. (Does not prove convergence from an
arbitrary non-stationary warmup state.) -/
theorem warmup_basin_preserves_pi (K : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hinv : step K π = π) :
    ∀ t : ℕ, iter K t π = π
  | 0 => rfl
  | t + 1 => by
      simp only [iter]
      rw [warmup_basin_preserves_pi K π hinv t, hinv]

/-- Post-selection reweighting preserves expectations when `P(A) = 1`. -/
theorem post_selection_unbiased_of_prob_one (π : Fin n → ℝ) (A : Finset (Fin n)) (f : Fin n → ℝ)
    (hπ_nn : ∀ i : Fin n, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hA_one : ∑ i ∈ A, π i = 1) :
    postSelectExpect π A f = expect π f := by
  unfold postSelectExpect expect
  rw [hA_one, div_one]
  have hcomp_zero : ∑ i ∈ Aᶜ, π i = 0 := by
    have hsplit := Finset.sum_add_sum_compl A π
    linarith
  have hzero_on_compl : ∀ i ∈ Aᶜ, π i = 0 :=
    fun i hi => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hπ_nn j)).mp hcomp_zero i hi
  have hsplit_f := Finset.sum_add_sum_compl A (fun i => π i * f i)
  have hcomp_f_zero : ∑ i ∈ Aᶜ, π i * f i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hzero_on_compl i hi, zero_mul]
  linarith

/-- Post-selection reweighting preserves expectations of constant functions. -/
theorem post_selection_unbiased_of_const (π : Fin n → ℝ) (A : Finset (Fin n)) (c : ℝ)
    (hπ_sum : ∑ i : Fin n, π i = 1) (hA_pos : 0 < ∑ i ∈ A, π i) :
    postSelectExpect π A (fun _ => c) = expect π (fun _ => c) := by
  unfold postSelectExpect expect
  rw [← Finset.sum_mul, ← Finset.sum_mul, hπ_sum, one_mul]
  field_simp [hA_pos.ne']

/-- Exact post-selection bias decomposition:
`E[f | A] - E[f] = (1 - P(A)) * (E[f | A] - E[f | Aᶜ])`. -/
theorem post_selection_bias_decomp (π : Fin n → ℝ) (A : Finset (Fin n)) (f : Fin n → ℝ)
    (hπ_sum : ∑ i : Fin n, π i = 1)
    (hA_pos : 0 < ∑ i ∈ A, π i) (hAc_pos : 0 < ∑ i ∈ Aᶜ, π i) :
    postSelectExpect π A f - expect π f =
      (1 - ∑ i ∈ A, π i) * (postSelectExpect π A f - postSelectExpect π Aᶜ f) := by
  unfold postSelectExpect expect
  have hp_sum : ∑ i ∈ A, π i + ∑ i ∈ Aᶜ, π i = 1 := by
    rw [Finset.sum_add_sum_compl, hπ_sum]
  have hf_sum : ∑ i ∈ A, π i * f i + ∑ i ∈ Aᶜ, π i * f i = ∑ i : Fin n, π i * f i :=
    Finset.sum_add_sum_compl A (fun i => π i * f i)
  have h1 : 1 - ∑ i ∈ A, π i = ∑ i ∈ Aᶜ, π i := by linarith
  have hsub : ∑ i ∈ A, π i = 1 - ∑ i ∈ Aᶜ, π i := by linarith
  rw [h1, ← hf_sum]
  field_simp [hA_pos.ne', hAc_pos.ne']
  rw [hsub]
  ring

/-- Concrete constructive counterexample on `Fin 2`: post-selection reweighting by an indicator
`1_A` with `P(A) = 3 / 4 < 1` strictly shifts the expectation of `f` from `3 / 4` to `1`. -/
theorem post_selection_strict_bias_witness :
    let π : Fin 2 → ℝ := fun i => if i = 0 then 3 / 4 else 1 / 4
    let A : Finset (Fin 2) := {0}
    let f : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    (∀ i, 0 ≤ π i) ∧
      ∑ i : Fin 2, π i = 1 ∧
      ∑ i ∈ A, π i < 1 ∧
      postSelectExpect π A f = 1 ∧
      expect π f = 3 / 4 ∧
      postSelectExpect π A f ≠ expect π f := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp; norm_num
  · simp [postSelectExpect]
  · simp [expect]
  · simp [postSelectExpect, expect]; norm_num

end BasinSelection

end Cascade.Transforms.MultiParentFunnelAndBasinV06

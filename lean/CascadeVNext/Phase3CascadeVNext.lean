import CascadeVNext.Phase3CascadeVNextSpec
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cascade vNext Phase 3 Wave 3 — Batch G: proofs of the eight frozen targets

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3CascadeVNextSpec`.
Each theorem has exactly the type of its frozen statement.

* **G1 `optimal_bridge_sampling_mse`**: Cauchy–Schwarz for the pair
  `U = √ (α² p₁ p₂ d)`, `V = √ (p₁ p₂ / d)` with `d = s₁ p₁ + s₂ p₂`, obtained from
  `0 ≤ ∫ (tU - V/t)²` at `t² = C / B`. No measurability is assumed on `p₁, p₂, α`: the
  integrand of `∫ (tU - V/t)²` is integrable because it is *pointwise* equal to a linear
  combination of the three integrable functions of the hypotheses.
* **G2 `multilevel_mc_optimal_allocation`**: `S² ≤ (∑ V/N)(∑ NC) ≤ B ∑ V/N` by Cauchy–Schwarz
  on `√ (V/N) · √ (NC) = √ (VC)`; the two identities for `N*` are direct computations.
* **G3 `stein_gaussian_identity_1d`**: integration by parts for `u = g`, `v = exp (-x²/2)`, whose
  boundary term `g b · v b - g a · v a` vanishes.
* **G4 `residual_resampling_variance_le_multinomial`**: the residual sum of squares around its own
  weighted mean is at most the sum around `meanW` (parallel-axis), which is at most
  `∑ (k + r)(f - meanW)² = M ∑ w (f - meanW)²`.
* **G5 `log_concave_superlevel_convex`**: direct from the definition of `ConcaveOn` on `univ`,
  writing `c = a • c + b • c`.
* **G6 `laplace_quadratic_sandwich`**: `ℓ x - ℓ x* = ∫_{x*}^x ℓ'`, `∫_{x*}^x c (t - x*) = c (x - x*)²/2`,
  and the pointwise sandwich of `ℓ'`.
* **G7 `f_divergence_dpi_finite`**: Jensen's inequality (`ConvexOn.map_sum_le`) for each output `j`
  with weights `q i K i j / Q j`, multiplied by `Q j`, then a swap of the two sums.
* **G8 `tempered_ais_jarzynski_unbiased`**: `(γ₀ i / Z₀)(γ₁ i / γ₀ i) = γ₁ i / Z₀`, the invariance
  `∑ i, γ₁ i K₁ i j = γ₁ j`, and summing over `j`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## G1. Meng–Wong optimal bridge sampling function -/

/-- The algebraic core of G1: if `0 ≤ t² A - 2 B + t⁻² C` for `t² = C / B`, then `1 / C ≤ A / B²`. -/
private theorem cvn_bridge_algebra {A B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (h : 0 ≤ (C / B) * A - 2 * B + (C / B) ⁻¹ * C) :
    1 / C ≤ A / B ^ 2 := by
  have hinv : (C / B) ⁻¹ * C = B := by
    field_simp [ne_of_gt hB, ne_of_gt hC]
  rw [hinv] at h
  have h1 : B ≤ (C / B) * A := by linarith
  have h2 : B * B ≤ C * A := by
    have h3 := mul_le_mul_of_nonneg_right h1 hB.le
    calc B * B ≤ (C / B) * A * B := h3
      _ = C * A := by field_simp [ne_of_gt hB]
  rw [le_div_iff₀ (sq_pos_of_pos hB), div_mul_eq_mul_div]
  refine (div_le_iff₀ hC).2 ?_
  nlinarith [h2]

/-- G1's integral core: for every `t > 0`, `0 ≤ ∫ (tU - V/t)² = t² A - 2 B + t⁻² C`, where
`A = ∫ α² p₁ p₂ d`, `B = ∫ α p₁ p₂`, `C = ∫ p₁ p₂ / d`, `U = √ (α² p₁ p₂ d)`, `V = √ (p₁ p₂ / d)`. -/
private theorem cvn_bridge_integral_cs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p₁ p₂ α d : Ω → ℝ) (A B C : ℝ)
    (hd : ∀ x, 0 < d x) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x) (hα : ∀ x, 0 < α x)
    (hA : A = ∫ x, α x ^ 2 * p₁ x * p₂ x * d x ∂μ)
    (hB : B = ∫ x, α x * p₁ x * p₂ x ∂μ)
    (hC : C = ∫ x, p₁ x * p₂ x / d x ∂μ)
    (hI1 : Integrable (fun x => α x * p₁ x * p₂ x) μ)
    (hI2 : Integrable (fun x => α x ^ 2 * p₁ x * p₂ x * d x) μ)
    (hI3 : Integrable (fun x => p₁ x * p₂ x / d x) μ) :
    ∀ t : ℝ, 0 < t → 0 ≤ t ^ 2 * A - 2 * B + (t ^ 2) ⁻¹ * C := by
  have hppos : ∀ x, 0 < p₁ x * p₂ x := fun x => mul_pos (hp₁ x) (hp₂ x)
  have hUnn : ∀ x, 0 ≤ α x ^ 2 * p₁ x * p₂ x * d x :=
    fun x => mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hp₁ x).le) (hp₂ x).le) (hd x).le
  have hVnn : ∀ x, 0 ≤ p₁ x * p₂ x / d x := fun x => div_nonneg (hppos x).le (hd x).le
  intro t ht
  have hsq1 : ∀ x, Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x) ^ 2 = α x ^ 2 * p₁ x * p₂ x * d x :=
    fun x => Real.sq_sqrt (hUnn x)
  have hsq2 : ∀ x, Real.sqrt (p₁ x * p₂ x / d x) ^ 2 = p₁ x * p₂ x / d x :=
    fun x => Real.sq_sqrt (hVnn x)
  have hprod : ∀ x, Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x) * Real.sqrt (p₁ x * p₂ x / d x)
      = α x * p₁ x * p₂ x := by
    intro x
    rw [← Real.sqrt_mul (hUnn x)]
    have hid : α x ^ 2 * p₁ x * p₂ x * d x * (p₁ x * p₂ x / d x)
        = (α x * p₁ x * p₂ x) ^ 2 := by
      field_simp [ne_of_gt (hd x)]
    rw [hid, Real.sqrt_sq (mul_nonneg (mul_nonneg (hα x).le (hp₁ x).le) (hp₂ x).le)]
  have hpt : ∀ x, (t * Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x)
        - Real.sqrt (p₁ x * p₂ x / d x) / t) ^ 2
      = t ^ 2 * (α x ^ 2 * p₁ x * p₂ x * d x) - 2 * (α x * p₁ x * p₂ x)
        + (t ^ 2) ⁻¹ * (p₁ x * p₂ x / d x) := by
    intro x
    have hexp : (t * Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x)
          - Real.sqrt (p₁ x * p₂ x / d x) / t) ^ 2
        = t ^ 2 * Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x) ^ 2
          - 2 * (Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x) * Real.sqrt (p₁ x * p₂ x / d x))
          + (t ^ 2) ⁻¹ * Real.sqrt (p₁ x * p₂ x / d x) ^ 2 := by
      field_simp [ht.ne']
      ring
    rw [hexp, hsq1, hsq2, hprod]
  have i3 : Integrable (fun x => t ^ 2 * (α x ^ 2 * p₁ x * p₂ x * d x)) μ := hI2.const_mul _
  have i4 : Integrable (fun x => 2 * (α x * p₁ x * p₂ x)) μ := hI1.const_mul _
  have i1 : Integrable (fun x => t ^ 2 * (α x ^ 2 * p₁ x * p₂ x * d x)
      - 2 * (α x * p₁ x * p₂ x)) μ := i3.sub i4
  have i2 : Integrable (fun x => (t ^ 2) ⁻¹ * (p₁ x * p₂ x / d x)) μ := hI3.const_mul _
  have hint : Integrable (fun x => (t * Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x)
      - Real.sqrt (p₁ x * p₂ x / d x) / t) ^ 2) μ :=
    (i1.add i2).congr (Filter.Eventually.of_forall fun x => (hpt x).symm)
  have hnonneg : 0 ≤ ∫ x, (t * Real.sqrt (α x ^ 2 * p₁ x * p₂ x * d x)
      - Real.sqrt (p₁ x * p₂ x / d x) / t) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i1 i2, integral_sub i3 i4,
    integral_const_mul, integral_const_mul, integral_const_mul, ← hA, ← hB, ← hC] at hnonneg
  exact hnonneg

theorem optimal_bridge_sampling_mse : CascadeVNext.Phase3CascadeVNextSpec.optimal_bridge_sampling_mse := by
  intro Ω _ μ p₁ p₂ α s₁ s₂ hs₁ hs₂ hp₁ hp₂ hα denom hI1 hI2 hI3 hC hB
  have hd : ∀ x, 0 < denom x :=
    fun x => add_pos (mul_pos hs₁ (hp₁ x)) (mul_pos hs₂ (hp₂ x))
  have htpos : 0 < Real.sqrt ((∫ x, p₁ x * p₂ x / denom x ∂μ) / ∫ x, α x * p₁ x * p₂ x ∂μ) :=
    Real.sqrt_pos.2 (div_pos hC hB)
  have h := cvn_bridge_integral_cs μ p₁ p₂ α denom _ _ _ hd hp₁ hp₂ hα rfl rfl rfl hI1 hI2 hI3 _
    htpos
  rw [Real.sq_sqrt (div_nonneg hC.le hB.le)] at h
  exact cvn_bridge_algebra hB hC h

/-! ## G2. Giles Multilevel Monte Carlo (MLMC) optimal budget allocation -/

private theorem cvn_sqrt_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 / b ^ 2) = a / b := by
  rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha, Real.sqrt_sq hb]

private theorem cvn_sqrt_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg ha hb)]

private theorem cvn_term2 (B S a b : ℝ) (hS : S ≠ 0) (hb : b ≠ 0) :
    (B * (a / b) / S) * b ^ 2 = B / S * (a * b) := by
  field_simp [hS, hb]

private theorem cvn_term3 (B S a b : ℝ) (hB : B ≠ 0) (hS : S ≠ 0) (hb : b ≠ 0) :
    a ^ 2 / (B * (a / b) / S) = S / B * (a * b) := by
  field_simp [hB, hS, hb]

private theorem cvn_mlmc_allocation {L : ℕ} (V C N : Fin L → ℝ) (B S : ℝ)
    (hL : 0 < L) (hB : 0 < B) (hV : ∀ l, 0 < V l) (hC : ∀ l, 0 < C l) (hN : ∀ l, 0 < N l)
    (hS : S = ∑ l, Real.sqrt (V l * C l)) (hBudget : (∑ l, N l * C l) ≤ B) :
    S ^ 2 / B ≤ (∑ l, V l / N l) ∧
    (∑ l, (B * Real.sqrt (V l / C l) / S) * C l) = B ∧
    (∑ l, V l / (B * Real.sqrt (V l / C l) / S)) = S ^ 2 / B := by
  have hSC : ∀ l, 0 < Real.sqrt (V l * C l) := fun l => Real.sqrt_pos.2 (mul_pos (hV l) (hC l))
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun l _ => hSC l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hSne : S ≠ 0 := hSpos.ne'
  have hNC : ∀ l, 0 < N l * C l := fun l => mul_pos (hN l) (hC l)
  -- Cauchy–Schwarz: `S² ≤ (∑ V/N) (∑ N C)`.
  have hfg : ∀ l, Real.sqrt (V l / N l) * Real.sqrt (N l * C l) = Real.sqrt (V l * C l) := by
    intro l
    rw [← Real.sqrt_mul (div_nonneg (hV l).le (hN l).le)]
    congr 1
    field_simp [ne_of_gt (hN l)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun l => Real.sqrt (V l / N l)) (fun l => Real.sqrt (N l * C l))
  rw [Finset.sum_congr rfl (fun l _ => hfg l),
    Finset.sum_congr rfl (fun l _ => Real.sq_sqrt (div_nonneg (hV l).le (hN l).le)),
    Finset.sum_congr rfl (fun l _ => Real.sq_sqrt (mul_nonneg (hN l).le (hC l).le)),
    ← hS] at hcs
  have hpart1 : S ^ 2 / B ≤ ∑ l, V l / N l := by
    rw [div_le_iff₀ hB]
    exact le_trans hcs
      (mul_le_mul_of_nonneg_left hBudget (Finset.sum_nonneg fun l _ => (div_pos (hV l) (hN l)).le))
  have hsq : ∀ l, 0 ≤ Real.sqrt (V l) := fun l => Real.sqrt_nonneg _
  have hterm2 : ∀ l, (B * Real.sqrt (V l / C l) / S) * C l = B / S * Real.sqrt (V l * C l) := by
    intro l
    rw [← Real.sq_sqrt (hV l).le, ← Real.sq_sqrt (hC l).le,
      cvn_sqrt_div_sq (hsq l) (Real.sqrt_nonneg _),
      cvn_sqrt_mul_sq (hsq l) (Real.sqrt_nonneg _)]
    exact cvn_term2 B S (Real.sqrt (V l)) (Real.sqrt (C l)) hSne (Real.sqrt_ne_zero'.mpr (hC l))
  have hterm3 : ∀ l, V l / (B * Real.sqrt (V l / C l) / S) = S / B * Real.sqrt (V l * C l) := by
    intro l
    rw [← Real.sq_sqrt (hV l).le, ← Real.sq_sqrt (hC l).le,
      cvn_sqrt_div_sq (hsq l) (Real.sqrt_nonneg _),
      cvn_sqrt_mul_sq (hsq l) (Real.sqrt_nonneg _)]
    exact cvn_term3 B S (Real.sqrt (V l)) (Real.sqrt (C l)) hB.ne' hSne
      (Real.sqrt_ne_zero'.mpr (hC l))
  refine ⟨hpart1, ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun l _ => hterm2 l), ← Finset.mul_sum, ← hS]
    exact div_mul_cancel₀ B hSne
  · rw [Finset.sum_congr rfl (fun l _ => hterm3 l), ← Finset.mul_sum, ← hS]
    ring

theorem multilevel_mc_optimal_allocation :
    CascadeVNext.Phase3CascadeVNextSpec.multilevel_mc_optimal_allocation := by
  intro L V C N B hL hB hV hC hN hBudget
  exact cvn_mlmc_allocation V C N B _ hL hB hV hC hN rfl hBudget

/-! ## G3. 1D Gaussian Stein identity via integration by parts (compact interval) -/

theorem stein_gaussian_identity_1d :
    CascadeVNext.Phase3CascadeVNextSpec.stein_gaussian_identity_1d := by
  intro a b g g' hab hg hc' hga hgb
  have hsquare : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x :=
    fun x => (hasDerivAt_id' x).fun_pow 2 |>.congr_deriv (by ring)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x :=
    fun x => HasDerivAt.neg (HasDerivAt.div_const (hsquare x) 2) |>.congr_deriv (by ring)
  have hgIcc : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hg x hx
  have hxc : ContinuousOn (fun x : ℝ => -(x ^ 2 / 2)) (Set.uIcc a b) :=
    (continuousOn_id.pow 2).div_const 2 |>.neg
  have hv' : ContinuousOn (fun x => -x * Real.exp (-(x ^ 2 / 2))) (Set.uIcc a b) :=
    continuousOn_id.neg.mul (Real.continuous_exp.comp_continuousOn hxc)
  -- Integration by parts for `u = g`, `v = exp (-x²/2)`.
  have h := intervalIntegral.integral_deriv_mul_eq_sub hgIcc
    (fun x _ => HasDerivAt.congr_deriv (HasDerivAt.exp (h2 x)) (mul_comm _ _))
    (hc'.intervalIntegrable_of_Icc hab) hv'.intervalIntegrable
  calc ∫ x in a..b, (g' x - x * g x) * Real.exp (-(x ^ 2 / 2))
      = ∫ x in a..b, g' x * Real.exp (-(x ^ 2 / 2))
          + g x * (-x * Real.exp (-(x ^ 2 / 2))) :=
        intervalIntegral.integral_congr_Ioo_of_le hab (fun x _ => by ring)
    _ = g b * Real.exp (-(b ^ 2 / 2)) - g a * Real.exp (-(a ^ 2 / 2)) := h
    _ = 0 := by rw [hga, hgb]; ring

/-! ## G4. Residual resampling variance ≤ multinomial resampling variance -/

/-- Core inequality with abstract weights: the weighted residual sum of squares around its own
mean `mR` is at most `M` times the `w`-sum of squares around `c₀`, provided
`M * w i = c i + r i` with `c i ≥ 0`. -/
private theorem cvn_residual_core {n : ℕ} (w f r : Fin n → ℝ) (M R mR c₀ : ℝ)
    (hM : 0 < M) (hR : R = ∑ i, r i) (hRpos : 0 < R)
    (hmR : ∑ i, r i * f i = R * mR)
    (hk : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ M * w i = c + r i) :
    (1 / M ^ 2) * ∑ i, r i * (f i - mR) ^ 2 ≤ (1 / M) * ∑ i, w i * (f i - c₀) ^ 2 := by
  choose c hc hsplit using hk
  have hS1 : ∑ i, r i * (f i - c₀) = R * mR - c₀ * R := by
    rw [← hmR, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvarR : ∑ i, r i * (f i - mR) ^ 2
      = (∑ i, r i * (f i - c₀) ^ 2) - R * (c₀ - mR) ^ 2 := by
    have hdecomp : ∀ i, r i * (f i - mR) ^ 2
        = (r i * (f i - c₀) ^ 2 + 2 * (c₀ - mR) * (r i * (f i - c₀))) + r i * (c₀ - mR) ^ 2 := by
      intro i; ring
    simp only [hdecomp, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hS1, ← Finset.sum_mul, hR]
    ring
  have hstep : ∑ i, (c i + r i) * (f i - c₀) ^ 2 = M * ∑ i, w i * (f i - c₀) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hsplit i]; ring
  have hle1 : (∑ i, r i * (f i - c₀) ^ 2) - R * (c₀ - mR) ^ 2 ≤ ∑ i, r i * (f i - c₀) ^ 2 :=
    sub_le_self _ (mul_nonneg hRpos.le (sq_nonneg _))
  have hle2 : (∑ i, r i * (f i - c₀) ^ 2) ≤ ∑ i, (c i + r i) * (f i - c₀) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (hc i) (sq_nonneg (f i - c₀))]
  have hfin : (1 / M ^ 2) * (M * ∑ i, w i * (f i - c₀) ^ 2)
      = (1 / M) * ∑ i, w i * (f i - c₀) ^ 2 := by
    field_simp [ne_of_gt hM]
  calc (1 / M ^ 2) * ∑ i, r i * (f i - mR) ^ 2
      = (1 / M ^ 2) * ((∑ i, r i * (f i - c₀) ^ 2) - R * (c₀ - mR) ^ 2) := by rw [hvarR]
    _ ≤ (1 / M ^ 2) * (∑ i, r i * (f i - c₀) ^ 2) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ ≤ (1 / M ^ 2) * ∑ i, (c i + r i) * (f i - c₀) ^ 2 :=
      mul_le_mul_of_nonneg_left hle2 (by positivity)
    _ = (1 / M ^ 2) * (M * ∑ i, w i * (f i - c₀) ^ 2) := by rw [← hstep]
    _ = (1 / M) * ∑ i, w i * (f i - c₀) ^ 2 := hfin

/-- G4 with the `let`s expanded. Only `M > 0` and `R > 0` are needed: the bound
`(k i : ℝ) ≤ M * w i` is not used, since `k i ≥ 0` suffices. -/
private theorem cvn_residual_resampling {n : ℕ} (w f : Fin n → ℝ) (M : ℝ) (k : Fin n → ℕ)
    (hM : 0 < M) (hR : 0 < ∑ i, (M * w i - (k i : ℝ))) :
    (1 / M ^ 2) * ∑ i, (M * w i - (k i : ℝ)) *
        (f i - (∑ i, (M * w i - (k i : ℝ)) * f i) / ∑ i, (M * w i - (k i : ℝ))) ^ 2
      ≤ (1 / M) * ∑ i, w i * (f i - ∑ i, w i * f i) ^ 2 := by
  have hmR : ∑ i, (M * w i - (k i : ℝ)) * f i
      = (∑ i, (M * w i - (k i : ℝ))) *
        ((∑ i, (M * w i - (k i : ℝ)) * f i) / ∑ i, (M * w i - (k i : ℝ))) := by
    field_simp [hR.ne']
  exact cvn_residual_core w f (fun i => M * w i - (k i : ℝ)) M _ _ _ hM rfl hR hmR
    (fun i => ⟨(k i : ℝ), Nat.cast_nonneg _, by ring⟩)

theorem residual_resampling_variance_le_multinomial :
    CascadeVNext.Phase3CascadeVNextSpec.residual_resampling_variance_le_multinomial := by
  intro n w f M k hM _hw _hw1 _hk
  dsimp only
  intro hR
  exact cvn_residual_resampling w f M k hM hR

/-! ## G5. Concave log-densities have convex superlevel sets -/

theorem log_concave_superlevel_convex :
    CascadeVNext.Phase3CascadeVNextSpec.log_concave_superlevel_convex := by
  intro ℓ c hℓ x hx y hy a b ha hb hab
  have hx' : c ≤ ℓ x := hx
  have hy' : c ≤ ℓ y := hy
  have hc0 : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
  rw [hc0]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)) ?_
  exact hℓ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-! ## G6. Quadratic sandwich for m-strongly-concave / M-smooth log-densities -/

/-- `∫_{x*}^x c (t - x*) = c (x - x*)² / 2`. -/
private theorem cvn_integral_linear (xStar x c : ℝ) :
    ∫ t in xStar..x, c * (t - xStar) = c * ((x - xStar) ^ 2 / 2) := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun u => (u - xStar) ^ 2 / 2) (t - xStar) t :=
    fun t => HasDerivAt.congr_deriv (HasDerivAt.div_const
      (HasDerivAt.fun_pow (HasDerivAt.sub_const xStar (hasDerivAt_id' t)) 2) 2) (by ring)
  have hIlin : IntervalIntegrable (fun t : ℝ => t - xStar) MeasureTheory.volume xStar x :=
    (continuousOn_id.sub continuousOn_const).intervalIntegrable
  have hint1 : ∫ t in xStar..x, (t - xStar) = (x - xStar) ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq t) hIlin
    simpa using h
  rw [intervalIntegral.integral_const_mul, hint1]

/-- If `c (t - x*) ≤ f t` on `[x*, x]` then `c (x - x*)²/2 ≤ ∫_{x*}^x f`. -/
private theorem cvn_integral_lower {f : ℝ → ℝ} {xStar x c : ℝ} (hxStar : xStar ≤ x)
    (hf : IntervalIntegrable f MeasureTheory.volume xStar x)
    (hcle : ∀ t ∈ Set.Icc xStar x, c * (t - xStar) ≤ f t) :
    c * ((x - xStar) ^ 2 / 2) ≤ ∫ t in xStar..x, f t := by
  have hIc : IntervalIntegrable (fun t => c * (t - xStar)) MeasureTheory.volume xStar x :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable
  have hpos : 0 ≤ ∫ t in xStar..x, (f t - c * (t - xStar)) := by
    refine intervalIntegral.integral_nonneg hxStar ?_
    intro t ht
    exact sub_nonneg.2 (hcle t ht)
  rw [intervalIntegral.integral_sub hf hIc, cvn_integral_linear] at hpos
  linarith

/-- If `f t ≤ c (t - x*)` on `[x*, x]` then `∫_{x*}^x f ≤ c (x - x*)²/2`. -/
private theorem cvn_integral_upper {f : ℝ → ℝ} {xStar x c : ℝ} (hxStar : xStar ≤ x)
    (hf : IntervalIntegrable f MeasureTheory.volume xStar x)
    (hcle : ∀ t ∈ Set.Icc xStar x, f t ≤ c * (t - xStar)) :
    ∫ t in xStar..x, f t ≤ c * ((x - xStar) ^ 2 / 2) := by
  have h' : ∀ t ∈ Set.Icc xStar x, (-c) * (t - xStar) ≤ (-f) t := by
    intro t ht
    rw [neg_mul, Pi.neg_apply, neg_le_neg_iff]
    exact hcle t ht
  have h := cvn_integral_lower (c := -c) hxStar hf.neg h'
  simp only [Pi.neg_apply] at h
  rw [intervalIntegral.integral_neg, neg_mul, neg_le_neg_iff] at h
  exact h

theorem laplace_quadratic_sandwich :
    CascadeVNext.Phase3CascadeVNextSpec.laplace_quadratic_sandwich := by
  intro ℓ ℓ' xStar x m M hD _h0 hbound hxStar hcont
  have hI : IntervalIntegrable ℓ' MeasureTheory.volume xStar x :=
    hcont.intervalIntegrable_of_Icc hxStar
  -- Fundamental theorem of calculus: `∫_{x*}^x ℓ' = ℓ x - ℓ x*`.
  have hftc : ∫ t in xStar..x, ℓ' t = ℓ x - ℓ xStar := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hD t).sub_const (ℓ xStar)) hI
    simpa using h
  have h1 := cvn_integral_lower hxStar hI (fun t ht => (hbound t ht.1).1)
  have h2 := cvn_integral_upper hxStar hI (fun t ht => (hbound t ht.1).2)
  rw [hftc] at h1 h2
  constructor
  · have e : (-M) * ((x - xStar) ^ 2 / 2) = -((M / 2) * (x - xStar) ^ 2) := by ring
    rw [e] at h1
    linarith
  · have e : (-m) * ((x - xStar) ^ 2 / 2) = -((m / 2) * (x - xStar) ^ 2) := by ring
    rw [e] at h2
    linarith

/-! ## G7. General finite-state f-divergence Data Processing Inequality -/

theorem f_divergence_dpi_finite : CascadeVNext.Phase3CascadeVNextSpec.f_divergence_dpi_finite := by
  intro n m f p q K hf hp hq hK0 hK1 hQj _hPj
  -- Jensen for the output `j` with weights `q i K i j / Q j` (where `Q j = ∑ i, q i K i j`),
  -- multiplied by `Q j`.
  have hterm : ∀ j, (∑ i, q i * K i j) * f ((∑ i, p i * K i j) / ∑ i, q i * K i j)
      ≤ ∑ i, q i * K i j * f (p i / q i) := by
    intro j
    have hQne : (∑ i, q i * K i j) ≠ 0 := (hQj j).ne'
    have hw0 : ∀ i ∈ Finset.univ, 0 ≤ q i * K i j / ∑ i, q i * K i j :=
      fun i _ => div_nonneg (mul_nonneg (hq i).le (hK0 i j)) (hQj j).le
    have hw1 : ∑ i ∈ Finset.univ, q i * K i j / ∑ i, q i * K i j = 1 := by
      have hstep : ∀ i ∈ Finset.univ, q i * K i j / ∑ i, q i * K i j
          = (∑ i, q i * K i j) ⁻¹ * (q i * K i j) :=
        fun i _ => div_eq_inv_mul _ _
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, inv_mul_cancel₀ hQne]
    have hmem : ∀ i ∈ Finset.univ, p i / q i ∈ Set.Ioi (0 : ℝ) := fun i _ => div_pos (hp i) (hq i)
    have hj := hf.map_sum_le (t := Finset.univ) (w := fun i => q i * K i j / ∑ i, q i * K i j)
      (p := fun i => p i / q i) hw0 hw1 hmem
    have harg1 : ∑ i ∈ Finset.univ, (q i * K i j / ∑ i, q i * K i j) • (p i / q i)
        = (∑ i, p i * K i j) / ∑ i, q i * K i j := by
      have hstep : ∀ i ∈ Finset.univ, (q i * K i j / ∑ i, q i * K i j) • (p i / q i)
          = (∑ i, q i * K i j) ⁻¹ * (p i * K i j) := by
        intro i _
        rw [smul_eq_mul, div_eq_inv_mul]
        field_simp [ne_of_gt (hq i), hQne]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, inv_mul_eq_div]
    have harg2 : ∑ i ∈ Finset.univ, (q i * K i j / ∑ i, q i * K i j) • f (p i / q i)
        = (∑ i, q i * K i j) ⁻¹ * ∑ i, q i * K i j * f (p i / q i) := by
      have hstep : ∀ i ∈ Finset.univ, (q i * K i j / ∑ i, q i * K i j) • f (p i / q i)
          = (∑ i, q i * K i j) ⁻¹ * (q i * K i j * f (p i / q i)) := by
        intro i _
        rw [smul_eq_mul, div_mul_eq_mul_div, ← div_eq_inv_mul]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    rw [harg1, harg2, inv_mul_eq_div] at hj
    calc (∑ i, q i * K i j) * f ((∑ i, p i * K i j) / ∑ i, q i * K i j)
        ≤ (∑ i, q i * K i j) * ((∑ i, q i * K i j * f (p i / q i)) / ∑ i, q i * K i j) :=
          mul_le_mul_of_nonneg_left hj (hQj j).le
      _ = ∑ i, q i * K i j * f (p i / q i) := by
          rw [mul_comm, div_mul_cancel₀ _ hQne]
  -- Swap the two sums and use that each row of `K` sums to one.
  calc ∑ j, (∑ i, q i * K i j) * f ((∑ i, p i * K i j) / ∑ i, q i * K i j)
      ≤ ∑ j, ∑ i, q i * K i j * f (p i / q i) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ i, q i * f (p i / q i) := by
        have h1 : ∀ i : Fin n, ∑ j, q i * K i j * f (p i / q i)
            = ∑ j, (q i * f (p i / q i)) * K i j :=
          fun i => Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [h1 i, ← Finset.mul_sum, hK1 i, mul_one]

/-! ## G8. Exact finite-state 2-step AIS / Jarzynski unbiasedness -/

theorem tempered_ais_jarzynski_unbiased :
    CascadeVNext.Phase3CascadeVNextSpec.tempered_ais_jarzynski_unbiased := by
  intro n γ₀ γ₁ γ₂ K₁ hγ₀ hγ₁ _hγ₂ _hK₀ _hK₁ hstat
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hZ₀ : 0 < ∑ i, γ₀ i := Finset.sum_pos (fun i _ => hγ₀ i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hZ₀ne : (∑ i, γ₀ i) ≠ 0 := hZ₀.ne'
    have hterm1 : ∀ i j, (γ₀ i / ∑ i, γ₀ i) * K₁ i j * ((γ₁ i / γ₀ i) * (γ₂ j / γ₁ j))
        = ((∑ i, γ₀ i) ⁻¹ * γ₂ j / γ₁ j) * (γ₁ i * K₁ i j) := by
      intro i j
      field_simp [ne_of_gt (hγ₀ i), hZ₀ne, ne_of_gt (hγ₁ i), ne_of_gt (hγ₁ j)]
    have hsumj : ∀ j, ∑ i, (γ₀ i / ∑ i, γ₀ i) * K₁ i j * ((γ₁ i / γ₀ i) * (γ₂ j / γ₁ j))
        = (∑ i, γ₀ i) ⁻¹ * γ₂ j := by
      intro j
      rw [Finset.sum_congr rfl (fun i _ => hterm1 i j), ← Finset.mul_sum, hstat j,
        div_mul_cancel₀ _ (ne_of_gt (hγ₁ j))]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => hsumj j), ← Finset.mul_sum,
      ← div_eq_inv_mul]

namespace Phase3CascadeVNext

/-- Alias of `CascadeVNext.optimal_bridge_sampling_mse` under the module's own namespace. -/
theorem optimal_bridge_sampling_mse : CascadeVNext.Phase3CascadeVNextSpec.optimal_bridge_sampling_mse :=
  CascadeVNext.optimal_bridge_sampling_mse

/-- Alias of `CascadeVNext.multilevel_mc_optimal_allocation` under the module's own namespace. -/
theorem multilevel_mc_optimal_allocation :
    CascadeVNext.Phase3CascadeVNextSpec.multilevel_mc_optimal_allocation :=
  CascadeVNext.multilevel_mc_optimal_allocation

/-- Alias of `CascadeVNext.stein_gaussian_identity_1d` under the module's own namespace. -/
theorem stein_gaussian_identity_1d : CascadeVNext.Phase3CascadeVNextSpec.stein_gaussian_identity_1d :=
  CascadeVNext.stein_gaussian_identity_1d

/-- Alias of `CascadeVNext.residual_resampling_variance_le_multinomial` under the module's own namespace. -/
theorem residual_resampling_variance_le_multinomial :
    CascadeVNext.Phase3CascadeVNextSpec.residual_resampling_variance_le_multinomial :=
  CascadeVNext.residual_resampling_variance_le_multinomial

/-- Alias of `CascadeVNext.log_concave_superlevel_convex` under the module's own namespace. -/
theorem log_concave_superlevel_convex :
    CascadeVNext.Phase3CascadeVNextSpec.log_concave_superlevel_convex :=
  CascadeVNext.log_concave_superlevel_convex

/-- Alias of `CascadeVNext.laplace_quadratic_sandwich` under the module's own namespace. -/
theorem laplace_quadratic_sandwich : CascadeVNext.Phase3CascadeVNextSpec.laplace_quadratic_sandwich :=
  CascadeVNext.laplace_quadratic_sandwich

/-- Alias of `CascadeVNext.f_divergence_dpi_finite` under the module's own namespace. -/
theorem f_divergence_dpi_finite : CascadeVNext.Phase3CascadeVNextSpec.f_divergence_dpi_finite :=
  CascadeVNext.f_divergence_dpi_finite

/-- Alias of `CascadeVNext.tempered_ais_jarzynski_unbiased` under the module's own namespace. -/
theorem tempered_ais_jarzynski_unbiased :
    CascadeVNext.Phase3CascadeVNextSpec.tempered_ais_jarzynski_unbiased :=
  CascadeVNext.tempered_ais_jarzynski_unbiased

end Phase3CascadeVNext

end CascadeVNext

#print axioms CascadeVNext.optimal_bridge_sampling_mse
#print axioms CascadeVNext.multilevel_mc_optimal_allocation
#print axioms CascadeVNext.stein_gaussian_identity_1d
#print axioms CascadeVNext.residual_resampling_variance_le_multinomial
#print axioms CascadeVNext.log_concave_superlevel_convex
#print axioms CascadeVNext.laplace_quadratic_sandwich
#print axioms CascadeVNext.f_divergence_dpi_finite
#print axioms CascadeVNext.tempered_ais_jarzynski_unbiased
#print axioms CascadeVNext.Phase3CascadeVNext.optimal_bridge_sampling_mse
#print axioms CascadeVNext.Phase3CascadeVNext.multilevel_mc_optimal_allocation
#print axioms CascadeVNext.Phase3CascadeVNext.stein_gaussian_identity_1d
#print axioms CascadeVNext.Phase3CascadeVNext.residual_resampling_variance_le_multinomial
#print axioms CascadeVNext.Phase3CascadeVNext.log_concave_superlevel_convex
#print axioms CascadeVNext.Phase3CascadeVNext.laplace_quadratic_sandwich
#print axioms CascadeVNext.Phase3CascadeVNext.f_divergence_dpi_finite
#print axioms CascadeVNext.Phase3CascadeVNext.tempered_ais_jarzynski_unbiased

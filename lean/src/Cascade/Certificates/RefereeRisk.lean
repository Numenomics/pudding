import Cascade.Specs.PilotSpec
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration

/-!
# `apin` Referee v2 — Anti-Gaming Split-Reference Risk & Bias-Variance U-Statistic

Formalizes the algebraic and expectation identities underpinning `apin` Referee v2:

1. **Split-reference cross-estimator unbiasedness** (`split_ref_cross_algebra`,
   `split_ref_cross_unbiased`):
   for independent unbiased reference halves `A, B` (`𝔼[A] = 𝔼[B] = p`) independent of `Q`,
   `𝔼[(Q - A)(Q - B)] = 𝔼[(Q - p)²]` with zero additive reference-MCSE bias, whereas the naive
   single-reference squared error `𝔼[(Q - A)²] = 𝔼[(Q - p)²] + Var(A)` (`single_ref_sq_biased`,
   `single_vs_split_ref_bias_gap`) is strictly positively biased whenever `Var(A) > 0`.
2. **Cross-replicate U-statistic squared-bias isolation** (`cross_replicate_algebra`,
   `cross_replicate_ustat_eq_sq_bias`, `cross_replicate_ustat_of_identDistrib`):
   for independent identically distributed replicate estimators `Q₁, Q₂` independent of `A, B`,
   `𝔼[(Q₁ - A)(Q₂ - B)] = (𝔼[Q₁] - p)²`, isolating systematic squared bias cleanly from
   within-run variance (`mse_eq_bias_sq_add_var`, `within_run_variance_isolation`).
3. **Row-coupling / shared-reference contamination counterexample**
   (`shared_ref_cross_replicate_biased`):
   sharing a single reference `A` across both replicates (`𝔼[(Q₁ - A)(Q₂ - A)]`) contaminates
   the squared-bias estimate with `+ Var(A)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cascade.RefereeRisk

/-! ## Section 1: Pointwise Algebraic Identities -/

/-- Pointwise split-reference cross-estimator decomposition. -/
theorem split_ref_cross_algebra (q a b p : ℝ) :
    (q - a) * (q - b) =
      (q - p) ^ 2 - (q - p) * (a - p) - (q - p) * (b - p) + (a - p) * (b - p) := by
  ring

/-- Pointwise single-reference squared-error decomposition. -/
theorem single_ref_sq_algebra (q a p : ℝ) :
    (q - a) ^ 2 = (q - p) ^ 2 - 2 * (q - p) * (a - p) + (a - p) ^ 2 := by
  ring

/-- Pointwise cross-replicate U-statistic decomposition. -/
theorem cross_replicate_algebra (q₁ q₂ a b p : ℝ) :
    (q₁ - a) * (q₂ - b) =
      (q₁ - p) * (q₂ - p) - (q₁ - p) * (b - p) - (a - p) * (q₂ - p) + (a - p) * (b - p) := by
  ring

/-! ## Section 2: `L²` & Independence Helpers -/

section ExpectationIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma memLp_sub_const {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    MemLp (fun ω => X ω - c) 2 μ := by
  convert hX.sub (memLp_const c : MemLp (fun _ : Ω => c) 2 μ) using 1

omit [IsProbabilityMeasure μ] in
private lemma integrable_sq_of_memLp_two {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Integrable (fun ω => X ω ^ 2) μ := by
  have hmul := hX.integrable_mul hX
  refine hmul.congr ?_
  filter_upwards with ω
  simp [pow_two]

omit [IsProbabilityMeasure μ] in
private lemma indepFun_sub_const {X Y : Ω → ℝ} (hXY : IndepFun X Y μ) (c₁ c₂ : ℝ) :
    IndepFun (fun ω => X ω - c₁) (fun ω => Y ω - c₂) μ :=
  hXY.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)

private lemma integral_sub_const_prob {X : Ω → ℝ} (hX : Integrable X μ) (c : ℝ) :
    ∫ ω, (X ω - c) ∂μ = (∫ ω, X ω ∂μ) - c := by
  rw [integral_sub hX (integrable_const c)]
  simp

omit [IsProbabilityMeasure μ] in
private lemma integral_mul_indep_memLp2 {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : IndepFun X Y μ) :
    ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
  hXY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

/-! ## Section 3: Split-Reference Cross-Estimator vs Single-Reference Bias -/

/-- **Unbiasedness of the split-reference cross-estimator**:
Under independent unbiased reference halves `A, B` (`𝔼[A] = 𝔼[B] = p`) independent of `Q`,
`𝔼[(Q - A)(Q - B)] = 𝔼[(Q - p)²]` (zero additive reference-MCSE bias). -/
theorem split_ref_cross_unbiased {Q A B : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun Q A μ) (hQB : IndepFun Q B μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q ω - A ω) * (Q ω - B ω) ∂μ = ∫ ω, (Q ω - p) ^ 2 ∂μ := by
  have hQp := memLp_sub_const hQ p
  have hAp := memLp_sub_const hA p
  have hBp := memLp_sub_const hB p
  have h1 : Integrable (fun ω => (Q ω - p) ^ 2) μ := integrable_sq_of_memLp_two hQp
  have h2 : Integrable (fun ω => (Q ω - p) * (A ω - p)) μ := hQp.integrable_mul hAp
  have h3 : Integrable (fun ω => (Q ω - p) * (B ω - p)) μ := hQp.integrable_mul hBp
  have h4 : Integrable (fun ω => (A ω - p) * (B ω - p)) μ := hAp.integrable_mul hBp
  have hpw : (fun ω => (Q ω - A ω) * (Q ω - B ω)) =
      fun ω => (Q ω - p) ^ 2 - (Q ω - p) * (A ω - p) -
        (Q ω - p) * (B ω - p) + (A ω - p) * (B ω - p) :=
    funext fun ω => split_ref_cross_algebra (Q ω) (A ω) (B ω) p
  have hAp0 : ∫ ω, (A ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hA.integrable (by norm_num)) p, hEA, sub_self]
  have hBp0 : ∫ ω, (B ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hB.integrable (by norm_num)) p, hEB, sub_self]
  have hQA0 : ∫ ω, (Q ω - p) * (A ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hQp hAp (indepFun_sub_const hQA p p), hAp0, mul_zero]
  have hQB0 : ∫ ω, (Q ω - p) * (B ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hQp hBp (indepFun_sub_const hQB p p), hBp0, mul_zero]
  have hAB0 : ∫ ω, (A ω - p) * (B ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hAp hBp (indepFun_sub_const hAB p p), hAp0, zero_mul]
  have h12 : Integrable (fun ω => (Q ω - p) ^ 2 - (Q ω - p) * (A ω - p)) μ := h1.sub h2
  have h123 : Integrable (fun ω => (Q ω - p) ^ 2 - (Q ω - p) * (A ω - p) - (Q ω - p) * (B ω - p)) μ :=
    h12.sub h3
  rw [hpw, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    hQA0, hQB0, hAB0]
  ring

/-- **Positive MCSE bias of the single-reference squared-error estimator**:
`𝔼[(Q - A)²] = 𝔼[(Q - p)²] + 𝔼[(A - p)²]` (`= 𝔼[(Q - p)²] + Var(A)` since `𝔼[A] = p`). -/
theorem single_ref_sq_biased {Q A : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ)
    (hQA : IndepFun Q A μ) (hEA : ∫ ω, A ω ∂μ = p) :
    ∫ ω, (Q ω - A ω) ^ 2 ∂μ =
      (∫ ω, (Q ω - p) ^ 2 ∂μ) + (∫ ω, (A ω - p) ^ 2 ∂μ) := by
  have hQp := memLp_sub_const hQ p
  have hAp := memLp_sub_const hA p
  have h1 : Integrable (fun ω => (Q ω - p) ^ 2) μ := integrable_sq_of_memLp_two hQp
  have h2 : Integrable (fun ω => 2 * ((Q ω - p) * (A ω - p))) μ :=
    (hQp.integrable_mul hAp).const_mul 2
  have h3 : Integrable (fun ω => (A ω - p) ^ 2) μ := integrable_sq_of_memLp_two hAp
  have hpw : (fun ω => (Q ω - A ω) ^ 2) =
      fun ω => (Q ω - p) ^ 2 - 2 * ((Q ω - p) * (A ω - p)) + (A ω - p) ^ 2 :=
    funext fun ω => by rw [single_ref_sq_algebra (Q ω) (A ω) p]; ring
  have hAp0 : ∫ ω, (A ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hA.integrable (by norm_num)) p, hEA, sub_self]
  have hQA0 : ∫ ω, 2 * ((Q ω - p) * (A ω - p)) ∂μ = 0 := by
    rw [integral_const_mul, integral_mul_indep_memLp2 hQp hAp (indepFun_sub_const hQA p p),
      hAp0, mul_zero, mul_zero]
  have h12 : Integrable (fun ω => (Q ω - p) ^ 2 - 2 * ((Q ω - p) * (A ω - p))) μ := h1.sub h2
  rw [hpw, integral_add h12 h3, integral_sub h1 h2, hQA0, sub_zero]

/-- The single-reference MSE estimator strictly overestimates true MSE whenever `Var(A) > 0`,
and its exact excess over the split-reference cross-estimator equals `Var(A) = 𝔼[(A - p)²]`. -/
theorem single_vs_split_ref_bias_gap {Q A B : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun Q A μ) (hQB : IndepFun Q B μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    (∫ ω, (Q ω - A ω) ^ 2 ∂μ) - (∫ ω, (Q ω - A ω) * (Q ω - B ω) ∂μ) =
        ∫ ω, (A ω - p) ^ 2 ∂μ ∧
      ∫ ω, (Q ω - p) ^ 2 ∂μ ≤ ∫ ω, (Q ω - A ω) ^ 2 ∂μ ∧
      (0 < ∫ ω, (A ω - p) ^ 2 ∂μ → ∫ ω, (Q ω - p) ^ 2 ∂μ < ∫ ω, (Q ω - A ω) ^ 2 ∂μ) := by
  have hsplit := split_ref_cross_unbiased hQ hA hB hQA hQB hAB hEA hEB
  have hsingle := single_ref_sq_biased hQ hA hQA hEA
  have hvar_nn : 0 ≤ ∫ ω, (A ω - p) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  refine ⟨by linarith, by linarith, fun hpos => by linarith⟩

/-! ## Section 4: Cross-Replicate U-Statistic & Bias–Variance Isolation -/

/-- **Cross-replicate U-statistic squared-bias identity**:
For independent replicate estimators `Q₁, Q₂` with common mean `𝔼[Q₁] = 𝔼[Q₂]` independent of
unbiased reference halves `A, B`, `𝔼[(Q₁ - A)(Q₂ - B)] = (𝔼[Q₁] - p)²`. -/
theorem cross_replicate_ustat_eq_sq_bias {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1B : IndepFun Q₁ B μ)
    (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 := by
  have hQ₁p := memLp_sub_const hQ₁ p
  have hQ₂p := memLp_sub_const hQ₂ p
  have hAp := memLp_sub_const hA p
  have hBp := memLp_sub_const hB p
  have h1 : Integrable (fun ω => (Q₁ ω - p) * (Q₂ ω - p)) μ := hQ₁p.integrable_mul hQ₂p
  have h2 : Integrable (fun ω => (Q₁ ω - p) * (B ω - p)) μ := hQ₁p.integrable_mul hBp
  have h3 : Integrable (fun ω => (A ω - p) * (Q₂ ω - p)) μ := hAp.integrable_mul hQ₂p
  have h4 : Integrable (fun ω => (A ω - p) * (B ω - p)) μ := hAp.integrable_mul hBp
  have hpw : (fun ω => (Q₁ ω - A ω) * (Q₂ ω - B ω)) =
      fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (B ω - p) -
        (A ω - p) * (Q₂ ω - p) + (A ω - p) * (B ω - p) :=
    funext fun ω => cross_replicate_algebra (Q₁ ω) (Q₂ ω) (A ω) (B ω) p
  have hAp0 : ∫ ω, (A ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hA.integrable (by norm_num)) p, hEA, sub_self]
  have hBp0 : ∫ ω, (B ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hB.integrable (by norm_num)) p, hEB, sub_self]
  have hQ12_int : ∫ ω, (Q₁ ω - p) * (Q₂ ω - p) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 := by
    rw [integral_mul_indep_memLp2 hQ₁p hQ₂p (indepFun_sub_const hQ12 p p),
      integral_sub_const_prob (hQ₁.integrable (by norm_num)) p,
      integral_sub_const_prob (hQ₂.integrable (by norm_num)) p, ← hEq, sq]
  have hQ1B0 : ∫ ω, (Q₁ ω - p) * (B ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hQ₁p hBp (indepFun_sub_const hQ1B p p), hBp0, mul_zero]
  have hAQ20 : ∫ ω, (A ω - p) * (Q₂ ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hAp hQ₂p (indepFun_sub_const hAQ2 p p), hAp0, zero_mul]
  have hAB0 : ∫ ω, (A ω - p) * (B ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hAp hBp (indepFun_sub_const hAB p p), hAp0, zero_mul]
  have h12 : Integrable (fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (B ω - p)) μ := h1.sub h2
  have h123 : Integrable
      (fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (B ω - p) - (A ω - p) * (Q₂ ω - p)) μ :=
    h12.sub h3
  rw [hpw, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    hQ12_int, hQ1B0, hAQ20, hAB0]
  ring

/-- Identically distributed version of `cross_replicate_ustat_eq_sq_bias` using `IdentDistrib`. -/
theorem cross_replicate_ustat_of_identDistrib {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hId : IdentDistrib Q₁ Q₂ μ μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1B : IndepFun Q₁ B μ)
    (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 :=
  cross_replicate_ustat_eq_sq_bias hQ₁ hQ₂ hA hB hQ12 hQ1B hAQ2 hAB hId.integral_eq hEA hEB

/-- Classic bias–variance decomposition: `𝔼[(Q - p)²] = (𝔼[Q] - p)² + 𝔼[(Q - 𝔼[Q])²]`. -/
theorem mse_eq_bias_sq_add_var {Q : Ω → ℝ} {p : ℝ} (hQ : MemLp Q 2 μ) :
    ∫ ω, (Q ω - p) ^ 2 ∂μ =
      ((∫ ω, Q ω ∂μ) - p) ^ 2 + ∫ ω, (Q ω - ∫ ω', Q ω' ∂μ) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω', Q ω' ∂μ
  have hQm := memLp_sub_const hQ m
  have h1 : Integrable (fun ω => (Q ω - m) ^ 2) μ := integrable_sq_of_memLp_two hQm
  have h2 : Integrable (fun ω => 2 * (m - p) * (Q ω - m)) μ :=
    (hQm.integrable (by norm_num)).const_mul (2 * (m - p))
  have h3 : Integrable (fun _ : Ω => (m - p) ^ 2) μ := integrable_const _
  have hpw : (fun ω => (Q ω - p) ^ 2) =
      fun ω => (Q ω - m) ^ 2 + 2 * (m - p) * (Q ω - m) + (m - p) ^ 2 :=
    funext fun ω => by ring
  have hmean0 : ∫ ω, (Q ω - m) ∂μ = 0 := by
    rw [integral_sub_const_prob (hQ.integrable (by norm_num)) m]
    exact sub_self m
  have h12 : Integrable (fun ω => (Q ω - m) ^ 2 + 2 * (m - p) * (Q ω - m)) μ := h1.add h2
  rw [hpw, integral_add h12 h3, integral_add h1 h2, integral_const_mul, hmean0,
    mul_zero, add_zero]
  simp [add_comm]

/-- **Within-run variance isolation**:
Subtracting the cross-replicate squared-bias U-statistic from the split-reference MSE estimator
yields the exact within-run variance `Var(Q₁) = 𝔼[(Q₁ - 𝔼[Q₁])²]`. -/
theorem within_run_variance_isolation {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQ1A : IndepFun Q₁ A μ) (hQ1B : IndepFun Q₁ B μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    (∫ ω, (Q₁ ω - A ω) * (Q₁ ω - B ω) ∂μ) - (∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ) =
      ∫ ω, (Q₁ ω - ∫ ω', Q₁ ω' ∂μ) ^ 2 ∂μ := by
  rw [split_ref_cross_unbiased hQ₁ hA hB hQ1A hQ1B hAB hEA hEB,
    cross_replicate_ustat_eq_sq_bias hQ₁ hQ₂ hA hB hQ12 hQ1B hAQ2 hAB hEq hEA hEB,
    mse_eq_bias_sq_add_var hQ₁]
  ring

/-- **Row-coupling / shared-reference contamination counterexample**:
Sharing the SAME reference estimate `A` across both replicates `Q₁, Q₂` yields
`𝔼[(Q₁ - A)(Q₂ - A)] = (𝔼[Q₁] - p)² + Var(A)`, confounding systematic bias with reference MCSE. -/
theorem shared_ref_cross_replicate_biased {Q₁ Q₂ A : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1A : IndepFun Q₁ A μ) (hAQ2 : IndepFun A Q₂ μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ) (hEA : ∫ ω, A ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - A ω) ∂μ =
      ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 + ∫ ω, (A ω - p) ^ 2 ∂μ := by
  have hQ₁p := memLp_sub_const hQ₁ p
  have hQ₂p := memLp_sub_const hQ₂ p
  have hAp := memLp_sub_const hA p
  have h1 : Integrable (fun ω => (Q₁ ω - p) * (Q₂ ω - p)) μ := hQ₁p.integrable_mul hQ₂p
  have h2 : Integrable (fun ω => (Q₁ ω - p) * (A ω - p)) μ := hQ₁p.integrable_mul hAp
  have h3 : Integrable (fun ω => (A ω - p) * (Q₂ ω - p)) μ := hAp.integrable_mul hQ₂p
  have h4 : Integrable (fun ω => (A ω - p) ^ 2) μ := integrable_sq_of_memLp_two hAp
  have hpw : (fun ω => (Q₁ ω - A ω) * (Q₂ ω - A ω)) =
      fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (A ω - p) -
        (A ω - p) * (Q₂ ω - p) + (A ω - p) ^ 2 :=
    funext fun ω => by rw [cross_replicate_algebra (Q₁ ω) (Q₂ ω) (A ω) (A ω) p]; ring
  have hAp0 : ∫ ω, (A ω - p) ∂μ = 0 := by
    rw [integral_sub_const_prob (hA.integrable (by norm_num)) p, hEA, sub_self]
  have hQ12_int : ∫ ω, (Q₁ ω - p) * (Q₂ ω - p) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 := by
    rw [integral_mul_indep_memLp2 hQ₁p hQ₂p (indepFun_sub_const hQ12 p p),
      integral_sub_const_prob (hQ₁.integrable (by norm_num)) p,
      integral_sub_const_prob (hQ₂.integrable (by norm_num)) p, ← hEq, sq]
  have hQ1A0 : ∫ ω, (Q₁ ω - p) * (A ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hQ₁p hAp (indepFun_sub_const hQ1A p p), hAp0, mul_zero]
  have hAQ20 : ∫ ω, (A ω - p) * (Q₂ ω - p) ∂μ = 0 := by
    rw [integral_mul_indep_memLp2 hAp hQ₂p (indepFun_sub_const hAQ2 p p), hAp0, zero_mul]
  have h12 : Integrable (fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (A ω - p)) μ := h1.sub h2
  have h123 : Integrable
      (fun ω => (Q₁ ω - p) * (Q₂ ω - p) - (Q₁ ω - p) * (A ω - p) - (A ω - p) * (Q₂ ω - p)) μ :=
    h12.sub h3
  rw [hpw, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    hQ12_int, hQ1A0, hAQ20]
  ring

end ExpectationIdentities

end Cascade.RefereeRisk

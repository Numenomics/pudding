import CascadeVNext.Phase3BayesTheorySpec
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — proofs of the eight frozen Bayesian-statistics targets

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3BayesTheorySpec`.
Each theorem has exactly the type of its frozen statement:

* **C1** `normal_normal_conjugate_update`: completing the square for the Normal–Normal
  posterior precision and mean.
* **C2** `beta_binomial_conjugate_mean`: the Beta–Binomial posterior mean is a convex
  combination of prior mean and MLE, and the posterior variance is bounded by the
  maximal Beta variance.
* **C3** `gamma_poisson_conjugate_update`: the Gamma–Poisson conjugate density identity.
* **C4** `hellinger_tv_sandwich`: `H² = 1 - ∫√(pq)`, `H² ≤ TV`, and `TV² ≤ 2H²`, the last
  by Cauchy–Schwarz (Hölder with exponents `2, 2`).
* **C5** `log_zhat_jensen_bias`: the tangent line at `A = ∫ Ẑ` bounds `log` above, and
  integrating gives `E[log Ẑ] ≤ log E[Ẑ]`.
* **C6** `gaussian_1d_kl_closed_form`: writing `u = (σ₁/σ₂)²`, the KL is
  `½(u - 1 - log u) + (μ₁-μ₂)²/(2σ₂²) ≥ 0`, with equality iff `u = 1` and `μ₁ = μ₂`.
* **C7** `mutual_info_nonneg_finite`: `log x ≤ x - 1` termwise shows the mutual information
  is at least `∑∑ (p - pX pY) = 0`.
* **C8** `bayes_rule_finite_normalization`: finite Bayes' rule.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## C1. Normal–Normal conjugate posterior update -/

theorem normal_normal_conjugate_update :
    CascadeVNext.Phase3BayesTheorySpec.normal_normal_conjugate_update := by
  intro n μ₀ τ₀ τ θ y hτ₀ hτ
  dsimp only
  have hτn : 0 < τ₀ + (n : ℝ) * τ :=
    add_pos_of_pos_of_nonneg hτ₀ (mul_nonneg (Nat.cast_nonneg n) hτ.le)
  refine ⟨hτn, ?_⟩
  have hsum : ∑ i : Fin n, (y i - θ) ^ 2
      = (∑ i, y i ^ 2) - 2 * θ * (∑ i, y i) + (n : ℝ) * θ ^ 2 := by
    have hpt : ∀ i : Fin n, (y i - θ) ^ 2 = (y i ^ 2 - 2 * θ * y i) + θ ^ 2 :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring

/-! ## C2. Beta–Binomial conjugate posterior mean & variance shrinkage -/

theorem beta_binomial_conjugate_mean :
    CascadeVNext.Phase3BayesTheorySpec.beta_binomial_conjugate_mean := by
  intro α β n k hα hβ hn hk
  dsimp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hαβ : 0 < α + β := by positivity
  have hN : 0 < α + β + (n : ℝ) := by positivity
  have hw0 : 0 < (α + β) / (α + β + (n : ℝ)) := div_pos hαβ hN
  have hw1 : (α + β) / (α + β + (n : ℝ)) < 1 := by
    rw [div_lt_one hN]
    linarith
  refine ⟨hw0, hw1, ?_, ?_⟩
  · have hab0 : α + β ≠ 0 := hαβ.ne'
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have hN0 : α + β + (n : ℝ) ≠ 0 := hN.ne'
    field_simp
    ring
  · have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hk]
    have hsum_ab : (α + (k : ℝ)) + (β + ((n - k : ℕ) : ℝ)) = α + β + (n : ℝ) := by
      rw [hnk]
      ring
    have hbound : (α + (k : ℝ)) * (β + ((n - k : ℕ) : ℝ)) ≤ (α + β + (n : ℝ)) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((α + (k : ℝ)) - (β + ((n - k : ℕ) : ℝ)))]
    have h1 : 0 < (α + β + (n : ℝ)) ^ 2 * (α + β + (n : ℝ) + 1) := by positivity
    have h2 : 0 < 4 * (α + β + (n : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

/-! ## C3. Gamma–Poisson conjugate density identity -/

theorem gamma_poisson_conjugate_update :
    CascadeVNext.Phase3BayesTheorySpec.gamma_poisson_conjugate_update := by
  intro n α β lam y hα hβ hlam
  dsimp only
  have hprod1 : (∏ i : Fin n, lam ^ (y i)) = lam ^ (∑ i, y i) := by
    simpa using Finset.prod_pow_eq_pow_sum Finset.univ y lam
  have hprod2 : (∏ _i : Fin n, Real.exp (-lam)) = Real.exp (-((n : ℝ) * lam)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1
    ring
  have hprod : (∏ i : Fin n, lam ^ (y i) * Real.exp (-lam))
      = lam ^ (((∑ i, y i : ℕ) : ℝ)) * Real.exp (-((n : ℝ) * lam)) := by
    rw [Finset.prod_mul_distrib, hprod1, hprod2, Real.rpow_natCast]
  rw [hprod]
  have h1 : lam ^ (α - 1) * lam ^ (((∑ i, y i : ℕ) : ℝ))
      = lam ^ (α + ((∑ i, y i : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_add hlam]
    congr 1
    ring
  have h2 : Real.exp (-(β * lam)) * Real.exp (-((n : ℝ) * lam))
      = Real.exp (-((β + (n : ℝ)) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    lam ^ (α - 1) * Real.exp (-(β * lam)) *
        (lam ^ (((∑ i, y i : ℕ) : ℝ)) * Real.exp (-((n : ℝ) * lam)))
        = (lam ^ (α - 1) * lam ^ (((∑ i, y i : ℕ) : ℝ))) *
            (Real.exp (-(β * lam)) * Real.exp (-((n : ℝ) * lam))) := by ring
    _ = lam ^ (α + ((∑ i, y i : ℕ) : ℝ) - 1) * Real.exp (-((β + (n : ℝ)) * lam)) := by
          rw [h1, h2]

/-! ## C4. Hellinger–TV sandwich inequality -/

theorem hellinger_tv_sandwich :
    CascadeVNext.Phase3BayesTheorySpec.hellinger_tv_sandwich := by
  intro Ω _ μ p q hp hq hpint hqint hp1 hq1 hsqrtint
  dsimp only
  set H2 : ℝ := (1 / 2 : ℝ) * ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ with hH2def
  set TV : ℝ := (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ with hTVdef
  have hsp : AEStronglyMeasurable (fun x => Real.sqrt (p x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hpint.aestronglyMeasurable
  have hsq : AEStronglyMeasurable (fun x => Real.sqrt (q x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hqint.aestronglyMeasurable
  have hf_aesm : AEStronglyMeasurable (fun x => Real.sqrt (p x) - Real.sqrt (q x)) μ :=
    hsp.sub hsq
  have hg_aesm : AEStronglyMeasurable (fun x => Real.sqrt (p x) + Real.sqrt (q x)) μ :=
    hsp.add hsq
  have hsqrt_pt : ∀ x, Real.sqrt (p x) * Real.sqrt (q x) = Real.sqrt (p x * q x) := by
    intro x
    rw [Real.sqrt_mul (hp x)]
  have hf2_pt : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2
      = p x + q x - 2 * Real.sqrt (p x * q x) := by
    intro x
    rw [sub_sq, Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
    nlinarith [hsqrt_pt x]
  have hg2_pt : ∀ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2
      = p x + q x + 2 * Real.sqrt (p x * q x) := by
    intro x
    rw [add_sq, Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
    nlinarith [hsqrt_pt x]
  have hf2_int : Integrable (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) μ :=
    ((hpint.add hqint).sub (hsqrtint.const_mul 2)).congr
      (Filter.Eventually.of_forall fun x => (hf2_pt x).symm)
  have hg2_int : Integrable (fun x => (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) μ :=
    ((hpint.add hqint).add (hsqrtint.const_mul 2)).congr
      (Filter.Eventually.of_forall fun x => (hg2_pt x).symm)
  have hTV_int : Integrable (fun x => |p x - q x|) μ := (hpint.sub hqint).abs
  -- (a) H2 = 1 - ∫√(pq)
  have hH2rel : H2 = 1 - ∫ x, Real.sqrt (p x * q x) ∂μ := by
    rw [hH2def]
    have hInt : ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ
        = ∫ x, (p x + q x - 2 * Real.sqrt (p x * q x)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hf2_pt)
    have hI2 : ∫ x, (p x + q x - 2 * Real.sqrt (p x * q x)) ∂μ
        = ∫ x, p x ∂μ + ∫ x, q x ∂μ - 2 * ∫ x, Real.sqrt (p x * q x) ∂μ := by
      calc
        ∫ x, (p x + q x - 2 * Real.sqrt (p x * q x)) ∂μ
            = ∫ x, ((fun x => p x + q x) - fun x => 2 * Real.sqrt (p x * q x)) x ∂μ :=
              rfl
        _ = ∫ x, (p x + q x) ∂μ - ∫ x, 2 * Real.sqrt (p x * q x) ∂μ :=
              integral_sub (hpint.add hqint) (hsqrtint.const_mul 2)
        _ = ∫ x, p x ∂μ + ∫ x, q x ∂μ - 2 * ∫ x, Real.sqrt (p x * q x) ∂μ := by
              rw [integral_add hpint hqint, integral_const_mul]
    rw [hInt, hI2, hp1, hq1]
    ring
  -- (b) H2 ≤ TV
  have hTV_pt : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ≤ |p x - q x| := by
    intro x
    have ha : 0 ≤ Real.sqrt (p x) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (q x) := Real.sqrt_nonneg _
    have hsp2 : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp x)
    have hsq2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq x)
    have habs : |Real.sqrt (p x) - Real.sqrt (q x)|
        ≤ Real.sqrt (p x) + Real.sqrt (q x) := by
      rw [abs_le]
      constructor <;> linarith
    have h3 : |Real.sqrt (p x) - Real.sqrt (q x)|
          * (Real.sqrt (p x) + Real.sqrt (q x))
        = |Real.sqrt (p x) ^ 2 - Real.sqrt (q x) ^ 2| := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (p x) + Real.sqrt (q x)),
        ← abs_mul]
      congr 1
      ring
    calc
      (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2
          = |Real.sqrt (p x) - Real.sqrt (q x)| * |Real.sqrt (p x) - Real.sqrt (q x)| := by
            rw [← sq_abs (Real.sqrt (p x) - Real.sqrt (q x)), sq]
      _ ≤ |Real.sqrt (p x) - Real.sqrt (q x)|
            * (Real.sqrt (p x) + Real.sqrt (q x)) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |Real.sqrt (p x) ^ 2 - Real.sqrt (q x) ^ 2| := h3
      _ = |p x - q x| := by rw [hsp2, hsq2]
  have hH2leTV : H2 ≤ TV := by
    rw [hH2def, hTVdef]
    exact mul_le_mul_of_nonneg_left (integral_mono hf2_int hTV_int hTV_pt) (by norm_num)
  -- (c) TV² ≤ 2 H2 via Cauchy–Schwarz
  have hh2_int : Integrable (fun x => |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2) μ :=
    hf2_int.congr (Filter.Eventually.of_forall fun x => (sq_abs _).symm)
  have hh_aesm : AEStronglyMeasurable (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|) μ :=
    continuous_abs.comp_aestronglyMeasurable hf_aesm
  have hh_mem : MemLp (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|) 2 μ :=
    (memLp_two_iff_integrable_sq hh_aesm).mpr hh2_int
  have hg_mem : MemLp (fun x => Real.sqrt (p x) + Real.sqrt (q x)) 2 μ :=
    (memLp_two_iff_integrable_sq hg_aesm).mpr hg2_int
  have hfg_pt : ∀ x, |Real.sqrt (p x) - Real.sqrt (q x)|
        * (Real.sqrt (p x) + Real.sqrt (q x)) = |p x - q x| := by
    intro x
    have ha : 0 ≤ Real.sqrt (p x) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (q x) := Real.sqrt_nonneg _
    have hsp2 : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp x)
    have hsq2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq x)
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (p x) + Real.sqrt (q x)),
      ← abs_mul]
    congr 1
    nlinarith
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (Filter.Eventually.of_forall fun x =>
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh_mem hg_mem
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] at hholder
  have hsq1 : 0 ≤ ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hsq2 : 0 ≤ ∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have hA0 : 0 ≤ ∫ x, |Real.sqrt (p x) - Real.sqrt (q x)|
        * (Real.sqrt (p x) + Real.sqrt (q x)) ∂μ :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hSqCS : (∫ x, |Real.sqrt (p x) - Real.sqrt (q x)|
        * (Real.sqrt (p x) + Real.sqrt (q x)) ∂μ) ^ 2
      ≤ (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ)
        * (∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ) := by
    calc
      (∫ x, |Real.sqrt (p x) - Real.sqrt (q x)|
          * (Real.sqrt (p x) + Real.sqrt (q x)) ∂μ) ^ 2
          ≤ (Real.sqrt (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ)
              * Real.sqrt (∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ)) ^ 2 := by
            rw [sq, sq]
            exact mul_self_le_mul_self hA0 hholder
      _ = (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ)
            * (∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ) := by
            rw [mul_pow, Real.sq_sqrt hsq1, Real.sq_sqrt hsq2]
  have hM : ∫ x, Real.sqrt (p x * q x) ∂μ = 1 - H2 := by linarith [hH2rel]
  have hIeq : ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ = 2 * H2 := by
    rw [hH2def]
    ring
  have hg2eq : ∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ = 4 - 2 * H2 := by
    have hexp : ∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ
        = 2 + 2 * ∫ x, Real.sqrt (p x * q x) ∂μ := by
      have hInt : ∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂μ
          = ∫ x, (p x + q x + 2 * Real.sqrt (p x * q x)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hg2_pt)
      have hI2 : ∫ x, (p x + q x + 2 * Real.sqrt (p x * q x)) ∂μ
          = ∫ x, p x ∂μ + ∫ x, q x ∂μ + 2 * ∫ x, Real.sqrt (p x * q x) ∂μ := by
        calc
          ∫ x, (p x + q x + 2 * Real.sqrt (p x * q x)) ∂μ
              = ∫ x, ((fun x => p x + q x) + fun x => 2 * Real.sqrt (p x * q x)) x ∂μ :=
                rfl
          _ = ∫ x, (p x + q x) ∂μ + ∫ x, 2 * Real.sqrt (p x * q x) ∂μ :=
                integral_add (hpint.add hqint) (hsqrtint.const_mul 2)
          _ = (∫ x, p x ∂μ + ∫ x, q x ∂μ) + 2 * ∫ x, Real.sqrt (p x * q x) ∂μ := by
                rw [integral_add hpint hqint, integral_const_mul]
      rw [hInt, hI2, hp1, hq1]
      ring
    rw [hexp, hM]
    ring
  have hA_eq : ∫ x, |Real.sqrt (p x) - Real.sqrt (q x)|
        * (Real.sqrt (p x) + Real.sqrt (q x)) ∂μ = ∫ x, |p x - q x| ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hfg_pt)
  have hTVsq : TV ^ 2 ≤ 2 * H2 := by
    rw [hTVdef]
    have hcs := hSqCS
    rw [hA_eq, hIeq, hg2eq] at hcs
    nlinarith [hcs, sq_nonneg H2]
  exact ⟨hH2rel, hH2leTV, hTVsq⟩

/-! ## C5. Exact Jensen negative-bias of log Ẑ -/

theorem log_zhat_jensen_bias :
    CascadeVNext.Phase3BayesTheorySpec.log_zhat_jensen_bias := by
  intro Ω _ μ hprob Zhat hZ hZint hlogint
  set A : ℝ := ∫ x, Zhat x ∂μ with hAdef
  have hμ1 : μ.real Set.univ = 1 := by
    rw [measureReal_def, hprob.measure_univ, ENNReal.toReal_one]
  have ha : 0 < A := by
    rw [hAdef]
    rw [integral_pos_iff_support_of_nonneg (fun x => (hZ x).le) hZint]
    have hsupp : Function.support Zhat = Set.univ := by
      ext x
      simp [Function.mem_support, (hZ x).ne']
    rw [hsupp, hprob.measure_univ]
    norm_num
  have hconst : ∀ c : ℝ, ∫ _x : Ω, c ∂μ = c := by
    intro c
    rw [integral_const, hμ1, one_smul]
  have hpoint : ∀ x, Real.log (Zhat x) ≤ Real.log A + (Zhat x - A) / A := by
    intro x
    have hz : 0 < Zhat x := hZ x
    have h := Real.log_le_sub_one_of_pos (div_pos hz ha)
    rw [Real.log_div hz.ne' ha.ne'] at h
    have heq : (Zhat x - A) / A = Zhat x / A - 1 := by
      field_simp
    linarith
  have hfrac_int : Integrable (fun x => (Zhat x - A) / A) μ := by
    have heq : (fun x => (Zhat x - A) / A) = fun x => (1 / A) * (Zhat x - A) := by
      funext x
      ring
    rw [heq]
    exact (hZint.sub (integrable_const A)).const_mul _
  have hRint : Integrable (fun x => Real.log A + (Zhat x - A) / A) μ :=
    (integrable_const _).add hfrac_int
  have hfrac0 : ∫ x, (Zhat x - A) / A ∂μ = 0 := by
    have heq : (fun x => (Zhat x - A) / A) = fun x => (1 / A) * (Zhat x - A) := by
      funext x
      ring
    rw [heq, integral_const_mul, integral_sub hZint (integrable_const A), hconst, sub_self,
      mul_zero]
  have hRval : ∫ x, (Real.log A + (Zhat x - A) / A) ∂μ = Real.log A := by
    rw [integral_add (integrable_const _) hfrac_int, hconst, hfrac0, add_zero]
  have hmono := integral_mono hlogint hRint hpoint
  rw [hRval] at hmono
  rwa [hAdef] at hmono

/-! ## C6. 1D Gaussian KL divergence non-negativity & zero-iff-equal -/

theorem gaussian_1d_kl_closed_form :
    CascadeVNext.Phase3BayesTheorySpec.gaussian_1d_kl_closed_form := by
  intro μ₁ μ₂ σ₁ σ₂ hσ₁ hσ₂
  dsimp only
  have hσ₁' : σ₁ ≠ 0 := hσ₁.ne'
  have hσ₂' : σ₂ ≠ 0 := hσ₂.ne'
  have ht : 0 < σ₁ / σ₂ := div_pos hσ₁ hσ₂
  have hu : 0 < (σ₁ / σ₂) ^ 2 := pow_pos ht 2
  have hL : Real.log (σ₁ / σ₂) = Real.log σ₁ - Real.log σ₂ := Real.log_div hσ₁' hσ₂'
  have hlogu : Real.log ((σ₁ / σ₂) ^ 2) = 2 * (Real.log σ₁ - Real.log σ₂) := by
    rw [Real.log_pow, hL]
    push_cast
    ring
  have hlog21 : Real.log (σ₂ / σ₁) = -(Real.log σ₁ - Real.log σ₂) := by
    rw [Real.log_div hσ₂' hσ₁']
    ring
  have hkey : Real.log (σ₂ / σ₁) + (σ₁ ^ 2 + (μ₁ - μ₂) ^ 2) / (2 * σ₂ ^ 2) - 1 / 2
      = (1 / 2) * ((σ₁ / σ₂) ^ 2 - 1 - Real.log ((σ₁ / σ₂) ^ 2))
        + (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by
    rw [hlogu, hlog21]
    field_simp
    ring
  have hnonneg1 : 0 ≤ (σ₁ / σ₂) ^ 2 - 1 - Real.log ((σ₁ / σ₂) ^ 2) := by
    have h := Real.log_le_sub_one_of_pos hu
    linarith
  have hnonneg2 : 0 ≤ (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by positivity
  constructor
  · rw [hkey]
    nlinarith
  · constructor
    · intro h
      rw [hkey] at h
      have hzero1 : (σ₁ / σ₂) ^ 2 - 1 - Real.log ((σ₁ / σ₂) ^ 2) = 0 := by nlinarith
      have hzero2 : (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) = 0 := by nlinarith
      have hsq : (σ₁ / σ₂) ^ 2 = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos hu hne
        nlinarith
      have h2 : σ₁ ^ 2 = σ₂ ^ 2 := by
        rw [div_pow, div_eq_one_iff_eq (by positivity : σ₂ ^ 2 ≠ 0)] at hsq
        exact hsq
      have hσeq : σ₁ = σ₂ := by
        have hsum_pos : 0 < σ₁ + σ₂ := by linarith
        have hfac : (σ₁ - σ₂) * (σ₁ + σ₂) = 0 := by nlinarith
        rcases mul_eq_zero.mp hfac with h' | h'
        · linarith
        · linarith
      have hμeq : μ₁ = μ₂ := by
        have hden : 2 * σ₂ ^ 2 ≠ 0 := by positivity
        rw [div_eq_zero_iff] at hzero2
        rcases hzero2 with h' | h'
        · nlinarith [sq_nonneg (μ₁ - μ₂)]
        · exact absurd h' hden
      exact ⟨hμeq, hσeq⟩
    · rintro ⟨rfl, rfl⟩
      rw [hkey]
      have h1 : (σ₁ / σ₁) ^ 2 = 1 := by
        rw [div_self hσ₁', one_pow]
      rw [h1, Real.log_one]
      ring

/-! ## C7. Finite-space mutual information non-negativity -/

private lemma mutual_info_nonneg_aux {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 < p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    0 ≤ ∑ i, ∑ j, p i j * Real.log (p i j / ((∑ j, p i j) * (∑ i, p i j))) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      simp at hsum
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      subst h
      simp at hsum
    · exact h
  have hpX : ∀ i, 0 < ∑ j, p i j := fun i =>
    Finset.sum_pos (fun j _ => hp i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hpY : ∀ j, 0 < ∑ i, p i j := fun j =>
    Finset.sum_pos (fun i _ => hp i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hterm : ∀ i j, p i j - (∑ j, p i j) * (∑ i, p i j)
      ≤ p i j * Real.log (p i j / ((∑ j, p i j) * (∑ i, p i j))) := by
    intro i j
    have hpp : 0 < p i j := hp i j
    have hXY : 0 < (∑ j, p i j) * (∑ i, p i j) := mul_pos (hpX i) (hpY j)
    have hle := Real.log_le_sub_one_of_pos (div_pos hXY hpp)
    have hlog : Real.log (p i j / ((∑ j, p i j) * (∑ i, p i j)))
        = - Real.log (((∑ j, p i j) * (∑ i, p i j)) / p i j) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog]
    have hmul : p i j * Real.log (((∑ j, p i j) * (∑ i, p i j)) / p i j)
        ≤ (∑ j, p i j) * (∑ i, p i j) - p i j := by
      calc p i j * Real.log (((∑ j, p i j) * (∑ i, p i j)) / p i j)
          ≤ p i j * (((∑ j, p i j) * (∑ i, p i j)) / p i j - 1) :=
            mul_le_mul_of_nonneg_left hle hpp.le
        _ = (∑ j, p i j) * (∑ i, p i j) - p i j := by
            field_simp
    nlinarith
  have hB : ∑ j, ∑ i, p i j = 1 := by rw [Finset.sum_comm, hsum]
  have h2 : ∑ i, ∑ j, ((∑ j, p i j) * (∑ i, p i j)) = 1 := by
    have step : ∀ i, ∑ j, ((∑ j, p i j) * (∑ i, p i j)) = (∑ j, p i j) * 1 := by
      intro i
      rw [← hB, Finset.mul_sum]
    simp_rw [step]
    simpa using hsum
  have hzero : ∑ i, ∑ j, (p i j - (∑ j, p i j) * (∑ i, p i j)) = 0 := by
    have hsub : ∑ i, ∑ j, (p i j - (∑ j, p i j) * (∑ i, p i j))
        = (∑ i, ∑ j, p i j) - ∑ i, ∑ j, ((∑ j, p i j) * (∑ i, p i j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
    rw [hsub, hsum, h2, sub_self]
  rw [← hzero]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact hterm i j

theorem mutual_info_nonneg_finite :
    CascadeVNext.Phase3BayesTheorySpec.mutual_info_nonneg_finite := by
  intro n m p hp hsum
  exact mutual_info_nonneg_aux p hp hsum

/-! ## C8. Finite Bayes' rule normalization & prior = expected posterior -/

theorem bayes_rule_finite_normalization :
    CascadeVNext.Phase3BayesTheorySpec.bayes_rule_finite_normalization := by
  intro n m prior lik hprior0 hprior1 hlik0 hlik1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_comm]
    have hstep : ∀ i, ∑ j, prior i * lik i j = prior i := by
      intro i
      rw [← Finset.mul_sum, hlik1 i, mul_one]
    simp_rw [hstep]
    exact hprior1
  · intro j hj
    have hZj : (∑ i, prior i * lik i j) ≠ 0 := hj.ne'
    have hcongr : ∑ i, (if (∑ i, prior i * lik i j) = 0 then 0
        else prior i * lik i j / (∑ i, prior i * lik i j))
        = ∑ i, prior i * lik i j / (∑ i, prior i * lik i j) :=
      Finset.sum_congr rfl fun i _ => ite_eq_right hZj
    rw [hcongr, ← Finset.sum_div, div_self hZj]
  · intro i
    have hterm : ∀ j, (∑ i, prior i * lik i j) *
        (if (∑ i, prior i * lik i j) = 0 then 0
          else prior i * lik i j / (∑ i, prior i * lik i j)) = prior i * lik i j := by
      intro j
      by_cases hj : (∑ i, prior i * lik i j) = 0
      · rw [ite_eq_left hj, mul_zero]
        have hle : prior i * lik i j ≤ ∑ i', prior i' * lik i' j :=
          Finset.single_le_sum (fun i' _ => mul_nonneg (hprior0 i') (hlik0 i' j))
            (Finset.mem_univ i)
        rw [hj] at hle
        have h0 : prior i * lik i j = 0 :=
          le_antisymm hle (mul_nonneg (hprior0 i) (hlik0 i j))
        rw [h0]
      · rw [ite_eq_right hj]
        field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum, hlik1 i, mul_one]

end CascadeVNext

#print axioms CascadeVNext.normal_normal_conjugate_update
#print axioms CascadeVNext.beta_binomial_conjugate_mean
#print axioms CascadeVNext.gamma_poisson_conjugate_update
#print axioms CascadeVNext.hellinger_tv_sandwich
#print axioms CascadeVNext.log_zhat_jensen_bias
#print axioms CascadeVNext.gaussian_1d_kl_closed_form
#print axioms CascadeVNext.mutual_info_nonneg_finite
#print axioms CascadeVNext.bayes_rule_finite_normalization

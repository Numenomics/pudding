import CascadeVNext.Phase3BayesMoreSpec
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 Wave 2 Batch F — proofs of the eight frozen targets

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3BayesMoreSpec`.
Each theorem has exactly the type of its frozen statement:

* **F1** `kl_pinsker_two_state`: the binary Pinsker inequality `2(p - q)² ≤ kl(p ‖ q)`,
  from convexity of `p ↦ kl(p ‖ q) - 2(p - q)²` on `(0, 1)`.
* **F2** `jeffreys_prior_reparam_invariant`: `√(I_ψ · (dφ)²) = √I_ψ · |dφ|`.
* **F3** `bayes_factor_transitivity`: transitivity and reciprocity of Bayes factors,
  and the posterior-odds update rule.
* **F4** `dirichlet_multinomial_posterior_mean`: the Dirichlet–Multinomial posterior mean
  is a convex combination of prior mean and MLE.
* **F5** `inverse_gamma_normal_variance_update`: the Inverse-Gamma–Normal conjugate
  variance density identity.
* **F6** `law_of_total_variance_finite`: law of total expectation and total variance.
* **F7** `kl_chain_rule_finite`: the chain rule for finite-state KL divergence.
* **F8** `f_divergence_nonneg_finite`: Jensen's inequality gives non-negativity of a
  finite-state `f`-divergence.
-/

noncomputable section

open Real
open scoped BigOperators

namespace CascadeVNext

/-! ## F1. Exact 2-state Pinsker inequality -/

theorem kl_pinsker_two_state :
    CascadeVNext.Phase3BayesMoreSpec.kl_pinsker_two_state := by
  intro p q hp0 hp1 hq0 hq1
  have hqne : q ≠ 0 := hq0.ne'
  have hq1ne : (1 : ℝ) - q ≠ 0 := by linarith
  set g : ℝ → ℝ := fun x =>
    x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) - 2 * (x - q) ^ 2
    with hg
  have hgq : g q = 0 := by
    simp only [hg]
    rw [div_self hqne, div_self hq1ne, Real.log_one]
    ring
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1mx : (1 : ℝ) - x ≠ 0 := by linarith
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    -- first summand: x * log (x / q)
    have h1q : HasDerivAt (fun y : ℝ => y / q) (1 / q) x := by
      simpa using hid.div_const q
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (y / q)) ((1 / q) / (x / q)) x :=
      h1q.log (by positivity)
    have hfirst : HasDerivAt (fun y : ℝ => y * Real.log (y / q))
        (1 * Real.log (x / q) + x * ((1 / q) / (x / q))) x := hid.mul hlog1
    -- second summand: (1 - x) * log ((1 - x) / (1 - q))
    have h1mx_d : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      exact hid.const_sub 1
    have h1mx_q : HasDerivAt (fun y : ℝ => (1 - y) / (1 - q)) (-1 / (1 - q)) x := by
      simpa using h1mx_d.div_const (1 - q)
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - q)))
        ((-1 / (1 - q)) / ((1 - x) / (1 - q))) x :=
      h1mx_q.log (by positivity)
    have hsecond : HasDerivAt (fun y : ℝ => (1 - y) * Real.log ((1 - y) / (1 - q)))
        ((-1) * Real.log ((1 - x) / (1 - q)) +
          (1 - x) * ((-1 / (1 - q)) / ((1 - x) / (1 - q)))) x := h1mx_d.mul hlog2
    -- third summand: 2 * (x - q)^2
    have hsub : HasDerivAt (fun y : ℝ => y - q) 1 x := by
      simpa using hid.add_const (-q)
    have hthird : HasDerivAt (fun y : ℝ => 2 * (y - q) ^ 2)
        (2 * (2 * (x - q) ^ (2 - 1) * 1)) x :=
      (hsub.pow 2).const_mul 2
    have hval : (1 * Real.log (x / q) + x * ((1 / q) / (x / q)))
        + ((-1) * Real.log ((1 - x) / (1 - q)) +
            (1 - x) * ((-1 / (1 - q)) / ((1 - x) / (1 - q))))
        - (2 * (2 * (x - q) ^ (2 - 1) * 1))
        = Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q) := by
      field_simp [hqne, hq1ne, hx0.ne', h1mx]
      ring
    have hmain : HasDerivAt
        (fun y : ℝ =>
          y * Real.log (y / q) + (1 - y) * Real.log ((1 - y) / (1 - q)) - 2 * (y - q) ^ 2)
        (Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)) x := by
      have h := (hfirst.add hsecond).sub hthird
      rw [hval] at h
      convert h using 1
    simpa only [hg] using hmain
  have hh_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt
        (fun y : ℝ => Real.log (y / q) - Real.log ((1 - y) / (1 - q)) - 4 * (y - q))
        (1 / x + 1 / (1 - x) - 4) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1mx : (1 : ℝ) - x ≠ 0 := by linarith
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have h1q : HasDerivAt (fun y : ℝ => y / q) (1 / q) x := by
      simpa using hid.div_const q
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (y / q)) ((1 / q) / (x / q)) x :=
      h1q.log (by positivity)
    have h1mx_d : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      exact hid.const_sub 1
    have h1mx_q : HasDerivAt (fun y : ℝ => (1 - y) / (1 - q)) (-1 / (1 - q)) x := by
      simpa using h1mx_d.div_const (1 - q)
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - q)))
        ((-1 / (1 - q)) / ((1 - x) / (1 - q))) x :=
      h1mx_q.log (by positivity)
    have hlin : HasDerivAt (fun y : ℝ => 4 * (y - q)) 4 x := by
      have hsub : HasDerivAt (fun y : ℝ => y - q) 1 x := by
        simpa using hid.add_const (-q)
      simpa using hsub.const_mul 4
    have hval : (1 / q) / (x / q) - ((-1 / (1 - q)) / ((1 - x) / (1 - q))) - 4
        = 1 / x + 1 / (1 - x) - 4 := by
      field_simp [hqne, hq1ne, hx0.ne', h1mx]
      ring
    have hmain : HasDerivAt
        (fun y : ℝ => Real.log (y / q) - Real.log ((1 - y) / (1 - q)) - 4 * (y - q))
        (1 / x + 1 / (1 - x) - 4) x := by
      have h := (hlog1.sub hlog2).sub hlin
      rw [hval] at h
      convert h using 1
    exact hmain
  have hconv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f := g)
      (f' := fun x => Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q))
      (f'' := fun x => 1 / x + 1 / (1 - x) - 4) (convex_Ioo 0 1) ?_ ?_ ?_ ?_
    · intro x hx
      exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hg_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hh_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      show 0 ≤ 1 / x + 1 / (1 - x) - 4
      rw [show 1 / x + 1 / (1 - x) - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) by
        field_simp
        ring]
      positivity
  have hg'q : Real.log (q / q) - Real.log ((1 - q) / (1 - q)) - 4 * (q - q) = 0 := by
    rw [div_self hqne, div_self hq1ne, Real.log_one]
    ring
  have hqmem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have hpmem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have hslope := hconv.slope_le_of_hasDerivAt hpmem hqmem hlt (hg_deriv q hqmem)
    rw [hg'q, slope_def_field] at hslope
    have hnum : g q - g p ≤ 0 := by
      rcases (div_nonpos_iff.mp hslope) with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    rw [hgq] at hnum
    linarith
  · subst heq
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    rw [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      div_self hp0.ne', div_self h1p, Real.log_one, mul_zero, mul_zero]
    norm_num
  · have hslope := hconv.le_slope_of_hasDerivAt hqmem hpmem hgt (hg_deriv q hqmem)
    rw [hg'q, slope_def_field] at hslope
    have hnum : 0 ≤ g p - g q := by
      rcases (div_nonneg_iff.mp hslope) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    rw [hgq] at hnum
    linarith

/-! ## F2. 1D Jeffreys prior reparametrization invariance -/

theorem jeffreys_prior_reparam_invariant :
    CascadeVNext.Phase3BayesMoreSpec.jeffreys_prior_reparam_invariant := by
  intro I_psi dphi hI
  dsimp only
  rw [Real.sqrt_mul hI, Real.sqrt_sq_eq_abs]

/-! ## F3. Bayes factor transitivity, reciprocity & posterior odds -/

theorem bayes_factor_transitivity :
    CascadeVNext.Phase3BayesMoreSpec.bayes_factor_transitivity := by
  intro Z₁ Z₂ Z₃ π₁ π₂ hZ₁ hZ₂ hZ₃ hπ₁ hπ₂
  dsimp only
  have hden : π₁ * Z₁ + π₂ * Z₂ ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hZ₂.ne', hZ₃.ne']
  · field_simp [hZ₁.ne', hZ₂.ne']
  · field_simp [hden]

/-! ## F4. K-category Dirichlet–Multinomial posterior mean -/

theorem dirichlet_multinomial_posterior_mean :
    CascadeVNext.Phase3BayesMoreSpec.dirichlet_multinomial_posterior_mean := by
  intro K α n hα hK
  dsimp only
  intro hN
  have hα0 : 0 < ∑ k, α k :=
    Finset.sum_pos (fun k _ => hα k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hN0 : (0 : ℝ) < ((∑ k, n k : ℕ) : ℝ) := by exact_mod_cast hN
  have hsum_n : ∑ k, (n k : ℝ) = ((∑ k, n k : ℕ) : ℝ) := by rw [Nat.cast_sum]
  have hden : 0 < (∑ k, α k) + ((∑ k, n k : ℕ) : ℝ) := add_pos hα0 hN0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos hα0 hden
  · rw [div_lt_one hden]
    linarith
  · rw [← Finset.sum_div]
    have hnum : ∑ k, (α k + (n k : ℝ)) = (∑ k, α k) + ((∑ k, n k : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib, hsum_n]
    rw [hnum, div_self hden.ne']
  · intro k
    have h1w : 1 - (∑ k, α k) / ((∑ k, α k) + ((∑ k, n k : ℕ) : ℝ))
        = ((∑ k, n k : ℕ) : ℝ) / ((∑ k, α k) + ((∑ k, n k : ℕ) : ℝ)) := by
      field_simp [hden.ne']
      ring
    rw [h1w]
    field_simp [hα0.ne', hN0.ne', hden.ne']

/-! ## F5. Inverse-Gamma–Normal conjugate variance density identity -/

theorem inverse_gamma_normal_variance_update :
    CascadeVNext.Phase3BayesMoreSpec.inverse_gamma_normal_variance_update := by
  intro n α β μ σ y hα hβ hσ
  dsimp only
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hprod : ∏ i : Fin n, (σ⁻¹ * Real.exp (-((y i - μ) ^ 2 / (2 * σ ^ 2))))
      = (σ⁻¹) ^ n * Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Real.exp_sum]
    congr 1
    conv_lhs => rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [neg_div]
  have h1 : (σ ^ 2) ^ (-(α + 1)) = σ ^ (-(2 * α + 2)) := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    congr 1
    ring
  have h2 : (σ⁻¹) ^ n = σ ^ (-(n : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast σ n, ← Real.rpow_neg hσ.le]
  have h3 : (σ ^ 2) ^ (-(α + (n : ℝ) / 2 + 1)) = σ ^ (-(2 * α + (n : ℝ) + 2)) := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    congr 1
    ring
  have hpow : (σ ^ 2) ^ (-(α + 1)) * (σ⁻¹) ^ n
      = (σ ^ 2) ^ (-(α + (n : ℝ) / 2 + 1)) := by
    rw [h1, h2, h3, ← Real.rpow_add hσ]
    congr 1
    ring
  have hexp : Real.exp (-(β / σ ^ 2)) * Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2))
      = Real.exp (-((β + (∑ i, (y i - μ) ^ 2) / 2) / σ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hσ2.ne']
    ring
  rw [hprod]
  rw [show (σ ^ 2) ^ (-(α + 1)) * Real.exp (-(β / σ ^ 2)) *
        ((σ⁻¹) ^ n * Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2)))
      = ((σ ^ 2) ^ (-(α + 1)) * (σ⁻¹) ^ n) *
        (Real.exp (-(β / σ ^ 2)) * Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2)))
      by ring]
  rw [hpow, hexp]

/-! ## F6. Law of total expectation & total variance on finite joints -/

theorem law_of_total_variance_finite :
    CascadeVNext.Phase3BayesMoreSpec.law_of_total_variance_finite := by
  intro n m p X hp hsum
  dsimp only
  intro hpos
  set pX : Fin n → ℝ := fun i => ∑ j, p i j with hpX
  set μ : ℝ := ∑ i, ∑ j, p i j * X i j with hμ
  set cm : Fin n → ℝ := fun i => (∑ j, p i j * X i j) / pX i with hcm
  set cv : Fin n → ℝ := fun i => (∑ j, p i j * (X i j - cm i) ^ 2) / pX i with hcv
  have hpXpos : ∀ i, 0 < pX i := by
    intro i
    rw [hpX]
    exact hpos i
  have hsum_p : ∀ i, (∑ j, p i j) = pX i := fun i => by rw [hpX]
  have hcm_mul : ∀ i, cm i * pX i = ∑ j, p i j * X i j := by
    intro i
    rw [hcm]
    field_simp [(hpXpos i).ne']
  have hcv_mul : ∀ i, cv i * pX i = ∑ j, p i j * (X i j - cm i) ^ 2 := by
    intro i
    rw [hcv]
    field_simp [(hpXpos i).ne']
  constructor
  · rw [hμ]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, hcm_mul i]
  · have hterm : ∀ i, ∑ j, p i j * (X i j - μ) ^ 2
        = pX i * cv i + pX i * (cm i - μ) ^ 2 := by
      intro i
      have hcx : ∑ j, p i j * (X i j - cm i) = 0 := by
        have hstep : ∑ j, p i j * (X i j - cm i)
            = (∑ j, p i j * X i j) - (∑ j, p i j) * cm i := by
          have h1 : ∀ j, p i j * (X i j - cm i) = p i j * X i j - p i j * cm i :=
            fun j => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [hstep, hsum_p i, mul_comm (pX i) (cm i), hcm_mul i, sub_self]
      have hexp : ∑ j, p i j * (X i j - μ) ^ 2
          = (∑ j, p i j * (X i j - cm i) ^ 2) + (cm i - μ) ^ 2 * (∑ j, p i j) := by
        have hpt : ∀ j, p i j * (X i j - μ) ^ 2
            = p i j * (X i j - cm i) ^ 2 + (cm i - μ) ^ 2 * p i j
              + 2 * (cm i - μ) * (p i j * (X i j - cm i)) := fun j => by ring
        simp_rw [hpt, Finset.sum_add_distrib]
        have hcross : ∑ j, 2 * (cm i - μ) * (p i j * (X i j - cm i)) = 0 := by
          rw [← Finset.mul_sum, hcx, mul_zero]
        have hconst : ∑ j, (cm i - μ) ^ 2 * p i j = (cm i - μ) ^ 2 * ∑ j, p i j := by
          rw [Finset.mul_sum]
        rw [hcross, hconst]
        ring
      rw [hexp, ← hcv_mul i, hsum_p i]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]

/-! ## F7. Chain rule for finite-state KL divergence -/

theorem kl_chain_rule_finite :
    CascadeVNext.Phase3BayesMoreSpec.kl_chain_rule_finite := by
  intro n m p q hp hq hm
  dsimp only
  have hP : ∀ i, 0 < ∑ j, p i j := fun i =>
    Finset.sum_pos (fun j _ => hp i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hQ : ∀ i, 0 < ∑ j, q i j := fun i =>
    Finset.sum_pos (fun j _ => hq i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hterm : ∀ i, ∑ j, p i j * Real.log (p i j / q i j)
      = (∑ j, p i j) * Real.log ((∑ j, p i j) / (∑ j, q i j))
        + (∑ j, p i j) *
          ∑ j, (p i j / (∑ j, p i j)) *
            Real.log ((p i j / (∑ j, p i j)) / (q i j / (∑ j, q i j))) := by
    intro i
    set P := ∑ j, p i j with hPdef
    set Q := ∑ j, q i j with hQdef
    have hP0 : 0 < P := by rw [hPdef]; exact hP i
    have hQ0 : 0 < Q := by rw [hQdef]; exact hQ i
    have hlog : ∀ j, Real.log (p i j / q i j)
        = Real.log ((p i j * Q) / (q i j * P)) + Real.log (P / Q) := by
      intro j
      have hA : (p i j * Q) / (q i j * P) ≠ 0 :=
        (div_pos (mul_pos (hp i j) hQ0) (mul_pos (hq i j) hP0)).ne'
      have hB : P / Q ≠ 0 := (div_pos hP0 hQ0).ne'
      rw [← Real.log_mul hA hB]
      congr 1
      field_simp
    have hsplit : ∑ j, p i j * Real.log ((p i j * Q) / (q i j * P))
        = P * ∑ j, (p i j / P) *
            Real.log ((p i j / P) / (q i j / Q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hAB : (p i j * Q) / (q i j * P) = (p i j / P) / (q i j / Q) := by
        field_simp
      rw [hAB]
      field_simp [hP0.ne']
    calc ∑ j, p i j * Real.log (p i j / q i j)
        = ∑ j, (p i j * Real.log ((p i j * Q) / (q i j * P))
            + p i j * Real.log (P / Q)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hlog j, mul_add]
      _ = (∑ j, p i j * Real.log ((p i j * Q) / (q i j * P)))
            + ∑ j, p i j * Real.log (P / Q) := by
          rw [Finset.sum_add_distrib]
      _ = P * ∑ j, (p i j / P) * Real.log ((p i j / P) / (q i j / Q))
            + P * Real.log (P / Q) := by
          rw [hsplit, ← Finset.sum_mul, hPdef]
      _ = (∑ j, p i j) * Real.log ((∑ j, p i j) / (∑ j, q i j))
            + (∑ j, p i j) *
              ∑ j, (p i j / (∑ j, p i j)) *
                Real.log ((p i j / (∑ j, p i j)) / (q i j / (∑ j, q i j))) := by
          rw [hPdef, hQdef]
          ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]

/-! ## F8. General finite-state f-divergence non-negativity -/

theorem f_divergence_nonneg_finite :
    CascadeVNext.Phase3BayesMoreSpec.f_divergence_nonneg_finite := by
  intro n f p q hf hf1 hp hq hp1 hq1
  have hmem : ∀ i ∈ Finset.univ, p i / q i ∈ Set.Ioi (0 : ℝ) := by
    intro i _
    exact div_pos (hp i) (hq i)
  have hq0 : ∀ i ∈ Finset.univ, 0 ≤ q i := fun i _ => (hq i).le
  have hqsum : ∑ i ∈ Finset.univ, q i = 1 := by simpa using hq1
  have hj := hf.map_sum_le (t := Finset.univ) (w := q) (p := fun i => p i / q i) hq0 hqsum hmem
  have harg : ∑ i ∈ Finset.univ, q i • (p i / q i) = 1 := by
    have hstep : ∀ i ∈ Finset.univ, q i • (p i / q i) = p i := by
      intro i _
      rw [smul_eq_mul, mul_comm, div_mul_cancel₀ _ (hq i).ne']
    rw [Finset.sum_congr rfl hstep]
    simpa using hp1
  rw [harg, hf1] at hj
  simpa only [smul_eq_mul] using hj

end CascadeVNext

#print axioms CascadeVNext.kl_pinsker_two_state
#print axioms CascadeVNext.jeffreys_prior_reparam_invariant
#print axioms CascadeVNext.bayes_factor_transitivity
#print axioms CascadeVNext.dirichlet_multinomial_posterior_mean
#print axioms CascadeVNext.inverse_gamma_normal_variance_update
#print axioms CascadeVNext.law_of_total_variance_finite
#print axioms CascadeVNext.kl_chain_rule_finite
#print axioms CascadeVNext.f_divergence_nonneg_finite

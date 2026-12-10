/-
  Cascade vNext — Phase 3 Wave 5 Batch L proofs (L1–L8).
  Proves every Prop of `CascadeVNext.Phase3BayesianCoreSpec` with its exact type.
-/

import CascadeVNext.Phase3BayesianCoreSpec
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Chebyshev

namespace CascadeVNext.Phase3BayesianCore

open scoped BigOperators
open CascadeVNext.Phase3BayesianCoreSpec

lemma my_sum_div {n : ℕ} (f : Fin n → ℝ) (Z : ℝ) :
    (∑ i, f i) / Z = ∑ i, f i / Z := by
  simp only [div_eq_mul_inv]; rw [Finset.sum_mul]

/-- Positivity of a `p`-weighted sum of positive values when `p` is a distribution. -/
lemma wsum_pos {n : ℕ} (p g : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hg : ∀ i, 0 < g i) : 0 < ∑ i, p i * g i := by
  by_contra h
  rw [not_lt] at h
  have hz : ∑ i, p i * g i = 0 :=
    le_antisymm h (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hg i).le)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hg i).le)] at hz
  have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i hi => by
    rcases mul_eq_zero.1 (hz i hi) with h0 | h0
    · exact h0
    · exact absurd h0 (hg i).ne'
  linarith

/-- Pointwise Gibbs-type bound: `p log(p/q) - p f + p log Z ≥ p - q e^f / Z`. -/
lemma dv_term (p q f Z : ℝ) (hp : 0 < p) (hq : 0 < q) (hZ : 0 < Z) :
    p - q * Real.exp f / Z ≤ p * Real.log (p / q) - p * f + p * Real.log Z := by
  have hx : 0 < q * Real.exp f / (Z * p) := by positivity
  have hl := Real.log_le_sub_one_of_pos hx
  have he : Real.log (q * Real.exp f / (Z * p)) =
      Real.log q + f - Real.log Z - Real.log p := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq.ne' (Real.exp_pos f).ne',
      Real.log_mul hZ.ne' hp.ne', Real.log_exp]; ring
  rw [he] at hl
  rw [Real.log_div hp.ne' hq.ne']
  have h1 : p * (Real.log q + f - Real.log Z - Real.log p) ≤
      p * (q * Real.exp f / (Z * p) - 1) := mul_le_mul_of_nonneg_left hl hp.le
  have h2 : p * (q * Real.exp f / (Z * p) - 1) = q * Real.exp f / Z - p := by
    field_simp
  linarith

theorem donsker_varadhan_kl_finite : DonskerVaradhanKLFiniteProp := by
  intro n p q f hp hq hps hqs
  refine ⟨?_, ?_⟩
  · set Z := ∑ i, q i * Real.exp (f i) with hZdef
    have hZ : 0 < Z := wsum_pos q _ (fun i => (hq i).le) hqs fun i => Real.exp_pos _
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      dv_term (p i) (q i) (f i) Z (hp i) (hq i) hZ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← my_sum_div, ← hZdef, div_self hZ.ne', hps, ← Finset.sum_mul, hps] at hsum
    linarith
  · simp only
    have h1 : ∀ i, q i * Real.exp (Real.log (p i / q i)) = p i := fun i => by
      rw [Real.exp_log (div_pos (hp i) (hq i))]; field_simp [(hq i).ne']
    simp only [h1, hps, Real.log_one, sub_zero]

theorem gibbs_posterior_pac_bayes_optimal : GibbsPosteriorPacBayesOptimalProp := by
  intro n q L p β hβ hq hp hqs hps
  simp only
  set Z := ∑ i, q i * Real.exp (-β * L i) with hZdef
  have hZ : 0 < Z := wsum_pos q _ (fun i => (hq i).le) hqs fun i => Real.exp_pos _
  have hst : ∀ i, 0 < q i * Real.exp (-β * L i) / Z := fun i => by
    have := hq i; positivity
  -- log (x / pStar) = log (x / q) + β L + log Z
  have hlog : ∀ i (x : ℝ), 0 < x → Real.log (x / (q i * Real.exp (-β * L i) / Z)) =
      Real.log (x / q i) + β * L i + Real.log Z := by
    intro i x hx
    rw [Real.log_div hx.ne' (hst i).ne', Real.log_div hx.ne' (hq i).ne',
      Real.log_div (by have := hq i; positivity) hZ.ne',
      Real.log_mul (hq i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hdec : ∀ (r : Fin n → ℝ), (∀ i, 0 < r i) → ∑ i, r i = 1 →
      ∑ i, r i * L i + (1 / β) * ∑ i, r i * Real.log (r i / q i) =
        -(1 / β) * Real.log Z + (1 / β) * ∑ i, r i *
          Real.log (r i / (q i * Real.exp (-β * L i) / Z)) := by
    intro r hr hrs
    simp only [fun i => hlog i (r i) (hr i), mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hrs]
    have : ∑ i, r i * (β * L i) = β * ∑ i, r i * L i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; field_simp; ring
  -- Gibbs inequality: KL(p ‖ pStar) ≥ 0
  have hkl : 0 ≤ ∑ i, p i * Real.log (p i / (q i * Real.exp (-β * L i) / Z)) := by
    have hss : ∑ i, q i * Real.exp (-β * L i) / Z = 1 := by
      rw [← my_sum_div, ← hZdef, div_self hZ.ne']
    have : ∀ i, p i - q i * Real.exp (-β * L i) / Z ≤
        p i * Real.log (p i / (q i * Real.exp (-β * L i) / Z)) := fun i => by
      have h := dv_term (p i) (q i * Real.exp (-β * L i) / Z) 0 1 (hp i) (hst i) one_pos
      simpa using h
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
    rw [Finset.sum_sub_distrib, hps, hss] at h
    linarith
  have hpS : ∑ i, q i * Real.exp (-β * L i) / Z = 1 := by
    rw [← my_sum_div, ← hZdef, div_self hZ.ne']
  refine ⟨hdec p hp hps, ?_, ?_⟩
  · rw [hdec p hp hps]
    have : 0 ≤ (1 / β) * ∑ i, p i * Real.log (p i / (q i * Real.exp (-β * L i) / Z)) :=
      mul_nonneg (by positivity) hkl
    linarith
  · rw [hdec _ hst hpS]
    simp only [div_self (hst _).ne', Real.log_one, mul_zero, Finset.sum_const_zero, add_zero]

theorem cramer_rao_finite : CramerRaoFiniteProp := by
  intro n p T s hp hps hs hts
  simp only
  set μ := ∑ i, p i * T i
  have hcov : ∑ i, (Real.sqrt (p i) * (T i - μ)) * (Real.sqrt (p i) * s i) = 1 := by
    have : ∀ i, (Real.sqrt (p i) * (T i - μ)) * (Real.sqrt (p i) * s i) =
        p i * T i * s i - μ * (p i * s i) := fun i => by
      have := Real.mul_self_sqrt (hp i)
      rw [show Real.sqrt (p i) * (T i - μ) * (Real.sqrt (p i) * s i) =
        (Real.sqrt (p i) * Real.sqrt (p i)) * ((T i - μ) * s i) by ring, this]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hts]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i) * (T i - μ)) (fun i => Real.sqrt (p i) * s i)
  rw [hcov] at hcs
  have e1 : ∀ i, (Real.sqrt (p i) * (T i - μ)) ^ 2 = p i * (T i - μ) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have e2 : ∀ i, (Real.sqrt (p i) * s i) ^ 2 = p i * s i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  simp only [e1, e2] at hcs
  linarith

theorem le_cam_tv_bhattacharyya_bounds : LeCamTVBhattacharyyaBoundsProp := by
  intro n p q hp hq hps hqs
  simp only
  have hsq : ∀ i, Real.sqrt (p i * q i) = Real.sqrt (p i) * Real.sqrt (q i) :=
    fun i => Real.sqrt_mul (hp i) _
  refine ⟨?_, ?_⟩
  · -- termwise: p + q ≤ |p - q| + 2 √(pq)
    have ht : ∀ i, p i + q i ≤ |p i - q i| + 2 * Real.sqrt (p i * q i) := fun i => by
      rcases le_total (p i) (q i) with h | h
      · have : p i ≤ Real.sqrt (p i * q i) := by
          have h' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (hp i))
          rwa [Real.sqrt_mul_self (hp i)] at h'
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : q i ≤ Real.sqrt (p i * q i) := by
          have h' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (hq i))
          rwa [Real.sqrt_mul_self (hq i)] at h'
        rw [abs_of_nonneg (by linarith)]; linarith
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ht i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hps, hqs] at h
    linarith
  · set a := fun i => Real.sqrt (p i)
    set b := fun i => Real.sqrt (q i)
    have ha2 : ∀ i, a i ^ 2 = p i := fun i => Real.sq_sqrt (hp i)
    have hb2 : ∀ i, b i ^ 2 = q i := fun i => Real.sq_sqrt (hq i)
    have ha0 : ∀ i, 0 ≤ a i := fun i => Real.sqrt_nonneg _
    have hb0 : ∀ i, 0 ≤ b i := fun i => Real.sqrt_nonneg _
    set BC := ∑ i, Real.sqrt (p i * q i)
    have hBC : BC = ∑ i, a i * b i := Finset.sum_congr rfl fun i _ => hsq i
    have habs : ∀ i, |p i - q i| = |a i - b i| * (a i + b i) := fun i => by
      rw [← ha2, ← hb2, show a i ^ 2 - b i ^ 2 = (a i - b i) * (a i + b i) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (ha0 i) (hb0 i))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => |a i - b i|) (fun i => a i + b i)
    simp only [sq_abs] at hcs
    have s1 : ∑ i, (a i - b i) ^ 2 = 2 - 2 * BC := by
      have : ∀ i, (a i - b i) ^ 2 = p i + q i - 2 * (a i * b i) := fun i => by
        rw [← ha2, ← hb2]; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hps, hqs, hBC]
      ring
    have s2 : ∑ i, (a i + b i) ^ 2 = 2 + 2 * BC := by
      have : ∀ i, (a i + b i) ^ 2 = p i + q i + 2 * (a i * b i) := fun i => by
        rw [← ha2, ← hb2]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hps, hqs, hBC]
      ring
    rw [s1, s2] at hcs
    have hTV : 0 ≤ (1 / 2) * ∑ i, |p i - q i| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hsumeq : ∑ i, |p i - q i| = ∑ i, |a i - b i| * (a i + b i) :=
      Finset.sum_congr rfl fun i _ => habs i
    have hsq2 : ((1 / 2) * ∑ i, |p i - q i|) ^ 2 ≤ 1 - BC ^ 2 := by
      rw [hsumeq, mul_pow]; nlinarith [hcs]
    calc (1 / 2) * ∑ i, |p i - q i| = Real.sqrt (((1 / 2) * ∑ i, |p i - q i|) ^ 2) :=
          (Real.sqrt_sq hTV).symm
      _ ≤ Real.sqrt (1 - BC ^ 2) := Real.sqrt_le_sqrt hsq2

/-- Pointwise: `(√p - √q)² ≤ p log(p/q) + q - p`. -/
lemma hell_term (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * Real.log (p / q) + q - p := by
  have ha := Real.sqrt_pos.2 hp
  have hb := Real.sqrt_pos.2 hq
  set a := Real.sqrt p
  set b := Real.sqrt q
  have hpa : p = a ^ 2 := (Real.sq_sqrt hp.le).symm
  have hqb : q = b ^ 2 := (Real.sq_sqrt hq.le).symm
  have hl : Real.log (p / q) = 2 * Real.log (a / b) := by
    rw [hpa, hqb, ← div_pow, Real.log_pow]; norm_num
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [inv_div] at h1
  have h2 : a ^ 2 * (1 - b / a) = a ^ 2 - a * b := by field_simp
  rw [hl, hpa, hqb]
  have h3 : a ^ 2 * (1 - b / a) ≤ a ^ 2 * Real.log (a / b) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [h2, h3]

theorem hellinger_sq_le_half_kl : HellingerSqLeHalfKLProp := by
  intro n p q hp hq hps hqs
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hell_term (p i) (q i) (hp i) (hq i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hps, hqs] at h
  linarith

theorem cgf_convex_finite : CgfConvexFiniteProp := by
  intro n p X t₁ t₂ lam hp hps hl0 hl1
  set A := ∑ i, p i * Real.exp (t₁ * X i)
  set B := ∑ i, p i * Real.exp (t₂ * X i)
  have hA : 0 < A := wsum_pos p _ hp hps fun i => Real.exp_pos _
  have hB : 0 < B := wsum_pos p _ hp hps fun i => Real.exp_pos _
  set E := Real.exp (lam * Real.log A + (1 - lam) * Real.log B)
  have hterm : ∀ i, Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i) ≤
      (lam * (Real.exp (t₁ * X i) / A) + (1 - lam) * (Real.exp (t₂ * X i) / B)) * E := by
    intro i
    have hc := convexOn_exp.2 (Set.mem_univ (t₁ * X i - Real.log A))
      (Set.mem_univ (t₂ * X i - Real.log B)) hl0 (by linarith : 0 ≤ 1 - lam)
      (by ring : lam + (1 - lam) = 1)
    simp only [smul_eq_mul] at hc
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hA, Real.exp_log hB] at hc
    have hE : 0 < E := Real.exp_pos _
    calc Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i)
        = Real.exp (lam * (t₁ * X i - Real.log A) + (1 - lam) * (t₂ * X i - Real.log B)) * E := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hE.le
  have hsum : ∑ i, p i * Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i) ≤ E := by
    calc ∑ i, p i * Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i)
        ≤ ∑ i, p i * ((lam * (Real.exp (t₁ * X i) / A) +
            (1 - lam) * (Real.exp (t₂ * X i) / B)) * E) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hp i)
      _ = (lam * (A / A) + (1 - lam) * (B / B)) * E := by
          have hx : ∀ i, p i * ((lam * (Real.exp (t₁ * X i) / A) +
              (1 - lam) * (Real.exp (t₂ * X i) / B)) * E) =
              (lam / A * E) * (p i * Real.exp (t₁ * X i)) +
                ((1 - lam) / B * E) * (p i * Real.exp (t₂ * X i)) := fun i => by ring
          rw [Finset.sum_congr rfl fun i _ => hx i, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          field_simp
          ring
      _ = E := by rw [div_self hA.ne', div_self hB.ne']; ring
  have hpos := wsum_pos p (fun i => Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i)) hp hps
    fun i => Real.exp_pos _
  calc _ ≤ Real.log E := Real.log_le_log hpos hsum
    _ = _ := Real.log_exp _

theorem beta_binomial_shrinkage_and_overdispersion :
    BetaBinomialShrinkageAndOverdispersionProp := by
  intro α β k n hα hβ hn hk0 hkn
  simp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_, ?_⟩
  · field_simp; ring
  · intro h1
    have h1' : (1 : ℝ) < n := by exact_mod_cast h1
    have hμ : 0 < 1 - α / (α + β) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hc : 0 < (n : ℝ) * (α / (α + β)) * (1 - α / (α + β)) := by positivity
    exact lt_mul_of_one_lt_right hc ((one_lt_div (by positivity)).2 (by linarith))

theorem gamma_poisson_shrinkage_and_overdispersion :
    GammaPoissonShrinkageAndOverdispersionProp := by
  intro α β s n hα hβ hn hs
  simp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_, ?_, ?_⟩
  · field_simp; ring
  · have : 0 < (α / β) ^ 2 / α := by positivity
    linarith
  · field_simp

#print axioms donsker_varadhan_kl_finite
#print axioms gibbs_posterior_pac_bayes_optimal
#print axioms cramer_rao_finite
#print axioms le_cam_tv_bhattacharyya_bounds
#print axioms hellinger_sq_le_half_kl
#print axioms cgf_convex_finite
#print axioms beta_binomial_shrinkage_and_overdispersion
#print axioms gamma_poisson_shrinkage_and_overdispersion

end CascadeVNext.Phase3BayesianCore

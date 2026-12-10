import CascadeVNext.Phase3AsymptoticsSpec
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cascade vNext Phase 3 Wave 4 — Batch K proofs

Each theorem has exactly the type of its frozen statement in
`CascadeVNext.Phase3AsymptoticsSpec`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3Asymptotics

/-! ## Shared helpers -/

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _x : Ω, c ∂μ = c := by
  simp

/-- Products of two `L²` functions are integrable (via polarization). -/
private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun x => U x * V x) μ := by
  have h1 := (hU.add hV).integrable_sq
  have h2 := hU.integrable_sq
  have h3 := hV.integrable_sq
  have heq : (fun x => U x * V x)
      = fun x => (1 / 2 : ℝ) * (((U + V) x) ^ 2 - U x ^ 2 - V x ^ 2) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [heq]
  exact ((h1.sub h2).sub h3).const_mul _

/-- A real quadratic that is nonnegative everywhere has nonpositive discriminant. -/
private lemma discr_le_of_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  rcases ha.lt_or_eq with ha' | ha'
  · have ht := h (-b / a)
    have hval : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp
      ring
    rw [hval] at ht
    have : b ^ 2 / a ≤ c := by linarith
    rw [div_le_iff₀ ha'] at this
    linarith
  · subst ha'
    by_cases hb : b = 0
    · subst hb
      have := h 0
      simp
    · exfalso
      have ht := h (-(c + 1) / (2 * b))
      have hval : (0 : ℝ) * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c
          = -1 := by
        field_simp
        ring
      rw [hval] at ht
      linarith

/-! ## K1. Normal–Normal posterior variance contraction -/

theorem bernstein_von_mises_normal_variance :
    CascadeVNext.Phase3AsymptoticsSpec.bernstein_von_mises_normal_variance := by
  intro τ₀ τ n hτ₀ hτ hn
  dsimp only
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnτ : 0 < (n : ℝ) * τ := mul_pos hnR hτ
  have hsum : 0 < τ₀ + (n : ℝ) * τ := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hnτ (by linarith)
  · field_simp
    ring

/-! ## K2. Exact frequentist MSE of Normal–Normal Bayes estimator -/

theorem posterior_consistency_normal_mse :
    CascadeVNext.Phase3AsymptoticsSpec.posterior_consistency_normal_mse := by
  intro Ω _ μ _ ybar θ μ₀ τ₀ τ n hτ₀ hτ hn hL2 hmean hvar
  dsimp only
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnτ : 0 < (n : ℝ) * τ := mul_pos hnR hτ
  have hτn : 0 < τ₀ + (n : ℝ) * τ := by linarith
  set T := τ₀ + (n : ℝ) * τ with hT
  have hint1 : Integrable ybar μ := hL2.integrable one_le_two
  have hD1 : Integrable (fun x => ybar x - θ) μ := hint1.sub (integrable_const θ)
  have hD2 : Integrable (fun x => (ybar x - θ) ^ 2) μ :=
    (hL2.sub (memLp_const θ)).integrable_sq
  have hD1v : ∫ x, (ybar x - θ) ∂μ = 0 := by
    rw [integral_sub hint1 (integrable_const θ), hmean, integral_const_prob, sub_self]
  set A : ℝ := τ₀ ^ 2 * (μ₀ - θ) ^ 2 / T ^ 2
  set B : ℝ := 2 * τ₀ * (μ₀ - θ) * ((n : ℝ) * τ) / T ^ 2
  set C : ℝ := ((n : ℝ) * τ) ^ 2 / T ^ 2
  have hpt : (fun x => ((τ₀ * μ₀ + (n : ℝ) * τ * ybar x) / T - θ) ^ 2)
      = fun x => A + (B * (ybar x - θ) + C * (ybar x - θ) ^ 2) := by
    funext x
    simp only [A, B, C]
    field_simp
    ring
  have hBC : Integrable (fun x => B * (ybar x - θ) + C * (ybar x - θ) ^ 2) μ :=
    (hD1.const_mul B).add (hD2.const_mul C)
  rw [hpt, integral_add (integrable_const A) hBC,
    integral_add (hD1.const_mul B) (hD2.const_mul C), integral_const_mul, integral_const_mul,
    hD1v, hvar, integral_const_prob]
  simp only [A, B, C]
  field_simp
  ring

/-! ## K3. Finite-state KL Data Processing Inequality -/

/-- Log-sum inequality for one output column `j`. -/
private lemma kl_column {n : ℕ} (p q k : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hk : ∀ i, 0 ≤ k i)
    (hA : 0 < ∑ i, p i * k i) (hB : 0 < ∑ i, q i * k i) :
    (∑ i, p i * k i) * Real.log ((∑ i, p i * k i) / (∑ i, q i * k i)) ≤
      ∑ i, p i * k i * Real.log (p i / q i) := by
  set A := ∑ i, p i * k i with hAdef
  set B := ∑ i, q i * k i with hBdef
  have hterm : ∀ i, p i * k i - q i * k i * (A / B) ≤
      p i * k i * Real.log (p i / q i) - p i * k i * Real.log (A / B) := by
    intro i
    have hpi := hp i
    have hqi := hq i
    have hr : 0 < q i * A / (p i * B) := by positivity
    have hle := Real.log_le_sub_one_of_pos hr
    have hlog : Real.log (p i / q i) - Real.log (A / B) = - Real.log (q i * A / (p i * B)) := by
      rw [Real.log_div hpi.ne' hqi.ne', Real.log_div hA.ne' hB.ne',
        Real.log_div (by positivity) (by positivity), Real.log_mul hqi.ne' hA.ne',
        Real.log_mul hpi.ne' hB.ne']
      ring
    have hbr : p i - q i * (A / B) ≤ p i * (Real.log (p i / q i) - Real.log (A / B)) := by
      rw [hlog]
      have : p i * (q i * A / (p i * B) - 1) = q i * (A / B) - p i := by
        field_simp
      nlinarith
    have := mul_le_mul_of_nonneg_right hbr (hk i)
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← hAdef, ← hBdef] at hsum
  have hBA : B * (A / B) = A := by field_simp
  linarith

theorem kl_data_processing_finite :
    CascadeVNext.Phase3AsymptoticsSpec.kl_data_processing_finite := by
  intro n m p q K hp hq hK hK1 hpK hqK
  have hcol : ∀ j, (∑ i, p i * K i j) * Real.log ((∑ i, p i * K i j) / (∑ i, q i * K i j)) ≤
      ∑ i, p i * K i j * Real.log (p i / q i) := fun j =>
    kl_column p q (fun i => K i j) hp hq (fun i => hK i j) (hpK j) (hqK j)
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcol j)).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have : ∀ j, p i * K i j * Real.log (p i / q i) = K i j * (p i * Real.log (p i / q i)) := by
    intro j; ring
  simp_rw [this]
  rw [← Finset.sum_mul, hK1 i, one_mul]

/-! ## K4. Finite-state TV Data Processing Inequality -/

theorem tv_data_processing_finite :
    CascadeVNext.Phase3AsymptoticsSpec.tv_data_processing_finite := by
  intro n m p q K hK hK1
  have hcol : ∀ j, |(∑ i, p i * K i j) - (∑ i, q i * K i j)| ≤ ∑ i, |p i - q i| * K i j := by
    intro j
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, abs_mul, abs_of_nonneg (hK i j)]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcol j)
  have heq : ∑ j, ∑ i, |p i - q i| * K i j = ∑ i, |p i - q i| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hK1 i, mul_one]
  rw [heq] at hsum
  linarith

/-! ## K5. Covariance Cauchy–Schwarz inequality in L²(μ) -/

private lemma integral_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    (∫ x, U x * V x ∂μ) ^ 2 ≤ (∫ x, U x ^ 2 ∂μ) * (∫ x, V x ^ 2 ∂μ) := by
  have hUU := hU.integrable_sq
  have hVV := hV.integrable_sq
  have hUV := integrable_mul_of_memLp_two hU hV
  apply discr_le_of_nonneg (integral_nonneg (fun x => sq_nonneg (U x)))
  intro t
  have hpt : (fun x => (t * U x + V x) ^ 2)
      = fun x => t ^ 2 * U x ^ 2 + ((2 * t) * (U x * V x) + V x ^ 2) := by
    funext x; ring
  have hnn : 0 ≤ ∫ x, (t * U x + V x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hS : Integrable (fun x => (2 * t) * (U x * V x) + V x ^ 2) μ :=
    (hUV.const_mul _).add hVV
  rw [hpt, integral_add (hUU.const_mul _) hS,
    integral_add (hUV.const_mul _) hVV, integral_const_mul, integral_const_mul] at hnn
  linarith

theorem cauchy_schwarz_cov_bound :
    CascadeVNext.Phase3AsymptoticsSpec.cauchy_schwarz_cov_bound := by
  intro Ω _ μ _ X Y hX hY
  dsimp only
  exact integral_cs (hX.sub (memLp_const _)) (hY.sub (memLp_const _))

/-! ## K6. Variance of a sum of pairwise uncorrelated L² random variables -/

theorem variance_sum_uncorrelated :
    CascadeVNext.Phase3AsymptoticsSpec.variance_sum_uncorrelated := by
  intro Ω _ μ _ n X hX
  dsimp only
  intro hunc
  set m : Fin n → ℝ := fun i => ∫ x, X i x ∂μ with hm
  have hU : ∀ i, MemLp (fun x => X i x - m i) 2 μ := fun i => (hX i).sub (memLp_const _)
  have hUV : ∀ i j, Integrable (fun x => (X i x - m i) * (X j x - m j)) μ :=
    fun i j => integrable_mul_of_memLp_two (hU i) (hU j)
  have hpt : (fun x => ((∑ i, X i x) - (∑ i, m i)) ^ 2)
      = fun x => ∑ i, ∑ j, (X i x - m i) * (X j x - m j) := by
    funext x
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  rw [hpt, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hUV i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hUV i j)]
  rw [Finset.sum_eq_single i (fun j _ hji => hunc i j (Ne.symm hji))
    (fun h => absurd (Finset.mem_univ i) h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [sq])

/-! ## K7. Popoviciu's variance bound -/

theorem popoviciu_variance_bound :
    CascadeVNext.Phase3AsymptoticsSpec.popoviciu_variance_bound := by
  intro Ω _ μ _ X a b hab hXm hXab
  dsimp only
  set m := ∫ x, X x ∂μ with hmdef
  have hXL : MemLp X 1 μ :=
    memLp_of_bounded (a := a) (b := b) (Filter.Eventually.of_forall hXab)
      hXm.aestronglyMeasurable 1
  have hXint : Integrable X μ := memLp_one_iff_integrable.mp hXL
  have hX2 : MemLp X 2 μ :=
    memLp_of_bounded (a := a) (b := b) (Filter.Eventually.of_forall hXab)
      hXm.aestronglyMeasurable 2
  have hL : Integrable (fun x => (X x - m) ^ 2) μ := (hX2.sub (memLp_const m)).integrable_sq
  have hR : Integrable (fun x => (a + b - 2 * m) * X x + (m ^ 2 - a * b)) μ :=
    (hXint.const_mul _).add (integrable_const _)
  have hpt : ∀ x, (X x - m) ^ 2 ≤ (a + b - 2 * m) * X x + (m ^ 2 - a * b) := by
    intro x
    obtain ⟨h1, h2⟩ := hXab x
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hmono := integral_mono hL hR hpt
  rw [integral_add (hXint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_prob, ← hmdef] at hmono
  nlinarith [sq_nonneg (m - (a + b) / 2)]

/-! ## K8. Dirichlet marginal variance bounds and sum identity -/

theorem dirichlet_marginal_variance_sum :
    CascadeVNext.Phase3AsymptoticsSpec.dirichlet_marginal_variance_sum := by
  intro K α hK hα
  dsimp only
  set α₀ : ℝ := ∑ k, α k with hα₀
  have hα₀pos : 0 < α₀ :=
    Finset.sum_pos (fun k _ => hα k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hden : 0 < α₀ + 1 := by linarith
  have hp0 : ∀ k, 0 ≤ α k / α₀ := fun k => (div_pos (hα k) hα₀pos).le
  have hp1 : ∀ k, α k / α₀ ≤ 1 := by
    intro k
    rw [div_le_one hα₀pos]
    exact Finset.single_le_sum (fun j _ => (hα j).le) (Finset.mem_univ k)
  have hpsum : ∑ k, α k / α₀ = 1 := by
    rw [← Finset.sum_div, ← hα₀, div_self hα₀pos.ne']
  have hsumv : ∑ k, α k / α₀ * (1 - α k / α₀) / (α₀ + 1)
      = (1 - ∑ k, (α k / α₀) ^ 2) / (α₀ + 1) := by
    rw [← Finset.sum_div]
    congr 1
    have : ∀ k, α k / α₀ * (1 - α k / α₀) = α k / α₀ - (α k / α₀) ^ 2 := fun k => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, hpsum]
  refine ⟨?_, hsumv, ?_⟩
  · intro k
    have h0 := hp0 k
    have h1 := hp1 k
    constructor
    · exact div_nonneg (mul_nonneg h0 (by linarith)) hden.le
    · rw [div_le_div_iff₀ hden (by positivity)]
      nlinarith [sq_nonneg (α k / α₀ - 1 / 2)]
  · rw [hsumv]
    apply div_le_div_of_nonneg_right _ hden.le
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => α k / α₀)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    rw [hpsum] at hcs
    have : 1 / (K : ℝ) ≤ ∑ k, (α k / α₀) ^ 2 := by
      rw [div_le_iff₀ hKR]
      linarith
    linarith

end CascadeVNext.Phase3Asymptotics

#print axioms CascadeVNext.Phase3Asymptotics.bernstein_von_mises_normal_variance
#print axioms CascadeVNext.Phase3Asymptotics.posterior_consistency_normal_mse
#print axioms CascadeVNext.Phase3Asymptotics.kl_data_processing_finite
#print axioms CascadeVNext.Phase3Asymptotics.tv_data_processing_finite
#print axioms CascadeVNext.Phase3Asymptotics.cauchy_schwarz_cov_bound
#print axioms CascadeVNext.Phase3Asymptotics.variance_sum_uncorrelated
#print axioms CascadeVNext.Phase3Asymptotics.popoviciu_variance_bound
#print axioms CascadeVNext.Phase3Asymptotics.dirichlet_marginal_variance_sum

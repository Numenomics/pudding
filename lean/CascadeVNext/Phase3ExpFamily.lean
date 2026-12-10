import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import CascadeVNext.Phase3ExpFamilySpec

/-!
# Cascade vNext Phase 3 Wave 2 — Batch E: exponential families, Fisher information,
# concentration and Rényi monotonicity

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3ExpFamilySpec`.

* **E1** differentiates the log-partition and the mean of a finite exponential family:
  `A' = E[T]`, `(E[T])' = Var[T] ≥ 0`.
* **E2** expands `log(p₁/p₂)` and applies Gibbs' inequality (`log u ≤ u - 1`).
* **E3** applies finite Cauchy–Schwarz to `dp/√p` and `√p·(T - θ)`.
* **E4/E5** use Markov's inequality on `(X - m)²` and `exp(λX)`.
* **E6/E7** use `ConvexOn.map_sum_le` and `Real.geom_mean_le_arith_mean_weighted`.
* **E8** uses the tangent-line bound for concave `log` at `R = ∫ p²/q ≥ 1`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open CascadeVNext.Phase3ExpFamilySpec
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## Helper: Markov's inequality with a real-valued integral -/

/-- For a nonnegative integrable `f` and `ε > 0`, `μ.real {ε ≤ f} ≤ (∫ f) / ε`. -/
lemma measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (ε : ℝ)
    (hf : Integrable f μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hε : 0 < ε) :
    μ.real {x | ε ≤ f x} ≤ (∫ x, f x ∂μ) / ε := by
  have hfae : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hf.aemeasurable.ennreal_ofReal
  have hεpos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hεne : ENNReal.ofReal ε ≠ 0 := ne_of_gt hεpos
  have hmark := MeasureTheory.meas_ge_le_lintegral_div hfae hεne (by simp : ENNReal.ofReal ε ≠ ⊤)
  have hsubset : {x | ε ≤ f x} ⊆ {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (f x)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∫ x, f x ∂μ) := by
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf (ae_of_all μ hf_nonneg)).symm
  have htop : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal ε ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.div_ne_top (by simp) hεne
  calc
    μ.real {x | ε ≤ f x} ≤ μ.real {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (f x)} :=
      MeasureTheory.measureReal_mono hsubset
    _ = (μ {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (f x)}).toReal := by
      rw [MeasureTheory.Measure.real_def]
    _ ≤ ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono htop hmark
    _ = ((ENNReal.ofReal (∫ x, f x ∂μ)) / (ENNReal.ofReal ε)).toReal := by rw [hlin]
    _ = (ENNReal.ofReal (∫ x, f x ∂μ)).toReal / (ENNReal.ofReal ε).toReal := by
      rw [ENNReal.toReal_div]
    _ = (∫ x, f x ∂μ) / ε := by
      rw [ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)]
      rw [ENNReal.toReal_ofReal (le_of_lt hε)]

/-! ## E1. Exponential family log-partition derivatives -/

theorem exp_family_log_partition_deriv :
    CascadeVNext.Phase3ExpFamilySpec.exp_family_log_partition_deriv := by
  intro n h T η hh hex
  let Z : ℝ → ℝ := fun e => ∑ i, h i * Real.exp (e * T i)
  let m : ℝ := ∑ i, expFamProb h T η i * T i
  let v : ℝ := ∑ i, expFamProb h T η i * (T i - m) ^ 2
  change HasDerivAt (logPart h T) m η ∧
    HasDerivAt (fun e => ∑ i, expFamProb h T e i * T i) v η ∧ 0 ≤ v
  have hZpos (e : ℝ) : 0 < Z e := by
    rcases hex with ⟨i, hi⟩
    dsimp [Z]
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hh j) (le_of_lt (Real.exp_pos (e * T j))))
      ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos (e * T i))⟩
  have hnumderiv (i : Fin n) (e : ℝ) :
      HasDerivAt (fun y : ℝ => h i * Real.exp (y * T i))
        (h i * Real.exp (e * T i) * T i) e := by
    have hlin : HasDerivAt (fun y : ℝ => y * T i) (T i) e := by
      simpa using (hasDerivAt_id e).mul_const (T i)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (y * T i))
        (Real.exp (e * T i) * T i) e := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (e * T i)).comp e hlin
    simpa [mul_assoc] using (HasDerivAt.const_mul (h i) hexp)
  have hZderiv (e : ℝ) : HasDerivAt Z
      (∑ i, h i * Real.exp (e * T i) * T i) e := by
    dsimp [Z]
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro i hi
    exact hnumderiv i e
  have hm : (∑ i, h i * Real.exp (η * T i) * T i) / Z η = m := by
    dsimp [m, expFamProb, Z]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hlogderiv : HasDerivAt (logPart h T) m η := by
    have h' : HasDerivAt (fun y : ℝ => Real.log (Z y)) m η := by
      rw [← hm]
      exact (hZderiv η).log (ne_of_gt (hZpos η))
    change HasDerivAt (fun y : ℝ => Real.log (Z y)) m η
    exact h'
  have hp_sum : (∑ i, expFamProb h T η i) = 1 := by
    dsimp [expFamProb]
    have hne : (∑ j, h j * Real.exp (η * T j)) ≠ 0 := by
      simpa [Z] using (ne_of_gt (hZpos η))
    rw [← Finset.sum_div]
    field_simp [hne]
  have hp_nonneg (i : Fin n) : 0 ≤ expFamProb h T η i := by
    dsimp [expFamProb]
    exact div_nonneg (mul_nonneg (hh i) (le_of_lt (Real.exp_pos (η * T i))))
      (le_of_lt (hZpos η))
  have hp_deriv (i : Fin n) : HasDerivAt (fun e => expFamProb h T e i)
      (expFamProb h T η i * (T i - m)) η := by
    have hq := (hnumderiv i η).div (hZderiv η) (ne_of_gt (hZpos η))
    have hder :
        ((h i * Real.exp (η * T i) * T i) * Z η -
            (h i * Real.exp (η * T i)) * (∑ j, h j * Real.exp (η * T j) * T j)) /
            (Z η) ^ 2 = expFamProb h T η i * (T i - m) := by
      have hsumne : (∑ j, h j * Real.exp (η * T j)) ≠ 0 := by
        simpa [Z] using (ne_of_gt (hZpos η))
      dsimp [expFamProb, Z]
      rw [show m = (∑ j, h j * Real.exp (η * T j) * T j) /
          (∑ j, h j * Real.exp (η * T j)) by simpa [Z] using hm.symm]
      field_simp [hsumne]
    change HasDerivAt ((fun y : ℝ => h i * Real.exp (y * T i)) /
        (fun e : ℝ => ∑ j, h j * Real.exp (e * T j)))
        (expFamProb h T η i * (T i - m)) η
    rw [← hder]
    exact hq
  have hMderiv : HasDerivAt (fun e => ∑ i, expFamProb h T e i * T i)
      (∑ i, expFamProb h T η i * (T i - m) * T i) η := by
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro i hi
    simpa [mul_assoc] using (hp_deriv i).mul_const (T i)
  have hsumzero : (∑ i, expFamProb h T η i * (T i - m)) = 0 := by
    calc
      (∑ i, expFamProb h T η i * (T i - m))
          = ∑ i, (expFamProb h T η i * T i - expFamProb h T η i * m) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, expFamProb h T η i * T i) - (∑ i, expFamProb h T η i) * m := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = m - 1 * m := by rw [hp_sum]
      _ = 0 := by ring
  have hv_eq : (∑ i, expFamProb h T η i * (T i - m) * T i) = v := by
    calc
      (∑ i, expFamProb h T η i * (T i - m) * T i)
          = ∑ i, (expFamProb h T η i * (T i - m) ^ 2 +
              m * (expFamProb h T η i * (T i - m))) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
      _ = (∑ i, expFamProb h T η i * (T i - m) ^ 2) +
              m * (∑ i, expFamProb h T η i * (T i - m)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = v := by rw [hsumzero]; simp [v]
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hp_nonneg i) (sq_nonneg (T i - m))
  constructor
  · exact hlogderiv
  · constructor
    · rw [hv_eq] at hMderiv
      exact hMderiv
    · exact hv_nonneg

/-! ## E2. Exponential family KL = Bregman divergence of log-partition -/

theorem exp_family_kl_bregman :
    CascadeVNext.Phase3ExpFamilySpec.exp_family_kl_bregman := by
  intro n h T η₁ η₂ hh hn
  let Z : ℝ → ℝ := fun e => ∑ i, h i * Real.exp (e * T i)
  let S₁ : ℝ := ∑ i, h i * Real.exp (η₁ * T i)
  let S₂ : ℝ := ∑ i, h i * Real.exp (η₂ * T i)
  let p1 : Fin n → ℝ := fun i => expFamProb h T η₁ i
  let p2 : Fin n → ℝ := fun i => expFamProb h T η₂ i
  let m1 : ℝ := ∑ i, p1 i * T i
  change (∑ i, p1 i * Real.log (p1 i / p2 i)) =
      logPart h T η₂ - logPart h T η₁ - m1 * (η₂ - η₁) ∧
    0 ≤ logPart h T η₂ - logPart h T η₁ - m1 * (η₂ - η₁)
  have hZpos (e : ℝ) : 0 < Z e := by
    dsimp [Z]
    apply Finset.sum_pos
    · intro i hi
      exact mul_pos (hh i) (Real.exp_pos (e * T i))
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS₁pos : 0 < S₁ := by simpa [S₁, Z] using hZpos η₁
  have hS₂pos : 0 < S₂ := by simpa [S₂, Z] using hZpos η₂
  have hp1pos (i : Fin n) : 0 < p1 i := by
    dsimp [p1, expFamProb]
    exact div_pos (mul_pos (hh i) (Real.exp_pos (η₁ * T i))) hS₁pos
  have hp2pos (i : Fin n) : 0 < p2 i := by
    dsimp [p2, expFamProb]
    exact div_pos (mul_pos (hh i) (Real.exp_pos (η₂ * T i))) hS₂pos
  have hp1sum : (∑ i, p1 i) = 1 := by
    dsimp [p1, expFamProb]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS₁pos)
  have hp2sum : (∑ i, p2 i) = 1 := by
    dsimp [p2, expFamProb]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS₂pos)
  have hlog (i : Fin n) :
      Real.log (p1 i / p2 i) = (η₁ - η₂) * T i + logPart h T η₂ - logPart h T η₁ := by
    have hratio : p1 i / p2 i = Real.exp ((η₁ - η₂) * T i) * (S₂ / S₁) := by
      dsimp [p1, p2, expFamProb]
      change (h i * Real.exp (η₁ * T i) / S₁) /
          (h i * Real.exp (η₂ * T i) / S₂) =
          Real.exp ((η₁ - η₂) * T i) * (S₂ / S₁)
      calc
        (h i * Real.exp (η₁ * T i) / S₁) / (h i * Real.exp (η₂ * T i) / S₂)
            = (Real.exp (η₁ * T i) / Real.exp (η₂ * T i)) * (S₂ / S₁) := by
                field_simp [ne_of_gt (hh i), ne_of_gt hS₁pos, ne_of_gt hS₂pos,
                  Real.exp_ne_zero]
        _ = Real.exp ((η₁ - η₂) * T i) * (S₂ / S₁) := by
                rw [← Real.exp_sub]
                congr 2
                ring
    rw [hratio]
    rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (div_pos hS₂pos hS₁pos))]
    rw [Real.log_exp]
    rw [Real.log_div (ne_of_gt hS₂pos) (ne_of_gt hS₁pos)]
    dsimp [logPart, Z, S₁, S₂]
    ring
  have hsumlog : (∑ i, p1 i * Real.log (p1 i / p2 i)) =
      (η₁ - η₂) * m1 + (logPart h T η₂ - logPart h T η₁) * (∑ i, p1 i) := by
    calc
      (∑ i, p1 i * Real.log (p1 i / p2 i))
          = ∑ i, p1 i * ((η₁ - η₂) * T i + (logPart h T η₂ - logPart h T η₁)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hlog i]
              ring
      _ = ∑ i, (p1 i * T i * (η₁ - η₂) +
              p1 i * (logPart h T η₂ - logPart h T η₁)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, p1 i * T i) * (η₁ - η₂) +
              (∑ i, p1 i) * (logPart h T η₂ - logPart h T η₁) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      _ = m1 * (η₁ - η₂) +
              (∑ i, p1 i) * (logPart h T η₂ - logPart h T η₁) := by rfl
      _ = (η₁ - η₂) * m1 +
              (logPart h T η₂ - logPart h T η₁) * (∑ i, p1 i) := by ring
  have hKL_eq : (∑ i, p1 i * Real.log (p1 i / p2 i)) =
      logPart h T η₂ - logPart h T η₁ - m1 * (η₂ - η₁) := by
    rw [hsumlog, hp1sum, mul_one]
    ring
  have hlogneg (i : Fin n) : Real.log (p1 i / p2 i) = -Real.log (p2 i / p1 i) := by
    rw [Real.log_div (ne_of_gt (hp1pos i)) (ne_of_gt (hp2pos i))]
    rw [Real.log_div (ne_of_gt (hp2pos i)) (ne_of_gt (hp1pos i))]
    ring
  have hKL_nonneg : 0 ≤ ∑ i, p1 i * Real.log (p1 i / p2 i) := by
    have hle : (∑ i, p1 i * Real.log (p2 i / p1 i)) ≤ 0 := by
      calc
        (∑ i, p1 i * Real.log (p2 i / p1 i))
            ≤ ∑ i, p1 i * (p2 i / p1 i - 1) := by
                apply Finset.sum_le_sum
                intro i hi
                exact mul_le_mul_of_nonneg_left
                  (Real.log_le_sub_one_of_pos (div_pos (hp2pos i) (hp1pos i)))
                  (le_of_lt (hp1pos i))
        _ = ∑ i, (p2 i - p1 i) := by
                apply Finset.sum_congr rfl
                intro i hi
                field_simp [ne_of_gt (hp1pos i)]
        _ = (∑ i, p2 i) - (∑ i, p1 i) := by
                simp [Finset.sum_sub_distrib]
        _ = 0 := by rw [hp2sum, hp1sum]; ring
    have hrewrite : (∑ i, p1 i * Real.log (p1 i / p2 i)) =
        -(∑ i, p1 i * Real.log (p2 i / p1 i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hlogneg i]
      ring
    rw [hrewrite]
    linarith
  constructor
  · exact hKL_eq
  · rw [← hKL_eq]
    exact hKL_nonneg

/-! ## E3. Finite-state Cramér–Rao lower bound -/

theorem cramer_rao_finite_score :
    CascadeVNext.Phase3ExpFamilySpec.cramer_rao_finite_score := by
  intro n p dp T θ hp hpsum hdp hmean hdpT
  let info : ℝ := ∑ i, dp i ^ 2 / p i
  let varT : ℝ := ∑ i, p i * (T i - θ) ^ 2
  change 0 < info ∧ 1 / info ≤ varT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => dp i / Real.sqrt (p i))
    (fun i : Fin n => Real.sqrt (p i) * (T i - θ))
  have hlhs : (∑ i, (dp i / Real.sqrt (p i)) * (Real.sqrt (p i) * (T i - θ))) = 1 := by
    calc
      (∑ i, (dp i / Real.sqrt (p i)) * (Real.sqrt (p i) * (T i - θ)))
          = ∑ i, dp i * (T i - θ) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hsne : Real.sqrt (p i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hp i))
              field_simp [hsne]
      _ = ∑ i, (dp i * T i - dp i * θ) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, dp i * T i) - (∑ i, dp i) * θ := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 := by rw [hdpT, hdp, zero_mul, sub_zero]
  have hf2 : (∑ i, (dp i / Real.sqrt (p i)) ^ 2) = info := by
    dsimp [info]
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (le_of_lt (hp i))]
  have hg2 : (∑ i, (Real.sqrt (p i) * (T i - θ)) ^ 2) = varT := by
    dsimp [varT]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hp i))]
  have hmain : 1 ≤ info * varT := by
    rw [hlhs, hf2, hg2] at hcs
    norm_num at hcs
    exact hcs
  have hdp_nonzero : ∃ i, dp i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : (∑ i, dp i * T i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h i]
      simp
    linarith
  have hinfo_pos : 0 < info := by
    dsimp [info]
    apply Finset.sum_pos'
    · intro i hi
      exact div_nonneg (sq_nonneg (dp i)) (le_of_lt (hp i))
    · rcases hdp_nonzero with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, div_pos (sq_pos_of_ne_zero hi) (hp i)⟩
  constructor
  · exact hinfo_pos
  · rw [div_le_iff₀ hinfo_pos, mul_comm varT info]
    exact hmain

/-! ## E4. Chebyshev's inequality on a probability space -/

theorem chebyshev_inequality_prob :
    CascadeVNext.Phase3ExpFamilySpec.chebyshev_inequality_prob := by
  intro Ω _ μ _ X t hX hXLp ht
  dsimp
  let m : ℝ := ∫ x, X x ∂μ
  change μ.real {x | t ≤ |X x - m|} ≤ (∫ x, (X x - m) ^ 2 ∂μ) / t ^ 2
  have hY : MemLp (fun x => X x - m) 2 μ := by
    convert hXLp.sub (memLp_const m : MemLp (fun _ : Ω => m) 2 μ) using 1
  have hYsqint : Integrable (fun x => (X x - m) ^ 2) μ := by
    have h := hY.integrable_mul hY
    rw [show (fun x => (X x - m) ^ 2) =
        (fun x => X x - m) * (fun x => X x - m) by
          funext x
          simp [pow_two]]
    exact h
  have hset : {x | t ≤ |X x - m|} = {x | t ^ 2 ≤ (X x - m) ^ 2} := by
    ext x
    change (t ≤ |X x - m|) ↔ (t ^ 2 ≤ (X x - m) ^ 2)
    rw [← sq_abs (X x - m)]
    rw [sq_le_sq]
    simp [abs_of_pos ht]
  rw [hset]
  exact measureReal_ge_le_integral_div μ (fun x => (X x - m) ^ 2) (t ^ 2)
    hYsqint (fun x => sq_nonneg (X x - m)) (sq_pos_of_pos ht)

/-! ## E5. Exponential Chernoff MGF tail bound -/

theorem chernoff_mgf_bound :
    CascadeVNext.Phase3ExpFamilySpec.chernoff_mgf_bound := by
  intro Ω _ μ _ X t lam hX hlam hInt
  have hsubset : {x | t ≤ X x} ⊆ {x | Real.exp (lam * t) ≤ Real.exp (lam * X x)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (le_of_lt hlam))
  have hmark := measureReal_ge_le_integral_div μ (fun x => Real.exp (lam * X x))
    (Real.exp (lam * t)) hInt (fun x => le_of_lt (Real.exp_pos (lam * X x)))
    (Real.exp_pos (lam * t))
  calc
    μ.real {x | t ≤ X x} ≤ μ.real {x | Real.exp (lam * t) ≤ Real.exp (lam * X x)} :=
      MeasureTheory.measureReal_mono hsubset
    _ ≤ (∫ x, Real.exp (lam * X x) ∂μ) / Real.exp (lam * t) := hmark
    _ = Real.exp (-(lam * t)) * (∫ x, Real.exp (lam * X x) ∂μ) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring

/-! ## E6. Finite discrete Jensen's inequality -/

theorem jensen_convex_finite :
    CascadeVNext.Phase3ExpFamilySpec.jensen_convex_finite := by
  intro n s f w x hf hw hw1 hx
  simpa [smul_eq_mul] using
    (hf.map_sum_le (t := Finset.univ) (w := w) (p := x)
      (by intro i hi; exact hw i) hw1 (by intro i hi; exact hx i))

/-! ## E7. Weighted AM–GM inequality -/

theorem am_gm_weighted_finite :
    CascadeVNext.Phase3ExpFamilySpec.am_gm_weighted_finite := by
  intro n w x hw hw1 hx
  simpa using
    (Real.geom_mean_le_arith_mean_weighted Finset.univ w x
      (by intro i hi; exact hw i) hw1 (by intro i hi; exact le_of_lt (hx i)))

/-! ## E8. KL bounded by Rényi order-2 divergence -/

theorem renyi_monotone_order_2_kl :
    CascadeVNext.Phase3ExpFamilySpec.renyi_monotone_order_2_kl := by
  intro Ω _ μ p q hp hq hpint hqint hp1 hq1 hKLint hRint
  let R : ℝ := ∫ x, p x ^ 2 / q x ∂μ
  change (∫ x, p x * Real.log (p x / q x) ∂μ) ≤ Real.log R
  have hRge1 : 1 ≤ R := by
    have hnonneg : 0 ≤ ∫ x, (p x - q x) ^ 2 / q x ∂μ :=
      integral_nonneg (fun x => div_nonneg (sq_nonneg (p x - q x)) (le_of_lt (hq x)))
    have hint : Integrable (fun x => (p x - q x) ^ 2 / q x) μ := by
      have hri : Integrable (fun x => p x ^ 2 / q x - 2 * p x + q x) μ :=
        (hRint.sub (hpint.const_mul 2)).add hqint
      refine hri.congr ?_
      filter_upwards with x
      field_simp [ne_of_gt (hq x)]
      ring
    have heq : (∫ x, (p x - q x) ^ 2 / q x ∂μ) =
        R - 2 * (∫ x, p x ∂μ) + (∫ x, q x ∂μ) := by
      rw [integral_congr_ae (show (fun x => (p x - q x) ^ 2 / q x) =ᵐ[μ]
          (fun x => p x ^ 2 / q x - 2 * p x + q x) by
            filter_upwards with x
            field_simp [ne_of_gt (hq x)]
            ring)]
      rw [show (fun x => p x ^ 2 / q x - 2 * p x + q x) =
          (fun x => p x ^ 2 / q x - 2 * p x) + (fun x => q x) by
            funext x
            rfl]
      change (∫ a, ((fun x => p x ^ 2 / q x) - (fun x => 2 * p x)) a + q a ∂μ) =
        R - 2 * (∫ x, p x ∂μ) + (∫ x, q x ∂μ)
      rw [integral_add (hRint.sub (hpint.const_mul 2)) hqint]
      change (∫ a, p a ^ 2 / q a - 2 * p a ∂μ) + (∫ a, q a ∂μ) =
        R - 2 * (∫ x, p x ∂μ) + (∫ x, q x ∂μ)
      rw [integral_sub hRint (hpint.const_mul 2)]
      rw [integral_const_mul]
    rw [heq, hp1, hq1] at hnonneg
    nlinarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRge1
  have htangent (x : Ω) :
      Real.log (p x / q x) ≤ Real.log R + (p x / q x - R) / R := by
    have hy : 0 < p x / q x := div_pos (hp x) (hq x)
    have h := Real.log_le_sub_one_of_pos (div_pos hy hRpos)
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hRpos)] at h
    have halg : (p x / q x) / R - 1 = (p x / q x - R) / R := by
      field_simp [ne_of_gt hRpos]
    rw [halg] at h
    linarith
  have hpoint (x : Ω) :
      p x * Real.log (p x / q x) ≤
        Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x) := by
    calc
      p x * Real.log (p x / q x)
          ≤ p x * (Real.log R + (p x / q x - R) / R) :=
            mul_le_mul_of_nonneg_left (htangent x) (le_of_lt (hp x))
      _ = Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x) := by
            field_simp [ne_of_gt (hq x), ne_of_gt hRpos]
  have hrightint : Integrable
      (fun x => Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x)) μ :=
    (hpint.const_mul (Real.log R)).add
      ((hRint.sub (hpint.const_mul R)).const_mul (1 / R))
  have hineq : (∫ x, p x * Real.log (p x / q x) ∂μ) ≤
      ∫ x, (Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x)) ∂μ :=
    integral_mono_ae hKLint hrightint (ae_of_all μ hpoint)
  have hRdef : (∫ x, p x ^ 2 / q x ∂μ) = R := rfl
  have hright_eq :
      (∫ x, (Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x)) ∂μ) =
        Real.log R := by
    change (∫ a, Real.log R * p a +
        (1 / R) * (((fun x => p x ^ 2 / q x) - (fun x => R * p x)) a) ∂μ) =
      Real.log R
    rw [integral_add (hpint.const_mul (Real.log R))
      ((hRint.sub (hpint.const_mul R)).const_mul (1 / R))]
    rw [integral_const_mul, integral_const_mul]
    change Real.log R * (∫ a, p a ∂μ) +
        (1 / R) * (∫ a, p a ^ 2 / q a - R * p a ∂μ) = Real.log R
    rw [integral_sub hRint (hpint.const_mul R)]
    rw [integral_const_mul]
    rw [hp1, hRdef]
    field_simp [ne_of_gt hRpos]
    ring
  calc
    (∫ x, p x * Real.log (p x / q x) ∂μ)
        ≤ ∫ x, (Real.log R * p x + (1 / R) * (p x ^ 2 / q x - R * p x)) ∂μ := hineq
    _ = Real.log R := hright_eq

#print axioms exp_family_log_partition_deriv
#print axioms exp_family_kl_bregman
#print axioms cramer_rao_finite_score
#print axioms chebyshev_inequality_prob
#print axioms chernoff_mgf_bound
#print axioms jensen_convex_finite
#print axioms am_gm_weighted_finite
#print axioms renyi_monotone_order_2_kl

end CascadeVNext

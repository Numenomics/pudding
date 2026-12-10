/-
  Cascade vNext — Phase 3 Wave 6 Batch Q proofs (Q1–Q8).
  Proves the frozen props of `CascadeVNext.Phase3ConcentrationSpec`.
-/

import CascadeVNext.Phase3ConcentrationSpec
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace CascadeVNext.Phase3Concentration

open scoped BigOperators
open CascadeVNext.Phase3ConcentrationSpec

/-! ## Helpers -/

/-- Finite Jensen inequality for `log`, with the weighted mean named `S`. -/
private lemma log_jensen_aux {n : ℕ} (p y : Fin n → ℝ) (S : ℝ)
    (hSdef : ∑ i, p i * y i = S) (hS : 0 < S)
    (hp : ∀ i, 0 < p i) (hy : ∀ i, 0 < y i) (h1 : ∑ i, p i = 1) :
    ∑ i, p i * Real.log (y i) ≤ Real.log S := by
  have key : ∀ i, p i * Real.log (y i / S) ≤ p i * (y i / S - 1) := fun i =>
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hy i) hS)) (hp i).le
  have e1 : ∀ i, p i * Real.log (y i / S) = p i * Real.log (y i) - p i * Real.log S := by
    intro i; rw [Real.log_div (hy i).ne' hS.ne']; ring
  have e2 : ∀ i, p i * (y i / S - 1) = p i * y i * S⁻¹ - p i := by intro i; ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [e1, e2] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    h1, hSdef, mul_inv_cancel₀ hS.ne'] at hsum
  linarith

private lemma log_jensen {n : ℕ} (p y : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hy : ∀ i, 0 < y i) (h1 : ∑ i, p i = 1) :
    ∑ i, p i * Real.log (y i) ≤ Real.log (∑ i, p i * y i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact log_jensen_aux p y _ rfl
    (Finset.sum_pos (fun i _ => mul_pos (hp i) (hy i)) hne) hp hy h1

private lemma logsum_aux {n : ℕ} (a b : Fin n → ℝ) (A B : ℝ)
    (hAdef : ∑ i, a i = A) (hBdef : ∑ i, b i = B) (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    A * Real.log (A / B) ≤ ∑ i, a i * Real.log (a i / b i) := by
  have key : ∀ i, a i * Real.log (b i * A / (a i * B)) ≤ a i * (b i * A / (a i * B) - 1) :=
    fun i => mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hb i) hA) (mul_pos (ha i) hB))) (ha i).le
  have e1 : ∀ i, a i * Real.log (b i * A / (a i * B)) =
      a i * Real.log (A / B) - a i * Real.log (a i / b i) := by
    intro i
    rw [Real.log_div (mul_pos (hb i) hA).ne' (mul_pos (ha i) hB).ne',
      Real.log_mul (hb i).ne' hA.ne', Real.log_mul (ha i).ne' hB.ne',
      Real.log_div hA.ne' hB.ne', Real.log_div (ha i).ne' (hb i).ne']
    ring
  have e2 : ∀ i, a i * (b i * A / (a i * B) - 1) = b i * (A / B) - a i := by
    intro i
    have h1 := (ha i).ne'
    have h2 := hB.ne'
    field_simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [e1, e2] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hAdef, hBdef] at hsum
  have hBA : B * (A / B) = A := by field_simp
  linarith

/-! ## Q1 -/

theorem efron_stein_two_variable_finite : EfronSteinTwoVariableFiniteProp := by
  intro m n p q f hp hp1 hq hq1 μ fX fY
  have hpA : ∑ i, p i * fX i = μ := by
    simp only [fX, μ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA : ∑ i, p i * (fX i - μ) = 0 := by
    have : ∑ i, p i * (fX i - μ) = ∑ i, p i * fX i - (∑ i, p i) * μ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
    rw [this, hpA, hp1]; ring
  have h1 : ∑ i, p i * ∑ j, q j * (f i j - fX i) ^ 2 =
      ∑ i, ∑ j, p i * q j * (f i j - fX i) ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, q j * ∑ i, p i * (f i j - fY j) ^ 2 =
      ∑ i, ∑ j, p i * q j * (f i j - fY j) ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcross : ∑ i, ∑ j, p i * q j * ((fX i - μ) * (fY j - μ)) =
      (∑ i, p i * (fX i - μ)) * (∑ j, q j * (fY j - μ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA, zero_mul] at hcross
  have hnn : 0 ≤ ∑ i, ∑ j, p i * q j * (f i j - fX i - fY j + μ) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hq j)) (sq_nonneg _)
  have hdiff : (∑ i, ∑ j, p i * q j * (f i j - fX i) ^ 2) +
      (∑ i, ∑ j, p i * q j * (f i j - fY j) ^ 2) -
      ∑ i, ∑ j, p i * q j * (f i j - μ) ^ 2 =
      ∑ i, ∑ j, p i * q j * (f i j - fX i - fY j + μ) ^ 2 -
      2 * ∑ i, ∑ j, p i * q j * ((fX i - μ) * (fY j - μ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  linarith

/-! ## Q2 -/

theorem log_sum_exp_smooth_max_sandwich : LogSumExpSmoothMaxSandwichProp := by
  intro n x β i₀ hβ hx
  have hlow : Real.exp (β * x i₀) ≤ ∑ i, Real.exp (β * x i) :=
    Finset.single_le_sum (f := fun i => Real.exp (β * x i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hSpos : 0 < ∑ i, Real.exp (β * x i) := lt_of_lt_of_le (Real.exp_pos _) hlow
  have hup : ∑ i, Real.exp (β * x i) ≤ (n : ℝ) * Real.exp (β * x i₀) := by
    calc ∑ i, Real.exp (β * x i) ≤ ∑ _i : Fin n, Real.exp (β * x i₀) :=
          Finset.sum_le_sum fun i _ =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx i) hβ.le)
      _ = (n : ℝ) * Real.exp (β * x i₀) := by simp
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i₀)
  have hl1 : β * x i₀ ≤ Real.log (∑ i, Real.exp (β * x i)) := by
    have := Real.log_le_log (Real.exp_pos _) hlow
    rwa [Real.log_exp] at this
  have hl2 : Real.log (∑ i, Real.exp (β * x i)) ≤ Real.log n + β * x i₀ := by
    have := Real.log_le_log hSpos hup
    rwa [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  constructor
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hβ]
    linarith
  · calc (1 / β) * Real.log (∑ i, Real.exp (β * x i))
        ≤ (1 / β) * (Real.log n + β * x i₀) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = x i₀ + Real.log (n : ℝ) / β := by
          rw [mul_add, one_div, inv_mul_cancel_left₀ hβ.ne', inv_mul_eq_div, add_comm]

/-! ## Q3 -/

theorem renyi_half_kl_two_order : RenyiHalfKLTwoOrderProp := by
  intro n p q hp hq hp1 _hq1
  constructor
  · have h := log_jensen p (fun i => Real.sqrt (p i * q i) / p i) hp
      (fun i => div_pos (Real.sqrt_pos.2 (mul_pos (hp i) (hq i))) (hp i)) hp1
    beta_reduce at h
    have e3 : ∀ i, p i * (Real.sqrt (p i * q i) / p i) = Real.sqrt (p i * q i) := by
      intro i
      have := (hp i).ne'
      field_simp
    have e4 : ∀ i, p i * Real.log (Real.sqrt (p i * q i) / p i) =
        -(1 / 2) * (p i * Real.log (p i / q i)) := by
      intro i
      rw [Real.log_div (Real.sqrt_pos.2 (mul_pos (hp i) (hq i))).ne' (hp i).ne',
        Real.log_sqrt (mul_pos (hp i) (hq i)).le, Real.log_mul (hp i).ne' (hq i).ne',
        Real.log_div (hp i).ne' (hq i).ne']
      ring
    simp only [e3, e4] at h
    rw [← Finset.mul_sum] at h
    linarith
  · have h := log_jensen p (fun i => p i / q i) hp (fun i => div_pos (hp i) (hq i)) hp1
    beta_reduce at h
    have e5 : ∀ i, p i * (p i / q i) = p i ^ 2 / q i := fun i => by ring
    simp only [e5] at h
    exact h

/-! ## Q4 -/

theorem log_sum_inequality_finite : LogSumInequalityFiniteProp := by
  intro n a b hn ha hb
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact logsum_aux a b _ _ rfl rfl
    (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty) ha hb

private lemma logsum_two (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
  have h := log_sum_inequality_finite (n := 2) ![a₁, a₂] ![b₁, b₂] (by norm_num)
    (fun i => by fin_cases i <;> simp [ha₁, ha₂])
    (fun i => by fin_cases i <;> simp [hb₁, hb₂])
  simpa [Fin.sum_univ_two] using h

/-! ## Q5 -/

theorem kl_jointly_convex_finite : KLJointlyConvexFiniteProp := by
  intro n p₁ p₂ q₁ q₂ lam _hn hl0 hl1 hp₁ hp₂ hq₁ hq₂
  dsimp only
  have hl' : 0 < 1 - lam := by linarith
  calc ∑ i, (lam * p₁ i + (1 - lam) * p₂ i) *
        Real.log ((lam * p₁ i + (1 - lam) * p₂ i) / (lam * q₁ i + (1 - lam) * q₂ i))
      ≤ ∑ i, (lam * (p₁ i * Real.log (p₁ i / q₁ i)) +
          (1 - lam) * (p₂ i * Real.log (p₂ i / q₂ i))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := logsum_two (lam * p₁ i) ((1 - lam) * p₂ i) (lam * q₁ i) ((1 - lam) * q₂ i)
          (mul_pos hl0 (hp₁ i)) (mul_pos hl' (hp₂ i))
          (mul_pos hl0 (hq₁ i)) (mul_pos hl' (hq₂ i))
        rw [mul_div_mul_left _ _ hl0.ne', mul_div_mul_left _ _ hl'.ne'] at h
        exact h.trans (le_of_eq (by ring))
    _ = lam * (∑ i, p₁ i * Real.log (p₁ i / q₁ i)) +
          (1 - lam) * (∑ i, p₂ i * Real.log (p₂ i / q₂ i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-! ## Q6 -/

theorem shannon_entropy_concave_finite : ShannonEntropyConcaveFiniteProp := by
  intro n p q lam hp hq _hp1 _hq1 hl0 hl1
  dsimp only
  calc lam * (∑ i, -(p i * Real.log (p i))) + (1 - lam) * (∑ i, -(q i * Real.log (q i)))
      = ∑ i, (lam * -(p i * Real.log (p i)) + (1 - lam) * -(q i * Real.log (q i))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ i, -((lam * p i + (1 - lam) * q i) * Real.log (lam * p i + (1 - lam) * q i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (hp i).le)
          (Set.mem_Ici.2 (hq i).le) hl0 (sub_nonneg.2 hl1) (by ring)
        simp only [Real.negMulLog, smul_eq_mul] at h
        convert h using 1 <;> ring

/-! ## Q7 -/

theorem kl_pythagorean_inequality_finite : KLPythagoreanInequalityFiniteProp := by
  intro n p s q hp hs hq _ _ _
  have hid : ∑ i, p i * Real.log (p i / q i) =
      (∑ i, p i * Real.log (p i / s i)) + (∑ i, s i * Real.log (s i / q i)) +
        ∑ i, (p i - s i) * Real.log (s i / q i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hp i).ne' (hs i).ne',
      Real.log_div (hs i).ne' (hq i).ne']
    ring
  exact ⟨hid, fun h => by linarith⟩

/-! ## Q8 -/

theorem bennett_exp_quadratic_bound : BennettExpQuadraticBoundProp := by
  intro u
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left hu, Real.exp_zero, mul_one]
    let k : ℝ → ℝ := fun x => 1 + x + x * x / 2 - Real.exp x
    have hk : ∀ x, HasDerivAt k (1 + x - Real.exp x) x := by
      intro x
      have := (((hasDerivAt_id' x).const_add 1).add
        (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)).sub (Real.hasDerivAt_exp x)
      convert this using 1
      ring
    have hanti : AntitoneOn k (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · exact fun x _ => (hk x).continuousAt.continuousWithinAt
      · exact fun x _ => (hk x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hk x).deriv]
        linarith [Real.add_one_le_exp x]
    have h := hanti hu (Set.mem_Iic.2 le_rfl) hu
    have h0 : k 0 = 0 := by simp [k]
    rw [h0] at h
    simp only [k] at h
    nlinarith [h]
  · rw [max_eq_right hu]
    let g : ℝ → ℝ := fun x => (1 + x) * Real.exp (-x) + x * x / 2 - 1
    have hg : ∀ x, HasDerivAt g (x * (1 - Real.exp (-x))) x := by
      intro x
      have := ((((hasDerivAt_id' x).const_add 1).mul ((hasDerivAt_id' x).neg.exp)).add
        (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)).sub_const 1
      convert this using 1
      ring_nf
      rfl
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hg x).deriv]
        exact mul_nonneg (le_of_lt hx)
          (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [Set.mem_Ioi.1 hx])))
    have h := hmono (Set.mem_Ici.2 le_rfl) hu hu
    have h0 : g 0 = 0 := by simp [g]
    rw [h0] at h
    simp only [g] at h
    have he : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]; simp
    have he2 : u * Real.exp (-u) * Real.exp u = u := by rw [mul_assoc, he, mul_one]
    nlinarith [mul_nonneg h (Real.exp_pos u).le, he, he2]

end CascadeVNext.Phase3Concentration

#print axioms CascadeVNext.Phase3Concentration.efron_stein_two_variable_finite
#print axioms CascadeVNext.Phase3Concentration.log_sum_exp_smooth_max_sandwich
#print axioms CascadeVNext.Phase3Concentration.renyi_half_kl_two_order
#print axioms CascadeVNext.Phase3Concentration.log_sum_inequality_finite
#print axioms CascadeVNext.Phase3Concentration.kl_jointly_convex_finite
#print axioms CascadeVNext.Phase3Concentration.shannon_entropy_concave_finite
#print axioms CascadeVNext.Phase3Concentration.kl_pythagorean_inequality_finite
#print axioms CascadeVNext.Phase3Concentration.bennett_exp_quadratic_bound

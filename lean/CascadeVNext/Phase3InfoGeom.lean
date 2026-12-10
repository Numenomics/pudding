import CascadeVNext.Phase3InfoGeomSpec
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Moments.SubGaussian

/-!
# Cascade vNext Phase 3 Wave 3 — Batch I: Entropy, Divergences & Sub-Gaussian Concentration

Proofs of the eight frozen `Prop` targets of `CascadeVNext.Phase3InfoGeomSpec`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3InfoGeom

open CascadeVNext.Phase3InfoGeomSpec

/-! ## I1. Shannon entropy bounds on finite state spaces -/

theorem shannon_entropy_bounds_finite :
    CascadeVNext.Phase3InfoGeomSpec.shannon_entropy_bounds_finite := by
  intro n p hn hpos hsum
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  have hple : ∀ i, p i ≤ 1 := fun i => by
    have h := Finset.single_le_sum (s := Finset.univ) (f := p)
      (fun j _ => (hpos j).le) (Finset.mem_univ i)
    simpa [hsum] using h
  have hH_nonneg : 0 ≤ shannonEntropy p := by
    have hEq : shannonEntropy p = ∑ i, Real.negMulLog (p i) := by
      simp only [shannonEntropy, Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
    rw [hEq]
    exact Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hpos i).le (hple i))
  have hlogbound : ∀ i, p i * Real.log (1 / ((n : ℝ) * p i)) ≤ 1 / (n : ℝ) - p i := by
    intro i
    have hx : (0 : ℝ) < 1 / ((n : ℝ) * p i) := div_pos zero_lt_one (mul_pos hnR (hpos i))
    have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (hpos i).le
    have hsimp : p i * (1 / ((n : ℝ) * p i) - 1) = 1 / (n : ℝ) - p i := by
      field_simp [(hpos i).ne', hnne]
    linarith
  have hsumconst : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hident : ∑ i, p i * Real.log (1 / ((n : ℝ) * p i)) =
      shannonEntropy p - Real.log (n : ℝ) := by
    have hpt : ∀ i, p i * Real.log (1 / ((n : ℝ) * p i)) =
        -(p i * Real.log (p i)) - p i * Real.log (n : ℝ) := by
      intro i
      have hpi : p i ≠ 0 := (hpos i).ne'
      rw [one_div, Real.log_inv, Real.log_mul hnne hpi]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, shannonEntropy]
    ring
  have hH_le : shannonEntropy p ≤ Real.log (n : ℝ) := by
    have hkey : ∑ i, p i * Real.log (1 / ((n : ℝ) * p i)) ≤ 0 := by
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlogbound i)
      have hsumzero : ∑ i, (1 / (n : ℝ) - p i) = 0 := by
        rw [Finset.sum_sub_distrib, hsumconst, hsum]
        ring
      linarith
    linarith [hkey, hident]
  refine ⟨hH_nonneg, hH_le, ?_⟩
  constructor
  · intro he
    have h0 : ∑ i, p i * Real.log (1 / ((n : ℝ) * p i)) = 0 := by
      rw [hident, he]
      ring
    have hterm : ∀ i, (1 / (n : ℝ) - p i) - p i * Real.log (1 / ((n : ℝ) * p i)) = 0 := by
      have hnn : ∀ i, 0 ≤ (1 / (n : ℝ) - p i) - p i * Real.log (1 / ((n : ℝ) * p i)) :=
        fun i => by linarith [hlogbound i]
      have hsum0 : ∑ i, ((1 / (n : ℝ) - p i) -
          p i * Real.log (1 / ((n : ℝ) * p i))) = 0 := by
        rw [Finset.sum_sub_distrib, h0, Finset.sum_sub_distrib, hsumconst, hsum]
        ring
      intro i
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => (1 / (n : ℝ) - p i) - p i * Real.log (1 / ((n : ℝ) * p i)))
        (fun j _ => hnn j) (Finset.mem_univ i)
      linarith [hnn i, hsingle, hsum0]
    intro i
    have hi : p i * Real.log (1 / ((n : ℝ) * p i)) = 1 / (n : ℝ) - p i := by
      linarith [hterm i]
    have hlogeq : Real.log (1 / ((n : ℝ) * p i)) = 1 / ((n : ℝ) * p i) - 1 := by
      have h2 : p i * (1 / ((n : ℝ) * p i) - 1) = 1 / (n : ℝ) - p i := by
        field_simp [(hpos i).ne', hnne]
      exact mul_left_cancel₀ (hpos i).ne' (hi.trans h2.symm)
    have hx1 : 1 / ((n : ℝ) * p i) = 1 := by
      by_contra hxne
      have hlt := Real.log_lt_sub_one_of_pos
        (div_pos zero_lt_one (mul_pos hnR (hpos i))) hxne
      linarith [hlogeq, hlt]
    field_simp [(hpos i).ne', hnne] at hx1
    rw [eq_div_iff hnne]
    linarith
  · intro hu
    have hlog : Real.log (1 / (n : ℝ)) = -Real.log (n : ℝ) := by
      rw [one_div, Real.log_inv]
    have hH : shannonEntropy p =
        -∑ _i : Fin n, (1 / (n : ℝ)) * Real.log (1 / (n : ℝ)) := by
      rw [shannonEntropy]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [hu i])
    rw [hH, hlog, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-! ## I2. Conditioning reduces entropy and I3. Subadditivity -/

private lemma cond_entropy_le {n m : ℕ} (p : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) (ha : ∀ i, a i = ∑ j, p i j) (hb : ∀ j, b j = ∑ i, p i j)
    (hpos : ∀ i j, 0 < p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    -∑ i, ∑ j, p i j * Real.log (p i j / b j) ≤ -∑ i, a i * Real.log (a i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hsum)
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hsum)
  have ha_pos : ∀ i, 0 < a i := fun i => by
    rw [ha i]
    exact Finset.sum_pos (fun j _ => hpos i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hb_pos : ∀ j, 0 < b j := fun j => by
    rw [hb j]
    exact Finset.sum_pos (fun i _ => hpos i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have ha_sum : ∑ i, a i = 1 := by
    calc ∑ i, a i = ∑ i, ∑ j, p i j := Finset.sum_congr rfl (fun i _ => ha i)
      _ = 1 := hsum
  have hb_sum : ∑ j, b j = 1 := by
    calc ∑ j, b j = ∑ j, ∑ i, p i j := Finset.sum_congr rfl (fun j _ => hb j)
      _ = ∑ i, ∑ j, p i j := Finset.sum_comm
      _ = 1 := hsum
  have hterm : ∀ i j, p i j - a i * b j ≤ p i j * Real.log (p i j / (a i * b j)) := by
    intro i j
    have hp : 0 < p i j := hpos i j
    have hab : 0 < a i * b j := mul_pos (ha_pos i) (hb_pos j)
    have hx : 0 < (a i * b j) / p i j := div_pos hab hp
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp.le
    have hsimp : p i j * ((a i * b j) / p i j - 1) = a i * b j - p i j := by
      field_simp [hp.ne']
    have hlog : Real.log (p i j / (a i * b j)) = -Real.log ((a i * b j) / p i j) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [hp.ne', hab.ne']
    rw [hlog]
    nlinarith [h, hsimp]
  have hsumterm : ∑ i, ∑ j, (p i j - a i * b j) = 0 := by
    have hsplit : ∑ i, ∑ j, (p i j - a i * b j)
        = (∑ i, ∑ j, p i j) - ∑ i, ∑ j, a i * b j := by
      simp only [Finset.sum_sub_distrib]
    have h2 : ∑ i, ∑ j, a i * b j = 1 := by
      have hinner : ∀ i, ∑ j, a i * b j = a i := by
        intro i
        rw [← Finset.mul_sum, hb_sum, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ha_sum]
    rw [hsplit, hsum, h2]
    ring
  have hkey : 0 ≤ ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j)) := by
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm i j))
    rw [hsumterm] at hle
    linarith
  have hident : ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j)) =
      (∑ i, ∑ j, p i j * Real.log (p i j / b j)) - ∑ i, a i * Real.log (a i) := by
    have hpt : ∀ i j, p i j * Real.log (p i j / (a i * b j)) =
        p i j * Real.log (p i j / b j) - p i j * Real.log (a i) := by
      intro i j
      have hp : p i j ≠ 0 := (hpos i j).ne'
      have haa : a i ≠ 0 := (ha_pos i).ne'
      have hbb : b j ≠ 0 := (hb_pos j).ne'
      rw [Real.log_div hp (mul_ne_zero haa hbb), Real.log_mul haa hbb,
        Real.log_div hp hbb]
      ring
    calc ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j))
        = ∑ i, ∑ j, (p i j * Real.log (p i j / b j) - p i j * Real.log (a i)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hpt i j
      _ = ∑ i, ((∑ j, p i j * Real.log (p i j / b j)) -
            ∑ j, p i j * Real.log (a i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, p i j * Real.log (p i j / b j)) - ∑ i, a i * Real.log (a i) := by
          rw [Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul, ← ha i]
  have hgoal : -∑ i, ∑ j, p i j * Real.log (p i j / b j) ≤ -∑ i, a i * Real.log (a i) := by
    have h : 0 ≤ (∑ i, ∑ j, p i j * Real.log (p i j / b j)) - ∑ i, a i * Real.log (a i) := by
      rw [← hident]
      exact hkey
    linarith
  exact hgoal

private lemma entropy_subadditive {n m : ℕ} (p : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) (ha : ∀ i, a i = ∑ j, p i j) (hb : ∀ j, b j = ∑ i, p i j)
    (hpos : ∀ i j, 0 < p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    -∑ i, ∑ j, p i j * Real.log (p i j) ≤
      -∑ i, a i * Real.log (a i) - ∑ j, b j * Real.log (b j) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hsum)
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hsum)
  have ha_pos : ∀ i, 0 < a i := fun i => by
    rw [ha i]
    exact Finset.sum_pos (fun j _ => hpos i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hb_pos : ∀ j, 0 < b j := fun j => by
    rw [hb j]
    exact Finset.sum_pos (fun i _ => hpos i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have ha_sum : ∑ i, a i = 1 := by
    calc ∑ i, a i = ∑ i, ∑ j, p i j := Finset.sum_congr rfl (fun i _ => ha i)
      _ = 1 := hsum
  have hb_sum : ∑ j, b j = 1 := by
    calc ∑ j, b j = ∑ j, ∑ i, p i j := Finset.sum_congr rfl (fun j _ => hb j)
      _ = ∑ i, ∑ j, p i j := Finset.sum_comm
      _ = 1 := hsum
  have hterm : ∀ i j, p i j - a i * b j ≤ p i j * Real.log (p i j / (a i * b j)) := by
    intro i j
    have hp : 0 < p i j := hpos i j
    have hab : 0 < a i * b j := mul_pos (ha_pos i) (hb_pos j)
    have hx : 0 < (a i * b j) / p i j := div_pos hab hp
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp.le
    have hsimp : p i j * ((a i * b j) / p i j - 1) = a i * b j - p i j := by
      field_simp [hp.ne']
    have hlog : Real.log (p i j / (a i * b j)) = -Real.log ((a i * b j) / p i j) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [hp.ne', hab.ne']
    rw [hlog]
    nlinarith [h, hsimp]
  have hsumterm : ∑ i, ∑ j, (p i j - a i * b j) = 0 := by
    have hsplit : ∑ i, ∑ j, (p i j - a i * b j)
        = (∑ i, ∑ j, p i j) - ∑ i, ∑ j, a i * b j := by
      simp only [Finset.sum_sub_distrib]
    have h2 : ∑ i, ∑ j, a i * b j = 1 := by
      have hinner : ∀ i, ∑ j, a i * b j = a i := by
        intro i
        rw [← Finset.mul_sum, hb_sum, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ha_sum]
    rw [hsplit, hsum, h2]
    ring
  have hkey : 0 ≤ ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j)) := by
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm i j))
    rw [hsumterm] at hle
    linarith
  have hident : ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j)) =
      (∑ i, ∑ j, p i j * Real.log (p i j)) - ∑ i, a i * Real.log (a i) -
        ∑ j, b j * Real.log (b j) := by
    have hpt : ∀ i j, p i j * Real.log (p i j / (a i * b j)) =
        p i j * Real.log (p i j) - p i j * Real.log (a i) - p i j * Real.log (b j) := by
      intro i j
      have hp : p i j ≠ 0 := (hpos i j).ne'
      have haa : a i ≠ 0 := (ha_pos i).ne'
      have hbb : b j ≠ 0 := (hb_pos j).ne'
      rw [Real.log_div hp (mul_ne_zero haa hbb), Real.log_mul haa hbb]
      ring
    calc ∑ i, ∑ j, p i j * Real.log (p i j / (a i * b j))
        = ∑ i, ∑ j, (p i j * Real.log (p i j) - p i j * Real.log (a i) -
            p i j * Real.log (b j)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hpt i j
      _ = ∑ i, ((∑ j, p i j * Real.log (p i j)) - (∑ j, p i j * Real.log (a i)) -
            ∑ j, p i j * Real.log (b j)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, p i j * Real.log (p i j)) - ∑ i, a i * Real.log (a i) -
            ∑ j, b j * Real.log (b j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have hB : ∑ i, ∑ j, p i j * Real.log (a i) = ∑ i, a i * Real.log (a i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.sum_mul, ← ha i]
          have hC : ∑ i, ∑ j, p i j * Real.log (b j) = ∑ j, b j * Real.log (b j) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_mul, ← hb j]
          rw [hB, hC]
  have hgoal : -∑ i, ∑ j, p i j * Real.log (p i j) ≤
      -∑ i, a i * Real.log (a i) - ∑ j, b j * Real.log (b j) := by
    have h : 0 ≤ (∑ i, ∑ j, p i j * Real.log (p i j)) - ∑ i, a i * Real.log (a i) -
        ∑ j, b j * Real.log (b j) := by
      rw [← hident]
      exact hkey
    linarith
  exact hgoal

theorem conditioning_reduces_entropy_finite :
    CascadeVNext.Phase3InfoGeomSpec.conditioning_reduces_entropy_finite := by
  intro n m p hpos hsum
  exact cond_entropy_le p (fun i => ∑ j, p i j) (fun j => ∑ i, p i j)
    (fun i => rfl) (fun j => rfl) hpos hsum

theorem subadditivity_entropy_finite :
    CascadeVNext.Phase3InfoGeomSpec.subadditivity_entropy_finite := by
  intro n m p hpos hsum
  exact entropy_subadditive p (fun i => ∑ j, p i j) (fun j => ∑ i, p i j)
    (fun i => rfl) (fun j => rfl) hpos hsum

/-! ## I4. Jensen–Shannon divergence: symmetric, nonnegative, and ≤ log 2 -/

theorem js_divergence_symmetric_bounded :
    CascadeVNext.Phase3InfoGeomSpec.js_divergence_symmetric_bounded := by
  intro n p q hp hq hsp hsq
  have hm_pos : ∀ i, 0 < (p i + q i) / 2 := fun i => by linarith [hp i, hq i]
  have hm_sum : ∑ i, (p i + q i) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsp, hsq]
    norm_num
  have hkl_nonneg : ∀ (a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∑ i, a i) = 1 → (∑ i, b i) = 1 → 0 ≤ klFin a b := by
    intro a b ha hb hsa hsb
    have hkey : ∑ i, a i * Real.log (b i / a i) ≤ 0 := by
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i)))
          (ha i).le)
      have hzero : ∑ i, a i * (b i / a i - 1) = 0 := by
        have hpt : ∀ i, a i * (b i / a i - 1) = b i - a i := by
          intro i
          field_simp [(ha i).ne']
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, hsb, hsa]
        ring
      linarith
    have hident : ∑ i, a i * Real.log (b i / a i) = -klFin a b := by
      have hpt : ∀ i, a i * Real.log (b i / a i) = -(a i * Real.log (a i / b i)) := by
        intro i
        rw [Real.log_div (hb i).ne' (ha i).ne', Real.log_div (ha i).ne' (hb i).ne']
        ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_neg_distrib, klFin]
    linarith
  have hkl_pm_le : klFin p (fun i => (p i + q i) / 2) ≤ Real.log 2 := by
    have hterm : ∀ i, p i * Real.log (p i / ((p i + q i) / 2)) ≤ p i * Real.log 2 := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      apply Real.log_le_log (div_pos (hp i) (hm_pos i))
      rw [div_le_iff₀ (hm_pos i)]
      linarith [hq i]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    have hsum2 : ∑ i, p i * Real.log 2 = Real.log 2 := by
      rw [← Finset.sum_mul, hsp, one_mul]
    simpa [klFin, hsum2] using h
  have hkl_qm_le : klFin q (fun i => (p i + q i) / 2) ≤ Real.log 2 := by
    have hterm : ∀ i, q i * Real.log (q i / ((p i + q i) / 2)) ≤ q i * Real.log 2 := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hq i).le
      apply Real.log_le_log (div_pos (hq i) (hm_pos i))
      rw [div_le_iff₀ (hm_pos i)]
      linarith [hp i]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    have hsum2 : ∑ i, q i * Real.log 2 = Real.log 2 := by
      rw [← Finset.sum_mul, hsq, one_mul]
    simpa [klFin, hsum2] using h
  have hjs : jsDiv p q = (1 / 2 : ℝ) * klFin p (fun i => (p i + q i) / 2) +
      (1 / 2 : ℝ) * klFin q (fun i => (p i + q i) / 2) := rfl
  have hsym : jsDiv p q = jsDiv q p := by
    have hpq : (fun i => (p i + q i) / 2) = (fun i => (q i + p i) / 2) := by
      funext i
      ring
    rw [jsDiv, jsDiv, hpq]
    ring
  have hnonneg : 0 ≤ jsDiv p q := by
    have h1 := hkl_nonneg p (fun i => (p i + q i) / 2) hp hm_pos hsp hm_sum
    have h2 := hkl_nonneg q (fun i => (p i + q i) / 2) hq hm_pos hsq hm_sum
    rw [hjs]
    linarith
  have hbound : jsDiv p q ≤ Real.log 2 := by
    rw [hjs]
    linarith
  exact ⟨hsym, hnonneg, hbound⟩

/-! ## I7. Finite total-variation distance metric properties -/

theorem total_variation_metric_finite :
    CascadeVNext.Phase3InfoGeomSpec.total_variation_metric_finite := by
  intro n p q r hp hq hsp hsq
  have hnonneg : 0 ≤ tvFin p q :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hle1 : tvFin p q ≤ 1 := by
    have hterm : ∀ i, |p i - q i| ≤ p i + q i := fun i => by
      rw [abs_le]
      exact ⟨by linarith [hp i, hq i], by linarith [hp i, hq i]⟩
    have hsum : ∑ i, |p i - q i| ≤ 2 := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
      have h2 : ∑ i, (p i + q i) = 2 := by
        rw [Finset.sum_add_distrib, hsp, hsq]
        norm_num
      linarith
    rw [tvFin]
    linarith
  have hsym : tvFin p q = tvFin q p := by
    rw [tvFin, tvFin]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => abs_sub_comm (p i) (q i))
  have hzero : tvFin p q = 0 ↔ ∀ i, p i = q i := by
    constructor
    · intro h i
      have hS : ∑ i, |p i - q i| = 0 := by
        have h' := h
        rw [tvFin] at h'
        exact (mul_eq_zero.mp h').resolve_left (by norm_num)
      have hnn : ∀ i, 0 ≤ |p i - q i| := fun i => abs_nonneg _
      have hsingle := Finset.single_le_sum (s := Finset.univ) (f := fun i => |p i - q i|)
        (fun j _ => hnn j) (Finset.mem_univ i)
      have hz : |p i - q i| = 0 := le_antisymm (by linarith) (hnn i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)
    · intro h
      rw [tvFin]
      have : ∀ i, |p i - q i| = 0 := fun i => by rw [h i, sub_self, abs_zero]
      rw [Finset.sum_eq_zero (fun i _ => this i), mul_zero]
  have htri : tvFin p r ≤ tvFin p q + tvFin q r := by
    have hsum : ∑ i, |p i - r i| ≤ ∑ i, |p i - q i| + ∑ i, |q i - r i| := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => abs_sub_le (p i) (q i) (r i))
      simpa [Finset.sum_add_distrib] using h
    have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc tvFin p r = (1 / 2 : ℝ) * ∑ i, |p i - r i| := rfl
      _ ≤ (1 / 2 : ℝ) * (∑ i, |p i - q i| + ∑ i, |q i - r i|) := h
      _ = tvFin p q + tvFin q r := by
          rw [tvFin, tvFin, mul_add]
  exact ⟨hnonneg, hle1, hsym, hzero, htri⟩

/-! ## I8. Hellinger squared bounded by half χ²-divergence -/

theorem hellinger_le_half_chi2 :
    CascadeVNext.Phase3InfoGeomSpec.hellinger_le_half_chi2 := by
  intro Ω _ μ p q hp hq hint_p hint_q hsum_p hsum_q hint_sqrt hint_chi
  set u : Ω → ℝ := fun x => Real.sqrt (p x / q x) with hu
  have huq : ∀ x, u x * q x = Real.sqrt (p x * q x) := by
    intro x
    have hqpos : 0 < q x := hq x
    have hpnon : 0 ≤ p x := hp x
    calc u x * q x = Real.sqrt (p x / q x) * q x := by rw [hu]
      _ = Real.sqrt (p x / q x) * Real.sqrt ((q x) ^ 2) := by rw [Real.sqrt_sq hqpos.le]
      _ = Real.sqrt ((p x / q x) * (q x) ^ 2) :=
          (Real.sqrt_mul (div_nonneg hpnon hqpos.le) ((q x) ^ 2)).symm
      _ = Real.sqrt (p x * q x) := by
          congr 1
          field_simp [hqpos.ne']
  have hu2q : ∀ x, u x ^ 2 * q x = p x := by
    intro x
    rw [hu]
    dsimp only
    rw [Real.sq_sqrt (div_nonneg (hp x) (hq x).le)]
    field_simp [(hq x).ne']
  have hu4q : ∀ x, u x ^ 4 * q x = p x ^ 2 / q x := by
    intro x
    rw [hu]
    dsimp only
    have h2 : (Real.sqrt (p x / q x)) ^ 2 = p x / q x :=
      Real.sq_sqrt (div_nonneg (hp x) (hq x).le)
    have h4 : (Real.sqrt (p x / q x)) ^ 4 = (p x / q x) ^ 2 := by
      rw [show (Real.sqrt (p x / q x)) ^ 4 = ((Real.sqrt (p x / q x)) ^ 2) ^ 2 by ring, h2]
    rw [h4]
    field_simp [(hq x).ne']
  have hpt : ∀ x, (u x - 1) ^ 2 * q x ≤ (u x ^ 2 - 1) ^ 2 * q x := by
    intro x
    have h0 : 0 ≤ u x := Real.sqrt_nonneg _
    have hqpos : 0 < q x := hq x
    have hkey : (u x - 1) ^ 2 ≤ (u x ^ 2 - 1) ^ 2 := by
      have hfac : (u x ^ 2 - 1) ^ 2 - (u x - 1) ^ 2 =
          (u x - 1) ^ 2 * (u x * (u x + 2)) := by ring
      have hnonneg : 0 ≤ (u x - 1) ^ 2 * (u x * (u x + 2)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg h0 (by linarith))
      linarith [hfac, hnonneg]
    exact mul_le_mul_of_nonneg_right hkey hqpos.le
  have h_eq_lhs : (fun x => (u x - 1) ^ 2 * q x) =
      fun x => p x - 2 * Real.sqrt (p x * q x) + q x := by
    funext x
    have h : (u x - 1) ^ 2 * q x = u x ^ 2 * q x - 2 * (u x * q x) + q x := by ring
    rw [h, hu2q x, huq x]
  have h_eq_rhs : (fun x => (u x ^ 2 - 1) ^ 2 * q x) =
      fun x => p x ^ 2 / q x - 2 * p x + q x := by
    funext x
    have h : (u x ^ 2 - 1) ^ 2 * q x = u x ^ 4 * q x - 2 * (u x ^ 2 * q x) + q x := by ring
    rw [h, hu4q x, hu2q x]
  have h_int_lhs : Integrable (fun x => (u x - 1) ^ 2 * q x) μ := by
    rw [h_eq_lhs]
    exact (hint_p.sub (hint_sqrt.const_mul 2)).add hint_q
  have h_int_rhs : Integrable (fun x => (u x ^ 2 - 1) ^ 2 * q x) μ := by
    rw [h_eq_rhs]
    exact (hint_chi.sub (hint_p.const_mul 2)).add hint_q
  have hmono : ∫ x, (u x - 1) ^ 2 * q x ∂μ ≤ ∫ x, (u x ^ 2 - 1) ^ 2 * q x ∂μ := by
    exact integral_mono h_int_lhs h_int_rhs hpt
  have h_lhs : ∫ x, (u x - 1) ^ 2 * q x ∂μ =
      2 * (1 - ∫ x, Real.sqrt (p x * q x) ∂μ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (fun x => congrFun h_eq_lhs x))]
    have hsplit : ∫ a, p a - 2 * Real.sqrt (p a * q a) + q a ∂μ =
        ∫ a, (p a - 2 * Real.sqrt (p a * q a)) ∂μ + ∫ a, q a ∂μ :=
      integral_add (f := fun a => p a - 2 * Real.sqrt (p a * q a)) (g := q)
        (hint_p.sub (hint_sqrt.const_mul 2)) hint_q
    have hsub : ∫ a, (p a - 2 * Real.sqrt (p a * q a)) ∂μ =
        ∫ a, p a ∂μ - ∫ a, 2 * Real.sqrt (p a * q a) ∂μ :=
      integral_sub (f := p) (g := fun a => 2 * Real.sqrt (p a * q a))
        hint_p (hint_sqrt.const_mul 2)
    rw [hsplit, hsub, integral_const_mul, hsum_p, hsum_q]
    ring
  have h_rhs : ∫ x, (u x ^ 2 - 1) ^ 2 * q x ∂μ =
      (∫ x, p x ^ 2 / q x ∂μ) - 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (fun x => congrFun h_eq_rhs x))]
    have hsplit : ∫ a, p a ^ 2 / q a - 2 * p a + q a ∂μ =
        ∫ a, (p a ^ 2 / q a - 2 * p a) ∂μ + ∫ a, q a ∂μ :=
      integral_add (f := fun a => p a ^ 2 / q a - 2 * p a) (g := q)
        (hint_chi.sub (hint_p.const_mul 2)) hint_q
    have hsub : ∫ a, (p a ^ 2 / q a - 2 * p a) ∂μ =
        ∫ a, p a ^ 2 / q a ∂μ - ∫ a, 2 * p a ∂μ :=
      integral_sub (f := fun a => p a ^ 2 / q a) (g := fun a => 2 * p a)
        hint_chi (hint_p.const_mul 2)
    rw [hsplit, hsub, integral_const_mul, hsum_p, hsum_q]
    ring
  rw [h_lhs, h_rhs] at hmono
  linarith

/-! ## I6. Sub-Gaussian MGF implies Gaussian tail decay -/

theorem subgaussian_tail_bound :
    CascadeVNext.Phase3InfoGeomSpec.subgaussian_tail_bound := by
  intro Ω _ μ _ X m σ t hX hσ ht hmgf
  have hσne : σ ≠ 0 := hσ.ne'
  set lam : ℝ := t / σ ^ 2 with hlamdef
  have hlam : 0 < lam := div_pos ht (pow_pos hσ 2)
  obtain ⟨hint, hbound⟩ := hmgf lam hlam
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (f := fun x => Real.exp (lam * (X x - m)))
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)) hint (Real.exp (lam * t))
  have hset : {x | Real.exp (lam * t) ≤ Real.exp (lam * (X x - m))} =
      {x | t ≤ X x - m} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    constructor
    · intro h
      nlinarith [hlam, h]
    · intro h
      nlinarith [hlam, h]
  rw [hset] at hmarkov
  have hmass : μ.real {x | t ≤ X x - m} ≤ Real.exp (-(lam * t)) *
      ∫ x, Real.exp (lam * (X x - m)) ∂μ := by
    have hmarkov' : μ.real {x | t ≤ X x - m} * Real.exp (lam * t) ≤
        ∫ x, Real.exp (lam * (X x - m)) ∂μ := by
      rwa [mul_comm] at hmarkov
    have h2 : μ.real {x | t ≤ X x - m} ≤ (Real.exp (lam * t))⁻¹ *
        ∫ x, Real.exp (lam * (X x - m)) ∂μ := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hmarkov'
    rw [Real.exp_neg]
    exact h2
  have hstep : Real.exp (-(lam * t)) * ∫ x, Real.exp (lam * (X x - m)) ∂μ ≤
      Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * σ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  have hfinal : Real.exp (-(lam * t)) * Real.exp (lam ^ 2 * σ ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * σ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    rw [hlamdef]
    field_simp [hσne]
    ring
  linarith [hmass, hstep, hfinal]

/-! ## I5. Hoeffding's lemma for bounded mean-zero random variables -/

theorem hoeffding_lemma_bounded_rv :
    CascadeVNext.Phase3InfoGeomSpec.hoeffding_lemma_bounded_rv := by
  intro Ω _ μ _ X a b lam hab hX hb hmean
  have hb' : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b :=
    Filter.Eventually.of_forall (fun x => ⟨(hb x).1, (hb x).2⟩)
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := μ) (X := X) hX.aemeasurable hb' (by simpa using hmean)
  have h := hsub.mgf_le lam
  have hmgf : ProbabilityTheory.mgf X μ lam = ∫ x, Real.exp (lam * X x) ∂μ := rfl
  rw [hmgf] at h
  have hnn : (‖b - a‖₊ : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  rw [NNReal.coe_pow] at h
  rw [NNReal.coe_div] at h
  rw [hnn] at h
  norm_num at h
  have harg : ((b - a) / 2) ^ 2 * lam ^ 2 / 2 = lam ^ 2 * (b - a) ^ 2 / 8 := by ring
  rw [harg] at h
  exact h

#print axioms shannon_entropy_bounds_finite
#print axioms conditioning_reduces_entropy_finite
#print axioms subadditivity_entropy_finite
#print axioms js_divergence_symmetric_bounded
#print axioms hoeffding_lemma_bounded_rv
#print axioms subgaussian_tail_bound
#print axioms total_variation_metric_finite
#print axioms hellinger_le_half_chi2

end CascadeVNext.Phase3InfoGeom

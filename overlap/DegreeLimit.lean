import EventDefinitions
import Overlap.Construction

open Finset Filter Overlap
noncomputable section

namespace ProductEvents

variable {a k m n : ℕ}

private lemma chooseIncidence (n : ℕ) (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  cases k with
  | zero => omega
  | succ r =>
    cases n with
    | zero => simp
    | succ b => exact Nat.succ_mul_choose_eq b r

/-- Sampling without replacement can only decrease the chance that all
vertices lie in the same prescribed set. -/
private lemma chooseRatio (k : ℕ) (ha : a ≤ n) :
    a.choose k * n ^ k ≤ n.choose k * a ^ k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ r ih =>
    have step : (a - r) * n ≤ (n - r) * a := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm a n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r ha) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
      mul_mul_mul_comm (a - r), mul_mul_mul_comm (n - r)]
    exact Nat.mul_le_mul step ih

/-- For a clique of density q the normalized second moment times a/n is q².
The binomial ratio bound gives q^(1/k) ≤ a/n, so the clique needs no error term. -/
private lemma cliqueMoment (hk : 1 ≤ k) (hn : k ≤ n) (ha : 0 < a) (han : a ≤ n)
    (hm : a.choose k ≤ m) :
    secondMoment n k (a * (a - 1).choose (k - 1) ^ 2) ≤ direct k (edgeDensity n k m) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hk.trans hn
  have hC : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : 0 ≤ 2 - (k : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ hk']
  let q := edgeDensity n k (a.choose k)
  have hq : 0 ≤ q := by unfold q edgeDensity; positivity
  have hroot : q ^ (k : ℝ)⁻¹ ≤ (a : ℝ) / n := by
    apply (Real.rpow_inv_le_iff_of_pos hq (by positivity) (by linarith : 0 < (k : ℝ))).2
    rw [Real.rpow_natCast, div_pow]
    unfold q edgeDensity
    apply (div_le_div_iff₀ hC (pow_pos hn' k)).2
    rw [mul_comm _ (n.choose k : ℝ)]
    exact_mod_cast chooseRatio k han
  have hdensity : q = ((a : ℝ) * (a - 1).choose (k - 1)) /
      ((n : ℝ) * (n - 1).choose (k - 1)) := by
    unfold q edgeDensity
    rw [← Nat.cast_mul, ← Nat.cast_mul, chooseIncidence a hk, chooseIncidence n hk,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by linarith : (k : ℝ) ≠ 0)]
  have hqm : q ≤ edgeDensity n k m :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) hC.le
  refine le_trans ?_ (Real.rpow_le_rpow hq hqm hexp)
  apply le_of_mul_le_mul_left _ (show 0 < (a : ℝ) / n by positivity)
  calc
    _ = q ^ 2 := by
      rw [hdensity, secondMoment, Nat.cast_mul, Nat.cast_pow, div_mul_div_comm, div_pow]
      ring
    _ = q ^ (k : ℝ)⁻¹ * q ^ ((2 : ℝ) - (k : ℝ)⁻¹) := by
      rw [← Real.rpow_add' hq (by linarith : (k : ℝ)⁻¹ + (2 - (k : ℝ)⁻¹) ≠ 0),
        add_sub_cancel, Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hq _)

private lemma linkScore (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    Q k n m ≤ k * m ^ 2 := by
  obtain ⟨F, hF, hc, hs⟩ := construction k hk n m hm
  calc
    _ = score n F := hs.symm
    _ ≤ ∑ i ∈ range n, degree F i * F.card := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    _ = k * m ^ 2 := by rw [← sum_mul, count_incidence hF, hc, sq, mul_assoc]

/-- At most one full vertex degree of edges remains after taking the clique. -/
private lemma fillScore (hk : 2 ≤ k) (hm : m ≤ n.choose k) :
    let a := cut k n m
    fill k (Q (k - 1)) n m ≤
      a * (a - 1).choose (k - 1) ^ 2 + 3 * k * (n - 1).choose (k - 1) ^ 2 := by
  let a := cut k n m
  let t := m - a.choose k
  let d := (a - 1).choose (k - 1)
  let D := (n - 1).choose (k - 1)
  have han : a ≤ n := cut_le k n m
  have hd : d ≤ D := Nat.choose_le_choose _ (Nat.sub_le_sub_right han 1)
  have ht : t ≤ a.choose (k - 1) ∧ t ≤ D := by
    rcases han.eq_or_lt with he | hlt
    · have ht0 : t = 0 := by unfold t; rw [he]; omega
      simp [ht0]
    · have hnext : m < (a + 1).choose k := cut_maximal (Nat.lt_succ_self a) hlt
      rw [Nat.choose_succ_left a k (by omega)] at hnext
      have h : t ≤ a.choose (k - 1) := by unfold t; omega
      exact ⟨h, h.trans (Nat.choose_le_choose _ (by omega : a ≤ n - 1))⟩
  have ht2 := Nat.pow_le_pow_left ht.2 2
  have hlink := (linkScore (by omega : 1 ≤ k - 1) ht.1).trans (Nat.mul_le_mul_left _ ht2)
  have hcross : 2 * (k - 1) * t * d ≤ 2 * (k - 1) * D * D :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.2) hd
  calc
    _ ≤ a * d ^ 2 + 2 * (k - 1) * D * D + D ^ 2 + (k - 1) * D ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hcross _) ht2) hlink
    _ = a * d ^ 2 + (2 * (k - 1) + 1 + (k - 1)) * D ^ 2 := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right (D ^ 2) (by omega)) _

private lemma momentMono {s t : ℕ} (h : s ≤ t) :
    secondMoment n k s ≤ secondMoment n k t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

private lemma momentAdd (n k s t : ℕ) :
    secondMoment n k (s + t) = secondMoment n k s + secondMoment n k t := by
  rw [secondMoment, Nat.cast_add, add_div]
  rfl

private lemma fillMoment (hk : 2 ≤ k) (hn : k ≤ n) (hm : m ≤ n.choose k) :
    secondMoment n k (fill k (Q (k - 1)) n m) ≤
      direct k (edgeDensity n k m) + 3 * (k : ℝ) / n := by
  have hk' : 1 ≤ k := by omega
  have ha : 0 < cut k n m :=
    lt_of_lt_of_le (by omega : 0 < k - 1) (cut_ge hk' (by omega))
  have hd : 0 < ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn 1)
  refine (momentMono (fillScore hk hm)).trans ?_
  rw [momentAdd]
  refine add_le_add (cliqueMoment hk' hn ha (cut_le _ _ _) (cut_feasible hk' n m)) ?_
  rw [secondMoment, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    mul_div_mul_right _ _ (pow_ne_zero 2 hd.ne')]

/-- Normalize the complement identity before taking the maximum in Q.
Attainment lets us use the exact balance law, avoiding truncated subtraction. -/
private lemma reflectedMoment {v : ℕ → ℕ → ℕ} (hv : Attained k v) (hk : 1 ≤ k)
    (hn : k ≤ n) (hm : m ≤ n.choose k) :
    secondMoment n k (reflected k n m (v n m)) + 2 * edgeDensity n k m =
      1 + secondMoment n k (v n m) := by
  obtain ⟨F, hF, hc, hs⟩ := hv n m hm
  have hb := reflect_balance hF hk
  rw [reflect_score hF hk, hc, hs] at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hk.trans hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn 1)
  have hscale : secondMoment n k (2 * k * m * (n - 1).choose (k - 1)) =
      2 * edgeDensity n k m := by
    rw [secondMoment, edgeDensity, sq, ← mul_assoc (n : ℝ), ← Nat.cast_mul, chooseIncidence n hk]
    push_cast
    rw [mul_div_mul_right _ _ hd.ne', mul_right_comm (2 : ℝ),
      mul_div_mul_right _ _ hk'.ne', mul_div_assoc]
  rw [← hscale, ← momentAdd, hb, momentAdd, secondMoment, Nat.cast_mul, Nat.cast_pow,
    div_self (by positivity)]

private lemma recurrenceMoment (hk : 1 ≤ k) (hn : k ≤ n) (hm : m ≤ n.choose k) :
    secondMoment n k (Q k n m) ≤ profile k (edgeDensity n k m) + 3 * (k : ℝ) / n := by
  match k with
  | 0 => omega
  | 1 =>
    have hone : secondMoment n 1 (Q 1 n m) = direct 1 (edgeDensity n 1 m) := by
      simp [Q, secondMoment, edgeDensity, direct, show (2 : ℝ) - 1 = 1 by ring]
    rw [hone]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  | r + 2 =>
    let k := r + 2
    let v := fill k (Q (k - 1))
    let u := n.choose k - m
    have hk2 : 2 ≤ k := by unfold k; omega
    have hu : u ≤ n.choose k := Nat.sub_le _ _
    have hcomp : edgeDensity n k u = 1 - edgeDensity n k m := by
      have hC : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
      unfold edgeDensity u
      rw [Nat.cast_sub hm, sub_div, div_self hC.ne']
    change secondMoment n k (max (v n m) (reflected k n u (v n u))) ≤
      profile k (edgeDensity n k m) + 3 * (k : ℝ) / n
    rcases le_total (v n m) (reflected k n u (v n u)) with hr | hl
    · rw [max_eq_right hr]
      have hv : Attained k v := fill_attained r (construction (r + 1) (by omega))
      have hb := reflectedMoment hv hk hn hu
      have hf : secondMoment n k (v n u) ≤ direct k (edgeDensity n k u) + 3 * (k : ℝ) / n :=
        fillMoment hk2 hn hu
      rw [hcomp] at hb hf
      unfold profile
      refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
      linarith only [hb, hf]
    · rw [max_eq_left hl]
      exact (fillMoment hk2 hn hm).trans (add_le_add (le_max_left _ _) le_rfl)

/-- The finite error 3k/n is uniform over all families of a fixed positive rank. -/
theorem degreeControl (hex : Overlap.MainClaim) {k : ℕ} (hk : 1 ≤ k) : DegreeControl k := by
  intro ε hε
  obtain ⟨N, hN⟩ := hex k hk
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * (k : ℝ) / ε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M, eventually_ge_atTop k]
    with n hn hm hkn F hF
  have hcard : F.card ≤ n.choose k := (card_le_card hF).trans_eq (card_complete n k)
  have hscore : score n F ≤ Q k n F.card := by
    rw [← hN n hn F.card hcard]
    exact score_le_P hF rfl
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have herr : 3 * (k : ℝ) / n ≤ ε := by
    apply (div_le_iff₀ hn').2
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).1 (hM.le.trans (Nat.cast_le.mpr hm))
  exact (momentMono hscore).trans ((recurrenceMoment hk hkn hcard).trans (add_le_add le_rfl herr))

end ProductEvents

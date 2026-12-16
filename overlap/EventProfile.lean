import EventDefinitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace ProductEvents

private lemma invDegree {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity, inv_le_one_of_one_le₀ hk'⟩

private lemma directDiff {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    direct k y - direct k x ≤ 2 * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hy' := hx.trans_lt hxy
  have ht := invDegree hk
  have ht' : 0 < (2 : ℝ) - (k : ℝ)⁻¹ := by linarith [ht.2]
  have hpow := Real.rpow_pos_of_pos hy' (k : ℝ)⁻¹
  have hmul : direct k x * y ^ (k : ℝ)⁻¹ ≥ x ^ 2 := by
    calc
      x ^ 2 = direct k x * x ^ (k : ℝ)⁻¹ := by
        unfold direct
        rw [← Real.rpow_add_of_nonneg hx ht'.le ht.1, sub_add_cancel, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le ht.1)
        (Real.rpow_nonneg hx _)
  rw [direct, Real.rpow_sub hy', Real.rpow_two, sub_le_iff_le_add, div_le_iff₀ hpow]
  have h := Real.self_le_rpow_of_le_one hy'.le hy ht.2
  linarith only [hmul, mul_le_mul_of_nonneg_left (show x + y ≤ 2 * y ^ (k : ℝ)⁻¹ by linarith)
    (sub_nonneg.mpr hxy.le)]

private lemma directLipschitz {k : ℕ} (hk : 1 ≤ k) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |direct k p - direct k q| ≤ 2 * |p - q| := by
  have ha : 0 ≤ (2 : ℝ) - (k : ℝ)⁻¹ := by linarith [(invDegree hk).2]
  unfold direct
  rcases le_total p q with h | h
  · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hp.1 h ha))]
    exact directDiff hk hp.1 h hq.2
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hq.1 h ha))]
    exact directDiff hk hq.1 h hp.2

/-- Uniform Lipschitz control on both branches of the profile. -/
theorem profileLipschitz {k : ℕ} (hk : 1 ≤ k) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |profile k p - profile k q| ≤ 4 * |p - q| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · linarith [directLipschitz hk hp hq, abs_nonneg (p - q)]
  · have hc := directLipschitz hk (p := 1 - p) (q := 1 - q)
      ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩ ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
    rw [sub_sub_sub_cancel_left, abs_sub_comm q p] at hc
    rw [show 2 * p - 1 + direct k (1 - p) - (2 * q - 1 + direct k (1 - q)) =
      2 * (p - q) + (direct k (1 - p) - direct k (1 - q)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

-- Apply convexity of the inverse power to get the chord inequality for 0 ≤ r ≤ 1.
private lemma powerChord {r t y : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : 0 ≤ y) :
    1 - t + t * y ^ r ≤ (1 - t + t * y) ^ r := by
  rcases hr.1.eq_or_lt with h | h
  · simp [← h]
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  have hyp := Real.rpow_nonneg hy r
  have hx : 0 ≤ 1 - t + t * y := by positivity
  refine (Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hx r)
    (inv_pos.mpr h)).mp ?_
  have hc := (convexOn_rpow ((one_le_inv₀ h).mpr hr.2)).2
    (Set.mem_Ici.mpr (zero_le_one' ℝ)) (Set.mem_Ici.mpr hyp) ht₁ ht₀ (sub_add_cancel _ _)
  rw [Real.rpow_rpow_inv hx h.ne']
  simpa only [smul_eq_mul, mul_one, Real.one_rpow, Real.rpow_rpow_inv hy h.ne'] using hc

-- For x ≥ y with x+y=1, x is the average of 1 and y with weight y/x on y.
private lemma directDominates {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) (hs : x + y = 1) :
    x - y + direct k y ≤ direct k x := by
  have hx : 0 < x := by linarith
  have ht := invDegree hk
  let r := 1 - (k : ℝ)⁻¹
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hc := powerChord hr ⟨div_nonneg hy hx.le, (div_le_one hx).mpr hyx⟩ hy
  have he : 1 - y / x + y / x * y = x := by
    field_simp
    linear_combination (y - x) * hs
  rw [he] at hc
  have hd (z : ℝ) (hz : 0 ≤ z) : direct k z = z * z ^ r := by
    unfold direct
    rw [show (2 : ℝ) - (k : ℝ)⁻¹ = 1 + r by unfold r; ring,
      Real.rpow_add_of_nonneg hz zero_le_one hr.1, Real.rpow_one]
  rw [hd x hx.le, hd y hy]
  calc
    _ = x * (1 - y / x + y / x * y ^ r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hx.le

/-- The larger of the two complementary densities determines the variance bound. -/
theorem profileVariance {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    profile k p - p ^ 2 = bound k p := by
  unfold profile bound
  rcases le_total (1 - p) p with h | h
  · have hd := directDominates hk (sub_nonneg.mpr hp.2) h (by ring)
    rw [max_eq_left (show 2 * p - 1 + direct k (1 - p) ≤ direct k p by linarith),
      max_eq_left h]
  · have hd := directDominates hk hp.1 h (by ring)
    rw [max_eq_right (show direct k p ≤ 2 * p - 1 + direct k (1 - p) by linarith),
      max_eq_right h]
    ring

private lemma maxComplementPos (p : ℝ) : 0 < max p (1 - p) := by
  linarith [le_max_left p (1 - p), le_max_right p (1 - p)]

theorem boundRpow (k : ℕ) (p : ℝ) :
    bound k p = let b := max p (1 - p)
                b ^ 2 * (b ^ ((-1 : ℝ) / k) - 1) := by
  unfold bound direct
  dsimp only
  rw [neg_div, one_div, sub_eq_add_neg (2 : ℝ), Real.rpow_add (maxComplementPos p),
    Real.rpow_two]
  ring

-- The tangent to u ↦ u^r at u = c² has slope one when r c ^ (2r) = c².
private lemma directTangent {k : ℕ} {r c : ℝ}
    (hr : r = 1 - 1 / (2 * (k : ℝ))) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hc : 0 < c)
    (hs : r * direct k c = c ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    direct k x - x ^ 2 ≤ direct k c - c ^ 2 := by
  have he (z : ℝ) (hz : 0 ≤ z) : direct k z = (z ^ 2) ^ r := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz]
    unfold direct
    rw [hr]
    congr 1
    ring
  have hd : 0 < direct k c := Real.rpow_pos_of_pos hc _
  have ht := rpow_one_add_le_one_add_mul_self
    (s := x ^ 2 / c ^ 2 - 1) (by linarith [show 0 ≤ x ^ 2 / c ^ 2 by positivity]) hr₀.le hr₁
  rw [add_sub_cancel, Real.div_rpow (sq_nonneg x) (sq_nonneg c), ← he x hx, ← he c hc.le,
    div_le_iff₀ hd] at ht
  have hcancel : (x ^ 2 / c ^ 2 - 1) * (r * direct k c) = x ^ 2 - c ^ 2 := by
    rw [hs, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul]
  linarith only [ht, hcancel]

private lemma optimumData {k : ℕ} (hk : 1 ≤ k) :
    let r := 1 - 1 / (2 * (k : ℝ))
    let c := r ^ k
    0 < r ∧ r ≤ 1 ∧ c ∈ Set.Icc ((1 : ℝ) / 2) 1 ∧
      r * direct k c = c ^ 2 ∧
      (k : ℝ) * (direct k c - c ^ 2) = r ^ (2 * k - 1) / 2 := by
  let r := 1 - 1 / (2 * (k : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hr₀ : 0 < r := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hr₁ : r ≤ 1 := sub_le_self _ (by positivity)
  have hc : 1 / 2 ≤ r ^ k := by
    calc
      (1 : ℝ) / 2 = 1 + (k : ℝ) * (r - 1) := by unfold r; field_simp; ring
      _ ≤ _ := one_add_mul_sub_le_pow (by linarith) _
  have hd : direct k (r ^ k) = r ^ (2 * k - 1) := by
    unfold direct
    rw [← Real.rpow_natCast_mul hr₀.le, ← Real.rpow_natCast r (2 * k - 1)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have hs : r * direct k (r ^ k) = (r ^ k) ^ 2 := by
    rw [hd, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), mul_comm 2 k, pow_mul]
  refine ⟨hr₀, hr₁, ⟨hc, pow_le_one₀ hr₀.le hr₁⟩, hs, ?_⟩
  change (k : ℝ) * (direct k (r ^ k) - (r ^ k) ^ 2) = r ^ (2 * k - 1) / 2
  rw [← hs, hd]
  unfold r
  field_simp
  ring

/-- Global upper bound for the scaled variance, valid even outside the unit interval. -/
theorem scaledBoundLe {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    (k : ℝ) * bound k p ≤ (1 - 1 / (2 * (k : ℝ))) ^ (2 * k - 1) / 2 := by
  obtain ⟨hr₀, hr₁, hc, hs, hv⟩ := optimumData hk
  rw [← hv]
  exact mul_le_mul_of_nonneg_left
    (directTangent rfl hr₀ hr₁ (lt_of_lt_of_le (by norm_num) hc.1) hs
      (maxComplementPos p).le) (by positivity)

/-- The maximizer in the upper half of the unit interval attains the bound. -/
theorem scaledBoundAttained {k : ℕ} (hk : 1 ≤ k) :
    let p := (1 - 1 / (2 * (k : ℝ))) ^ k
    p ∈ Set.Icc (0 : ℝ) 1 ∧
      (k : ℝ) * bound k p = (1 - 1 / (2 * (k : ℝ))) ^ (2 * k - 1) / 2 := by
  obtain ⟨_, _, hc, _, hv⟩ := optimumData hk
  refine ⟨⟨le_trans (by norm_num) hc.1, hc.2⟩, ?_⟩
  unfold bound
  rw [max_eq_left (by linarith [hc.1])]
  exact hv

/-- The exact maximum of the scaled variance over probability densities. -/
theorem scaledBoundMaximum {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest ((fun p : ℝ => (k : ℝ) * bound k p) '' Set.Icc (0 : ℝ) 1)
      ((1 - 1 / (2 * (k : ℝ))) ^ (2 * k - 1) / 2) := by
  obtain ⟨hp, he⟩ := scaledBoundAttained hk
  refine ⟨⟨_, hp, he⟩, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact scaledBoundLe hk p

end ProductEvents

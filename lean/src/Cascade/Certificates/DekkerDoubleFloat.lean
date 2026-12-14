import Cascade.Specs.EnginePhase2Spec

/-! # Dekker double-float arithmetic

Error-free sums, addition and comparison of double-floats, and the behavior of
conversion from a wider format under radix-two round-to-nearest.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext
namespace Dekker

private abbrev pow2 (e : ℤ) : ℝ := (2 : ℝ) ^ e

private theorem pow2_pos (e : ℤ) : 0 < pow2 e := by positivity

private theorem pow2_add (e f : ℤ) : pow2 (e + f) = pow2 e * pow2 f := by
  exact zpow_add₀ (by norm_num) e f

private theorem pow2_mono : Monotone pow2 :=
  (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone

private theorem pow2_nat (p : ℕ) : pow2 (p : ℤ) = ((2 ^ p : ℤ) : ℝ) := by
  simp only [pow2, zpow_natCast, Int.cast_pow, Int.cast_ofNat]

private theorem fmt_zero (p : ℕ) : (0 : ℝ) ∈ Fmt p :=
  ⟨0, 0, by simp only [abs_zero]; positivity, by simp⟩

private theorem fmt_neg {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) : -x ∈ Fmt p := by
  rcases hx with ⟨m, e, hm, rfl⟩
  exact ⟨-m, e, by rwa [abs_neg], by push_cast; ring⟩

private theorem fmt_scale {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) (e : ℤ) :
    x * pow2 e ∈ Fmt p := by
  rcases hx with ⟨m, f, hm, rfl⟩
  refine ⟨m, f + e, hm, ?_⟩
  change (m : ℝ) * pow2 f * pow2 e = (m : ℝ) * pow2 (f + e)
  rw [pow2_add]
  ring

private theorem fmt_two_mul {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) : 2 * x ∈ Fmt p := by
  rw [mul_comm 2 x]
  simpa only [pow2, zpow_one] using fmt_scale hx 1

private theorem fmt_half {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) : x / 2 ∈ Fmt p := by
  simpa only [pow2, _root_.zpow_neg_one, div_eq_mul_inv] using fmt_scale hx (-1)

private theorem fmt_pow2 {p : ℕ} (hp : 1 ≤ p) (e : ℤ) : pow2 e ∈ Fmt p := by
  refine ⟨1, e, ?_, by simp⟩
  have h : (2 : ℤ) ^ 1 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  norm_num at h ⊢
  omega

private theorem rn_fix {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {x : ℝ}
    (hx : x ∈ Fmt p) : rn x = x := by
  have h := hr.nearest x x hx
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h.symm

private theorem rn_lower {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {x lo : ℝ}
    (hlo : lo ∈ Fmt p) (hx : lo ≤ x) : lo ≤ rn x := by
  by_contra! h
  have hdist := hr.nearest x lo hlo
  rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hx)), abs_of_nonneg (sub_nonneg.mpr hx)]
    at hdist
  linarith

private theorem rn_upper {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {x hi : ℝ}
    (hhi : hi ∈ Fmt p) (hx : x ≤ hi) : rn x ≤ hi := by
  by_contra! h
  have hdist := hr.nearest x hi hhi
  rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans h.le)), abs_of_nonpos (sub_nonpos.mpr hx)]
    at hdist
  linarith

private theorem rn_reflect {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) :
    IsRN p (fun x => -rn (-x)) := by
  refine ⟨fun x => fmt_neg (hr.mem (-x)), ?_⟩
  intro x y hy
  have habs (a b : ℝ) : |-a - -b| = |a - b| := by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  change |x - -rn (-x)| ≤ |x - y|
  rw [← habs x (-rn (-x)), ← habs x y, neg_neg]
  exact hr.nearest (-x) (-y) (fmt_neg hy)

private def OnGrid (e : ℤ) (x : ℝ) : Prop := ∃ m : ℤ, x = (m : ℝ) * pow2 e

private theorem grid_of_exponent {e f : ℤ} (hef : e ≤ f) (m : ℤ) :
    OnGrid e ((m : ℝ) * pow2 f) := by
  let n := (f - e).toNat
  have hn : (n : ℤ) = f - e := Int.toNat_of_nonneg (sub_nonneg.mpr hef)
  have hf : f = (n : ℤ) + e := by omega
  refine ⟨m * 2 ^ n, ?_⟩
  rw [hf, pow2_add, pow2_nat]
  push_cast
  ring

private theorem grid_add {e : ℤ} {x y : ℝ} (hx : OnGrid e x) (hy : OnGrid e y) :
    OnGrid e (x + y) := by
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  exact ⟨m + n, by push_cast; ring⟩

private theorem grid_sub {e : ℤ} {x y : ℝ} (hx : OnGrid e x) (hy : OnGrid e y) :
    OnGrid e (x - y) := by
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  exact ⟨m - n, by push_cast; ring⟩

private theorem fmt_of_grid_bound {p : ℕ} {e m : ℤ} {x : ℝ} (hx : OnGrid e x)
    (hm : |m| < 2 ^ p) (h : |x| ≤ |(m : ℝ) * pow2 e|) : x ∈ Fmt p := by
  obtain ⟨n, rfl⟩ := hx
  have he := pow2_pos e
  simp only [abs_mul, abs_of_pos he] at h
  have hn : |(n : ℝ)| ≤ |(m : ℝ)| := le_of_mul_le_mul_right h he
  exact ⟨n, e, (show |n| ≤ |m| by exact_mod_cast hn).trans_lt hm, rfl⟩

private theorem abs_lt_pow2_of_repr {p : ℕ} {m e : ℤ} (hm : |m| < 2 ^ p) :
    |(m : ℝ) * pow2 e| < pow2 ((p : ℤ) + e) := by
  rw [abs_mul, abs_of_pos (pow2_pos e), pow2_add, pow2_nat]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (pow2_pos e)

/-- Above the last binade with finer spacing, every representable value lies on this grid. -/
private theorem grid_of_fmt_of_large {p : ℕ} {x : ℝ} {e : ℤ}
    (hx : x ∈ Fmt p) (h : pow2 ((p : ℤ) + e - 1) ≤ |x|) : OnGrid e x := by
  rcases hx with ⟨m, f, hm, rfl⟩
  refine grid_of_exponent (m := m) ?_
  by_contra! hfe
  have hf : (p : ℤ) + f ≤ (p : ℤ) + e - 1 := by omega
  exact (not_lt_of_ge h) ((abs_lt_pow2_of_repr hm (e := f)).trans_le (pow2_mono hf))

private theorem rn_grid {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {e : ℤ} {x : ℝ} (hx : OnGrid e x) : OnGrid e (rn x) := by
  obtain ⟨m, rfl⟩ := hx
  by_cases hm : |m| < 2 ^ p
  · rw [rn_fix hr (show (m : ℝ) * pow2 e ∈ Fmt p from ⟨m, e, hm, rfl⟩)]
    exact ⟨m, rfl⟩
  · let t := pow2 ((p : ℤ) + e)
    have ht : t ∈ Fmt p := fmt_pow2 hp _
    have hlarge : t ≤ |(m : ℝ) * pow2 e| := by
      dsimp [t]
      rw [pow2_add, pow2_nat, abs_mul, abs_of_pos (pow2_pos e)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_gt hm)) (pow2_pos e).le
    have hlower : t ≤ |rn ((m : ℝ) * pow2 e)| := by
      rcases le_or_gt 0 ((m : ℝ) * pow2 e) with h | h
      · rw [abs_of_nonneg h] at hlarge
        exact (rn_lower hr ht hlarge).trans (le_abs_self _)
      · rw [abs_of_neg h] at hlarge
        have hu := rn_upper hr (fmt_neg ht) (show (m : ℝ) * pow2 e ≤ -t by linarith)
        exact (show t ≤ -rn ((m : ℝ) * pow2 e) by linarith).trans (neg_le_abs _)
    have hstep : pow2 ((p : ℤ) + e - 1) ≤ t :=
      pow2_mono (show (p : ℤ) + e - 1 ≤ (p : ℤ) + e by omega)
    exact grid_of_fmt_of_large (hr.mem _) (hstep.trans hlower)

private theorem add_error_le_left {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {a b : ℝ}
    (hb : b ∈ Fmt p) : |a + b - rn (a + b)| ≤ |a| := by
  simpa only [add_sub_cancel_right] using hr.nearest (a + b) b hb

private theorem add_error_le_right {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {a b : ℝ}
    (ha : a ∈ Fmt p) : |a + b - rn (a + b)| ≤ |b| := by
  rw [add_comm a b]
  exact add_error_le_left hr ha

private theorem add_error {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) : a + b - rn (a + b) ∈ Fmt p := by
  have hleft := add_error_le_left hr (a := a) hb
  have hright := add_error_le_right hr (b := b) ha
  rcases ha with ⟨m, e, hm, rfl⟩
  rcases hb with ⟨n, f, hn, rfl⟩
  have hg := grid_add (grid_of_exponent (min_le_left e f) m)
    (grid_of_exponent (min_le_right e f) n)
  have hd := grid_sub hg (rn_grid hp hr hg)
  rcases le_total e f with hef | hfe
  · rw [min_eq_left hef] at hd
    exact fmt_of_grid_bound hd hm hleft
  · rw [min_eq_right hfe] at hd
    exact fmt_of_grid_bound hd hn hright

private theorem sub_exact {p : ℕ} {x y : ℝ} (hx : x ∈ Fmt p) (hy : y ∈ Fmt p)
    (hl : y / 2 ≤ x) (hu : x ≤ 2 * y) : x - y ∈ Fmt p := by
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hleft : |x - y| ≤ |x| := by rw [abs_of_nonneg hx0, abs_le]; constructor <;> linarith
  have hright : |x - y| ≤ |y| := by rw [abs_of_nonneg hy0, abs_le]; constructor <;> linarith
  rcases hx with ⟨m, e, hm, rfl⟩
  rcases hy with ⟨n, f, hn, rfl⟩
  rcases le_total e f with hef | hfe
  · exact fmt_of_grid_bound (grid_sub ⟨m, rfl⟩ (grid_of_exponent hef n)) hm hleft
  · exact fmt_of_grid_bound (grid_sub (grid_of_exponent hfe m) ⟨n, rfl⟩) hn hright

private theorem quick_gap_nonneg {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (ha0 : 0 ≤ a) (hab : |b| ≤ a) :
    rn (a + b) - a ∈ Fmt p := by
  obtain ⟨hbl, hbu⟩ := abs_le.mp hab
  rcases le_or_gt 0 b with hb0 | hb0
  · have hlo := rn_lower hr ha (x := a + b) (by linarith only [hb0])
    exact sub_exact (hr.mem _) ha ((by linarith only [ha0] : a / 2 ≤ a).trans hlo)
      (rn_upper hr (fmt_two_mul ha) (by linarith only [hbu]))
  · rcases le_or_gt (-a / 2) b with hbhalf | hbhalf
    · exact sub_exact (hr.mem _) ha (rn_lower hr (fmt_half ha) (by linarith))
        (by linarith [rn_upper hr ha (x := a + b) (by linarith)])
    · have hsum : a + b ∈ Fmt p := by
        simpa only [sub_neg_eq_add] using
          sub_exact ha (fmt_neg hb) (by linarith only [hbl, ha0]) (by linarith only [hbhalf])
      rw [rn_fix hr hsum, add_comm a b, add_sub_cancel_right]
      exact hb

private theorem neg_add' (a b : ℝ) : -a + -b = -(a + b) := by ring
private theorem neg_sub' (a b : ℝ) : -a - -b = -(a - b) := by ring

private theorem quick_gap {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hab : |b| ≤ |a|) :
    rn (a + b) - a ∈ Fmt p := by
  rcases le_or_gt 0 a with ha0 | ha0
  · exact quick_gap_nonneg hr ha hb ha0 (by rwa [abs_of_nonneg ha0] at hab)
  · have h := quick_gap_nonneg (rn_reflect hr) (fmt_neg ha) (fmt_neg hb) (neg_nonneg.mpr ha0.le)
      (by simpa only [abs_neg, abs_of_neg ha0] using hab)
    change -rn (-(-a + -b)) - -a ∈ Fmt p at h
    simpa only [neg_add', neg_neg, neg_sub'] using fmt_neg h

private theorem quick_pair {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hab : |b| ≤ |a|) :
    quickTwoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  unfold quickTwoSum
  rw [rn_fix hr (quick_gap hr ha hb hab),
    show b - (rn (a + b) - a) = a + b - rn (a + b) by ring,
    rn_fix hr (add_error hp hr ha hb)]

private theorem two_pair_of_gaps {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p)
    (hs : rn (a + b) - rn (rn (a + b) - a) ∈ Fmt p)
    (hv : b - rn (rn (a + b) - a) ∈ Fmt p) :
    twoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  let s := rn (a + b)
  let v := rn (s - a)
  have hδ : a + b - s ∈ Fmt p := add_error hp hr ha hb
  have hη : s - a - v ∈ Fmt p := by
    change s - a - rn (s - a) ∈ Fmt p
    rw [sub_eq_add_neg s a]
    exact add_error hp hr (hr.mem (a + b)) (fmt_neg ha)
  have hneg : a - (s - v) ∈ Fmt p := by
    rw [show a - (s - v) = -(s - a - v) by ring]
    exact fmt_neg hη
  change (s, rn (rn (a - rn (s - v)) + rn (b - v))) = (s, a + b - s)
  change s - v ∈ Fmt p at hs
  change b - v ∈ Fmt p at hv
  rw [rn_fix hr hs, rn_fix hr hneg, rn_fix hr hv,
    show a - (s - v) + (b - v) = a + b - s by ring, rn_fix hr hδ]

private theorem two_pair_small {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hab : |b| ≤ |a|) :
    twoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  apply two_pair_of_gaps hp hr ha hb
  · rw [rn_fix hr (quick_gap hr ha hb hab), show rn (a + b) - (rn (a + b) - a) = a by ring]
    exact ha
  · rw [rn_fix hr (quick_gap hr ha hb hab), show b - (rn (a + b) - a) = a + b - rn (a + b) by ring]
    exact add_error hp hr ha hb

private theorem small_rounding_error {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hb0 : 0 ≤ b) (hab : |a| < b) :
    |a + b - rn (a + b)| ≤ b / 2 := by
  obtain ⟨hal, hau⟩ := abs_lt.mp hab
  by_cases h : |a| ≤ b / 2
  · exact (add_error_le_left hr hb).trans h
  · have hlt : b / 2 < |a| := lt_of_not_ge h
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at hlt
      have hd := hr.nearest (a + b) (2 * b) (fmt_two_mul hb)
      rw [abs_of_nonpos (by linarith only [hau] : a + b - 2 * b ≤ 0)] at hd
      linarith only [hd, hlt]
    · rw [abs_of_neg ha0] at hlt
      have hsum : a + b ∈ Fmt p := by
        simpa only [sub_neg_eq_add, add_comm b a] using
          sub_exact hb (fmt_neg ha) (by linarith only [hal, hb0]) (by linarith only [hlt])
      rw [rn_fix hr hsum, sub_self, abs_zero]
      exact div_nonneg hb0 (by norm_num)

private theorem two_gap_large {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hb0 : 0 ≤ b) (hab : |a| < b) :
    rn (a + b) - rn (rn (a + b) - a) ∈ Fmt p := by
  let s := rn (a + b)
  let v := rn (s - a)
  have hs : s ∈ Fmt p := hr.mem _
  have hv : v ∈ Fmt p := hr.mem _
  obtain ⟨hal, hau⟩ := abs_lt.mp hab
  change s - v ∈ Fmt p
  rcases le_or_gt 0 a with ha0 | ha0
  · have hs2 : 2 * a ≤ s := rn_lower hr (fmt_two_mul ha) (by linarith)
    have hvl : s / 2 ≤ v := rn_lower hr (fmt_half hs) (by linarith)
    have hvu : v ≤ s := rn_upper hr hs (by linarith)
    exact sub_exact hs hv (by linarith) (by linarith)
  · rcases le_or_gt a (-b / 2) with hahalf | hahalf
    · have hsum : a + b ∈ Fmt p := by
        simpa only [sub_neg_eq_add, add_comm b a] using
          sub_exact hb (fmt_neg ha) (by linarith) (by linarith)
      have heq : s = a + b := rn_fix hr hsum
      have hveq : v = b := by
        change rn (s - a) = b
        rw [heq, add_comm a b, add_sub_cancel_right, rn_fix hr hb]
      rw [heq, hveq, add_sub_cancel_right]
      exact ha
    · have hsl : b / 2 ≤ s := rn_lower hr (fmt_half hb) (by linarith)
      have hs0 : 0 ≤ s := (div_nonneg hb0 (by norm_num)).trans hsl
      have hvl : s ≤ v := rn_lower hr hs (by linarith)
      have hvu : v ≤ 2 * s := rn_upper hr (fmt_two_mul hs) (by linarith)
      exact sub_exact hs hv (by linarith only [hvu]) (by linarith only [hs0, hvl])

private theorem two_pair_large_nonneg {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hb0 : 0 ≤ b) (hab : |a| < b) :
    twoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  apply two_pair_of_gaps hp hr ha hb (two_gap_large hr ha hb hb0 hab)
  obtain ⟨hl, hu⟩ := abs_le.mp (small_rounding_error hr ha hb hb0 hab)
  let v := rn (rn (a + b) - a)
  have hvl : b / 2 ≤ v := rn_lower hr (fmt_half hb) (by linarith)
  have hvu : v ≤ 2 * b := rn_upper hr (fmt_two_mul hb) (by linarith)
  exact sub_exact hb (hr.mem _) (by linarith) (by linarith)

private theorem two_pair {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) :
    twoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  rcases le_or_gt |b| |a| with hab | hab
  · exact two_pair_small hp hr ha hb hab
  rcases le_or_gt 0 b with hb0 | hb0
  · exact two_pair_large_nonneg hp hr ha hb hb0 (by rwa [abs_of_nonneg hb0] at hab)
  · have h := two_pair_large_nonneg hp (rn_reflect hr) (fmt_neg ha) (fmt_neg hb)
      (neg_nonneg.mpr hb0.le) (by simpa only [abs_neg, abs_of_neg hb0] using hab)
    have he := congrArg (fun z : ℝ × ℝ => (-z.1, -z.2)) h
    simpa only [twoSum, neg_add', neg_sub', neg_neg] using he

end Dekker

open Dekker

theorem rn_error_representable : Spec2.rn_error_representable := by
  intro p rn hp hr a b ha hb
  exact add_error hp hr ha hb

theorem sterbenz : Spec2.sterbenz := by
  intro p x y hx hy hl hu
  exact sub_exact hx hy hl hu

theorem quick_two_sum_exact : Spec2.quick_two_sum_exact := by
  intro p rn hp hr a b ha hb hab
  rw [quick_pair hp hr ha hb hab]
  refine ⟨?_, rfl⟩
  change rn (a + b) + (a + b - rn (a + b)) = a + b
  ring

theorem two_sum_exact : Spec2.two_sum_exact := by
  intro p rn hp hr a b ha hb
  rw [two_pair hp hr ha hb]
  refine ⟨?_, rfl⟩
  change rn (a + b) + (a + b - rn (a + b)) = a + b
  ring

theorem df_add_error_identity : Spec2.df_add_error_identity := by
  intro p rn hp hr a b haHigh haLow hbHigh hbLow hcontract
  obtain ⟨hC, hW⟩ := hcontract
  have hhigh := (two_sum_exact p rn hp hr a.1 b.1 haHigh hbHigh).1
  have htail := (two_sum_exact p rn hp hr a.2 b.2 haLow hbLow).1
  have hmid := (quick_two_sum_exact p rn hp hr (twoSum rn a.1 b.1).1 (dfAddC rn a b)
    (hr.mem _) (hr.mem _) hC).1
  change (dfAddV rn a b).1 + (dfAddV rn a b).2 =
    (twoSum rn a.1 b.1).1 + dfAddC rn a b at hmid
  have hout := (quick_two_sum_exact p rn hp hr (dfAddV rn a b).1 (dfAddW rn a b)
    (hr.mem _) (hr.mem _) hW).1
  change val (dfAdd rn a b) = (dfAddV rn a b).1 + dfAddW rn a b at hout
  unfold val at hout ⊢
  unfold dfAddErr
  linarith only [hhigh, htail, hmid, hout]

namespace Dekker

private theorem quick_fixed {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) {s e : ℝ}
    (h : rn (s + e) = s) (he : e ∈ Fmt p) : quickTwoSum rn s e = (s, e) := by
  simp [quickTwoSum, h, rn_fix hr (fmt_zero p), rn_fix hr he]

private theorem two_pair_zero {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) :
    twoSum rn 0 0 = (0, 0) := by
  simp [twoSum, rn_fix hr (fmt_zero p)]

end Dekker

theorem df_add_single_exact : Spec2.df_add_single_exact := by
  intro p rn hp hr x y hx hy
  let s := rn (x + y)
  let e := x + y - s
  have hpair : twoSum rn x y = (s, e) := two_pair hp hr hx hy
  have he : e ∈ Fmt p := add_error hp hr hx hy
  have hsum : s + e = x + y := by dsimp [e]; ring
  have hquick : quickTwoSum rn s e = (s, e) := quick_fixed hr (by rw [hsum]) he
  have hC : dfAddC rn (x, 0) (y, 0) = e := by
    simp [dfAddC, hpair, two_pair_zero hr, rn_fix hr he]
  have hV : dfAddV rn (x, 0) (y, 0) = (s, e) := by
    simp [dfAddV, hpair, hC, hquick]
  have hW : dfAddW rn (x, 0) (y, 0) = e := by
    simp [dfAddW, hV, two_pair_zero hr, rn_fix hr he]
  have hout : dfAdd rn (x, 0) (y, 0) = (s, e) := by
    simp [dfAdd, hV, hW, hquick]
  rw [hout, hpair]
  exact ⟨rfl, hsum⟩

theorem df_sub_single_exact : Spec2.df_sub_single_exact := by
  intro p rn hp hr x y hx hy
  simpa only [dfSub, dfNeg, neg_zero, sub_eq_add_neg] using
    (df_add_single_exact p rn hp hr x (-y) hx (fmt_neg hy)).2

theorem df_normalized_sign : Spec2.df_normalized_sign := by
  intro p rn _ hr hi lo _ hhi
  by_cases h : hi = 0
  · simp [h]
  · simp only [h, false_and, or_false]
    constructor
    · intro hneg
      by_contra! hsum
      rw [hhi] at hneg
      exact (not_lt_of_ge (rn_lower hr (fmt_zero p) hsum)) hneg
    · intro hneg
      have hnonpos := rn_upper hr (fmt_zero p) hneg.le
      rw [← hhi] at hnonpos
      exact lt_of_le_of_ne hnonpos h

theorem df_lt_exact_sign : Spec2.df_lt_exact_sign := by
  intro p rn hp hr a b hcontract
  let v := (dfAddV rn a (dfNeg b)).1
  let w := dfAddW rn a (dfNeg b)
  have hpair : dfSub rn a b = (rn (v + w), v + w - rn (v + w)) :=
    quick_pair hp hr (hr.mem _) (hr.mem _) hcontract.2
  have hlo : (dfSub rn a b).2 ∈ Fmt p := by
    change (quickTwoSum rn v w).2 ∈ Fmt p
    exact hr.mem _
  have hhi : (dfSub rn a b).1 = rn (val (dfSub rn a b)) := by
    rw [hpair]
    change rn (v + w) = rn (rn (v + w) + (v + w - rn (v + w)))
    congr 1
    ring
  exact df_normalized_sign p rn hp hr _ _ hlo hhi

theorem df_lt_single_exact : Spec2.df_lt_single_exact := by
  intro p rn hp hr x y hx hy
  have hpair : dfSub rn (x, 0) (y, 0) = twoSum rn x (-y) := by
    simpa only [dfSub, dfNeg, neg_zero] using
      (df_add_single_exact p rn hp hr x (-y) hx (fmt_neg hy)).1
  have hval := df_sub_single_exact p rn hp hr x y hx hy
  have hlo : (dfSub rn (x, 0) (y, 0)).2 ∈ Fmt p := by
    rw [hpair]
    exact hr.mem _
  have hhi : (dfSub rn (x, 0) (y, 0)).1 = rn (val (dfSub rn (x, 0) (y, 0))) := by
    rw [hval, hpair, sub_eq_add_neg, twoSum]
  have hsign := df_normalized_sign p rn hp hr _ _ hlo hhi
  change dfLt rn (x, 0) (y, 0) ↔ val (dfSub rn (x, 0) (y, 0)) < 0 at hsign
  rwa [hval, sub_neg] at hsign

theorem df_lt_exact_of_small_error : Spec2.df_lt_exact_of_small_error := by
  intro p rn hp hr a b haHigh haLow hbHigh hbLow hcontract herr
  rw [df_lt_exact_sign p rn hp hr a b hcontract]
  have hadd := df_add_error_identity p rn hp hr a (dfNeg b) haHigh haLow
    (fmt_neg hbHigh) (fmt_neg hbLow) hcontract
  have hneg : val (dfNeg b) = -val b := by
    change -b.1 + -b.2 = -(b.1 + b.2)
    ring
  rw [hneg, ← sub_eq_add_neg] at hadd
  change val (dfAdd rn a (dfNeg b)) < 0 ↔ val a < val b
  rw [hadd]
  constructor
  · intro h
    by_contra! hab
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at herr
    linarith [neg_abs_le (dfAddErr rn a (dfNeg b))]
  · intro h
    rw [abs_of_neg (sub_neg.mpr h)] at herr
    linarith [le_abs_self (dfAddErr rn a (dfNeg b))]

theorem from_f64_exact_iff : Spec2.from_f64_exact_iff := by
  intro p rn _ hr x
  change rn x + rn (x - rn x) = x ↔ x - rn x ∈ Fmt p
  constructor
  · intro h
    have he : rn (x - rn x) = x - rn x := by linarith
    rw [← he]
    exact hr.mem _
  · intro h
    rw [rn_fix hr h]
    ring

namespace Dekker

private theorem truncation_example (rn : ℝ → ℝ) (hr : IsRN 24 rn) :
    ((1 : ℝ) + pow2 (-24) + pow2 (-52)) - rn (1 + pow2 (-24) + pow2 (-52)) ∉ Fmt 24 := by
  let x : ℝ := 1 + pow2 (-24) + pow2 (-52)
  let hi : ℝ := 1 + pow2 (-23)
  change x - rn x ∉ Fmt 24
  have hOne : (1 : ℝ) ∈ Fmt 24 := by simpa [pow2] using fmt_pow2 (p := 24) (by omega) 0
  have hHi : hi ∈ Fmt 24 := ⟨8388609, -23, by norm_num, by norm_num [hi, pow2]⟩
  have hlo : 1 ≤ rn x := rn_lower hr hOne (by norm_num [x, pow2])
  have hup : rn x ≤ hi := rn_upper hr hHi (by norm_num [x, hi, pow2])
  have hgridSize : pow2 ((24 : ℤ) + (-23) - 1) ≤ |rn x| := by
    have h1 : pow2 ((24 : ℤ) + (-23) - 1) = 1 := by norm_num [pow2]
    rw [h1]
    exact hlo.trans (le_abs_self (rn x))
  obtain ⟨m, hm⟩ := grid_of_fmt_of_large (e := -23) (hr.mem x) hgridSize
  have hmlo : (8388608 : ℤ) ≤ m := by
    rw [hm] at hlo
    have : (8388608 : ℝ) ≤ m := by norm_num [pow2] at hlo; linarith
    exact_mod_cast this
  have hmhi : m ≤ (8388609 : ℤ) := by
    rw [hm] at hup
    have : (m : ℝ) ≤ 8388609 := by norm_num [hi, pow2] at hup; linarith
    exact_mod_cast this
  have hrhi : rn x = hi := by
    rcases (show m = 8388608 ∨ m = 8388609 by omega) with he | he
    · have hOne' : rn x = 1 := by
        rw [hm, he]
        norm_num [pow2]
      have hn := hr.nearest x hi hHi
      rw [hOne'] at hn
      norm_num [x, hi, pow2] at hn
    · rw [hm, he]
      norm_num [hi, pow2]
  intro hres
  have hsize : pow2 ((24 : ℤ) + (-51) - 1) ≤ |x - rn x| := by
    rw [hrhi]
    norm_num [x, hi, pow2]
  obtain ⟨n, hn⟩ := grid_of_fmt_of_large (e := -51) hres hsize
  rw [hrhi] at hn
  have hodd : (n : ℝ) * 2 = -268435455 := by
    norm_num [x, hi, pow2] at hn
    linarith
  have hoddInt : n * 2 = -268435455 := by exact_mod_cast hodd
  omega

end Dekker

theorem from_f64_truncates : Spec2.from_f64_truncates := by
  intro rn hr
  constructor
  · exact ⟨4503599895805953, -52, by norm_num, by norm_num⟩
  · exact fun h => truncation_example rn hr ((from_f64_exact_iff 24 rn (by omega) hr _).1 h)

namespace Dekker

private theorem fmt_of_grid_le {p : ℕ} (hp : 1 ≤ p) {m e : ℤ}
    (hm0 : 0 ≤ m) (hm : m ≤ 2 ^ p) : (m : ℝ) * pow2 e ∈ Fmt p := by
  rcases hm.lt_or_eq with hm | hm
  · exact ⟨m, e, by rwa [abs_of_nonneg hm0], rfl⟩
  · rw [hm, ← pow2_nat, ← pow2_add]
    exact fmt_pow2 hp _

/-- The two adjacent grid points in the binade of a positive input are representable.
All other representable values lie outside their open interval. -/
private theorem nearest_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    ∃ y ∈ Fmt p, ∀ z ∈ Fmt p, |x - y| ≤ |x - z| := by
  obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2)
  let e := k + 1 - (p : ℤ)
  let d := pow2 e
  let m := ⌊x / d⌋
  let lo := (m : ℝ) * d
  let hi := ((m + 1 : ℤ) : ℝ) * d
  have hd : 0 < d := pow2_pos e
  have he : e ≤ k := by dsimp [e]; omega
  have hfloor : (m : ℝ) ≤ x / d := Int.floor_le _
  have hsucc : x / d < ((m + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one _
  have hlo : lo ≤ x := (le_div_iff₀ hd).mp hfloor
  have hhi : x ≤ hi := ((div_lt_iff₀ hd).mp hsucc).le
  have hbase : pow2 k ≤ lo := by
    obtain ⟨i, hi⟩ := (show OnGrid e (pow2 k) by simpa using grid_of_exponent he 1)
    have hile : i ≤ m := by
      apply Int.le_floor.mpr
      apply (le_div_iff₀ hd).mpr
      change (i : ℝ) * pow2 e ≤ x
      rwa [← hi]
    rw [hi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hile) hd.le
  have hm0 : 0 ≤ m := Int.le_floor.mpr (by simpa using div_nonneg hx.le hd.le)
  have hmp : m < (2 : ℤ) ^ p := by
    have hpEdge : pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
      change pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * pow2 e
      rw [← pow2_nat, ← pow2_add]
      congr 1
      dsimp [e]
      omega
    have hku' : x < ((2 ^ p : ℤ) : ℝ) * d := lt_of_lt_of_eq hku hpEdge
    exact_mod_cast hfloor.trans_lt ((div_lt_iff₀ hd).mpr hku')
  have hloMem : lo ∈ Fmt p := fmt_of_grid_le hp hm0 hmp.le
  have hhiMem : hi ∈ Fmt p := fmt_of_grid_le hp (m := m + 1) (by omega) (by omega)
  have hgap (z : ℝ) (hz : z ∈ Fmt p) : z ≤ lo ∨ hi ≤ z := by
    by_cases hzlo : z ≤ lo
    · exact Or.inl hzlo
    · have hlt : lo < z := lt_of_not_ge hzlo
      have hz0 : 0 ≤ z := ((pow2_pos k).trans_le hbase).le.trans hlt.le
      have hzsize : pow2 ((p : ℤ) + e - 1) ≤ |z| := by
        rw [show (p : ℤ) + e - 1 = k by dsimp [e]; omega, abs_of_nonneg hz0]
        exact hbase.trans hlt.le
      obtain ⟨j, hj⟩ := grid_of_fmt_of_large hz hzsize
      rw [hj] at hlt ⊢
      have hmj : m < j := by
        change (m : ℝ) * d < (j : ℝ) * d at hlt
        exact_mod_cast lt_of_mul_lt_mul_right hlt hd.le
      exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hmj) hd.le)
  have hloDist (z : ℝ) (hz : z ≤ lo) : |x - lo| ≤ |x - z| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr (hz.trans hlo))]
    exact sub_le_sub_left hz x
  have hhiDist (z : ℝ) (hz : hi ≤ z) : |x - hi| ≤ |x - z| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hhi), abs_of_nonpos (sub_nonpos.mpr (hhi.trans hz))]
    exact neg_le_neg (sub_le_sub_left hz x)
  by_cases h : |x - lo| ≤ |x - hi|
  · refine ⟨lo, hloMem, fun z hz => ?_⟩
    exact (hgap z hz).elim (hloDist z) (fun h' => h.trans (hhiDist z h'))
  · refine ⟨hi, hhiMem, fun z hz => ?_⟩
    exact (hgap z hz).elim (fun h' => (le_of_not_ge h).trans (hloDist z h')) (hhiDist z)

private theorem exists_nearest {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    ∃ y ∈ Fmt p, ∀ z ∈ Fmt p, |x - y| ≤ |x - z| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨y, hy, hnear⟩ := nearest_pos hp (neg_pos.mpr hx)
    refine ⟨-y, fmt_neg hy, fun z hz => ?_⟩
    have h := hnear (-z) (fmt_neg hz)
    rw [neg_sub', abs_neg] at h
    rwa [show x - -y = -(-x - y) by ring, abs_neg]
  · exact ⟨0, fmt_zero p, fun z _ => by simpa only [sub_self, abs_zero] using abs_nonneg (0 - z)⟩
  · exact nearest_pos hp hx

end Dekker

theorem exists_isRN : Spec2.exists_isRN := by
  intro p hp
  let rn (x : ℝ) := Classical.choose (exists_nearest hp x)
  refine ⟨rn, ⟨fun x => ?_, fun x => ?_⟩⟩
  · exact (Classical.choose_spec (exists_nearest hp x)).1
  · exact (Classical.choose_spec (exists_nearest hp x)).2

end CascadeVNext

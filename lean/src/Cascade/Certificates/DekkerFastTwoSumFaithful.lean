import Cascade.Certificates.DekkerDoubleFloat

/-! # Tight `ulp`-grid `FastTwoSum` exactness and faithful-rounding `df_add` bounds

Implements `Numenomics/pudding#159` as a standalone companion to
`Cascade.Certificates.DekkerDoubleFloat` without modifying any comparator-pinned
specification or proof:

1. **Tight `ulp`-grid exactness for `quickTwoSum`** (Jeannerod & Zimmermann,
   ARITH 2025, `hal-04875749`): defines `ulpGrid p b a` (`a ∈ ulp_p(b) ℤ`), proves
   `ulpGrid_of_abs_ge` (`|b| ≤ |a|` implies `ulpGrid p b a`), and proves
   `quickTwoSum_exact_of_ulpGrid` under arbitrary radix-2 round-to-nearest (`IsRN`).
2. **Discharging `df_add` contracts and RN closure for all normalized double-floats:**
   proves `df_add_ulp_contract_discharged`, `df_add_isNormalized`, and
   `df_add_error_identity_of_normalized` for all RN-normalized inputs (`p ≥ 3`) — including
   heavy cancellation where the classical magnitude contract `DfContract` fails
   (`df_contract_fails_on_cancellation`) — as well as `df_add_contract_discharged_no_cancel`
   and an explicit `O(u²)` RN error bound `df_add_rn_err_bound`.
3. **Faithful-rounding (`IsFaithful`) closure and explicit error bounds for `df_add`:**
   defines `IsFaithful p fl` (deterministic, value-dependent faithful choice of bracketing
   float) and the closed faithful normalization invariant `IsFaithfulNormalized p a`
   (`|a.2| ≤ 2 · 2^(-p) · |a.1|`), proves `IsRN → IsFaithful`, faithful closure
   (`quickTwoSum_faithfulNormalized`, `df_add_faithfulNormalized`), and explicit `O(u²)`
   error bounds `quickTwoSum_faithful_err`, `twoSum_faithful_err_abs_sum`,
   `twoSum_faithful_err`, and `df_add_faithful_err` (`≤ 15 · u² · (|val a| + |val b|)`
   for all `p ≥ 10`), instantiated at binary32 (`p = 24`) as `df_add_faithful_err_f32`
   (`≤ (15 / 16) · 2⁻⁴⁴ · (|val a| + |val b|)`, strictly `< 2⁻⁴⁴ · (|val a| + |val b|)`
   on nonzero inputs).
4. **Non-vacuity witnesses:** instantiates `quickTwoSum_exact_of_ulpGrid` on both a
   cancellation case and an inexact-sum case with `|a| < |b|`, constructs a genuinely
   non-RN faithful rounding (`flAway 24`), and instantiates `df_add_faithful_err_f32_lt`
   with non-RN `IsFaithful 24` and `IsFaithfulNormalized 24` inputs.

**Scope note:** These results assume an unbounded exponent (`Fmt p` — no subnormals,
flush-to-zero, overflow, or NaN) and no algebraic reassociation or FMA fusion (preserving
the written parenthesization of `b - (s - a)`). `IsFaithful p fl` models any deterministic,
value-dependent faithful choice of bracketing float (not independent per-operation rounding
of equal exact values). Exactness theorems (`DekkerDoubleFloat` and
`quickTwoSum_exact_of_ulpGrid`) require round-to-nearest (`IsRN`), which WGSL §15.7 does
not guarantee; under faithful rounding only the stated explicit `O(u²)` bounds hold.
Coverage is currently for `df_add` only (`df_two_prod` and `df_mul` are not yet proved
under faithful rounding); see `TRUSTED.md`.
-/

noncomputable section

open Cascade.Dekker

namespace Cascade.Certificates.DekkerFastTwoSumFaithful

/-! ## 1. Radix-2 grid helpers and faithful rounding (`IsFaithful`) -/

private abbrev pow2 (e : ℤ) : ℝ := (2 : ℝ) ^ e

private theorem pow2_pos (e : ℤ) : 0 < pow2 e := by positivity

private theorem pow2_add (e f : ℤ) : pow2 (e + f) = pow2 e * pow2 f :=
  zpow_add₀ (by norm_num) e f

private theorem pow2_sub (e f : ℤ) : pow2 (e - f) = pow2 e / pow2 f :=
  zpow_sub₀ (by norm_num) e f

private theorem pow2_mono : Monotone pow2 :=
  (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone

private theorem pow2_strictMono : StrictMono pow2 :=
  zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)

private theorem pow2_nat (p : ℕ) : pow2 (p : ℤ) = ((2 ^ p : ℤ) : ℝ) := by
  simp only [pow2, zpow_natCast, Int.cast_pow, Int.cast_ofNat]

private theorem fmt_zero (p : ℕ) : (0 : ℝ) ∈ Fmt p :=
  ⟨0, 0, by simp only [abs_zero]; positivity, by simp⟩

private theorem fmt_neg {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) : -x ∈ Fmt p := by
  rcases hx with ⟨m, e, hm, rfl⟩
  exact ⟨-m, e, by rwa [abs_neg], by push_cast; ring⟩

private theorem fmt_abs {p : ℕ} {x : ℝ} (hx : x ∈ Fmt p) : |x| ∈ Fmt p := by
  rcases le_or_gt 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg h]
    exact fmt_neg hx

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

private theorem fmt_of_grid_le {p : ℕ} (hp : 1 ≤ p) {m e : ℤ}
    (hm0 : 0 ≤ m) (hm : m ≤ 2 ^ p) : (m : ℝ) * pow2 e ∈ Fmt p := by
  rcases hm.lt_or_eq with hm | hm
  · exact ⟨m, e, by rwa [abs_of_nonneg hm0], rfl⟩
  · rw [hm, ← pow2_nat, ← pow2_add]
    exact fmt_pow2 hp _

private def OnGrid (e : ℤ) (x : ℝ) : Prop := ∃ m : ℤ, x = (m : ℝ) * pow2 e

private theorem grid_zero (e : ℤ) : OnGrid e 0 := ⟨0, by simp⟩

private theorem grid_of_exponent {e f : ℤ} (hef : e ≤ f) (m : ℤ) :
    OnGrid e ((m : ℝ) * pow2 f) := by
  let n := (f - e).toNat
  have hn : (n : ℤ) = f - e := Int.toNat_of_nonneg (sub_nonneg.mpr hef)
  have hf : f = (n : ℤ) + e := by omega
  refine ⟨m * 2 ^ n, ?_⟩
  rw [hf, pow2_add, pow2_nat]
  push_cast
  ring

private theorem grid_mono {e f : ℤ} {x : ℝ} (hef : e ≤ f) (hx : OnGrid f x) :
    OnGrid e x := by
  rcases hx with ⟨m, rfl⟩
  exact grid_of_exponent hef m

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

private theorem grid_neg {e : ℤ} {x : ℝ} (hx : OnGrid e x) : OnGrid e (-x) := by
  rcases hx with ⟨m, rfl⟩
  exact ⟨-m, by push_cast; ring⟩

private theorem fmt_of_grid_bound {p : ℕ} {e m : ℤ} {x : ℝ} (hx : OnGrid e x)
    (hm : |m| < 2 ^ p) (h : |x| ≤ |(m : ℝ) * pow2 e|) : x ∈ Fmt p := by
  obtain ⟨n, rfl⟩ := hx
  have he := pow2_pos e
  simp only [abs_mul, abs_of_pos he] at h
  have hn : |(n : ℝ)| ≤ |(m : ℝ)| := le_of_mul_le_mul_right h he
  exact ⟨n, e, (show |n| ≤ |m| by exact_mod_cast hn).trans_lt hm, rfl⟩

private theorem fmt_of_grid_lt_pow2 {p : ℕ} {e : ℤ} {x : ℝ} (hx : OnGrid e x)
    (h : |x| < pow2 ((p : ℤ) + e)) : x ∈ Fmt p := by
  obtain ⟨n, rfl⟩ := hx
  have he := pow2_pos e
  rw [abs_mul, abs_of_pos he, pow2_add, pow2_nat] at h
  have hn : |(n : ℝ)| < ((2 ^ p : ℤ) : ℝ) := lt_of_mul_lt_mul_right h he.le
  exact ⟨n, e, by exact_mod_cast hn, rfl⟩

private theorem abs_lt_pow2_of_repr {p : ℕ} {m e : ℤ} (hm : |m| < 2 ^ p) :
    |(m : ℝ) * pow2 e| < pow2 ((p : ℤ) + e) := by
  rw [abs_mul, abs_of_pos (pow2_pos e), pow2_add, pow2_nat]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (pow2_pos e)

private theorem grid_of_fmt_of_large {p : ℕ} {x : ℝ} {e : ℤ}
    (hx : x ∈ Fmt p) (h : pow2 ((p : ℤ) + e - 1) ≤ |x|) : OnGrid e x := by
  rcases hx with ⟨m, f, hm, rfl⟩
  refine grid_of_exponent (m := m) ?_
  by_contra! hfe
  have hf : (p : ℤ) + f ≤ (p : ℤ) + e - 1 := by omega
  exact (not_lt_of_ge h) ((abs_lt_pow2_of_repr hm (e := f)).trans_le (pow2_mono hf))

private theorem grid_abs_ge_of_ne_zero {e : ℤ} {x : ℝ} (hx : OnGrid e x) (hx0 : x ≠ 0) :
    pow2 e ≤ |x| := by
  rcases hx with ⟨m, rfl⟩
  have hm : m ≠ 0 := by
    intro h
    apply hx0
    simp [h]
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  rw [abs_mul, abs_of_pos (pow2_pos e)]
  have h1' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
  linarith [mul_le_mul_of_nonneg_right h1' (pow2_pos e).le]

private theorem sub_exact {p : ℕ} {x y : ℝ} (hx : x ∈ Fmt p) (hy : y ∈ Fmt p)
    (hl : y / 2 ≤ x) (hu : x ≤ 2 * y) : x - y ∈ Fmt p :=
  Cascade.sterbenz p x y hx hy hl hu

private theorem neg_add' (a b : ℝ) : -a + -b = -(a + b) := by ring
private theorem neg_sub' (a b : ℝ) : -a - -b = -(a - b) := by ring

/-- Deterministic faithful rounding into `Fmt p`: every result is representable and no
representable value lies strictly between `x` and `fl x` (and exact values in `Fmt p` are
fixed). This strictly generalizes `IsRN` and models any deterministic, value-dependent
faithful choice of bracketing float — including IEEE-754 directed roundings (`RD`, `RU`,
`RZ`) and non-monotone value-dependent choices — covering deterministic faithful rounding
(without reassociation or FMA fusion) for `df_add`, though not independent per-operation
rounding of equal exact values. -/
structure IsFaithful (p : ℕ) (fl : ℝ → ℝ) : Prop where
  /-- Results are representable. -/
  mem : ∀ x, fl x ∈ Fmt p
  /-- No representable value separates `x` from `fl x`. -/
  no_between : ∀ x, ∀ y ∈ Fmt p, (x ≤ y → y < fl x → False) ∧ (fl x < y → y ≤ x → False)

/-- Every round-to-nearest function is faithful. -/
theorem isRN_to_isFaithful {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) : IsFaithful p rn where
  mem := hr.mem
  no_between := by
    intro x y hy
    constructor
    · intro hxy hyr
      have hdist := hr.nearest x y hy
      rw [abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyr.le)),
        abs_of_nonpos (sub_nonpos.mpr hxy)] at hdist
      linarith
    · intro hry hyx
      have hdist := hr.nearest x y hy
      rw [abs_of_nonneg (sub_nonneg.mpr (hry.le.trans hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
      linarith

theorem fl_fix {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) {x : ℝ}
    (hx : x ∈ Fmt p) : fl x = x := by
  rcases lt_trichotomy (fl x) x with h | h | h
  · exact False.elim ((hf.no_between x x hx).2 h le_rfl)
  · exact h
  · exact False.elim ((hf.no_between x x hx).1 le_rfl h)

theorem fl_lower {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) {x lo : ℝ}
    (hlo : lo ∈ Fmt p) (hx : lo ≤ x) : lo ≤ fl x := by
  by_contra! h
  exact (hf.no_between x lo hlo).2 h hx

theorem fl_upper {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) {x hi : ℝ}
    (hhi : hi ∈ Fmt p) (hx : x ≤ hi) : fl x ≤ hi := by
  by_contra! h
  exact (hf.no_between x hi hhi).1 hx h

theorem fl_abs_le {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) {x B : ℝ}
    (hB : B ∈ Fmt p) (hx : |x| ≤ B) : |fl x| ≤ B := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨fl_lower hf (fmt_neg hB) hl, fl_upper hf hB hu⟩

theorem fl_abs_ge {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) {x B : ℝ}
    (hB : B ∈ Fmt p) (hx : B ≤ |x|) : B ≤ |fl x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact (fl_lower hf hB hx).trans (le_abs_self _)
  · rw [abs_of_neg h] at hx
    have hu := fl_upper hf (fmt_neg hB) (by linarith)
    exact (by linarith : B ≤ -fl x).trans (neg_le_abs _)

theorem fl_reflect {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl) :
    IsFaithful p (fun x => -fl (-x)) where
  mem := fun x => fmt_neg (hf.mem (-x))
  no_between := by
    intro x y hy
    constructor
    · intro hxy hyf
      exact (hf.no_between (-x) (-y) (fmt_neg hy)).2 (by linarith) (by linarith)
    · intro hfy hyx
      exact (hf.no_between (-x) (-y) (fmt_neg hy)).1 (by linarith) (by linarith)

theorem fl_eq_zero_iff {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl) {x : ℝ} :
    fl x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hxpos : 0 < |x| := abs_pos.mpr hx
    obtain ⟨k, hkl, _⟩ := exists_mem_Ico_zpow hxpos (by norm_num : (1 : ℝ) < 2)
    have hge := fl_abs_ge hf (fmt_pow2 hp k) hkl
    rw [h, abs_zero] at hge
    linarith [pow2_pos k]
  · rintro rfl
    exact fl_fix hf (fmt_zero p)

theorem fl_grid {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {e : ℤ} {x : ℝ} (hx : OnGrid e x) : OnGrid e (fl x) := by
  obtain ⟨m, rfl⟩ := hx
  by_cases hm : |m| < 2 ^ p
  · rw [fl_fix hf (show (m : ℝ) * pow2 e ∈ Fmt p from ⟨m, e, hm, rfl⟩)]
    exact ⟨m, rfl⟩
  · let t := pow2 ((p : ℤ) + e)
    have ht : t ∈ Fmt p := fmt_pow2 hp _
    have hlarge : t ≤ |(m : ℝ) * pow2 e| := by
      dsimp [t]
      rw [pow2_add, pow2_nat, abs_mul, abs_of_pos (pow2_pos e)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_gt hm)) (pow2_pos e).le
    have hlower : t ≤ |fl ((m : ℝ) * pow2 e)| := fl_abs_ge hf ht hlarge
    have hstep : pow2 ((p : ℤ) + e - 1) ≤ t :=
      pow2_mono (show (p : ℤ) + e - 1 ≤ (p : ℤ) + e by omega)
    exact grid_of_fmt_of_large (hf.mem _) (hstep.trans hlower)

/-- Adjacent bracketing floats in the binade `[2^k, 2^(k+1))` of a positive `x`. -/
private theorem fl_err_lt_ulp_pos {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {x : ℝ} {k : ℤ} (hkl : pow2 k ≤ x) (hku : x < pow2 (k + 1)) :
    |fl x - x| < pow2 (k + 1 - (p : ℤ)) := by
  let e := k + 1 - (p : ℤ)
  let d := pow2 e
  let m := ⌊x / d⌋
  let lo := (m : ℝ) * d
  let hi := ((m + 1 : ℤ) : ℝ) * d
  have hd : 0 < d := pow2_pos e
  have hx : 0 < x := (pow2_pos k).trans_le hkl
  have hfloor : (m : ℝ) ≤ x / d := Int.floor_le _
  have hsucc : x / d < ((m + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one _
  have hlo : lo ≤ x := (le_div_iff₀ hd).mp hfloor
  have hhi : x < hi := (div_lt_iff₀ hd).mp hsucc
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
  have hfl_lo : lo ≤ fl x := fl_lower hf hloMem hlo
  have hfl_hi : fl x ≤ hi := fl_upper hf hhiMem hhi.le
  have hdiff : hi - lo = d := by
    dsimp [lo, hi]
    push_cast
    ring
  rcases hlo.eq_or_lt with heq | hlt
  · rw [← heq, fl_fix hf hloMem, sub_self, abs_zero]
    exact hd
  · rw [abs_lt]
    constructor <;> linarith

/-- Under faithful rounding, the error on any input in binade `[2^k, 2^(k+1))` is strictly
smaller than `ulp_p(x) = 2^(k + 1 - p)`. -/
theorem fl_err_lt_ulp {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {x : ℝ} {k : ℤ} (hkl : pow2 k ≤ |x|) (hku : |x| < pow2 (k + 1)) :
    |fl x - x| < pow2 (k + 1 - (p : ℤ)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hkl hku
    exact fl_err_lt_ulp_pos hp hf hkl hku
  · rw [abs_of_neg hx] at hkl hku
    have h := fl_err_lt_ulp_pos hp (fl_reflect hf) hkl hku
    simpa only [neg_neg, show -fl x - -x = -(fl x - x) by ring, abs_neg] using h

/-- If `|x| < 2^m`, then `|fl x - x| < 2^(m - p)`. -/
theorem fl_err_lt_of_abs_lt_pow2 {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {x : ℝ} {m : ℤ} (hx : |x| < pow2 m) :
    |fl x - x| < pow2 (m - (p : ℤ)) := by
  by_cases hx0 : x = 0
  · rw [hx0, fl_fix hf (fmt_zero p), sub_self, abs_zero]
    exact pow2_pos _
  · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx0) (by norm_num : (1 : ℝ) < 2)
    have hkm : k + 1 ≤ m := by
      by_contra! hmk
      have hle : pow2 m ≤ pow2 k := pow2_mono (by omega)
      linarith
    exact (fl_err_lt_ulp hp hf hkl hku).trans_le (pow2_mono (by omega))

/-- If `|x| ≤ 2^m`, then `|fl x - x| < 2^(m - p)`. -/
theorem fl_err_lt_of_abs_le_pow2 {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {x : ℝ} {m : ℤ} (hx : |x| ≤ pow2 m) :
    |fl x - x| < pow2 (m - (p : ℤ)) := by
  rcases hx.lt_or_eq with hlt | heq
  · exact fl_err_lt_of_abs_lt_pow2 hp hf hlt
  · have hmem : x ∈ Fmt p := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h] at heq
        rw [heq]
        exact fmt_pow2 hp m
      · rw [abs_of_neg h] at heq
        have : x = -pow2 m := by linarith
        rw [this]
        exact fmt_neg (fmt_pow2 hp m)
    rw [fl_fix hf hmem, sub_self, abs_zero]
    exact pow2_pos _

/-- Under faithful rounding, `|fl x - x| ≤ 2 · u · |x|` where `u = 2^(-p)` is unit roundoff. -/
theorem fl_err_le_two_u {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl) (x : ℝ) :
    |fl x - x| ≤ 2 * (2 : ℝ) ^ (-(p : ℤ)) * |x| := by
  by_cases hx0 : x = 0
  · rw [hx0, fl_fix hf (fmt_zero p), sub_self, abs_zero, mul_zero]
  · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx0) (by norm_num : (1 : ℝ) < 2)
    have hlt := fl_err_lt_ulp hp hf hkl hku
    have hpow : pow2 (k + 1 - (p : ℤ)) = 2 * pow2 (-(p : ℤ)) * pow2 k := by
      rw [show k + 1 - (p : ℤ) = (1 : ℤ) + (-(p : ℤ) + k) by omega,
        pow2_add, pow2_add]
      norm_num [pow2]
      ring
    rw [hpow] at hlt
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hkl (by positivity))

/-- Magnitude bound `|fl x| ≤ (1 + 2 u) |x|`. -/
theorem abs_fl_le {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl) (x : ℝ) :
    |fl x| ≤ (1 + 2 * (2 : ℝ) ^ (-(p : ℤ))) * |x| := by
  have herr := fl_err_le_two_u hp hf x
  have htri : |fl x| ≤ |x| + |fl x - x| := by
    have := abs_add_le x (fl x - x)
    rwa [add_sub_cancel] at this
  linarith

/-- Faithful rounding of a faithful rounding residual commits at most `2 · u² · |x|`. -/
theorem fl_residual_err {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl) (x : ℝ) :
    |fl (x - fl x) - (x - fl x)| ≤ 2 * (2 : ℝ) ^ (-2 * (p : ℤ)) * |x| := by
  by_cases hx0 : x = 0
  · rw [hx0, fl_fix hf (fmt_zero p), sub_self, fl_fix hf (fmt_zero p), sub_self, abs_zero, mul_zero]
  · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx0) (by norm_num : (1 : ℝ) < 2)
    have hr : |x - fl x| < pow2 (k + 1 - (p : ℤ)) := by
      rw [abs_sub_comm]
      exact fl_err_lt_ulp hp hf hkl hku
    have herr := fl_err_lt_of_abs_lt_pow2 hp hf hr
    have hpow : pow2 (k + 1 - (p : ℤ) - (p : ℤ)) = 2 * pow2 (-2 * (p : ℤ)) * pow2 k := by
      rw [show k + 1 - (p : ℤ) - (p : ℤ) = (1 : ℤ) + (-2 * (p : ℤ) + k) by omega,
        pow2_add, pow2_add]
      norm_num [pow2]
      ring
    rw [hpow] at herr
    exact herr.le.trans (mul_le_mul_of_nonneg_left hkl (by positivity))

/-- Under round-to-nearest, `|rn x - x| ≤ (1/2) ulp_p(x)` on `[2^k, 2^(k+1))`. -/
private theorem rn_err_le_half_ulp_pos {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {x : ℝ} {k : ℤ} (hkl : pow2 k ≤ x) (hku : x < pow2 (k + 1)) :
    |x - rn x| ≤ pow2 (k - (p : ℤ)) := by
  let e := k + 1 - (p : ℤ)
  let d := pow2 e
  let m := ⌊x / d⌋
  let lo := (m : ℝ) * d
  let hi := ((m + 1 : ℤ) : ℝ) * d
  have hd : 0 < d := pow2_pos e
  have hx : 0 < x := (pow2_pos k).trans_le hkl
  have hfloor : (m : ℝ) ≤ x / d := Int.floor_le _
  have hsucc : x / d < ((m + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one _
  have hlo : lo ≤ x := (le_div_iff₀ hd).mp hfloor
  have hhi : x < hi := (div_lt_iff₀ hd).mp hsucc
  have hm0 : 0 ≤ m := Int.le_floor.mpr (by simpa using div_nonneg hx.le hd.le)
  have hmp : m < (2 : ℤ) ^ p := by
    have hpEdge : pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
      change pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * pow2 e
      rw [← pow2_nat, ← pow2_add]
      congr 1
      dsimp [e]
      omega
    exact_mod_cast hfloor.trans_lt ((div_lt_iff₀ hd).mpr (lt_of_lt_of_eq hku hpEdge))
  have hloMem : lo ∈ Fmt p := fmt_of_grid_le hp hm0 hmp.le
  have hhiMem : hi ∈ Fmt p := fmt_of_grid_le hp (m := m + 1) (by omega) (by omega)
  have hhalf : d / 2 = pow2 (k - (p : ℤ)) := by
    dsimp [d, e]
    rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
    norm_num [pow2]
  have hdiff : hi - lo = d := by dsimp [lo, hi]; push_cast; ring
  rw [← hhalf]
  by_cases hmid : x - lo ≤ d / 2
  · exact (hr.nearest x lo hloMem).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hlo)])
  · exact (hr.nearest x hi hhiMem).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hhi.le)]
      linarith)

private theorem rn_reflect {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn) :
    IsRN p (fun x => -rn (-x)) where
  mem := fun x => fmt_neg (hr.mem (-x))
  nearest := by
    intro x y hy
    have habs (a b : ℝ) : |-a - -b| = |a - b| := by
      rw [show -a - -b = -(a - b) by ring, abs_neg]
    change |x - -rn (-x)| ≤ |x - y|
    rw [← habs x (-rn (-x)), ← habs x y, neg_neg]
    exact hr.nearest (-x) (-y) (fmt_neg hy)

theorem rn_err_le_half_ulp {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {x : ℝ} {k : ℤ} (hkl : pow2 k ≤ |x|) (hku : |x| < pow2 (k + 1)) :
    |x - rn x| ≤ pow2 (k - (p : ℤ)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hkl hku
    exact rn_err_le_half_ulp_pos hp hr hkl hku
  · rw [abs_of_neg hx] at hkl hku
    have h := rn_err_le_half_ulp_pos hp (rn_reflect hr) hkl hku
    simpa only [neg_neg, show -x - -rn x = -(x - rn x) by ring, abs_neg] using h

theorem rn_err_le_of_abs_le_pow2 {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {x : ℝ} {m : ℤ} (hx : |x| ≤ pow2 m) :
    |x - rn x| ≤ pow2 (m - 1 - (p : ℤ)) := by
  rcases hx.lt_or_eq with hlt | heq
  · by_cases hx0 : x = 0
    · rw [hx0, fl_fix (isRN_to_isFaithful hr) (fmt_zero p), sub_self, abs_zero]
      exact (pow2_pos _).le
    · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx0) (by norm_num : (1 : ℝ) < 2)
      have hkm : k ≤ m - 1 := by
        by_contra! hmk
        have hle : pow2 m ≤ pow2 k := pow2_mono (by omega)
        linarith
      exact (rn_err_le_half_ulp hp hr hkl hku).trans (pow2_mono (by omega))
  · have hmem : x ∈ Fmt p := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h] at heq; rw [heq]; exact fmt_pow2 hp m
      · rw [abs_of_neg h] at heq; rw [show x = -pow2 m by linarith]; exact fmt_neg (fmt_pow2 hp m)
    rw [fl_fix (isRN_to_isFaithful hr) hmem, sub_self, abs_zero]
    exact (pow2_pos _).le

theorem rn_err_le_u {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn) (x : ℝ) :
    |x - rn x| ≤ (2 : ℝ) ^ (-(p : ℤ)) * |x| := by
  by_cases hx0 : x = 0
  · rw [hx0, fl_fix (isRN_to_isFaithful hr) (fmt_zero p), sub_self, abs_zero, mul_zero]
  · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx0) (by norm_num : (1 : ℝ) < 2)
    have h := rn_err_le_half_ulp hp hr hkl hku
    rw [show k - (p : ℤ) = -(p : ℤ) + k by omega, pow2_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left hkl (by positivity))

/-! ## 2. Jeannerod & Zimmermann (ARITH 2025) `ulp`-grid exactness for `quickTwoSum` -/

/-- Exact `ulp`-grid predicate `a ∈ ulp_p(b) ℤ`: either `b = 0`, or `a` is an integer
multiple of the binade spacing `2^e` of `b` (where `2^(p + e - 1) ≤ |b| < 2^(p + e)`).
Strictly generalizes the classical Dekker magnitude contract `|b| ≤ |a|` to cancellation
regimes where `|a| < |b|`. -/
def ulpGrid (p : ℕ) (b a : ℝ) : Prop :=
  b = 0 ∨ ∃ e : ℤ, pow2 ((p : ℤ) + e - 1) ≤ |b| ∧ |b| < pow2 ((p : ℤ) + e) ∧
    ∃ m : ℤ, a = (m : ℝ) * pow2 e

/-- Classical Dekker condition `|b| ≤ |a|` implies `a ∈ ulp_p(b) ℤ`. -/
theorem ulpGrid_of_abs_ge {p : ℕ} {a b : ℝ} (ha : a ∈ Fmt p) (hab : |b| ≤ |a|) :
    ulpGrid p b a := by
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  · right
    obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hb0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k + 1 - (p : ℤ), ?_, ?_, ?_⟩
    · simpa only [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega] using hkl
    · simpa only [show (p : ℤ) + (k + 1 - (p : ℤ)) = k + 1 by omega] using hku
    · have hlarge : pow2 ((p : ℤ) + (k + 1 - (p : ℤ)) - 1) ≤ |a| := by
        simpa only [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega] using hkl.trans hab
      exact grid_of_fmt_of_large ha hlarge

/-- Zero always lies on every `ulp`-grid. -/
theorem ulpGrid_zero_right (p : ℕ) (b : ℝ) : ulpGrid p b 0 := by
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  · right
    obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr hb0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k + 1 - (p : ℤ), ?_, ?_, 0, by simp⟩
    · simpa only [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega] using hkl
    · simpa only [show (p : ℤ) + (k + 1 - (p : ℤ)) = k + 1 by omega] using hku

private theorem quick_gap_nonneg_faithful {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (ha0 : 0 ≤ a) (hab : |b| ≤ a) :
    fl (a + b) - a ∈ Fmt p := by
  obtain ⟨hbl, hbu⟩ := abs_le.mp hab
  rcases le_or_gt 0 b with hb0 | hb0
  · have hlo := fl_lower hf ha (x := a + b) (by linarith only [hb0])
    exact sub_exact (hf.mem _) ha ((by linarith only [ha0] : a / 2 ≤ a).trans hlo)
      (fl_upper hf (fmt_two_mul ha) (by linarith only [hbu]))
  · rcases le_or_gt (-a / 2) b with hbhalf | hbhalf
    · exact sub_exact (hf.mem _) ha (fl_lower hf (fmt_half ha) (by linarith))
        (by linarith [fl_upper hf ha (x := a + b) (by linarith)])
    · have hsum : a + b ∈ Fmt p := by
        simpa only [sub_neg_eq_add] using
          sub_exact ha (fmt_neg hb) (by linarith only [hbl, ha0]) (by linarith only [hbhalf])
      rw [fl_fix hf hsum, add_comm a b, add_sub_cancel_right]
      exact hb

private theorem quick_gap_abs_ge_faithful {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hab : |b| ≤ |a|) :
    fl (a + b) - a ∈ Fmt p := by
  rcases le_or_gt 0 a with ha0 | ha0
  · exact quick_gap_nonneg_faithful hf ha hb ha0 (by rwa [abs_of_nonneg ha0] at hab)
  · have h := quick_gap_nonneg_faithful (fl_reflect hf) (fmt_neg ha) (fmt_neg hb)
      (neg_nonneg.mpr ha0.le) (by simpa only [abs_neg, abs_of_neg ha0] using hab)
    change -fl (-(-a + -b)) - -a ∈ Fmt p at h
    simpa only [neg_add', neg_neg, neg_sub'] using fmt_neg h

private theorem quick_gap_ulpGrid_pos_b {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (hb : b ∈ Fmt p) (hbpos : 0 < b) (hab : |a| < b)
    {e : ℤ} (hbl : pow2 ((p : ℤ) + e - 1) ≤ b) (hbu : b < pow2 ((p : ℤ) + e))
    (hgrid : OnGrid e a) : fl (a + b) - a ∈ Fmt p := by
  have hbGrid : OnGrid e b := grid_of_fmt_of_large hb (by rwa [abs_of_nonneg hbpos.le])
  obtain ⟨ma, rfl⟩ := hgrid
  obtain ⟨mb, rfl⟩ := hbGrid
  have he := pow2_pos e
  have hmb_pos : 0 < mb := by
    have : (0 : ℝ) < (mb : ℝ) := pos_of_mul_pos_left hbpos he.le
    exact_mod_cast this
  have hmb_lt : mb < 2 ^ p := by
    rw [pow2_add, pow2_nat] at hbu
    have : (mb : ℝ) < ((2 ^ p : ℤ) : ℝ) := lt_of_mul_lt_mul_right hbu he.le
    exact_mod_cast this
  have hma_lt : |ma| < mb := by
    rw [abs_mul, abs_of_pos he] at hab
    have : |(ma : ℝ)| < (mb : ℝ) := lt_of_mul_lt_mul_right hab he.le
    exact_mod_cast this
  have hsum_pos : 0 < ma + mb := by
    have := neg_lt_of_abs_lt hma_lt
    omega
  have hsum_eq : (ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e = ((ma + mb : ℤ) : ℝ) * pow2 e := by
    push_cast; ring
  by_cases hlt : ma + mb < 2 ^ p
  · have hmem : (ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e ∈ Fmt p := by
      rw [hsum_eq]
      exact ⟨ma + mb, e, by rwa [abs_of_pos hsum_pos], rfl⟩
    rw [fl_fix hf hmem, add_sub_cancel_left]
    exact hb
  · have hge : (2 : ℤ) ^ p ≤ ma + mb := le_of_not_gt hlt
    have hlt2 : ma + mb < 2 * (2 : ℤ) ^ p := by
      have := lt_of_abs_lt hma_lt
      omega
    rcases Int.even_or_odd (ma + mb) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkpos : 0 < k := by omega
      have hklt : k < 2 ^ p := by omega
      have hmem : (ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e ∈ Fmt p := by
        refine ⟨k, e + 1, by rwa [abs_of_pos hkpos], ?_⟩
        rw [hsum_eq, hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast
        norm_num [pow2]
        ring
      rw [fl_fix hf hmem, add_sub_cancel_left]
      exact hb
    · let lo := (k : ℝ) * pow2 (e + 1)
      let hi := ((k + 1 : ℤ) : ℝ) * pow2 (e + 1)
      have hk0 : 0 ≤ k := by omega
      have hkle : k + 1 ≤ 2 ^ p := by omega
      have hloMem : lo ∈ Fmt p := fmt_of_grid_le hp hk0 (by omega)
      have hhiMem : hi ∈ Fmt p := fmt_of_grid_le hp (by omega) hkle
      have hlo_eq : lo = ((2 * k : ℤ) : ℝ) * pow2 e := by
        dsimp [lo]; rw [pow2_add]; push_cast; norm_num [pow2]; ring
      have hhi_eq : hi = ((2 * k + 2 : ℤ) : ℝ) * pow2 e := by
        dsimp [hi]; rw [pow2_add]; push_cast; norm_num [pow2]; ring
      have hlo_le : lo ≤ (ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e := by
        rw [hlo_eq, hsum_eq, hk]
        push_cast
        nlinarith [he]
      have hhi_ge : (ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e ≤ hi := by
        rw [hhi_eq, hsum_eq, hk]
        push_cast
        nlinarith [he]
      have hs_lo : lo ≤ fl ((ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e) := fl_lower hf hloMem hlo_le
      have hs_hi : fl ((ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e) ≤ hi := fl_upper hf hhiMem hhi_ge
      have hs_ge_pow : pow2 ((p : ℤ) + (e + 1) - 1) ≤
          |fl ((ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e)| := by
        have h2k : (2 : ℤ) ^ p ≤ 2 * k := by
          have hev : Even ((2 : ℤ) ^ p) := by
            obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
            rw [pow_succ']
            exact even_two_mul _
          rcases hev with ⟨r, hr⟩
          omega
        have hpow_le : pow2 ((p : ℤ) + (e + 1) - 1) ≤ lo := by
          rw [show (p : ℤ) + (e + 1) - 1 = (p : ℤ) + e by omega, pow2_add, pow2_nat, hlo_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2k) he.le
        exact (hpow_le.trans hs_lo).trans (le_abs_self _)
      obtain ⟨j, hj⟩ := grid_of_fmt_of_large (hf.mem _) hs_ge_pow
      have hjk1 : k ≤ j := by
        rw [hj] at hs_lo
        have : (k : ℝ) ≤ (j : ℝ) := le_of_mul_le_mul_right hs_lo (pow2_pos (e + 1))
        exact_mod_cast this
      have hjk2 : j ≤ k + 1 := by
        rw [hj] at hs_hi
        have : (j : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right hs_hi (pow2_pos (e + 1))
        exact_mod_cast this
      rcases (show j = k ∨ j = k + 1 by omega) with rfl | rfl
      · have hsub : fl ((ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e) - (ma : ℝ) * pow2 e =
            ((mb - 1 : ℤ) : ℝ) * pow2 e := by
          rw [hj, show (j : ℝ) * pow2 (e + 1) = lo from rfl, hlo_eq]
          have : (2 * j : ℤ) - ma = mb - 1 := by omega
          calc
            ((2 * j : ℤ) : ℝ) * pow2 e - (ma : ℝ) * pow2 e
                = (((2 * j : ℤ) - ma : ℤ) : ℝ) * pow2 e := by push_cast; ring
            _ = ((mb - 1 : ℤ) : ℝ) * pow2 e := by rw [this]
        rw [hsub]
        exact fmt_of_grid_le hp (by omega) (by omega)
      · have hsub : fl ((ma : ℝ) * pow2 e + (mb : ℝ) * pow2 e) - (ma : ℝ) * pow2 e =
            ((mb + 1 : ℤ) : ℝ) * pow2 e := by
          rw [hj, show ((k + 1 : ℤ) : ℝ) * pow2 (e + 1) = hi from rfl, hhi_eq]
          have : (2 * k + 2 : ℤ) - ma = mb + 1 := by omega
          calc
            ((2 * k + 2 : ℤ) : ℝ) * pow2 e - (ma : ℝ) * pow2 e
                = (((2 * k + 2 : ℤ) - ma : ℤ) : ℝ) * pow2 e := by push_cast; ring
            _ = ((mb + 1 : ℤ) : ℝ) * pow2 e := by rw [this]
        rw [hsub]
        exact fmt_of_grid_le hp (by omega) (by omega)

/-- Under **any** faithful rounding `fl` and the `ulp`-grid condition `a ∈ ulp_p(b) ℤ`,
the intermediate subtraction `fl (a + b) - a` of `quickTwoSum` is exact (representable). -/
theorem quick_gap_of_ulpGrid_faithful {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hgrid : ulpGrid p b a) :
    fl (a + b) - a ∈ Fmt p := by
  rcases le_or_gt |b| |a| with hab | hab
  · exact quick_gap_abs_ge_faithful hf ha hb hab
  · rcases hgrid with rfl | ⟨e, hbl, hbu, hga⟩
    · rw [abs_zero] at hab
      linarith [abs_nonneg a]
    · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
      · have h := quick_gap_ulpGrid_pos_b hp (fl_reflect hf) (fmt_neg hb) (neg_pos.mpr hbneg)
          (by simpa only [abs_neg, abs_of_neg hbneg] using hab)
          (by rwa [abs_of_neg hbneg] at hbl) (by rwa [abs_of_neg hbneg] at hbu) (grid_neg hga)
        change -fl (-(-a + -b)) - -a ∈ Fmt p at h
        simpa only [neg_add', neg_neg, neg_sub'] using fmt_neg h
      · rw [abs_zero] at hab
        linarith [abs_nonneg a]
      · exact quick_gap_ulpGrid_pos_b hp hf hb hbpos (by rwa [abs_of_nonneg hbpos.le] at hab)
          (by rwa [abs_of_nonneg hbpos.le] at hbl) (by rwa [abs_of_nonneg hbpos.le] at hbu) hga

/-- Under faithful rounding and `a ∈ ulp_p(b) ℤ`, `quickTwoSum` simplifies to
`(fl (a + b), fl (a + b - fl (a + b)))`. -/
theorem quickTwoSum_eq_faithful_of_ulpGrid {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p)
    (hf : IsFaithful p fl) {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p)
    (hgrid : ulpGrid p b a) :
    quickTwoSum fl a b = (fl (a + b), fl (a + b - fl (a + b))) := by
  unfold quickTwoSum
  rw [fl_fix hf (quick_gap_of_ulpGrid_faithful hp hf ha hb hgrid),
    show b - (fl (a + b) - a) = a + b - fl (a + b) by ring]

/-- **Jeannerod & Zimmermann (ARITH 2025, `hal-04875749`):** under round-to-nearest `IsRN`
and `a ∈ ulp_p(b) ℤ`, `quickTwoSum` computes `(rn (a + b), a + b - rn (a + b))` exactly. -/
theorem quickTwoSum_eq_of_ulpGrid {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hgrid : ulpGrid p b a) :
    quickTwoSum rn a b = (rn (a + b), a + b - rn (a + b)) := by
  have hf := isRN_to_isFaithful hr
  rw [quickTwoSum_eq_faithful_of_ulpGrid hp hf ha hb hgrid,
    fl_fix hf (Cascade.rn_error_representable p rn hp hr a b ha hb)]

/-- **Tight `ulp`-grid exactness of `quickTwoSum`:** `s + e = a + b` and `s = rn (a + b)`
whenever `a ∈ ulp_p(b) ℤ` (strictly generalizing `|b| ≤ |a|`). -/
theorem quickTwoSum_exact_of_ulpGrid {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hgrid : ulpGrid p b a) :
    (quickTwoSum rn a b).1 + (quickTwoSum rn a b).2 = a + b
      ∧ (quickTwoSum rn a b).1 = rn (a + b) := by
  rw [quickTwoSum_eq_of_ulpGrid hp hr ha hb hgrid]
  exact ⟨by ring, rfl⟩

/-! ## 3. Discharging `df_add` contracts for all normalized double-floats -/

/-- A double-float pair `(hi, lo)` is RN-normalized if both limbs lie in `Fmt p` and
`rn (hi + lo) = hi`. -/
def IsNormalized (p : ℕ) (rn : ℝ → ℝ) (a : ℝ × ℝ) : Prop :=
  a.1 ∈ Fmt p ∧ a.2 ∈ Fmt p ∧ rn (a.1 + a.2) = a.1

/-- Generalized `ulp`-grid contract for the two `quickTwoSum` calls inside `df_add`. -/
def DfUlpContract (p : ℕ) (fl : ℝ → ℝ) (a b : ℝ × ℝ) : Prop :=
  ulpGrid p (dfAddC fl a b) (twoSum fl a.1 b.1).1
    ∧ ulpGrid p (dfAddW fl a b) (dfAddV fl a b).1

/-- The classical `DfContract` strictly implies `DfUlpContract`. -/
theorem dfUlpContract_of_dfContract {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl)
    {a b : ℝ × ℝ} (hc : DfContract fl a b) : DfUlpContract p fl a b :=
  ⟨ulpGrid_of_abs_ge (hf.mem _) hc.1, ulpGrid_of_abs_ge (hf.mem _) hc.2⟩

/-- Normalization implies `hi = 0 → lo = 0`. -/
theorem lo_eq_zero_of_hi_eq_zero {p : ℕ} {rn : ℝ → ℝ} (hr : IsRN p rn)
    {a : ℝ × ℝ} (ha : IsNormalized p rn a) (h0 : a.1 = 0) : a.2 = 0 := by
  have h := ha.2.2
  rw [h0, zero_add, fl_fix (isRN_to_isFaithful hr) ha.2.1] at h
  exact h

/-- If `rn (y + r) = y` with `y ∈ Fmt p` and `2^j ≤ |y| < 2^(j+1)`, then `|r| ≤ 2^(j - p)`. -/
private theorem abs_tail_le_half_ulp {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {y r : ℝ} (hy : y ∈ Fmt p) (hnorm : rn (y + r) = y) {j : ℤ}
    (hjl : pow2 j ≤ |y|) (hju : |y| < pow2 (j + 1)) :
    |r| ≤ pow2 (j - (p : ℤ)) := by
  suffices hpos : ∀ {rn' : ℝ → ℝ}, IsRN p rn' → ∀ {y' r' : ℝ}, y' ∈ Fmt p →
      rn' (y' + r') = y' → pow2 j ≤ y' → y' < pow2 (j + 1) → |r'| ≤ pow2 (j - (p : ℤ)) by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hjl hju
      exact hpos hr hy hnorm hjl hju
    · rw [abs_of_neg hy0] at hjl hju
      have hnorm' : -rn (-(-y + -r)) = -y := by
        rw [neg_add', neg_neg, hnorm]
      have := hpos (rn_reflect hr) (fmt_neg hy) hnorm' hjl hju
      rwa [abs_neg] at this
  intro rn' hr' y' r' hy' hnorm' hjl' hju'
  let e := j + 1 - (p : ℤ)
  have hgrid : OnGrid e y' := grid_of_fmt_of_large hy' (by
    rw [show (p : ℤ) + e - 1 = j by dsimp [e]; omega,
      abs_of_nonneg ((pow2_pos j).le.trans hjl')]
    exact hjl')
  obtain ⟨m, rfl⟩ := hgrid
  have hd : 0 < pow2 e := pow2_pos e
  have hm0 : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left ((pow2_pos j).trans_le hjl') hd.le
    exact_mod_cast this
  have hmlt : m < 2 ^ p := by
    have hpEdge : pow2 (j + 1) = ((2 ^ p : ℤ) : ℝ) * pow2 e := by
      rw [← pow2_nat, ← pow2_add]; congr 1; dsimp [e]; omega
    rw [hpEdge] at hju'
    exact_mod_cast lt_of_mul_lt_mul_right hju' hd.le
  have hhalf : pow2 e / 2 = pow2 (j - (p : ℤ)) := by
    dsimp [e]; rw [show j + 1 - (p : ℤ) = (j - (p : ℤ)) + 1 by omega, pow2_add]
    norm_num [pow2]
  rw [← hhalf]
  rcases le_or_gt 0 r' with hr0 | hr0
  · rw [abs_of_nonneg hr0]
    have hhiMem : ((m + 1 : ℤ) : ℝ) * pow2 e ∈ Fmt p := fmt_of_grid_le hp (by omega) (by omega)
    have hn := hr'.nearest ((m : ℝ) * pow2 e + r') (((m + 1 : ℤ) : ℝ) * pow2 e) hhiMem
    rw [hnorm', show (m : ℝ) * pow2 e + r' - (m : ℝ) * pow2 e = r' by ring,
      show (m : ℝ) * pow2 e + r' - ((m + 1 : ℤ) : ℝ) * pow2 e = r' - pow2 e by push_cast; ring,
      abs_of_nonneg hr0] at hn
    by_contra! hgt
    have : |r' - pow2 e| < r' := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_neg hr0]
    have hloMem : ((m - 1 : ℤ) : ℝ) * pow2 e ∈ Fmt p := fmt_of_grid_le hp (by omega) (by omega)
    have hn := hr'.nearest ((m : ℝ) * pow2 e + r') (((m - 1 : ℤ) : ℝ) * pow2 e) hloMem
    rw [hnorm', show (m : ℝ) * pow2 e + r' - (m : ℝ) * pow2 e = r' by ring,
      show (m : ℝ) * pow2 e + r' - ((m - 1 : ℤ) : ℝ) * pow2 e = r' + pow2 e by push_cast; ring,
      abs_of_neg hr0] at hn
    by_contra! hgt
    have : |r' + pow2 e| < -r' := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Any RN-normalized double-float satisfies `|a.2| ≤ 2^(-p) * |a.1|`. -/
theorem abs_lo_le_u_mul_hi_of_normalized {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a : ℝ × ℝ} (ha : IsNormalized p rn a) :
    |a.2| ≤ (2 : ℝ) ^ (-(p : ℤ)) * |a.1| := by
  by_cases h0 : a.1 = 0
  · rw [lo_eq_zero_of_hi_eq_zero hr ha h0, h0, abs_zero, mul_zero]
  · obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr h0) (by norm_num : (1 : ℝ) < 2)
    have h := abs_tail_le_half_ulp hp hr ha.1 ha.2.2 hjl hju
    rw [show j - (p : ℤ) = -(p : ℤ) + j by omega, pow2_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left hjl (by positivity))

/-- If `a` is RN-normalized and `|a.1| < 2^(k+1)`, then `|a.2| ≤ 2^(k - p)`. -/
private theorem abs_lo_le_pow2_of_lt {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a : ℝ × ℝ} (ha : IsNormalized p rn a) {k : ℤ} (h : |a.1| < pow2 (k + 1)) :
    |a.2| ≤ pow2 (k - (p : ℤ)) := by
  by_cases h0 : a.1 = 0
  · rw [lo_eq_zero_of_hi_eq_zero hr ha h0, abs_zero]
    exact (pow2_pos _).le
  · obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr h0) (by norm_num : (1 : ℝ) < 2)
    have hjk : j ≤ k := by
      by_contra! hkj
      have : pow2 (k + 1) ≤ pow2 j := pow2_mono (by omega)
      linarith
    exact (abs_tail_le_half_ulp hp hr ha.1 ha.2.2 hjl hju).trans (pow2_mono (by omega))

/-- Opposite-sign Sterbenz helper: if `|x + y| < max |x| |y| / 2`, then `x + y ∈ Fmt p`
and both `|x|, |y| ≥ max |x| |y| / 2`. -/
private theorem sterbenz_of_cancel {p : ℕ} {x y : ℝ} (hx : x ∈ Fmt p) (hy : y ∈ Fmt p)
    (hcancel : |x + y| < max |x| |y| / 2) :
    x + y ∈ Fmt p ∧ max |x| |y| / 2 ≤ |x| ∧ max |x| |y| / 2 ≤ |y| := by
  have hMpos : 0 < max |x| |y| := by linarith [abs_nonneg (x + y)]
  have hxge : max |x| |y| / 2 ≤ |x| := by
    by_contra! hlt
    have hyeq : |y| = max |x| |y| := by
      rcases le_total |x| |y| with h | h
      · exact (max_eq_right h).symm
      · rw [max_eq_left h] at hlt; linarith [abs_nonneg x]
    have htri : |y| - |x| ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub y (-x)
      simpa only [abs_neg, sub_neg_eq_add, add_comm y x] using this
    linarith
  have hyge : max |x| |y| / 2 ≤ |y| := by
    by_contra! hlt
    have hxeq : |x| = max |x| |y| := by
      rcases le_total |x| |y| with h | h
      · rw [max_eq_right h] at hlt; linarith [abs_nonneg y]
      · exact (max_eq_left h).symm
    have htri : |x| - |y| ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub x (-y)
      simpa only [abs_neg, sub_neg_eq_add] using this
    linarith
  refine ⟨?_, hxge, hyge⟩
  have hle2x : |y| ≤ 2 * |x| := by linarith [le_max_right |x| |y|]
  have hle2y : |x| ≤ 2 * |y| := by linarith [le_max_left |x| |y|]
  rcases le_or_gt 0 x with hx0 | hx0
  · rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg (add_nonneg hx0 hy0), abs_of_nonneg hx0, abs_of_nonneg hy0] at hcancel
      have hmax : max x y ≤ x + y := max_le (by linarith) (by linarith)
      linarith
    · rw [abs_of_nonneg hx0, abs_of_neg hy0] at hle2x hle2y
      simpa only [sub_neg_eq_add] using sub_exact hx (fmt_neg hy) (by linarith) (by linarith)
  · rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_neg hx0, abs_of_nonneg hy0] at hle2x hle2y
      simpa only [sub_neg_eq_add, add_comm y x] using
        sub_exact hy (fmt_neg hx) (by linarith) (by linarith)
    · rw [abs_of_neg (add_neg hx0 hy0), abs_of_neg hx0, abs_of_neg hy0] at hcancel
      have hmax : max (-x) (-y) ≤ -(x + y) := max_le (by linarith) (by linarith)
      linarith

/-- **No-cancellation regime:** when `|a.1 + b.1| ≥ max |a.1| |b.1| / 2`, the classical
`DfContract rn a b` holds directly for all RN-normalized inputs (`p ≥ 3`). -/
theorem df_add_contract_discharged_no_cancel {p : ℕ} {rn : ℝ → ℝ} (hp : 3 ≤ p) (hr : IsRN p rn)
    {a b : ℝ × ℝ} (ha : IsNormalized p rn a) (hb : IsNormalized p rn b)
    (hnocancel : max |a.1| |b.1| / 2 ≤ |a.1 + b.1|) :
    DfContract rn a b := by
  have hp1 : 1 ≤ p := by omega
  have hf := isRN_to_isFaithful hr
  set M := max |a.1| |b.1|
  by_cases hM0 : M = 0
  · have ha1 : a.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq hM0) (abs_nonneg _))
    have hb1 : b.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq hM0) (abs_nonneg _))
    have ha2 := lo_eq_zero_of_hi_eq_zero hr ha ha1
    have hb2 := lo_eq_zero_of_hi_eq_zero hr hb hb1
    have h0 := fl_fix hf (fmt_zero p)
    simp [DfContract, dfAddC, dfAddV, dfAddW, twoSum, quickTwoSum, ha1, hb1, ha2, hb2, h0]
  · have hMpos : 0 < M := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hM0)
    obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow hMpos (by norm_num : (1 : ℝ) < 2)
    have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 8 :=
      (pow2_mono (by omega : -(p : ℤ) ≤ -3)).trans_eq (by norm_num [pow2])
    have hs_exact := Cascade.two_sum_exact p rn hp1 hr a.1 b.1 ha.1 hb.1
    have ht_exact := Cascade.two_sum_exact p rn hp1 hr a.2 b.2 ha.2.1 hb.2.1
    set s_hi := (twoSum rn a.1 b.1).1
    set s_lo := (twoSum rn a.1 b.1).2
    set t_hi := (twoSum rn a.2 b.2).1
    set t_lo := (twoSum rn a.2 b.2).2
    have hs_hi_eq : s_hi = rn (a.1 + b.1) := hs_exact.2
    have hs_lo_eq : s_lo = a.1 + b.1 - s_hi := by linarith [hs_exact.1]
    have ht_hi_eq : t_hi = rn (a.2 + b.2) := ht_exact.2
    have ht_lo_eq : t_lo = a.2 + b.2 - t_hi := by linarith [ht_exact.1]
    have hs_hi_ge : pow2 (k - 1) ≤ |s_hi| := by
      rw [hs_hi_eq]
      apply fl_abs_ge hf (fmt_pow2 hp1 (k - 1))
      have : pow2 (k - 1) = pow2 k / 2 := by rw [pow2_sub]; norm_num [pow2]
      linarith
    have hs_lo_le : |s_lo| ≤ pow2 (-(p : ℤ)) * |s_hi| := by
      have hsnorm : IsNormalized p rn (s_hi, s_lo) :=
        ⟨hr.mem _, by rw [hs_lo_eq, hs_hi_eq]; exact Cascade.rn_error_representable p rn hp1 hr a.1 b.1 ha.1 hb.1,
          by rw [hs_exact.1, hs_hi_eq]⟩
      exact abs_lo_le_u_mul_hi_of_normalized hp1 hr hsnorm
    have ha2_le : |a.2| ≤ pow2 (k - (p : ℤ)) :=
      abs_lo_le_pow2_of_lt hp1 hr ha ((le_max_left _ _).trans_lt hku)
    have hb2_le : |b.2| ≤ pow2 (k - (p : ℤ)) :=
      abs_lo_le_pow2_of_lt hp1 hr hb ((le_max_right _ _).trans_lt hku)
    have hab2_le : |a.2 + b.2| ≤ pow2 (k + 1 - (p : ℤ)) := by
      have h2 : pow2 (k + 1 - (p : ℤ)) = 2 * pow2 (k - (p : ℤ)) := by
        rw [show k + 1 - (p : ℤ) = 1 + (k - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
      linarith [abs_add_le a.2 b.2]
    have ht_hi_le : |t_hi| ≤ pow2 (k + 1 - (p : ℤ)) := by
      rw [ht_hi_eq]
      exact fl_abs_le hf (fmt_pow2 hp1 _) hab2_le
    have hpow_rel : pow2 (k + 1 - (p : ℤ)) = 4 * pow2 (-(p : ℤ)) * pow2 (k - 1) := by
      rw [show k + 1 - (p : ℤ) = 2 + (-(p : ℤ) + (k - 1)) by omega, pow2_add, pow2_add]
      norm_num [pow2]; ring
    have ht_hi_s : |t_hi| ≤ 4 * pow2 (-(p : ℤ)) * |s_hi| := by
      calc |t_hi| ≤ pow2 (k + 1 - (p : ℤ)) := ht_hi_le
        _ = 4 * pow2 (-(p : ℤ)) * pow2 (k - 1) := hpow_rel
        _ ≤ 4 * pow2 (-(p : ℤ)) * |s_hi| := by
            exact mul_le_mul_of_nonneg_left hs_hi_ge (by positivity)
    have hst_le : |s_lo + t_hi| ≤ 5 * pow2 (-(p : ℤ)) * |s_hi| := by
      linarith [abs_add_le s_lo t_hi]
    have hC : |dfAddC rn a b| ≤ |s_hi| := by
      change |rn (s_lo + t_hi)| ≤ |s_hi|
      apply fl_abs_le hf (fmt_abs (hr.mem _))
      calc |s_lo + t_hi| ≤ 5 * pow2 (-(p : ℤ)) * |s_hi| := hst_le
        _ ≤ 1 * |s_hi| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = |s_hi| := one_mul _
    refine ⟨hC, ?_⟩
    have hc_le_34 : |dfAddC rn a b| ≤ (3 / 4 : ℝ) * |s_hi| := by
      have hc_err := rn_err_le_u hp1 hr (s_lo + t_hi)
      have hc_tri : |rn (s_lo + t_hi)| ≤ (1 + pow2 (-(p : ℤ))) * |s_lo + t_hi| := by
        have := abs_add_le (s_lo + t_hi) (rn (s_lo + t_hi) - (s_lo + t_hi))
        rw [add_sub_cancel, abs_sub_comm] at this
        linarith
      change |rn (s_lo + t_hi)| ≤ (3 / 4 : ℝ) * |s_hi|
      have h1 : (1 + pow2 (-(p : ℤ))) * (5 * pow2 (-(p : ℤ))) ≤ 3 / 4 := by
        have hpos : 0 ≤ pow2 (-(p : ℤ)) := (pow2_pos _).le
        nlinarith
      calc |rn (s_lo + t_hi)| ≤ (1 + pow2 (-(p : ℤ))) * |s_lo + t_hi| := hc_tri
        _ ≤ (1 + pow2 (-(p : ℤ))) * (5 * pow2 (-(p : ℤ)) * |s_hi|) :=
            mul_le_mul_of_nonneg_left hst_le (by positivity)
        _ = ((1 + pow2 (-(p : ℤ))) * (5 * pow2 (-(p : ℤ)))) * |s_hi| := by ring
        _ ≤ (3 / 4 : ℝ) * |s_hi| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hv_exact := Cascade.quick_two_sum_exact p rn hp1 hr s_hi (dfAddC rn a b)
      (hr.mem _) (hr.mem _) hC
    set v_hi := (dfAddV rn a b).1
    set v_lo := (dfAddV rn a b).2
    have hv_hi_eq : v_hi = rn (s_hi + dfAddC rn a b) := hv_exact.2
    have hv_sum_eq : v_hi + v_lo = s_hi + dfAddC rn a b := hv_exact.1
    have hv_hi_ge : |s_hi| / 4 ≤ |v_hi| := by
      rw [hv_hi_eq]
      have hmem : |s_hi| / 4 ∈ Fmt p := by
        have h := fmt_half (fmt_half (fmt_abs (hr.mem (a.1 + b.1))))
        rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
      apply fl_abs_ge hf hmem
      have htri : |s_hi| - |dfAddC rn a b| ≤ |s_hi + dfAddC rn a b| := by
        have := abs_sub_abs_le_abs_sub s_hi (-dfAddC rn a b)
        simpa only [abs_neg, sub_neg_eq_add] using this
      linarith
    have hv_lo_le : |v_lo| ≤ pow2 (-(p : ℤ)) * |v_hi| := by
      have hvnorm : IsNormalized p rn (v_hi, v_lo) :=
        ⟨hr.mem _, hr.mem _, by change rn (v_hi + v_lo) = v_hi; rw [hv_sum_eq, hv_hi_eq]⟩
      exact abs_lo_le_u_mul_hi_of_normalized hp1 hr hvnorm
    have ht_lo_le : |t_lo| ≤ pow2 (k - 2 * (p : ℤ)) := by
      rw [ht_lo_eq, ht_hi_eq]
      simpa only [show k + 1 - (p : ℤ) - 1 - (p : ℤ) = k - 2 * (p : ℤ) by omega] using
        rn_err_le_of_abs_le_pow2 hp1 hr hab2_le
    have ht_lo_v : |t_lo| ≤ 8 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) * |v_hi| := by
      have hpow2 : pow2 (k - 2 * (p : ℤ)) =
          2 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) * pow2 (k - 1) := by
        rw [show k - 2 * (p : ℤ) = 1 + (-(p : ℤ) + (-(p : ℤ) + (k - 1))) by omega,
          pow2_add, pow2_add, pow2_add]
        norm_num [pow2]; ring
      have h1 : pow2 (k - 1) ≤ 4 * |v_hi| := by linarith
      calc |t_lo| ≤ pow2 (k - 2 * (p : ℤ)) := ht_lo_le
        _ = 2 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) * pow2 (k - 1) := hpow2
        _ ≤ 2 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) * (4 * |v_hi|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) * |v_hi| := by ring
    change |rn (v_lo + t_lo)| ≤ |v_hi|
    apply fl_abs_le hf (fmt_abs (hr.mem _))
    have hpos : 0 ≤ pow2 (-(p : ℤ)) := (pow2_pos _).le
    have hcoef : pow2 (-(p : ℤ)) + 8 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ))) ≤ 1 := by nlinarith
    calc |v_lo + t_lo| ≤ |v_lo| + |t_lo| := abs_add_le v_lo t_lo
      _ ≤ (pow2 (-(p : ℤ)) + 8 * (pow2 (-(p : ℤ)) * pow2 (-(p : ℤ)))) * |v_hi| := by
          linarith only [hv_lo_le, ht_lo_v]
      _ ≤ 1 * |v_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = |v_hi| := one_mul _

/-- **Main RN contract discharge:** for ALL `p ≥ 3`, ALL round-to-nearest `rn`, and ALL
RN-normalized double-floats `a, b` (including heavy cancellation!), both `quickTwoSum` calls
inside `df_add` satisfy `ulpGrid` (`DfUlpContract p rn a b`). -/
theorem df_add_ulp_contract_discharged {p : ℕ} {rn : ℝ → ℝ} (hp : 3 ≤ p) (hr : IsRN p rn)
    {a b : ℝ × ℝ} (ha : IsNormalized p rn a) (hb : IsNormalized p rn b) :
    DfUlpContract p rn a b := by
  have hp1 : 1 ≤ p := by omega
  have hf := isRN_to_isFaithful hr
  rcases le_or_gt (max |a.1| |b.1| / 2) |a.1 + b.1| with hnocancel | hcancel
  · exact dfUlpContract_of_dfContract hf
      (df_add_contract_discharged_no_cancel hp hr ha hb hnocancel)
  · set M := max |a.1| |b.1|
    have hMpos : 0 < M := by linarith [abs_nonneg (a.1 + b.1)]
    obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow hMpos (by norm_num : (1 : ℝ) < 2)
    obtain ⟨hsum_fmt, ha1_ge, hb1_ge⟩ := sterbenz_of_cancel ha.1 hb.1 hcancel
    have hs_exact := Cascade.two_sum_exact p rn hp1 hr a.1 b.1 ha.1 hb.1
    have ht_exact := Cascade.two_sum_exact p rn hp1 hr a.2 b.2 ha.2.1 hb.2.1
    set s_hi := (twoSum rn a.1 b.1).1
    set s_lo := (twoSum rn a.1 b.1).2
    set t_hi := (twoSum rn a.2 b.2).1
    set t_lo := (twoSum rn a.2 b.2).2
    have hs_hi_eq : s_hi = a.1 + b.1 := by rw [hs_exact.2, fl_fix hf hsum_fmt]
    have hs_lo_eq : s_lo = 0 := by linarith [hs_exact.1]
    have ht_hi_eq : t_hi = rn (a.2 + b.2) := ht_exact.2
    have ht_lo_eq : t_lo = a.2 + b.2 - t_hi := by linarith [ht_exact.1]
    have hs_hi_mem : s_hi ∈ Fmt p := hr.mem _
    have ht_hi_mem : t_hi ∈ Fmt p := hr.mem _
    have hc_mem : dfAddC rn a b ∈ Fmt p := hr.mem _
    have hc_eq : dfAddC rn a b = t_hi := by
      change rn (s_lo + t_hi) = t_hi
      rw [hs_lo_eq, zero_add, fl_fix hf ht_hi_mem]
    have ha1_grid : OnGrid (k - (p : ℤ)) a.1 := by
      apply grid_of_fmt_of_large ha.1
      rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega, pow2_sub]
      norm_num [pow2]; linarith
    have hb1_grid : OnGrid (k - (p : ℤ)) b.1 := by
      apply grid_of_fmt_of_large hb.1
      rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega, pow2_sub]
      norm_num [pow2]; linarith
    have hs_grid : OnGrid (k - (p : ℤ)) s_hi := by
      rw [hs_hi_eq]
      exact grid_add ha1_grid hb1_grid
    have ha2_le : |a.2| ≤ pow2 (k - (p : ℤ)) :=
      abs_lo_le_pow2_of_lt hp1 hr ha ((le_max_left _ _).trans_lt hku)
    have hb2_le : |b.2| ≤ pow2 (k - (p : ℤ)) :=
      abs_lo_le_pow2_of_lt hp1 hr hb ((le_max_right _ _).trans_lt hku)
    have hab2_le : |a.2 + b.2| ≤ pow2 (k + 1 - (p : ℤ)) := by
      have h2 : pow2 (k + 1 - (p : ℤ)) = 2 * pow2 (k - (p : ℤ)) := by
        rw [show k + 1 - (p : ℤ) = 1 + (k - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
      linarith [abs_add_le a.2 b.2]
    have ht_hi_le : |t_hi| ≤ pow2 (k + 1 - (p : ℤ)) := by
      rw [ht_hi_eq]
      exact fl_abs_le hf (fmt_pow2 hp1 _) hab2_le
    have hcall1 : ulpGrid p (dfAddC rn a b) s_hi := by
      rw [hc_eq]
      by_cases ht0 : t_hi = 0
      · exact Or.inl ht0
      · right
        obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr ht0) (by norm_num : (1 : ℝ) < 2)
        have hjk : j ≤ k + 1 - (p : ℤ) := by
          by_contra! hgt
          have : pow2 (k + 1 - (p : ℤ)) < pow2 j := pow2_strictMono (by omega)
          linarith
        refine ⟨j + 1 - (p : ℤ), ?_, ?_, ?_⟩
        · simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega] using hjl
        · simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) = j + 1 by omega] using hju
        · exact grid_mono (by omega : j + 1 - (p : ℤ) ≤ k - (p : ℤ)) hs_grid
    refine ⟨hcall1, ?_⟩
    have hv_exact := quickTwoSum_exact_of_ulpGrid hp1 hr hs_hi_mem hc_mem hcall1
    set v_hi := (dfAddV rn a b).1
    set v_lo := (dfAddV rn a b).2
    have hv_hi_eq : v_hi = rn (s_hi + t_hi) := by
      have h : v_hi = rn (s_hi + dfAddC rn a b) := hv_exact.2
      rw [h, hc_eq]
    have hv_sum_eq : v_hi + v_lo = s_hi + dfAddC rn a b := hv_exact.1
    have hv_lo_le : |v_lo| ≤ pow2 (-(p : ℤ)) * |v_hi| := by
      have hvnorm : IsNormalized p rn (v_hi, v_lo) :=
        ⟨hr.mem _, hr.mem _, by change rn (v_hi + v_lo) = v_hi; rw [hv_sum_eq, hv_hi_eq, hc_eq]⟩
      exact abs_lo_le_u_mul_hi_of_normalized hp1 hr hvnorm
    by_cases hv0 : v_hi = 0
    · rw [hv0]
      exact ulpGrid_zero_right p _
    · apply ulpGrid_of_abs_ge (hr.mem _)
      change |rn (v_lo + t_lo)| ≤ |v_hi|
      apply fl_abs_le hf (fmt_abs (hr.mem _))
      have ht_lo_half : |t_lo| ≤ |v_hi| / 2 := by
        by_cases ht0 : t_hi = 0
        · have hab2_0 : a.2 + b.2 = 0 := (fl_eq_zero_iff hp1 hf).mp (by rwa [← ht_hi_eq])
          rw [ht_lo_eq, hab2_0, ht0, sub_self, abs_zero]
          linarith [abs_nonneg v_hi]
        · rcases ht_hi_le.lt_or_eq with ht_lt | ht_eq
          · obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr ht0) (by norm_num : (1 : ℝ) < 2)
            have hjk : j ≤ k - (p : ℤ) := by
              by_contra! hgt
              have : pow2 (k + 1 - (p : ℤ)) ≤ pow2 j := pow2_mono (by omega)
              linarith
            have ht_grid : OnGrid (j + 1 - (p : ℤ)) t_hi := by
              apply grid_of_fmt_of_large ht_hi_mem
              simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega] using hjl
            have hv_grid : OnGrid (j + 1 - (p : ℤ)) v_hi := by
              rw [hv_hi_eq]
              exact fl_grid hp1 hf
                (grid_add (grid_mono (by omega : j + 1 - (p : ℤ) ≤ k - (p : ℤ)) hs_grid) ht_grid)
            have hv_ge : pow2 (j + 1 - (p : ℤ)) ≤ |v_hi| := grid_abs_ge_of_ne_zero hv_grid hv0
            have ht_lo_le : |t_lo| ≤ pow2 (j - (p : ℤ)) := by
              have htnorm : rn (t_hi + t_lo) = t_hi := by rw [ht_exact.1, ht_hi_eq]
              exact abs_tail_le_half_ulp hp1 hr ht_hi_mem htnorm hjl hju
            have h2 : pow2 (j + 1 - (p : ℤ)) = 2 * pow2 (j - (p : ℤ)) := by
              rw [show j + 1 - (p : ℤ) = 1 + (j - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
            linarith
          · have ht_grid : OnGrid (k - (p : ℤ)) t_hi := by
              rcases eq_or_eq_neg_of_abs_eq ht_eq with ht_pos | ht_neg
              · rw [ht_pos]
                simpa using grid_of_exponent (by omega : k - (p : ℤ) ≤ k + 1 - (p : ℤ)) 1
              · rw [ht_neg]
                simpa using grid_of_exponent (by omega : k - (p : ℤ) ≤ k + 1 - (p : ℤ)) (-1)
            have hv_grid : OnGrid (k - (p : ℤ)) v_hi := by
              rw [hv_hi_eq]
              exact fl_grid hp1 hf (grid_add hs_grid ht_grid)
            have hv_ge : pow2 (k - (p : ℤ)) ≤ |v_hi| := grid_abs_ge_of_ne_zero hv_grid hv0
            have ht_lo_le : |t_lo| ≤ pow2 (k - 2 * (p : ℤ)) := by
              rw [ht_lo_eq, ht_hi_eq]
              simpa only [show k + 1 - (p : ℤ) - 1 - (p : ℤ) = k - 2 * (p : ℤ) by omega] using
                rn_err_le_of_abs_le_pow2 hp1 hr hab2_le
            have hstep : pow2 (k - 2 * (p : ℤ)) ≤ pow2 (k - (p : ℤ)) / 2 := by
              have hpZ : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
              exact (pow2_mono (by omega : k - 2 * (p : ℤ) ≤ k - (p : ℤ) - 1)).trans_eq
                (by rw [pow2_sub]; norm_num [pow2])
            linarith
      have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 2 :=
        (pow2_mono (by omega : -(p : ℤ) ≤ -1)).trans_eq (by norm_num [pow2])
      calc |v_lo + t_lo| ≤ |v_lo| + |t_lo| := abs_add_le v_lo t_lo
        _ ≤ pow2 (-(p : ℤ)) * |v_hi| + |v_hi| / 2 := by linarith only [hv_lo_le, ht_lo_half]
        _ ≤ (1 / 2 : ℝ) * |v_hi| + |v_hi| / 2 := by
            linarith [mul_le_mul_of_nonneg_right hu_le (abs_nonneg v_hi)]
        _ = |v_hi| := by ring

/-- **RN normalization closure for `df_add`:** for all `p ≥ 3`, `dfAdd rn a b` of
RN-normalized inputs is again RN-normalized (`IsNormalized p rn (dfAdd rn a b)`). -/
theorem df_add_isNormalized {p : ℕ} {rn : ℝ → ℝ} (hp : 3 ≤ p) (hr : IsRN p rn)
    {a b : ℝ × ℝ} (ha : IsNormalized p rn a) (hb : IsNormalized p rn b) :
    IsNormalized p rn (dfAdd rn a b) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, hW⟩ := df_add_ulp_contract_discharged hp hr ha hb
  have hout := quickTwoSum_exact_of_ulpGrid hp1 hr (hr.mem _) (hr.mem _) hW
  change (quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).1 +
      (quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).2 =
      (dfAddV rn a b).1 + dfAddW rn a b ∧
    (quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).1 =
      rn ((dfAddV rn a b).1 + dfAddW rn a b) at hout
  exact ⟨hr.mem _, hr.mem _, by
    change rn ((quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).1 +
      (quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).2) =
      (quickTwoSum rn (dfAddV rn a b).1 (dfAddW rn a b)).1
    rw [hout.1, ← hout.2]⟩

/-- **Unconditional `df_add` error identity for all RN-normalized inputs (`p ≥ 3`):**
discharges the `DfContract` obligation completely using `quickTwoSum_exact_of_ulpGrid`. -/
theorem df_add_error_identity_of_normalized {p : ℕ} {rn : ℝ → ℝ} (hp : 3 ≤ p) (hr : IsRN p rn)
    {a b : ℝ × ℝ} (ha : IsNormalized p rn a) (hb : IsNormalized p rn b) :
    val (dfAdd rn a b) = val a + val b + dfAddErr rn a b := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hC, hW⟩ := df_add_ulp_contract_discharged hp hr ha hb
  have hhigh := (Cascade.two_sum_exact p rn hp1 hr a.1 b.1 ha.1 hb.1).1
  have htail := (Cascade.two_sum_exact p rn hp1 hr a.2 b.2 ha.2.1 hb.2.1).1
  have hmid := (quickTwoSum_exact_of_ulpGrid hp1 hr (hr.mem _) (hr.mem _) hC).1
  change (dfAddV rn a b).1 + (dfAddV rn a b).2 =
    (twoSum rn a.1 b.1).1 + dfAddC rn a b at hmid
  have hout := (quickTwoSum_exact_of_ulpGrid hp1 hr (hr.mem _) (hr.mem _) hW).1
  change val (dfAdd rn a b) = (dfAddV rn a b).1 + dfAddW rn a b at hout
  unfold val at hout ⊢
  unfold dfAddErr
  linarith only [hhigh, htail, hmid, hout]

/-- **Explicit `O(u²)` error bound for `df_add` under `IsRN` (`p ≥ 3`):**
`|val (dfAdd rn a b) - (val a + val b)| ≤ 5 · u² · (|val a| + |val b|)`. -/
theorem df_add_rn_err_bound {p : ℕ} {rn : ℝ → ℝ} (hp : 3 ≤ p) (hr : IsRN p rn)
    {a b : ℝ × ℝ} (ha : IsNormalized p rn a) (hb : IsNormalized p rn b) :
    |val (dfAdd rn a b) - (val a + val b)| ≤
      5 * (2 : ℝ) ^ (-2 * (p : ℤ)) * (|val a| + |val b|) := by
  have hp1 : 1 ≤ p := by omega
  have hid := df_add_error_identity_of_normalized hp hr ha hb
  rw [show val (dfAdd rn a b) - (val a + val b) = dfAddErr rn a b by linarith]
  have hu_pos : 0 < pow2 (-(p : ℤ)) := pow2_pos _
  have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 8 :=
    (pow2_mono (by omega : -(p : ℤ) ≤ -3)).trans_eq (by norm_num [pow2])
  have hu2 : (2 : ℝ) ^ (-2 * (p : ℤ)) = pow2 (-(p : ℤ)) * pow2 (-(p : ℤ)) := by
    rw [show -2 * (p : ℤ) = -(p : ℤ) + -(p : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  set u := pow2 (-(p : ℤ))
  set S := |a.1| + |b.1|
  have hS0 : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha2 := abs_lo_le_u_mul_hi_of_normalized hp1 hr ha
  have hb2 := abs_lo_le_u_mul_hi_of_normalized hp1 hr hb
  have hS_val : (1 - u) * S ≤ |val a| + |val b| := by
    have h1 : |a.1| - |a.2| ≤ |a.1 + a.2| := by
      have := abs_sub_abs_le_abs_sub a.1 (-a.2)
      simpa only [abs_neg, sub_neg_eq_add] using this
    have h2 : |b.1| - |b.2| ≤ |b.1 + b.2| := by
      have := abs_sub_abs_le_abs_sub b.1 (-b.2)
      simpa only [abs_neg, sub_neg_eq_add] using this
    unfold val
    nlinarith
  have hs_ex := Cascade.two_sum_exact p rn hp1 hr a.1 b.1 ha.1 hb.1
  have ht_ex := Cascade.two_sum_exact p rn hp1 hr a.2 b.2 ha.2.1 hb.2.1
  obtain ⟨hC, _⟩ := df_add_ulp_contract_discharged hp hr ha hb
  set s_hi := (twoSum rn a.1 b.1).1
  set s_lo := (twoSum rn a.1 b.1).2
  set t_hi := (twoSum rn a.2 b.2).1
  set t_lo := (twoSum rn a.2 b.2).2
  set c := dfAddC rn a b
  set v_hi := (dfAddV rn a b).1
  set v_lo := (dfAddV rn a b).2
  have hs_hi_mem : s_hi ∈ Fmt p := hr.mem _
  have hc_mem : c ∈ Fmt p := hr.mem _
  have hv_ex := quickTwoSum_exact_of_ulpGrid hp1 hr hs_hi_mem hc_mem hC
  have hs_lo_le : |s_lo| ≤ u * S := by
    have h := rn_err_le_u hp1 hr (a.1 + b.1)
    rw [show s_lo = a.1 + b.1 - rn (a.1 + b.1) by linarith [hs_ex.1, hs_ex.2]]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_add_le a.1 b.1) hu_pos.le)
  have ht_hi_le : |t_hi| ≤ (1 + u) * u * S := by
    have herr := rn_err_le_u hp1 hr (a.2 + b.2)
    rw [ht_ex.2]
    have htri : |rn (a.2 + b.2)| ≤ |a.2 + b.2| + |a.2 + b.2 - rn (a.2 + b.2)| := by
      have := abs_add_le (a.2 + b.2) (rn (a.2 + b.2) - (a.2 + b.2))
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
    have hab2 : |a.2 + b.2| ≤ u * S := by linarith [abs_add_le a.2 b.2]
    nlinarith
  have ht_lo_le : |t_lo| ≤ u * u * S := by
    have herr := rn_err_le_u hp1 hr (a.2 + b.2)
    rw [show t_lo = a.2 + b.2 - rn (a.2 + b.2) by linarith [ht_ex.1, ht_ex.2]]
    have hab2 : |a.2 + b.2| ≤ u * S := by linarith [abs_add_le a.2 b.2]
    nlinarith
  have hst_le : |s_lo + t_hi| ≤ (2 + u) * u * S := by
    have := abs_add_le s_lo t_hi
    nlinarith
  have hec : |c - (s_lo + t_hi)| ≤ (2 + u) * (u * u) * S := by
    have := rn_err_le_u hp1 hr (s_lo + t_hi)
    rw [abs_sub_comm] at this
    change |rn (s_lo + t_hi) - (s_lo + t_hi)| ≤ _
    nlinarith
  have hs_hi_le : |s_hi| ≤ (1 + u) * S := by
    have herr := rn_err_le_u hp1 hr (a.1 + b.1)
    rw [hs_ex.2]
    have htri : |rn (a.1 + b.1)| ≤ |a.1 + b.1| + |a.1 + b.1 - rn (a.1 + b.1)| := by
      have := abs_add_le (a.1 + b.1) (rn (a.1 + b.1) - (a.1 + b.1))
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
    have := abs_add_le a.1 b.1
    nlinarith
  have hc_le : |c| ≤ (1 + u) * (2 + u) * u * S := by
    have := abs_add_le (s_lo + t_hi) (c - (s_lo + t_hi))
    rw [add_sub_cancel] at this
    nlinarith
  have hsv_le : |s_hi + c| ≤ (1 + 4 * u) * S := by
    have hu_le' : u ≤ 1 / 8 := hu_le
    have h12 : (1 + u) * (2 + u) ≤ 3 := by nlinarith only [hu_pos, hu_le']
    have hcu : |c| ≤ 3 * u * S := by
      calc |c| ≤ (1 + u) * (2 + u) * (u * S) := by simpa only [mul_assoc] using hc_le
        _ ≤ 3 * (u * S) := mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = 3 * u * S := by ring
    linarith only [abs_add_le s_hi c, hs_hi_le, hcu]
  have hv_lo_le : |v_lo| ≤ (1 + 4 * u) * u * S := by
    have herr : |(s_hi + c) - rn (s_hi + c)| ≤ u * |s_hi + c| := rn_err_le_u hp1 hr (s_hi + c)
    have hv_sum : v_hi + v_lo = s_hi + c := hv_ex.1
    have hv_hi_eq : v_hi = rn (s_hi + c) := hv_ex.2
    rw [show v_lo = s_hi + c - rn (s_hi + c) by linarith only [hv_sum, hv_hi_eq]]
    exact herr.trans (by nlinarith only [hsv_le, hu_pos])
  have hvt_le : |v_lo + t_lo| ≤ (1 + 5 * u) * u * S := by
    have htri := abs_add_le v_lo t_lo
    nlinarith only [htri, hv_lo_le, ht_lo_le, hS0, hu_pos]
  have hew : |dfAddW rn a b - (v_lo + t_lo)| ≤ (1 + 5 * u) * (u * u) * S := by
    have herr : |(v_lo + t_lo) - rn (v_lo + t_lo)| ≤ u * |v_lo + t_lo| :=
      rn_err_le_u hp1 hr (v_lo + t_lo)
    rw [abs_sub_comm] at herr
    change |rn (v_lo + t_lo) - (v_lo + t_lo)| ≤ _
    nlinarith only [herr, hvt_le, hu_pos]
  have herr_sum : |dfAddErr rn a b| ≤ (3 + 6 * u) * (u * u) * S := by
    change |(c - (s_lo + t_hi)) + (dfAddW rn a b - (v_lo + t_lo))| ≤ _
    have htri := abs_add_le (c - (s_lo + t_hi)) (dfAddW rn a b - (v_lo + t_lo))
    linarith only [htri, hec, hew]
  rw [hu2]
  have hu_le' : u ≤ 1 / 8 := hu_le
  have hcoef : 3 + 6 * u ≤ 5 * (1 - u) := by linarith only [hu_le']
  have h1 : (3 + 6 * u) * (u * u) * S ≤ 5 * (u * u) * ((1 - u) * S) := by
    have hnn : 0 ≤ u * u * S := by positivity
    nlinarith only [hcoef, hnn]
  exact herr_sum.trans (h1.trans (mul_le_mul_of_nonneg_left hS_val (by positivity)))

/-- **Why `ulpGrid` is strictly needed:** on the RN-normalized cancellation input
`a = (1, 2⁻²⁶)`, `b = (-1, 2⁻²⁶)` in `f32` (`p = 24`), the classical magnitude contract
`DfContract rn a b` fails (`|c| = 2⁻²⁵ > 0 = |s_hi|`), whereas `DfUlpContract 24 rn a b`
holds. -/
theorem df_contract_fails_on_cancellation (rn : ℝ → ℝ) (hr : IsRN 24 rn) :
    let a : ℝ × ℝ := (1, (2 : ℝ) ^ (-26 : ℤ))
    let b : ℝ × ℝ := (-1, (2 : ℝ) ^ (-26 : ℤ))
    IsNormalized 24 rn a ∧ IsNormalized 24 rn b ∧ ¬ DfContract rn a b
      ∧ DfUlpContract 24 rn a b := by
  intro a b
  have hf := isRN_to_isFaithful hr
  have h1 : (1 : ℝ) ∈ Fmt 24 := by simpa [pow2] using fmt_pow2 (p := 24) (by omega) 0
  have hm1 : (-1 : ℝ) ∈ Fmt 24 := fmt_neg h1
  have h26 : pow2 (-26) ∈ Fmt 24 := fmt_pow2 (by omega) (-26)
  have hnorm_a : rn (1 + pow2 (-26)) = 1 := by
    let hi : ℝ := 1 + pow2 (-23)
    have hhiMem : hi ∈ Fmt 24 := ⟨8388609, -23, by norm_num, by norm_num [hi, pow2]⟩
    have hlo : 1 ≤ rn (1 + pow2 (-26)) := fl_lower hf h1 (by norm_num [pow2])
    have hhi : rn (1 + pow2 (-26)) ≤ hi := fl_upper hf hhiMem (by norm_num [hi, pow2])
    have hg : OnGrid (-23) (rn (1 + pow2 (-26))) := by
      apply grid_of_fmt_of_large (hr.mem _)
      have h1' : pow2 (((24 : ℕ) : ℤ) + (-23) - 1) = 1 := by norm_num [pow2]
      rw [h1']
      exact hlo.trans (le_abs_self _)
    obtain ⟨m, hm⟩ := hg
    have hmlo : (8388608 : ℤ) ≤ m := by
      rw [hm] at hlo
      have : (8388608 : ℝ) ≤ m := by norm_num [pow2] at hlo; linarith
      exact_mod_cast this
    have hmhi : m ≤ (8388609 : ℤ) := by
      rw [hm] at hhi
      have : (m : ℝ) ≤ 8388609 := by norm_num [hi, pow2] at hhi; linarith
      exact_mod_cast this
    rcases (show m = 8388608 ∨ m = 8388609 by omega) with rfl | rfl
    · rw [hm]; norm_num [pow2]
    · have hdist := hr.nearest (1 + pow2 (-26)) 1 h1
      rw [hm] at hdist
      norm_num [pow2] at hdist
  have hnorm_b : rn (-1 + pow2 (-26)) = -1 := by
    let lo : ℝ := -1
    let hi : ℝ := -(1 - pow2 (-24))
    have hhiMem : hi ∈ Fmt 24 := ⟨-16777215, -24, by norm_num, by norm_num [hi, pow2]⟩
    have hlo : lo ≤ rn (-1 + pow2 (-26)) := fl_lower hf hm1 (by norm_num [lo, pow2])
    have hhi : rn (-1 + pow2 (-26)) ≤ hi := fl_upper hf hhiMem (by norm_num [hi, pow2])
    have hg : OnGrid (-24) (rn (-1 + pow2 (-26))) := by
      apply grid_of_fmt_of_large (hr.mem _)
      have h1' : pow2 (((24 : ℕ) : ℤ) + (-24) - 1) = 1 / 2 := by norm_num [pow2]
      rw [h1']
      have : 1 / 2 ≤ -rn (-1 + pow2 (-26)) := by norm_num [hi, pow2] at hhi; linarith
      exact this.trans (neg_le_abs _)
    obtain ⟨m, hm⟩ := hg
    have hmlo : (-16777216 : ℤ) ≤ m := by
      rw [hm] at hlo
      have : (-16777216 : ℝ) ≤ m := by norm_num [lo, pow2] at hlo; linarith
      exact_mod_cast this
    have hmhi : m ≤ (-16777215 : ℤ) := by
      rw [hm] at hhi
      have : (m : ℝ) ≤ -16777215 := by norm_num [hi, pow2] at hhi; linarith
      exact_mod_cast this
    rcases (show m = -16777216 ∨ m = -16777215 by omega) with rfl | rfl
    · rw [hm]; norm_num [pow2]
    · have hdist := hr.nearest (-1 + pow2 (-26)) (-1) hm1
      rw [hm] at hdist
      norm_num [pow2] at hdist
  have hna : IsNormalized 24 rn a := ⟨h1, h26, hnorm_a⟩
  have hnb : IsNormalized 24 rn b := ⟨hm1, h26, hnorm_b⟩
  refine ⟨hna, hnb, ?_, df_add_ulp_contract_discharged (by omega) hr hna hnb⟩
  intro hc
  have h1' := hc.1
  have hs0 : twoSum rn 1 (-1) = (0, 0) := by
    have h0 := fl_fix hf (fmt_zero 24)
    have hs := Cascade.two_sum_exact 24 rn (by omega) hr 1 (-1) h1 hm1
    have hhi : (twoSum rn 1 (-1)).1 = 0 := by rw [hs.2]; norm_num [h0]
    have hlo : (twoSum rn 1 (-1)).2 = 0 := by linarith [hs.1]
    exact Prod.ext hhi hlo
  have ht : (twoSum rn (pow2 (-26)) (pow2 (-26))).1 = pow2 (-25) := by
    have h := (Cascade.two_sum_exact 24 rn (by omega) hr (pow2 (-26)) (pow2 (-26)) h26 h26).2
    rw [h, show pow2 (-26) + pow2 (-26) = pow2 (-25) by norm_num [pow2]]
    exact fl_fix hf (fmt_pow2 (by omega) (-25))
  have hcval : dfAddC rn a b = pow2 (-25) := by
    change rn ((twoSum rn 1 (-1)).2 + (twoSum rn (pow2 (-26)) (pow2 (-26))).1) = pow2 (-25)
    rw [hs0, ht, zero_add]
    exact fl_fix hf (fmt_pow2 (by omega) (-25))
  rw [hcval, hs0] at h1'
  simp only [abs_zero] at h1'
  have hpos : (0 : ℝ) < |pow2 (-25)| := abs_pos.mpr (pow2_pos _).ne'
  linarith

/-! ## 4. Faithful-rounding error bounds for `quickTwoSum` and `twoSum` -/

/-- **Faithful `quickTwoSum` error bound:** under any faithful rounding `fl` and
`a ∈ ulp_p(b) ℤ`, `quickTwoSum fl a b` has error at most `2 · u² · |a + b|`. -/
theorem quickTwoSum_faithful_err {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hgrid : ulpGrid p b a) :
    |(quickTwoSum fl a b).1 + (quickTwoSum fl a b).2 - (a + b)| ≤
      2 * (2 : ℝ) ^ (-2 * (p : ℤ)) * |a + b| := by
  rw [quickTwoSum_eq_faithful_of_ulpGrid hp hf ha hb hgrid]
  have h := fl_residual_err hp hf (a + b)
  simpa only [show fl (a + b) + fl (a + b - fl (a + b)) - (a + b) =
    fl (a + b - fl (a + b)) - (a + b - fl (a + b)) by ring] using h

private theorem add_error_of_le_min_faithful {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p)
    (hf : IsFaithful p fl) {x y : ℝ} (hx : x ∈ Fmt p) (hy : y ∈ Fmt p)
    (hleft : |x + y - fl (x + y)| ≤ |x|) (hright : |x + y - fl (x + y)| ≤ |y|) :
    x + y - fl (x + y) ∈ Fmt p := by
  rcases hx with ⟨m, e, hm, rfl⟩
  rcases hy with ⟨n, f, hn, rfl⟩
  have hg := grid_add (grid_of_exponent (min_le_left e f) m)
    (grid_of_exponent (min_le_right e f) n)
  have hd := grid_sub hg (fl_grid hp hf hg)
  rcases le_total e f with hef | hfe
  · rw [min_eq_left hef] at hd
    exact fmt_of_grid_bound hd hm hleft
  · rw [min_eq_right hfe] at hd
    exact fmt_of_grid_bound hd hn hright

private theorem two_gap_large_faithful {p : ℕ} {fl : ℝ → ℝ} (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hb0 : 0 ≤ b) (hab : |a| < b) :
    fl (a + b) - fl (fl (a + b) - a) ∈ Fmt p := by
  let s := fl (a + b)
  let v := fl (s - a)
  have hs : s ∈ Fmt p := hf.mem _
  have hv : v ∈ Fmt p := hf.mem _
  obtain ⟨hal, hau⟩ := abs_lt.mp hab
  change s - v ∈ Fmt p
  rcases le_or_gt 0 a with ha0 | ha0
  · have hs2 : 2 * a ≤ s := fl_lower hf (fmt_two_mul ha) (by linarith)
    have hvl : s / 2 ≤ v := fl_lower hf (fmt_half hs) (by linarith)
    have hvu : v ≤ s := fl_upper hf hs (by linarith)
    exact sub_exact hs hv (by linarith) (by linarith)
  · rcases le_or_gt a (-b / 2) with hahalf | hahalf
    · have hsum : a + b ∈ Fmt p := by
        simpa only [sub_neg_eq_add, add_comm b a] using
          sub_exact hb (fmt_neg ha) (by linarith) (by linarith)
      have heq : s = a + b := fl_fix hf hsum
      have hveq : v = b := by
        change fl (s - a) = b
        rw [heq, add_comm a b, add_sub_cancel_right, fl_fix hf hb]
      rw [heq, hveq, add_sub_cancel_right]
      exact ha
    · have hsl : b / 2 ≤ s := fl_lower hf (fmt_half hb) (by linarith)
      have hs0 : 0 ≤ s := (div_nonneg hb0 (by norm_num)).trans hsl
      have hvl : s ≤ v := fl_lower hf hs (by linarith)
      have hvu : v ≤ 2 * s := fl_upper hf (fmt_two_mul hs) (by linarith)
      exact sub_exact hs hv (by linarith only [hvu]) (by linarith only [hs0, hvl])

private theorem b_sub_v_faithful {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (hb : b ∈ Fmt p) (hbpos : 0 < b) (hal : -b / 2 < a) (hau : a < b) :
    b - fl (fl (a + b) - a) ∈ Fmt p := by
  have hp1 : 1 ≤ p := by omega
  have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 8 := by
    have : pow2 (-(p : ℤ)) ≤ pow2 (-3) := pow2_mono (by omega)
    norm_num [pow2] at this ⊢; exact this
  have herr := fl_err_le_two_u hp1 hf (a + b)
  have hab_pos : 0 < a + b := by linarith
  rw [abs_of_pos hab_pos] at herr
  have herr_le : |fl (a + b) - (a + b)| ≤ b / 2 := by nlinarith
  obtain ⟨hl, hu⟩ := abs_le.mp herr_le
  have hvl : b / 2 ≤ fl (fl (a + b) - a) := fl_lower hf (fmt_half hb) (by linarith)
  have hvu : fl (fl (a + b) - a) ≤ 2 * b := fl_upper hf (fmt_two_mul hb) (by linarith)
  exact sub_exact hb (hf.mem _) (by linarith) (by linarith)

/-- Helper for `twoSum_faithful_large_pos`: in the non-representable `a - w1 ∉ Fmt p` case
when `s ≠ b`, the intermediate rounding `v = fl (s - a)` must equal `b`. -/
private theorem twoSum_v_eq_b_of_ne {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (hb : b ∈ Fmt p) (hbpos : 0 < b) {k : ℤ}
    (hkl : pow2 k ≤ fl (a + b) - a) (hku : fl (a + b) - a < pow2 (k + 1))
    (hsb : fl (a + b) ≠ b)
    (hcase_vw :
      (0 < a ∧ fl (fl (a + b) - a) = fl (a + b) - pow2 (k + 1 - (p : ℤ))
        ∧ fl (a + b) - fl (fl (a + b) - a) = pow2 (k + 1 - (p : ℤ))
        ∧ a < pow2 (k + 1 - (p : ℤ)) / 2 ∧ pow2 k ≤ fl (a + b)) ∨
      (a < 0 ∧ fl (fl (a + b) - a) = fl (a + b) + pow2 (k + 1 - (p : ℤ))
        ∧ fl (a + b) - fl (fl (a + b) - a) = -pow2 (k + 1 - (p : ℤ))
        ∧ -a < pow2 (k + 1 - (p : ℤ)) / 2 ∧ pow2 k ≤ fl (a + b))) :
    fl (fl (a + b) - a) = b := by
  have hp1 : 1 ≤ p := by omega
  let s := fl (a + b)
  let v := fl (s - a)
  let d := pow2 (k + 1 - (p : ℤ))
  have hd_pos : 0 < d := pow2_pos _
  change v = b
  obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow hbpos (by norm_num : (1 : ℝ) < 2)
  rcases hcase_vw with ⟨hapos, hv_eq, _, ha_half, hs_ge_k⟩ | ⟨haneg, hv_eq, _, hma_half, hs_ge_k⟩
  · change v = s - d at hv_eq
    have hs_gt_b : b < s := lt_of_le_of_ne (fl_lower hf hb (by linarith)) (Ne.symm hsb)
    have hj_le_k : j ≤ k := by
      by_contra! hgt
      have hb_ge : pow2 (k + 1) ≤ b := (pow2_mono (by omega : k + 1 ≤ j)).trans hjl
      have hs_le : s < pow2 (k + 1) + d / 2 := by linarith
      have hs_grid : OnGrid (k + 2 - (p : ℤ)) s := by
        apply grid_of_fmt_of_large (hf.mem _)
        rw [show (p : ℤ) + (k + 2 - (p : ℤ)) - 1 = k + 1 by omega,
          abs_of_pos ((pow2_pos (k + 1)).trans_le (hb_ge.trans hs_gt_b.le))]
        exact hb_ge.trans hs_gt_b.le
      have hb_grid : OnGrid (k + 2 - (p : ℤ)) b := by
        apply grid_of_fmt_of_large hb
        rw [show (p : ℤ) + (k + 2 - (p : ℤ)) - 1 = k + 1 by omega,
          abs_of_pos hbpos]
        exact hb_ge
      have hdiff : pow2 (k + 2 - (p : ℤ)) ≤ s - b := by
        have hg := grid_sub hs_grid hb_grid
        have h := grid_abs_ge_of_ne_zero hg (by linarith)
        rwa [abs_of_pos (by linarith)] at h
      have h2d : pow2 (k + 2 - (p : ℤ)) = 2 * d := by
        dsimp [d]; rw [show k + 2 - (p : ℤ) = 1 + (k + 1 - (p : ℤ)) by omega, pow2_add]
        norm_num [pow2]
      linarith
    have hj_ge_k : k ≤ j := by
      by_contra! hlt
      have hb_lt_k : b < pow2 k := hju.trans_le (pow2_mono (by omega))
      have hb_le : b ≤ pow2 k - d / 2 := by
        by_cases hge1 : pow2 (k - 1) ≤ b
        · have hb_grid : OnGrid (k - (p : ℤ)) b := by
            apply grid_of_fmt_of_large hb
            rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega, abs_of_pos hbpos]
            exact hge1
          have h2k : pow2 k = ((2 ^ p : ℤ) : ℝ) * pow2 (k - (p : ℤ)) := by
            rw [← pow2_nat, ← pow2_add]; congr 1; omega
          obtain ⟨mb, hmb⟩ := hb_grid
          have hmblt : mb < 2 ^ p := by
            rw [hmb, h2k] at hb_lt_k
            exact_mod_cast lt_of_mul_lt_mul_right hb_lt_k (pow2_pos _).le
          have hd2 : d / 2 = pow2 (k - (p : ℤ)) := by
            dsimp [d]; rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
            norm_num [pow2]
          rw [hmb, h2k, hd2]
          have hmb' : (mb : ℝ) ≤ ((2 ^ p : ℤ) : ℝ) - 1 := by
            have : (mb : ℝ) ≤ ((2 ^ p - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : mb ≤ 2 ^ p - 1)
            simpa only [Int.cast_sub, Int.cast_one] using this
          nlinarith [pow2_pos (k - (p : ℤ))]
        · push Not at hge1
          have hd_le : d / 2 ≤ pow2 (k - 1) := by
            have : d / 2 = pow2 (k - (p : ℤ)) := by
              dsimp [d]; rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
              norm_num [pow2]
            rw [this]; exact pow2_mono (by omega)
          have : pow2 k = 2 * pow2 (k - 1) := by
            rw [show k = 1 + (k - 1) by omega, pow2_add]; norm_num [pow2]
          linarith
      have hs_le_k : s ≤ pow2 k := fl_upper hf (fmt_pow2 hp1 k) (by linarith)
      linarith
    have hjk : j = k := le_antisymm hj_le_k hj_ge_k
    subst hjk
    have hb_grid : OnGrid (j + 1 - (p : ℤ)) b := by
      apply grid_of_fmt_of_large hb
      rw [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega, abs_of_pos hbpos]
      exact hjl
    obtain ⟨mb, hmb⟩ := hb_grid
    have h2p : (2 : ℝ) ^ (j + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
      dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
    have hmb0 : 0 ≤ mb := by
      have hb' : 0 < (mb : ℝ) * d := hmb ▸ hbpos
      exact_mod_cast (pos_of_mul_pos_left hb' hd_pos.le).le
    have hmblt : mb < 2 ^ p := by
      rw [hmb, h2p] at hju
      exact_mod_cast lt_of_mul_lt_mul_right hju hd_pos.le
    have hbd_mem : b + d ∈ Fmt p := by
      rw [hmb, show (mb : ℝ) * d + d = ((mb + 1 : ℤ) : ℝ) * d by push_cast; ring]
      exact fmt_of_grid_le hp1 (by omega) (by omega)
    have hs_le : s ≤ b + d := fl_upper hf hbd_mem (by linarith)
    have hs_grid : OnGrid (j + 1 - (p : ℤ)) s := by
      apply grid_of_fmt_of_large (hf.mem _)
      rw [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega,
        abs_of_pos ((pow2_pos j).trans_le hs_ge_k)]
      exact hs_ge_k
    obtain ⟨ms, hms⟩ := hs_grid
    have hms_gt : mb < ms := by
      rw [hmb, hms] at hs_gt_b
      exact_mod_cast lt_of_mul_lt_mul_right hs_gt_b hd_pos.le
    have hms_le : ms ≤ mb + 1 := by
      rw [hmb, hms] at hs_le
      have : (ms : ℝ) * d ≤ ((mb + 1 : ℤ) : ℝ) * d := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_right this hd_pos
    have hs_eq : s = b + d := by
      rw [hms, hmb, show ms = mb + 1 by omega]; push_cast; ring
    rw [hv_eq, hs_eq]; ring
  · change v = s + d at hv_eq
    have hs_lt_b : s < b := lt_of_le_of_ne (fl_upper hf hb (by linarith)) hsb
    have hk_le_j : k ≤ j := by
      by_contra! hgt
      have : pow2 (j + 1) ≤ pow2 k := pow2_mono (by omega)
      linarith
    rcases hjl.eq_or_lt with hb_eq | hb_gt
    · -- `b = 2^j`
      let d_m := pow2 (j - (p : ℤ))
      have hdm_mem : b - d_m ∈ Fmt p := by
        rw [← hb_eq]
        have h2j : (2 : ℝ) ^ j = ((2 ^ p : ℤ) : ℝ) * d_m := by
          dsimp [d_m]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
        rw [h2j, show ((2 ^ p : ℤ) : ℝ) * d_m - d_m = ((2 ^ p - 1 : ℤ) : ℝ) * d_m by
          push_cast; ring]
        have h1le : (1 : ℤ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
        exact fmt_of_grid_le hp1 (by omega) (by omega)
      have hma_lt_dm : -a < d_m := by
        have hd2_le : d / 2 ≤ d_m := by
          have : d / 2 = pow2 (k - (p : ℤ)) := by
            dsimp [d]; rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
            norm_num [pow2]
          rw [this]; exact pow2_mono (by omega)
        linarith
      have hs_ge : b - d_m ≤ s := fl_lower hf hdm_mem (by linarith)
      have hs_ge_j1 : pow2 (j - 1) ≤ s := by
        have : d_m ≤ pow2 (j - 1) := pow2_mono (by omega)
        have : pow2 j = 2 * pow2 (j - 1) := by
          rw [show j = 1 + (j - 1) by omega, pow2_add]; norm_num [pow2]
        linarith
      have hs_grid : OnGrid (j - (p : ℤ)) s := by
        apply grid_of_fmt_of_large (hf.mem _)
        rw [show (p : ℤ) + (j - (p : ℤ)) - 1 = j - 1 by omega,
          abs_of_pos ((pow2_pos (j - 1)).trans_le hs_ge_j1)]
        exact hs_ge_j1
      obtain ⟨ms, hms⟩ := hs_grid
      have h2j : b = ((2 ^ p : ℤ) : ℝ) * d_m := by
        rw [← hb_eq]; dsimp [d_m]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
      have hms_lt : ms < 2 ^ p := by
        rw [hms, h2j] at hs_lt_b
        exact_mod_cast lt_of_mul_lt_mul_right hs_lt_b (pow2_pos _).le
      have hms_ge : 2 ^ p - 1 ≤ ms := by
        rw [hms, h2j] at hs_ge
        have : ((2 ^ p - 1 : ℤ) : ℝ) * d_m ≤ (ms : ℝ) * d_m := by
          rw [Int.cast_sub, Int.cast_one]; linarith
        exact_mod_cast le_of_mul_le_mul_right this (pow2_pos _)
      have hs_eq : s = b - d_m := by
        rw [hms, show ms = 2 ^ p - 1 by omega, h2j]; push_cast; ring
      have hsa_lt_j : s - a < pow2 j := by linarith [hs_eq, hma_lt_dm, hb_eq]
      have hkj1 : k = j - 1 := by
        have hk_lt_j : k < j := by
          by_contra! hge
          have : pow2 j ≤ pow2 k := pow2_mono hge
          linarith
        have hge : j - 1 ≤ k := by
          by_contra! hlt
          have : pow2 (k + 1) ≤ pow2 (j - 1) := pow2_mono (by omega)
          linarith
        omega
      have hd_eq : d = d_m := by dsimp [d, d_m]; congr 1; omega
      rw [hv_eq, hs_eq, hd_eq]; ring
    · -- `2^j < b < 2^(j+1)`
      let d_j := pow2 (j + 1 - (p : ℤ))
      have hb_grid : OnGrid (j + 1 - (p : ℤ)) b := by
        apply grid_of_fmt_of_large hb
        rw [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega, abs_of_pos hbpos]
        exact hjl
      obtain ⟨mb, hmb⟩ := hb_grid
      have h2j : (2 : ℝ) ^ j = ((2 ^ (p - 1) : ℤ) : ℝ) * d_j := by
        dsimp [d_j]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
      have h2j1 : (2 : ℝ) ^ (j + 1) = ((2 ^ p : ℤ) : ℝ) * d_j := by
        dsimp [d_j]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
      have hmb_gt : (2 : ℤ) ^ (p - 1) < mb := by
        rw [hmb, h2j] at hb_gt
        exact_mod_cast lt_of_mul_lt_mul_right hb_gt (pow2_pos _).le
      have hmb_lt : mb < 2 ^ p := by
        rw [hmb, h2j1] at hju
        exact_mod_cast lt_of_mul_lt_mul_right hju (pow2_pos _).le
      have hbd_mem : b - d_j ∈ Fmt p := by
        rw [hmb, show (mb : ℝ) * d_j - d_j = ((mb - 1 : ℤ) : ℝ) * d_j by push_cast; ring]
        have h0 : (0 : ℤ) ≤ 2 ^ (p - 1) := by positivity
        exact fmt_of_grid_le hp1 (by omega) (by omega)
      have hbd_ge_j : pow2 j ≤ b - d_j := by
        change (2 : ℝ) ^ j ≤ b - d_j
        rw [hmb, h2j]
        have hmb' : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ (mb : ℝ) - 1 := by
          have : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ ((mb - 1 : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (2 : ℤ) ^ (p - 1) ≤ mb - 1)
          simpa only [Int.cast_sub, Int.cast_one] using this
        nlinarith [pow2_pos (j + 1 - (p : ℤ))]
      have hma_lt_dj : -a < d_j := by
        have hd_le : d ≤ d_j := pow2_mono (by omega)
        linarith
      have hs_ge : b - d_j ≤ s := fl_lower hf hbd_mem (by linarith)
      have hs_ge_j : pow2 j ≤ s := hbd_ge_j.trans hs_ge
      have hs_grid : OnGrid (j + 1 - (p : ℤ)) s := by
        apply grid_of_fmt_of_large (hf.mem _)
        rw [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega,
          abs_of_pos ((pow2_pos j).trans_le hs_ge_j)]
        exact hs_ge_j
      obtain ⟨ms, hms⟩ := hs_grid
      have hms_lt : ms < mb := by
        rw [hms, hmb] at hs_lt_b
        exact_mod_cast lt_of_mul_lt_mul_right hs_lt_b (pow2_pos _).le
      have hms_ge : mb - 1 ≤ ms := by
        rw [hms, hmb] at hs_ge
        have : ((mb - 1 : ℤ) : ℝ) * d_j ≤ (ms : ℝ) * d_j := by push_cast; linarith
        exact_mod_cast le_of_mul_le_mul_right this (pow2_pos _)
      have hs_eq : s = b - d_j := by
        rw [hms, show ms = mb - 1 by omega, hmb]; push_cast; ring
      have hkj : k = j := by
        have hk_ge_j : j ≤ k := by
          by_contra! hlt
          have : pow2 (k + 1) ≤ pow2 j := pow2_mono (by omega)
          linarith
        omega
      have hd_eq : d = d_j := by dsimp [d, d_j]; congr 1; omega
      rw [hv_eq, hs_eq, hd_eq]; ring

/-- Core case analysis of `twoSum fl a b` when `0 < b` and `-b / 2 < a < b`:
either `a - (s - v) ∈ Fmt p` (so `e = fl (a + b - s)`), OR `v = b` (same), OR
`s = b` with `e1 + e2 ∈ Fmt p` and `|s + e - (a + b)| ≤ 2 u² · 2^k` where `2^k ≤ b`
and `(1 - u) · 2^k < a + b`. Also yields sharp binade bounds on `(twoSum fl a b).2`
and the error whenever `|a| + |b| < 2^M` or `|a + b| ≤ 2^M`. -/
private theorem twoSum_faithful_large_pos {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hbpos : 0 < b) (hab : |a| < b) :
    |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| ≤
        2 * (2 : ℝ) ^ (-2 * (p : ℤ)) * (|a| + |b|)
      ∧ |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| ≤
        (2 * (2 : ℝ) ^ (-2 * (p : ℤ)) / (1 - (2 : ℝ) ^ (-(p : ℤ)))) * |a + b|
      ∧ (∀ M : ℤ, |a| + |b| < pow2 M →
          |(twoSum fl a b).2| ≤ pow2 (M - (p : ℤ))
            ∧ |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| < pow2 (M - 2 * (p : ℤ)))
      ∧ (∀ M : ℤ, |a + b| ≤ pow2 M → |(twoSum fl a b).2| ≤ pow2 (M - (p : ℤ))) := by
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < pow2 (-(p : ℤ)) := pow2_pos _
  have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 8 :=
    (pow2_mono (by omega : -(p : ℤ) ≤ -3)).trans_eq (by norm_num [pow2])
  have h1mu : 0 < 1 - pow2 (-(p : ℤ)) := by linarith
  obtain ⟨hal, hau⟩ := abs_lt.mp hab
  by_cases hster : a ≤ -b / 2
  · have hsum : a + b ∈ Fmt p := by
      simpa only [sub_neg_eq_add, add_comm b a] using
        sub_exact hb (fmt_neg ha) (by linarith) (by linarith)
    have h0 := fl_fix hf (fmt_zero p)
    have hts : twoSum fl a b = (a + b, 0) := by
      unfold twoSum
      rw [fl_fix hf hsum, show a + b - a = b by ring, fl_fix hf hb,
        show a + b - b = a by ring, fl_fix hf ha, sub_self, h0, zero_add, sub_self, h0, h0]
    rw [hts]
    simp only [add_zero, sub_self, abs_zero]
    exact ⟨by positivity, by positivity, fun _ _ => ⟨(pow2_pos _).le, pow2_pos _⟩,
      fun _ _ => (pow2_pos _).le⟩
  · push Not at hster
    let s := fl (a + b)
    let v := fl (s - a)
    let w1 := s - v
    let e1 := fl (a - w1)
    let e2 := b - v
    let e := fl (e1 + e2)
    have hw1_fmt : w1 ∈ Fmt p := two_gap_large_faithful hf ha hb hbpos.le hab
    have he2_fmt : e2 ∈ Fmt p := b_sub_v_faithful hp hf hb hbpos hster hau
    have hts_eq : twoSum fl a b = (s, e) := by
      unfold twoSum
      change (s, fl (fl (a - fl w1) + fl e2)) = (s, e)
      rw [fl_fix hf hw1_fmt, fl_fix hf he2_fmt]
    rw [hts_eq]
    have hres_bound : |fl (a + b - s) - (a + b - s)| ≤ 2 * pow2 (-2 * (p : ℤ)) * |a + b| :=
      fl_residual_err hp1 hf (a + b)
    have hfrom_res : ∀ (heq : e = fl (a + b - s)),
        |s + e - (a + b)| ≤ 2 * pow2 (-2 * (p : ℤ)) * (|a| + |b|)
          ∧ |s + e - (a + b)| ≤
            (2 * pow2 (-2 * (p : ℤ)) / (1 - pow2 (-(p : ℤ)))) * |a + b|
          ∧ (∀ M : ℤ, |a| + |b| < pow2 M →
              |e| ≤ pow2 (M - (p : ℤ)) ∧ |s + e - (a + b)| < pow2 (M - 2 * (p : ℤ)))
          ∧ (∀ M : ℤ, |a + b| ≤ pow2 M → |e| ≤ pow2 (M - (p : ℤ))) := by
      intro heq
      have h1 : |s + e - (a + b)| ≤ 2 * pow2 (-2 * (p : ℤ)) * |a + b| := by
        rw [heq, show s + fl (a + b - s) - (a + b) = fl (a + b - s) - (a + b - s) by ring]
        exact hres_bound
      refine ⟨h1.trans (mul_le_mul_of_nonneg_left (abs_add_le a b) (by positivity)), ?_, ?_, ?_⟩
      · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [le_div_iff₀ h1mu]
        have : 0 ≤ 2 * pow2 (-2 * (p : ℤ)) := by positivity
        nlinarith
      · intro M hM
        have habM : |a + b| < pow2 M := (abs_add_le a b).trans_lt hM
        have hrem : |a + b - s| < pow2 (M - (p : ℤ)) := by
          rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf habM
        rw [heq]
        refine ⟨fl_abs_le hf (fmt_pow2 hp1 _) hrem.le, ?_⟩
        rw [show s + fl (a + b - s) - (a + b) = fl (a + b - s) - (a + b - s) by ring]
        simpa only [show M - (p : ℤ) - (p : ℤ) = M - 2 * (p : ℤ) by omega] using
          fl_err_lt_of_abs_lt_pow2 hp1 hf hrem
      · intro M hM
        have hrem : |a + b - s| < pow2 (M - (p : ℤ)) := by
          rw [abs_sub_comm]; exact fl_err_lt_of_abs_le_pow2 hp1 hf hM
        rw [heq]
        exact fl_abs_le hf (fmt_pow2 hp1 _) hrem.le
    by_cases hfmt : a - w1 ∈ Fmt p
    · apply hfrom_res
      dsimp [e, e1, e2, w1]
      rw [fl_fix hf hfmt, show a - (s - v) + (b - v) = a + b - s by ring]
    · -- `a - w1 = -(s - a - v) ∉ Fmt p`
      have hfmt' : s + (-a) - fl (s + (-a)) ∉ Fmt p := by
        intro h
        apply hfmt
        have : a - w1 = -(s + (-a) - fl (s + (-a))) := by
          dsimp [w1, v]; rw [← sub_eq_add_neg]; ring
        rw [this]
        exact fmt_neg h
      have hs_ge : b / 2 ≤ s := fl_lower hf (fmt_half hb) (by linarith)
      have herr_s := fl_err_le_two_u hp1 hf (a + b)
      have hab_pos : 0 < a + b := by linarith
      rw [abs_of_pos hab_pos] at herr_s
      have hsa_pos : 0 < s - a := by
        have := (abs_le.mp herr_s).1
        nlinarith
      have hsa_le : s - a ≤ 3 * s := by
        have := (abs_le.mp herr_s).2
        nlinarith
      have hle_s : |s + (-a) - fl (s + (-a))| ≤ |s| := by
        have hv_err : |s - a - fl (s - a)| ≤ 2 * pow2 (-(p : ℤ)) * (s - a) := by
          have h := fl_err_le_two_u hp1 hf (s - a)
          rwa [abs_sub_comm, abs_of_pos hsa_pos] at h
        rw [← sub_eq_add_neg, abs_of_pos (by linarith : 0 < s)]
        have h2u : 2 * pow2 (-(p : ℤ)) ≤ 1 / 4 := by linarith
        nlinarith only [hv_err, hsa_pos, hsa_le, h2u, hs_ge, hbpos]
      have ha_lt_err : |a| < |s - a - v| := by
        by_contra! hle
        exact hfmt' (add_error_of_le_min_faithful hp1 hf (hf.mem _) (fmt_neg ha) hle_s
          (by simpa only [← sub_eq_add_neg, abs_neg] using hle))
      obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow hsa_pos (by norm_num : (1 : ℝ) < 2)
      let d := pow2 (k + 1 - (p : ℤ))
      have hd_pos : 0 < d := pow2_pos _
      have herr_lt_d : |s - a - v| < d := by
        rw [abs_sub_comm]
        exact fl_err_lt_ulp hp1 hf (by rwa [abs_of_pos hsa_pos]) (by rwa [abs_of_pos hsa_pos])
      have ha_lt_d : |a| < d := ha_lt_err.trans herr_lt_d
      have hvs : v ≠ s := by
        intro h
        apply hfmt
        dsimp [w1]; rw [h, sub_self, sub_zero]; exact ha
      have ha0 : a ≠ 0 := by
        intro h
        apply hfmt
        have hv_eq : v = s := by dsimp [v]; rw [h, sub_zero, fl_fix hf (hf.mem _)]
        dsimp [w1]; rw [hv_eq, sub_self, sub_zero]; exact ha
      -- Determine `v` and `w1` cleanly for `a > 0` and `a < 0`
      have hcase_vw : (0 < a ∧ v = s - d ∧ w1 = d ∧ a < d / 2 ∧ pow2 k ≤ s)
          ∨ (a < 0 ∧ v = s + d ∧ w1 = -d ∧ -a < d / 2 ∧ pow2 k ≤ s) := by
        rcases lt_or_gt_of_ne ha0 with haneg | hapos
        · right
          have hma_lt : -a < d := by rwa [abs_of_neg haneg] at ha_lt_d
          have hs_ge_k : pow2 k ≤ s := by
            by_contra! hlt
            have hs_ge_k1 : pow2 (k - 1) ≤ s := by
              have hd_le : d ≤ pow2 (k - 1) := pow2_mono (by omega)
              have : pow2 k = 2 * pow2 (k - 1) := by
                rw [show k = 1 + (k - 1) by omega, pow2_add]; norm_num [pow2]
              linarith
            have hs_grid : OnGrid (k - (p : ℤ)) s := by
              apply grid_of_fmt_of_large (hf.mem _)
              rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega,
                abs_of_pos ((pow2_pos (k - 1)).trans_le hs_ge_k1)]
              exact hs_ge_k1
            have hd2 : d / 2 = pow2 (k - (p : ℤ)) := by
              dsimp [d]; rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
              norm_num [pow2]
            obtain ⟨ms, hms⟩ := hs_grid
            have h2p : pow2 k = ((2 ^ p : ℤ) : ℝ) * pow2 (k - (p : ℤ)) := by
              rw [← pow2_nat, ← pow2_add]; congr 1; omega
            have hms_lt : ms < 2 ^ p := by
              rw [hms, h2p] at hlt
              exact_mod_cast lt_of_mul_lt_mul_right hlt (pow2_pos _).le
            have hms_gt : (2 : ℤ) ^ p - 2 < ms := by
              have h1 : pow2 k - d < s := by linarith
              rw [hms, show d = 2 * pow2 (k - (p : ℤ)) by linarith, h2p] at h1
              have : (((2 : ℤ) ^ p - 2 : ℤ) : ℝ) * pow2 (k - (p : ℤ)) <
                  (ms : ℝ) * pow2 (k - (p : ℤ)) := by
                have hcast : (((2 : ℤ) ^ p - 2 : ℤ) : ℝ) * pow2 (k - (p : ℤ)) =
                    ((2 ^ p : ℤ) : ℝ) * pow2 (k - (p : ℤ)) - 2 * pow2 (k - (p : ℤ)) := by
                  push_cast; ring
                linarith
              exact_mod_cast lt_of_mul_lt_mul_right this (pow2_pos _).le
            have hms_eq : ms = 2 ^ p - 1 := by omega
            have hs_eq : s = pow2 k - d / 2 := by
              rw [hms, hms_eq, hd2, h2p]; push_cast; ring
            have hhi_mem : pow2 k + d ∈ Fmt p := by
              have : pow2 k + d = ((2 ^ (p - 1) + 1 : ℤ) : ℝ) * d := by
                have h2p1 : pow2 k = ((2 ^ (p - 1) : ℤ) : ℝ) * d := by
                  dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
                rw [h2p1]; push_cast; ring
              rw [this]
              have h2p2 : (2 : ℤ) ^ (p - 1) + 1 ≤ 2 ^ p := by
                have h1 : (2 : ℤ) ^ (p - 1) * 2 = 2 ^ p := by
                  rw [← pow_succ]; congr 1; omega
                have h2 : (1 : ℤ) ≤ 2 ^ (p - 1) := one_le_pow₀ (by norm_num)
                omega
              exact fmt_of_grid_le hp1 (by positivity) h2p2
            have hv_lo : pow2 k ≤ v := fl_lower hf (fmt_pow2 hp1 k) hkl
            have hv_hi : v ≤ pow2 k + d := fl_upper hf hhi_mem (by linarith [hs_eq, hma_lt, hd_pos])
            have hv_grid : OnGrid (k + 1 - (p : ℤ)) v := by
              apply grid_of_fmt_of_large (hf.mem _)
              rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
                abs_of_pos ((pow2_pos k).trans_le hv_lo)]
              exact hv_lo
            obtain ⟨mv, hmv⟩ := hv_grid
            have h2p1 : pow2 k = ((2 ^ (p - 1) : ℤ) : ℝ) * d := by
              dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
            have hmv_ge : (2 : ℤ) ^ (p - 1) ≤ mv := by
              rw [hmv, h2p1] at hv_lo
              exact_mod_cast le_of_mul_le_mul_right hv_lo hd_pos
            have hmv_le : mv ≤ (2 : ℤ) ^ (p - 1) + 1 := by
              rw [hmv] at hv_hi
              have : (mv : ℝ) * d ≤ (((2 : ℤ) ^ (p - 1) + 1 : ℤ) : ℝ) * d := by
                rw [h2p1] at hv_hi; rw [Int.cast_add, Int.cast_one]; linarith
              exact_mod_cast le_of_mul_le_mul_right this hd_pos
            rcases (show mv = 2 ^ (p - 1) ∨ mv = 2 ^ (p - 1) + 1 by omega) with rfl | rfl
            · have hv_eq : v = pow2 k := by rw [hmv, h2p1]
              have hw1_eq : w1 = -d / 2 := by dsimp [w1]; rw [hs_eq, hv_eq]; ring
              apply hfmt
              have : a - w1 = -((-a) - d / 2) := by rw [hw1_eq]; ring
              rw [this]
              apply fmt_neg
              exact sub_exact (fmt_neg ha) (by rw [hd2]; exact fmt_pow2 hp1 _) (by linarith) (by linarith)
            · have hv_eq : v = pow2 k + d := by rw [hmv, h2p1]; push_cast; ring
              have hw1_eq : w1 = -(3 * (d / 2)) := by dsimp [w1]; rw [hs_eq, hv_eq]; ring
              have ha_ge : pow2 (k - (p : ℤ)) ≤ |a| := by
                rw [abs_of_neg haneg, ← hd2]; linarith
              have ha_grid : OnGrid (k + 1 - 2 * (p : ℤ)) a := by
                apply grid_of_fmt_of_large ha
                simpa only [show (p : ℤ) + (k + 1 - 2 * (p : ℤ)) - 1 = k - (p : ℤ) by omega] using ha_ge
              have hw1_grid : OnGrid (k + 1 - 2 * (p : ℤ)) w1 := by
                rw [hw1_eq, hd2, show -(3 * pow2 (k - (p : ℤ))) =
                    ((-3 : ℤ) : ℝ) * pow2 (k - (p : ℤ)) by push_cast; ring]
                exact grid_of_exponent (by omega : k + 1 - 2 * (p : ℤ) ≤ k - (p : ℤ)) (-3)
              have haw_grid := grid_sub ha_grid hw1_grid
              have haw_le : |a - w1| ≤ d := by
                rw [hw1_eq, abs_of_nonneg (by linarith)]
                linarith
              apply hfmt
              rcases haw_le.lt_or_eq with hlt' | heq'
              · apply fmt_of_grid_lt_pow2 haw_grid
                simpa only [show (p : ℤ) + (k + 1 - 2 * (p : ℤ)) = k + 1 - (p : ℤ) by omega] using hlt'
              · rw [abs_of_nonneg (by rw [hw1_eq]; linarith)] at heq'
                rw [heq']
                exact fmt_pow2 hp1 _
          -- Now `pow2 k ≤ s < s - a < pow2 (k + 1)`
          have hs_grid : OnGrid (k + 1 - (p : ℤ)) s := by
            apply grid_of_fmt_of_large (hf.mem _)
            rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
              abs_of_pos ((pow2_pos k).trans_le hs_ge_k)]
            exact hs_ge_k
          obtain ⟨ms, hms⟩ := hs_grid
          have h2p : pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
            dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
          have hms0 : 0 ≤ ms := by
            have hs_pos : 0 < (ms : ℝ) * d := hms ▸ (pow2_pos k).trans_le hs_ge_k
            have : (0 : ℝ) < (ms : ℝ) := pos_of_mul_pos_left hs_pos hd_pos.le
            exact_mod_cast this.le
          have hms_lt : ms < 2 ^ p := by
            have hs_lt : s < pow2 (k + 1) := by linarith
            rw [hms, h2p] at hs_lt
            exact_mod_cast lt_of_mul_lt_mul_right hs_lt hd_pos.le
          have hsd_mem : s + d ∈ Fmt p := by
            rw [hms, show (ms : ℝ) * d + d = ((ms + 1 : ℤ) : ℝ) * d by push_cast; ring]
            exact fmt_of_grid_le hp1 (by omega) (by omega)
          have hv_lo : s ≤ v := fl_lower hf (hf.mem _) (by linarith)
          have hv_hi : v ≤ s + d := fl_upper hf hsd_mem (by linarith)
          have hv_grid : OnGrid (k + 1 - (p : ℤ)) v := by
            apply grid_of_fmt_of_large (hf.mem _)
            rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
              abs_of_pos (((pow2_pos k).trans_le hs_ge_k).trans_le hv_lo)]
            exact hs_ge_k.trans hv_lo
          obtain ⟨mv, hmv⟩ := hv_grid
          have hmv_ge : ms ≤ mv := by
            rw [hms, hmv] at hv_lo
            exact_mod_cast le_of_mul_le_mul_right hv_lo hd_pos
          have hmv_le : mv ≤ ms + 1 := by
            rw [hms, hmv] at hv_hi
            have : (mv : ℝ) * d ≤ ((ms + 1 : ℤ) : ℝ) * d := by push_cast; linarith
            exact_mod_cast le_of_mul_le_mul_right this hd_pos
          have hv_eq : v = s + d := by
            rcases (show mv = ms ∨ mv = ms + 1 by omega) with rfl | rfl
            · exact False.elim (hvs (by rw [hmv, hms]))
            · rw [hmv, hms]; push_cast; ring
          have hw1_eq : w1 = -d := by dsimp [w1]; rw [hv_eq]; ring
          have hma_half : -a < d / 2 := by
            by_contra! hge
            apply hfmt
            have : a - w1 = d - (-a) := by rw [hw1_eq]; ring
            rw [this]
            exact sub_exact (fmt_pow2 hp1 _) (fmt_neg ha) (by linarith) (by linarith)
          exact ⟨haneg, hv_eq, hw1_eq, hma_half, hs_ge_k⟩
        · left
          have ha_lt : a < d := by rwa [abs_of_pos hapos] at ha_lt_d
          have hs_ge_k : pow2 k ≤ s := by linarith
          have hsd_mem : s - d ∈ Fmt p := by
            by_cases hs_lt : s < pow2 (k + 1)
            · have hs_grid : OnGrid (k + 1 - (p : ℤ)) s := by
                apply grid_of_fmt_of_large (hf.mem _)
                rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
                  abs_of_pos ((pow2_pos k).trans_le hs_ge_k)]
                exact hs_ge_k
              obtain ⟨ms, hms⟩ := hs_grid
              have h2p : pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
                dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
              have h2p1 : pow2 k = ((2 ^ (p - 1) : ℤ) : ℝ) * d := by
                dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
              have hms_ge : (2 : ℤ) ^ (p - 1) ≤ ms := by
                rw [hms, h2p1] at hs_ge_k
                exact_mod_cast le_of_mul_le_mul_right hs_ge_k hd_pos
              have hms_lt : ms < 2 ^ p := by
                rw [hms, h2p] at hs_lt
                exact_mod_cast lt_of_mul_lt_mul_right hs_lt hd_pos.le
              have h1le : (1 : ℤ) ≤ 2 ^ (p - 1) := one_le_pow₀ (by norm_num)
              rw [hms, show (ms : ℝ) * d - d = ((ms - 1 : ℤ) : ℝ) * d by push_cast; ring]
              exact fmt_of_grid_le hp1 (by omega) (by omega)
            · push Not at hs_lt
              have hs_grid : OnGrid (k + 2 - (p : ℤ)) s := by
                apply grid_of_fmt_of_large (hf.mem _)
                rw [show (p : ℤ) + (k + 2 - (p : ℤ)) - 1 = k + 1 by omega,
                  abs_of_pos ((pow2_pos (k + 1)).trans_le hs_lt)]
                exact hs_lt
              obtain ⟨ms, hms⟩ := hs_grid
              have h2d : pow2 (k + 2 - (p : ℤ)) = 2 * d := by
                dsimp [d]; rw [show k + 2 - (p : ℤ) = 1 + (k + 1 - (p : ℤ)) by omega, pow2_add]
                norm_num [pow2]
              have h2p : pow2 (k + 1) = ((2 ^ (p - 1) : ℤ) : ℝ) * pow2 (k + 2 - (p : ℤ)) := by
                rw [← pow2_nat, ← pow2_add]; congr 1; omega
              have hms_ge : (2 : ℤ) ^ (p - 1) ≤ ms := by
                rw [hms, h2p] at hs_lt
                exact_mod_cast le_of_mul_le_mul_right hs_lt (pow2_pos _)
              have hms_lt : ms < (2 : ℤ) ^ (p - 1) + 1 := by
                have hup : s < pow2 (k + 1) + 2 * d := by linarith [hku, ha_lt, hd_pos]
                rw [hms, h2p, ← h2d] at hup
                have : (ms : ℝ) * pow2 (k + 2 - (p : ℤ)) <
                    (((2 : ℤ) ^ (p - 1) + 1 : ℤ) : ℝ) * pow2 (k + 2 - (p : ℤ)) := by
                  rw [Int.cast_add, Int.cast_one]; linarith
                exact_mod_cast lt_of_mul_lt_mul_right this (pow2_pos _).le
              have hs_eq : s = pow2 (k + 1) := by
                rw [hms, show ms = 2 ^ (p - 1) by omega, h2p]
              have h2pd : pow2 (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
                dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
              rw [hs_eq, h2pd, show ((2 ^ p : ℤ) : ℝ) * d - d = ((2 ^ p - 1 : ℤ) : ℝ) * d by
                push_cast; ring]
              have h1le : (1 : ℤ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
              exact fmt_of_grid_le hp1 (by omega) (by omega)
          have hv_lo : s - d ≤ v := fl_lower hf hsd_mem (by linarith)
          have hv_hi : v ≤ s := fl_upper hf (hf.mem _) (by linarith)
          have hs_grid : OnGrid (k + 1 - (p : ℤ)) s := by
            apply grid_of_fmt_of_large (hf.mem _)
            rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
              abs_of_pos ((pow2_pos k).trans_le hs_ge_k)]
            exact hs_ge_k
          have hv_ge_k : pow2 k ≤ v := fl_lower hf (fmt_pow2 hp1 k) hkl
          have hv_grid : OnGrid (k + 1 - (p : ℤ)) v := by
            apply grid_of_fmt_of_large (hf.mem _)
            rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega,
              abs_of_pos ((pow2_pos k).trans_le hv_ge_k)]
            exact hv_ge_k
          obtain ⟨ms, hms⟩ := hs_grid
          obtain ⟨mv, hmv⟩ := hv_grid
          have hmv_ge : ms - 1 ≤ mv := by
            rw [hms, hmv] at hv_lo
            have : ((ms - 1 : ℤ) : ℝ) * d ≤ (mv : ℝ) * d := by push_cast; linarith
            exact_mod_cast le_of_mul_le_mul_right this hd_pos
          have hmv_le : mv ≤ ms := by
            rw [hms, hmv] at hv_hi
            exact_mod_cast le_of_mul_le_mul_right hv_hi hd_pos
          have hv_eq : v = s - d := by
            rcases (show mv = ms - 1 ∨ mv = ms by omega) with rfl | rfl
            · rw [hmv, hms]; push_cast; ring
            · exact False.elim (hvs (by rw [hmv, hms]))
          have hw1_eq : w1 = d := by dsimp [w1]; rw [hv_eq]; ring
          have ha_half : a < d / 2 := by
            by_contra! hge
            apply hfmt
            have : a - w1 = -(d - a) := by rw [hw1_eq]; ring
            rw [this]
            exact fmt_neg (sub_exact (fmt_pow2 hp1 _) ha (by linarith) (by linarith))
          exact ⟨hapos, hv_eq, hw1_eq, ha_half, hs_ge_k⟩
      -- Now split on `s = b` vs `s ≠ b`
      by_cases hsb : s = b
      · -- `s = b`: `e2 = w1`, Sterbenz makes `e1 + e2 ∈ Fmt p` (`d2 = 0`)!
        have he2_eq : e2 = w1 := by dsimp [e2, w1]; rw [hsb]
        have he1e2_fmt : e1 + e2 ∈ Fmt p := by
          rcases hcase_vw with ⟨hapos, _, hw1_eq, ha_half, _⟩ | ⟨haneg, _, hw1_eq, hma_half, _⟩
          · have he1_lo : -d ≤ e1 := fl_lower hf (fmt_neg (fmt_pow2 hp1 _)) (by rw [hw1_eq]; linarith)
            have he1_hi : e1 ≤ -d / 2 := fl_upper hf
              (by simpa only [neg_div] using fmt_neg (fmt_half (fmt_pow2 hp1 (k + 1 - (p : ℤ)))))
              (by rw [hw1_eq]; linarith)
            rw [he2_eq, hw1_eq, show e1 + d = d - (-e1) by ring]
            exact sub_exact (fmt_pow2 hp1 _) (fmt_neg (hf.mem _)) (by linarith) (by linarith)
          · have he1_lo : d / 2 ≤ e1 := fl_lower hf (fmt_half (fmt_pow2 hp1 _))
              (by rw [hw1_eq]; linarith)
            have he1_hi : e1 ≤ d := fl_upper hf (fmt_pow2 hp1 _) (by rw [hw1_eq]; linarith)
            rw [he2_eq, hw1_eq, show e1 + -d = -(d - e1) by ring]
            exact fmt_neg (sub_exact (fmt_pow2 hp1 _) (hf.mem _) (by linarith) (by linarith))
        have he_eq : e = e1 + e2 := fl_fix hf he1e2_fmt
        have herr_eq : s + e - (a + b) = e1 - (a - w1) := by
          rw [he_eq]; dsimp [e2, w1]; ring
        rw [herr_eq]
        have haw_lt : |a - w1| < d := by
          rcases hcase_vw with ⟨hapos, _, hw1_eq, ha_half, _⟩ | ⟨haneg, _, hw1_eq, hma_half, _⟩
          · rw [hw1_eq, abs_of_neg (by linarith)]; linarith
          · rw [hw1_eq, abs_of_pos (by linarith)]; linarith
        have he_le_d2 : |e| ≤ d / 2 := by
          rw [he_eq]
          rcases hcase_vw with ⟨hapos, _, hw1_eq, ha_half, _⟩ | ⟨haneg, _, hw1_eq, hma_half, _⟩
          · have he1_lo : -d ≤ e1 := fl_lower hf (fmt_neg (fmt_pow2 hp1 _)) (by rw [hw1_eq]; linarith)
            have he1_hi : e1 ≤ -d / 2 := fl_upper hf
              (by simpa only [neg_div] using fmt_neg (fmt_half (fmt_pow2 hp1 (k + 1 - (p : ℤ)))))
              (by rw [hw1_eq]; linarith)
            rw [he2_eq, hw1_eq, abs_of_nonneg (by linarith)]; linarith
          · have he1_lo : d / 2 ≤ e1 := fl_lower hf (fmt_half (fmt_pow2 hp1 _))
              (by rw [hw1_eq]; linarith)
            have he1_hi : e1 ≤ d := fl_upper hf (fmt_pow2 hp1 _) (by rw [hw1_eq]; linarith)
            rw [he2_eq, hw1_eq, abs_of_nonpos (by linarith)]; linarith
        have hd2_pow : d / 2 = pow2 (k - (p : ℤ)) := by
          dsimp [d]; rw [show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by omega, pow2_add]
          norm_num [pow2]
        have he1_err_pow : |e1 - (a - w1)| < pow2 (k + 1 - 2 * (p : ℤ)) := by
          simpa only [show k + 1 - (p : ℤ) - (p : ℤ) = k + 1 - 2 * (p : ℤ) by omega] using
            fl_err_lt_of_abs_lt_pow2 hp1 hf haw_lt
        have he1_err : |e1 - (a - w1)| < 2 * pow2 (-2 * (p : ℤ)) * pow2 k := by
          have hpow_u2 : pow2 (k + 1 - 2 * (p : ℤ)) = 2 * pow2 (-2 * (p : ℤ)) * pow2 k := by
            rw [show k + 1 - 2 * (p : ℤ) = 1 + (-2 * (p : ℤ) + k) by omega, pow2_add, pow2_add]
            norm_num [pow2]; ring
          rwa [← hpow_u2]
        have hk_le_b : pow2 k ≤ b := by
          rcases hcase_vw with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> rwa [hsb] at h
        have ha_half_abs : |a| < d / 2 := by
          rcases hcase_vw with ⟨hapos, _, _, h, _⟩ | ⟨haneg, _, _, h, _⟩
          · rwa [abs_of_pos hapos]
          · rwa [abs_of_neg haneg]
        have hd2_eq : d / 2 = pow2 (-(p : ℤ)) * pow2 k := by
          dsimp [d]
          rw [show k + 1 - (p : ℤ) = 1 + (-(p : ℤ) + k) by omega, pow2_add, pow2_add]
          norm_num [pow2]
        have hab_ge : (1 - pow2 (-(p : ℤ))) * pow2 k ≤ |a + b| := by
          rw [abs_of_pos hab_pos]
          have := (abs_lt.mp ha_half_abs).1
          nlinarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : pow2 k ≤ |a| + |b| := by rw [abs_of_pos hbpos]; linarith [abs_nonneg a]
          exact he1_err.le.trans (mul_le_mul_of_nonneg_left this (by positivity))
        · have hk_le : pow2 k ≤ |a + b| / (1 - pow2 (-(p : ℤ))) := (le_div_iff₀ h1mu).mpr (by linarith)
          calc |e1 - (a - w1)| ≤ 2 * pow2 (-2 * (p : ℤ)) * pow2 k := he1_err.le
            _ ≤ 2 * pow2 (-2 * (p : ℤ)) * (|a + b| / (1 - pow2 (-(p : ℤ)))) :=
                mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = (2 * pow2 (-2 * (p : ℤ)) / (1 - pow2 (-(p : ℤ)))) * |a + b| := by ring
        · intro M hM
          have hkM : k + 1 ≤ M := by
            by_contra! hgt
            have hle : pow2 M ≤ pow2 k := pow2_mono (by omega)
            rw [abs_of_pos hbpos] at hM
            linarith [abs_nonneg a]
          refine ⟨(he_le_d2.trans_eq hd2_pow).trans (pow2_mono (by omega)),
            he1_err_pow.trans_le (pow2_mono (by omega))⟩
        · intro M hM
          have hkM : k ≤ M := by
            by_contra! hgt
            have hle : pow2 (M + 1) ≤ pow2 k := pow2_mono (by omega)
            have h2M : pow2 (M + 1) = 2 * pow2 M := by
              rw [show M + 1 = 1 + M by omega, pow2_add]; norm_num [pow2]
            nlinarith [pow2_pos M]
          exact (he_le_d2.trans_eq hd2_pow).trans (pow2_mono (by omega))
      · -- `s ≠ b`: we show `v = b`, so `e2 = 0` and `e = fl (a + b - s)`!
        have hvb : v = b := twoSum_v_eq_b_of_ne hp hf hb hbpos hkl hku hsb hcase_vw
        apply hfrom_res
        dsimp [e, e1, e2, w1]
        rw [hvb, sub_self, add_zero, show a - (s - b) = a + b - s by ring, fl_fix hf (hf.mem _)]

/-- **Faithful `twoSum` error bound (sum-of-magnitudes):** for all `p ≥ 3`, all faithful
roundings `fl`, and all `a, b ∈ Fmt p`, `twoSum fl a b` has error at most
`2 · u² · (|a| + |b|)`. -/
theorem twoSum_faithful_err_abs_sum {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) :
    |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| ≤
      2 * (2 : ℝ) ^ (-2 * (p : ℤ)) * (|a| + |b|) := by
  have hp1 : 1 ≤ p := by omega
  rcases le_or_gt |b| |a| with hab | hab
  · have hgap := quick_gap_abs_ge_faithful hf ha hb hab
    have hts : twoSum fl a b = (fl (a + b), fl (a + b - fl (a + b))) := by
      unfold twoSum
      rw [fl_fix hf hgap, show fl (a + b) - (fl (a + b) - a) = a by ring,
        fl_fix hf ha, sub_self, fl_fix hf (fmt_zero p), zero_add,
        show b - (fl (a + b) - a) = a + b - fl (a + b) by ring, fl_fix hf (hf.mem _)]
    rw [hts]
    have h := fl_residual_err hp1 hf (a + b)
    rw [show fl (a + b) + fl (a + b - fl (a + b)) - (a + b) =
      fl (a + b - fl (a + b)) - (a + b - fl (a + b)) by ring]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_add_le a b) (by positivity))
  · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · have h := (twoSum_faithful_large_pos hp (fl_reflect hf) (fmt_neg ha) (fmt_neg hb)
        (neg_pos.mpr hbneg) (by simpa only [abs_neg, abs_of_neg hbneg] using hab)).1
      have hts_neg : twoSum (fun x => -fl (-x)) (-a) (-b) =
          (-(twoSum fl a b).1, -(twoSum fl a b).2) := by
        unfold twoSum
        simp only [neg_add', neg_sub', neg_neg]
      rw [hts_neg, abs_neg, abs_neg] at h
      simpa only [show -(twoSum fl a b).1 + -(twoSum fl a b).2 - (-a + -b) =
        -((twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)) by ring, abs_neg] using h
    · rw [abs_zero] at hab; linarith [abs_nonneg a]
    · exact (twoSum_faithful_large_pos hp hf ha hb hbpos
        (by rwa [abs_of_nonneg hbpos.le] at hab)).1

/-- **Faithful `twoSum` relative error bound:** for all `p ≥ 3`, all faithful roundings `fl`,
and all `a, b ∈ Fmt p`, `twoSum fl a b` has true relative error at most
`(2 u² / (1 - u)) · |a + b|` (and hence `≤ 3 u² · |a + b|`). -/
theorem twoSum_faithful_err {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) :
    |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| ≤
      (2 * (2 : ℝ) ^ (-2 * (p : ℤ)) / (1 - (2 : ℝ) ^ (-(p : ℤ)))) * |a + b| := by
  have hp1 : 1 ≤ p := by omega
  have hu_le : pow2 (-(p : ℤ)) ≤ 1 / 8 := by
    have : pow2 (-(p : ℤ)) ≤ pow2 (-3) := pow2_mono (by omega)
    norm_num [pow2] at this ⊢; exact this
  have h1mu : 0 < 1 - pow2 (-(p : ℤ)) := by linarith
  rcases le_or_gt |b| |a| with hab | hab
  · have hgap := quick_gap_abs_ge_faithful hf ha hb hab
    have hts : twoSum fl a b = (fl (a + b), fl (a + b - fl (a + b))) := by
      unfold twoSum
      rw [fl_fix hf hgap, show fl (a + b) - (fl (a + b) - a) = a by ring,
        fl_fix hf ha, sub_self, fl_fix hf (fmt_zero p), zero_add,
        show b - (fl (a + b) - a) = a + b - fl (a + b) by ring, fl_fix hf (hf.mem _)]
    rw [hts, show fl (a + b) + fl (a + b - fl (a + b)) - (a + b) =
      fl (a + b - fl (a + b)) - (a + b - fl (a + b)) by ring]
    refine (fl_residual_err hp1 hf (a + b)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [le_div_iff₀ h1mu]
    have : 0 ≤ 2 * pow2 (-2 * (p : ℤ)) := by positivity
    nlinarith [pow2_pos (-(p : ℤ))]
  · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · have h := (twoSum_faithful_large_pos hp (fl_reflect hf) (fmt_neg ha) (fmt_neg hb)
        (neg_pos.mpr hbneg) (by simpa only [abs_neg, abs_of_neg hbneg] using hab)).2.1
      have hts_neg : twoSum (fun x => -fl (-x)) (-a) (-b) =
          (-(twoSum fl a b).1, -(twoSum fl a b).2) := by
        unfold twoSum
        simp only [neg_add', neg_sub', neg_neg]
      rw [hts_neg] at h
      have h1 : -(twoSum fl a b).1 + -(twoSum fl a b).2 - (-a + -b) =
          -((twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)) := by ring
      rw [h1, neg_add', abs_neg, abs_neg] at h
      exact h
    · rw [abs_zero] at hab; linarith [abs_nonneg a]
    · exact (twoSum_faithful_large_pos hp hf ha hb hbpos
        (by rwa [abs_of_nonneg hbpos.le] at hab)).2.1

/-- Binade bounds for `twoSum` under `IsFaithful`:
if `|a| + |b| < 2^M`, then `|(twoSum fl a b).2| ≤ 2^(M - p)` and
`|(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| < 2^(M - 2p)`. -/
private theorem twoSum_faithful_pow2_bounds {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p)
    (hf : IsFaithful p fl) {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p)
    {M : ℤ} (hM : |a| + |b| < pow2 M) :
    |(twoSum fl a b).2| ≤ pow2 (M - (p : ℤ))
      ∧ |(twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)| < pow2 (M - 2 * (p : ℤ)) := by
  have hp1 : 1 ≤ p := by omega
  rcases le_or_gt |b| |a| with hab | hab
  · have hgap := quick_gap_abs_ge_faithful hf ha hb hab
    have hts : twoSum fl a b = (fl (a + b), fl (a + b - fl (a + b))) := by
      unfold twoSum
      rw [fl_fix hf hgap, show fl (a + b) - (fl (a + b) - a) = a by ring,
        fl_fix hf ha, sub_self, fl_fix hf (fmt_zero p), zero_add,
        show b - (fl (a + b) - a) = a + b - fl (a + b) by ring, fl_fix hf (hf.mem _)]
    have habM : |a + b| < pow2 M := (abs_add_le a b).trans_lt hM
    have hrem : |a + b - fl (a + b)| < pow2 (M - (p : ℤ)) := by
      rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf habM
    rw [hts]
    refine ⟨fl_abs_le hf (fmt_pow2 hp1 _) hrem.le, ?_⟩
    rw [show fl (a + b) + fl (a + b - fl (a + b)) - (a + b) =
      fl (a + b - fl (a + b)) - (a + b - fl (a + b)) by ring]
    simpa only [show M - (p : ℤ) - (p : ℤ) = M - 2 * (p : ℤ) by omega] using
      fl_err_lt_of_abs_lt_pow2 hp1 hf hrem
  · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · have h := (twoSum_faithful_large_pos hp (fl_reflect hf) (fmt_neg ha) (fmt_neg hb)
        (neg_pos.mpr hbneg) (by simpa only [abs_neg, abs_of_neg hbneg] using hab)).2.2.1 M
        (by simpa only [abs_neg] using hM)
      have hts_neg : twoSum (fun x => -fl (-x)) (-a) (-b) =
          (-(twoSum fl a b).1, -(twoSum fl a b).2) := by
        unfold twoSum; simp only [neg_add', neg_sub', neg_neg]
      rw [hts_neg, abs_neg] at h
      exact ⟨h.1, by
        simpa only [show -(twoSum fl a b).1 + -(twoSum fl a b).2 - (-a + -b) =
          -((twoSum fl a b).1 + (twoSum fl a b).2 - (a + b)) by ring, abs_neg] using h.2⟩
    · rw [abs_zero] at hab; linarith [abs_nonneg a]
    · exact (twoSum_faithful_large_pos hp hf ha hb hbpos
        (by rwa [abs_of_nonneg hbpos.le] at hab)).2.2.1 M hM

/-- If `|a + b| ≤ 2^M`, then `|(twoSum fl a b).2| ≤ 2^(M - p)` under `IsFaithful`. -/
private theorem twoSum_lo_le_of_sum_le_pow2 {p : ℕ} {fl : ℝ → ℝ} (hp : 3 ≤ p)
    (hf : IsFaithful p fl) {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p)
    {M : ℤ} (hM : |a + b| ≤ pow2 M) :
    |(twoSum fl a b).2| ≤ pow2 (M - (p : ℤ)) := by
  have hp1 : 1 ≤ p := by omega
  rcases le_or_gt |b| |a| with hab | hab
  · have hgap := quick_gap_abs_ge_faithful hf ha hb hab
    have hts : twoSum fl a b = (fl (a + b), fl (a + b - fl (a + b))) := by
      unfold twoSum
      rw [fl_fix hf hgap, show fl (a + b) - (fl (a + b) - a) = a by ring,
        fl_fix hf ha, sub_self, fl_fix hf (fmt_zero p), zero_add,
        show b - (fl (a + b) - a) = a + b - fl (a + b) by ring, fl_fix hf (hf.mem _)]
    have hrem : |a + b - fl (a + b)| < pow2 (M - (p : ℤ)) := by
      rw [abs_sub_comm]; exact fl_err_lt_of_abs_le_pow2 hp1 hf hM
    rw [hts]
    exact fl_abs_le hf (fmt_pow2 hp1 _) hrem.le
  · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · have h := (twoSum_faithful_large_pos hp (fl_reflect hf) (fmt_neg ha) (fmt_neg hb)
        (neg_pos.mpr hbneg) (by simpa only [abs_neg, abs_of_neg hbneg] using hab)).2.2.2 M
        (by simpa only [neg_add', abs_neg] using hM)
      have hts_neg : twoSum (fun x => -fl (-x)) (-a) (-b) =
          (-(twoSum fl a b).1, -(twoSum fl a b).2) := by
        unfold twoSum; simp only [neg_add', neg_sub', neg_neg]
      rw [hts_neg, abs_neg] at h
      exact h
    · rw [abs_zero] at hab; linarith [abs_nonneg a]
    · exact (twoSum_faithful_large_pos hp hf ha hb hbpos
        (by rwa [abs_of_nonneg hbpos.le] at hab)).2.2.2 M hM

/-! ## 5. Faithful normalization closure and explicit `< 2⁻⁴⁴` binary32 `df_add` bounds -/

/-- Faithful normalization invariant for a double-float pair `(hi, lo)` at precision `p`:
both limbs lie in `Fmt p` and `|lo| ≤ 2 · 2^(-p) · |hi|` (which implies `hi = 0 → lo = 0`).
Unlike RN normalization (`|lo| ≤ 2^(-p) · |hi|`), this invariant is **preserved** by
`quickTwoSum` and `dfAdd` under arbitrary deterministic faithful rounding (`IsFaithful`),
enabling inductive chaining across sequences of `df_add` operations. -/
def IsFaithfulNormalized (p : ℕ) (a : ℝ × ℝ) : Prop :=
  a.1 ∈ Fmt p ∧ a.2 ∈ Fmt p ∧ |a.2| ≤ 2 * (2 : ℝ) ^ (-(p : ℤ)) * |a.1|

/-- Faithful normalization implies `hi = 0 → lo = 0`. -/
theorem lo_eq_zero_of_faithfulNormalized {p : ℕ} {a : ℝ × ℝ}
    (ha : IsFaithfulNormalized p a) (h0 : a.1 = 0) : a.2 = 0 := by
  have h := ha.2.2
  rw [h0, abs_zero, mul_zero] at h
  exact abs_nonpos_iff.mp h

/-- Every RN-normalized double-float is faithfully normalized. -/
theorem isFaithfulNormalized_of_isNormalized {p : ℕ} {rn : ℝ → ℝ} (hp : 1 ≤ p) (hr : IsRN p rn)
    {a : ℝ × ℝ} (ha : IsNormalized p rn a) : IsFaithfulNormalized p a := by
  refine ⟨ha.1, ha.2.1, ?_⟩
  have h := abs_lo_le_u_mul_hi_of_normalized hp hr ha
  have hnn : 0 ≤ (2 : ℝ) ^ (-(p : ℤ)) * |a.1| := by positivity
  linarith only [h, hnn]

/-- **Faithful closure of `quickTwoSum`:** under any `IsFaithful p fl` (`p ≥ 1`) and
`ulpGrid p b a`, the output `(r_hi, r_lo) = quickTwoSum fl a b` satisfies
`IsFaithfulNormalized p (quickTwoSum fl a b)`. -/
theorem quickTwoSum_faithfulNormalized {p : ℕ} {fl : ℝ → ℝ} (hp : 1 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ} (ha : a ∈ Fmt p) (hb : b ∈ Fmt p) (hgrid : ulpGrid p b a) :
    IsFaithfulNormalized p (quickTwoSum fl a b) := by
  rw [quickTwoSum_eq_faithful_of_ulpGrid hp hf ha hb hgrid]
  refine ⟨hf.mem _, hf.mem _, ?_⟩
  by_cases h0 : a + b = 0
  · rw [h0, fl_fix hf (fmt_zero p), sub_self, fl_fix hf (fmt_zero p), abs_zero, mul_zero]
  · obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow (abs_pos.mpr h0) (by norm_num : (1 : ℝ) < 2)
    have hhi : pow2 k ≤ |fl (a + b)| := fl_abs_ge hf (fmt_pow2 hp k) hkl
    have hrem : |a + b - fl (a + b)| < pow2 (k + 1 - (p : ℤ)) := by
      rw [abs_sub_comm]; exact fl_err_lt_ulp hp hf hkl hku
    have hlo : |fl (a + b - fl (a + b))| ≤ pow2 (k + 1 - (p : ℤ)) :=
      fl_abs_le hf (fmt_pow2 hp _) hrem.le
    have hpow : pow2 (k + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ (-(p : ℤ)) * pow2 k := by
      rw [show k + 1 - (p : ℤ) = 1 + (-(p : ℤ) + k) by omega, pow2_add, pow2_add]
      norm_num [pow2]; ring
    rw [hpow] at hlo
    exact hlo.trans (mul_le_mul_of_nonneg_left hhi (by positivity))

/-- `ulp`-grid contract holds for `df_add` under deterministic faithful rounding `IsFaithful`
whenever `p ≥ 7` and both inputs satisfy the closed faithful normalization invariant
`IsFaithfulNormalized p`. -/
theorem df_add_ulp_contract_faithful {p : ℕ} {fl : ℝ → ℝ} (hp : 7 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ × ℝ} (ha : IsFaithfulNormalized p a) (hb : IsFaithfulNormalized p b) :
    DfUlpContract p fl a b := by
  obtain ⟨ha1, ha2, ha_norm⟩ := ha
  obtain ⟨hb1, hb2, hb_norm⟩ := hb
  have hp1 : 1 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  set u := pow2 (-(p : ℤ))
  have hu_pos : 0 < u := pow2_pos _
  have hu_le : u ≤ 1 / 128 :=
    (pow2_mono (by omega : -(p : ℤ) ≤ -7)).trans_eq (by norm_num [pow2])
  have hu2 : (2 : ℝ) ^ (-2 * (p : ℤ)) = u * u := by
    rw [show -2 * (p : ℤ) = -(p : ℤ) + -(p : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  set s_hi := (twoSum fl a.1 b.1).1
  set s_lo := (twoSum fl a.1 b.1).2
  set t_hi := (twoSum fl a.2 b.2).1
  set t_lo := (twoSum fl a.2 b.2).2
  set c := dfAddC fl a b
  set v_hi := (dfAddV fl a b).1
  set v_lo := (dfAddV fl a b).2
  have hs_hi_mem : s_hi ∈ Fmt p := hf.mem _
  have ht_hi_mem : t_hi ∈ Fmt p := hf.mem _
  have ht_lo_mem : t_lo ∈ Fmt p := hf.mem _
  have hc_mem : c ∈ Fmt p := hf.mem _
  have hv_hi_mem : v_hi ∈ Fmt p := hf.mem _
  set M := max |a.1| |b.1|
  by_cases hM0 : M = 0
  · have ha1z : a.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq hM0) (abs_nonneg _))
    have hb1z : b.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq hM0) (abs_nonneg _))
    have ha2z : a.2 = 0 := abs_eq_zero.mp (le_antisymm (by rw [ha1z, abs_zero, mul_zero] at ha_norm; exact ha_norm) (abs_nonneg _))
    have hb2z : b.2 = 0 := abs_eq_zero.mp (le_antisymm (by rw [hb1z, abs_zero, mul_zero] at hb_norm; exact hb_norm) (abs_nonneg _))
    have h0 := fl_fix hf (fmt_zero p)
    have hts0 : twoSum fl 0 0 = (0, 0) := by simp [twoSum, h0]
    have hq0 : quickTwoSum fl 0 0 = (0, 0) := by simp [quickTwoSum, h0]
    refine ⟨?_, ?_⟩
    · rw [ha1z, hb1z, hts0]
      exact ulpGrid_zero_right p _
    · have : dfAddV fl a b = (0, 0) := by
        unfold dfAddV dfAddC
        rw [ha1z, hb1z, ha2z, hb2z, hts0, zero_add, h0, hq0]
      rw [this]
      exact ulpGrid_zero_right p _
  · have hMpos : 0 < M := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hM0)
    obtain ⟨k, hkl, hku⟩ := exists_mem_Ico_zpow hMpos (by norm_num : (1 : ℝ) < 2)
    have hab2_lt : |a.2 + b.2| < pow2 (k + 3 - (p : ℤ)) := by
      have h1 : |a.2| < pow2 (k + 2 - (p : ℤ)) := by
        calc |a.2| ≤ 2 * u * |a.1| := ha_norm
          _ ≤ 2 * u * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ < 2 * u * pow2 (k + 1) := mul_lt_mul_of_pos_left hku (by positivity)
          _ = pow2 (k + 2 - (p : ℤ)) := by
              rw [show (2 : ℝ) * u * pow2 (k + 1) = pow2 1 * pow2 (-(p : ℤ)) * pow2 (k + 1) by
                dsimp [u]; norm_num [pow2], ← pow2_add, ← pow2_add]
              congr 1; omega
      have h2 : |b.2| < pow2 (k + 2 - (p : ℤ)) := by
        calc |b.2| ≤ 2 * u * |b.1| := hb_norm
          _ ≤ 2 * u * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ < 2 * u * pow2 (k + 1) := mul_lt_mul_of_pos_left hku (by positivity)
          _ = pow2 (k + 2 - (p : ℤ)) := by
              rw [show (2 : ℝ) * u * pow2 (k + 1) = pow2 1 * pow2 (-(p : ℤ)) * pow2 (k + 1) by
                dsimp [u]; norm_num [pow2], ← pow2_add, ← pow2_add]
              congr 1; omega
      have h2p : pow2 (k + 3 - (p : ℤ)) = 2 * pow2 (k + 2 - (p : ℤ)) := by
        rw [show k + 3 - (p : ℤ) = 1 + (k + 2 - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
      linarith [abs_add_le a.2 b.2]
    have ht_hi_le : |t_hi| ≤ pow2 (k + 3 - (p : ℤ)) := by
      change |fl (a.2 + b.2)| ≤ pow2 (k + 3 - (p : ℤ))
      exact fl_abs_le hf (fmt_pow2 hp1 _) hab2_lt.le
    rcases le_or_gt (M / 2) |a.1 + b.1| with hnocancel | hcancel
    · -- No heavy cancellation: classical `|c| ≤ |s_hi|` and `|w| ≤ |v_hi|` hold!
      have hs_hi_ge : pow2 (k - 1) ≤ |s_hi| := by
        change pow2 (k - 1) ≤ |fl (a.1 + b.1)|
        apply fl_abs_ge hf (fmt_pow2 hp1 (k - 1))
        have : pow2 (k - 1) = pow2 k / 2 := by rw [pow2_sub]; norm_num [pow2]
        linarith
      have hM_le_s : M ≤ 4 * |s_hi| := by
        have : pow2 (k + 1) = 4 * pow2 (k - 1) := by
          rw [show k + 1 = 2 + (k - 1) by omega, pow2_add]; norm_num [pow2]
        linarith
      have hS_le_s : |a.1| + |b.1| ≤ 8 * |s_hi| := by
        have h1 := le_max_left |a.1| |b.1|
        have h2 := le_max_right |a.1| |b.1|
        linarith
      have hs_lo_le : |s_lo| ≤ (16 * u + 16 * (u * u)) * |s_hi| := by
        have hes := twoSum_faithful_err_abs_sum hp3 hf ha1 hb1
        rw [hu2] at hes
        have hfl : |fl (a.1 + b.1) - (a.1 + b.1)| ≤ 2 * u * |a.1 + b.1| :=
          fl_err_le_two_u hp1 hf (a.1 + b.1)
        have htri : |s_lo| ≤ |s_hi + s_lo - (a.1 + b.1)| + |fl (a.1 + b.1) - (a.1 + b.1)| := by
          have := abs_add_le (s_hi + s_lo - (a.1 + b.1)) (-(fl (a.1 + b.1) - (a.1 + b.1)))
          rw [abs_neg] at this
          simpa only [show s_hi + s_lo - (a.1 + b.1) + -(fl (a.1 + b.1) - (a.1 + b.1)) = s_lo by
            dsimp [s_hi, twoSum]; ring] using this
        have hab1 := abs_add_le a.1 b.1
        nlinarith only [htri, hes, hfl, hab1, hS_le_s, hu_pos, abs_nonneg s_hi]
      have ht_hi_s : |t_hi| ≤ 16 * u * |s_hi| := by
        have hpow : pow2 (k + 3 - (p : ℤ)) = 16 * u * pow2 (k - 1) := by
          dsimp [u]
          rw [show k + 3 - (p : ℤ) = 4 + (-(p : ℤ) + (k - 1)) by omega, pow2_add, pow2_add]
          norm_num [pow2]; ring
        rw [hpow] at ht_hi_le
        exact ht_hi_le.trans (mul_le_mul_of_nonneg_left hs_hi_ge (by positivity))
      have hc_le_half : |c| ≤ |s_hi| / 2 := by
        change |fl (s_lo + t_hi)| ≤ |s_hi| / 2
        apply fl_abs_le hf (fmt_half (fmt_abs hs_hi_mem))
        have hcoef : 32 * u + 16 * (u * u) ≤ 1 / 2 := by nlinarith only [hu_pos, hu_le]
        calc |s_lo + t_hi| ≤ |s_lo| + |t_hi| := abs_add_le s_lo t_hi
          _ ≤ (32 * u + 16 * (u * u)) * |s_hi| := by linarith only [hs_lo_le, ht_hi_s]
          _ ≤ (1 / 2 : ℝ) * |s_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ = |s_hi| / 2 := by ring
      have hcall1 : ulpGrid p c s_hi :=
        ulpGrid_of_abs_ge hs_hi_mem (by linarith only [hc_le_half, abs_nonneg s_hi])
      refine ⟨hcall1, ?_⟩
      have hv_eq := quickTwoSum_eq_faithful_of_ulpGrid hp1 hf hs_hi_mem hc_mem hcall1
      have hv_hi_eq : v_hi = fl (s_hi + c) := congrArg Prod.fst hv_eq
      have hv_lo_eq : v_lo = fl (s_hi + c - fl (s_hi + c)) := congrArg Prod.snd hv_eq
      have hv_hi_ge : |s_hi| / 2 ≤ |v_hi| := by
        rw [hv_hi_eq]
        apply fl_abs_ge hf (fmt_half (fmt_abs hs_hi_mem))
        have htri : |s_hi| - |c| ≤ |s_hi + c| := by
          have := abs_sub_abs_le_abs_sub s_hi (-c)
          simpa only [abs_neg, sub_neg_eq_add] using this
        linarith only [htri, hc_le_half]
      have hv_lo_le : |v_lo| ≤ (6 * u + 12 * (u * u)) * |v_hi| := by
        rw [hv_lo_eq]
        have h1 := abs_fl_le hp1 hf (s_hi + c - fl (s_hi + c))
        have h2 := fl_err_le_two_u hp1 hf (s_hi + c)
        rw [abs_sub_comm] at h2
        have hsc : |s_hi + c| ≤ 3 * |v_hi| := by
          have := abs_add_le s_hi c
          linarith only [this, hc_le_half, hv_hi_ge]
        have h3 : (1 + 2 * u) * (2 * u * (3 * |v_hi|)) = (6 * u + 12 * (u * u)) * |v_hi| := by ring
        calc |fl (s_hi + c - fl (s_hi + c))|
            ≤ (1 + 2 * u) * |s_hi + c - fl (s_hi + c)| := h1
          _ ≤ (1 + 2 * u) * (2 * u * |s_hi + c|) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 + 2 * u) * (2 * u * (3 * |v_hi|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc (by positivity)) (by positivity)
          _ = (6 * u + 12 * (u * u)) * |v_hi| := h3
      have ht_lo_le : |t_lo| ≤ 128 * (u * u) * |v_hi| := by
        have het := twoSum_faithful_err_abs_sum hp3 hf ha2 hb2
        rw [hu2] at het
        have hfl : |fl (a.2 + b.2) - (a.2 + b.2)| ≤ 2 * u * |a.2 + b.2| :=
          fl_err_le_two_u hp1 hf (a.2 + b.2)
        have htri : |t_lo| ≤ |t_hi + t_lo - (a.2 + b.2)| + |fl (a.2 + b.2) - (a.2 + b.2)| := by
          have := abs_add_le (t_hi + t_lo - (a.2 + b.2)) (-(fl (a.2 + b.2) - (a.2 + b.2)))
          rw [abs_neg] at this
          simpa only [show t_hi + t_lo - (a.2 + b.2) + -(fl (a.2 + b.2) - (a.2 + b.2)) = t_lo by
            dsimp [t_hi, twoSum]; ring] using this
        have hab2_sum : |a.2| + |b.2| ≤ 32 * u * |v_hi| := by
          have hsum : |a.2| + |b.2| ≤ 2 * u * (|a.1| + |b.1|) := by linarith only [ha_norm, hb_norm]
          nlinarith only [hsum, hS_le_s, hv_hi_ge, hu_pos]
        have hab2 := abs_add_le a.2 b.2
        have hu2_le : u * u ≤ u := by nlinarith only [hu_pos, hu_le]
        have hcoef : (2 * u + 2 * (u * u)) * (32 * u) ≤ 128 * (u * u) := by
          nlinarith only [hu_pos, hu_le, hu2_le]
        have h1 : |t_lo| ≤ (2 * u + 2 * (u * u)) * (|a.2| + |b.2|) := by
          nlinarith only [htri, het, hfl, hab2, hu_pos]
        calc |t_lo| ≤ (2 * u + 2 * (u * u)) * (|a.2| + |b.2|) := h1
          _ ≤ (2 * u + 2 * (u * u)) * (32 * u * |v_hi|) :=
              mul_le_mul_of_nonneg_left hab2_sum (by positivity)
          _ = (2 * u + 2 * (u * u)) * (32 * u) * |v_hi| := by ring
          _ ≤ 128 * (u * u) * |v_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      apply ulpGrid_of_abs_ge hv_hi_mem
      change |fl (v_lo + t_lo)| ≤ |v_hi|
      apply fl_abs_le hf (fmt_abs hv_hi_mem)
      have hcoef : 6 * u + 140 * (u * u) ≤ 1 := by nlinarith only [hu_pos, hu_le]
      calc |v_lo + t_lo| ≤ |v_lo| + |t_lo| := abs_add_le v_lo t_lo
        _ ≤ (6 * u + 140 * (u * u)) * |v_hi| := by linarith only [hv_lo_le, ht_lo_le]
        _ ≤ 1 * |v_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |v_hi| := one_mul _
    · -- Heavy cancellation: Sterbenz makes `twoSum fl a.1 b.1 = (a.1 + b.1, 0)` exact!
      obtain ⟨hsum_fmt, ha1_ge, hb1_ge⟩ := sterbenz_of_cancel ha1 hb1 hcancel
      have h0 := fl_fix hf (fmt_zero p)
      have hs_eq : twoSum fl a.1 b.1 = (a.1 + b.1, 0) := by
        unfold twoSum
        rw [fl_fix hf hsum_fmt, show a.1 + b.1 - a.1 = b.1 by ring, fl_fix hf hb1,
          show a.1 + b.1 - b.1 = a.1 by ring, fl_fix hf ha1, sub_self, h0, zero_add, sub_self, h0, h0]
      have hs_hi_eq : s_hi = a.1 + b.1 := congrArg Prod.fst hs_eq
      have hs_lo_eq : s_lo = 0 := congrArg Prod.snd hs_eq
      have hc_eq : c = t_hi := by
        change fl (s_lo + t_hi) = t_hi
        rw [hs_lo_eq, zero_add, fl_fix hf ht_hi_mem]
      have ha1_grid : OnGrid (k - (p : ℤ)) a.1 := by
        apply grid_of_fmt_of_large ha1
        rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega, pow2_sub]
        norm_num [pow2]; linarith
      have hb1_grid : OnGrid (k - (p : ℤ)) b.1 := by
        apply grid_of_fmt_of_large hb1
        rw [show (p : ℤ) + (k - (p : ℤ)) - 1 = k - 1 by omega, pow2_sub]
        norm_num [pow2]; linarith
      have hs_grid : OnGrid (k - (p : ℤ)) s_hi := by
        rw [hs_hi_eq]; exact grid_add ha1_grid hb1_grid
      have hcall1 : ulpGrid p c s_hi := by
        rw [hc_eq]
        by_cases ht0 : t_hi = 0
        · exact Or.inl ht0
        · right
          obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr ht0) (by norm_num : (1 : ℝ) < 2)
          have hjk : j ≤ k + 3 - (p : ℤ) := by
            by_contra! hgt
            have : pow2 (k + 3 - (p : ℤ)) < pow2 j := pow2_strictMono (by omega)
            linarith
          refine ⟨j + 1 - (p : ℤ), ?_, ?_, ?_⟩
          · simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega] using hjl
          · simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) = j + 1 by omega] using hju
          · exact grid_mono (by omega : j + 1 - (p : ℤ) ≤ k - (p : ℤ)) hs_grid
      refine ⟨hcall1, ?_⟩
      have hv_eq := quickTwoSum_eq_faithful_of_ulpGrid hp1 hf hs_hi_mem hc_mem hcall1
      have hv_hi_eq : v_hi = fl (s_hi + t_hi) := by
        have h : v_hi = fl (s_hi + c) := congrArg Prod.fst hv_eq
        rw [h, hc_eq]
      have hv_lo_eq : v_lo = fl (s_hi + t_hi - v_hi) := by
        have h : v_lo = fl (s_hi + c - fl (s_hi + c)) := congrArg Prod.snd hv_eq
        rw [h, hc_eq, hv_hi_eq]
      by_cases hv0 : v_hi = 0
      · change ulpGrid p (dfAddW fl a b) v_hi
        rw [hv0]; exact ulpGrid_zero_right p _
      · by_cases ht0 : t_hi = 0
        · have hab2_0 : a.2 + b.2 = 0 := (fl_eq_zero_iff hp1 hf).mp ht0
          have ht_lo_0 : t_lo = 0 := by
            have het := twoSum_faithful_err hp3 hf ha2 hb2
            rw [hab2_0, abs_zero, mul_zero, abs_nonpos_iff] at het
            have hsum : t_hi + t_lo - 0 = 0 := het
            linarith only [hsum, ht0]
          have hv_lo_0 : v_lo = 0 := by
            rw [hv_lo_eq, hv_hi_eq, ht0, add_zero, fl_fix hf hs_hi_mem, sub_self, h0]
          have hw0 : dfAddW fl a b = 0 := by
            change fl (v_lo + t_lo) = 0
            rw [hv_lo_0, ht_lo_0, add_zero, h0]
          rw [hw0]; exact Or.inl rfl
        · obtain ⟨j, hjl, hju⟩ := exists_mem_Ico_zpow (abs_pos.mpr ht0) (by norm_num : (1 : ℝ) < 2)
          have hjk : j ≤ k + 3 - (p : ℤ) := by
            by_contra! hgt
            have : pow2 (k + 3 - (p : ℤ)) < pow2 j := pow2_strictMono (by omega)
            linarith
          have ht_grid : OnGrid (j + 1 - (p : ℤ)) t_hi := by
            apply grid_of_fmt_of_large ht_hi_mem
            simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) - 1 = j by omega] using hjl
          have hst_grid : OnGrid (j + 1 - (p : ℤ)) (s_hi + t_hi) :=
            grid_add (grid_mono (by omega : j + 1 - (p : ℤ) ≤ k - (p : ℤ)) hs_grid) ht_grid
          have hv_grid : OnGrid (j + 1 - (p : ℤ)) v_hi := by
            rw [hv_hi_eq]; exact fl_grid hp1 hf hst_grid
          have hab2_lt_j1 : |a.2 + b.2| < pow2 (j + 1) := by
            by_contra! hge
            have := fl_abs_ge hf (fmt_pow2 hp1 (j + 1)) hge
            change pow2 (j + 1) ≤ |t_hi| at this
            linarith
          have ht_lo_lt : |t_lo| < pow2 (j + 2 - (p : ℤ)) := by
            have hfl_t : |t_hi - (a.2 + b.2)| < pow2 (j + 1 - (p : ℤ)) :=
              fl_err_lt_of_abs_lt_pow2 hp1 hf hab2_lt_j1
            have het := twoSum_faithful_err hp3 hf ha2 hb2
            rw [hu2] at het
            have het_lt : |t_hi + t_lo - (a.2 + b.2)| < pow2 (j + 1 - (p : ℤ)) := by
              have hbound : 2 * (u * u) / (1 - u) ≤ 4 * (u * u) := by
                rw [div_le_iff₀ (by linarith only [hu_le] : 0 < 1 - u)]
                nlinarith only [hu_pos, hu_le]
              have h4u : 4 * (u * u) * pow2 (j + 1) < pow2 (j + 1 - (p : ℤ)) := by
                have : pow2 (j + 1 - (p : ℤ)) = u * pow2 (j + 1) := by
                  dsimp [u]; rw [← pow2_add]; congr 1; omega
                rw [this]
                have : 4 * (u * u) < u := by nlinarith only [hu_pos, hu_le]
                exact mul_lt_mul_of_pos_right this (pow2_pos _)
              have hle' : |t_hi + t_lo - (a.2 + b.2)| ≤ 4 * (u * u) * |a.2 + b.2| :=
                het.trans (mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
              calc |t_hi + t_lo - (a.2 + b.2)| ≤ 4 * (u * u) * |a.2 + b.2| := hle'
                _ < 4 * (u * u) * pow2 (j + 1) :=
                    mul_lt_mul_of_pos_left hab2_lt_j1 (by positivity)
                _ < pow2 (j + 1 - (p : ℤ)) := h4u
            have htri : |t_lo| ≤ |t_hi + t_lo - (a.2 + b.2)| + |t_hi - (a.2 + b.2)| := by
              have := abs_add_le (t_hi + t_lo - (a.2 + b.2)) (-(t_hi - (a.2 + b.2)))
              rw [abs_neg] at this
              simpa only [show t_hi + t_lo - (a.2 + b.2) + -(t_hi - (a.2 + b.2)) = t_lo by ring]
                using this
            have h2 : pow2 (j + 2 - (p : ℤ)) = 2 * pow2 (j + 1 - (p : ℤ)) := by
              rw [show j + 2 - (p : ℤ) = 1 + (j + 1 - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
            linarith only [htri, het_lt, hfl_t, h2]
          by_cases hsmall : |s_hi + t_hi| < pow2 (j + 1)
          · have hst_fmt : s_hi + t_hi ∈ Fmt p := by
              apply fmt_of_grid_lt_pow2 hst_grid
              simpa only [show (p : ℤ) + (j + 1 - (p : ℤ)) = j + 1 by omega] using hsmall
            have hv_hi_st : v_hi = s_hi + t_hi := by rw [hv_hi_eq, fl_fix hf hst_fmt]
            have hv_lo_0 : v_lo = 0 := by rw [hv_lo_eq, hv_hi_st, sub_self, h0]
            have hw_eq : dfAddW fl a b = t_lo := by
              change fl (v_lo + t_lo) = t_lo
              rw [hv_lo_0, zero_add, fl_fix hf ht_lo_mem]
            rw [hw_eq]
            by_cases htlo0 : t_lo = 0
            · exact Or.inl htlo0
            · right
              obtain ⟨m, hml, hmu⟩ := exists_mem_Ico_zpow (abs_pos.mpr htlo0) (by norm_num : (1 : ℝ) < 2)
              have hmj : m ≤ j + 1 - (p : ℤ) := by
                by_contra! hgt
                have : pow2 (j + 2 - (p : ℤ)) ≤ pow2 m := pow2_mono (by omega)
                linarith
              refine ⟨m + 1 - (p : ℤ), ?_, ?_, ?_⟩
              · simpa only [show (p : ℤ) + (m + 1 - (p : ℤ)) - 1 = m by omega] using hml
              · simpa only [show (p : ℤ) + (m + 1 - (p : ℤ)) = m + 1 by omega] using hmu
              · exact grid_mono (by omega : m + 1 - (p : ℤ) ≤ j + 1 - (p : ℤ)) hv_grid
          · push Not at hsmall
            have hv_ge : pow2 (j + 1) ≤ |v_hi| := by
              rw [hv_hi_eq]; exact fl_abs_ge hf (fmt_pow2 hp1 (j + 1)) hsmall
            have ht_lo_v : |t_lo| ≤ 2 * u * |v_hi| := by
              have hpow : pow2 (j + 2 - (p : ℤ)) = 2 * u * pow2 (j + 1) := by
                dsimp [u]
                rw [show j + 2 - (p : ℤ) = 1 + (-(p : ℤ) + (j + 1)) by omega, pow2_add, pow2_add]
                norm_num [pow2]; ring
              rw [hpow] at ht_lo_lt
              exact ht_lo_lt.le.trans (mul_le_mul_of_nonneg_left hv_ge (by positivity))
            have hst_le_v : |s_hi + t_hi| ≤ 2 * |v_hi| := by
              have herr : |fl (s_hi + t_hi) - (s_hi + t_hi)| ≤ 2 * u * |s_hi + t_hi| :=
                fl_err_le_two_u hp1 hf (s_hi + t_hi)
              have htri : |s_hi + t_hi| - |fl (s_hi + t_hi) - (s_hi + t_hi)| ≤ |v_hi| := by
                rw [hv_hi_eq]
                have := abs_sub_abs_le_abs_sub (s_hi + t_hi) (-(fl (s_hi + t_hi) - (s_hi + t_hi)))
                rw [abs_neg, sub_neg_eq_add, add_sub_cancel] at this
                exact this
              have h2u : 2 * u ≤ 1 / 2 := by linarith only [hu_le]
              nlinarith only [herr, htri, h2u, abs_nonneg (s_hi + t_hi)]
            have hv_lo_v : |v_lo| ≤ 5 * u * |v_hi| := by
              rw [hv_lo_eq]
              have h1 : |fl (s_hi + t_hi - v_hi)| ≤
                  (1 + 2 * u) * |s_hi + t_hi - v_hi| :=
                abs_fl_le hp1 hf (s_hi + t_hi - v_hi)
              have h2 : |s_hi + t_hi - v_hi| ≤ 2 * u * |s_hi + t_hi| := by
                rw [hv_hi_eq, abs_sub_comm]; exact fl_err_le_two_u hp1 hf (s_hi + t_hi)
              have hcoef : (1 + 2 * u) * (4 * u) ≤ 5 * u := by nlinarith only [hu_pos, hu_le]
              calc |fl (s_hi + t_hi - v_hi)|
                  ≤ (1 + 2 * u) * |s_hi + t_hi - v_hi| := h1
                _ ≤ (1 + 2 * u) * (2 * u * |s_hi + t_hi|) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
                _ ≤ (1 + 2 * u) * (2 * u * (2 * |v_hi|)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst_le_v (by positivity))
                      (by positivity)
                _ = (1 + 2 * u) * (4 * u) * |v_hi| := by ring
                _ ≤ 5 * u * |v_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
            apply ulpGrid_of_abs_ge hv_hi_mem
            change |fl (v_lo + t_lo)| ≤ |v_hi|
            apply fl_abs_le hf (fmt_abs hv_hi_mem)
            have hcoef : 7 * u ≤ 1 := by linarith only [hu_le]
            calc |v_lo + t_lo| ≤ |v_lo| + |t_lo| := abs_add_le v_lo t_lo
              _ ≤ 7 * u * |v_hi| := by linarith only [hv_lo_v, ht_lo_v]
              _ ≤ 1 * |v_hi| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
              _ = |v_hi| := one_mul _

/-- **Faithful normalization closure for `df_add` (`p ≥ 7`):**
the output `dfAdd fl a b` of faithfully normalized inputs is again faithfully normalized
(`IsFaithfulNormalized p (dfAdd fl a b)`), so the preconditions of `df_add_faithful_err`
compose inductively across arbitrary `df_add` chains. -/
theorem df_add_faithfulNormalized {p : ℕ} {fl : ℝ → ℝ} (hp : 7 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ × ℝ} (ha : IsFaithfulNormalized p a) (hb : IsFaithfulNormalized p b) :
    IsFaithfulNormalized p (dfAdd fl a b) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, hW⟩ := df_add_ulp_contract_faithful hp hf ha hb
  exact quickTwoSum_faithfulNormalized hp1 hf (hf.mem _) (hf.mem _) hW

/-- **Explicit faithful-rounding error bound for `df_add` (`p ≥ 10`):**
under any deterministic faithful rounding `IsFaithful p fl` (assuming no reassociation or
FMA fusion), for inputs satisfying the closed faithful normalization invariant
`IsFaithfulNormalized p`,
`|val (dfAdd fl a b) - (val a + val b)| ≤ 15 · u² · (|val a| + |val b|)`.
Note that the bound is relative to `|val a| + |val b|` (not `|val a + val b|`), so it does
not guarantee small relative error under near-total cancellation (such as `df_sub(h0, h1)`). -/
theorem df_add_faithful_err {p : ℕ} {fl : ℝ → ℝ} (hp : 10 ≤ p) (hf : IsFaithful p fl)
    {a b : ℝ × ℝ} (ha : IsFaithfulNormalized p a) (hb : IsFaithfulNormalized p b) :
    |val (dfAdd fl a b) - (val a + val b)| ≤
      15 * (2 : ℝ) ^ (-2 * (p : ℤ)) * (|val a| + |val b|) := by
  obtain ⟨ha1, ha2, ha_norm⟩ := ha
  obtain ⟨hb1, hb2, hb_norm⟩ := hb
  have hp1 : 1 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  have hp7 : 7 ≤ p := by omega
  set u := pow2 (-(p : ℤ))
  have hu_pos : 0 < u := pow2_pos _
  have hu_le : u ≤ 1 / 1024 :=
    (pow2_mono (by omega : -(p : ℤ) ≤ -10)).trans_eq (by norm_num [pow2])
  have hu2 : (2 : ℝ) ^ (-2 * (p : ℤ)) = u * u := by
    rw [show -2 * (p : ℤ) = -(p : ℤ) + -(p : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  set S := |a.1| + |b.1|
  by_cases hS0 : S = 0
  · have ha1z : a.1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg b.1]) (abs_nonneg _))
    have hb1z : b.1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg a.1]) (abs_nonneg _))
    have ha2z : a.2 = 0 := abs_eq_zero.mp (le_antisymm (by rw [ha1z, abs_zero, mul_zero] at ha_norm; exact ha_norm) (abs_nonneg _))
    have hb2z : b.2 = 0 := abs_eq_zero.mp (le_antisymm (by rw [hb1z, abs_zero, mul_zero] at hb_norm; exact hb_norm) (abs_nonneg _))
    have h0 := fl_fix hf (fmt_zero p)
    have hts0 : twoSum fl 0 0 = (0, 0) := by simp [twoSum, h0]
    have hq0 : quickTwoSum fl 0 0 = (0, 0) := by simp [quickTwoSum, h0]
    have hdf0 : dfAdd fl a b = (0, 0) := by
      unfold dfAdd dfAddW dfAddV dfAddC
      rw [ha1z, hb1z, ha2z, hb2z, hts0, zero_add, h0, hq0, zero_add, h0, hq0]
    rw [hdf0]
    simp [val, ha1z, hb1z, ha2z, hb2z]
  · have hSpos : 0 < S := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hS0)
    have hS_val : (1 - 2 * u) * S ≤ |val a| + |val b| := by
      have h1 : |a.1| - |a.2| ≤ |a.1 + a.2| := by
        have := abs_sub_abs_le_abs_sub a.1 (-a.2)
        simpa only [abs_neg, sub_neg_eq_add] using this
      have h2 : |b.1| - |b.2| ≤ |b.1 + b.2| := by
        have := abs_sub_abs_le_abs_sub b.1 (-b.2)
        simpa only [abs_neg, sub_neg_eq_add] using this
      unfold val; nlinarith only [h1, h2, ha_norm, hb_norm]
    obtain ⟨hC, hW⟩ := df_add_ulp_contract_faithful hp7 hf ⟨ha1, ha2, ha_norm⟩ ⟨hb1, hb2, hb_norm⟩
    set s_hi := (twoSum fl a.1 b.1).1
    set s_lo := (twoSum fl a.1 b.1).2
    set t_hi := (twoSum fl a.2 b.2).1
    set t_lo := (twoSum fl a.2 b.2).2
    set c := dfAddC fl a b
    set v_hi := (dfAddV fl a b).1
    set v_lo := (dfAddV fl a b).2
    set w := dfAddW fl a b
    set r_hi := (dfAdd fl a b).1
    set r_lo := (dfAdd fl a b).2
    have hs_hi_mem : s_hi ∈ Fmt p := hf.mem _
    have hc_mem : c ∈ Fmt p := hf.mem _
    have hv_hi_mem : v_hi ∈ Fmt p := hf.mem _
    have hw_mem : w ∈ Fmt p := hf.mem _
    -- Exact 6-term error telescoping identity
    let es := s_hi + s_lo - (a.1 + b.1)
    let et := t_hi + t_lo - (a.2 + b.2)
    let ec := c - (s_lo + t_hi)
    let ev := v_hi + v_lo - (s_hi + c)
    let ew := w - (v_lo + t_lo)
    let er := r_hi + r_lo - (v_hi + w)
    have htele : val (dfAdd fl a b) - (val a + val b) = es + et + ec + ev + ew + er := by
      unfold val; dsimp [es, et, ec, ev, ew, er, r_hi, r_lo]; ring
    have hv_eq := quickTwoSum_eq_faithful_of_ulpGrid hp1 hf hs_hi_mem hc_mem hC
    have hv_hi_eq : v_hi = fl (s_hi + c) := congrArg Prod.fst hv_eq
    have hv_lo_eq : v_lo = fl (s_hi + c - fl (s_hi + c)) := congrArg Prod.snd hv_eq
    have hr_eq := quickTwoSum_eq_faithful_of_ulpGrid hp1 hf hv_hi_mem hw_mem hW
    have hr_hi_eq : r_hi = fl (v_hi + w) := congrArg Prod.fst hr_eq
    have hr_lo_eq : r_lo = fl (v_hi + w - fl (v_hi + w)) := congrArg Prod.snd hr_eq
    -- Binade `2^m ≤ S < 2^(m + 1)`
    obtain ⟨m, hml, hmu⟩ := exists_mem_Ico_zpow hSpos (by norm_num : (1 : ℝ) < 2)
    have hm_pos : 0 < pow2 m := pow2_pos m
    have hu2m_pos : 0 < u * u * pow2 m := by positivity
    -- Term 1 & `s_lo`: from `twoSum_faithful_pow2_bounds` on `|a.1| + |b.1| < 2^(m + 1)`
    have hs_bds := twoSum_faithful_pow2_bounds hp3 hf ha1 hb1 hmu
    have hs_lo_pow : |s_lo| ≤ 2 * u * pow2 m := by
      have hpow : pow2 (m + 1 - (p : ℤ)) = 2 * u * pow2 m := by
        dsimp [u]; rw [show m + 1 - (p : ℤ) = 1 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
        norm_num [pow2]; ring
      exact hs_bds.1.trans_eq hpow
    have hes_pow : |es| < 2 * (u * u) * pow2 m := by
      have hpow : pow2 (m + 1 - 2 * (p : ℤ)) = 2 * (u * u) * pow2 m := by
        dsimp [u]
        rw [show m + 1 - 2 * (p : ℤ) = 1 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
          pow2_add, pow2_add, pow2_add]
        norm_num [pow2]; ring
      exact hs_bds.2.trans_eq hpow
    -- Term 2 & `t_lo`: `|a.2| + |b.2| ≤ 2 u S < 4 u 2^m = 2^(m + 2 - p)`
    have hab2_sum : |a.2| + |b.2| ≤ 2 * u * S := by linarith only [ha_norm, hb_norm]
    have hab2_lt_m2 : |a.2| + |b.2| < pow2 (m + 2 - (p : ℤ)) := by
      have hpow : pow2 (m + 2 - (p : ℤ)) = 2 * u * pow2 (m + 1) := by
        dsimp [u]
        rw [show m + 2 - (p : ℤ) = 1 + (-(p : ℤ) + (m + 1)) by omega, pow2_add, pow2_add]
        norm_num [pow2]; ring
      rw [hpow]
      exact hab2_sum.trans_lt (mul_lt_mul_of_pos_left hmu (by positivity))
    have ht_bds := twoSum_faithful_pow2_bounds hp3 hf ha2 hb2 hab2_lt_m2
    have ht_lo_pow : |t_lo| ≤ 4 * (u * u) * pow2 m := by
      have hpow : pow2 (m + 2 - (p : ℤ) - (p : ℤ)) = 4 * (u * u) * pow2 m := by
        dsimp [u]
        rw [show m + 2 - (p : ℤ) - (p : ℤ) = 2 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
          pow2_add, pow2_add, pow2_add]
        norm_num [pow2]; ring
      exact ht_bds.1.trans_eq hpow
    have het_pow : |et| < 4 * (u * u * u) * pow2 m := by
      have hpow : pow2 (m + 2 - (p : ℤ) - 2 * (p : ℤ)) = 4 * (u * u * u) * pow2 m := by
        dsimp [u]
        rw [show m + 2 - (p : ℤ) - 2 * (p : ℤ) = 2 + (-(p : ℤ) + (-(p : ℤ) + (-(p : ℤ) + m))) by omega,
          pow2_add, pow2_add, pow2_add, pow2_add]
        norm_num [pow2]; ring
      exact ht_bds.2.trans_eq hpow
    -- Magnitude bounds for `t_hi`, `s_lo + t_hi`, `c`, `s_hi`
    have ht_hi_le_S : |t_hi| ≤ (1 + 2 * u) * (2 * u) * S := by
      have h1 : |fl (a.2 + b.2)| ≤ (1 + 2 * u) * |a.2 + b.2| := abs_fl_le hp1 hf (a.2 + b.2)
      have h2 : |a.2 + b.2| ≤ 2 * u * S := (abs_add_le a.2 b.2).trans hab2_sum
      change |fl (a.2 + b.2)| ≤ _
      calc |fl (a.2 + b.2)| ≤ (1 + 2 * u) * |a.2 + b.2| := h1
        _ ≤ (1 + 2 * u) * (2 * u * S) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 + 2 * u) * (2 * u) * S := by ring
    have ht_hi_lt_m : |t_hi| < (1 + 2 * u) * (4 * u) * pow2 m := by
      have h2m : pow2 (m + 1) = 2 * pow2 m := by
        rw [show m + 1 = 1 + m by omega, pow2_add]; norm_num [pow2]
      calc |t_hi| ≤ (1 + 2 * u) * (2 * u) * S := ht_hi_le_S
        _ < (1 + 2 * u) * (2 * u) * (2 * pow2 m) :=
            mul_lt_mul_of_pos_left (h2m ▸ hmu) (by positivity)
        _ = (1 + 2 * u) * (4 * u) * pow2 m := by ring
    have hst_lt_8 : |s_lo + t_hi| < pow2 (m + 3 - (p : ℤ)) := by
      have hpow : pow2 (m + 3 - (p : ℤ)) = 8 * u * pow2 m := by
        dsimp [u]; rw [show m + 3 - (p : ℤ) = 3 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
        norm_num [pow2]; ring
      rw [hpow]
      have htri := abs_add_le s_lo t_hi
      have hcoef : 2 + (1 + 2 * u) * 4 ≤ 8 := by linarith only [hu_le]
      have hup : 0 < u * pow2 m := mul_pos hu_pos hm_pos
      nlinarith only [htri, hs_lo_pow, ht_hi_lt_m, hcoef, hup]
    have hec_8 : |ec| < 8 * (u * u) * pow2 m := by
      have h := fl_err_lt_of_abs_lt_pow2 hp1 hf hst_lt_8
      have hpow : pow2 (m + 3 - (p : ℤ) - (p : ℤ)) = 8 * (u * u) * pow2 m := by
        dsimp [u]
        rw [show m + 3 - (p : ℤ) - (p : ℤ) = 3 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
          pow2_add, pow2_add, pow2_add]
        norm_num [pow2]; ring
      exact h.trans_eq hpow
    have hc_le_8 : |c| ≤ 8 * u * pow2 m := by
      have hpow : pow2 (m + 3 - (p : ℤ)) = 8 * u * pow2 m := by
        dsimp [u]; rw [show m + 3 - (p : ℤ) = 3 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
        norm_num [pow2]; ring
      change |fl (s_lo + t_hi)| ≤ _
      exact (fl_abs_le hf (fmt_pow2 hp1 _) hst_lt_8.le).trans_eq hpow
    have hs_hi_le_S : |s_hi| ≤ (1 + 2 * u) * S := by
      have h : |fl (a.1 + b.1)| ≤ (1 + 2 * u) * |a.1 + b.1| := abs_fl_le hp1 hf (a.1 + b.1)
      change |fl (a.1 + b.1)| ≤ _
      exact h.trans (mul_le_mul_of_nonneg_left (abs_add_le a.1 b.1) (by positivity))
    -- Helper: if `|s_hi + c| < 2^M` and `|v_hi + w| < 2^M`, bound `ev, ew, er` in terms of `2^M`
    have hstep_bds : ∀ {M : ℤ}, m + 1 ≤ M → |s_hi + c| < pow2 M → |v_hi + w| < pow2 M →
        |ev| < pow2 (M - 2 * (p : ℤ))
          ∧ |ew| < pow2 (M + 1 - 2 * (p : ℤ))
          ∧ |er| < pow2 (M - 2 * (p : ℤ)) := by
      intro M hMm hscM hvwM
      have hrem_v : |s_hi + c - fl (s_hi + c)| < pow2 (M - (p : ℤ)) := by
        rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf hscM
      have hev_M : |ev| < pow2 (M - 2 * (p : ℤ)) := by
        have h := fl_err_lt_of_abs_lt_pow2 hp1 hf hrem_v
        have h1 : ev = fl (s_hi + c - fl (s_hi + c)) - (s_hi + c - fl (s_hi + c)) := by
          dsimp [ev]; rw [hv_hi_eq, hv_lo_eq]; ring
        rw [h1]
        simpa only [show M - (p : ℤ) - (p : ℤ) = M - 2 * (p : ℤ) by omega] using h
      have hv_lo_M : |v_lo| ≤ pow2 (M - (p : ℤ)) := by
        rw [hv_lo_eq]; exact fl_abs_le hf (fmt_pow2 hp1 _) hrem_v.le
      have hvt_M : |v_lo + t_lo| < pow2 (M + 1 - (p : ℤ)) := by
        have ht_M : |t_lo| < pow2 (M - (p : ℤ)) := by
          have h1 : pow2 (m + 2 - (p : ℤ) - (p : ℤ)) < pow2 (M - (p : ℤ)) :=
            pow2_strictMono (by omega)
          exact ht_bds.1.trans_lt h1
        have h2 : pow2 (M + 1 - (p : ℤ)) = 2 * pow2 (M - (p : ℤ)) := by
          rw [show M + 1 - (p : ℤ) = 1 + (M - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
        linarith only [abs_add_le v_lo t_lo, hv_lo_M, ht_M, h2]
      have hew_M : |ew| < pow2 (M + 1 - 2 * (p : ℤ)) := by
        have h := fl_err_lt_of_abs_lt_pow2 hp1 hf hvt_M
        change |fl (v_lo + t_lo) - (v_lo + t_lo)| < _
        simpa only [show M + 1 - (p : ℤ) - (p : ℤ) = M + 1 - 2 * (p : ℤ) by omega] using h
      have hrem_r : |v_hi + w - fl (v_hi + w)| < pow2 (M - (p : ℤ)) := by
        rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf hvwM
      have her_M : |er| < pow2 (M - 2 * (p : ℤ)) := by
        have h := fl_err_lt_of_abs_lt_pow2 hp1 hf hrem_r
        have h1 : er = fl (v_hi + w - fl (v_hi + w)) - (v_hi + w - fl (v_hi + w)) := by
          dsimp [er]; rw [hr_hi_eq, hr_lo_eq]; ring
        rw [h1]
        simpa only [show M - (p : ℤ) - (p : ℤ) = M - 2 * (p : ℤ) by omega] using h
      exact ⟨hev_M, hew_M, her_M⟩
    -- Prove `|val (dfAdd fl a b) - (val a + val b)| ≤ (72 / 5 + 4 * u) * u² * S`
    have htotal_S : |val (dfAdd fl a b) - (val a + val b)| ≤
        (72 / 5 + 4 * u) * (u * u) * S := by
      rw [htele]
      have htri5 : |es + et + ec + ev + ew + er| ≤
          |es| + |et| + |ec| + |ev| + |ew| + |er| := by
        have h1 := abs_add_le (es + et + ec + ev + ew) er
        have h2 := abs_add_le (es + et + ec + ev) ew
        have h3 := abs_add_le (es + et + ec) ev
        have h4 := abs_add_le (es + et) ec
        have h5 := abs_add_le es et
        linarith only [h1, h2, h3, h4, h5]
      rcases lt_or_ge S ((15 / 8 : ℝ) * pow2 m) with hS_lt158 | hS_ge158
      · -- `S < (15 / 8) * 2^m`: both `|s_hi + c|` and `|v_hi + w|` stay `< 2^(m + 1)`
        have hsc_lt : |s_hi + c| < pow2 (m + 1) := by
          have h2m : pow2 (m + 1) = 2 * pow2 m := by
            rw [show m + 1 = 1 + m by omega, pow2_add]; norm_num [pow2]
          rw [h2m]
          have htri := abs_add_le s_hi c
          have hs_m : |s_hi| < (1 + 2 * u) * ((15 / 8 : ℝ) * pow2 m) :=
            hs_hi_le_S.trans_lt (mul_lt_mul_of_pos_left hS_lt158 (by positivity))
          have hcoef : (1 + 2 * u) * (15 / 8 : ℝ) + 8 * u ≤ 2 := by linarith only [hu_le]
          nlinarith only [htri, hs_m, hc_le_8, hcoef, hm_pos]
        have hvw_lt : |v_hi + w| < pow2 (m + 1) := by
          have h2m : pow2 (m + 1) = 2 * pow2 m := by
            rw [show m + 1 = 1 + m by omega, pow2_add]; norm_num [pow2]
          rw [h2m]
          have hv_m : |v_hi| < (1 + 2 * u) * ((1 + 2 * u) * (15 / 8 : ℝ) + 8 * u) * pow2 m := by
            rw [hv_hi_eq]
            have h1 : |fl (s_hi + c)| ≤ (1 + 2 * u) * |s_hi + c| := abs_fl_le hp1 hf (s_hi + c)
            have hs_m : |s_hi| < (1 + 2 * u) * ((15 / 8 : ℝ) * pow2 m) :=
              hs_hi_le_S.trans_lt (mul_lt_mul_of_pos_left hS_lt158 (by positivity))
            have hsc_m : |s_hi + c| < ((1 + 2 * u) * (15 / 8 : ℝ) + 8 * u) * pow2 m := by
              have htri := abs_add_le s_hi c; nlinarith only [htri, hs_m, hc_le_8]
            calc |fl (s_hi + c)| ≤ (1 + 2 * u) * |s_hi + c| := h1
              _ < (1 + 2 * u) * (((1 + 2 * u) * (15 / 8 : ℝ) + 8 * u) * pow2 m) :=
                  mul_lt_mul_of_pos_left hsc_m (by positivity)
              _ = (1 + 2 * u) * ((1 + 2 * u) * (15 / 8 : ℝ) + 8 * u) * pow2 m := by ring
          have hw_m : |w| ≤ 4 * u * pow2 m := by
            have hrem_v : |s_hi + c - fl (s_hi + c)| < pow2 (m + 1 - (p : ℤ)) := by
              rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf hsc_lt
            have hv_lo_m : |v_lo| ≤ pow2 (m + 1 - (p : ℤ)) := by
              rw [hv_lo_eq]; exact fl_abs_le hf (fmt_pow2 hp1 _) hrem_v.le
            have ht_m : |t_lo| < pow2 (m + 1 - (p : ℤ)) :=
              ht_bds.1.trans_lt (pow2_strictMono (by omega))
            have h2 : pow2 (m + 2 - (p : ℤ)) = 2 * pow2 (m + 1 - (p : ℤ)) := by
              rw [show m + 2 - (p : ℤ) = 1 + (m + 1 - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
            have hvt_le : |v_lo + t_lo| ≤ pow2 (m + 2 - (p : ℤ)) := by
              linarith only [abs_add_le v_lo t_lo, hv_lo_m, ht_m, h2]
            have hpow : pow2 (m + 2 - (p : ℤ)) = 4 * u * pow2 m := by
              dsimp [u]; rw [show m + 2 - (p : ℤ) = 2 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
              norm_num [pow2]; ring
            change |fl (v_lo + t_lo)| ≤ _
            exact (fl_abs_le hf (fmt_pow2 hp1 _) hvt_le).trans_eq hpow
          have hcoef : (1 + 2 * u) * ((1 + 2 * u) * (15 / 8 : ℝ) + 8 * u) + 4 * u ≤ 2 := by
            nlinarith only [hu_pos, hu_le]
          have htri := abs_add_le v_hi w
          nlinarith only [htri, hv_m, hw_m, hcoef, hm_pos]
        obtain ⟨hev_m, hew_m, her_m⟩ := hstep_bds le_rfl hsc_lt hvw_lt
        have hpow2 : pow2 (m + 1 - 2 * (p : ℤ)) = 2 * (u * u) * pow2 m := by
          dsimp [u]
          rw [show m + 1 - 2 * (p : ℤ) = 1 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
            pow2_add, pow2_add, pow2_add]
          norm_num [pow2]; ring
        have hpow4 : pow2 (m + 1 + 1 - 2 * (p : ℤ)) = 4 * (u * u) * pow2 m := by
          dsimp [u]
          rw [show m + 1 + 1 - 2 * (p : ℤ) = 2 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
            pow2_add, pow2_add, pow2_add]
          norm_num [pow2]; ring
        rw [hpow2] at hev_m her_m
        rw [hpow4] at hew_m
        rcases lt_or_ge S ((5 / 4 : ℝ) * pow2 m) with hS_lt54 | hS_ge54
        · -- Subcase `S < (5 / 4) * 2^m`: split on `|s_lo + t_hi| < 2^(m + 2 - p)` vs `≥`
          rcases lt_or_ge |s_lo + t_hi| (pow2 (m + 2 - (p : ℤ))) with hst_small | hst_big
          · -- Case 1: `|ec| < 4 u² 2^m` → total `< (14 + 4u) u² 2^m ≤ (72/5 + 4u) u² S`
            have hec_4 : |ec| < 4 * (u * u) * pow2 m := by
              have h := fl_err_lt_of_abs_lt_pow2 hp1 hf hst_small
              have hpow : pow2 (m + 2 - (p : ℤ) - (p : ℤ)) = 4 * (u * u) * pow2 m := by
                dsimp [u]
                rw [show m + 2 - (p : ℤ) - (p : ℤ) = 2 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
                  pow2_add, pow2_add, pow2_add]
                norm_num [pow2]; ring
              exact h.trans_eq hpow
            have hsum_m : |es + et + ec + ev + ew + er| ≤ (14 + 4 * u) * (u * u) * pow2 m := by
              nlinarith only [htri5, hes_pow, het_pow, hec_4, hev_m, hew_m, her_m]
            have hle_S : (14 + 4 * u) * (u * u) * pow2 m ≤ (72 / 5 + 4 * u) * (u * u) * S := by
              have h1 : (14 + 4 * u) * (u * u) * pow2 m ≤ (14 + 4 * u) * (u * u) * S :=
                mul_le_mul_of_nonneg_left hml (by positivity)
              have hu2S : 0 ≤ u * u * S := by positivity
              nlinarith only [h1, hu2S]
            exact hsum_m.trans hle_S
          · -- Case 2: `|s_lo + t_hi| ≥ 2^(m + 2 - p)` → `ev = 0` AND `|ew| < 2 u² 2^m`!
            have hab1_gt : pow2 m < |a.1 + b.1| := by
              by_contra! hle
              have hs_lo_1 : |s_lo| ≤ pow2 (m - (p : ℤ)) :=
                twoSum_lo_le_of_sum_le_pow2 hp3 hf ha1 hb1 hle
              have hs_lo_1' : |s_lo| ≤ u * pow2 m := by
                have : pow2 (m - (p : ℤ)) = u * pow2 m := by
                  dsimp [u]; rw [show m - (p : ℤ) = -(p : ℤ) + m by omega, pow2_add]
                rwa [this] at hs_lo_1
              have ht_hi_54 : |t_hi| < (1 + 2 * u) * (5 / 2 : ℝ) * u * pow2 m := by
                calc |t_hi| ≤ (1 + 2 * u) * (2 * u) * S := ht_hi_le_S
                  _ < (1 + 2 * u) * (2 * u) * ((5 / 4 : ℝ) * pow2 m) :=
                      mul_lt_mul_of_pos_left hS_lt54 (by positivity)
                  _ = (1 + 2 * u) * (5 / 2 : ℝ) * u * pow2 m := by ring
              have hpow4' : pow2 (m + 2 - (p : ℤ)) = 4 * u * pow2 m := by
                dsimp [u]; rw [show m + 2 - (p : ℤ) = 2 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
                norm_num [pow2]; ring
              rw [hpow4'] at hst_big
              have htri := abs_add_le s_lo t_hi
              have hcoef : 1 + (1 + 2 * u) * (5 / 2 : ℝ) < 4 := by linarith only [hu_le]
              have hup : 0 < u * pow2 m := mul_pos hu_pos hm_pos
              nlinarith only [htri, hs_lo_1', ht_hi_54, hst_big, hcoef, hup]
            have hs_hi_ge_m : pow2 m ≤ |s_hi| := fl_abs_ge hf (fmt_pow2 hp1 m) hab1_gt.le
            have hsc_ge_m1 : pow2 (m - 1) ≤ |s_hi + c| := by
              have htri : |s_hi| - |c| ≤ |s_hi + c| := by
                have := abs_sub_abs_le_abs_sub s_hi (-c)
                simpa only [abs_neg, sub_neg_eq_add] using this
              have hm1 : pow2 (m - 1) = pow2 m / 2 := by rw [pow2_sub]; norm_num [pow2]
              have h8u : 8 * u ≤ 1 / 2 := by linarith only [hu_le]
              nlinarith only [htri, hs_hi_ge_m, hc_le_8, hm1, h8u, hm_pos]
            have hv_hi_ge_m1 : pow2 (m - 1) ≤ |v_hi| := by
              rw [hv_hi_eq]; exact fl_abs_ge hf (fmt_pow2 hp1 (m - 1)) hsc_ge_m1
            have hc_ge_m2 : pow2 (m + 2 - (p : ℤ)) ≤ |c| :=
              fl_abs_ge hf (fmt_pow2 hp1 _) hst_big
            -- All three of `s_hi`, `v_hi`, `c` lie on `OnGrid (m + 2 - 2p)`!
            have hs_grid : OnGrid (m + 2 - 2 * (p : ℤ)) s_hi := by
              apply grid_mono (by omega : m + 2 - 2 * (p : ℤ) ≤ m - (p : ℤ))
              apply grid_of_fmt_of_large hs_hi_mem
              rw [show (p : ℤ) + (m - (p : ℤ)) - 1 = m - 1 by omega]
              exact (pow2_mono (by omega : m - 1 ≤ m)).trans hs_hi_ge_m
            have hv_grid : OnGrid (m + 2 - 2 * (p : ℤ)) v_hi := by
              apply grid_mono (by omega : m + 2 - 2 * (p : ℤ) ≤ m - (p : ℤ))
              apply grid_of_fmt_of_large hv_hi_mem
              simpa only [show (p : ℤ) + (m - (p : ℤ)) - 1 = m - 1 by omega] using hv_hi_ge_m1
            have hc_grid : OnGrid (m + 2 - 2 * (p : ℤ)) c := by
              apply grid_mono (by omega : m + 2 - 2 * (p : ℤ) ≤ m + 3 - 2 * (p : ℤ))
              apply grid_of_fmt_of_large hc_mem
              simpa only [show (p : ℤ) + (m + 3 - 2 * (p : ℤ)) - 1 = m + 2 - (p : ℤ) by omega] using hc_ge_m2
            have hrem_grid : OnGrid (m + 2 - 2 * (p : ℤ)) (s_hi + c - v_hi) :=
              grid_sub (grid_add hs_grid hc_grid) hv_grid
            have hrem_lt : |s_hi + c - v_hi| < pow2 (m + 1 - (p : ℤ)) := by
              rw [hv_hi_eq, abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf hsc_lt
            have hrem_fmt : s_hi + c - v_hi ∈ Fmt p := by
              apply fmt_of_grid_lt_pow2 hrem_grid
              have hle : pow2 (m + 1 - (p : ℤ)) ≤ pow2 ((p : ℤ) + (m + 2 - 2 * (p : ℤ))) :=
                pow2_mono (by omega)
              exact hrem_lt.trans_le hle
            have hv_lo_exact : v_lo = s_hi + c - v_hi := by
              rw [hv_lo_eq, ← hv_hi_eq, fl_fix hf hrem_fmt]
            have hev_0 : |ev| = 0 := by
              have : ev = 0 := by dsimp [ev]; rw [hv_lo_exact]; ring
              rw [this, abs_zero]
            -- Since `v_lo` is on `OnGrid (m + 2 - 2p)` and `|v_lo| < 2^(m + 1 - p)`,
            -- `|v_lo| ≤ 2^(m + 1 - p) - 2^(m + 2 - 2p)`, so `|v_lo + t_lo| ≤ 2^(m + 1 - p)`!
            have hv_lo_tight : |v_lo| ≤ pow2 (m + 1 - (p : ℤ)) - pow2 (m + 2 - 2 * (p : ℤ)) := by
              obtain ⟨n, hn⟩ := hrem_grid
              rw [hv_lo_exact, hn]
              have hd_pos : 0 < pow2 (m + 2 - 2 * (p : ℤ)) := pow2_pos _
              have h2p1 : pow2 (m + 1 - (p : ℤ)) =
                  ((2 ^ (p - 1) : ℤ) : ℝ) * pow2 (m + 2 - 2 * (p : ℤ)) := by
                rw [← pow2_nat, ← pow2_add]; congr 1; omega
              rw [hn, abs_mul, abs_of_pos hd_pos, h2p1] at hrem_lt
              have hn_lt : |n| < (2 : ℤ) ^ (p - 1) := by
                exact_mod_cast lt_of_mul_lt_mul_right hrem_lt hd_pos.le
              have hn_le : |(n : ℝ)| ≤ ((2 ^ (p - 1) : ℤ) : ℝ) - 1 := by
                have : |(n : ℝ)| ≤ ((2 ^ (p - 1) - 1 : ℤ) : ℝ) := by
                  exact_mod_cast (by omega : |n| ≤ (2 : ℤ) ^ (p - 1) - 1)
                simpa only [Int.cast_sub, Int.cast_one] using this
              rw [abs_mul, abs_of_pos hd_pos, h2p1]
              nlinarith only [hn_le, hd_pos]
            have hvt_le : |v_lo + t_lo| ≤ pow2 (m + 1 - (p : ℤ)) := by
              have ht_le' : |t_lo| ≤ pow2 (m + 2 - 2 * (p : ℤ)) := by
                simpa only [show m + 2 - (p : ℤ) - (p : ℤ) = m + 2 - 2 * (p : ℤ) by omega] using ht_bds.1
              linarith only [abs_add_le v_lo t_lo, hv_lo_tight, ht_le']
            have hew_2 : |ew| < 2 * (u * u) * pow2 m := by
              have h := fl_err_lt_of_abs_le_pow2 hp1 hf hvt_le
              change |fl (v_lo + t_lo) - (v_lo + t_lo)| < _
              have hpow : pow2 (m + 1 - (p : ℤ) - (p : ℤ)) = 2 * (u * u) * pow2 m := by
                dsimp [u]
                rw [show m + 1 - (p : ℤ) - (p : ℤ) = 1 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
                  pow2_add, pow2_add, pow2_add]
                norm_num [pow2]; ring
              exact h.trans_eq hpow
            have hsum_m : |es + et + ec + ev + ew + er| ≤ (14 + 4 * u) * (u * u) * pow2 m := by
              nlinarith only [htri5, hes_pow, het_pow, hec_8, hev_0, hew_2, her_m]
            have hle_S : (14 + 4 * u) * (u * u) * pow2 m ≤ (72 / 5 + 4 * u) * (u * u) * S := by
              have h1 : (14 + 4 * u) * (u * u) * pow2 m ≤ (14 + 4 * u) * (u * u) * S :=
                mul_le_mul_of_nonneg_left hml (by positivity)
              have hu2S : 0 ≤ u * u * S := by positivity
              nlinarith only [h1, hu2S]
            exact hsum_m.trans hle_S
        · -- Case 3: `(5 / 4) * 2^m ≤ S < (15 / 8) * 2^m` → `(18 + 4u) u² 2^m ≤ (72/5 + 4u) u² S`
          have hsum_m : |es + et + ec + ev + ew + er| ≤ (18 + 4 * u) * (u * u) * pow2 m := by
            nlinarith only [htri5, hes_pow, het_pow, hec_8, hev_m, hew_m, her_m]
          have hm_le : pow2 m ≤ (4 / 5 : ℝ) * S := by linarith only [hS_ge54]
          have hcoef : (18 + 4 * u) * (4 / 5 : ℝ) ≤ 72 / 5 + 4 * u := by linarith only [hu_pos]
          have hu2S : 0 ≤ u * u * S := by positivity
          calc |es + et + ec + ev + ew + er|
              ≤ (18 + 4 * u) * (u * u) * pow2 m := hsum_m
            _ ≤ (18 + 4 * u) * (u * u) * ((4 / 5 : ℝ) * S) :=
                mul_le_mul_of_nonneg_left hm_le (by positivity)
            _ = (18 + 4 * u) * (4 / 5 : ℝ) * (u * u * S) := by ring
            _ ≤ (72 / 5 + 4 * u) * (u * u * S) := mul_le_mul_of_nonneg_right hcoef hu2S
            _ = (72 / 5 + 4 * u) * (u * u) * S := by ring
      · -- Case 4: `(15 / 8) * 2^m ≤ S < 2^(m + 1)` → `|s_hi + c|, |v_hi + w| < 2^(m + 2)`
        have hsc_lt : |s_hi + c| < pow2 (m + 2) := by
          have h4m : pow2 (m + 2) = 4 * pow2 m := by
            rw [show m + 2 = 2 + m by omega, pow2_add]; norm_num [pow2]
          rw [h4m]
          have h2m : pow2 (m + 1) = 2 * pow2 m := by
            rw [show m + 1 = 1 + m by omega, pow2_add]; norm_num [pow2]
          have hs_m : |s_hi| < (1 + 2 * u) * (2 * pow2 m) :=
            hs_hi_le_S.trans_lt (mul_lt_mul_of_pos_left (h2m ▸ hmu) (by positivity))
          have hcoef : (1 + 2 * u) * 2 + 8 * u ≤ 4 := by linarith only [hu_le]
          have htri := abs_add_le s_hi c
          nlinarith only [htri, hs_m, hc_le_8, hcoef, hm_pos]
        have hvw_lt : |v_hi + w| < pow2 (m + 2) := by
          have h4m : pow2 (m + 2) = 4 * pow2 m := by
            rw [show m + 2 = 2 + m by omega, pow2_add]; norm_num [pow2]
          rw [h4m]
          have h2m : pow2 (m + 1) = 2 * pow2 m := by
            rw [show m + 1 = 1 + m by omega, pow2_add]; norm_num [pow2]
          have hs_m : |s_hi| < (1 + 2 * u) * (2 * pow2 m) :=
            hs_hi_le_S.trans_lt (mul_lt_mul_of_pos_left (h2m ▸ hmu) (by positivity))
          have hv_m : |v_hi| < (1 + 2 * u) * ((1 + 2 * u) * 2 + 8 * u) * pow2 m := by
            rw [hv_hi_eq]
            have h1 : |fl (s_hi + c)| ≤ (1 + 2 * u) * |s_hi + c| := abs_fl_le hp1 hf (s_hi + c)
            have hsc_m : |s_hi + c| < ((1 + 2 * u) * 2 + 8 * u) * pow2 m := by
              have htri := abs_add_le s_hi c; nlinarith only [htri, hs_m, hc_le_8]
            calc |fl (s_hi + c)| ≤ (1 + 2 * u) * |s_hi + c| := h1
              _ < (1 + 2 * u) * (((1 + 2 * u) * 2 + 8 * u) * pow2 m) :=
                  mul_lt_mul_of_pos_left hsc_m (by positivity)
              _ = (1 + 2 * u) * ((1 + 2 * u) * 2 + 8 * u) * pow2 m := by ring
          have hw_m : |w| ≤ 8 * u * pow2 m := by
            have hrem_v : |s_hi + c - fl (s_hi + c)| < pow2 (m + 2 - (p : ℤ)) := by
              rw [abs_sub_comm]; exact fl_err_lt_of_abs_lt_pow2 hp1 hf hsc_lt
            have hv_lo_m : |v_lo| ≤ pow2 (m + 2 - (p : ℤ)) := by
              rw [hv_lo_eq]; exact fl_abs_le hf (fmt_pow2 hp1 _) hrem_v.le
            have ht_m : |t_lo| < pow2 (m + 2 - (p : ℤ)) :=
              ht_bds.1.trans_lt (pow2_strictMono (by omega))
            have h2 : pow2 (m + 3 - (p : ℤ)) = 2 * pow2 (m + 2 - (p : ℤ)) := by
              rw [show m + 3 - (p : ℤ) = 1 + (m + 2 - (p : ℤ)) by omega, pow2_add]; norm_num [pow2]
            have hvt_le : |v_lo + t_lo| ≤ pow2 (m + 3 - (p : ℤ)) := by
              linarith only [abs_add_le v_lo t_lo, hv_lo_m, ht_m, h2]
            have hpow : pow2 (m + 3 - (p : ℤ)) = 8 * u * pow2 m := by
              dsimp [u]; rw [show m + 3 - (p : ℤ) = 3 + (-(p : ℤ) + m) by omega, pow2_add, pow2_add]
              norm_num [pow2]; ring
            change |fl (v_lo + t_lo)| ≤ _
            exact (fl_abs_le hf (fmt_pow2 hp1 _) hvt_le).trans_eq hpow
          have hcoef : (1 + 2 * u) * ((1 + 2 * u) * 2 + 8 * u) + 8 * u ≤ 4 := by
            nlinarith only [hu_pos, hu_le]
          have htri := abs_add_le v_hi w
          nlinarith only [htri, hv_m, hw_m, hcoef, hm_pos]
        obtain ⟨hev_m, hew_m, her_m⟩ := hstep_bds (by omega : m + 1 ≤ m + 2) hsc_lt hvw_lt
        have hpow4 : pow2 (m + 2 - 2 * (p : ℤ)) = 4 * (u * u) * pow2 m := by
          dsimp [u]
          rw [show m + 2 - 2 * (p : ℤ) = 2 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
            pow2_add, pow2_add, pow2_add]
          norm_num [pow2]; ring
        have hpow8 : pow2 (m + 2 + 1 - 2 * (p : ℤ)) = 8 * (u * u) * pow2 m := by
          dsimp [u]
          rw [show m + 2 + 1 - 2 * (p : ℤ) = 3 + (-(p : ℤ) + (-(p : ℤ) + m)) by omega,
            pow2_add, pow2_add, pow2_add]
          norm_num [pow2]; ring
        rw [hpow4] at hev_m her_m
        rw [hpow8] at hew_m
        have hsum_m : |es + et + ec + ev + ew + er| ≤ (26 + 4 * u) * (u * u) * pow2 m := by
          nlinarith only [htri5, hes_pow, het_pow, hec_8, hev_m, hew_m, her_m]
        have hm_le : pow2 m ≤ (8 / 15 : ℝ) * S := by linarith only [hS_ge158]
        have hcoef : (26 + 4 * u) * (8 / 15 : ℝ) ≤ 72 / 5 + 4 * u := by linarith only [hu_pos]
        have hu2S : 0 ≤ u * u * S := by positivity
        calc |es + et + ec + ev + ew + er|
            ≤ (26 + 4 * u) * (u * u) * pow2 m := hsum_m
          _ ≤ (26 + 4 * u) * (u * u) * ((8 / 15 : ℝ) * S) :=
              mul_le_mul_of_nonneg_left hm_le (by positivity)
          _ = (26 + 4 * u) * (8 / 15 : ℝ) * (u * u * S) := by ring
          _ ≤ (72 / 5 + 4 * u) * (u * u * S) := mul_le_mul_of_nonneg_right hcoef hu2S
          _ = (72 / 5 + 4 * u) * (u * u) * S := by ring
    rw [hu2]
    have hcoef : 72 / 5 + 4 * u ≤ 15 * (1 - 2 * u) := by linarith only [hu_le]
    have hstep : (72 / 5 + 4 * u) * (u * u) * S ≤ 15 * (u * u) * ((1 - 2 * u) * S) := by
      have hnn : 0 ≤ u * u * S := by positivity
      nlinarith only [hcoef, hnn]
    exact htotal_S.trans (hstep.trans (mul_le_mul_of_nonneg_left hS_val (by positivity)))

/-- **Binary32 (`p = 24`) faithful-rounding `df_add` bound (`< 2⁻⁴⁴`):**
under any deterministic faithful rounding `IsFaithful 24 fl` and inputs satisfying the
closed faithful normalization invariant `IsFaithfulNormalized 24`,
`|val (dfAdd fl a b) - (val a + val b)| ≤ (15 / 16) · 2⁻⁴⁴ · (|val a| + |val b|)`. -/
theorem df_add_faithful_err_f32 {fl : ℝ → ℝ} (hf : IsFaithful 24 fl)
    {a b : ℝ × ℝ} (ha : IsFaithfulNormalized 24 a) (hb : IsFaithfulNormalized 24 b) :
    |val (dfAdd fl a b) - (val a + val b)| ≤
      (15 / 16 : ℝ) * (2 : ℝ) ^ (-44 : ℤ) * (|val a| + |val b|) := by
  have h := df_add_faithful_err (p := 24) (by omega) hf ha hb
  have hpow : (15 : ℝ) * (2 : ℝ) ^ (-2 * ((24 : ℕ) : ℤ)) =
      (15 / 16 : ℝ) * (2 : ℝ) ^ (-44 : ℤ) := by norm_num
  rw [hpow] at h
  exact h

/-- Strict `< 2⁻⁴⁴ · (|val a| + |val b|)` corollary on nonzero binary32 double-floats
under `IsFaithfulNormalized 24` (closed under `df_add`). -/
theorem df_add_faithful_err_f32_lt {fl : ℝ → ℝ} (hf : IsFaithful 24 fl)
    {a b : ℝ × ℝ} (ha : IsFaithfulNormalized 24 a) (hb : IsFaithfulNormalized 24 b)
    (hpos : 0 < |val a| + |val b|) :
    |val (dfAdd fl a b) - (val a + val b)| < (2 : ℝ) ^ (-44 : ℤ) * (|val a| + |val b|) := by
  have h := df_add_faithful_err_f32 hf ha hb
  set X := (2 : ℝ) ^ (-44 : ℤ) * (|val a| + |val b|)
  have hX : 0 < X := mul_pos (by positivity) hpos
  have h' : |val (dfAdd fl a b) - (val a + val b)| ≤ (15 / 16 : ℝ) * X := by
    simpa only [X, mul_assoc] using h
  linarith only [h', hX]

/-! ## 6. Concrete non-vacuity witnesses -/

/-- Round-away-from-zero into `Fmt p` on positive inputs: `⌈x / ulp_p(x)⌉ · ulp_p(x)`. -/
private def flAwayPos (p : ℕ) (x : ℝ) (hx : 0 < x) : ℝ :=
  let k := Classical.choose (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  let d := pow2 (k + 1 - (p : ℤ))
  ((⌈x / d⌉ : ℤ) : ℝ) * d

private theorem flAwayPos_mem {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    flAwayPos p x hx ∈ Fmt p := by
  dsimp [flAwayPos]
  set k := Classical.choose (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  have hk := Classical.choose_spec (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  set d := pow2 (k + 1 - (p : ℤ))
  have hd : 0 < d := pow2_pos _
  have hpos : 0 < x / d := div_pos hx hd
  have hceil0 : (0 : ℤ) ≤ ⌈x / d⌉ := Int.ceil_nonneg hpos.le
  have h2p : (2 : ℝ) ^ (k + 1) = ((2 ^ p : ℤ) : ℝ) * d := by
    dsimp [d]; rw [← pow2_nat, ← pow2_add]; congr 1; omega
  have hlt : x / d < ((2 ^ p : ℤ) : ℝ) := (div_lt_iff₀ hd).mpr (hk.2.trans_eq h2p)
  have hceille : ⌈x / d⌉ ≤ (2 : ℤ) ^ p := Int.ceil_le.mpr hlt.le
  exact fmt_of_grid_le hp hceil0 hceille

private theorem flAwayPos_ge {p : ℕ} {x : ℝ} (hx : 0 < x) :
    x ≤ flAwayPos p x hx := by
  dsimp [flAwayPos]
  set k := Classical.choose (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  set d := pow2 (k + 1 - (p : ℤ))
  exact (div_le_iff₀ (pow2_pos _)).mp (Int.le_ceil _)

private theorem flAwayPos_no_between {p : ℕ} {x : ℝ} (hx : 0 < x) {y : ℝ}
    (hy : y ∈ Fmt p) (hxy : x ≤ y) (hyf : y < flAwayPos p x hx) : False := by
  dsimp [flAwayPos] at hyf
  set k := Classical.choose (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  have hk := Classical.choose_spec (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
  set d := pow2 (k + 1 - (p : ℤ))
  have hd : 0 < d := pow2_pos _
  have hy_grid : OnGrid (k + 1 - (p : ℤ)) y := by
    apply grid_of_fmt_of_large hy
    rw [show (p : ℤ) + (k + 1 - (p : ℤ)) - 1 = k by omega, abs_of_pos (hx.trans_le hxy)]
    exact hk.1.trans hxy
  obtain ⟨j, hj⟩ := hy_grid
  have hj_ge : ⌈x / d⌉ ≤ j := Int.ceil_le.mpr ((div_le_iff₀ hd).mpr (hj ▸ hxy))
  have hj_lt : j < ⌈x / d⌉ := by
    rw [hj] at hyf
    exact_mod_cast lt_of_mul_lt_mul_right hyf hd.le
  omega

/-- Deterministic round-away-from-zero into `Fmt p` (faithful, non-RN for `p ≥ 2`). -/
def flAway (p : ℕ) (x : ℝ) : ℝ :=
  if hx : 0 < x then flAwayPos p x hx
  else if hx' : x < 0 then -flAwayPos p (-x) (neg_pos.mpr hx')
  else 0

/-- `flAway p` is a deterministic faithful rounding for every precision `p ≥ 1`. -/
theorem isFaithful_flAway {p : ℕ} (hp : 1 ≤ p) : IsFaithful p (flAway p) where
  mem := by
    intro x
    unfold flAway
    split_ifs with hx hx'
    · exact flAwayPos_mem hp hx
    · exact fmt_neg (flAwayPos_mem hp (neg_pos.mpr hx'))
    · exact fmt_zero p
  no_between := by
    intro x y hy
    unfold flAway
    split_ifs with hx hx'
    · exact ⟨fun hxy hyf => flAwayPos_no_between hx hy hxy hyf,
        fun hfy hyx => not_lt_of_ge (flAwayPos_ge hx) (hfy.trans_le hyx)⟩
    · have hpos : 0 < -x := neg_pos.mpr hx'
      refine ⟨fun hxy hyf => ?_, fun hfy hyx => ?_⟩
      · exact not_lt_of_ge (flAwayPos_ge hpos) (by linarith)
      · exact flAwayPos_no_between hpos (fmt_neg hy) (by linarith) (by linarith)
    · have hx0 : x = 0 := by linarith
      rw [hx0]
      exact ⟨fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩

/-- `flAway 24` is strictly NOT round-to-nearest (`¬ IsRN 24 (flAway 24)`): at `1 + 2⁻²⁵`,
it rounds away to `1 + 2⁻²³` (distance `3 · 2⁻²⁵`), whereas `1 ∈ Fmt 24` is at distance `2⁻²⁵`. -/
theorem not_isRN_flAway_24 : ¬ IsRN 24 (flAway 24) := by
  intro hr
  let x : ℝ := 1 + (2 : ℝ) ^ (-25 : ℤ)
  have hx : 0 < x := by norm_num [x]
  have h1 : (1 : ℝ) ∈ Fmt 24 := by simpa [pow2] using fmt_pow2 (p := 24) (by omega) 0
  have hfl_eq : flAway 24 x = flAwayPos 24 x hx := by simp [flAway, hx]
  have hfl_ge : 1 + (2 : ℝ) ^ (-23 : ℤ) ≤ flAway 24 x := by
    rw [hfl_eq]; dsimp [flAwayPos]
    set k := Classical.choose (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
    have hk : (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) :=
      Classical.choose_spec (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))
    have hk0 : k = 0 := by
      have hkl : k ≤ 0 := by
        by_contra! hgt
        have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ k := pow2_mono (by omega)
        norm_num [x] at this hk; linarith
      have hkg : 0 ≤ k := by
        by_contra! hlt
        have h1le : (2 : ℝ) ^ (k + 1) ≤ 1 := by
          simpa [pow2] using pow2_mono (by omega : k + 1 ≤ 0)
        norm_num [x] at hk; linarith
      omega
    have hceil : (8388609 : ℤ) ≤ ⌈x / pow2 (k + 1 - (24 : ℕ))⌉ := by
      rw [hk0]
      have hgt : (8388608 : ℝ) < x / pow2 (0 + 1 - (24 : ℕ)) := by norm_num [x, pow2]
      have : (8388608 : ℤ) < ⌈x / pow2 (0 + 1 - (24 : ℕ))⌉ := by
        exact_mod_cast hgt.trans_le (Int.le_ceil _)
      omega
    have hmul : ((8388609 : ℤ) : ℝ) * pow2 (k + 1 - (24 : ℕ)) ≤
        ((⌈x / pow2 (k + 1 - (24 : ℕ))⌉ : ℤ) : ℝ) * pow2 (k + 1 - (24 : ℕ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (pow2_pos _).le
    rw [hk0] at hmul ⊢
    norm_num [pow2] at hmul ⊢
  have hnear := hr.nearest x 1 h1
  rw [abs_of_nonpos (by norm_num [x] at hfl_ge ⊢; linarith),
    abs_of_nonneg (by norm_num [x])] at hnear
  norm_num [x] at hfl_ge hnear
  linarith

/-- Anti-vacuity: a deterministic faithful rounding function exists for every precision `p ≥ 1`. -/
theorem exists_isFaithful {p : ℕ} (hp : 1 ≤ p) : ∃ fl : ℝ → ℝ, IsFaithful p fl :=
  ⟨flAway p, isFaithful_flAway hp⟩

/-- **Non-vacuity witness 1 (`quickTwoSum_exact_of_ulpGrid` on cancellation with `|a| < |b|`):**
exhibits a round-to-nearest `rn` and `p = 24` floats `a = -(1 - 2⁻²³)`, `b = 1 + 2⁻²³`
satisfying `|a| < |b|` (violating Dekker's classical `|a| ≥ |b|` contract) and `ulpGrid 24 b a`,
so `quickTwoSum rn a b` is exact (`s + e = a + b = 2⁻²²`). -/
theorem witness_quickTwoSum_ulpGrid_cancellation :
    ∃ (rn : ℝ → ℝ) (a b : ℝ),
      IsRN 24 rn ∧ a ∈ Fmt 24 ∧ b ∈ Fmt 24 ∧ |a| < |b| ∧ ulpGrid 24 b a
        ∧ (quickTwoSum rn a b).1 + (quickTwoSum rn a b).2 = a + b
        ∧ a + b = (2 : ℝ) ^ (-22 : ℤ) := by
  obtain ⟨rn, hr⟩ := Cascade.exists_isRN 24 (by omega)
  let a : ℝ := -(1 - (2 : ℝ) ^ (-23 : ℤ))
  let b : ℝ := 1 + (2 : ℝ) ^ (-23 : ℤ)
  have ha : a ∈ Fmt 24 := ⟨-8388607, -23, by norm_num, by norm_num [a]⟩
  have hb : b ∈ Fmt 24 := ⟨8388609, -23, by norm_num, by norm_num [b]⟩
  have hlt : |a| < |b| := by norm_num [a, b]
  have hgrid : ulpGrid 24 b a := by
    right
    refine ⟨-23, ?_, ?_, -8388607, ?_⟩
    · norm_num [b, pow2]
    · norm_num [b, pow2]
    · norm_num [a, pow2]
  have hexact := quickTwoSum_exact_of_ulpGrid (by omega) hr ha hb hgrid
  exact ⟨rn, a, b, hr, ha, hb, hlt, hgrid, hexact.1, by norm_num [a, b]⟩

/-- **Non-vacuity witness 2 (`quickTwoSum_exact_of_ulpGrid` on an inexact sum with `|a| < |b|`):**
exhibits a round-to-nearest `rn` and `p = 24` floats `a = 2 - 2⁻²²`, `b = 2 - 2⁻²³`
satisfying `|a| < |b|`, `ulpGrid 24 b a`, and `a + b ∉ Fmt 24` (so `quickTwoSum` produces
a genuinely nonzero residual `e`), yet `s + e = a + b` is exact. -/
theorem witness_quickTwoSum_ulpGrid_inexact_sum :
    ∃ (rn : ℝ → ℝ) (a b : ℝ),
      IsRN 24 rn ∧ a ∈ Fmt 24 ∧ b ∈ Fmt 24 ∧ |a| < |b| ∧ ulpGrid 24 b a
        ∧ a + b ∉ Fmt 24
        ∧ (quickTwoSum rn a b).1 + (quickTwoSum rn a b).2 = a + b := by
  obtain ⟨rn, hr⟩ := Cascade.exists_isRN 24 (by omega)
  let a : ℝ := 2 - (2 : ℝ) ^ (-22 : ℤ)
  let b : ℝ := 2 - (2 : ℝ) ^ (-23 : ℤ)
  have ha : a ∈ Fmt 24 := ⟨16777214, -23, by norm_num, by norm_num [a]⟩
  have hb : b ∈ Fmt 24 := ⟨16777215, -23, by norm_num, by norm_num [b]⟩
  have hlt : |a| < |b| := by norm_num [a, b]
  have hgrid : ulpGrid 24 b a := by
    right
    refine ⟨-23, ?_, ?_, 16777214, ?_⟩
    · norm_num [b, pow2]
    · norm_num [b, pow2]
    · norm_num [a, pow2]
  have hnot : a + b ∉ Fmt 24 := by
    intro hmem
    have hge : pow2 ((24 : ℤ) + (-22) - 1) ≤ |a + b| := by norm_num [a, b, pow2]
    obtain ⟨m, hm⟩ := grid_of_fmt_of_large hmem hge
    have hodd : (m : ℝ) * 2 = 33554429 := by
      norm_num [a, b, pow2] at hm
      linarith
    have hoddZ : m * 2 = 33554429 := by exact_mod_cast hodd
    omega
  have hexact := quickTwoSum_exact_of_ulpGrid (by omega) hr ha hb hgrid
  exact ⟨rn, a, b, hr, ha, hb, hlt, hgrid, hnot, hexact.1⟩

/-- **Non-vacuity witness 3 (`p = 24` non-RN faithful `df_add` `< 2⁻⁴⁴` bound + closure):**
exhibits the genuinely non-RN deterministic faithful rounding `flAway 24`
(`IsFaithful 24 fl ∧ ¬ IsRN 24 fl`) and faithfully normalized binary32 double-floats
`a = (1, 2⁻²³)` (which satisfies `|a.2| = 2 · 2⁻²⁴ · |a.1|`, outside RN normalization!)
and `b = (1 + 2⁻²³, 2⁻²⁵)` satisfying `IsFaithfulNormalized 24`, faithful closure of the
output, and `|val (dfAdd fl a b) - (val a + val b)| < 2⁻⁴⁴ · (|val a| + |val b|)`. -/
theorem witness_df_add_faithful_f32 :
    ∃ (fl : ℝ → ℝ) (a b : ℝ × ℝ),
      IsFaithful 24 fl ∧ ¬ IsRN 24 fl
        ∧ IsFaithfulNormalized 24 a ∧ IsFaithfulNormalized 24 b
        ∧ IsFaithfulNormalized 24 (dfAdd fl a b)
        ∧ 0 < |val a| + |val b|
        ∧ |val (dfAdd fl a b) - (val a + val b)| < (2 : ℝ) ^ (-44 : ℤ) * (|val a| + |val b|) := by
  let a : ℝ × ℝ := (1, (2 : ℝ) ^ (-23 : ℤ))
  let b : ℝ × ℝ := (1 + (2 : ℝ) ^ (-23 : ℤ), (2 : ℝ) ^ (-25 : ℤ))
  have ha1 : a.1 ∈ Fmt 24 := by simpa [a, pow2] using fmt_pow2 (p := 24) (by omega) 0
  have ha2 : a.2 ∈ Fmt 24 := by simpa [a, pow2] using fmt_pow2 (p := 24) (by omega) (-23)
  have hb1 : b.1 ∈ Fmt 24 := ⟨8388609, -23, by norm_num, by norm_num [b]⟩
  have hb2 : b.2 ∈ Fmt 24 := by simpa [b, pow2] using fmt_pow2 (p := 24) (by omega) (-25)
  have ha : IsFaithfulNormalized 24 a := ⟨ha1, ha2, by norm_num [a]⟩
  have hb : IsFaithfulNormalized 24 b := ⟨hb1, hb2, by norm_num [b]⟩
  have hf : IsFaithful 24 (flAway 24) := isFaithful_flAway (by omega)
  have hpos : 0 < |val a| + |val b| := by
    unfold val; norm_num [a, b]
  exact ⟨flAway 24, a, b, hf, not_isRN_flAway_24, ha, hb,
    df_add_faithfulNormalized (by omega) hf ha hb, hpos,
    df_add_faithful_err_f32_lt hf ha hb hpos⟩

end Cascade.Certificates.DekkerFastTwoSumFaithful

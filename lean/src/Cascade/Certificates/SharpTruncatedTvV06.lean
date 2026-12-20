import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6: Sharp Truncated TV, One-Spare Deletion, and Rademacher Validation

Formalizes three core finite-support theorems from GPT-6.3 Astra's Cascade v0.6
analysis (`planning/research/cascade-0.6/astra-math-methodology-input.md`, §§1.2, 2.1, 4):

1. **Theorem 2 — Sharp Truncated Likelihood-Ratio TV Bound & Attainment.**
   For an unnormalized nonnegative density `γ` on `Fin M` (`Z = ∑ γ > 0`), a retained
   subset `S` with mass fraction `c = (∑_{i ∈ S} γ i) / Z > 0`, and a surrogate `γ_tilde`
   vanishing outside `S` with `e^l γ ≤ γ_tilde ≤ e^h γ` on `S` (`R = e^{h - l}`):
   - `Z_tilde_bounds`, `log_evidence_ratio_bounds`: exact normalizer and log-evidence bounds.
   - `sharp_truncated_tv_bound`:
     `TV(γ_tilde / Z_tilde, γ / Z) ≤ if c * R ≤ 1 then 1 - c else (√R - √c)² / (R - 1)`.
   - `sharp_truncated_tv_no_trunc`: at `c = 1`, `l = -δ`, `h = δ`, the bound equals `tanh(δ / 2)`.
   - `sharp_truncated_tv_attained_three_point`: for every `c ∈ (0, 1]` and `l ≤ h`, an explicit
     3-point distribution on `Fin 3` attains the bound with exact equality.

2. **Theorem 5 — One-Spare Narrow-Range Deletion.**
   On a pool of `m + 1` scores (`m ≥ 1`), the affine-projected deletion probabilities
   `projDelProb ℓ i = (1 + ∑ j, ℓ j - (m + 1) ℓ i) / (m + 1)`:
   - sum to `1` (`projDelProb_sum_one`);
   - are nonnegative whenever the log-ratio oscillation satisfies `ℓ i - ℓ j ≤ 1 / m`
     (`projDelProb_nonneg`);
   - induce on `Fin m → α` the exact marginal density `prodQ x * (1 + ∑ ℓ(x k) + m * D)`
     (`one_spare_marginal_density_eq`) and satisfy `TV(deletedLaw, P^{⊗ m}) ≤ m * D`
     where `D = KL(Q ‖ P)` (`one_spare_tv_bound_finite`).

3. **Theorem 7 — Independent Rademacher Residual Validation.**
   For a fixed matrix `E : Matrix (Fin r) (Fin c) ℝ` and tolerance `t ≥ 0` with
   `∃ i₀ j₀, t < |E i₀ j₀|`:
   - a single uniform sign vector `v : Fin c → Bool` satisfies `‖E *ᵥ signVec v‖_∞ ≤ t`
     with probability at most `1 / 2` (`rademacher_single_probe_miss_le_half`);
   - `j₀` independent uniform sign vectors all miss with probability at most `(1 / 2) ^ j₀`
     (`rademacher_j_probes_miss_le_pow_half`);
   - exact equality `1 / 2` holds for `E = !![1, 1]` and `t = 0` (`rademacher_tightness_witness`).
-/

namespace Cascade.Certificates.SharpTruncatedTvV06

open scoped BigOperators Matrix

/-! ### 1. Sharp Truncated Likelihood-Ratio TV Bound & Attainment (Astra Theorem 2) -/

/-- Sharp worst-case total variation bound for retained mass fraction `c ∈ (0, 1]`
and likelihood-ratio spread `R = exp(h - l) ≥ 1`. -/
noncomputable def sharpTvBound (c R : ℝ) : ℝ :=
  if c * R ≤ 1 then 1 - c else (Real.sqrt R - Real.sqrt c) ^ 2 / (R - 1)

section SharpTruncatedTv

variable {M : ℕ} {γ γ_tilde : Fin M → ℝ} {S : Finset (Fin M)} {l h : ℝ}

/-- Normalizer enclosure and positivity for a truncated density with two-sided log-ratio bounds. -/
theorem Z_tilde_bounds
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    c * Real.exp l * Z ≤ Z_tilde ∧ Z_tilde ≤ c * Real.exp h * Z ∧ 0 < Z_tilde := by
  dsimp only
  have hZ_ne : (∑ i, γ i) ≠ 0 := hZ.ne'
  have hSZ_eq : (∑ i ∈ S, γ i) / (∑ i, γ i) * (∑ i, γ i) = ∑ i ∈ S, γ i :=
    div_mul_cancel₀ _ hZ_ne
  have hsum_eq : ∑ i, γ_tilde i = ∑ i ∈ S, γ_tilde i := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzero i hi
  have hlo : (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp l * (∑ i, γ i) ≤ ∑ i, γ_tilde i := by
    rw [hsum_eq]
    calc
      (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp l * (∑ i, γ i)
          = Real.exp l * ((∑ i ∈ S, γ i) / (∑ i, γ i) * (∑ i, γ i)) := by ring
      _ = Real.exp l * ∑ i ∈ S, γ i := by rw [hSZ_eq]
      _ = ∑ i ∈ S, Real.exp l * γ i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, γ_tilde i := Finset.sum_le_sum fun i hi => (hbound i hi).1
  have hhi : ∑ i, γ_tilde i ≤ (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp h * (∑ i, γ i) := by
    rw [hsum_eq]
    calc
      ∑ i ∈ S, γ_tilde i ≤ ∑ i ∈ S, Real.exp h * γ i :=
        Finset.sum_le_sum fun i hi => (hbound i hi).2
      _ = Real.exp h * ∑ i ∈ S, γ i := by rw [Finset.mul_sum]
      _ = Real.exp h * ((∑ i ∈ S, γ i) / (∑ i, γ i) * (∑ i, γ i)) := by rw [hSZ_eq]
      _ = (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp h * (∑ i, γ i) := by ring
  have hpos : 0 < ∑ i, γ_tilde i :=
    lt_of_lt_of_le (by positivity) hlo
  exact ⟨hlo, hhi, hpos⟩

/-- Two-sided log-evidence ratio bounds for a truncated likelihood-ratio surrogate. -/
theorem log_evidence_ratio_bounds
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    Real.log c + l ≤ Real.log (Z_tilde / Z) ∧ Real.log (Z_tilde / Z) ≤ Real.log c + h := by
  dsimp only
  obtain ⟨hlo, hhi, hZt_pos⟩ := Z_tilde_bounds hZ hc_pos hzero hbound
  have hratio_lo : (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp l ≤ (∑ i, γ_tilde i) / (∑ i, γ i) := by
    exact (le_div_iff₀ hZ).mpr hlo
  have hratio_hi : (∑ i, γ_tilde i) / (∑ i, γ i) ≤ (∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp h := by
    exact (div_le_iff₀ hZ).mpr hhi
  constructor
  · calc
      Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i)) + l
          = Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i)) + Real.log (Real.exp l) := by
            rw [Real.log_exp]
      _ = Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp l) := by
            rw [← Real.log_mul hc_pos.ne' (Real.exp_pos l).ne']
      _ ≤ Real.log ((∑ i, γ_tilde i) / (∑ i, γ i)) :=
            Real.log_le_log (mul_pos hc_pos (Real.exp_pos l)) hratio_lo
  · calc
      Real.log ((∑ i, γ_tilde i) / (∑ i, γ i))
          ≤ Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i) * Real.exp h) :=
            Real.log_le_log (div_pos hZt_pos hZ) hratio_hi
      _ = Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i)) + Real.log (Real.exp h) := by
            rw [Real.log_mul hc_pos.ne' (Real.exp_pos h).ne']
      _ = Real.log ((∑ i ∈ S, γ i) / (∑ i, γ i)) + h := by
            rw [Real.log_exp]

private lemma half_sum_abs_eq_sum_pos {α : Type*} [Fintype α] (f : α → ℝ) (hsum : ∑ i, f i = 0) :
    (1 / 2 : ℝ) * ∑ i, |f i| = ∑ i, max 0 (f i) := by
  have hpt : ∀ x : ℝ, |x| = 2 * max 0 x - x := fun x => by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_right hx]; ring
    · push Not at hx; rw [abs_of_neg hx, max_eq_left hx.le]; ring
  calc
    (1 / 2 : ℝ) * ∑ i, |f i|
        = (1 / 2 : ℝ) * ∑ i, (2 * max 0 (f i) - f i) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => hpt (f i)
    _ = (1 / 2 : ℝ) * (2 * (∑ i, max 0 (f i)) - ∑ i, f i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i, max 0 (f i) := by rw [hsum]; ring

private lemma sharp_obj_le_bound {c R x : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    R * x / (1 + (R - 1) * x) - c * x ≤ sharpTvBound c R := by
  unfold sharpTvBound
  have hu : 0 < 1 + (R - 1) * x := by nlinarith
  split_ifs with hcR
  · have hdiff : (1 - c) - (R * x / (1 + (R - 1) * x) - c * x) =
        (1 - x) * (1 - c - c * (R - 1) * x) / (1 + (R - 1) * x) := by
      field_simp [hu.ne']
      ring
    have hnum : 0 ≤ (1 - x) * (1 - c - c * (R - 1) * x) := by
      apply mul_nonneg (by linarith)
      have : c * (R - 1) * x ≤ c * (R - 1) * 1 := by
        exact mul_le_mul_of_nonneg_left hx1 (mul_nonneg hc0.le (by linarith))
      linarith
    have : 0 ≤ (1 - c) - (R * x / (1 + (R - 1) * x) - c * x) := by
      rw [hdiff]; exact div_nonneg hnum hu.le
    linarith
  · push Not at hcR
    have hR1 : 0 < R - 1 := by nlinarith
    have hsqR : R = Real.sqrt R ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hsqc : c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc0.le).symm
    have hdiff : (Real.sqrt R - Real.sqrt c) ^ 2 / (R - 1) -
          (R * x / (1 + (R - 1) * x) - c * x) =
        (Real.sqrt c * (1 + (R - 1) * x) - Real.sqrt R) ^ 2 /
          ((R - 1) * (1 + (R - 1) * x)) := by
      field_simp [hR1.ne', hu.ne']
      generalize Real.sqrt R = sR at hsqR ⊢
      generalize Real.sqrt c = sc at hsqc ⊢
      rw [hsqR, hsqc]
      ring
    have hnonneg : 0 ≤ (Real.sqrt c * (1 + (R - 1) * x) - Real.sqrt R) ^ 2 /
        ((R - 1) * (1 + (R - 1) * x)) := by
      positivity
    linarith

/-- **Astra Theorem 2 (sharp truncated likelihood-ratio TV bound).** -/
theorem sharp_truncated_tv_bound
    (hγ : ∀ i, 0 ≤ γ i)
    (hZ : 0 < ∑ i, γ i)
    (hc_pos : 0 < (∑ i ∈ S, γ i) / (∑ i, γ i))
    (hzero : ∀ i, i ∉ S → γ_tilde i = 0)
    (hlh : l ≤ h)
    (hbound : ∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) :
    let Z := ∑ i, γ i
    let c := (∑ i ∈ S, γ i) / Z
    let Z_tilde := ∑ i, γ_tilde i
    (1 / 2 : ℝ) * ∑ i, |γ_tilde i / Z_tilde - γ i / Z| ≤ sharpTvBound c (Real.exp (h - l)) := by
  dsimp only
  set Z := ∑ i, γ i
  set c := (∑ i ∈ S, γ i) / Z
  set Z_tilde := ∑ i, γ_tilde i
  set R := Real.exp (h - l)
  obtain ⟨_, _, hZt_pos⟩ := Z_tilde_bounds hZ hc_pos hzero hbound
  have hc1 : c ≤ 1 := by
    refine (div_le_one hZ).mpr ?_
    exact Finset.sum_le_univ_sum_of_nonneg hγ
  have hR : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_exp (by linarith)
  have hsum_zero : ∑ i, (γ_tilde i / Z_tilde - γ i / Z) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      div_self hZt_pos.ne', div_self hZ.ne', sub_self]
  rw [half_sum_abs_eq_sum_pos _ hsum_zero]
  set A := S.filter (fun i => 0 ≤ γ_tilde i / Z_tilde - γ i / Z)
  have hA_sub : A ⊆ S := Finset.filter_subset _ S
  have hpos_eq : ∑ i, max 0 (γ_tilde i / Z_tilde - γ i / Z) =
      (∑ i ∈ A, γ_tilde i) / Z_tilde - (∑ i ∈ A, γ i) / Z := by
    have h1 : ∑ i, max 0 (γ_tilde i / Z_tilde - γ i / Z) =
        ∑ i ∈ A, (γ_tilde i / Z_tilde - γ i / Z) := by
      calc
        ∑ i, max 0 (γ_tilde i / Z_tilde - γ i / Z)
            = ∑ i ∈ A, max 0 (γ_tilde i / Z_tilde - γ i / Z) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_
              apply max_eq_left
              by_cases hiS : i ∈ S
              · have : ¬ (0 ≤ γ_tilde i / Z_tilde - γ i / Z) := fun hge =>
                  hi (Finset.mem_filter.mpr ⟨hiS, hge⟩)
                linarith
              · rw [hzero i hiS, zero_div, zero_sub]
                have : 0 ≤ γ i / Z := div_nonneg (hγ i) hZ.le
                linarith
        _ = ∑ i ∈ A, (γ_tilde i / Z_tilde - γ i / Z) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              exact max_eq_right (Finset.mem_filter.mp hi).2
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  rw [hpos_eq]
  set GA := ∑ i ∈ A, γ i
  set GB := ∑ i ∈ S \ A, γ i
  set GTA := ∑ i ∈ A, γ_tilde i
  set GTB := ∑ i ∈ S \ A, γ_tilde i
  have hGA_nonneg : 0 ≤ GA := Finset.sum_nonneg fun i _ => hγ i
  have hGB_nonneg : 0 ≤ GB := Finset.sum_nonneg fun i _ => hγ i
  have hG_split : GA + GB = c * Z := by
    have : ∑ i ∈ A, γ i + ∑ i ∈ S \ A, γ i = ∑ i ∈ S, γ i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
    dsimp [GA, GB, c]
    rw [this, div_mul_cancel₀ _ hZ.ne']
  have hGT_split : GTA + GTB = Z_tilde := by
    have hsum_S : ∑ i ∈ S, γ_tilde i = Z_tilde :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzero i hi
    rw [← hsum_S, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hGTA_hi : GTA ≤ Real.exp h * GA := by
    calc
      ∑ i ∈ A, γ_tilde i ≤ ∑ i ∈ A, Real.exp h * γ i :=
        Finset.sum_le_sum fun i hi => (hbound i (hA_sub hi)).2
      _ = Real.exp h * GA := by rw [← Finset.mul_sum]
  have hGTB_lo : Real.exp l * GB ≤ GTB := by
    calc
      Real.exp l * GB = ∑ i ∈ S \ A, Real.exp l * γ i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S \ A, γ_tilde i :=
        Finset.sum_le_sum fun i hi => (hbound i (Finset.sdiff_subset hi)).1
  have hGTA_nonneg : 0 ≤ GTA := by
    calc
      0 ≤ Real.exp l * GA := mul_nonneg (Real.exp_pos l).le hGA_nonneg
      _ = ∑ i ∈ A, Real.exp l * γ i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ A, γ_tilde i := Finset.sum_le_sum fun i hi => (hbound i (hA_sub hi)).1
  have hGTB_nonneg : 0 ≤ GTB :=
    le_trans (mul_nonneg (Real.exp_pos l).le hGB_nonneg) hGTB_lo
  have hcZ_pos : 0 < c * Z := mul_pos hc_pos hZ
  set x := GA / (c * Z)
  have hx0 : 0 ≤ x := div_nonneg hGA_nonneg hcZ_pos.le
  have hx1 : x ≤ 1 := (div_le_one hcZ_pos).mpr (by linarith)
  have hGA_eq : GA = c * Z * x := (mul_div_cancel₀ GA hcZ_pos.ne').symm
  have hGB_eq : GB = c * Z * (1 - x) := by linarith
  have hRe : R * Real.exp l = Real.exp h := by
    dsimp [R]
    rw [← Real.exp_add]
    congr 1; ring
  have hfrac_le : GTA / Z_tilde ≤ R * x / (1 + (R - 1) * x) := by
    have hu : 0 < 1 + (R - 1) * x := by nlinarith
    rw [div_le_div_iff₀ hZt_pos hu]
    change GTA * (1 + (R - 1) * x) ≤ R * x * Z_tilde
    rw [← hGT_split]
    have hkey : GTA * GB ≤ R * GA * GTB := by
      calc
        GTA * GB ≤ (Real.exp h * GA) * GB := mul_le_mul_of_nonneg_right hGTA_hi hGB_nonneg
        _ = R * GA * (Real.exp l * GB) := by rw [← hRe]; ring
        _ ≤ R * GA * GTB :=
          mul_le_mul_of_nonneg_left hGTB_lo (mul_nonneg (by linarith) hGA_nonneg)
    have hkey2 : c * Z * (GTA * (1 - x)) ≤ c * Z * (R * x * GTB) := by
      calc
        c * Z * (GTA * (1 - x)) = GTA * (c * Z * (1 - x)) := by ring
        _ = GTA * GB := by rw [hGB_eq]
        _ ≤ R * GA * GTB := hkey
        _ = R * (c * Z * x) * GTB := by rw [hGA_eq]
        _ = c * Z * (R * x * GTB) := by ring
    have hkey3 : GTA * (1 - x) ≤ R * x * GTB := le_of_mul_le_mul_left hkey2 hcZ_pos
    linarith
  have hGAZ : GA / Z = c * x := by
    rw [hGA_eq]
    field_simp [hZ.ne']
  calc
    GTA / Z_tilde - GA / Z ≤ R * x / (1 + (R - 1) * x) - c * x := by
      rw [hGAZ]; linarith
    _ ≤ sharpTvBound c R := sharp_obj_le_bound hc_pos hc1 hR hx0 hx1

/-- Specialization with no truncation (`c = 1`, `l = -δ`, `h = δ`, `δ ≥ 0`):
the sharp bound equals `tanh(δ / 2)`. -/
theorem sharp_truncated_tv_no_trunc {δ : ℝ} (hδ : 0 ≤ δ) :
    sharpTvBound 1 (Real.exp (2 * δ)) = Real.tanh (δ / 2) := by
  unfold sharpTvBound
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp
  · have hnot : ¬ (1 * Real.exp (2 * δ) ≤ 1) := by
      rw [one_mul]; exact not_le.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    rw [ite_eq_right hnot, Real.sqrt_one]
    have hsq : Real.exp (2 * δ) = Real.exp δ ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hsqrt : Real.sqrt (Real.exp (2 * δ)) = Real.exp δ := by
      rw [hsq, Real.sqrt_sq (Real.exp_pos δ).le]
    have hfac : Real.exp (2 * δ) - 1 = (Real.exp δ - 1) * (Real.exp δ + 1) := by
      rw [hsq]; ring
    have hne_sub : Real.exp δ - 1 ≠ 0 := by
      have : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ_pos
      linarith
    have hne_add : Real.exp δ + 1 ≠ 0 := by positivity
    rw [hsqrt, hfac, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : Real.exp δ = Real.exp (δ / 2) * Real.exp (δ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(δ / 2)) = (Real.exp (δ / 2))⁻¹ := Real.exp_neg (δ / 2)
    have hcosh_ne : (Real.exp (δ / 2) + Real.exp (-(δ / 2))) / 2 ≠ 0 := by positivity
    field_simp [hne_sub, hne_add, hcosh_ne]
    rw [he1, he2]
    field_simp [(Real.exp_pos (δ / 2)).ne']

/-- **Attainment on a 3-point space (`Fin 3`, `S = {0, 1}`):**
for every `c ∈ (0, 1]` and `l ≤ h`, an explicit discrete density pair attains
`sharpTvBound c (Real.exp (h - l))` with exact equality. -/
theorem sharp_truncated_tv_attained_three_point {c l h : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hlh : l ≤ h) :
    let S : Finset (Fin 3) := {0, 1}
    ∃ (γ γ_tilde : Fin 3 → ℝ),
      (∀ i, 0 ≤ γ i) ∧
      (∑ i, γ i = 1) ∧
      ((∑ i ∈ S, γ i) / (∑ i, γ i) = c) ∧
      (∀ i, i ∉ S → γ_tilde i = 0) ∧
      (∀ i ∈ S, Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i) ∧
      (0 < ∑ i, γ_tilde i) ∧
      (1 / 2 : ℝ) * ∑ i, |γ_tilde i / (∑ j, γ_tilde j) - γ i / (∑ j, γ j)| =
        sharpTvBound c (Real.exp (h - l)) := by
  dsimp only
  set R := Real.exp (h - l)
  have hR1 : 1 ≤ R := Real.one_le_exp (by linarith)
  set x : ℝ := if c * R ≤ 1 then 1 else (Real.sqrt (R / c) - 1) / (R - 1)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    split_ifs with hcR
    · norm_num
    · push Not at hcR
      have hR_gt : 1 < R := by nlinarith
      have hR1_pos : 0 < R - 1 := by linarith
      have hRc_gt : 1 < R / c := (one_lt_div hc0).mpr (by linarith)
      have hsqrt_gt : 1 < Real.sqrt (R / c) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one hRc_gt
      exact div_nonneg (by linarith) hR1_pos.le
  have hx1 : x ≤ 1 := by
    dsimp [x]
    split_ifs with hcR
    · norm_num
    · push Not at hcR
      have hR_gt : 1 < R := by nlinarith
      have hR1_pos : 0 < R - 1 := by linarith
      rw [div_le_one hR1_pos]
      have hle_sq : R / c ≤ R ^ 2 := by
        rw [div_le_iff₀ hc0]
        nlinarith
      have hsqrt_le : Real.sqrt (R / c) ≤ R := by
        calc
          Real.sqrt (R / c) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hle_sq
          _ = R := Real.sqrt_sq (by linarith)
      linarith
  let γ : Fin 3 → ℝ := ![c * x, c * (1 - x), 1 - c]
  let γ_tilde : Fin 3 → ℝ := ![Real.exp h * (c * x), Real.exp l * (c * (1 - x)), 0]
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i => by
    fin_cases i
    · dsimp [γ]; exact mul_nonneg hc0.le hx0
    · dsimp [γ]; exact mul_nonneg hc0.le (by linarith)
    · dsimp [γ]; linarith
  have hZ_eq : ∑ i : Fin 3, γ i = 1 := by
    simp [Fin.sum_univ_three, γ]; ring
  have hmass_eq : (∑ i ∈ ({0, 1} : Finset (Fin 3)), γ i) / (∑ i : Fin 3, γ i) = c := by
    rw [hZ_eq, div_one]
    simp [γ]; ring
  have hzero : ∀ i : Fin 3, i ∉ ({0, 1} : Finset (Fin 3)) → γ_tilde i = 0 := by
    intro i hi
    fin_cases i
    · exfalso; exact hi (by simp)
    · exfalso; exact hi (by simp)
    · simp [γ_tilde]
  have hbound : ∀ i ∈ ({0, 1} : Finset (Fin 3)),
      Real.exp l * γ i ≤ γ_tilde i ∧ γ_tilde i ≤ Real.exp h * γ i := by
    intro i hi
    have h0_nn : 0 ≤ c * x := mul_nonneg hc0.le hx0
    have h1_nn : 0 ≤ c * (1 - x) := mul_nonneg hc0.le (by linarith)
    have hexp_le : Real.exp l ≤ Real.exp h := Real.exp_le_exp.mpr hlh
    fin_cases i
    · constructor
      · dsimp [γ, γ_tilde]; exact mul_le_mul_of_nonneg_right hexp_le h0_nn
      · dsimp [γ, γ_tilde]; exact le_rfl
    · constructor
      · dsimp [γ, γ_tilde]; exact le_rfl
      · dsimp [γ, γ_tilde]; exact mul_le_mul_of_nonneg_right hexp_le h1_nn
    · exfalso; simp at hi
  have hRe : R * Real.exp l = Real.exp h := by
    dsimp [R]; rw [← Real.exp_add]; congr 1; ring
  have hZt_eq : ∑ i : Fin 3, γ_tilde i = c * Real.exp l * (1 + (R - 1) * x) := by
    simp [Fin.sum_univ_three, γ_tilde]
    rw [← hRe]; ring
  have hu_pos : 0 < 1 + (R - 1) * x := by nlinarith
  have hZt_pos : 0 < ∑ i : Fin 3, γ_tilde i := by
    rw [hZt_eq]; positivity
  refine ⟨γ, γ_tilde, hγ_nonneg, hZ_eq, hmass_eq, hzero, hbound, hZt_pos, ?_⟩
  have hsum_zero : ∑ i : Fin 3, (γ_tilde i / (∑ j, γ_tilde j) - γ i / (∑ j, γ j)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      div_self hZt_pos.ne', div_self (by linarith : ∑ i, γ i ≠ 0), sub_self]
  rw [half_sum_abs_eq_sum_pos _ hsum_zero, hZ_eq, hZt_eq]
  simp only [Fin.sum_univ_three, div_one]
  have hd0 : γ_tilde 0 / (c * Real.exp l * (1 + (R - 1) * x)) - γ 0 =
      R * x / (1 + (R - 1) * x) - c * x := by
    dsimp [γ, γ_tilde]
    rw [← hRe]
    field_simp [hc0.ne', (Real.exp_pos l).ne', hu_pos.ne']
  have hd1 : γ_tilde 1 / (c * Real.exp l * (1 + (R - 1) * x)) - γ 1 =
      (1 - x) / (1 + (R - 1) * x) - c * (1 - x) := by
    dsimp [γ, γ_tilde]
    field_simp [hc0.ne', (Real.exp_pos l).ne', hu_pos.ne']
  have hd2 : γ_tilde 2 / (c * Real.exp l * (1 + (R - 1) * x)) - γ 2 = -(1 - c) := by
    dsimp [γ, γ_tilde]; ring
  rw [hd0, hd1, hd2]
  have hmax2 : max 0 (-(1 - c)) = 0 := max_eq_left (by linarith)
  rw [hmax2, add_zero]
  unfold sharpTvBound
  split_ifs with hcR
  · have hx_eq : x = 1 := by simp [x, hcR]
    rw [hx_eq]
    have h0_eq : R * 1 / (1 + (R - 1) * 1) - c * 1 = 1 - c := by
      have hdenom : 1 + (R - 1) * 1 = R := by ring
      rw [hdenom, mul_one, mul_one, div_self (by linarith : R ≠ 0)]
    rw [h0_eq, max_eq_right (by linarith)]
    simp
  · push Not at hcR
    have hR_gt : 1 < R := by nlinarith
    have hR1_pos : 0 < R - 1 := by linarith
    have hx_eq : x = (Real.sqrt (R / c) - 1) / (R - 1) := by
      simp [x, not_le.mpr hcR]
    have hu_eq : 1 + (R - 1) * x = Real.sqrt (R / c) := by
      rw [hx_eq]; field_simp [hR1_pos.ne']; ring
    have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
    have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    have hsqRc : Real.sqrt (R / c) = Real.sqrt R / Real.sqrt c := Real.sqrt_div (by linarith) c
    have h0_eq : R * x / (1 + (R - 1) * x) - c * x =
        (Real.sqrt R - Real.sqrt c) ^ 2 / (R - 1) := by
      rw [hu_eq, hx_eq, hsqRc]
      have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
      have hsR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hR1_pos.ne', hsc_ne, hsR_ne]
      nlinarith [hsqR, hsqc]
    have h0_nn : 0 ≤ (Real.sqrt R - Real.sqrt c) ^ 2 / (R - 1) := by positivity
    have h1_np : (1 - x) / (1 + (R - 1) * x) - c * (1 - x) ≤ 0 := by
      rw [hu_eq]
      have h1x_nn : 0 ≤ 1 - x := by linarith
      have hfactor : (1 - x) / Real.sqrt (R / c) - c * (1 - x) =
          (1 - x) * (1 / Real.sqrt (R / c) - c) := by ring
      rw [hfactor]
      refine mul_nonpos_of_nonneg_of_nonpos h1x_nn ?_
      rw [hsqRc]
      have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
      have hsR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
      have hprod : 1 < Real.sqrt R * Real.sqrt c := by
        rw [← Real.sqrt_mul (by linarith : 0 ≤ R), ← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have : 1 / (Real.sqrt R / Real.sqrt c) - c =
          Real.sqrt c * (1 - Real.sqrt R * Real.sqrt c) / Real.sqrt R := by
        field_simp [hsR_pos.ne', hsc_pos.ne']
        nlinarith [hsqc]
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hsc_pos.le (by linarith)) hsR_pos.le
    rw [h0_eq, max_eq_right h0_nn, max_eq_left h1_np, add_zero]

end SharpTruncatedTv

/-! ### 2. One-Spare Narrow-Range Deletion (Astra Theorem 5) -/

/-- Affine-projected deletion probability for index `i` in a pool of `m + 1` scores. -/
noncomputable def projDelProb {m : ℕ} (ℓ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (1 + (∑ j, ℓ j) - ((m + 1 : ℝ)) * ℓ i) / (m + 1)

/-- The projected deletion probabilities sum to `1`. -/
theorem projDelProb_sum_one {m : ℕ} (ℓ : Fin (m + 1) → ℝ) :
    ∑ i, projDelProb ℓ i = 1 := by
  unfold projDelProb
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  field_simp [hm1]
  ring

/-- Narrow-range log-ratio oscillation (`≤ 1 / m`) implies simplex nonnegativity. -/
theorem projDelProb_nonneg {m : ℕ} (hm : 1 ≤ m) {ℓ : Fin (m + 1) → ℝ}
    (hosc : ∀ i j, ℓ i - ℓ j ≤ 1 / (m : ℝ)) (i : Fin (m + 1)) :
    0 ≤ projDelProb ℓ i := by
  unfold projDelProb
  apply div_nonneg _ (by positivity)
  have hrewrite : 1 + (∑ j, ℓ j) - ((m + 1 : ℝ)) * ℓ i =
      1 - ∑ j : Fin (m + 1), (ℓ i - ℓ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hrewrite, sub_nonneg]
  have hsplit : ∑ j : Fin (m + 1), (ℓ i - ℓ j) =
      (ℓ i - ℓ i) + ∑ j ∈ Finset.univ.erase i, (ℓ i - ℓ j) :=
    (Finset.add_sum_erase Finset.univ (fun j => ℓ i - ℓ j) (Finset.mem_univ i)).symm
  rw [hsplit, sub_self, zero_add]
  have hcard : (Finset.univ.erase i).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  calc
    ∑ j ∈ Finset.univ.erase i, (ℓ i - ℓ j)
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun j _ => hosc i j
    _ = (Finset.univ.erase i).card * (1 / (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * (1 / (m : ℝ)) := by rw [hcard]
    _ = 1 := mul_one_div_cancel (by positivity)

section OneSpareFinite

variable {α : Type*} [Fintype α] {m : ℕ}

/-- Product probability mass function on `Fin m → α`. -/
noncomputable def prodMass (p : α → ℝ) (x : Fin m → α) : ℝ := ∏ k, p (x k)

/-- Marginal probability mass function on `Fin m → α` after one-spare projected deletion
from an iid pool of `m + 1` draws from `Q`. -/
noncomputable def oneSpareDeletedLaw (P Q : α → ℝ) (x : Fin m → α) : ℝ :=
  ∑ i : Fin (m + 1), ∑ d : α,
    let y : Fin (m + 1) → α := i.insertNth d x
    prodMass Q y * projDelProb (fun j => Real.log (P (y j) / Q (y j))) i

private lemma sum_prodMass_eq_one (p : α → ℝ) (hp : ∑ x, p x = 1) (n : ℕ) :
    ∑ x : Fin n → α, prodMass p x = 1 := by
  unfold prodMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => p a)]
  simp [hp]

private lemma sum_prodMass_mul_coord (p : α → ℝ) (hp : ∑ x, p x = 1) (f : α → ℝ)
    (k : Fin m) :
    ∑ x : Fin m → α, prodMass p x * f (x k) = ∑ a : α, p a * f a := by
  have hrewrite : ∀ x : Fin m → α,
      prodMass p x * f (x k) = ∏ j : Fin m, (if j = k then p (x j) * f (x j) else p (x j)) := by
    intro x
    unfold prodMass
    rw [← Finset.mul_prod_erase Finset.univ (fun j => p (x j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = k then p (x j) * f (x j) else p (x j)) (Finset.mem_univ k)]
    have hk_eq : (if k = k then p (x k) * f (x k) else p (x k)) = p (x k) * f (x k) :=
      ite_eq_left rfl
    rw [hk_eq]
    have herase : ∏ j ∈ Finset.univ.erase k,
        (if j = k then p (x j) * f (x j) else p (x j)) =
        ∏ j ∈ Finset.univ.erase k, p (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      exact ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [herase]; ring
  let g : Fin m → α → ℝ := fun j a => if j = k then p a * f a else p a
  calc
    ∑ x : Fin m → α, prodMass p x * f (x k)
        = ∑ x : Fin m → α, ∏ j : Fin m, g j (x j) := by
          exact Finset.sum_congr rfl fun x _ => hrewrite x
    _ = ∏ j : Fin m, ∑ a : α, g j a := by
          rw [← Fintype.prod_sum g]
    _ = ∑ a : α, p a * f a := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ a : α, g j a) (Finset.mem_univ k)]
          have hk_eq : ∑ a : α, g k a = ∑ a : α, p a * f a := by
            refine Finset.sum_congr rfl fun a _ => by simp [g]
          rw [hk_eq]
          have hrest : ∏ j ∈ Finset.univ.erase k, ∑ a : α, g j a = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            simp [g, Finset.ne_of_mem_erase hj, hp]
          rw [hrest, mul_one]

/-- Exact density identity after integrating out the deleted coordinate:
`deletedLaw(x) = Q^{⊗ m}(x) * (1 + ∑_{k=1}^m ℓ(x_k) + m * KL(Q ‖ P))`. -/
theorem one_spare_marginal_density_eq
    (P Q : α → ℝ)
    (hQ_sum : ∑ a, Q a = 1)
    (x : Fin m → α) :
    let ℓ : α → ℝ := fun a => Real.log (P a / Q a)
    let D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
    oneSpareDeletedLaw P Q x = prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) := by
  dsimp only
  set ℓ : α → ℝ := fun a => Real.log (P a / Q a)
  set D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
  have hEℓ : ∑ a, Q a * ℓ a = -D := by
    dsimp [ℓ, D]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Real.log (P a / Q a) = -Real.log (Q a / P a) := by
      rw [← Real.log_inv, inv_div]
    rw [this]; ring
  unfold oneSpareDeletedLaw
  have hterm : ∀ i : Fin (m + 1),
      ∑ d : α,
        prodMass Q (i.insertNth d x) *
          projDelProb (fun j => ℓ ((i.insertNth d x : Fin (m + 1) → α) j)) i =
      prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) / (m + 1) := by
    intro i
    have hinner : ∀ d : α,
        prodMass Q (i.insertNth d x) *
          projDelProb (fun j => ℓ ((i.insertNth d x : Fin (m + 1) → α) j)) i =
        prodMass Q x / (m + 1) *
          (Q d * (1 + ∑ k, ℓ (x k)) - (m : ℝ) * (Q d * ℓ d)) := by
      intro d
      let y : Fin (m + 1) → α := i.insertNth d x
      have hprod : prodMass Q y = Q d * prodMass Q x := by
        unfold prodMass
        exact (Fin.prod_univ_succAbove (fun j => Q (y j)) i).trans (by
          simp [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove])
      have hsumℓ : ∑ j : Fin (m + 1), ℓ (y j) = ℓ d + ∑ k, ℓ (x k) := by
        exact (Fin.sum_univ_succAbove (fun j => ℓ (y j)) i).trans (by
          simp [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove])
      change prodMass Q y * projDelProb (fun j => ℓ (y j)) i = _
      rw [hprod]
      unfold projDelProb
      have hy_i : y i = d := by simp [y, Fin.insertNth_apply_same]
      rw [hsumℓ]
      dsimp only
      rw [hy_i]
      ring
    calc
      ∑ d : α, prodMass Q (i.insertNth d x) *
          projDelProb (fun j => ℓ ((i.insertNth d x : Fin (m + 1) → α) j)) i
          = ∑ d : α, prodMass Q x / (m + 1) *
              (Q d * (1 + ∑ k, ℓ (x k)) - (m : ℝ) * (Q d * ℓ d)) := by
            exact Finset.sum_congr rfl fun d _ => hinner d
      _ = prodMass Q x / (m + 1) *
            ((∑ d, Q d) * (1 + ∑ k, ℓ (x k)) - (m : ℝ) * (∑ d, Q d * ℓ d)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = prodMass Q x / (m + 1) * (1 * (1 + ∑ k, ℓ (x k)) - (m : ℝ) * (-D)) := by
            rw [hQ_sum, hEℓ]
      _ = prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) / (m + 1) := by ring
  calc
    ∑ i : Fin (m + 1), ∑ d : α,
        prodMass Q (i.insertNth d x) *
          projDelProb (fun j => ℓ ((i.insertNth d x : Fin (m + 1) → α) j)) i
        = ∑ _i : Fin (m + 1),
            prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) / (m + 1) := by
          exact Finset.sum_congr rfl fun i _ => hterm i
    _ = (m + 1 : ℝ) * (prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) / (m + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [Nat.cast_add, Nat.cast_one]
    _ = prodMass Q x * (1 + (∑ k, ℓ (x k)) + (m : ℝ) * D) := by
          exact mul_div_cancel₀ _ (by positivity)

/-- **Astra Theorem 5 (one-spare narrow-range deletion TV bound).**
Under log-ratio oscillation `≤ 1 / m`, the one-spare projected deletion law is a valid
probability distribution whose total variation distance from `P^{⊗ m}` is at most `m * KL(Q ‖ P)`. -/
theorem one_spare_tv_bound_finite
    (hm : 1 ≤ m)
    (P Q : α → ℝ)
    (hP_pos : ∀ a, 0 < P a)
    (hQ_pos : ∀ a, 0 < Q a)
    (hP_sum : ∑ a, P a = 1)
    (hQ_sum : ∑ a, Q a = 1)
    (hosc : ∀ a b, Real.log (P a / Q a) - Real.log (P b / Q b) ≤ 1 / (m : ℝ)) :
    let D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
    (∀ x : Fin m → α, 0 ≤ oneSpareDeletedLaw P Q x) ∧
    (∑ x : Fin m → α, oneSpareDeletedLaw P Q x = 1) ∧
    (1 / 2 : ℝ) * ∑ x : Fin m → α, |oneSpareDeletedLaw P Q x - prodMass P x| ≤ (m : ℝ) * D := by
  dsimp only
  set ℓ : α → ℝ := fun a => Real.log (P a / Q a)
  set D : ℝ := ∑ a, Q a * Real.log (Q a / P a)
  set S : (Fin m → α) → ℝ := fun x => ∑ k, ℓ (x k)
  have hnonneg : ∀ x : Fin m → α, 0 ≤ oneSpareDeletedLaw P Q x := by
    intro x
    unfold oneSpareDeletedLaw
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ => ?_
    refine mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun j _ => (hQ_pos _).le
    · exact projDelProb_nonneg hm (fun a b => hosc _ _) i
  have hD_nn : 0 ≤ D := by
    have hlog_le : ∀ a, Real.log (P a / Q a) ≤ P a / Q a - 1 := fun a => by
      have hexp : Real.log (P a / Q a) + 1 ≤ Real.exp (Real.log (P a / Q a)) :=
        Real.add_one_le_exp (Real.log (P a / Q a))
      rw [Real.exp_log (div_pos (hP_pos a) (hQ_pos a))] at hexp
      linarith
    have hneg_sum : ∑ a, Q a * Real.log (P a / Q a) ≤ 0 := by
      calc
        ∑ a, Q a * Real.log (P a / Q a)
            ≤ ∑ a, Q a * (P a / Q a - 1) :=
              Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (hlog_le a) (hQ_pos a).le
        _ = ∑ a, (P a - Q a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hne : Q a ≠ 0 := (hQ_pos a).ne'
              field_simp [hne]
        _ = (∑ a, P a) - (∑ a, Q a) := Finset.sum_sub_distrib P Q
        _ = 0 := by rw [hP_sum, hQ_sum, sub_self]
    have hEq : D = -∑ a, Q a * Real.log (P a / Q a) := by
      dsimp [D]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : Real.log (Q a / P a) = -Real.log (P a / Q a) := by
        rw [← Real.log_inv, inv_div]
      rw [this]; ring
    linarith
  have hEℓ : ∑ a, Q a * ℓ a = -D := by
    dsimp [ℓ, D]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Real.log (P a / Q a) = -Real.log (Q a / P a) := by
      rw [← Real.log_inv, inv_div]
    rw [this]; ring
  have hEQ_S : ∑ x : Fin m → α, prodMass Q x * S x = -(m : ℝ) * D := by
    calc
      ∑ x : Fin m → α, prodMass Q x * S x
          = ∑ x : Fin m → α, ∑ k : Fin m, prodMass Q x * ℓ (x k) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp [S]; rw [Finset.mul_sum]
      _ = ∑ k : Fin m, ∑ x : Fin m → α, prodMass Q x * ℓ (x k) := Finset.sum_comm
      _ = ∑ _k : Fin m, ∑ a : α, Q a * ℓ a := by
            refine Finset.sum_congr rfl fun k _ => sum_prodMass_mul_coord Q hQ_sum ℓ k
      _ = (m : ℝ) * (-D) := by
            rw [hEℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = -(m : ℝ) * D := by ring
  have hEQ_one : ∑ x : Fin m → α, prodMass Q x = 1 := sum_prodMass_eq_one Q hQ_sum m
  have hEP_one : ∑ x : Fin m → α, prodMass P x = 1 := sum_prodMass_eq_one P hP_sum m
  have hsum_one : ∑ x : Fin m → α, oneSpareDeletedLaw P Q x = 1 := by
    calc
      ∑ x : Fin m → α, oneSpareDeletedLaw P Q x
          = ∑ x : Fin m → α, prodMass Q x * (1 + S x + (m : ℝ) * D) := by
            refine Finset.sum_congr rfl fun x _ =>
              one_spare_marginal_density_eq P Q hQ_sum x
      _ = ∑ x : Fin m → α, (prodMass Q x + prodMass Q x * S x + prodMass Q x * ((m : ℝ) * D)) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x, prodMass Q x) + (∑ x, prodMass Q x * S x) +
            (∑ x, prodMass Q x) * ((m : ℝ) * D) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 1 + (-(m : ℝ) * D) + 1 * ((m : ℝ) * D) := by rw [hEQ_one, hEQ_S]
      _ = 1 := by ring
  have hexp_S : ∀ x : Fin m → α, prodMass Q x * Real.exp (S x) = prodMass P x := by
    intro x
    dsimp [S, ℓ]
    rw [Real.exp_sum]
    unfold prodMass
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.exp_log (div_pos (hP_pos (x k)) (hQ_pos (x k)))]
    exact mul_div_cancel₀ _ (hQ_pos (x k)).ne'
  have hpt_bound : ∀ x : Fin m → α,
      |oneSpareDeletedLaw P Q x - prodMass P x| ≤
        prodMass Q x * (Real.exp (S x) - 1 - S x) + prodMass Q x * ((m : ℝ) * D) := by
    intro x
    have hdens := one_spare_marginal_density_eq P Q hQ_sum x
    have hq_nn : 0 ≤ prodMass Q x := Finset.prod_nonneg fun k _ => (hQ_pos (x k)).le
    have hdiff : oneSpareDeletedLaw P Q x - prodMass P x =
        prodMass Q x * ((1 + S x - Real.exp (S x)) + (m : ℝ) * D) := by
      rw [hdens, ← hexp_S x]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hq_nn]
    have htri : |(1 + S x - Real.exp (S x)) + (m : ℝ) * D| ≤
        (Real.exp (S x) - 1 - S x) + (m : ℝ) * D := by
      have h1 : 0 ≤ Real.exp (S x) - 1 - S x := by linarith [Real.add_one_le_exp (S x)]
      have h2 : 0 ≤ (m : ℝ) * D := mul_nonneg (Nat.cast_nonneg m) hD_nn
      calc
        |(1 + S x - Real.exp (S x)) + (m : ℝ) * D|
            ≤ |1 + S x - Real.exp (S x)| + |(m : ℝ) * D| := abs_add_le _ _
        _ = (Real.exp (S x) - 1 - S x) + (m : ℝ) * D := by
            rw [abs_of_nonpos (by linarith), abs_of_nonneg h2]; ring
    calc
      prodMass Q x * |(1 + S x - Real.exp (S x)) + (m : ℝ) * D|
          ≤ prodMass Q x * ((Real.exp (S x) - 1 - S x) + (m : ℝ) * D) :=
            mul_le_mul_of_nonneg_left htri hq_nn
      _ = prodMass Q x * (Real.exp (S x) - 1 - S x) + prodMass Q x * ((m : ℝ) * D) := by ring
  have hsum_rem : ∑ x : Fin m → α, prodMass Q x * (Real.exp (S x) - 1 - S x) = (m : ℝ) * D := by
    have : ∀ x : Fin m → α,
        prodMass Q x * (Real.exp (S x) - 1 - S x) =
        prodMass P x - prodMass Q x - prodMass Q x * S x := fun x => by
      rw [← hexp_S x]; ring
    simp_rw [this, Finset.sum_sub_distrib]
    rw [hEP_one, hEQ_one, hEQ_S]
    ring
  have hsum_mD : ∑ x : Fin m → α, prodMass Q x * ((m : ℝ) * D) = (m : ℝ) * D := by
    rw [← Finset.sum_mul, hEQ_one, one_mul]
  refine ⟨hnonneg, hsum_one, ?_⟩
  calc
    (1 / 2 : ℝ) * ∑ x : Fin m → α, |oneSpareDeletedLaw P Q x - prodMass P x|
        ≤ (1 / 2 : ℝ) * ∑ x : Fin m → α,
            (prodMass Q x * (Real.exp (S x) - 1 - S x) + prodMass Q x * ((m : ℝ) * D)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_bound x) (by norm_num)
    _ = (1 / 2 : ℝ) * ((m : ℝ) * D + (m : ℝ) * D) := by
          rw [Finset.sum_add_distrib, hsum_rem, hsum_mD]
    _ = (m : ℝ) * D := by ring

end OneSpareFinite

/-! ### 3. Independent Rademacher Residual Validation (Astra Theorem 7) -/

/-- Map a Boolean vector to a `±1` Rademacher sign vector in `ℝ`. -/
def signVec {c : ℕ} (v : Fin c → Bool) (j : Fin c) : ℝ :=
  if v j then 1 else -1

/-- Flip coordinate `j₀` of a Boolean vector. -/
def toggle {c : ℕ} (j₀ : Fin c) (v : Fin c → Bool) : Fin c → Bool :=
  Function.update v j₀ (!v j₀)

private lemma toggle_involutive {c : ℕ} (j₀ : Fin c) : Function.Involutive (toggle j₀) := by
  intro v
  ext j
  unfold toggle
  by_cases h : j = j₀
  · subst h; simp
  · simp [h]

private lemma mulVec_sub_toggle {r c : ℕ} (E : Matrix (Fin r) (Fin c) ℝ)
    (i₀ : Fin r) (j₀ : Fin c) (v : Fin c → Bool) :
    (E *ᵥ signVec v) i₀ - (E *ᵥ signVec (toggle j₀ v)) i₀ =
      E i₀ j₀ * (signVec v j₀ - signVec (toggle j₀ v) j₀) := by
  change (∑ j : Fin c, E i₀ j * signVec v j) -
      (∑ j : Fin c, E i₀ j * signVec (toggle j₀ v) j) = _
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j₀]
  · ring
  · intro j _ hj
    simp [toggle, signVec, hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma abs_signVec_sub_toggle {c : ℕ} (j₀ : Fin c) (v : Fin c → Bool) :
    |signVec v j₀ - signVec (toggle j₀ v) j₀| = 2 := by
  unfold signVec toggle
  simp only [Function.update_self]
  cases v j₀ <;> norm_num

/-- **Astra Theorem 7 (single probe):**
If `E` has an entry with `|E i₀ j₀| > t ≥ 0`, then at most half of all `2^c` sign vectors
satisfy `‖E *ᵥ signVec v‖_∞ ≤ t`. -/
theorem rademacher_single_probe_miss_le_half {r c : ℕ}
    (E : Matrix (Fin r) (Fin c) ℝ) (t : ℝ)
    (hE : ∃ i₀ j₀, t < |E i₀ j₀|) :
    letI : DecidablePred (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t) :=
      Classical.decPred _
    ((Finset.univ.filter (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t)).card : ℝ) /
      (Fintype.card (Fin c → Bool) : ℝ) ≤ 1 / 2 := by
  let : DecidablePred (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t) :=
    Classical.decPred _
  obtain ⟨i₀, j₀, hgt⟩ := hE
  set pass := Finset.univ.filter (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t)
  set flipped := pass.image (toggle j₀)
  have hdisj : Disjoint pass flipped := by
    rw [Finset.disjoint_left]
    intro v hv hvf
    rcases Finset.mem_image.mp hvf with ⟨w, hw, hwv⟩
    have hw_eq : w = toggle j₀ v := by
      rw [← hwv, toggle_involutive j₀ w]
    have hv_ok : |(E *ᵥ signVec v) i₀| ≤ t := (Finset.mem_filter.mp hv).2 i₀
    have hw_ok : |(E *ᵥ signVec (toggle j₀ v)) i₀| ≤ t :=
      hw_eq ▸ (Finset.mem_filter.mp hw).2 i₀
    have hdiff_eq : |(E *ᵥ signVec v) i₀ - (E *ᵥ signVec (toggle j₀ v)) i₀| = 2 * |E i₀ j₀| := by
      rw [mulVec_sub_toggle E i₀ j₀ v, abs_mul, abs_signVec_sub_toggle j₀ v, mul_comm]
    have hdiff_le : |(E *ᵥ signVec v) i₀ - (E *ᵥ signVec (toggle j₀ v)) i₀| ≤ 2 * t := by
      calc
        |(E *ᵥ signVec v) i₀ - (E *ᵥ signVec (toggle j₀ v)) i₀|
            ≤ |(E *ᵥ signVec v) i₀| + |(E *ᵥ signVec (toggle j₀ v)) i₀| := abs_sub _ _
        _ ≤ t + t := add_le_add hv_ok hw_ok
        _ = 2 * t := by ring
    linarith
  have hcard_eq : flipped.card = pass.card :=
    Finset.card_image_of_injective pass (toggle_involutive j₀).injective
  have htwo_le : 2 * pass.card ≤ Fintype.card (Fin c → Bool) := by
    calc
      2 * pass.card = pass.card + flipped.card := by rw [hcard_eq]; ring
      _ = (pass ∪ flipped).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin c → Bool)).card :=
        Finset.card_le_univ _
      _ = Fintype.card (Fin c → Bool) := Finset.card_univ
  have htot_pos : (0 : ℝ) < Fintype.card (Fin c → Bool) := by
    exact_mod_cast Fintype.card_pos (α := Fin c → Bool)
  rw [div_le_div_iff₀ htot_pos (by norm_num : (0 : ℝ) < 2)]
  have htwo_r : 2 * (pass.card : ℝ) ≤ (Fintype.card (Fin c → Bool) : ℝ) := by
    exact_mod_cast htwo_le
  linarith

/-- **Astra Theorem 7 (`j₀` independent probes):**
If `E` has an entry with `|E i₀ j₀| > t`, then the fraction of `j₀`-tuples of sign vectors
where all `j₀` probes satisfy `‖E *ᵥ signVec (vs k)‖_∞ ≤ t` is at most `(1 / 2) ^ j₀`. -/
theorem rademacher_j_probes_miss_le_pow_half {r c j₀ : ℕ}
    (E : Matrix (Fin r) (Fin c) ℝ) (t : ℝ)
    (hE : ∃ i₀ j₀, t < |E i₀ j₀|) :
    letI : DecidablePred (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t) := Classical.decPred _
    ((Finset.univ.filter (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t)).card : ℝ) /
      (Fintype.card (Fin j₀ → Fin c → Bool) : ℝ) ≤ (1 / 2 : ℝ) ^ j₀ := by
  let : DecidablePred (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t) :=
    Classical.decPred _
  let : DecidablePred (fun vs : Fin j₀ → Fin c → Bool =>
      ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t) := Classical.decPred _
  set pass := Finset.univ.filter (fun v : Fin c → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ t)
  have hfilter_eq :
      Finset.univ.filter (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t) =
      Fintype.piFinset (fun _ : Fin j₀ => pass) := by
    ext vs
    simp [Fintype.mem_piFinset, pass]
  have hcard_num :
      (Finset.univ.filter (fun vs : Fin j₀ → Fin c → Bool =>
        ∀ k i, |(E *ᵥ signVec (vs k)) i| ≤ t)).card = pass.card ^ j₀ := by
    rw [hfilter_eq, Fintype.card_piFinset_const]
  have hcard_den :
      Fintype.card (Fin j₀ → Fin c → Bool) = Fintype.card (Fin c → Bool) ^ j₀ := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard_num, hcard_den, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) (rademacher_single_probe_miss_le_half E t hE) j₀

/-- **Astra Theorem 7 (tightness witness):**
For `E = !![1, 1]` and `t = 0`, the exact miss fraction is `1 / 2`. -/
theorem rademacher_tightness_witness :
    let E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    letI : DecidablePred (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0) :=
      Classical.decPred _
    (∃ i₀ j₀, (0 : ℝ) < |E i₀ j₀|) ∧
    ((Finset.univ.filter (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0)).card : ℝ) /
      (Fintype.card (Fin 2 → Bool) : ℝ) = 1 / 2 := by
  dsimp only
  let E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let : DecidablePred (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0) :=
    Classical.decPred _
  constructor
  · refine ⟨0, 0, ?_⟩
    simp
  · have hpass_eq :
        Finset.univ.filter (fun v : Fin 2 → Bool => ∀ i, |(E *ᵥ signVec v) i| ≤ 0) =
        {![true, false], ![false, true]} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hv_eq : v = ![v 0, v 1] := by
        ext j; fin_cases j <;> rfl
      constructor
      · intro h
        have h0 : |(E *ᵥ signVec v) 0| ≤ 0 := h 0
        have heval : (E *ᵥ signVec v) 0 = signVec v 0 + signVec v 1 := by
          simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [heval] at h0
        rw [hv_eq]
        cases h0b : v 0 <;> cases h1b : v 1
        · simp [signVec, h0b, h1b] at h0
        · right; rfl
        · left; rfl
        · simp [signVec, h0b, h1b] at h0
      · intro hv i
        fin_cases i
        rcases hv with rfl | rfl <;>
          simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, signVec]
    have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; have := congr_fun h 0; simp at this
    rw [hpass_eq, Finset.card_pair hne]
    have hden : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hden]
    norm_num

end Cascade.Certificates.SharpTruncatedTvV06

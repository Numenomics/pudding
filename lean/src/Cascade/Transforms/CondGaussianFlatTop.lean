import Cascade.Transforms.ProgramFastReverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# C² Flat-Top Saturation Map for `CondGaussianTransport` (`CondGaussianFlatTop`)

This module formalizes the `C^2` flat-top saturation map `CondGaussianTransport::smooth_t`
introduced in `Numenomics/numenomics#159`:

Given a positive bound `B > 0` (`bound_t = (26 * ln 2) / (2 * k)`), let
`lin = (3/4) * B` and `wing = (1/4) * B = B - lin`. Define:

```text
flatTop B t =
  t                                            if |t| ≤ (3/4) B
  (3/4) B + (1/4) B * tanh((t - (3/4) B) / ((1/4) B))    if t > (3/4) B
  -((3/4) B + (1/4) B * tanh((-t - (3/4) B) / ((1/4) B))) if t < -(3/4) B
```

We prove:
1. **Exact core identity & symmetry:** `flatTop B t = t` identically on `|t| ≤ (3/4) B`,
   `flatTop B 0 = 0`, odd symmetry `flatTop B (-t) = -flatTop B t`, even first derivative,
   and odd second derivative.
2. **Strict saturation & exponent bound:** `|flatTop B t| < B` for all `t : ℝ`, hence for
   `B = (26 * ln 2) / (2 * k)` (`k > 0`), `|2 * k * flatTop B t| < 26 * ln 2` and
   `(2 : ℝ)⁻¹ ^ 26 < exp (-2 * k * flatTop B t) < 2 ^ 26`.
3. **Global `C^2` smoothness:** `HasDerivAt (flatTop B) (flatTopDeriv B t) t` and
   `HasDerivAt (flatTopDeriv B) (flatTopDeriv2 B t) t` for every `t : ℝ` (including exact
   junction matching `flatTopDeriv B (±(3/4) B) = 1` and `flatTopDeriv2 B (±(3/4) B) = 0`),
   plus `Continuous (flatTopDeriv2 B)`.
4. **Diffeomorphism & Lipschitz contraction:** `0 < flatTopDeriv B t ≤ 1`, global strict
   monotonicity, injectivity, 1-Lipschitz bound, and an explicit inverse `flatTopInv B`
   establishing a bijection `ℝ ↔ (-B, B)`.
5. **Typical-set distortion elimination:** `t - flatTop B t = 0` and
   `exp (t - flatTop B t) = 1` on `|t| ≤ (3/4) B`, contrasted with bare `B * tanh (t / B)`
   which strictly satisfies `B * tanh (t / B) < t` and `1 < exp (t - B * tanh (t / B))`
   for every `t > 0` (explaining the funnel-neck variance inflation fixed by `#159`).
6. **Pullback chain rule:** Exact derivative of the conditional Gaussian log-precision
   `-2 * k * flatTop B t`, reducing to constant `-2 * k` throughout the linear core.
-/

noncomputable section

namespace Cascade.Transforms.CondGaussianFlatTop

open Cascade.Transforms.ProgramFastReverse

/-! ## Definitions -/

/-- Positive saturation wing `(3/4) B + (1/4) B * tanh((t - (3/4) B) / ((1/4) B))`. -/
def posWing (B t : ℝ) : ℝ :=
  (3 / 4) * B + (1 / 4) * B * Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))

/-- Derivative of the positive saturation wing: `sech²((t - (3/4) B) / ((1/4) B))`. -/
def posWingDeriv (B t : ℝ) : ℝ :=
  1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2

/-- Second derivative of the positive saturation wing. -/
def posWingDeriv2 (B t : ℝ) : ℝ :=
  -2 * Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B)) *
    (1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) / ((1 / 4) * B)

/-- `C^2` flat-top saturation map `CondGaussianTransport::smooth_t`. -/
def flatTop (B t : ℝ) : ℝ :=
  if |t| ≤ (3 / 4) * B then t
  else if 0 ≤ t then posWing B t
  else -posWing B (-t)

/-- First derivative `d(flatTop B t)/dt`. -/
def flatTopDeriv (B t : ℝ) : ℝ :=
  if |t| ≤ (3 / 4) * B then 1
  else 1 - (Real.tanh ((|t| - (3 / 4) * B) / ((1 / 4) * B))) ^ 2

/-- Second derivative `d²(flatTop B t)/dt²`. -/
def flatTopDeriv2 (B t : ℝ) : ℝ :=
  if |t| ≤ (3 / 4) * B then 0
  else if 0 ≤ t then posWingDeriv2 B t
  else -posWingDeriv2 B (-t)

/-- Explicit inverse of `flatTop B` on `(-B, B)`. -/
def flatTopInv (B y : ℝ) : ℝ :=
  if |y| ≤ (3 / 4) * B then y
  else
    let s := (|y| - (3 / 4) * B) / ((1 / 4) * B)
    let mag := (3 / 4) * B + (1 / 4) * B * ((1 / 2) * Real.log ((1 + s) / (1 - s)))
    if 0 ≤ y then mag else -mag

/-! ## 1. Core Identity, Symmetry, and Branch Formulas -/

/-- On the linear core `|t| ≤ (3/4) B`, `flatTop B` is the exact identity. -/
theorem flatTop_eq_id_of_abs_le {B t : ℝ} (h : |t| ≤ (3 / 4) * B) :
    flatTop B t = t := by
  simp [flatTop, h]

/-- `flatTop B 0 = 0` for `B ≥ 0`. -/
theorem flatTop_zero {B : ℝ} (hB : 0 ≤ B) : flatTop B 0 = 0 := by
  apply flatTop_eq_id_of_abs_le
  simp; linarith

/-- Odd symmetry: `flatTop B (-t) = -flatTop B t` for `B ≥ 0`. -/
theorem flatTop_neg {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : flatTop B (-t) = -flatTop B t := by
  unfold flatTop
  rw [abs_neg]
  by_cases h : |t| ≤ (3 / 4) * B
  · simp [h]
  · simp only [h, ↓reduceIte]
    have ht_ne : t ≠ 0 := by
      intro ht0; subst ht0; simp at h; linarith
    by_cases ht : 0 ≤ t
    · have hnt : ¬(0 ≤ -t) := by linarith [lt_of_le_of_ne ht ht_ne.symm]
      simp [ht, hnt]
    · have hnt : 0 ≤ -t := by linarith
      simp [ht, hnt]

/-- Even symmetry of the first derivative: `flatTopDeriv B (-t) = flatTopDeriv B t`. -/
theorem flatTopDeriv_neg (B t : ℝ) : flatTopDeriv B (-t) = flatTopDeriv B t := by
  simp [flatTopDeriv, abs_neg]

/-- Odd symmetry of the second derivative: `flatTopDeriv2 B (-t) = -flatTopDeriv2 B t` for `B ≥ 0`. -/
theorem flatTopDeriv2_neg {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    flatTopDeriv2 B (-t) = -flatTopDeriv2 B t := by
  unfold flatTopDeriv2
  rw [abs_neg]
  by_cases h : |t| ≤ (3 / 4) * B
  · simp [h]
  · simp only [h, ↓reduceIte]
    have ht_ne : t ≠ 0 := by
      intro ht0; subst ht0; simp at h; linarith
    by_cases ht : 0 ≤ t
    · have hnt : ¬(0 ≤ -t) := by linarith [lt_of_le_of_ne ht ht_ne.symm]
      simp [ht, hnt]
    · have hnt : 0 ≤ -t := by linarith
      simp [ht, hnt]

/-- On `t ≥ (3/4) B`, `flatTop B t` agrees everywhere with `posWing B t` (including at the junction). -/
theorem flatTop_eq_posWing {B t : ℝ} (hB : 0 < B) (ht : (3 / 4) * B ≤ t) :
    flatTop B t = posWing B t := by
  have ht0 : 0 ≤ t := by linarith
  have habs : |t| = t := abs_of_nonneg ht0
  unfold flatTop
  rw [habs]
  by_cases heq : t ≤ (3 / 4) * B
  · have hteq : t = (3 / 4) * B := le_antisymm heq ht
    subst hteq
    simp [posWing]
  · simp [heq, ht0]

/-- On `t ≥ (3/4) B`, `flatTopDeriv B t` agrees everywhere with `posWingDeriv B t`. -/
theorem flatTopDeriv_eq_posWingDeriv {B t : ℝ} (hB : 0 < B) (ht : (3 / 4) * B ≤ t) :
    flatTopDeriv B t = posWingDeriv B t := by
  have ht0 : 0 ≤ t := by linarith
  have habs : |t| = t := abs_of_nonneg ht0
  unfold flatTopDeriv posWingDeriv
  rw [habs]
  by_cases heq : t ≤ (3 / 4) * B
  · have hteq : t = (3 / 4) * B := le_antisymm heq ht
    subst hteq
    simp
  · simp [heq]

/-- On `t ≥ (3/4) B`, `flatTopDeriv2 B t` agrees everywhere with `posWingDeriv2 B t`. -/
theorem flatTopDeriv2_eq_posWingDeriv2 {B t : ℝ} (hB : 0 < B) (ht : (3 / 4) * B ≤ t) :
    flatTopDeriv2 B t = posWingDeriv2 B t := by
  have ht0 : 0 ≤ t := by linarith
  have habs : |t| = t := abs_of_nonneg ht0
  unfold flatTopDeriv2 posWingDeriv2
  rw [habs]
  by_cases heq : t ≤ (3 / 4) * B
  · have hteq : t = (3 / 4) * B := le_antisymm heq ht
    subst hteq
    simp
  · simp [heq, ht0]

/-- Exact junction values at `t = ±(3/4) B`. -/
theorem flatTop_at_junctions {B : ℝ} (hB : 0 < B) :
    flatTop B ((3 / 4) * B) = (3 / 4) * B ∧
    flatTop B (-((3 / 4) * B)) = -((3 / 4) * B) ∧
    flatTopDeriv B ((3 / 4) * B) = 1 ∧
    flatTopDeriv B (-((3 / 4) * B)) = 1 ∧
    flatTopDeriv2 B ((3 / 4) * B) = 0 ∧
    flatTopDeriv2 B (-((3 / 4) * B)) = 0 := by
  have hnn : 0 ≤ (3 / 4) * B := by linarith
  have habs : |(3 / 4) * B| = (3 / 4) * B := abs_of_nonneg hnn
  have habsn : |-((3 / 4) * B)| = (3 / 4) * B := by rw [abs_neg, habs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [flatTop, flatTopDeriv, flatTopDeriv2, habs, habsn]

/-! ## 2. Strict Saturation Bound and Exponent Safety (`|2 k t_tilde| < 26 ln 2`) -/

/-- `tanh x > 0` for `x > 0`. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [tanh_eq_exp_neg_two]
  have he : Real.exp (-2 * x) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden : 0 < 1 + Real.exp (-2 * x) := by linarith [Real.exp_pos (-2 * x)]
  exact div_pos (by linarith) hden

/-- Strict global saturation bound: `|flatTop B t| < B` for all `t : ℝ` whenever `B > 0`. -/
theorem abs_flatTop_lt {B : ℝ} (hB : 0 < B) (t : ℝ) : |flatTop B t| < B := by
  unfold flatTop
  by_cases h : |t| ≤ (3 / 4) * B
  · simp only [h, ↓reduceIte]
    linarith
  · simp only [h, ↓reduceIte]
    have hwing : 0 < (1 / 4) * B := by linarith
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, posWing]
      have harg : 0 < (t - (3 / 4) * B) / ((1 / 4) * B) := by
        have : (3 / 4) * B < t := by rw [abs_of_nonneg ht] at h; linarith
        exact div_pos (by linarith) hwing
      have hth_pos : 0 < Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B)) :=
        tanh_pos_of_pos harg
      have hth_lt : Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B)) < 1 :=
        (abs_lt.mp (tanh_abs_lt_one _)).2
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    · simp only [ht, ↓reduceIte, posWing, abs_neg]
      have harg : 0 < (-t - (3 / 4) * B) / ((1 / 4) * B) := by
        have : (3 / 4) * B < -t := by rw [abs_of_neg (by linarith)] at h; linarith
        exact div_pos (by linarith) hwing
      have hth_pos : 0 < Real.tanh ((-t - (3 / 4) * B) / ((1 / 4) * B)) :=
        tanh_pos_of_pos harg
      have hth_lt : Real.tanh ((-t - (3 / 4) * B) / ((1 / 4) * B)) < 1 :=
        (abs_lt.mp (tanh_abs_lt_one _)).2
      rw [abs_of_pos (by nlinarith)]
      nlinarith

/-- Exponent bound: with `B = M / (2 k)` (`k > 0`, `M > 0`), `|2 k flatTop B t| < M`. -/
theorem abs_two_k_flatTop_lt {k M : ℝ} (hk : 0 < k) (hM : 0 < M) (t : ℝ) :
    |2 * k * flatTop (M / (2 * k)) t| < M := by
  have h2k : 0 < 2 * k := by linarith
  have hB : 0 < M / (2 * k) := div_pos hM h2k
  rw [abs_mul, abs_of_pos h2k]
  have hlt := abs_flatTop_lt hB t
  calc (2 * k) * |flatTop (M / (2 * k)) t|
      < (2 * k) * (M / (2 * k)) := mul_lt_mul_of_pos_left hlt h2k
    _ = M := mul_div_cancel₀ M h2k.ne'

/-- Exact `COND_GAUSS_MAX_EXPONENT = 26 * ln 2` precision ratio bound:
`2⁻¹ ^ 26 < exp (-2 k flatTop B t) < 2 ^ 26` for `B = (26 * ln 2) / (2 k)`. -/
theorem exp_neg_two_k_flatTop_bounds {k : ℝ} (hk : 0 < k) (t : ℝ) :
    (2 : ℝ)⁻¹ ^ (26 : ℕ) < Real.exp (-2 * k * flatTop (26 * Real.log 2 / (2 * k)) t) ∧
    Real.exp (-2 * k * flatTop (26 * Real.log 2 / (2 * k)) t) < (2 : ℝ) ^ (26 : ℕ) := by
  have hM : 0 < 26 * Real.log 2 := by positivity
  have hlt := abs_two_k_flatTop_lt hk hM t
  rw [abs_lt] at hlt
  have h26 : Real.exp (26 * Real.log 2) = (2 : ℝ) ^ (26 : ℕ) := by
    rw [show (26 : ℝ) * Real.log 2 = ((26 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hneg26 : Real.exp (-(26 * Real.log 2)) = (2 : ℝ)⁻¹ ^ (26 : ℕ) := by
    rw [Real.exp_neg, h26, inv_pow]
  constructor
  · rw [← hneg26, Real.exp_lt_exp]
    linarith [hlt.2]
  · rw [← h26, Real.exp_lt_exp]
    linarith [hlt.1]

/-! ## 3. Global `C^2` Smoothness -/

/-- Exact derivative of the positive saturation wing everywhere on `ℝ`. -/
theorem hasDerivAt_posWing {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (posWing B) (posWingDeriv B t) t := by
  have hw : (1 / 4) * B ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => (x - (3 / 4) * B) / ((1 / 4) * B))
      (1 / ((1 / 4) * B)) t := by
    simpa using ((hasDerivAt_id t).sub_const ((3 / 4) * B)).div_const ((1 / 4) * B)
  have htanh : HasDerivAt (fun x : ℝ => Real.tanh ((x - (3 / 4) * B) / ((1 / 4) * B)))
      ((1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) * (1 / ((1 / 4) * B))) t :=
    (hasDerivAt_tanh _).comp t hlin
  have hscaled := htanh.const_mul ((1 / 4) * B)
  have hadd := hscaled.const_add ((3 / 4) * B)
  have hd : (1 / 4) * B * ((1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) *
      (1 / ((1 / 4) * B))) = posWingDeriv B t := by
    unfold posWingDeriv
    field_simp [hw]
  rw [hd] at hadd
  exact hadd

/-- Exact second derivative of the positive saturation wing everywhere on `ℝ`. -/
theorem hasDerivAt_posWingDeriv {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (posWingDeriv B) (posWingDeriv2 B t) t := by
  have hw : (1 / 4) * B ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => (x - (3 / 4) * B) / ((1 / 4) * B))
      (1 / ((1 / 4) * B)) t := by
    simpa using ((hasDerivAt_id t).sub_const ((3 / 4) * B)).div_const ((1 / 4) * B)
  have htanh : HasDerivAt (fun x : ℝ => Real.tanh ((x - (3 / 4) * B) / ((1 / 4) * B)))
      ((1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) * (1 / ((1 / 4) * B))) t :=
    (hasDerivAt_tanh _).comp t hlin
  have hsq : HasDerivAt (fun x : ℝ => (Real.tanh ((x - (3 / 4) * B) / ((1 / 4) * B))) ^ 2)
      (2 * (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ (2 - 1) *
        ((1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) * (1 / ((1 / 4) * B)))) t :=
    htanh.pow 2
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hsq
  have hfun : (fun x : ℝ => (1 : ℝ) - (Real.tanh ((x - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) =
      posWingDeriv B := rfl
  have hd : 0 - 2 * (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ (2 - 1) *
      ((1 - (Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B))) ^ 2) * (1 / ((1 / 4) * B))) =
      posWingDeriv2 B t := by
    unfold posWingDeriv2
    simp only [Nat.reduceSub, pow_one, zero_sub]
    field_simp [hw]
  rw [hd] at hsub
  exact hsub

private theorem hasDerivAt_flatTop_nonneg {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (flatTop B) (flatTopDeriv B t) t := by
  by_cases hlt : t < (3 / 4) * B
  · have hmem : Set.Ioo (-((3 / 4) * B)) ((3 / 4) * B) ∈ nhds t :=
      Ioo_mem_nhds (by linarith) hlt
    have heq : flatTop B =ᶠ[nhds t] id := by
      filter_upwards [hmem] with x hx
      exact flatTop_eq_id_of_abs_le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    have hderiv : flatTopDeriv B t = 1 := by
      unfold flatTopDeriv; rw [abs_of_nonneg ht]; simp [hlt.le]
    rw [hderiv]
    exact (hasDerivAt_id t).congr_of_eventuallyEq heq
  · by_cases hgt : (3 / 4) * B < t
    · have hmem : Set.Ioi ((3 / 4) * B) ∈ nhds t := Ioi_mem_nhds hgt
      have heq : flatTop B =ᶠ[nhds t] posWing B := by
        filter_upwards [hmem] with x hx
        exact flatTop_eq_posWing hB hx.le
      rw [flatTopDeriv_eq_posWingDeriv hB hgt.le]
      exact (hasDerivAt_posWing hB t).congr_of_eventuallyEq heq
    · have hteq : t = (3 / 4) * B := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hteq
      have hderiv : flatTopDeriv B ((3 / 4) * B) = 1 := (flatTop_at_junctions hB).2.2.1
      rw [hderiv]
      have hleft : HasDerivWithinAt (flatTop B) 1 (Set.Iic ((3 / 4) * B)) ((3 / 4) * B) := by
        have hmem : Set.Ioi (-((3 / 4) * B)) ∈ nhds ((3 / 4) * B) := Ioi_mem_nhds (by linarith)
        have heq : flatTop B =ᶠ[nhdsWithin ((3 / 4) * B) (Set.Iic ((3 / 4) * B))] id := by
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx1 hx2
          exact flatTop_eq_id_of_abs_le (abs_le.mpr ⟨hx1.le, hx2⟩)
        exact (hasDerivAt_id ((3 / 4) * B)).hasDerivWithinAt.congr_of_eventuallyEq heq
          (flatTop_at_junctions hB).1
      have hright : HasDerivWithinAt (flatTop B) 1 (Set.Ici ((3 / 4) * B)) ((3 / 4) * B) := by
        have hp : HasDerivWithinAt (posWing B) 1 (Set.Ici ((3 / 4) * B)) ((3 / 4) * B) := by
          have h0 := (hasDerivAt_posWing hB ((3 / 4) * B)).hasDerivWithinAt
            (s := Set.Ici ((3 / 4) * B))
          simpa [posWingDeriv] using h0
        refine hp.congr (fun x hx => flatTop_eq_posWing hB hx) ?_
        exact flatTop_eq_posWing hB le_rfl
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Global `C^1` differentiability: `HasDerivAt (flatTop B) (flatTopDeriv B t) t` for all `t : ℝ`. -/
theorem hasDerivAt_flatTop {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (flatTop B) (flatTopDeriv B t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_flatTop_nonneg hB ht
  · have hpos := hasDerivAt_flatTop_nonneg hB (t := -t) (by linarith)
    have hcomp := (hpos.comp t (hasDerivAt_id t).neg).neg
    have hfun : (-(flatTop B ∘ Neg.neg)) = flatTop B := by
      funext x
      simp only [Pi.neg_apply, Function.comp_apply]
      rw [flatTop_neg hB.le, neg_neg]
    rw [hfun] at hcomp
    convert hcomp using 1
    rw [flatTopDeriv_neg]
    ring

private theorem hasDerivAt_flatTopDeriv_nonneg {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (flatTopDeriv B) (flatTopDeriv2 B t) t := by
  by_cases hlt : t < (3 / 4) * B
  · have hmem : Set.Ioo (-((3 / 4) * B)) ((3 / 4) * B) ∈ nhds t :=
      Ioo_mem_nhds (by linarith) hlt
    have heq : flatTopDeriv B =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [hmem] with x hx
      unfold flatTopDeriv
      simp [abs_le.mpr ⟨hx.1.le, hx.2.le⟩]
    have hd2 : flatTopDeriv2 B t = 0 := by
      unfold flatTopDeriv2; rw [abs_of_nonneg ht]; simp [hlt.le]
    rw [hd2]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
  · by_cases hgt : (3 / 4) * B < t
    · have hmem : Set.Ioi ((3 / 4) * B) ∈ nhds t := Ioi_mem_nhds hgt
      have heq : flatTopDeriv B =ᶠ[nhds t] posWingDeriv B := by
        filter_upwards [hmem] with x hx
        exact flatTopDeriv_eq_posWingDeriv hB hx.le
      rw [flatTopDeriv2_eq_posWingDeriv2 hB hgt.le]
      exact (hasDerivAt_posWingDeriv hB t).congr_of_eventuallyEq heq
    · have hteq : t = (3 / 4) * B := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hteq
      have hd2 : flatTopDeriv2 B ((3 / 4) * B) = 0 := (flatTop_at_junctions hB).2.2.2.2.1
      rw [hd2]
      have hleft : HasDerivWithinAt (flatTopDeriv B) 0 (Set.Iic ((3 / 4) * B)) ((3 / 4) * B) := by
        have hmem : Set.Ioi (-((3 / 4) * B)) ∈ nhds ((3 / 4) * B) := Ioi_mem_nhds (by linarith)
        have heq : flatTopDeriv B =ᶠ[nhdsWithin ((3 / 4) * B) (Set.Iic ((3 / 4) * B))]
            fun _ => (1 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx1 hx2
          unfold flatTopDeriv
          simp [abs_le.mpr ⟨(Set.mem_Ioi.mp hx1).le, Set.mem_Iic.mp hx2⟩]
        exact (hasDerivAt_const ((3 / 4) * B) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq heq
          (flatTop_at_junctions hB).2.2.1
      have hright : HasDerivWithinAt (flatTopDeriv B) 0 (Set.Ici ((3 / 4) * B)) ((3 / 4) * B) := by
        have hp : HasDerivWithinAt (posWingDeriv B) 0 (Set.Ici ((3 / 4) * B)) ((3 / 4) * B) := by
          have h0 := (hasDerivAt_posWingDeriv hB ((3 / 4) * B)).hasDerivWithinAt
            (s := Set.Ici ((3 / 4) * B))
          simpa [posWingDeriv2] using h0
        refine hp.congr (fun x hx => flatTopDeriv_eq_posWingDeriv hB hx) ?_
        exact flatTopDeriv_eq_posWingDeriv hB le_rfl
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Global `C^2` differentiability: `HasDerivAt (flatTopDeriv B) (flatTopDeriv2 B t) t` for all `t : ℝ`. -/
theorem hasDerivAt_flatTopDeriv {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (flatTopDeriv B) (flatTopDeriv2 B t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_flatTopDeriv_nonneg hB ht
  · have hpos := hasDerivAt_flatTopDeriv_nonneg hB (t := -t) (by linarith)
    have hcomp := hpos.comp t (hasDerivAt_id t).neg
    have hfun : (flatTopDeriv B ∘ Neg.neg) = flatTopDeriv B := by
      funext x
      simp only [Function.comp_apply]
      exact flatTopDeriv_neg B x
    rw [hfun] at hcomp
    convert hcomp using 1
    rw [flatTopDeriv2_neg hB.le]
    ring

/-- The second derivative `flatTopDeriv2 B` is globally continuous on `ℝ` (confirming true `C^2`). -/
theorem continuous_flatTopDeriv2 {B : ℝ} (hB : 0 < B) : Continuous (flatTopDeriv2 B) := by
  have hpw_cont : Continuous (posWingDeriv2 B) := by
    unfold posWingDeriv2
    have htanh_cont : Continuous (fun x : ℝ => Real.tanh ((x - (3 / 4) * B) / ((1 / 4) * B))) := by
      have harg : Continuous (fun x : ℝ => (x - (3 / 4) * B) / ((1 / 4) * B)) :=
        (continuous_id.sub continuous_const).div_const _
      have ht : Continuous Real.tanh := by
        have : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y := by
          funext y; exact Real.tanh_eq_sinh_div_cosh y
        rw [this]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
      exact ht.comp harg
    fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hlt : |t| < (3 / 4) * B
  · have hmem : Set.Ioo (-((3 / 4) * B)) ((3 / 4) * B) ∈ nhds t :=
      Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have heq : flatTopDeriv2 B =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with x hx
      unfold flatTopDeriv2
      simp [abs_le.mpr ⟨hx.1.le, hx.2.le⟩]
    exact continuousAt_const.congr heq.symm
  · by_cases hgt : (3 / 4) * B < |t|
    · by_cases ht0 : 0 ≤ t
      · have hpos : (3 / 4) * B < t := by rwa [abs_of_nonneg ht0] at hgt
        have hmem : Set.Ioi ((3 / 4) * B) ∈ nhds t := Ioi_mem_nhds hpos
        have heq : flatTopDeriv2 B =ᶠ[nhds t] posWingDeriv2 B := by
          filter_upwards [hmem] with x hx
          exact flatTopDeriv2_eq_posWingDeriv2 hB hx.le
        exact hpw_cont.continuousAt.congr heq.symm
      · have hneg : t < -((3 / 4) * B) := by
          rw [abs_of_neg (by linarith)] at hgt; linarith
        have hmem : Set.Iio (-((3 / 4) * B)) ∈ nhds t := Iio_mem_nhds hneg
        have heq : flatTopDeriv2 B =ᶠ[nhds t] fun x => -posWingDeriv2 B (-x) := by
          filter_upwards [hmem] with x hx
          have hx' : x < -((3 / 4) * B) := Set.mem_Iio.mp hx
          have hneg2 := flatTopDeriv2_neg hB.le x
          have hpw2 := flatTopDeriv2_eq_posWingDeriv2 hB (t := -x) (by linarith)
          linarith
        exact (hpw_cont.comp continuous_neg).neg.continuousAt.congr heq.symm
    · have habseq : |t| = (3 / 4) * B := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rcases eq_or_eq_neg_of_abs_eq habseq with rfl | rfl
      · -- Right junction `t = (3/4) B`
        have hval : flatTopDeriv2 B ((3 / 4) * B) = 0 := (flatTop_at_junctions hB).2.2.2.2.1
        have hleft : ContinuousWithinAt (flatTopDeriv2 B) (Set.Iic ((3 / 4) * B)) ((3 / 4) * B) := by
          have hmem : Set.Ioi (-((3 / 4) * B)) ∈ nhds ((3 / 4) * B) := Ioi_mem_nhds (by linarith)
          have heq : flatTopDeriv2 B =ᶠ[nhdsWithin ((3 / 4) * B) (Set.Iic ((3 / 4) * B))]
              fun _ => (0 : ℝ) := by
            filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx1 hx2
            unfold flatTopDeriv2
            simp [abs_le.mpr ⟨(Set.mem_Ioi.mp hx1).le, Set.mem_Iic.mp hx2⟩]
          exact continuousWithinAt_const.congr_of_eventuallyEq heq hval
        have hright : ContinuousWithinAt (flatTopDeriv2 B) (Set.Ici ((3 / 4) * B)) ((3 / 4) * B) := by
          exact hpw_cont.continuousWithinAt.congr
            (fun x hx => flatTopDeriv2_eq_posWingDeriv2 hB hx)
            (flatTopDeriv2_eq_posWingDeriv2 hB le_rfl)
        exact continuousAt_iff_continuous_left'_right'.mpr
          ⟨hleft.mono Set.Iio_subset_Iic_self, hright.mono Set.Ioi_subset_Ici_self⟩
      · -- Left junction `t = -(3/4) B`
        have hval : flatTopDeriv2 B (-((3 / 4) * B)) = 0 := (flatTop_at_junctions hB).2.2.2.2.2
        have hright : ContinuousWithinAt (flatTopDeriv2 B) (Set.Ici (-((3 / 4) * B)))
            (-((3 / 4) * B)) := by
          have hmem : Set.Iio ((3 / 4) * B) ∈ nhds (-((3 / 4) * B)) := Iio_mem_nhds (by linarith)
          have heq : flatTopDeriv2 B =ᶠ[nhdsWithin (-((3 / 4) * B)) (Set.Ici (-((3 / 4) * B)))]
              fun _ => (0 : ℝ) := by
            filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx1 hx2
            unfold flatTopDeriv2
            simp [abs_le.mpr ⟨Set.mem_Ici.mp hx2, (Set.mem_Iio.mp hx1).le⟩]
          exact continuousWithinAt_const.congr_of_eventuallyEq heq hval
        have hleft : ContinuousWithinAt (flatTopDeriv2 B) (Set.Iic (-((3 / 4) * B)))
            (-((3 / 4) * B)) := by
          have hc : ContinuousWithinAt (fun x : ℝ => -posWingDeriv2 B (-x))
              (Set.Iic (-((3 / 4) * B))) (-((3 / 4) * B)) :=
            (hpw_cont.comp continuous_neg).neg.continuousWithinAt
          refine hc.congr (fun x hx => ?_) ?_
          · have hx' : x ≤ -((3 / 4) * B) := Set.mem_Iic.mp hx
            have hneg2 := flatTopDeriv2_neg hB.le x
            have hpw2 := flatTopDeriv2_eq_posWingDeriv2 hB (t := -x) (by linarith)
            linarith
          · rw [hval]; simp [posWingDeriv2]
        exact continuousAt_iff_continuous_left'_right'.mpr
          ⟨hleft.mono Set.Iio_subset_Iic_self, hright.mono Set.Ioi_subset_Ici_self⟩

/-! ## 4. Derivative Bounds, Strict Monotonicity, 1-Lipschitz, and Exact Inverse -/

/-- The derivative `flatTopDeriv B t` lies strictly in `(0, 1]` everywhere. -/
theorem flatTopDeriv_mem_Ioc (B t : ℝ) :
    0 < flatTopDeriv B t ∧ flatTopDeriv B t ≤ 1 := by
  unfold flatTopDeriv
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · have hlt := tanh_abs_lt_one ((|t| - (3 / 4) * B) / ((1 / 4) * B))
    have hsq_lt : (Real.tanh ((|t| - (3 / 4) * B) / ((1 / 4) * B))) ^ 2 < 1 := by
      nlinarith [abs_lt.mp hlt]
    exact ⟨by linarith, by nlinarith [sq_nonneg (Real.tanh ((|t| - (3 / 4) * B) / ((1 / 4) * B)))]⟩

/-- `flatTop B` is strictly increasing on all of `ℝ`. -/
theorem strictMono_flatTop {B : ℝ} (hB : 0 < B) : StrictMono (flatTop B) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_flatTop hB t).deriv]
  exact (flatTopDeriv_mem_Ioc B t).1

/-- `flatTop B` is globally injective for `B > 0`. -/
theorem flatTop_injective {B : ℝ} (hB : 0 < B) : Function.Injective (flatTop B) :=
  (strictMono_flatTop hB).injective

/-- `flatTop B` is 1-Lipschitz on `ℝ`: `|flatTop B t₁ - flatTop B t₂| ≤ |t₁ - t₂|`. -/
theorem flatTop_lipschitz {B : ℝ} (hB : 0 < B) (t₁ t₂ : ℝ) :
    |flatTop B t₁ - flatTop B t₂| ≤ |t₁ - t₂| := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (flatTop B) (flatTopDeriv B) hlt
      (fun x _ => (hasDerivAt_flatTop hB x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_flatTop hB x)
    have hdiff : flatTop B t₂ - flatTop B t₁ = flatTopDeriv B c * (t₂ - t₁) := by
      have hne : t₂ - t₁ ≠ 0 := by linarith
      field_simp [hne] at hc
      linarith
    have hbd := flatTopDeriv_mem_Ioc B c
    rw [abs_sub_comm, abs_sub_comm t₁ t₂, hdiff, abs_mul, abs_of_pos hbd.1, abs_of_pos (by linarith)]
    nlinarith
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (flatTop B) (flatTopDeriv B) hgt
      (fun x _ => (hasDerivAt_flatTop hB x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_flatTop hB x)
    have hdiff : flatTop B t₁ - flatTop B t₂ = flatTopDeriv B c * (t₁ - t₂) := by
      have hne : t₁ - t₂ ≠ 0 := by linarith
      field_simp [hne] at hc
      linarith
    have hbd := flatTopDeriv_mem_Ioc B c
    rw [hdiff, abs_mul, abs_of_pos hbd.1, abs_of_pos (by linarith)]
    nlinarith

/-- Helper: `tanh ((1/2) * log ((1 + s) / (1 - s))) = s` for `|s| < 1`. -/
theorem tanh_half_log {s : ℝ} (hs : |s| < 1) :
    Real.tanh ((1 / 2) * Real.log ((1 + s) / (1 - s))) = s := by
  have h1 : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  have h2 : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  rw [tanh_eq_exp_neg_two]
  have harg : -2 * ((1 / 2) * Real.log ((1 + s) / (1 - s))) = -Real.log ((1 + s) / (1 - s)) := by
    ring
  rw [harg, Real.exp_neg, Real.exp_log (div_pos h1 h2), inv_div]
  have hne : 1 + s ≠ 0 := h1.ne'
  field_simp [hne]
  ring

/-- Helper: `(1/2) * log ((1 + tanh u) / (1 - tanh u)) = u` for all `u : ℝ`. -/
theorem half_log_tanh (u : ℝ) :
    (1 / 2) * Real.log ((1 + Real.tanh u) / (1 - Real.tanh u)) = u := by
  rw [tanh_eq_exp_neg_two]
  have he : 0 < Real.exp (-2 * u) := Real.exp_pos (-2 * u)
  have hden : 0 < 1 + Real.exp (-2 * u) := by linarith
  have hfrac : (1 + (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u))) /
      (1 - (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u))) = Real.exp (2 * u) := by
    have hinv : Real.exp (2 * u) * Real.exp (-(2 * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnum : 1 + (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) =
        2 / (1 + Real.exp (-2 * u)) := by
      field_simp [hden.ne']; ring
    have hbot : 1 - (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) =
        2 * Real.exp (-2 * u) / (1 + Real.exp (-2 * u)) := by
      field_simp [hden.ne']; ring
    rw [hnum, hbot, div_div_div_cancel_right₀ hden.ne']
    rw [show -2 * u = -(2 * u) by ring]
    have hne : Real.exp (-(2 * u)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
    nlinarith [hinv]
  rw [hfrac, Real.log_exp]
  ring

/-- Left inverse: `flatTopInv B (flatTop B t) = t` for all `t : ℝ` whenever `B > 0`. -/
theorem flatTopInv_flatTop {B : ℝ} (hB : 0 < B) (t : ℝ) :
    flatTopInv B (flatTop B t) = t := by
  by_cases h : |t| ≤ (3 / 4) * B
  · rw [flatTop_eq_id_of_abs_le h]
    simp [flatTopInv, h]
  · have hwing : 0 < (1 / 4) * B := by linarith
    by_cases ht : 0 ≤ t
    · have hgt : (3 / 4) * B < t := by rw [abs_of_nonneg ht] at h; linarith
      have harg : 0 < (t - (3 / 4) * B) / ((1 / 4) * B) := div_pos (by linarith) hwing
      have hth_pos : 0 < Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B)) := tanh_pos_of_pos harg
      rw [flatTop_eq_posWing hB hgt.le]
      set y := posWing B t
      have hy_gt : (3 / 4) * B < y := by
        show (3 / 4) * B < (3 / 4) * B + (1 / 4) * B * Real.tanh _
        nlinarith
      have hy_nn : 0 ≤ y := by linarith
      have hy_abs : ¬(|y| ≤ (3 / 4) * B) := by rw [abs_of_nonneg hy_nn]; linarith
      dsimp only [flatTopInv]
      rw [ite_eq_right (fun h => absurd h hy_abs), abs_of_nonneg hy_nn]
      simp only [hy_nn, ↓reduceIte]
      have hs : (y - (3 / 4) * B) / ((1 / 4) * B) =
          Real.tanh ((t - (3 / 4) * B) / ((1 / 4) * B)) := by
        show ((3 / 4) * B + (1 / 4) * B * Real.tanh _ - (3 / 4) * B) / ((1 / 4) * B) = _
        field_simp [hwing.ne']
        ring
      rw [hs, half_log_tanh]
      field_simp [hwing.ne']
      ring
    · have hgt : (3 / 4) * B < -t := by rw [abs_of_neg (by linarith)] at h; linarith
      have harg : 0 < (-t - (3 / 4) * B) / ((1 / 4) * B) := div_pos (by linarith) hwing
      have hth_pos : 0 < Real.tanh ((-t - (3 / 4) * B) / ((1 / 4) * B)) := tanh_pos_of_pos harg
      rw [← neg_neg t, flatTop_neg hB.le, flatTop_eq_posWing hB hgt.le]
      set p := posWing B (-t)
      have hp_gt : (3 / 4) * B < p := by
        show (3 / 4) * B < (3 / 4) * B + (1 / 4) * B * Real.tanh _
        nlinarith
      have hp_pos : 0 < p := by linarith
      have hny_abs : ¬(|-p| ≤ (3 / 4) * B) := by rw [abs_neg, abs_of_pos hp_pos]; linarith
      have hny_neg : ¬(0 ≤ -p) := by linarith
      dsimp only [flatTopInv]
      rw [ite_eq_right (fun h => absurd h hny_abs), ite_eq_right (fun h => absurd h hny_neg),
        abs_neg, abs_of_pos hp_pos]
      have hs : (p - (3 / 4) * B) / ((1 / 4) * B) =
          Real.tanh ((-t - (3 / 4) * B) / ((1 / 4) * B)) := by
        show ((3 / 4) * B + (1 / 4) * B * Real.tanh _ - (3 / 4) * B) / ((1 / 4) * B) = _
        field_simp [hwing.ne']
        ring
      rw [hs, half_log_tanh]
      field_simp [hwing.ne']
      ring

/-- Right inverse: `flatTop B (flatTopInv B y) = y` for every `y ∈ (-B, B)` whenever `B > 0`. -/
theorem flatTop_flatTopInv {B y : ℝ} (hB : 0 < B) (hy : |y| < B) :
    flatTop B (flatTopInv B y) = y := by
  by_cases h : |y| ≤ (3 / 4) * B
  · simp [flatTopInv, flatTop, h]
  · have hwing : 0 < (1 / 4) * B := by linarith
    set s := (|y| - (3 / 4) * B) / ((1 / 4) * B)
    have hs_pos : 0 < s := div_pos (by linarith) hwing
    have hs_lt : s < 1 := by
      rw [div_lt_one hwing]; linarith
    have hs_abs : |s| < 1 := by rw [abs_of_pos hs_pos]; exact hs_lt
    have hlog_pos : 0 < Real.log ((1 + s) / (1 - s)) := by
      apply Real.log_pos
      rw [one_lt_div (by linarith)]
      linarith
    set mag := (3 / 4) * B + (1 / 4) * B * ((1 / 2) * Real.log ((1 + s) / (1 - s)))
    have hmag_gt : (3 / 4) * B < mag := by
      have hterm : 0 < (1 / 4) * B * ((1 / 2) * Real.log ((1 + s) / (1 - s))) := by positivity
      show (3 / 4) * B < (3 / 4) * B + (1 / 4) * B * ((1 / 2) * Real.log ((1 + s) / (1 - s)))
      linarith
    have hpw : posWing B mag = |y| := by
      unfold posWing
      have hsub : (mag - (3 / 4) * B) / ((1 / 4) * B) =
          (1 / 2) * Real.log ((1 + s) / (1 - s)) := by
        show ((3 / 4) * B + (1 / 4) * B * ((1 / 2) * Real.log ((1 + s) / (1 - s))) -
          (3 / 4) * B) / ((1 / 4) * B) = _
        field_simp [hwing.ne']
        ring
      rw [hsub, tanh_half_log hs_abs]
      show (3 / 4) * B + (1 / 4) * B * ((|y| - (3 / 4) * B) / ((1 / 4) * B)) = |y|
      field_simp [hwing.ne']
      ring
    dsimp only [flatTopInv]
    rw [ite_eq_right (fun h' => absurd h' h)]
    by_cases hy0 : 0 ≤ y
    · simp only [hy0, ↓reduceIte]
      rw [flatTop_eq_posWing hB hmag_gt.le, hpw, abs_of_nonneg hy0]
    · rw [ite_eq_right (fun h' => absurd h' hy0), flatTop_neg hB.le, flatTop_eq_posWing hB hmag_gt.le,
        hpw, abs_of_neg (by linarith), neg_neg]

/-! ## 5. Elimination of Typical-Set Distortion vs Bare `B * tanh (t / B)` -/

/-- Zero typical-set distortion and unit conditional variance ratio across the entire core
`|t| ≤ (3/4) B`. -/
theorem flatTop_distortion_zero_on_core {B t : ℝ} (h : |t| ≤ (3 / 4) * B) :
    t - flatTop B t = 0 ∧ Real.exp (t - flatTop B t) = 1 := by
  rw [flatTop_eq_id_of_abs_le h, sub_self, Real.exp_zero]
  exact ⟨rfl, rfl⟩

/-- Strict inequality `tanh u < u` for all `u > 0`. -/
theorem tanh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh
    (fun x => 1 - (Real.tanh x) ^ 2) hu
    (fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_tanh x)
  have htc : 0 < Real.tanh c := tanh_pos_of_pos hc.1
  have hder_lt : 1 - (Real.tanh c) ^ 2 < 1 := by nlinarith
  rw [Real.tanh_zero, sub_zero, sub_zero] at hslope
  have hdiv : Real.tanh u / u < 1 := by linarith
  rwa [div_lt_one hu] at hdiv

/-- Contrast with the pre-#159 bare saturation `B * tanh (t / B)`: for every `t > 0` and `B > 0`,
bare `tanh` strictly undershoots `t` and strictly inflates `exp (t - t_tilde) > 1`. -/
theorem bareTanh_strictly_distorts_pos {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    B * Real.tanh (t / B) < t ∧ 1 < Real.exp (t - B * Real.tanh (t / B)) := by
  have hlt := tanh_lt_self_of_pos (div_pos ht hB)
  have hmul : B * Real.tanh (t / B) < t := by
    calc B * Real.tanh (t / B)
        < B * (t / B) := mul_lt_mul_of_pos_left hlt hB
      _ = t := mul_div_cancel₀ t hB.ne'
  refine ⟨hmul, ?_⟩
  rw [Real.one_lt_exp_iff]
  linarith

/-! ## 6. Chain Rule for `CondGaussianTransport` Log-Precision Pullback -/

/-- Exact chain rule for the pure funnel log-precision `t ↦ -2 * k * flatTop B t`,
matching the constant `-2 * k` derivative identically on `|t| ≤ (3/4) B`. -/
theorem hasDerivAt_logPrecision_flatTop {B : ℝ} (hB : 0 < B) (k t : ℝ) :
    HasDerivAt (fun x : ℝ => -2 * k * flatTop B x) (-2 * k * flatTopDeriv B t) t :=
  (hasDerivAt_flatTop hB t).const_mul (-2 * k)

/-- On the linear core `|t| ≤ (3/4) B`, the pure funnel log-precision equals `-2 * k * t`
with constant derivative `-2 * k` (exact Neal's Funnel flattening). -/
theorem logPrecision_flatTop_on_core {B : ℝ} (hB : 0 < B) (k : ℝ) {t : ℝ}
    (h : |t| ≤ (3 / 4) * B) :
    -2 * k * flatTop B t = -2 * k * t ∧
    HasDerivAt (fun x : ℝ => -2 * k * flatTop B x) (-2 * k) t := by
  have hd : flatTopDeriv B t = 1 := by simp [flatTopDeriv, h]
  refine ⟨by rw [flatTop_eq_id_of_abs_le h], ?_⟩
  simpa [hd] using hasDerivAt_logPrecision_flatTop hB k t

end Cascade.Transforms.CondGaussianFlatTop

import Cascade.Specs.Milestone3Spec

/-!
# Track M3 & L4 Readout — $C^2$ Tail Lightening, Multi-Chart Latent Residual Bridge, & Pushforward Stein Unbiasedness

Formalizes the mathematical foundations and counterexamples for Track M3 and L4:

1. **$C^2$-smooth Johnson–Geyer radial tail-lightening function** (`radialF`, `radialFDeriv`,
   `radialFDeriv2`):
   - Proves exact boundary values `radialF R b R = R`, `radialFDeriv R b R = 1`,
     `radialFDeriv2 R b R = 0`, global slope lower bound `1 ≤ radialFDeriv R b r`, exact first
     and second derivatives everywhere on `ℝ` (`radialF_hasDerivAt`, `radialFDeriv_hasDerivAt`),
     genuine `ContDiff ℝ 2 (radialF R b)` (`radialF_contDiff_two`), and strict monotonicity
     (`radialF_strictMono`).
   - **Spec Finding / Counterexample** (`radialFNaiveC1Deriv_not_differentiableAt_R`): proves that
     omitting the quadratic Taylor subtraction `-(b(r - R))² / 2` from the exponential branch
     leaves a jump discontinuity `0 → 1` in the second derivative at `r = R` (only `C¹`, NOT `C²`).
2. **Multi-chart fixed-`z` mode-jump detailed balance & defensive floor necessity**
   (`modeJump_detailed_balance`, `modeJumpAlpha_indep_phi`, `modeJumpKernel_row_sum`,
   `modeJumpKernel_detailed_balance`, `modeJumpKernel_invariant`, and the zero-weight counterexample
   `modeJump_zero_weight_flux_zero`).
3. **Pushforward Stein control variate unbiasedness (`tce.rs` fix)** (`pushforward_stein_unbiased`),
   plus general and concrete Rademacher counterexamples showing `(∫ z, z ∂μ)² ≠ ∫ z, z² ∂μ`
   (`sq_integral_ne_integral_sq_of_symmetric_pos_var`, `rademacher_sq_integral_ne_integral_sq`).
-/

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cascade.MultiChartTailBridge

open Cascade

/-! ## Section 1: $C^2$-Smooth Johnson–Geyer Radial Tail-Lightening Function -/

/-- Genuine `C²`-smooth Johnson–Geyer radial tail-lightening map for threshold `R` and rate `b > 0`:
for `r ≤ R`, `f(r) = r`; for `r > R`,
`f(r) = r + (exp(b(r - R)) - 1 - b(r - R) - (b(r - R))² / 2) / b²`.
Subtracting the quadratic Taylor term `(b(r - R))² / 2` is necessary and sufficient for `f''`
to vanish continuously at `r = R`. -/
def radialF (R b r : ℝ) : ℝ :=
  if r ≤ R then r
  else r + (Real.exp (b * (r - R)) - 1 - b * (r - R) - (b * (r - R)) ^ 2 / 2) / (b ^ 2)

/-- Exact first derivative of `radialF R b`:
`1` for `r ≤ R`, and `1 + (exp(b(r - R)) - 1 - b(r - R)) / b` for `r > R`. -/
def radialFDeriv (R b r : ℝ) : ℝ :=
  if r ≤ R then 1
  else 1 + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b

/-- Exact second derivative of `radialF R b`:
`0` for `r ≤ R`, and `exp(b(r - R)) - 1` for `r > R`. -/
def radialFDeriv2 (R b r : ℝ) : ℝ :=
  if r ≤ R then 0
  else Real.exp (b * (r - R)) - 1

theorem radialF_at_R (R b : ℝ) : radialF R b R = R := by
  simp [radialF]

theorem radialFDeriv_at_R (R b : ℝ) : radialFDeriv R b R = 1 := by
  simp [radialFDeriv]

theorem radialFDeriv2_at_R (R b : ℝ) : radialFDeriv2 R b R = 0 := by
  simp [radialFDeriv2]

/-- Global slope lower bound: `radialFDeriv R b r ≥ 1` for all `r : ℝ` whenever `b > 0`. -/
theorem radialFDeriv_ge_one (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    1 ≤ radialFDeriv R b r := by
  unfold radialFDeriv
  split_ifs with h
  · exact le_rfl
  · have hu : 0 ≤ Real.exp (b * (r - R)) - 1 - b * (r - R) := by
      have hexp := Real.add_one_le_exp (b * (r - R))
      linarith
    have hdiv : 0 ≤ (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b := div_nonneg hu hb.le
    linarith

/-- Closed-form continuous representation of `radialFDeriv2` using `max 0 (r - R)`. -/
theorem radialFDeriv2_eq_max (R b r : ℝ) :
    radialFDeriv2 R b r = Real.exp (b * max 0 (r - R)) - 1 := by
  unfold radialFDeriv2
  split_ifs with h
  · have hle : r - R ≤ 0 := sub_nonpos.mpr h
    rw [max_eq_left hle, mul_zero, Real.exp_zero, sub_self]
  · have hge : 0 ≤ r - R := sub_nonneg.mpr (le_of_not_ge h)
    rw [max_eq_right hge]

/-- `radialFDeriv2 R b` is continuous on all of `ℝ` (in particular at `r = R` with value `0`). -/
theorem radialFDeriv2_continuous (R b : ℝ) : Continuous (radialFDeriv2 R b) := by
  have heq : radialFDeriv2 R b = fun r => Real.exp (b * max 0 (r - R)) - 1 :=
    funext (radialFDeriv2_eq_max R b)
  rw [heq]
  fun_prop

/-- Closed-form continuous representation of `radialFDeriv` using `max 0 (r - R)`. -/
theorem radialFDeriv_eq_max (R b r : ℝ) :
    radialFDeriv R b r =
      1 + (Real.exp (b * max 0 (r - R)) - 1 - b * max 0 (r - R)) / b := by
  unfold radialFDeriv
  split_ifs with h
  · have hle : r - R ≤ 0 := sub_nonpos.mpr h
    rw [max_eq_left hle, mul_zero, Real.exp_zero]
    ring
  · have hge : 0 ≤ r - R := sub_nonneg.mpr (le_of_not_ge h)
    rw [max_eq_right hge]

/-- `radialFDeriv R b` is continuous on all of `ℝ` (in particular at `r = R` with value `1`). -/
theorem radialFDeriv_continuous (R b : ℝ) : Continuous (radialFDeriv R b) := by
  have heq : radialFDeriv R b =
      fun r => 1 + (Real.exp (b * max 0 (r - R)) - 1 - b * max 0 (r - R)) / b :=
    funext (radialFDeriv_eq_max R b)
  rw [heq]
  fun_prop

private lemma radialF_right_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt
      (fun t => t + (Real.exp (b * (t - R)) - 1 - b * (t - R) - (b * (t - R)) ^ 2 / 2) / (b ^ 2))
      (1 + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b) r := by
  have hu : HasDerivAt (fun t => b * (t - R)) b r := by
    simpa using ((hasDerivAt_id r).sub_const R).const_mul b
  have hexp : HasDerivAt (fun t => Real.exp (b * (t - R))) (Real.exp (b * (r - R)) * b) r :=
    hu.exp
  have hsq : HasDerivAt (fun t => (b * (t - R)) ^ 2 / 2)
      ((2 : ℝ) * (b * (r - R)) ^ (2 - 1) * b / 2) r := by
    simpa using (hu.pow 2).div_const 2
  have hnum : HasDerivAt
      (fun t => Real.exp (b * (t - R)) - 1 - b * (t - R) - (b * (t - R)) ^ 2 / 2)
      (Real.exp (b * (r - R)) * b - b - (2 : ℝ) * (b * (r - R)) ^ (2 - 1) * b / 2) r :=
    ((hexp.sub_const 1).fun_sub hu).fun_sub hsq
  have htot := (hasDerivAt_id' r).fun_add (hnum.div_const (b ^ 2))
  have hval :
      1 + (Real.exp (b * (r - R)) * b - b - (2 : ℝ) * (b * (r - R)) ^ (2 - 1) * b / 2) / (b ^ 2) =
        1 + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b := by
    have hbne : b ≠ 0 := hb.ne'
    simp only [Nat.reduceSub, pow_one]
    field_simp [hbne]
  rwa [hval] at htot

private lemma radialFDeriv_right_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt
      (fun t => 1 + (Real.exp (b * (t - R)) - 1 - b * (t - R)) / b)
      (Real.exp (b * (r - R)) - 1) r := by
  have hu : HasDerivAt (fun t => b * (t - R)) b r := by
    simpa using ((hasDerivAt_id r).sub_const R).const_mul b
  have hexp : HasDerivAt (fun t => Real.exp (b * (t - R))) (Real.exp (b * (r - R)) * b) r :=
    hu.exp
  have hnum : HasDerivAt (fun t => Real.exp (b * (t - R)) - 1 - b * (t - R))
      (Real.exp (b * (r - R)) * b - b) r :=
    (hexp.sub_const 1).fun_sub hu
  have htot := (hnum.div_const b).const_add 1
  have hval : (Real.exp (b * (r - R)) * b - b) / b = Real.exp (b * (r - R)) - 1 := by
    have hbne : b ≠ 0 := hb.ne'
    field_simp [hbne]
  rwa [hval] at htot

/-- Exact first derivative of `radialF R b` at every `r : ℝ` (including across the stitch `r = R`). -/
theorem radialF_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (radialF R b) (radialFDeriv R b r) r := by
  rcases lt_trichotomy r R with hlt | heq | hgt
  · have hEq : radialF R b =ᶠ[nhds r] id := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [radialF, le_of_lt (Set.mem_Iio.mp ht)]
    have hd : radialFDeriv R b r = 1 := by simp [radialFDeriv, le_of_lt hlt]
    rw [hd]
    exact (hasDerivAt_id r).congr_of_eventuallyEq hEq
  · subst heq
    rw [radialFDeriv_at_R]
    have hLeft : HasDerivWithinAt (radialF r b) 1 (Set.Iic r) r :=
      (hasDerivAt_id r).hasDerivWithinAt.congr
        (fun t ht => by simp [radialF, Set.mem_Iic.mp ht]) (by simp [radialF])
    have hRight : HasDerivWithinAt (radialF r b) 1 (Set.Ici r) r := by
      have hg := (radialF_right_hasDerivAt r hb r).hasDerivWithinAt (s := Set.Ici r)
      have hg1 : 1 + (Real.exp (b * (r - r)) - 1 - b * (r - r)) / b = 1 := by
        simp
      rw [hg1] at hg
      refine hg.congr (fun t ht => ?_) (by simp [radialF])
      rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hgt' | rfl
      · simp [radialF, not_le.mpr hgt']
      · simp [radialF]
    have hunion := hLeft.union hRight
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have hEq : radialF R b =ᶠ[nhds r]
        fun t => t + (Real.exp (b * (t - R)) - 1 - b * (t - R) - (b * (t - R)) ^ 2 / 2) / (b ^ 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [radialF, not_le.mpr (Set.mem_Ioi.mp ht)]
    have hd : radialFDeriv R b r = 1 + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b := by
      simp [radialFDeriv, not_le.mpr hgt]
    rw [hd]
    exact (radialF_right_hasDerivAt R hb r).congr_of_eventuallyEq hEq

/-- Exact second derivative of `radialF R b` at every `r : ℝ` (continuous across `r = R` with value `0`). -/
theorem radialFDeriv_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (radialFDeriv R b) (radialFDeriv2 R b r) r := by
  rcases lt_trichotomy r R with hlt | heq | hgt
  · have hEq : radialFDeriv R b =ᶠ[nhds r] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [radialFDeriv, le_of_lt (Set.mem_Iio.mp ht)]
    have hd : radialFDeriv2 R b r = 0 := by simp [radialFDeriv2, le_of_lt hlt]
    rw [hd]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hEq
  · subst heq
    rw [radialFDeriv2_at_R]
    have hLeft : HasDerivWithinAt (radialFDeriv r b) 0 (Set.Iic r) r :=
      (hasDerivAt_const r (1 : ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [radialFDeriv, Set.mem_Iic.mp ht]) (by simp [radialFDeriv])
    have hRight : HasDerivWithinAt (radialFDeriv r b) 0 (Set.Ici r) r := by
      have hg := (radialFDeriv_right_hasDerivAt r hb r).hasDerivWithinAt (s := Set.Ici r)
      have hg0 : Real.exp (b * (r - r)) - 1 = 0 := by simp
      rw [hg0] at hg
      refine hg.congr (fun t ht => ?_) (by simp [radialFDeriv])
      rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hgt' | rfl
      · simp [radialFDeriv, not_le.mpr hgt']
      · simp [radialFDeriv]
    have hunion := hLeft.union hRight
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have hEq : radialFDeriv R b =ᶠ[nhds r]
        fun t => 1 + (Real.exp (b * (t - R)) - 1 - b * (t - R)) / b := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [radialFDeriv, not_le.mpr (Set.mem_Ioi.mp ht)]
    have hd : radialFDeriv2 R b r = Real.exp (b * (r - R)) - 1 := by
      simp [radialFDeriv2, not_le.mpr hgt]
    rw [hd]
    exact (radialFDeriv_right_hasDerivAt R hb r).congr_of_eventuallyEq hEq

/-- Genuine `C²` smoothness (`ContDiff ℝ 2`) of `radialF R b` across all of `ℝ`. -/
theorem radialF_contDiff_two (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 2 (radialF R b) := by
  have hdiff1 : Differentiable ℝ (radialF R b) :=
    fun r => (radialF_hasDerivAt R hb r).differentiableAt
  have hderiv1 : deriv (radialF R b) = radialFDeriv R b :=
    funext fun r => (radialF_hasDerivAt R hb r).deriv
  have hdiff2 : Differentiable ℝ (radialFDeriv R b) :=
    fun r => (radialFDeriv_hasDerivAt R hb r).differentiableAt
  have hderiv2 : deriv (radialFDeriv R b) = radialFDeriv2 R b :=
    funext fun r => (radialFDeriv_hasDerivAt R hb r).deriv
  have hcd1 : ContDiff ℝ 1 (radialFDeriv R b) :=
    contDiff_one_iff_deriv.mpr ⟨hdiff2, hderiv2 ▸ radialFDeriv2_continuous R b⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hdiff1, by simp [hderiv1, hcd1]⟩

/-- Strict monotonicity of `radialF R b`: `r₁ < r₂ → radialF R b r₁ < radialF R b r₂`. -/
theorem radialF_strictMono (R : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMono (radialF R b) := by
  refine strictMono_of_deriv_pos fun r => ?_
  rw [(radialF_hasDerivAt R hb r).deriv]
  linarith [radialFDeriv_ge_one R hb r]

/-- **Spec-Finding Counterexample (Naive 2-term radial map is only `C¹`, NOT `C²`)**:
Omitting the quadratic Taylor subtraction `-(b(r - R))² / 2` yields a map whose first derivative
is `1 + (exp(b(r - R)) - 1) / b` for `r > R`; its left second derivative at `R` is `0` while its
right second derivative at `R` is `1`, so it fails to be twice differentiable at `r = R`. -/
def radialFNaiveC1 (R b r : ℝ) : ℝ :=
  if r ≤ R then r else r + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / (b ^ 2)

/-- First derivative of `radialFNaiveC1 R b`. -/
def radialFNaiveC1Deriv (R b r : ℝ) : ℝ :=
  if r ≤ R then 1 else 1 + (Real.exp (b * (r - R)) - 1) / b

theorem radialFNaiveC1Deriv_not_differentiableAt_R (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ¬ DifferentiableAt ℝ (radialFNaiveC1Deriv R b) R := by
  intro hdiff
  let d := deriv (radialFNaiveC1Deriv R b) R
  have hd : HasDerivAt (radialFNaiveC1Deriv R b) d R := hdiff.hasDerivAt
  have hLeft0 : HasDerivWithinAt (radialFNaiveC1Deriv R b) 0 (Set.Iic R) R :=
    (hasDerivAt_const R (1 : ℝ)).hasDerivWithinAt.congr
      (fun t ht => by simp [radialFNaiveC1Deriv, Set.mem_Iic.mp ht])
      (by simp [radialFNaiveC1Deriv])
  have hRight1 : HasDerivWithinAt (radialFNaiveC1Deriv R b) 1 (Set.Ici R) R := by
    have hu : HasDerivAt (fun t => b * (t - R)) b R := by
      simpa using ((hasDerivAt_id R).sub_const R).const_mul b
    have hg : HasDerivAt (fun t => 1 + (Real.exp (b * (t - R)) - 1) / b) 1 R := by
      have h1 := ((hu.exp.sub_const 1).div_const b).const_add 1
      convert h1 using 1
      have hbne : b ≠ 0 := hb.ne'
      simp [hbne]
    refine hg.hasDerivWithinAt.congr (fun t ht => ?_) (by simp [radialFNaiveC1Deriv])
    rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hgt | rfl
    · simp [radialFNaiveC1Deriv, not_le.mpr hgt]
    · simp [radialFNaiveC1Deriv]
  have hd0 : d = 0 := by
    have h1 := (hd.hasDerivWithinAt (s := Set.Iic R)).derivWithin (uniqueDiffWithinAt_Iic R)
    have h2 := hLeft0.derivWithin (uniqueDiffWithinAt_Iic R)
    exact h1.symm.trans h2
  have hd1 : d = 1 := by
    have h1 := (hd.hasDerivWithinAt (s := Set.Ici R)).derivWithin (uniqueDiffWithinAt_Ici R)
    have h2 := hRight1.derivWithin (uniqueDiffWithinAt_Ici R)
    exact h1.symm.trans h2
  linarith

/-! ## Section 2: Multi-Chart Fixed-`z` Mode-Jump Detailed Balance & Defensive Floor Necessity -/

/-- Augmented multi-chart Boltzmann weight `Π_β(j, z) = w_j · φ(z) · exp(β · res_j(z))`. -/
def augWeight {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (β : ℝ) (j : Fin B) (z : Vec d) : ℝ :=
  w j * φ z * Real.exp (β * res j z)

/-- Fixed-`z` mode-jump Metropolis–Hastings acceptance probability `α_β(j → k | z)`. -/
def modeJumpAlpha {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (j k : Fin B) (z : Vec d) : ℝ :=
  min 1 ((augWeight w φ res β k z * K k j) / (augWeight w φ res β j z * K j k))

/-- Full fixed-`z` mode-jump Metropolis–Hastings transition matrix on `Fin B`. -/
def modeJumpKernel {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (z : Vec d) (j k : Fin B) : ℝ :=
  if k = j then
    1 - ∑ l : Fin B, (if l = j then 0 else K j l * modeJumpAlpha w φ res K β j l z)
  else
    K j k * modeJumpAlpha w φ res K β j k z

/-- The latent density `φ(z)` cancels out of `modeJumpAlpha` whenever `φ(z) > 0`. -/
theorem modeJumpAlpha_indep_phi {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (j k : Fin B) (z : Vec d) (hφ : 0 < φ z) :
    modeJumpAlpha w φ res K β j k z =
      min 1 ((w k * Real.exp (β * res k z) * K k j) /
        (w j * Real.exp (β * res j z) * K j k)) := by
  unfold modeJumpAlpha augWeight
  congr 1
  have hne : φ z ≠ 0 := hφ.ne'
  have hnum : w k * φ z * Real.exp (β * res k z) * K k j =
      φ z * (w k * Real.exp (β * res k z) * K k j) := by ring
  have hden : w j * φ z * Real.exp (β * res j z) * K j k =
      φ z * (w j * Real.exp (β * res j z) * K j k) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hne]

/-- **Exact fixed-`z` mode-jump detailed balance**:
`Π_β(j, z) K(j, k) α_β(j, k, z) = Π_β(k, z) K(k, j) α_β(k, j, z)`. -/
theorem modeJump_detailed_balance {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (j k : Fin B) (z : Vec d) :
    augWeight w φ res β j z * K j k * modeJumpAlpha w φ res K β j k z =
      augWeight w φ res β k z * K k j * modeJumpAlpha w φ res K β k j z := by
  rcases eq_or_lt_of_le (hφ z) with hφ0 | hφpos
  · simp [augWeight, ← hφ0]
  · set a := augWeight w φ res β j z * K j k
    set b := augWeight w φ res β k z * K k j
    have ha : 0 < a := by
      dsimp [a, augWeight]
      have hwj := hw j
      have hKjk := hK j k
      positivity
    have hb : 0 < b := by
      dsimp [b, augWeight]
      have hwk := hw k
      have hKkj := hK k j
      positivity
    show a * min 1 (b / a) = b * min 1 (a / b)
    rw [mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ hb.le,
      mul_one, mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', min_comm]

theorem modeJumpKernel_row_sum {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (z : Vec d) (j : Fin B) :
    ∑ k : Fin B, modeJumpKernel w φ res K β z j k = 1 := by
  have hsplit : ∑ k : Fin B, modeJumpKernel w φ res K β z j k =
      modeJumpKernel w φ res K β z j j +
        ∑ k ∈ Finset.univ.erase j, modeJumpKernel w φ res K β z j k := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have hoff : ∑ k ∈ Finset.univ.erase j, modeJumpKernel w φ res K β z j k =
      ∑ l : Fin B, (if l = j then 0 else K j l * modeJumpAlpha w φ res K β j l z) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ j := Finset.ne_of_mem_erase hl
    simp [modeJumpKernel, hne]
  rw [hoff]
  simp only [modeJumpKernel, ite_true]
  ring

theorem modeJumpKernel_detailed_balance {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (z : Vec d) (j k : Fin B) :
    augWeight w φ res β j z * modeJumpKernel w φ res K β z j k =
      augWeight w φ res β k z * modeJumpKernel w φ res K β z k j := by
  by_cases hkj : k = j
  · subst hkj; rfl
  · have hjk : j ≠ k := Ne.symm hkj
    simp only [modeJumpKernel, hkj, hjk, ite_false, ← mul_assoc]
    exact modeJump_detailed_balance w φ res K β hw hK hφ j k z

theorem modeJumpKernel_invariant {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (z : Vec d) (k : Fin B) :
    ∑ j : Fin B, augWeight w φ res β j z * modeJumpKernel w φ res K β z j k =
      augWeight w φ res β k z := by
  have hdb : ∀ j : Fin B,
      augWeight w φ res β j z * modeJumpKernel w φ res K β z j k =
        augWeight w φ res β k z * modeJumpKernel w φ res K β z k j :=
    fun j => modeJumpKernel_detailed_balance w φ res K β hw hK hφ z j k
  simp_rw [hdb, ← Finset.mul_sum, modeJumpKernel_row_sum, mul_one]

/-- **Defensive floor necessity counterexample**:
If basin `k` is pruned (`w k = 0`), then its augmented Boltzmann weight is `0` and the fixed-`z`
mode-jump transition flux from EVERY chart `j` into `k` vanishes identically (as does the
off-diagonal transition probability `modeJumpKernel ... j k = 0` for `j ≠ k`). -/
theorem modeJump_zero_weight_flux_zero {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (k : Fin B) (hwk : w k = 0) (j : Fin B) (z : Vec d) :
    augWeight w φ res β k z = 0 ∧
      augWeight w φ res β j z * K j k * modeJumpAlpha w φ res K β j k z = 0 ∧
      (j ≠ k → modeJumpKernel w φ res K β z j k = 0) := by
  have hPik : augWeight w φ res β k z = 0 := by
    simp [augWeight, hwk]
  have hAlpha : modeJumpAlpha w φ res K β j k z = 0 := by
    simp [modeJumpAlpha, hPik]
  refine ⟨hPik, ?_, ?_⟩
  · rw [hAlpha, mul_zero]
  · intro hne
    have hkj : k ≠ j := Ne.symm hne
    simp [modeJumpKernel, hkj, hAlpha]

/-! ## Section 3: Pushforward Stein Control Variate Unbiasedness (`tce.rs` fix) -/

/-- **Pushforward Stein Control Variate Unbiasedness**:
For any measure `μ`, `AEMeasurable` transport `T : α → β`, integrable target functional
`h : β → ℝ` w.r.t. the pushforward `Measure.map T μ`, and zero-mean integrable control variate
`ψ : α → ℝ` (`∫ z, ψ z ∂μ = 0`), subtracting `ψ` in latent space leaves the pushforward
expectation exact: `∫ z, (h (T z) - ψ z) ∂μ = ∫ θ, h θ ∂(Measure.map T μ)`. -/
theorem pushforward_stein_unbiased {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (T : α → β) (hT : AEMeasurable T μ)
    (h : β → ℝ) (hh : Integrable h (Measure.map T μ))
    (ψ : α → ℝ) (hψ : Integrable ψ μ) (hψ0 : ∫ z, ψ z ∂μ = 0) :
    ∫ z, (h (T z) - ψ z) ∂μ = ∫ θ, h θ ∂(Measure.map T μ) := by
  have hcomp : Integrable (fun z => h (T z)) μ :=
    (integrable_map_measure hh.aestronglyMeasurable hT).mp hh
  rw [integral_sub hcomp hψ, hψ0, sub_zero, ← integral_map hT hh.aestronglyMeasurable]

/-- General non-linear pushforward bias (Jensen gap): for any measure `μ` on `ℝ` with mean `0`
and strictly positive second moment, `(∫ z, z ∂μ)² ≠ ∫ z, z² ∂μ`. -/
theorem sq_integral_ne_integral_sq_of_symmetric_pos_var (μ : Measure ℝ)
    (hmean : ∫ z, z ∂μ = 0) (hvar : 0 < ∫ z, z ^ 2 ∂μ) :
    (∫ z, z ∂μ) ^ 2 ≠ ∫ z, z ^ 2 ∂μ := by
  rw [hmean]
  norm_num
  exact hvar.ne

/-- Symmetric Rademacher probability measure `½ δ_{-1} + ½ δ_{1}` on `ℝ`. -/
def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

theorem rademacherMeasure_isProbability : IsProbabilityMeasure rademacherMeasure := by
  constructor
  simp only [rademacherMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

theorem rademacherMeasure_symmetric :
    Measure.map (fun z : ℝ => -z) rademacherMeasure = rademacherMeasure := by
  have hneg : Measurable (fun z : ℝ => -z) := measurable_neg
  ext s hs
  rw [Measure.map_apply hneg hs]
  simp only [rademacherMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hneg hs)]
  exact add_comm _ _

/-- Explicit concrete counterexample showing `(∫ z, z ∂μ)² ≠ ∫ z, z² ∂μ` for the symmetric
zero-mean probability measure `rademacherMeasure` (`0 ≠ 1`). -/
theorem rademacher_sq_integral_ne_integral_sq :
    (∫ z : ℝ, z ∂rademacherMeasure) = 0 ∧
      (∫ z : ℝ, z ^ 2 ∂rademacherMeasure) = 1 ∧
      (∫ z : ℝ, z ∂rademacherMeasure) ^ 2 ≠ ∫ z : ℝ, z ^ 2 ∂rademacherMeasure := by
  have hint_id : Integrable (fun z : ℝ => z) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) ∧
      Integrable (fun z : ℝ => z) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
    constructor <;> exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint_sq : Integrable (fun z : ℝ => z ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) ∧
      Integrable (fun z : ℝ => z ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
    constructor <;> exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hmean : ∫ z : ℝ, z ∂rademacherMeasure = 0 := by
    simp only [rademacherMeasure]
    rw [integral_add_measure hint_id.1 hint_id.2,
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hsq : ∫ z : ℝ, z ^ 2 ∂rademacherMeasure = 1 := by
    simp only [rademacherMeasure]
    rw [integral_add_measure hint_sq.1 hint_sq.2,
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  refine ⟨hmean, hsq, ?_⟩
  rw [hmean, hsq]
  norm_num

end Cascade.MultiChartTailBridge

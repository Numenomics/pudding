import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NumenomicsPPL.FpRewrite

/-!
# Right-Censored Wiener First-Passage Survival & Lapse Mixture Foundations

Formalizes the mathematical and numerical-stability foundations unlocking right-censored
Wiener first-passage diffusion likelihoods with lapse mixtures (`apin#90`):

1. **Exact `k`-independence of the small-time `erfcx` drift tilt (direct & image-charge families,
   `wiener_erfcx_exponent_identity`, `wiener_erfcx_image_exponent_identity`):**
   - Direct reflection offsets `δ_k ∈ {1 - w - 2k, -w - 2k}` with prefactor `exp(2 k μ)`:
     `2 k μ - (δ_k - μ u)² / (2 u) = -(δ_k² / (2 u)) + μ (δ_k + 2 k) - ½ μ² u`,
     where `δ_k + 2 k ∈ {1 - w, -w}` is strictly independent of `k`.
   - Image-charge reflection offsets `δ_k ∈ {1 + w - 2k, w - 2k}` with prefactor `exp(2 (k - w) μ)`:
     `2 (k - w) μ - (δ_k - μ u)² / (2 u) = -(δ_k² / (2 u)) + μ (δ_k + 2 k - 2 w) - ½ μ² u`,
     where `δ_k + 2 k - 2 w ∈ {1 - w, -w}` yields the exact same `k`-independent drift tilts
     `μ (1 - w)` and `-μ w` as the direct terms, covering the full small-time survival series.
   Factoring the Gaussian-scaled `erfcx` kernel (`erfcx z = exp(z²) * erfc z`, evaluated only
   on nonnegative arguments `|z| ≥ 0` via the exact reflection identity
   `erfc z = 2 - exp(-z²) * erfcx(-z)` for `z < 0`, matching the three-branch sign split in
   `numenomics-ir/src/wiener.rs:465-477`) eliminates the overflowing `exp(2 k μ)` and
   `exp(2 (k - w) μ)` factors in the non-straddling branches and leaves every `k`-dependent
   Gaussian exponent `-(δ_k² / (2 u)) ≤ 0` with `erfcx(|z_k|) ∈ (0, 1]`.

2. **Overflow-free large-time spectral factorization (`wiener_large_time_shift_equiv`):**
   For any shift `M ∈ ℝ`, `u, w, μ ∈ ℝ`, and mode `k : ℕ`,
   `exp(-μ w - ½ μ² u) (1 - (-1)^k exp(μ)) exp(-½ k² π² u) =`
   `exp(M - ½ (μ² + π²) u) (exp(-μ w - M) - (-1)^k exp(μ (1 - w) - M)) exp(-½ (k² - 1) π² u)`.
   At `M = max (-μ w) (μ (1 - w))`, both shifted exponents `-μ w - M` and `μ (1 - w) - M` are
   nonpositive so both inner exponentials lie in `(0, 1]`; for every `k ≥ 1` and `u > 0`, the
   mode decay exponent `-½ (k² - 1) π² u ≤ 0`; for even `k` the signed bracket lies strictly in
   `(-1, 1) ⊆ [-1, 1]`, for odd `k` it lies in `(1, 2]` (attaining `2` at `μ = 0`), and uniformly
   for all `k` it lies in `(-1, 2]` with `|bracket| ≤ 2` — eliminating overflow for arbitrarily
   large `|μ|`. Proven pointwise, for finite partial sums `∑ k ∈ Icc 1 K`, and for infinite
   `tsum` series (with `Summable` proved for any bounded mode weights whenever `u > 0`).

3. **Exact normalization & strict positivity of the censored + lapse mixture
   (`wiener_lapse_mixture_proper`):**
   Given a proper first-passage / survival triple `(f_u, f_l, S)` on `(0, T_max]` satisfying
   `f_u, f_l ≥ 0`, `S T_max ≥ 0`, and `∫₀^{T_max} (f_u(t) + f_l(t)) dt + S(T_max) = 1`, mixing
   with weight `ε ∈ [0, 1]` against a lapse law having timeout mass `p_to ∈ [0, 1]` and uniform
   boundary density `(1 - p_to) / (2 T_max)` on each boundary integrates/sums to **exact `1`**
   (both in Bochner `intervalIntegral` / `Set.Ioc` form and `ENNReal` `lintegral` form,
   certifying `NormalizationProvenance::Exact`). Whenever `ε ∈ (0, 1)` and `p_to ∈ (0, 1)`,
   all three mixture terms are strictly positive everywhere so `log_add_exp` is finite with zero
   `log(0)` / `NaN` cliffs.

4. **Concrete non-vacuity witness (`witness_wiener_survival_and_lapse`):**
   Instantiates `T_max = 8`, `ε = 1/10`, `p_to = 1/4`, `μ = 100`, `w = 1/2`.

Imports only `Mathlib.*` and `NumenomicsPPL.*`.
-/

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## 1. Real `erfc` / `erfcx`, Reflection, and Small-Time Drift-Tilt `k`-Independence -/

/-- Complementary error function `erfc(z) = (2 / √π) ∫_z^∞ exp(-t²) dt`. -/
def erfc (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi z, Real.exp (-(t ^ 2))

/-- Scaled complementary error function `erfcx(z) = exp(z²) * erfc(z)`. -/
def erfcx (z : ℝ) : ℝ :=
  Real.exp (z ^ 2) * erfc z

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
def stdNormalCdf (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t

private lemma integrable_exp_neg_sq : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

private lemma integral_exp_neg_sq_univ :
    ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian (1 : ℝ)

/-- Exact identity `erfc(z) = exp(-z²) * erfcx(z)` for every `z ∈ ℝ`. -/
theorem erfc_eq_exp_neg_sq_mul_erfcx (z : ℝ) :
    erfc z = Real.exp (-(z ^ 2)) * erfcx z := by
  unfold erfcx
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Exact reflection identity `erfc(-z) = 2 - erfc(z)` for every `z ∈ ℝ`. -/
theorem erfc_reflection (z : ℝ) : erfc (-z) = 2 - erfc z := by
  unfold erfc
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hneg :
      ∫ t in Set.Ioi (-z), Real.exp (-(t ^ 2)) =
        ∫ t in Set.Iic z, Real.exp (-(t ^ 2)) := by
    have h1 := integral_comp_neg_Ioi (c := -z) (f := fun t : ℝ => Real.exp (-(t ^ 2)))
    simp only [neg_sq, neg_neg] at h1
    exact h1
  have hdisj : Disjoint (Set.Iic z) (Set.Ioi z) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr (Set.mem_Iic.mp hx) (Set.mem_Ioi.mp hy)
  have hunion :
      (∫ t in Set.Iic z, Real.exp (-(t ^ 2))) + (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) =
        ∫ t in Set.Iic z ∪ Set.Ioi z, Real.exp (-(t ^ 2)) :=
    (setIntegral_union hdisj measurableSet_Ioi
      integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn).symm
  have hsum :
      (∫ t in Set.Iic z, Real.exp (-(t ^ 2))) + (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) =
        Real.sqrt Real.pi := by
    rw [hunion, Set.Iic_union_Ioi, setIntegral_univ, integral_exp_neg_sq_univ]
  rw [hneg]
  have h2 : (2 / Real.sqrt Real.pi) * (∫ t in Set.Iic z, Real.exp (-(t ^ 2))) +
      (2 / Real.sqrt Real.pi) * (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) = 2 := by
    rw [← mul_add, hsum]
    field_simp [hpi]
  linarith

/-- Exact reflection identity for `erfcx`: for every `z ∈ ℝ` (in particular `z < 0`, where
`-z > 0` lies in the bounded nonnegative domain of `erfcx_nonneg`),
`erfcx(z) = 2 * exp(z²) - erfcx(-z)`. -/
theorem erfcx_reflection (z : ℝ) :
    erfcx z = 2 * Real.exp (z ^ 2) - erfcx (-z) := by
  have href := erfc_reflection (-z)
  rw [neg_neg] at href
  unfold erfcx
  rw [neg_sq, href]
  ring

/-- Reflection form of `erfc(z)` using `erfcx(-z)` (for `z < 0`, so `-z > 0`):
`erfc(z) = 2 - exp(-z²) * erfcx(-z)`. -/
theorem erfc_eq_two_sub_exp_neg_sq_mul_erfcx_neg (z : ℝ) :
    erfc z = 2 - Real.exp (-(z ^ 2)) * erfcx (-z) := by
  rw [erfc_eq_exp_neg_sq_mul_erfcx, erfcx_reflection, mul_sub]
  have hcancel : Real.exp (-(z ^ 2)) * (2 * Real.exp (z ^ 2)) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel]

/-- Exact value `erfcx(0) = 1`. -/
theorem erfcx_zero : erfcx 0 = 1 := by
  unfold erfcx erfc
  have h0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h0]
  field_simp [hpi]
  norm_num

/-- Strict positivity `0 < erfcx(z)` for every `z ∈ ℝ`. -/
theorem erfcx_pos (z : ℝ) : 0 < erfcx z := by
  unfold erfcx erfc
  have hpi : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  set c : ℝ := Real.exp (-((|z| + 1) ^ 2))
  have hc : 0 < c := Real.exp_pos _
  have hsub : Set.Ioo z (z + 1) ⊆ Set.Ioi z := fun _ ht => ht.1
  have hle1 :
      ∫ _ in Set.Ioo z (z + 1), c ≤ ∫ t in Set.Ioo z (z + 1), Real.exp (-(t ^ 2)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      integrable_exp_neg_sq.integrableOn measurableSet_Ioo fun t ht => ?_
    apply Real.exp_le_exp.mpr
    have htabs : |t| ≤ |z| + 1 := by
      have h1 : -(|z| + 1) ≤ t := by linarith [neg_abs_le z, ht.1]
      have h2 : t ≤ |z| + 1 := by linarith [le_abs_self z, ht.2]
      exact abs_le.mpr ⟨h1, h2⟩
    have hsq : t ^ 2 ≤ (|z| + 1) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) htabs 2
    linarith
  have hle2 :
      ∫ t in Set.Ioo z (z + 1), Real.exp (-(t ^ 2)) ≤
        ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) :=
    setIntegral_mono_set integrable_exp_neg_sq.integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hconst : ∫ _ in Set.Ioo z (z + 1), c = c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hint : 0 < ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) := by linarith
  exact mul_pos (Real.exp_pos _) (mul_pos hpi hint)

/-- Upper bound `erfcx(z) ≤ 1` for every `z ≥ 0`, certifying why `erfcx_nonneg` lies in
`(0, 1]` and never overflows on `[0, ∞)`. -/
theorem erfcx_le_one_of_nonneg {z : ℝ} (hz : 0 ≤ z) : erfcx z ≤ 1 := by
  unfold erfcx erfc
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hshift :
      ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((s + z) ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun t : ℝ => (Set.Ioi z).indicator (fun x => Real.exp (-(x ^ 2))) t) z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : 0 < s
    · have hsz : z < s + z := by linarith
      simp [Set.indicator_of_mem, hs, hsz]
    · have hsz : ¬ z < s + z := by linarith
      simp [Set.indicator_of_notMem, hs, hsz]
  have hint_shift : IntegrableOn (fun s : ℝ => Real.exp (-((s + z) ^ 2))) (Set.Ioi 0) volume :=
    (integrable_exp_neg_sq.comp_add_right z).integrableOn
  have hmono :
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (z ^ 2) * Real.exp (-((s + z) ^ 2)) ≤
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2)) := by
    refine setIntegral_mono_on (hint_shift.const_mul (Real.exp (z ^ 2)))
      integrable_exp_neg_sq.integrableOn measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h0 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  calc
    Real.exp (z ^ 2) * ((2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)))
        = (2 / Real.sqrt Real.pi) *
            (Real.exp (z ^ 2) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((s + z) ^ 2))) := by
          rw [hshift]; ring
    _ = (2 / Real.sqrt Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (z ^ 2) * Real.exp (-((s + z) ^ 2)) := by
          rw [← integral_const_mul]
    _ ≤ (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := by rw [h0]
    _ = 1 := by field_simp [hpi]

/-- Exact relation between the standard normal CDF `Φ(x)` and `erfc`:
`Φ(x) = (1 / 2) * erfc(-x / √2)`. -/
theorem stdNormalCdf_eq_half_erfc (x : ℝ) :
    stdNormalCdf x = (1 / 2 : ℝ) * erfc (-(x / Real.sqrt 2)) := by
  unfold stdNormalCdf erfc
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpdf :
      (fun t : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 t) =
        fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    funext t
    simp [ProbabilityTheory.gaussianPDFReal]
  rw [hpdf, integral_const_mul]
  have hneg :
      ∫ t in Set.Iic x, Real.exp (-(t ^ 2) / 2) =
        ∫ t in Set.Ioi (-x), Real.exp (-(t ^ 2) / 2) := by
    have h1 := integral_comp_neg_Ioi (c := -x) (f := fun t : ℝ => Real.exp (-(t ^ 2) / 2))
    simp only [neg_sq, neg_neg] at h1
    exact h1.symm
  rw [hneg]
  have hsub := integral_comp_mul_left_Ioi
    (g := fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (-(x / Real.sqrt 2)) hsqrt2
  have hlim : Real.sqrt 2 * -(x / Real.sqrt 2) = -x := by
    field_simp [hsqrt2.ne']
  have hintegrand :
      (fun s : ℝ => Real.exp (-((Real.sqrt 2 * s) ^ 2) / 2)) =
        fun s : ℝ => Real.exp (-(s ^ 2)) := by
    funext s
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hlim, hintegrand, smul_eq_mul] at hsub
  have hint_eq :
      ∫ t in Set.Ioi (-x), Real.exp (-(t ^ 2) / 2) =
        Real.sqrt 2 * ∫ s in Set.Ioi (-(x / Real.sqrt 2)), Real.exp (-(s ^ 2)) := by
    have h2 : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * ∫ t in Set.Ioi (-x), Real.exp (-(t ^ 2) / 2)) =
        Real.sqrt 2 * ∫ s in Set.Ioi (-(x / Real.sqrt 2)), Real.exp (-(s ^ 2)) :=
      congrArg (Real.sqrt 2 * ·) hsub.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt2.ne', one_mul] at h2
  rw [hint_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hsqrt2.ne', hsqrtpi.ne']

/-- Lower-tail `erfcx` representation of `Φ(√2 * a)` (used when `a ≤ 0` so `-a ≥ 0`):
`Φ(√2 * a) = (1 / 2) * exp(-a²) * erfcx(-a)`. -/
theorem stdNormalCdf_eq_half_erfcx_neg (a : ℝ) :
    stdNormalCdf (Real.sqrt 2 * a) = (1 / 2 : ℝ) * (Real.exp (-(a ^ 2)) * erfcx (-a)) := by
  rw [stdNormalCdf_eq_half_erfc]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mul_div_cancel_left₀ a hsqrt2, erfc_eq_exp_neg_sq_mul_erfcx, neg_sq]

/-- Upper-tail `erfcx` representation of `Φ(√2 * a)` (used when `a ≥ 0`):
`Φ(√2 * a) = 1 - (1 / 2) * exp(-a²) * erfcx(a)`. -/
theorem stdNormalCdf_eq_one_sub_half_erfcx (a : ℝ) :
    stdNormalCdf (Real.sqrt 2 * a) = 1 - (1 / 2 : ℝ) * (Real.exp (-(a ^ 2)) * erfcx a) := by
  rw [stdNormalCdf_eq_half_erfc]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mul_div_cancel_left₀ a hsqrt2, erfc_reflection, erfc_eq_exp_neg_sq_mul_erfcx]
  ring

/-- Upper-boundary reflection offset `δ_k^+ = 1 - w - 2 k`. -/
def wienerDeltaUpper (w : ℝ) (k : ℤ) : ℝ :=
  1 - w - 2 * (k : ℝ)

/-- Lower-boundary reflection offset `δ_k^- = -w - 2 k`. -/
def wienerDeltaLower (w : ℝ) (k : ℤ) : ℝ :=
  -w - 2 * (k : ℝ)

/-- General algebraic exponent identity behind the small-time `erfcx` Wiener survival
factorization: for any nonzero `u`, `2 k μ - (δ - μ u)² / (2 u)` separates into a purely
nonpositive Gaussian term `-(δ² / (2 u))`, a drift tilt `μ (δ + 2 k)`, and `-½ μ² u`. -/
theorem wiener_erfcx_exponent_identity_general {u : ℝ} (hu : u ≠ 0) (μ δ : ℝ) (k : ℤ) :
    2 * (k : ℝ) * μ - (δ - μ * u) ^ 2 / (2 * u) =
      -(δ ^ 2 / (2 * u)) + μ * (δ + 2 * (k : ℝ)) - (1 / 2 : ℝ) * μ ^ 2 * u := by
  field_simp [hu]
  ring

/-- Exact `k`-independence of the small-time `erfcx` drift tilt: for `u > 0` and either
reflection offset `δ_k ∈ {1 - w - 2 k, -w - 2 k}`,
`2 k μ - (δ_k - μ u)² / (2 u) = -(δ_k² / (2 u)) + μ (δ_k + 2 k) - ½ μ² u`
and `δ_k + 2 k ∈ {1 - w, -w}` is strictly independent of `k`. -/
theorem wiener_erfcx_exponent_identity {u : ℝ} (hu : 0 < u) (w μ : ℝ) (k : ℤ)
    (δ : ℝ) (hδ : δ = wienerDeltaUpper w k ∨ δ = wienerDeltaLower w k) :
    2 * (k : ℝ) * μ - (δ - μ * u) ^ 2 / (2 * u) =
      -(δ ^ 2 / (2 * u)) + μ * (δ + 2 * (k : ℝ)) - (1 / 2 : ℝ) * μ ^ 2 * u ∧
      (δ + 2 * (k : ℝ) = 1 - w ∨ δ + 2 * (k : ℝ) = -w) := by
  refine ⟨wiener_erfcx_exponent_identity_general hu.ne' μ δ k, ?_⟩
  rcases hδ with rfl | rfl
  · left
    unfold wienerDeltaUpper
    ring
  · right
    unfold wienerDeltaLower
    ring

/-- Upper-reflection specialization (`δ_k = 1 - w - 2 k`): the drift tilt equals
`μ (1 - w) - ½ μ² u`, independent of `k`. -/
theorem wiener_erfcx_exponent_upper {u : ℝ} (hu : 0 < u) (w μ : ℝ) (k : ℤ) :
    2 * (k : ℝ) * μ - (wienerDeltaUpper w k - μ * u) ^ 2 / (2 * u) =
      -(wienerDeltaUpper w k ^ 2 / (2 * u)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u := by
  have h := wiener_erfcx_exponent_identity_general hu.ne' μ (wienerDeltaUpper w k) k
  have hk : wienerDeltaUpper w k + 2 * (k : ℝ) = 1 - w := by
    unfold wienerDeltaUpper
    ring
  rw [hk] at h
  exact h

/-- Lower-reflection specialization (`δ_k = -w - 2 k`): the drift tilt equals
`-μ w - ½ μ² u`, independent of `k`. -/
theorem wiener_erfcx_exponent_lower {u : ℝ} (hu : 0 < u) (w μ : ℝ) (k : ℤ) :
    2 * (k : ℝ) * μ - (wienerDeltaLower w k - μ * u) ^ 2 / (2 * u) =
      -(wienerDeltaLower w k ^ 2 / (2 * u)) - μ * w - (1 / 2 : ℝ) * μ ^ 2 * u := by
  have h := wiener_erfcx_exponent_identity_general hu.ne' μ (wienerDeltaLower w k) k
  have hk : wienerDeltaLower w k + 2 * (k : ℝ) = -w := by
    unfold wienerDeltaLower
    ring
  rw [hk] at h
  linarith

/-- The `k`-dependent Gaussian exponent `-(δ² / (2 u))` is always nonpositive for `u > 0`,
so `exp(-(δ² / (2 u))) ∈ (0, 1]` never overflows. -/
theorem wiener_erfcx_gaussian_exponent_nonpos {u : ℝ} (hu : 0 < u) (δ : ℝ) :
    -(δ ^ 2 / (2 * u)) ≤ 0 ∧
      0 < Real.exp (-(δ ^ 2 / (2 * u))) ∧
      Real.exp (-(δ ^ 2 / (2 * u))) ≤ 1 := by
  have hnn : 0 ≤ δ ^ 2 / (2 * u) := div_nonneg (sq_nonneg δ) (by linarith)
  have hle : -(δ ^ 2 / (2 * u)) ≤ 0 := neg_nonpos.mpr hnn
  exact ⟨hle, Real.exp_pos _, Real.exp_le_one_iff.mpr hle⟩

/-- Exponential-space `erfcx` factorization for the direct reflection family at
`z_k = (δ - μ u) / √(2 u)` (`z_k² = (δ - μ u)² / (2 u)`):
- Direct branch (`z_k ≥ 0`): `exp(2 k μ) * erfc(z_k)` factors into the `k`-independent drift
  factor `exp(μ (δ + 2 k) - ½ μ² u)` times `exp(-(δ² / (2 u))) * erfcx(z_k)` with
  `exp(-(δ² / (2 u))) ∈ (0, 1]` and `erfcx(z_k) ∈ (0, 1]`.
- Reflected branch (`z_k < 0`, matching `numenomics-ir/src/wiener.rs:465-477`): applies
  `erfc(z_k) = 2 - exp(-z_k²) * erfcx(-z_k)` so `erfcx` is evaluated only at `-z_k > 0`. -/
theorem wiener_erfcx_exp_factorization {u : ℝ} (hu : 0 < u) (μ δ : ℝ) (k : ℤ) :
    let z := (δ - μ * u) / Real.sqrt (2 * u)
    Real.exp (2 * (k : ℝ) * μ) * erfc z =
        Real.exp (μ * (δ + 2 * (k : ℝ)) - (1 / 2 : ℝ) * μ ^ 2 * u) *
          (Real.exp (-(δ ^ 2 / (2 * u))) * erfcx z) ∧
      Real.exp (2 * (k : ℝ) * μ) * erfc z =
        2 * Real.exp (2 * (k : ℝ) * μ) -
          Real.exp (μ * (δ + 2 * (k : ℝ)) - (1 / 2 : ℝ) * μ ^ 2 * u) *
            (Real.exp (-(δ ^ 2 / (2 * u))) * erfcx (-z)) := by
  intro z
  have hz2 : z ^ 2 = (δ - μ * u) ^ 2 / (2 * u) := by
    dsimp only [z]
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have hexp :
      2 * (k : ℝ) * μ + -(z ^ 2) =
        (μ * (δ + 2 * (k : ℝ)) - (1 / 2 : ℝ) * μ ^ 2 * u) + -(δ ^ 2 / (2 * u)) := by
    rw [hz2]
    have h := wiener_erfcx_exponent_identity_general hu.ne' μ δ k
    linarith
  constructor
  · rw [erfc_eq_exp_neg_sq_mul_erfcx, ← mul_assoc, ← Real.exp_add, hexp, Real.exp_add, mul_assoc]
  · rw [erfc_eq_two_sub_exp_neg_sq_mul_erfcx_neg, mul_sub, ← mul_assoc, ← Real.exp_add, hexp,
      Real.exp_add]
    ring

/-- Upper-boundary image-charge reflection offset `δ_k^{img,+} = 1 + w - 2 k`. -/
def wienerDeltaImageUpper (w : ℝ) (k : ℤ) : ℝ :=
  1 + w - 2 * (k : ℝ)

/-- Lower-boundary image-charge reflection offset `δ_k^{img,-} = w - 2 k`. -/
def wienerDeltaImageLower (w : ℝ) (k : ℤ) : ℝ :=
  w - 2 * (k : ℝ)

/-- General algebraic exponent identity for the image-charge terms of the small-time `erfcx`
Wiener survival series (prefactor `exp(2 (k - w) μ)`): separates into a nonpositive Gaussian
exponent `-(δ² / (2 u))`, a tilt `μ (δ + 2 k - 2 w)`, and `-½ μ² u`. -/
theorem wiener_erfcx_image_exponent_identity_general {u : ℝ} (hu : u ≠ 0) (w μ δ : ℝ) (k : ℤ) :
    2 * ((k : ℝ) - w) * μ - (δ - μ * u) ^ 2 / (2 * u) =
      -(δ ^ 2 / (2 * u)) + μ * (δ + 2 * (k : ℝ) - 2 * w) - (1 / 2 : ℝ) * μ ^ 2 * u := by
  field_simp [hu]
  ring

/-- Upper image-charge specialization (`δ_k = 1 + w - 2 k`, prefactor `exp(2 (k - w) μ)`):
yields the exact same `k`-independent drift tilt `μ (1 - w) - ½ μ² u` as the direct upper
reflection term. -/
theorem wiener_erfcx_image_exponent_upper {u : ℝ} (hu : u ≠ 0) (w μ : ℝ) (k : ℤ) :
    2 * ((k : ℝ) - w) * μ - (wienerDeltaImageUpper w k - μ * u) ^ 2 / (2 * u) =
      -(wienerDeltaImageUpper w k ^ 2 / (2 * u)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u := by
  unfold wienerDeltaImageUpper
  field_simp [hu]
  ring

/-- Lower image-charge specialization (`δ_k = w - 2 k`, prefactor `exp(2 (k - w) μ)`):
yields the exact same `k`-independent drift tilt `-μ w - ½ μ² u` as the direct lower
reflection term. -/
theorem wiener_erfcx_image_exponent_lower {u : ℝ} (hu : u ≠ 0) (w μ : ℝ) (k : ℤ) :
    2 * ((k : ℝ) - w) * μ - (wienerDeltaImageLower w k - μ * u) ^ 2 / (2 * u) =
      -(wienerDeltaImageLower w k ^ 2 / (2 * u)) - μ * w - (1 / 2 : ℝ) * μ ^ 2 * u := by
  unfold wienerDeltaImageLower
  field_simp [hu]
  ring

/-- Exact `k`-independence of the image-charge small-time `erfcx` drift tilt: for `u > 0` and
either image-charge reflection offset `δ_k ∈ {1 + w - 2 k, w - 2 k}` with prefactor
`exp(2 (k - w) μ)`, `δ_k + 2 k - 2 w ∈ {1 - w, -w}` is strictly independent of `k` and matches
the direct reflection tilts identically. -/
theorem wiener_erfcx_image_exponent_identity {u : ℝ} (hu : 0 < u) (w μ : ℝ) (k : ℤ)
    (δ : ℝ) (hδ : δ = wienerDeltaImageUpper w k ∨ δ = wienerDeltaImageLower w k) :
    2 * ((k : ℝ) - w) * μ - (δ - μ * u) ^ 2 / (2 * u) =
      -(δ ^ 2 / (2 * u)) + μ * (δ + 2 * (k : ℝ) - 2 * w) - (1 / 2 : ℝ) * μ ^ 2 * u ∧
      (δ + 2 * (k : ℝ) - 2 * w = 1 - w ∨ δ + 2 * (k : ℝ) - 2 * w = -w) := by
  refine ⟨wiener_erfcx_image_exponent_identity_general hu.ne' w μ δ k, ?_⟩
  rcases hδ with rfl | rfl
  · left
    unfold wienerDeltaImageUpper
    ring
  · right
    unfold wienerDeltaImageLower
    ring

/-- Exponential-space `erfcx` factorization for the image-charge family at
`z_k = (δ - μ u) / √(2 u)` (`z_k² = (δ - μ u)² / (2 u)`):
- Direct branch (`z_k ≥ 0`): hoists `exp(μ (δ + 2 k - 2 w) - ½ μ² u)` and leaves
  `exp(-(δ² / (2 u))) * erfcx(z_k)` bounded in `(0, 1]`.
- Reflected branch (`z_k < 0`, matching `numenomics-ir/src/wiener.rs:465-477`): applies
  `erfc(z_k) = 2 - exp(-z_k²) * erfcx(-z_k)` so `erfcx` is evaluated only at `-z_k > 0`. -/
theorem wiener_erfcx_image_exp_factorization {u : ℝ} (hu : 0 < u) (w μ δ : ℝ) (k : ℤ) :
    let z := (δ - μ * u) / Real.sqrt (2 * u)
    Real.exp (2 * ((k : ℝ) - w) * μ) * erfc z =
        Real.exp (μ * (δ + 2 * (k : ℝ) - 2 * w) - (1 / 2 : ℝ) * μ ^ 2 * u) *
          (Real.exp (-(δ ^ 2 / (2 * u))) * erfcx z) ∧
      Real.exp (2 * ((k : ℝ) - w) * μ) * erfc z =
        2 * Real.exp (2 * ((k : ℝ) - w) * μ) -
          Real.exp (μ * (δ + 2 * (k : ℝ) - 2 * w) - (1 / 2 : ℝ) * μ ^ 2 * u) *
            (Real.exp (-(δ ^ 2 / (2 * u))) * erfcx (-z)) := by
  intro z
  have hz2 : z ^ 2 = (δ - μ * u) ^ 2 / (2 * u) := by
    dsimp only [z]
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have hexp :
      2 * ((k : ℝ) - w) * μ + -(z ^ 2) =
        (μ * (δ + 2 * (k : ℝ) - 2 * w) - (1 / 2 : ℝ) * μ ^ 2 * u) + -(δ ^ 2 / (2 * u)) := by
    rw [hz2]
    have h := wiener_erfcx_image_exponent_identity_general hu.ne' w μ δ k
    linarith
  constructor
  · rw [erfc_eq_exp_neg_sq_mul_erfcx, ← mul_assoc, ← Real.exp_add, hexp, Real.exp_add, mul_assoc]
  · rw [erfc_eq_two_sub_exp_neg_sq_mul_erfcx_neg, mul_sub, ← mul_assoc, ← Real.exp_add, hexp,
      Real.exp_add]
    ring

/-- Exact three-branch sign-split identity matching `eval_pair` in
`numenomics-ir/src/wiener.rs:451-484`: for `u > 0`, arbitrary reflection endpoints `d₁, d₀`,
drift `μ`, prefactor `pref`, and shift `c_shift`, letting
`a₁ = (d₁ - μ u) / √(2 u)`, `a₀ = (d₀ - μ u) / √(2 u)`,
`e₁ = pref - (d₁ - μ u)² / (2 u) - c_shift`, and `e₀ = pref - (d₀ - μ u)² / (2 u) - c_shift`:
1. Both nonpositive (`a₀ ≤ a₁ ≤ 0`): `½ exp(e₁) erfcx(-a₁) - ½ exp(e₀) erfcx(-a₀)` (lines 467-470).
2. Both nonnegative (`0 ≤ a₀ ≤ a₁`): `½ exp(e₀) erfcx(a₀) - ½ exp(e₁) erfcx(a₁)` (lines 471-474).
3. Straddling (`a₀ < 0 < a₁`): `exp(pref - c_shift) - ½ exp(e₁) erfcx(a₁) - ½ exp(e₀) erfcx(-a₀)`
   (lines 475-483; subtracting `exp(pref - c_shift)` when `skip_unit` is true gives `-(t₁ + t₀)`).
In every branch, `erfcx` is evaluated solely on nonnegative arguments (`∈ (0, 1]`). -/
theorem wiener_erfcx_pair_sign_split {u : ℝ} (hu : 0 < u)
    (d₁ d₀ μ pref c_shift : ℝ) :
    let a₁ := (d₁ - μ * u) / Real.sqrt (2 * u)
    let a₀ := (d₀ - μ * u) / Real.sqrt (2 * u)
    let e₁ := pref - (d₁ - μ * u) ^ 2 / (2 * u) - c_shift
    let e₀ := pref - (d₀ - μ * u) ^ 2 / (2 * u) - c_shift
    let lhs := Real.exp (pref - c_shift) *
      (stdNormalCdf ((d₁ - μ * u) / Real.sqrt u) - stdNormalCdf ((d₀ - μ * u) / Real.sqrt u))
    lhs = (1 / 2 : ℝ) * (Real.exp e₁ * erfcx (-a₁)) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) ∧
      lhs = (1 / 2 : ℝ) * (Real.exp e₀ * erfcx a₀) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) ∧
      lhs = Real.exp (pref - c_shift) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) := by
  intro a₁ a₀ e₁ e₀ lhs
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have harg : ∀ d : ℝ, (d - μ * u) / Real.sqrt u =
      Real.sqrt 2 * ((d - μ * u) / Real.sqrt (2 * u)) := fun d => by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hsqrt2_pos.ne', hsqrtu_pos.ne']
  have ha1_sq : a₁ ^ 2 = (d₁ - μ * u) ^ 2 / (2 * u) := by
    dsimp only [a₁]
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have ha0_sq : a₀ ^ 2 = (d₀ - μ * u) ^ 2 / (2 * u) := by
    dsimp only [a₀]
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have he1 : Real.exp (pref - c_shift) * Real.exp (-(a₁ ^ 2)) = Real.exp e₁ := by
    rw [← Real.exp_add, ha1_sq]
    congr 1
    dsimp only [e₁]
    ring
  have he0 : Real.exp (pref - c_shift) * Real.exp (-(a₀ ^ 2)) = Real.exp e₀ := by
    rw [← Real.exp_add, ha0_sq]
    congr 1
    dsimp only [e₀]
    ring
  have h1 : lhs = (1 / 2 : ℝ) * (Real.exp e₁ * erfcx (-a₁)) -
      (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) := by
    dsimp only [lhs]
    rw [harg d₁, harg d₀, stdNormalCdf_eq_half_erfcx_neg a₁, stdNormalCdf_eq_half_erfcx_neg a₀]
    calc
      Real.exp (pref - c_shift) *
          ((1 / 2 : ℝ) * (Real.exp (-(a₁ ^ 2)) * erfcx (-a₁)) -
            (1 / 2 : ℝ) * (Real.exp (-(a₀ ^ 2)) * erfcx (-a₀)))
          = (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₁ ^ 2))) * erfcx (-a₁)) -
            (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₀ ^ 2))) * erfcx (-a₀)) := by
            ring
      _ = _ := by rw [he1, he0]
  have h2 : lhs = (1 / 2 : ℝ) * (Real.exp e₀ * erfcx a₀) -
      (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) := by
    dsimp only [lhs]
    rw [harg d₁, harg d₀, stdNormalCdf_eq_one_sub_half_erfcx a₁,
      stdNormalCdf_eq_one_sub_half_erfcx a₀]
    calc
      Real.exp (pref - c_shift) *
          ((1 - (1 / 2 : ℝ) * (Real.exp (-(a₁ ^ 2)) * erfcx a₁)) -
            (1 - (1 / 2 : ℝ) * (Real.exp (-(a₀ ^ 2)) * erfcx a₀)))
          = (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₀ ^ 2))) * erfcx a₀) -
            (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₁ ^ 2))) * erfcx a₁) := by
            ring
      _ = _ := by rw [he1, he0]
  have h3 : lhs = Real.exp (pref - c_shift) -
      (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) -
      (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) := by
    dsimp only [lhs]
    rw [harg d₁, harg d₀, stdNormalCdf_eq_one_sub_half_erfcx a₁,
      stdNormalCdf_eq_half_erfcx_neg a₀]
    calc
      Real.exp (pref - c_shift) *
          ((1 - (1 / 2 : ℝ) * (Real.exp (-(a₁ ^ 2)) * erfcx a₁)) -
            (1 / 2 : ℝ) * (Real.exp (-(a₀ ^ 2)) * erfcx (-a₀)))
          = Real.exp (pref - c_shift) -
            (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₁ ^ 2))) * erfcx a₁) -
            (1 / 2 : ℝ) * ((Real.exp (pref - c_shift) * Real.exp (-(a₀ ^ 2))) * erfcx (-a₀)) := by
            ring
      _ = _ := by rw [he1, he0]
  exact ⟨h1, h2, h3⟩

/-- Direct-family specialization of `wiener_erfcx_pair_sign_split` using the `k`-independent
exponents `e₁ = μ (1 - w) - ½ μ² u - (δ_k^+)² / (2 u) - c_shift` and
`e₀ = -μ w - ½ μ² u - (δ_k^-)² / (2 u) - c_shift`, matching `wiener.rs:448-484` identically. -/
theorem wiener_erfcx_direct_pair_sign_split {u : ℝ} (hu : 0 < u)
    (w μ c_shift : ℝ) (k : ℤ) :
    let d₁ := wienerDeltaUpper w k
    let d₀ := wienerDeltaLower w k
    let pref := 2 * (k : ℝ) * μ
    let a₁ := (d₁ - μ * u) / Real.sqrt (2 * u)
    let a₀ := (d₀ - μ * u) / Real.sqrt (2 * u)
    let e₁ := (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u) - d₁ ^ 2 / (2 * u) - c_shift
    let e₀ := (-(μ * w) - (1 / 2 : ℝ) * μ ^ 2 * u) - d₀ ^ 2 / (2 * u) - c_shift
    let lhs := Real.exp (pref - c_shift) *
      (stdNormalCdf ((d₁ - μ * u) / Real.sqrt u) - stdNormalCdf ((d₀ - μ * u) / Real.sqrt u))
    lhs = (1 / 2 : ℝ) * (Real.exp e₁ * erfcx (-a₁)) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) ∧
      lhs = (1 / 2 : ℝ) * (Real.exp e₀ * erfcx a₀) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) ∧
      lhs = Real.exp (pref - c_shift) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) := by
  intro d₁ d₀ pref a₁ a₀ e₁ e₀ lhs
  have h := wiener_erfcx_pair_sign_split hu d₁ d₀ μ pref c_shift
  have he1 : pref - (d₁ - μ * u) ^ 2 / (2 * u) - c_shift = e₁ := by
    have hup := wiener_erfcx_exponent_upper hu w μ k
    dsimp only [pref, d₁, e₁]
    linarith
  have he0 : pref - (d₀ - μ * u) ^ 2 / (2 * u) - c_shift = e₀ := by
    have hlo := wiener_erfcx_exponent_lower hu w μ k
    dsimp only [pref, d₀, e₀]
    linarith
  simpa only [he1, he0] using h

/-- Image-charge specialization of `wiener_erfcx_pair_sign_split` using the identical
`k`-independent drift tilts `μ (1 - w) - ½ μ² u` and `-μ w - ½ μ² u`, matching
`wiener.rs:448-484` identically. -/
theorem wiener_erfcx_image_pair_sign_split {u : ℝ} (hu : 0 < u)
    (w μ c_shift : ℝ) (k : ℤ) :
    let d₁ := wienerDeltaImageUpper w k
    let d₀ := wienerDeltaImageLower w k
    let pref := 2 * ((k : ℝ) - w) * μ
    let a₁ := (d₁ - μ * u) / Real.sqrt (2 * u)
    let a₀ := (d₀ - μ * u) / Real.sqrt (2 * u)
    let e₁ := (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u) - d₁ ^ 2 / (2 * u) - c_shift
    let e₀ := (-(μ * w) - (1 / 2 : ℝ) * μ ^ 2 * u) - d₀ ^ 2 / (2 * u) - c_shift
    let lhs := Real.exp (pref - c_shift) *
      (stdNormalCdf ((d₁ - μ * u) / Real.sqrt u) - stdNormalCdf ((d₀ - μ * u) / Real.sqrt u))
    lhs = (1 / 2 : ℝ) * (Real.exp e₁ * erfcx (-a₁)) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) ∧
      lhs = (1 / 2 : ℝ) * (Real.exp e₀ * erfcx a₀) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) ∧
      lhs = Real.exp (pref - c_shift) -
            (1 / 2 : ℝ) * (Real.exp e₁ * erfcx a₁) -
            (1 / 2 : ℝ) * (Real.exp e₀ * erfcx (-a₀)) := by
  intro d₁ d₀ pref a₁ a₀ e₁ e₀ lhs
  have h := wiener_erfcx_pair_sign_split hu d₁ d₀ μ pref c_shift
  have he1 : pref - (d₁ - μ * u) ^ 2 / (2 * u) - c_shift = e₁ := by
    have hup := wiener_erfcx_image_exponent_upper hu.ne' w μ k
    dsimp only [pref, d₁, e₁]
    linarith
  have he0 : pref - (d₀ - μ * u) ^ 2 / (2 * u) - c_shift = e₀ := by
    have hlo := wiener_erfcx_image_exponent_lower hu.ne' w μ k
    dsimp only [pref, d₀, e₀]
    linarith
  simpa only [he1, he0] using h

/-! ## 2. Overflow-Free Large-Time Spectral Factorization -/

/-- Overflow-free shift `M = max(-μ w, μ (1 - w))` for the large-time spectral expansion. -/
def wienerLargeTimeShift (w μ : ℝ) : ℝ :=
  max (-μ * w) (μ * (1 - w))

/-- Unshifted `k`-th large-time spectral mode factor
`exp(-μ w - ½ μ² u) (1 - (-1)^k exp(μ)) exp(-½ k² π² u)`. -/
def wienerLargeTimeMode (u w μ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u) *
    (1 - (-1 : ℝ) ^ k * Real.exp μ) *
    Real.exp (-((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u))

/-- Shifted signed bracket `exp(-μ w - M) - (-1)^k exp(μ (1 - w) - M)`. -/
def wienerLargeTimeShiftedBracket (w μ M : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-μ * w - M) - (-1 : ℝ) ^ k * Real.exp (μ * (1 - w) - M)

/-- Shifted `k`-th spectral decay factor `exp(-½ (k² - 1) π² u)`. -/
def wienerLargeTimeDecay (u : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u))

/-- Exact overflow-free large-time spectral factorization for any shift `M ∈ ℝ` and every
mode `k : ℕ` (in particular every `k ≥ 1`, `u > 0`, `w ∈ (0, 1)`, `μ ∈ ℝ`). -/
theorem wiener_large_time_shift_equiv (M u w μ : ℝ) (k : ℕ) :
    Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u) *
        (1 - (-1 : ℝ) ^ k * Real.exp μ) *
        Real.exp (-((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u)) =
      Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
        (Real.exp (-μ * w - M) - (-1 : ℝ) ^ k * Real.exp (μ * (1 - w) - M)) *
        Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u)) := by
  have hlhs :
      Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u) *
          (1 - (-1 : ℝ) ^ k * Real.exp μ) *
          Real.exp (-((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u)) =
        Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u -
            (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) -
          (-1 : ℝ) ^ k *
            Real.exp (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u -
              (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) := by
    rw [mul_sub, mul_one, sub_mul]
    congr 1
    · rw [← Real.exp_add]
      congr 1
    · calc
        Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u) * ((-1 : ℝ) ^ k * Real.exp μ) *
            Real.exp (-((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u))
            = (-1 : ℝ) ^ k *
                (Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u) * Real.exp μ *
                  Real.exp (-((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u))) := by ring
        _ = (-1 : ℝ) ^ k *
              Real.exp (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u -
                (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
  have hrhs :
      Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
          (Real.exp (-μ * w - M) - (-1 : ℝ) ^ k * Real.exp (μ * (1 - w) - M)) *
          Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u)) =
        Real.exp (-μ * w - (1 / 2 : ℝ) * μ ^ 2 * u -
            (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) -
          (-1 : ℝ) ^ k *
            Real.exp (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u -
              (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) := by
    rw [mul_sub, sub_mul]
    congr 1
    · rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · calc
        Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
            ((-1 : ℝ) ^ k * Real.exp (μ * (1 - w) - M)) *
            Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u))
            = (-1 : ℝ) ^ k *
                (Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
                  Real.exp (μ * (1 - w) - M) *
                  Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u))) := by ring
        _ = (-1 : ℝ) ^ k *
              Real.exp (μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * u -
                (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2 * u) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
  rw [hlhs, hrhs]

/-- Finite partial-sum spectral factorization for `∑ k = 1..K` with arbitrary mode weights `c k`. -/
theorem wiener_large_time_shift_finset_sum (M u w μ : ℝ) (c : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, c k * wienerLargeTimeMode u w μ k =
      Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
        ∑ k ∈ Finset.Icc 1 K,
          c k * wienerLargeTimeShiftedBracket w μ M k * wienerLargeTimeDecay u k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wienerLargeTimeMode wienerLargeTimeShiftedBracket wienerLargeTimeDecay
  rw [wiener_large_time_shift_equiv M u w μ k]
  ring

/-- Infinite-series (`tsum` over `k ≥ 1`, indexed by `k + 1`) spectral factorization. -/
theorem wiener_large_time_shift_tsum (M u w μ : ℝ) (c : ℕ → ℝ) :
    ∑' k : ℕ, c (k + 1) * wienerLargeTimeMode u w μ (k + 1) =
      Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u) *
        ∑' k : ℕ,
          c (k + 1) * wienerLargeTimeShiftedBracket w μ M (k + 1) *
            wienerLargeTimeDecay u (k + 1) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold wienerLargeTimeMode wienerLargeTimeShiftedBracket wienerLargeTimeDecay
  rw [wiener_large_time_shift_equiv M u w μ (k + 1)]
  ring

/-- At `M = max(-μ w, μ (1 - w))`, both shifted exponents are nonpositive and both inner
exponentials lie in `(0, 1]`. -/
theorem wiener_large_time_exponents_nonpos (w μ : ℝ) :
    let M := wienerLargeTimeShift w μ
    (-μ * w - M ≤ 0 ∧ μ * (1 - w) - M ≤ 0) ∧
      (0 < Real.exp (-μ * w - M) ∧ Real.exp (-μ * w - M) ≤ 1) ∧
      (0 < Real.exp (μ * (1 - w) - M) ∧ Real.exp (μ * (1 - w) - M) ≤ 1) := by
  intro M
  have h1 : -μ * w - M ≤ 0 := sub_nonpos.mpr (le_max_left (-μ * w) (μ * (1 - w)))
  have h2 : μ * (1 - w) - M ≤ 0 := sub_nonpos.mpr (le_max_right (-μ * w) (μ * (1 - w)))
  exact ⟨⟨h1, h2⟩, ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr h1⟩,
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr h2⟩⟩

/-- For every mode `k ≥ 1` and `u > 0`, the shifted spectral decay exponent
`-½ (k² - 1) π² u` is nonpositive and `wienerLargeTimeDecay u k ∈ (0, 1]`. -/
theorem wiener_large_time_decay_bounds {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    -((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u) ≤ 0 ∧
      0 < wienerLargeTimeDecay u k ∧
      wienerLargeTimeDecay u k ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by nlinarith
  have hexp : -((1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u) ≤ 0 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 - 1) * Real.pi ^ 2 * u := by positivity
    linarith
  exact ⟨hexp, Real.exp_pos _, Real.exp_le_one_iff.mpr hexp⟩

/-- Sharp parity-aware bounds on the shifted signed bracket
`B_k = exp(-μ w - M) - (-1)^k exp(μ (1 - w) - M)` at `M = max(-μ w, μ (1 - w))`:
- For even `k`, `B_k ∈ (-1, 1)` (hence `|B_k| ≤ 1`).
- For odd `k`, `B_k ∈ (1, 2]` (attaining `2` when `μ = 0`, where `1 - (-1)^1 · 1 = 2`).
- Uniformly for every `k : ℕ`, `B_k ∈ (-1, 2]` and `|B_k| ≤ 2`, with zero overflow for
  arbitrarily large `|μ|`. -/
theorem wiener_large_time_bracket_bounds (w μ : ℝ) (k : ℕ) :
    let M := wienerLargeTimeShift w μ
    let B := wienerLargeTimeShiftedBracket w μ M k
    (Even k → -1 < B ∧ B < 1 ∧ |B| ≤ 1) ∧
      (Odd k → 1 < B ∧ B ≤ 2) ∧
      (-1 < B ∧ B ≤ 2 ∧ |B| ≤ 2) := by
  intro M B
  have hexp := wiener_large_time_exponents_nonpos w μ
  set a := Real.exp (-μ * w - M)
  set b := Real.exp (μ * (1 - w) - M)
  have ha0 : 0 < a := hexp.2.1.1
  have ha1 : a ≤ 1 := hexp.2.1.2
  have hb0 : 0 < b := hexp.2.2.1
  have hb1 : b ≤ 1 := hexp.2.2.2
  have hmax_one : a = 1 ∨ b = 1 := by
    rcases le_total (-μ * w) (μ * (1 - w)) with hle | hle
    · right
      have hM : M = μ * (1 - w) := max_eq_right hle
      change Real.exp (μ * (1 - w) - M) = 1
      rw [hM, sub_self, Real.exp_zero]
    · left
      have hM : M = -μ * w := max_eq_left hle
      change Real.exp (-μ * w - M) = 1
      rw [hM, sub_self, Real.exp_zero]
  have heven : Even k → -1 < B ∧ B < 1 ∧ |B| ≤ 1 := by
    intro hk
    have hpow : (-1 : ℝ) ^ k = 1 := hk.neg_one_pow
    have hB : B = a - b := by
      dsimp only [B, wienerLargeTimeShiftedBracket, a, b]
      rw [hpow, one_mul]
    rw [hB]
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hodd : Odd k → 1 < B ∧ B ≤ 2 := by
    intro hk
    have hpow : (-1 : ℝ) ^ k = -1 := hk.neg_one_pow
    have hB : B = a + b := by
      dsimp only [B, wienerLargeTimeShiftedBracket, a, b]
      rw [hpow]
      ring
    rw [hB]
    refine ⟨?_, by linarith⟩
    rcases hmax_one with ha | hb <;> linarith
  refine ⟨heven, hodd, ?_⟩
  rcases Nat.even_or_odd k with hk | hk
  · have h := heven hk
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  · have h := hodd hk
    exact ⟨by linarith [h.1], h.2, abs_le.mpr ⟨by linarith [h.1], h.2⟩⟩

/-- Summability of both the shifted and unshifted large-time Wiener spectral series for any
`u > 0` and any bounded mode-weight sequence `c : ℕ → ℝ` (for instance, the drift-dependent
Dirichlet survival weight `c k = 2 k π sin(k π w) / (μ² + (k π)²)`). -/
theorem wiener_large_time_summable_of_bounded {u : ℝ} (hu : 0 < u) (w μ M : ℝ)
    (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ k : ℕ, |c (k + 1)| ≤ C) :
    Summable (fun k : ℕ =>
        c (k + 1) * wienerLargeTimeShiftedBracket w μ M (k + 1) *
          wienerLargeTimeDecay u (k + 1)) ∧
      Summable (fun k : ℕ => c (k + 1) * wienerLargeTimeMode u w μ (k + 1)) := by
  set r : ℝ := Real.exp (-((1 / 2 : ℝ) * Real.pi ^ 2 * u))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  set Bbound : ℝ := Real.exp (-μ * w - M) + Real.exp (μ * (1 - w) - M)
  have hBbound_nn : 0 ≤ Bbound := by positivity
  have hgeom : Summable (fun k : ℕ => (C * Bbound) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (C * Bbound)
  have hshift :
      Summable (fun k : ℕ =>
        c (k + 1) * wienerLargeTimeShiftedBracket w μ M (k + 1) *
          wienerLargeTimeDecay u (k + 1)) := by
    refine Summable.of_norm_bounded hgeom fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hB : |wienerLargeTimeShiftedBracket w μ M (k + 1)| ≤ Bbound := by
      unfold wienerLargeTimeShiftedBracket
      have htri := abs_sub (Real.exp (-μ * w - M))
        ((-1 : ℝ) ^ (k + 1) * Real.exp (μ * (1 - w) - M))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htri
      exact htri
    have hdec_pos : 0 < wienerLargeTimeDecay u (k + 1) := Real.exp_pos _
    have hdec_le : wienerLargeTimeDecay u (k + 1) ≤ r ^ k := by
      unfold wienerLargeTimeDecay
      rw [show r ^ k = Real.exp ((k : ℝ) * (-((1 / 2 : ℝ) * Real.pi ^ 2 * u))) by
        rw [← Real.exp_natCast_mul]]
      apply Real.exp_le_exp.mpr
      have hk_sq : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hpi2u : 0 ≤ (1 / 2 : ℝ) * Real.pi ^ 2 * u := by positivity
      nlinarith
    rw [abs_of_pos hdec_pos]
    have h1 : |c (k + 1)| * |wienerLargeTimeShiftedBracket w μ M (k + 1)| ≤ C * Bbound :=
      mul_le_mul (hc k) hB (abs_nonneg _) hC
    exact mul_le_mul h1 hdec_le hdec_pos.le (mul_nonneg hC hBbound_nn)
  refine ⟨hshift, ?_⟩
  have hscaled := hshift.mul_left (Real.exp (M - (1 / 2 : ℝ) * (μ ^ 2 + Real.pi ^ 2) * u))
  refine hscaled.congr fun k => ?_
  unfold wienerLargeTimeMode wienerLargeTimeShiftedBracket wienerLargeTimeDecay
  rw [wiener_large_time_shift_equiv M u w μ (k + 1)]
  ring

/-- True drift-dependent Dirichlet mode weight
`c_k(w, μ) = 2 k π sin(k π w) / (μ² + (k π)²)` appearing in the large-time Wiener
first-passage survival expansion. -/
def wienerDirichletWeight (w μ : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) * Real.pi * Real.sin ((k : ℝ) * Real.pi * w) / (μ ^ 2 + ((k : ℝ) * Real.pi) ^ 2)

/-- Uniform bound on the drift-dependent Dirichlet survival mode weight:
`|2 k π sin(k π w) / (μ² + (k π)²)| ≤ 2 / π` for every mode `k ≥ 1`, `w ∈ ℝ`, `μ ∈ ℝ`. -/
theorem wiener_dirichlet_weight_bounded (w μ : ℝ) (k : ℕ) :
    |wienerDirichletWeight w μ (k + 1)| ≤ 2 / Real.pi := by
  unfold wienerDirichletWeight
  set x : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hx_ge : Real.pi ≤ x := by
    dsimp only [x]
    nlinarith [Real.pi_pos]
  have hx_pos : 0 < x := lt_of_lt_of_le Real.pi_pos hx_ge
  have hden_pos : 0 < μ ^ 2 + x ^ 2 := by positivity
  have hnum : |2 * ((k + 1 : ℕ) : ℝ) * Real.pi * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * w)| ≤ 2 * x := by
    have heq : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi = 2 * x := by dsimp only [x]; ring
    rw [heq, abs_mul, abs_of_pos (by linarith : 0 < 2 * x)]
    nlinarith [Real.abs_sin_le_one (x * w)]
  rw [abs_div, abs_of_pos hden_pos]
  calc
    |2 * ((k + 1 : ℕ) : ℝ) * Real.pi * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * w)| /
        (μ ^ 2 + x ^ 2)
        ≤ (2 * x) / (μ ^ 2 + x ^ 2) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (2 * x) / (x ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hx_pos)
        nlinarith [sq_nonneg μ]
    _ = 2 / x := by
        have hx_ne : x ≠ 0 := hx_pos.ne'
        field_simp [hx_ne]
    _ ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hx_ge

/-- Direct summability of both the shifted and unshifted large-time Wiener survival series
weighted by the true drift-dependent Dirichlet mode weights
`2 k π sin(k π w) / (μ² + (k π)²)`. -/
theorem wiener_large_time_dirichlet_summable {u : ℝ} (hu : 0 < u) (w μ M : ℝ) :
    Summable (fun k : ℕ =>
        wienerDirichletWeight w μ (k + 1) * wienerLargeTimeShiftedBracket w μ M (k + 1) *
          wienerLargeTimeDecay u (k + 1)) ∧
      Summable (fun k : ℕ =>
        wienerDirichletWeight w μ (k + 1) * wienerLargeTimeMode u w μ (k + 1)) :=
  wiener_large_time_summable_of_bounded hu w μ M (wienerDirichletWeight w μ)
    (div_nonneg (by norm_num) Real.pi_pos.le) (wiener_dirichlet_weight_bounded w μ)

/-! ## 3. Censored + Lapse Mixture Exact Normalization & Strict Positivity -/

/-- Lapse-mixed boundary first-passage density on `(0, T_max]`:
`(1 - ε) f(t) + ε (1 - p_to) / (2 T_max)`. -/
def wienerLapseDensity (T_max ε p_to : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * f t + ε * ((1 - p_to) / (2 * T_max))

/-- Lapse-mixed right-censored timeout mass at `T_max`:
`(1 - ε) S(T_max) + ε p_to`. -/
def wienerLapseTimeout (ε p_to s : ℝ) : ℝ :=
  (1 - ε) * s + ε * p_to

/-- Interval integral of a single lapse-mixed boundary density on `[0, T_max]`. -/
theorem wiener_lapse_boundary_integral {T_max : ℝ} (hT : 0 < T_max) (ε p_to : ℝ)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 T_max) :
    ∫ t in (0 : ℝ)..T_max, wienerLapseDensity T_max ε p_to f t =
      (1 - ε) * (∫ t in (0 : ℝ)..T_max, f t) + ε * (1 - p_to) / 2 := by
  unfold wienerLapseDensity
  rw [intervalIntegral.integral_add (hf.const_mul (1 - ε)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hTne : T_max ≠ 0 := hT.ne'
  field_simp [hTne]

/-- Exact normalization (`NormalizationProvenance::Exact`) of the right-censored Wiener + lapse
mixture: if `(f_u, f_l, S)` integrates/sums to `1` over `(0, T_max]`, then the lapse-mixed
upper density, lower density, and timeout mass integrate/sum to **exact `1`**. -/
theorem wiener_lapse_mixture_proper {T_max : ℝ} (hT : 0 < T_max)
    (f_u f_l S : ℝ → ℝ)
    (hf_u_int : IntervalIntegrable f_u volume 0 T_max)
    (hf_l_int : IntervalIntegrable f_l volume 0 T_max)
    (hproper : (∫ t in (0 : ℝ)..T_max, (f_u t + f_l t)) + S T_max = 1)
    (ε p_to : ℝ) :
    (∫ t in (0 : ℝ)..T_max, wienerLapseDensity T_max ε p_to f_u t) +
      (∫ t in (0 : ℝ)..T_max, wienerLapseDensity T_max ε p_to f_l t) +
      wienerLapseTimeout ε p_to (S T_max) = 1 := by
  rw [wiener_lapse_boundary_integral hT ε p_to f_u hf_u_int,
    wiener_lapse_boundary_integral hT ε p_to f_l hf_l_int]
  unfold wienerLapseTimeout
  have hsum :
      (∫ t in (0 : ℝ)..T_max, f_u t) + (∫ t in (0 : ℝ)..T_max, f_l t) =
        ∫ t in (0 : ℝ)..T_max, (f_u t + f_l t) :=
    (intervalIntegral.integral_add hf_u_int hf_l_int).symm
  calc
    (1 - ε) * (∫ t in (0 : ℝ)..T_max, f_u t) + ε * (1 - p_to) / 2 +
        ((1 - ε) * (∫ t in (0 : ℝ)..T_max, f_l t) + ε * (1 - p_to) / 2) +
        ((1 - ε) * S T_max + ε * p_to)
        = (1 - ε) * (((∫ t in (0 : ℝ)..T_max, f_u t) + (∫ t in (0 : ℝ)..T_max, f_l t)) +
            S T_max) + ε := by ring
    _ = (1 - ε) * ((∫ t in (0 : ℝ)..T_max, (f_u t + f_l t)) + S T_max) + ε := by rw [hsum]
    _ = (1 - ε) * 1 + ε := by rw [hproper]
    _ = 1 := by ring

/-- Nonnegativity of all three lapse-mixture components for `ε ∈ [0, 1]`, `p_to ∈ [0, 1]`,
`f_u, f_l ≥ 0`, and `S T_max ≥ 0`. -/
theorem wiener_lapse_mixture_nonneg {T_max : ℝ} (hT : 0 < T_max)
    {ε p_to : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp0 : 0 ≤ p_to) (hp1 : p_to ≤ 1)
    {f_u f_l S : ℝ → ℝ} (hS : 0 ≤ S T_max)
    {t : ℝ} (hfu : 0 ≤ f_u t) (hfl : 0 ≤ f_l t) :
    0 ≤ wienerLapseDensity T_max ε p_to f_u t ∧
      0 ≤ wienerLapseDensity T_max ε p_to f_l t ∧
      0 ≤ wienerLapseTimeout ε p_to (S T_max) := by
  unfold wienerLapseDensity wienerLapseTimeout
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h1p : 0 ≤ 1 - p_to := sub_nonneg.mpr hp1
  have hlap : 0 ≤ ε * ((1 - p_to) / (2 * T_max)) :=
    mul_nonneg hε0 (div_nonneg h1p (by linarith))
  exact ⟨add_nonneg (mul_nonneg h1ε hfu) hlap,
    add_nonneg (mul_nonneg h1ε hfl) hlap,
    add_nonneg (mul_nonneg h1ε hS) (mul_nonneg hε0 hp0)⟩

/-- Strict positivity of every lapse-mixture term whenever `ε ∈ (0, 1)` and `p_to ∈ (0, 1)`
(so `log_add_exp` is finite everywhere — zero `NaN` / `log(0)` cliffs even where `f_u`, `f_l`,
or `S` vanishes). -/
theorem wiener_lapse_mixture_pos {T_max : ℝ} (hT : 0 < T_max)
    {ε p_to : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hp0 : 0 < p_to) (hp1 : p_to < 1)
    {f_u f_l S : ℝ → ℝ} (hS : 0 ≤ S T_max)
    {t : ℝ} (hfu : 0 ≤ f_u t) (hfl : 0 ≤ f_l t) :
    0 < wienerLapseDensity T_max ε p_to f_u t ∧
      0 < wienerLapseDensity T_max ε p_to f_l t ∧
      0 < wienerLapseTimeout ε p_to (S T_max) := by
  unfold wienerLapseDensity wienerLapseTimeout
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  have h1p : 0 < 1 - p_to := sub_pos.mpr hp1
  have hlap : 0 < ε * ((1 - p_to) / (2 * T_max)) :=
    mul_pos hε0 (div_pos h1p (by linarith))
  have hto : 0 < ε * p_to := mul_pos hε0 hp0
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg h1ε hfu) hlap,
    add_pos_of_nonneg_of_pos (mul_nonneg h1ε hfl) hlap,
    add_pos_of_nonneg_of_pos (mul_nonneg h1ε hS) hto⟩

/-- `Set.Ioc 0 T_max` Lebesgue-integral form of `wiener_lapse_mixture_proper`, together with
`ENNReal` `lintegral` mass `= 1` certifying `NormalizationProvenance::Exact`. -/
theorem wiener_lapse_mixture_lintegral_eq_one {T_max : ℝ} (hT : 0 < T_max)
    (f_u f_l S : ℝ → ℝ)
    (hf_u_int : IntegrableOn f_u (Set.Ioc 0 T_max) volume)
    (hf_l_int : IntegrableOn f_l (Set.Ioc 0 T_max) volume)
    (hf_u_nn : ∀ t ∈ Set.Ioc 0 T_max, 0 ≤ f_u t)
    (hf_l_nn : ∀ t ∈ Set.Ioc 0 T_max, 0 ≤ f_l t)
    (hS_nn : 0 ≤ S T_max)
    (hproper : (∫ t in Set.Ioc 0 T_max, (f_u t + f_l t)) + S T_max = 1)
    {ε p_to : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp0 : 0 ≤ p_to) (hp1 : p_to ≤ 1) :
    (∫⁻ t in Set.Ioc 0 T_max, ENNReal.ofReal (wienerLapseDensity T_max ε p_to f_u t)) +
      (∫⁻ t in Set.Ioc 0 T_max, ENNReal.ofReal (wienerLapseDensity T_max ε p_to f_l t)) +
      ENNReal.ofReal (wienerLapseTimeout ε p_to (S T_max)) = 1 := by
  have hf_u_ii : IntervalIntegrable f_u volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hf_u_int
  have hf_l_ii : IntervalIntegrable f_l volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hf_l_int
  have hproper_ii : (∫ t in (0 : ℝ)..T_max, (f_u t + f_l t)) + S T_max = 1 := by
    rwa [intervalIntegral.integral_of_le hT.le]
  have hmix_u_int : IntegrableOn (wienerLapseDensity T_max ε p_to f_u) (Set.Ioc 0 T_max) volume := by
    unfold wienerLapseDensity
    exact (hf_u_int.const_mul (1 - ε)).add (integrableOn_const (by simp))
  have hmix_l_int : IntegrableOn (wienerLapseDensity T_max ε p_to f_l) (Set.Ioc 0 T_max) volume := by
    unfold wienerLapseDensity
    exact (hf_l_int.const_mul (1 - ε)).add (integrableOn_const (by simp))
  have hmix_u_nn : ∀ t ∈ Set.Ioc 0 T_max, 0 ≤ wienerLapseDensity T_max ε p_to f_u t := fun t ht =>
    (wiener_lapse_mixture_nonneg hT hε0 hε1 hp0 hp1 hS_nn (hf_u_nn t ht) (hf_l_nn t ht)).1
  have hmix_l_nn : ∀ t ∈ Set.Ioc 0 T_max, 0 ≤ wienerLapseDensity T_max ε p_to f_l t := fun t ht =>
    (wiener_lapse_mixture_nonneg hT hε0 hε1 hp0 hp1 hS_nn (hf_u_nn t ht) (hf_l_nn t ht)).2.1
  have hmix_s_nn : 0 ≤ wienerLapseTimeout ε p_to (S T_max) :=
    (wiener_lapse_mixture_nonneg hT hε0 hε1 hp0 hp1 hS_nn
      (hf_u_nn T_max ⟨hT, le_rfl⟩) (hf_l_nn T_max ⟨hT, le_rfl⟩)).2.2
  have hlu :
      ∫⁻ t in Set.Ioc 0 T_max, ENNReal.ofReal (wienerLapseDensity T_max ε p_to f_u t) =
        ENNReal.ofReal (∫ t in Set.Ioc 0 T_max, wienerLapseDensity T_max ε p_to f_u t) :=
    (ofReal_integral_eq_lintegral_ofReal hmix_u_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hmix_u_nn))).symm
  have hll :
      ∫⁻ t in Set.Ioc 0 T_max, ENNReal.ofReal (wienerLapseDensity T_max ε p_to f_l t) =
        ENNReal.ofReal (∫ t in Set.Ioc 0 T_max, wienerLapseDensity T_max ε p_to f_l t) :=
    (ofReal_integral_eq_lintegral_ofReal hmix_l_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hmix_l_nn))).symm
  have hiu_nn : 0 ≤ ∫ t in Set.Ioc 0 T_max, wienerLapseDensity T_max ε p_to f_u t :=
    setIntegral_nonneg measurableSet_Ioc hmix_u_nn
  have hil_nn : 0 ≤ ∫ t in Set.Ioc 0 T_max, wienerLapseDensity T_max ε p_to f_l t :=
    setIntegral_nonneg measurableSet_Ioc hmix_l_nn
  rw [hlu, hll, ← ENNReal.ofReal_add hiu_nn hil_nn,
    ← ENNReal.ofReal_add (add_nonneg hiu_nn hil_nn) hmix_s_nn]
  have htot := wiener_lapse_mixture_proper hT f_u f_l S hf_u_ii hf_l_ii hproper_ii ε p_to
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le] at htot
  rw [htot, ENNReal.ofReal_one]

/-- Exact log-space stability rewrite (`log_add_exp` / `fp_log_mix_stable`) for the lapse
mixture density when `f t > 0`, `ε ∈ (0, 1)`, and `p_to ∈ (0, 1)`: the shifted exponents are
nonpositive and the log-density is finite everywhere. -/
theorem wiener_lapse_log_mix_stable {T_max ε p_to : ℝ} (hT : 0 < T_max)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hp1 : p_to < 1) {val : ℝ} (hval : 0 < val) :
    let a := Real.log val
    let b := Real.log ((1 - p_to) / (2 * T_max))
    let u := Real.log (1 - ε) + a
    let v := Real.log ε + b
    let m := max u v
    Real.log ((1 - ε) * val + ε * ((1 - p_to) / (2 * T_max))) =
      m + Real.log (Real.exp (u - m) + Real.exp (v - m)) ∧
      u - m ≤ 0 ∧ v - m ≤ 0 := by
  intro a b u v m
  have hlap_pos : 0 < (1 - p_to) / (2 * T_max) := div_pos (sub_pos.mpr hp1) (by linarith)
  have hu : Real.exp u = (1 - ε) * val := by
    dsimp only [u, a]
    rw [Real.exp_add, Real.exp_log (sub_pos.mpr hε1), Real.exp_log hval]
  have hv : Real.exp v = ε * ((1 - p_to) / (2 * T_max)) := by
    dsimp only [v, b]
    rw [Real.exp_add, Real.exp_log hε0, Real.exp_log hlap_pos]
  have hfac : Real.exp u + Real.exp v = Real.exp m * (Real.exp (u - m) + Real.exp (v - m)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]
  refine ⟨?_, sub_nonpos.mpr (le_max_left u v), sub_nonpos.mpr (le_max_right u v)⟩
  rw [← hu, ← hv, hfac, Real.log_mul (Real.exp_pos m).ne' (by positivity), Real.log_exp]

/-! ## 4. Concrete Non-Vacuity Witness (`T_max = 8, ε = 1/10, p_to = 1/4, μ = 100, w = 1/2`) -/

/-- Non-vacuity witness instantiating all three Part A results simultaneously at
`T_max = 8`, `ε = 1/10`, `p_to = 1/4`, `μ = 100`, `w = 1/2`:
1. Small-time `erfcx` exponent identity at `u = 1, k = 5` (where `2 k μ = 1000` would overflow
   FP64 `exp`, while the factored `k`-dependent exponent `-(δ_5² / 2) ≤ 0` and drift tilt
   `δ_5 + 10 = 1/2` is independent of `k`).
2. Large-time shift `M = 50` at `μ = 100, w = 1/2` yielding nonpositive exponents `-100` and `0`,
   inner exponentials in `(0, 1]`, and exact spectral equivalence at `k = 1, 2`.
3. Proper censored + lapse mixture on `(0, 8]` with `f_u ≡ 1/32`, `f_l ≡ 3/64`, `S(8) = 3/8`
   integrating/summing to exact `1` with strictly positive upper, lower, and timeout terms. -/
theorem witness_wiener_survival_and_lapse :
    let T_max : ℝ := 8
    let ε : ℝ := 1 / 10
    let p_to : ℝ := 1 / 4
    let μ : ℝ := 100
    let w : ℝ := 1 / 2
    let f_u : ℝ → ℝ := fun _ => 1 / 32
    let f_l : ℝ → ℝ := fun _ => 3 / 64
    let S : ℝ → ℝ := fun _ => 3 / 8
    (wienerDeltaUpper w 5 + 2 * (5 : ℤ) = 1 - w ∧
      2 * ((5 : ℤ) : ℝ) * μ - (wienerDeltaUpper w 5 - μ * 1) ^ 2 / (2 * 1) =
        -(wienerDeltaUpper w 5 ^ 2 / (2 * 1)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * 1 ∧
      2 * (((5 : ℤ) : ℝ) - w) * μ - (wienerDeltaImageUpper w 5 - μ * 1) ^ 2 / (2 * 1) =
        -(wienerDeltaImageUpper w 5 ^ 2 / (2 * 1)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * 1) ∧
    (wienerLargeTimeShift w μ = 50 ∧
      -μ * w - wienerLargeTimeShift w μ ≤ 0 ∧
      μ * (1 - w) - wienerLargeTimeShift w μ ≤ 0 ∧
      |wienerLargeTimeShiftedBracket w μ (wienerLargeTimeShift w μ) 2| ≤ 1 ∧
      |wienerLargeTimeShiftedBracket w μ (wienerLargeTimeShift w μ) 1| ≤ 2 ∧
      |wienerDirichletWeight w μ 1| ≤ 2 / Real.pi) ∧
    ((∫ t in (0 : ℝ)..T_max, wienerLapseDensity T_max ε p_to f_u t) +
      (∫ t in (0 : ℝ)..T_max, wienerLapseDensity T_max ε p_to f_l t) +
      wienerLapseTimeout ε p_to (S T_max) = 1 ∧
      0 < wienerLapseDensity T_max ε p_to f_u 4 ∧
      0 < wienerLapseDensity T_max ε p_to f_l 4 ∧
      0 < wienerLapseTimeout ε p_to (S T_max)) := by
  intro T_max ε p_to μ w f_u f_l S
  have h1 :
      wienerDeltaUpper w 5 + 2 * (5 : ℤ) = 1 - w ∧
        2 * ((5 : ℤ) : ℝ) * μ - (wienerDeltaUpper w 5 - μ * 1) ^ 2 / (2 * 1) =
          -(wienerDeltaUpper w 5 ^ 2 / (2 * 1)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * 1 ∧
        2 * (((5 : ℤ) : ℝ) - w) * μ - (wienerDeltaImageUpper w 5 - μ * 1) ^ 2 / (2 * 1) =
          -(wienerDeltaImageUpper w 5 ^ 2 / (2 * 1)) + μ * (1 - w) - (1 / 2 : ℝ) * μ ^ 2 * 1 := by
    refine ⟨?_, wiener_erfcx_exponent_upper (by norm_num : (0 : ℝ) < 1) w μ 5,
      wiener_erfcx_image_exponent_upper (by norm_num : (1 : ℝ) ≠ 0) w μ 5⟩
    norm_num [wienerDeltaUpper, w]
  have hM : wienerLargeTimeShift w μ = 50 := by
    norm_num [wienerLargeTimeShift, w, μ]
  have hexp := wiener_large_time_exponents_nonpos w μ
  have hb2 := (wiener_large_time_bracket_bounds w μ 2).1 (by decide : Even 2)
  have hb1 := (wiener_large_time_bracket_bounds w μ 1).2.2
  have hdir1 : |wienerDirichletWeight w μ 1| ≤ 2 / Real.pi := wiener_dirichlet_weight_bounded w μ 0
  have hproper : (∫ t in (0 : ℝ)..T_max, (f_u t + f_l t)) + S T_max = 1 := by
    simp only [f_u, f_l, S, T_max, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hnorm := wiener_lapse_mixture_proper (by norm_num : (0 : ℝ) < T_max) f_u f_l S
    intervalIntegrable_const intervalIntegrable_const hproper ε p_to
  have hpos := wiener_lapse_mixture_pos (by norm_num : (0 : ℝ) < T_max)
    (by norm_num : (0 : ℝ) < ε) (by norm_num : ε < 1)
    (by norm_num : (0 : ℝ) < p_to) (by norm_num : p_to < 1)
    (by norm_num : (0 : ℝ) ≤ S T_max)
    (by norm_num : (0 : ℝ) ≤ f_u 4) (by norm_num : (0 : ℝ) ≤ f_l 4)
  exact ⟨h1, ⟨hM, hexp.1.1, hexp.1.2, hb2.2.2, hb1.2.2, hdir1⟩,
    ⟨hnorm, hpos.1, hpos.2.1, hpos.2.2⟩⟩

end NumenomicsPPL

end

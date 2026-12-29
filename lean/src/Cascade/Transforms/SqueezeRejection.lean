import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Piecewise rejection on a countable measurable partition.
Lower bounds are supplied in density units, so zero also represents a log bound
of minus infinity. Fresh independent trials give a geometric first-hit law. -/

noncomputable section
namespace Cascade.Transforms.SqueezeRejection
open MeasureTheory Real Set
open scoped ENNReal

/-- Use one uniform variate for both tests. A successful first test skips the second. -/
def squeeze (lo target hi : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ico (0 : ℝ) 1, {x : ℝ | x < lo / hi ∨ x < target / hi}.indicator
    (fun _ => (1 : ℝ≥0∞)) r

theorem squeeze_mass {lo target hi : ℝ} (hl : lo ≤ target) (ht : 0 < target)
    (hu : target ≤ hi) :
    ENNReal.ofReal hi * squeeze lo target hi = ENNReal.ofReal target := by
  have hh := ht.trans_le hu
  have he : {x : ℝ | x < lo / hi ∨ x < target / hi} = Iio (target / hi) := by
    ext x
    exact or_iff_right_of_imp fun h => h.trans_le (div_le_div_of_nonneg_right hl hh.le)
  have he' : Iio (target / hi) ∩ Ico 0 1 = Ico 0 (target / hi) := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩,
      fun h => ⟨h.2, h.1, h.2.trans_le ((div_le_one hh).mpr hu)⟩⟩
  rw [squeeze, he, setLIntegral_indicator measurableSet_Iio, he', setLIntegral_one,
    volume_Ico, sub_zero, ← ENNReal.ofReal_mul hh.le, mul_div_cancel₀ _ hh.ne']

variable {ι : Type*} [Countable ι] (I : ι → Set ℝ) (L U : ι → ℝ) (ℓ : ℝ → ℝ)

def envelope : ℝ≥0∞ := ∑' k, volume (I k) * ENNReal.ofReal (exp (U k))

def targetMass (f : ℝ → ℝ≥0∞) := ∫⁻ x in ⋃ k, I k, f x * ENNReal.ofReal (exp (ℓ x))

/-- Proposal density on bin k is exp(U k) divided by the total envelope area. -/
def trial (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' k, ∫⁻ x in I k, f x * (ENNReal.ofReal (exp (U k)) *
    squeeze (L k) (exp (ℓ x)) (exp (U k)))) / envelope I U

/-- We define the first-success law directly by its geometric series.
The construction of an independent trial product measure is outside this definition. -/
def firstAccept (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (1 - trial I L U ℓ 1) ^ n * trial I L U ℓ f

variable (hm : ∀ k, MeasurableSet (I k)) (hd : Pairwise (Function.onFun Disjoint I))
    (hb : ∀ k, ∀ x ∈ I k, L k ≤ exp (ℓ x) ∧ ℓ x ≤ U k)
include hm hd hb

theorem trial_mass (f : ℝ → ℝ≥0∞) :
    trial I L U ℓ f = targetMass I ℓ f / envelope I U := by
  rw [trial, targetMass, lintegral_iUnion hm hd]
  refine congrArg (· / envelope I U) (tsum_congr fun k => setLIntegral_congr_fun (hm k) ?_)
  intro x hx
  dsimp only
  rw [squeeze_mass (hb k x hx).1 (exp_pos _) (exp_le_exp.mpr (hb k x hx).2)]

theorem evidence_bounds :
    (∑' k, volume (I k) * ENNReal.ofReal (L k)) ≤ targetMass I ℓ 1 ∧
    targetMass I ℓ 1 ≤ envelope I U := by
  simp only [envelope, targetMass, Pi.one_apply, one_mul, lintegral_iUnion hm hd]
  constructor
  · refine tsum_le_tsum fun k => ?_
    rw [mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' (hm k) fun x hx => ENNReal.ofReal_le_ofReal (hb k x hx).1
  · refine tsum_le_tsum fun k => ?_
    rw [mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' (hm k) fun x hx =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hb k x hx).2)

/-- The first success has mass one and agrees with the normalized target on all
nonnegative tests, hence on every measurable event. -/
theorem piecewise_squeeze_rejection_exact (hmeas : Measurable ℓ)
    (hvol : 0 < volume (⋃ k, I k)) (hfin : envelope I U < ∞) :
    firstAccept I L U ℓ 1 = 1 ∧
    ∀ f : ℝ → ℝ≥0∞, firstAccept I L U ℓ f = targetMass I ℓ f / targetMass I ℓ 1 := by
  have hz : 0 < targetMass I ℓ 1 := by
    simp only [targetMass, Pi.one_apply, one_mul]
    apply (lintegral_pos_iff_support (Real.continuous_exp.measurable.comp hmeas).ennreal_ofReal).mpr
    have he : Function.support (fun x => ENNReal.ofReal (exp (ℓ x))) = univ :=
      eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (exp_pos (ℓ x))).ne'
    simpa only [Function.comp_apply, he, Measure.restrict_apply_univ] using hvol
  have hle := (evidence_bounds I L U ℓ hm hd hb).2
  have h0 := (hz.trans_le hle).ne'
  have hprob : targetMass I ℓ 1 / envelope I U ≤ 1 :=
    (ENNReal.div_le_iff h0 hfin.ne).mpr (by rwa [one_mul])
  have hall (f : ℝ → ℝ≥0∞) : firstAccept I L U ℓ f = targetMass I ℓ f / targetMass I ℓ 1 := by
    rw [firstAccept, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      trial_mass I L U ℓ hm hd hb, trial_mass I L U ℓ hm hd hb,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hprob,
      ENNReal.inv_div (Or.inl hfin.ne) (Or.inl h0), div_eq_mul_inv (envelope I U),
      mul_comm (envelope I U), mul_assoc, ENNReal.mul_div_cancel h0 hfin.ne,
      mul_comm, ← div_eq_mul_inv]
  exact ⟨(hall 1).trans (ENNReal.div_self hz.ne' (hle.trans_lt hfin).ne), hall⟩

end Cascade.Transforms.SqueezeRejection

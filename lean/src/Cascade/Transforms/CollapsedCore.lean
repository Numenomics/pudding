import Cascade.Transforms.SqueezeRejection
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint envelopes for a normal hierarchy after eliminating its common mean.
The final tangent bin has zero lower density and a finite upper log bound. -/

noncomputable section
namespace Cascade.Transforms.CollapsedCore
open Real Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] (p : ℝ) (σ y : ι → ℝ)

def precision (t : ℝ) := p + ∑ i, (σ i ^ 2 + t)⁻¹

def loss (t μ : ℝ) := p * μ ^ 2 + ∑ i, (σ i ^ 2 + t)⁻¹ * (y i - μ) ^ 2

def mode (t : ℝ) := (∑ i, (σ i ^ 2 + t)⁻¹ * y i) / precision p σ t

def residual (t : ℝ) := loss p σ y t (mode p σ y t)

def rising (t : ℝ) := -(1 / 2) * log (precision p σ t) - (1 / 2) * residual p σ y t

def falling (t : ℝ) := -(1 / 2) * ∑ i, log (σ i ^ 2 + t)

def variance (s u : ℝ) := (s * tan u) ^ 2

def ell (s u : ℝ) := rising p σ y (variance s u) + falling σ (variance s u)

variable (hp : 0 < p) (hσ : ∀ i, 0 < σ i)
include hp hσ

omit hp in
private theorem precision_ge {t : ℝ} (ht : 0 ≤ t) : p ≤ precision p σ t := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => by have := hσ i; positivity

theorem residual_min {t : ℝ} (ht : 0 ≤ t) :
    IsLeast (range (loss p σ y t)) (residual p σ y t) := by
  refine ⟨⟨mode p σ y t, rfl⟩, ?_⟩
  rintro _ ⟨μ, rfl⟩
  let m := mode p σ y t
  have hP := hp.trans_le (precision_ge p σ hσ ht)
  have he : precision p σ t * m = ∑ i, (σ i ^ 2 + t)⁻¹ * y i :=
    mul_div_cancel₀ _ hP.ne'
  have expand (x : ℝ) : loss p σ y t x =
      (∑ i, (σ i ^ 2 + t)⁻¹ * y i ^ 2) + precision p σ t * x ^ 2 -
      2 * x * (precision p σ t * m) := by
    rw [he, loss, precision, add_mul, Finset.sum_mul, Finset.mul_sum]
    rw [add_left_comm, add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  change loss p σ y t m ≤ _
  rw [expand m, expand μ]
  nlinarith [mul_nonneg hP.le (sq_nonneg (μ - m))]

private theorem residual_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ residual p σ y t := by
  unfold residual loss
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by have := hσ i; positivity)

theorem hierarchical_ell_monotone_split [Nonempty ι] :
    AntitoneOn (precision p σ) (Ici 0) ∧ AntitoneOn (residual p σ y) (Ici 0) ∧
    MonotoneOn (rising p σ y) (Ici 0) ∧ StrictAntiOn (falling σ) (Ici 0) := by
  have hw {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (i : ι) :
      (σ i ^ 2 + u)⁻¹ ≤ (σ i ^ 2 + t)⁻¹ := by
    have := hσ i
    exact inv_anti₀ (by positivity) (by linarith)
  have hP : AntitoneOn (precision p σ) (Ici 0) :=
    fun _ ht _ _ h => add_le_add_right (Finset.sum_le_sum fun i _ => hw ht h i) p
  have hQ : AntitoneOn (residual p σ y) (Ici 0) := by
    intro t ht u hu h
    apply (residual_min p σ y hp hσ hu).2 (mem_range_self (mode p σ y t)) |>.trans
    unfold residual loss
    exact add_le_add_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hw ht h i) (sq_nonneg _)) _
  refine ⟨hP, hQ, ?_, ?_⟩
  · intro t ht u hu h
    have hl := log_le_log (hp.trans_le (precision_ge p σ hσ hu)) (hP ht hu h)
    unfold rising
    linarith [hQ ht hu h]
  · intro t ht u _ h
    have hl : (∑ i, log (σ i ^ 2 + t)) < ∑ i, log (σ i ^ 2 + u) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have := hσ i
      exact log_lt_log (by have : 0 ≤ t := ht; positivity) (by linarith)
    unfold falling
    linarith

theorem rising_limit : Tendsto (rising p σ y) atTop (𝓝 (-(1 / 2) * log p)) := by
  have hw (i : ι) : Tendsto (fun t => (σ i ^ 2 + t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (σ i ^ 2) tendsto_id)
  have hP : Tendsto (precision p σ) atTop (𝓝 p) := by
    unfold precision
    simpa using (tendsto_finsetSum (f := fun i t => (σ i ^ 2 + t)⁻¹)
      (a := fun _ => 0) Finset.univ (fun i _ => hw i)).const_add p
  have hZ : Tendsto (fun t => loss p σ y t 0) atTop (𝓝 0) := by
    simpa [loss] using tendsto_finsetSum (f := fun i t => (σ i ^ 2 + t)⁻¹ * y i ^ 2)
      (a := fun i => 0 * y i ^ 2) Finset.univ (fun i _ => (hw i).mul_const (y i ^ 2))
  have hQ : Tendsto (residual p σ y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
      ((eventually_ge_atTop 0).mono fun _ ht => residual_nonneg p σ y hp hσ ht)
      ((eventually_ge_atTop 0).mono fun _ ht =>
        (residual_min p σ y hp hσ ht).2 (mem_range_self 0))
  unfold rising
  simpa only [mul_zero, sub_zero] using
    ((hP.log hp.ne').const_mul (-(1 / 2 : ℝ))).sub (hQ.const_mul (1 / 2 : ℝ))

omit hp hσ in
private theorem variance_mono {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hb : b < π / 2) (hab : a ≤ b) : variance s a ≤ variance s b := by
  have hm : MonotoneOn tan (Ioo (-(π / 2)) (π / 2)) := strictMonoOn_tan.monotoneOn
  have h0 : 0 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by positivity⟩
  have h1 : a ∈ Ioo (-(π / 2)) (π / 2) := ⟨h0.1.trans_le ha, hab.trans_lt hb⟩
  have h2 : b ∈ Ioo (-(π / 2)) (π / 2) := ⟨h1.1.trans_le hab, hb⟩
  have hn := hm h0 h1 ha
  rw [tan_zero] at hn
  exact pow_le_pow_left₀ (mul_nonneg hs.le hn) (mul_le_mul_of_nonneg_left (hm h1 h2 hab) hs.le) _

theorem finite_bin_bounds [Nonempty ι] {s a b u : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hb : b < π / 2) (hu : u ∈ Ico a b) :
    rising p σ y (variance s a) + falling σ (variance s b) ≤ ell p σ y s u ∧
    ell p σ y s u ≤ rising p σ y (variance s b) + falling σ (variance s a) := by
  obtain ⟨_, _, hr, hf⟩ := hierarchical_ell_monotone_split p σ y hp hσ
  have h₁ := variance_mono hs ha (hu.2.trans hb) hu.1
  have h₂ := variance_mono hs (ha.trans hu.1) hb hu.2.le
  have hn (x : ℝ) : variance s x ∈ Ici (0 : ℝ) := sq_nonneg (s * tan x)
  exact ⟨add_le_add (hr (hn _) (hn _) h₁) (hf.antitoneOn (hn _) (hn _) h₂),
    add_le_add (hr (hn _) (hn _) h₂) (hf.antitoneOn (hn _) (hn _) h₁)⟩

theorem terminal_bin_bounds [Nonempty ι] {s a u : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hu : u ∈ Ico a (π / 2)) :
    0 ≤ exp (ell p σ y s u) ∧
    ell p σ y s u ≤ -(1 / 2) * log p + falling σ (variance s a) := by
  have hf := (hierarchical_ell_monotone_split p σ y hp hσ).2.2.2.antitoneOn
  have hn (x : ℝ) : 0 ≤ variance s x := sq_nonneg _
  refine ⟨(exp_pos _).le, add_le_add ?_ (hf (hn _) (hn _) (variance_mono hs ha hu.2 hu.1))⟩
  unfold rising
  linarith [log_le_log hp (precision_ge p σ hσ (hn u)), residual_nonneg p σ y hp hσ (hn u)]

open MeasureTheory SqueezeRejection
open scoped ENNReal

/-- The lower squeeze is stored in density units, including zero on the last bin. -/
def binLower (s a b : ℝ) :=
  if b < π / 2 then exp (rising p σ y (variance s a) + falling σ (variance s b)) else 0

def binUpper (s a b : ℝ) :=
  (if b < π / 2 then rising p σ y (variance s b) else -(1 / 2) * log p) +
    falling σ (variance s a)

omit hp hσ in
private theorem measurable_ell (s : ℝ) : Measurable (ell p σ y s) := by
  unfold ell rising falling residual loss mode precision variance
  simp_rw [tan_eq_sin_div_cos]
  fun_prop

/-- End-to-end certificate for any finite partition of the tangent interval.
The evidence integrates exp(ell) with respect to du. Restoring the full log evidence
adds `log(2/π) + ½ log p - (J/2) log(2π)` for J observations and is outside this theorem. -/
theorem hierarchical_squeeze_exact [Nonempty ι] {κ : Type*} [Fintype κ]
    (s : ℝ) (hs : 0 < s) (a b : κ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ π / 2)
    (hd : Pairwise (Function.onFun Disjoint (fun k => Ico (a k) (b k))))
    (hc : (⋃ k, Ico (a k) (b k)) = Ico 0 (π / 2)) :
    let I := fun k => Ico (a k) (b k)
    let L := fun k => binLower p σ y s (a k) (b k)
    let U := fun k => binUpper p σ y s (a k) (b k)
    let ℓ := ell p σ y s
    let Z := targetMass I ℓ 1
    ENNReal.log (∑ k, volume (I k) * ENNReal.ofReal (L k)) ≤ ENNReal.log Z ∧
    ENNReal.log Z ≤ ENNReal.log (envelope I U) ∧
    firstAccept I L U ℓ 1 = 1 ∧
    ∀ f : ℝ → ℝ≥0∞, firstAccept I L U ℓ f = targetMass I ℓ f / Z := by
  intro I L U ℓ Z
  have hm : ∀ k, MeasurableSet (I k) := fun _ => measurableSet_Ico
  have he : ∀ k, ∀ u ∈ I k, L k ≤ exp (ℓ u) ∧ ℓ u ≤ U k := by
    intro k u hu
    by_cases h : b k < π / 2
    · obtain ⟨hl, hr⟩ := finite_bin_bounds p σ y hp hσ hs (ha k) h hu
      simpa only [L, U, ℓ, binLower, binUpper, ite_eq_left h] using
        And.intro (exp_le_exp.mpr hl) hr
    · have hlast : u ∈ Ico (a k) (π / 2) := ⟨hu.1, hu.2.trans_le (hb k)⟩
      simpa only [L, U, ℓ, binLower, binUpper, ite_eq_right h] using
        terminal_bin_bounds p σ y hp hσ hs (ha k) hlast
  have hv : 0 < volume (⋃ k, I k) := by
    unfold I
    rw [hc, volume_Ico, sub_zero, ENNReal.ofReal_pos]
    positivity
  have hf : envelope I U < ∞ := by
    rw [envelope, tsum_fintype, ENNReal.sum_lt_top]
    intro k _
    rw [show I k = Ico (a k) (b k) from rfl, volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨hl, hr⟩ := evidence_bounds I L U ℓ hm hd he
  rw [tsum_fintype] at hl
  exact ⟨ENNReal.log_le_log hl, ENNReal.log_le_log hr,
    piecewise_squeeze_rejection_exact I L U ℓ hm hd he (measurable_ell p σ y s) hv hf⟩

end Cascade.Transforms.CollapsedCore

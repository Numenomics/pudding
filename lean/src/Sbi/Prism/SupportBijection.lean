module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # P1. Exact real support coordinates and the cost of dropping a truncation constant. -/

@[expose] public section
noncomputable section
namespace Prism.Support
open Real Set MeasureTheory
open scoped ContDiff

/-- A common certificate for the coordinate maps. The inverse is used only on S. -/
structure Chart (S : Set ℝ) (g inv jac : ℝ → ℝ) : Prop where
  isOpen : IsOpen S
  interior : ∀ u, g u ∈ S
  left : ∀ u, inv (g u) = u
  right : ∀ θ ∈ S, g (inv θ) = θ
  smooth : ContDiff ℝ ∞ g
  smoothInv : ∀ θ ∈ S, ContDiffAt ℝ ∞ inv θ
  derivative : ∀ u, HasDerivAt g (jac u) u
  positive : ∀ u, 0 < jac u

variable {S : Set ℝ} {g inv jac : ℝ → ℝ}

theorem Chart.strictMono (H : Chart S g inv jac) : StrictMono g := by
  refine strictMono_of_deriv_pos fun u => ?_
  rw [(H.derivative u).deriv]
  exact H.positive u

theorem Chart.bijective (H : Chart S g inv jac) : BijOn g univ S :=
  ⟨fun u _ => H.interior u, H.strictMono.injective.injOn,
    fun θ hθ => ⟨inv θ, mem_univ _, H.right θ hθ⟩⟩

theorem Chart.inverse_derivative (H : Chart S g inv jac) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivAt inv (jac (inv θ))⁻¹ θ :=
  HasDerivAt.of_local_left_inverse (H.smoothInv θ hθ).continuousAt (H.derivative _)
    (H.positive _).ne' (Filter.eventually_of_mem (H.isOpen.mem_nhds hθ) H.right)

def density (inv q : ℝ → ℝ) (θ : ℝ) := q (inv θ) * |deriv inv θ|

theorem Chart.normalized (H : Chart S g inv jac) {q : ℝ → ℝ}
    (hn : ∀ u, 0 ≤ q u) (hq : ∫ u, q u = 1) :
    (∀ θ ∈ S, 0 ≤ density inv q θ) ∧ (∫ θ in S, density inv q θ) = 1 := by
  refine ⟨fun θ _ => mul_nonneg (hn _) (abs_nonneg _), ?_⟩
  have hi : InjOn inv S := fun x hx y hy he => by
    rw [← H.right x hx, ← H.right y hy, he]
  have him : inv '' S = univ := eq_univ_of_forall fun u => ⟨g u, H.interior u, H.left u⟩
  have e := integral_image_eq_integral_abs_deriv_smul (f' := deriv inv)
    H.isOpen.measurableSet (fun _ hx =>
      (H.inverse_derivative hx).differentiableAt.hasDerivAt.hasDerivWithinAt) hi q
  rw [him, setIntegral_univ, hq] at e
  simpa only [smul_eq_mul, density, mul_comm] using e.symm

def sigmoid (u : ℝ) := 1 / (1 + exp (-u))
def logisticBox (a b u : ℝ) := a + (b - a) / (1 + exp (-u))
def logitBox (a b θ : ℝ) := log ((θ - a) / (b - θ))
def boxJac (a b u : ℝ) := (b - a) * sigmoid u * (1 - sigmoid u)

variable {a b : ℝ}

theorem box_interior (hab : a < b) (u : ℝ) : logisticBox a b u ∈ Ioo a b := by
  have hd : 0 < 1 + exp (-u) := by positivity
  unfold logisticBox
  refine ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) hd), ?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hd]
  nlinarith [mul_pos (sub_pos.mpr hab) (exp_pos (-u))]

theorem box_right {θ : ℝ} (hθ : θ ∈ Ioo a b) : logisticBox a b (logitBox a b θ) = θ := by
  have h₁ := sub_pos.mpr hθ.1
  have h₂ := sub_pos.mpr hθ.2
  have h₃ := sub_pos.mpr (hθ.1.trans hθ.2)
  unfold logisticBox logitBox
  rw [exp_neg, exp_log (div_pos h₁ h₂), inv_div]
  have he : 1 + (b - θ) / (θ - a) = (b - a) / (θ - a) := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem box_derivative (a b u : ℝ) :
    HasDerivAt (logisticBox a b) (boxJac a b u) u := by
  have hd : 0 < 1 + exp (-u) := by positivity
  have h := (hasDerivAt_const u (b - a)).fun_div (((hasDerivAt_id' u).neg.exp).const_add 1) hd.ne'
  convert h.const_add a using 1
  · rfl
  simp only [boxJac, sigmoid, Pi.neg_apply]
  field_simp
  ring

theorem sigmoid_complement (u : ℝ) : 1 - sigmoid u = 1 / (1 + exp u) := by
  unfold sigmoid
  rw [exp_neg]
  field_simp
  ring

theorem box_positive (hab : a < b) (u : ℝ) : 0 < boxJac a b u := by
  unfold boxJac
  rw [sigmoid_complement]
  exact mul_pos (mul_pos (sub_pos.mpr hab) (by unfold sigmoid; positivity)) (by positivity)

theorem box_chart (hab : a < b) :
    Chart (Ioo a b) (logisticBox a b) (logitBox a b) (boxJac a b) := by
  refine ⟨isOpen_Ioo, box_interior hab, ?_, fun _ h => box_right h, ?_, ?_,
    box_derivative a b, box_positive hab⟩
  · have hm : StrictMono (logisticBox a b) := strictMono_of_deriv_pos fun u => by
      rw [(box_derivative a b u).deriv]
      exact box_positive hab u
    exact fun u => hm.injective (box_right (box_interior hab u))
  · exact contDiff_const.add (contDiff_const.div
      (contDiff_const.add contDiff_id.neg.exp) (fun u => by dsimp; positivity))
  · intro θ hθ
    have h₁ := sub_pos.mpr hθ.1
    have h₂ := sub_pos.mpr hθ.2
    exact ((contDiffAt_id.sub contDiffAt_const).div
      (contDiffAt_const.sub contDiffAt_id) h₂.ne').log (div_pos h₁ h₂).ne'

theorem box_logJac (hab : a < b) (u : ℝ) :
    log (deriv (logisticBox a b) u) =
      log (b - a) - log (1 + exp (-u)) - log (1 + exp u) := by
  rw [(box_derivative a b u).deriv, boxJac, sigmoid_complement, sigmoid,
    ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
    log_div (by have := sub_pos.mpr hab; positivity) (by positivity),
    log_div (sub_pos.mpr hab).ne' (by positivity)]

/-- Equivalent softplus evaluation with a nonpositive exponent. -/
theorem stable_softplus (x : ℝ) :
    log (1 + exp x) = max x 0 + log (1 + exp (-|x|)) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h, neg_neg, zero_add]
  · rw [max_eq_left h, abs_of_nonneg h]
    apply exp_injective
    rw [exp_log (by positivity), exp_add, exp_log (by positivity), exp_neg,
      mul_add, mul_one, mul_inv_cancel₀ (exp_pos x).ne', add_comm]

def expShift (a u : ℝ) := a + exp u
def logShift (a θ : ℝ) := log (θ - a)

theorem shift_chart (a : ℝ) : Chart (Ioi a) (expShift a) (logShift a) exp := by
  refine ⟨isOpen_Ioi, fun u => lt_add_of_pos_right a (exp_pos u), ?_, ?_, contDiff_const.add contDiff_id.exp, ?_,
    fun u => (hasDerivAt_exp u).const_add a, exp_pos⟩
  · intro u; simp [logShift, expShift]
  · intro θ h; simp [logShift, expShift, exp_log (sub_pos.mpr h)]
  · intro θ h
    exact (contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr h).ne'

theorem shift_logJac (a u : ℝ) : log (deriv (expShift a) u) = u := by
  rw [((shift_chart a).derivative u).deriv, log_exp]

def upperShift (b u : ℝ) := b - exp (-u)
def upperInv (b θ : ℝ) := -log (b - θ)

theorem upper_chart (b : ℝ) : Chart (Iio b) (upperShift b) (upperInv b) (fun u => exp (-u)) := by
  refine ⟨isOpen_Iio, fun u => sub_lt_self b (exp_pos _), ?_, ?_,
    contDiff_const.sub contDiff_id.neg.exp, ?_, ?_, fun _ => exp_pos _⟩
  · intro u; simp [upperInv, upperShift]
  · intro θ h; simp [upperInv, upperShift, exp_log (sub_pos.mpr h)]
  · intro θ h
    exact ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr h).ne').neg
  · intro u
    simpa only [Pi.neg_apply, mul_neg, mul_one, neg_neg] using!
      ((hasDerivAt_id' u).neg.exp.const_sub b)

theorem upper_logJac (b u : ℝ) : log (deriv (upperShift b) u) = -u := by
  rw [((upper_chart b).derivative u).deriv, log_exp]

/-- Clamping at 300 destroys injectivity even before rounding. -/
theorem clamp_counterexample (a : ℝ) :
    ¬ Function.Injective (fun u => expShift a (min (max u (-300)) 300)) := by
  intro hi
  have he : (300 : ℝ) = 301 := hi (by norm_num)
  norm_num at he

def affineChart (μ σ u : ℝ) := μ + σ * u
def affineInv (μ σ θ : ℝ) := (θ - μ) / σ

theorem affine_chart (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Chart univ (affineChart μ σ) (affineInv μ σ) (fun _ => σ) := by
  refine ⟨isOpen_univ, fun _ => mem_univ _, ?_, ?_,
    contDiff_const.add (contDiff_const.mul contDiff_id), ?_, ?_, fun _ => hσ⟩
  · intro u; simp [affineInv, affineChart, hσ.ne']
  · intro θ _; simp [affineInv, affineChart, mul_div_cancel₀ _ hσ.ne']
  · intro θ _; exact (contDiffAt_id.sub contDiffAt_const).div_const _
  · intro u; simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul σ).const_add μ

theorem affine_logJac (μ u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    log (deriv (affineChart μ σ) u) = log σ := by
  rw [((affine_chart μ hσ).derivative u).deriv]

/-- For rejection onto S the correct denominator is q/Z. The raw weight
overstates the correct one by 1/Z wherever the target is positive. -/
theorem unnormalized_truncation_bias {q : ℝ → ℝ} {Z : ℝ}
    (hm : ∫ θ in S, q θ = Z) (hz : Z ∈ Ioo (0 : ℝ) 1) {θ p : ℝ}
    (hq : 0 < q θ) (hp : 0 < p) :
    (∫ x in S, q x) < 1 ∧ Z ≠ 1 ∧ (∫ x in S, q x / Z) = 1 ∧
    p / (q θ / Z) = Z * (p / q θ) ∧ p / (q θ / Z) < p / q θ := by
  have he : p / (q θ / Z) = Z * (p / q θ) := by rw [div_div_eq_mul_div]; ring
  refine ⟨hm.trans_lt hz.2, hz.2.ne, ?_, he, ?_⟩
  · rw [integral_div, hm, div_self hz.1.ne']
  · rw [he]; exact mul_lt_of_lt_one_left (div_pos hp hq) hz.2

/-- Expectation of the raw weight under the actual rejection law. -/
theorem raw_evidence {q p : ℝ → ℝ} {Z : ℝ} (hs : MeasurableSet S)
    (hq : ∀ x ∈ S, 0 < q x) (hm : ∫ x in S, q x = Z) (hz : Z ∈ Ioo (0 : ℝ) 1)
    (hp : 0 < ∫ x in S, p x) :
    (∫ x in S, q x / Z * (p x / q x)) = (∫ x in S, p x) / Z ∧
    (∫ x in S, p x) < (∫ x in S, q x / Z * (p x / q x)) ∧
    (∫ x in S, q x / Z) = 1 := by
  have he : (∫ x in S, q x / Z * (p x / q x)) = (∫ x in S, p x) / Z := by
    rw [← integral_div]
    refine setIntegral_congr_fun hs fun x hx => ?_
    have := hq x hx
    field_simp
  rw [he, integral_div, hm, div_self hz.1.ne']
  exact ⟨rfl, (lt_div_iff₀ hz.1).mpr (mul_lt_of_lt_one_right hp hz.2), rfl⟩

theorem common_factor_cancels {n : ℕ} (w f : Fin n → ℝ) {Z : ℝ} (hz : 0 < Z) :
    (∑ i, Z * w i * f i) / (∑ i, Z * w i) = (∑ i, w i * f i) / (∑ i, w i) := by
  simp only [mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hz.ne']

theorem unequal_factor_counterexample :
    (1 : ℝ) / (1 + 1) ≠ (1/2 : ℝ) / (1/2 + 1/4) := by norm_num

def gaussian (x : ℝ) := exp (-1 * x ^ 2) / √π

theorem gaussian_witness : (∀ x, 0 < gaussian x) ∧ (∫ x, gaussian x) = 1 ∧
    (∫ x in Ioi (0 : ℝ), gaussian x) = 1/2 := by
  have h : 0 < √π := by positivity
  unfold gaussian
  refine ⟨fun _ => by positivity, ?_, ?_⟩
  · rw [integral_div, integral_gaussian, div_one, div_self h.ne']
  · rw [integral_div, integral_gaussian_Ioi, div_one]
    field_simp

theorem chart_witness :
    Chart (Ioo 0 1) (logisticBox 0 1) (logitBox 0 1) (boxJac 0 1) ∧
    Chart (Ioi 0) (expShift 0) (logShift 0) exp ∧
    Chart (Iio 1) (upperShift 1) (upperInv 1) (fun u => exp (-u)) ∧
    Chart univ (affineChart 1 2) (affineInv 1 2) (fun _ => 2) ∧
    (∫ θ in Ioo (0 : ℝ) 1, density (logitBox 0 1) gaussian θ) = 1 :=
  ⟨box_chart zero_lt_one, shift_chart 0, upper_chart 1, affine_chart 1 (by norm_num),
    ((box_chart zero_lt_one).normalized (fun u => (gaussian_witness.1 u).le)
      gaussian_witness.2.1).2⟩

end Prism.Support

import Cascade.Transforms.ChildFunnels
import Cascade.Transforms.BasinEvidence
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Cascade.Transforms.GroupWhitening

/-! ## 1. One child -/

/-- Weight of the data against the prior `N(μ, exp (2 a))`. -/
def weight (I a : ℝ) : ℝ := I * Real.exp (2 * a) / (1 + I * Real.exp (2 * a))

/-- Center of the child for `z = 0`. -/
def center (I h a μ : ℝ) : ℝ := (1 - weight I a) * μ + weight I a * h

/-- Logarithm of the scale of `z`, the log-Jacobian of one child. -/
def logScale (I a : ℝ) : ℝ := a - 1 / 2 * Real.log (1 + I * Real.exp (2 * a))

theorem one_add_pos {I : ℝ} (hI : 0 ≤ I) (a : ℝ) : 0 < 1 + I * Real.exp (2 * a) := by positivity

/-- The center as it is usually written, with `τ = exp a`. -/
theorem center_eq {I : ℝ} (hI : 0 ≤ I) (h a μ : ℝ) :
    center I h a μ = (μ + Real.exp a ^ 2 * I * h) / (1 + Real.exp a ^ 2 * I) := by
  have hp := one_add_pos hI a
  rw [← Real.exp_natCast_mul]
  have hp' : 1 + Real.exp ((2 : ℕ) * a) * I ≠ 0 := by push_cast; rw [mul_comm]; linarith
  unfold center weight
  push_cast at *
  field_simp
  ring

theorem exp_logScale {I : ℝ} (hI : 0 ≤ I) (a : ℝ) :
    Real.exp (logScale I a) = Real.exp a / √(1 + Real.exp a ^ 2 * I) := by
  have hp := one_add_pos hI a
  rw [logScale, Real.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
    ← Real.exp_natCast_mul]
  push_cast
  rw [mul_comm (Real.exp (2 * a)) I, mul_comm (1 / 2 : ℝ)]

/-- What the engine evaluates: no intermediate value exceeds the range of its inputs. -/
theorem weight_eq_sigmoid {I : ℝ} (hI : 0 < I) (a : ℝ) :
    weight I a = Real.sigmoid (a * 2 + Real.log I) := by
  rw [weight, Real.sigmoid_def, neg_add, Real.exp_add, Real.exp_neg (Real.log I), Real.exp_log hI,
    Real.exp_neg, mul_comm a 2]
  have := Real.exp_pos (2 * a)
  field_simp
  ring

theorem logScale_eq_softplus {I : ℝ} (hI : 0 < I) (a : ℝ) :
    logScale I a = a + Real.log (1 + Real.exp (a * 2 + Real.log I)) * (-1 / 2) := by
  rw [logScale, Real.exp_add, Real.exp_log hI, mul_comm a 2, mul_comm I]
  ring

/-- Cancellation-free branch for `2 a + log I ≥ 0` evaluated in the engine: avoids `a - a`. -/
theorem logScale_pos_branch {I : ℝ} (hI : 0 < I) (a : ℝ) :
    logScale I a = -(1 / 2) * (Real.log I + Real.log (1 + Real.exp (-(2 * a + Real.log I)))) := by
  have h1 : 1 + I * Real.exp (2 * a) =
      I * Real.exp (2 * a) * (1 + Real.exp (-(2 * a + Real.log I))) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log I), Real.exp_log hI, Real.exp_neg]
    have := Real.exp_pos (2 * a)
    field_simp
    ring
  have hp1 : I * Real.exp (2 * a) ≠ 0 := by positivity
  have hp2 : 1 + Real.exp (-(2 * a + Real.log I)) ≠ 0 := by positivity
  rw [logScale, h1, Real.log_mul hp1 hp2, Real.log_mul hI.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Precision cancellation identity used by the closed-form MLE of `h`: `q / s² = I` identically,
independent of the prior log-scale `a`. -/
theorem weight_mul_inv_var {I : ℝ} (hI : 0 ≤ I) (a : ℝ) :
    weight I a * Real.exp (-2 * logScale I a) = I := by
  have hp := one_add_pos hI a
  have h2 : -2 * logScale I a = Real.log (1 + I * Real.exp (2 * a)) - 2 * a := by
    unfold logScale; ring
  rw [h2, Real.exp_sub, Real.exp_log hp, weight]
  have := Real.exp_pos (2 * a)
  field_simp

/-- Closed-form normal equation for the conditional MLE of `h`: because `q_i / s_i² = I` is
constant across draws, `I > 0` cancels out and leaves an overflow-free ratio of weights in `[0, 1]`. -/
theorem bestCenter_normal_eq {α : Type*} (s : Finset α) {I : ℝ} (hI : 0 < I)
    (θ μ a : α → ℝ) (h : ℝ) :
    (∑ i ∈ s, weight I (a i) * Real.exp (-2 * logScale I (a i)) *
        (θ i - center I h (a i) (μ i))) = 0 ↔
      h * ∑ i ∈ s, weight I (a i) = ∑ i ∈ s, (θ i - (1 - weight I (a i)) * μ i) := by
  have hsum :
      (∑ i ∈ s, weight I (a i) * Real.exp (-2 * logScale I (a i)) *
          (θ i - center I h (a i) (μ i))) =
      I * (∑ i ∈ s, (θ i - (1 - weight I (a i)) * μ i) - h * ∑ i ∈ s, weight I (a i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight_mul_inv_var hI.le (a i)]
    unfold center
    ring
  rw [hsum, mul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 hI.ne'
    · linarith
  · intro heq
    right
    linarith

/-- The same log-scale as that of the black-box transport, with precision `I + exp (-2 a)`. -/
theorem logScale_eq_childFunnels {I : ℝ} (hI : 0 < I) (a : ℝ) :
    logScale I a = ChildFunnels.logScale (Real.log I) (-2 * a) := by
  have h : Real.exp (Real.log I) + Real.exp (-2 * a) =
      Real.exp (-2 * a) * (1 + I * Real.exp (2 * a)) := by
    rw [Real.exp_log hI, mul_add, mul_left_comm, ← Real.exp_add]
    simp; ring
  rw [ChildFunnels.logScale, h, Real.log_mul (Real.exp_pos _).ne' (one_add_pos hI.le a).ne',
    Real.log_exp, logScale]
  ring

/-! ### Derivatives for exact reverse-mode VJP -/

theorem hasDerivAt_logScale {I : ℝ} (hI : 0 ≤ I) (a : ℝ) :
    HasDerivAt (logScale I) (1 - weight I a) a := by
  have hp := one_add_pos hI a
  have h1 : HasDerivAt (fun x => 2 * x) 2 a := by
    simpa using (hasDerivAt_id a).const_mul 2
  have h2 : HasDerivAt (fun x => 1 + I * Real.exp (2 * x)) (2 * I * Real.exp (2 * a)) a := by
    have he := ((Real.hasDerivAt_exp (2 * a)).comp a h1).const_mul I |>.const_add 1
    refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun x => Real.log (1 + I * Real.exp (2 * x)))
      (2 * I * Real.exp (2 * a) / (1 + I * Real.exp (2 * a))) a := h2.log hp.ne'
  have h4 := (hasDerivAt_id a).sub (h3.const_mul (1 / 2))
  refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold weight
  field_simp

theorem hasDerivAt_weight {I : ℝ} (hI : 0 ≤ I) (a : ℝ) :
    HasDerivAt (weight I) (2 * weight I a * (1 - weight I a)) a := by
  have hp := one_add_pos hI a
  have h1 : HasDerivAt (fun x => 2 * x) 2 a := by
    simpa using (hasDerivAt_id a).const_mul 2
  have hnum : HasDerivAt (fun x => I * Real.exp (2 * x)) (2 * I * Real.exp (2 * a)) a := by
    have he := ((Real.hasDerivAt_exp (2 * a)).comp a h1).const_mul I
    refine (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x => 1 + I * Real.exp (2 * x)) (2 * I * Real.exp (2 * a)) a :=
    hnum.const_add 1
  have hq := hnum.div hden hp.ne'
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold weight
  field_simp

theorem hasDerivAt_center {I : ℝ} (hI : 0 ≤ I) (h μ a : ℝ) :
    HasDerivAt (fun x => center I h x μ) (2 * weight I a * (1 - weight I a) * (h - μ)) a := by
  have hw := hasDerivAt_weight hI a
  have hd := (hw.mul_const (h - μ)).const_add μ
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  unfold center
  ring

/-- Exact derivative of the forward map `u(a) = center(I, h, a, μ) + exp(logScale(I, a)) * z`
with respect to the prior log-scale `a`, matching the engine's VJP pullback formula. -/
theorem hasDerivAt_fwd_scale {I : ℝ} (hI : 0 ≤ I) (h μ z a : ℝ) :
    HasDerivAt (fun x => center I h x μ + Real.exp (logScale I x) * z)
      ((1 - weight I a) * (2 * weight I a * (h - μ) + Real.exp (logScale I a) * z)) a := by
  have hc := hasDerivAt_center hI h μ a
  have hls := hasDerivAt_logScale hI a
  have hs := ((Real.hasDerivAt_exp (logScale I a)).comp a hls).mul_const z
  have hsum := hc.add hs
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  ring

/-! ### Limits -/

@[simp] theorem weight_zero (a : ℝ) : weight 0 a = 0 := by simp [weight]

/-- Without data the coordinates are non-centered: `θ = μ + τ z`. -/
theorem noncentered (h a μ : ℝ) : center 0 h a μ = μ ∧ Real.exp (logScale 0 a) = Real.exp a := by
  simp [center, logScale]

theorem weight_mem {I : ℝ} (hI : 0 ≤ I) (a : ℝ) : 0 ≤ weight I a ∧ weight I a < 1 := by
  have hp := one_add_pos hI a
  exact ⟨by unfold weight; positivity, by rw [weight, div_lt_one hp]; linarith⟩

/-- The scale never exceeds that of the prior or that of the data. -/
theorem logScale_le {I : ℝ} (hI : 0 < I) (a : ℝ) :
    logScale I a ≤ a ∧ logScale I a ≤ -(1 / 2) * Real.log I := by
  have hp := Real.exp_pos (2 * a)
  constructor
  · have := Real.log_nonneg (show 1 ≤ 1 + I * Real.exp (2 * a) by nlinarith)
    unfold logScale; linarith
  · have := Real.log_le_log (by positivity) (show I * Real.exp (2 * a) ≤ 1 + I * Real.exp (2 * a) by
      linarith)
    rw [Real.log_mul hI.ne' hp.ne', Real.log_exp] at this
    unfold logScale; linarith

theorem tendsto_weight_of_atTop {ι : Type*} {l : Filter ι} {x : ι → ℝ} (hx : Tendsto x l atTop) :
    Tendsto (fun i => x i / (1 + x i)) l (𝓝 1) := by
  have h1 : Tendsto (fun i => 1 - (1 + x i)⁻¹) l (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1 hx))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with i hi
  have : 1 + x i ≠ 0 := by positivity
  field_simp
  ring

/-- With ever more data the coordinates become centered: the child sits at `h` with a scale that is
`1 / √I` whatever its parents are. -/
theorem centered_limit (h a μ : ℝ) :
    Tendsto (fun I => center I h a μ) atTop (𝓝 h) ∧
      Tendsto (fun I => √I * Real.exp (logScale I a)) atTop (𝓝 1) := by
  have hx : Tendsto (fun I : ℝ => I * Real.exp (2 * a)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.exp_pos _)
  have hw := tendsto_weight_of_atTop hx
  constructor
  · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul_const μ |>.add (hw.mul_const h)
    simpa [center, weight] using this
  · have h1 := (Real.continuous_sqrt.tendsto 1).comp hw
    rw [Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with I hI
    rw [Function.comp, exp_logScale hI.le, ← Real.exp_natCast_mul, Real.sqrt_div (by positivity),
      Real.sqrt_mul hI.le]
    push_cast
    rw [show (2 : ℝ) * a = a + a by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos a).le,
      mul_comm I]
    ring

/-- With data, an arbitrarily wide prior leaves the center and the scale finite. -/
theorem wide_prior_limit {I : ℝ} (hI : 0 < I) (h μ : ℝ) :
    Tendsto (fun a => center I h a μ) atTop (𝓝 h) ∧
      Tendsto (fun a => logScale I a) atTop (𝓝 (-(1 / 2) * Real.log I)) := by
  have hx : Tendsto (fun a : ℝ => I * Real.exp (2 * a)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop hI
  have hw := tendsto_weight_of_atTop hx
  constructor
  · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul_const μ |>.add (hw.mul_const h)
    simpa [center, weight] using this
  · have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp hw).const_mul (1 / 2)
    rw [Real.log_one, mul_zero] at hl
    have := hl.add_const (-(1 / 2) * Real.log I)
    rw [zero_add] at this
    refine this.congr fun a => ?_
    have hp := one_add_pos hI.le a
    rw [Function.comp, Real.log_div (by positivity) hp.ne', Real.log_mul hI.ne' (by positivity),
      Real.log_exp, logScale]
    ring

/-! ### What whitening means -/

/-- With prior `N(μ, exp (2 a))` and a Gaussian likelihood of information `I` around `h`, the
log-density of `z` including the log-Jacobian is `-z² / 2` plus a term in the parents alone. So `z`
is standard normal and independent of the parents, and the parents have their exact marginal
`N(h; μ, exp (2 a) + 1 / I)`. -/
theorem whitens {I : ℝ} (hI : 0 ≤ I) (h a μ z : ℝ) :
    let θ := center I h a μ + Real.exp (logScale I a) * z;
    -(θ - μ) ^ 2 / (2 * Real.exp (2 * a)) - a - I * (θ - h) ^ 2 / 2 + logScale I a =
      -z ^ 2 / 2 + (-I * (h - μ) ^ 2 / (2 * (1 + I * Real.exp (2 * a))) -
        1 / 2 * Real.log (1 + I * Real.exp (2 * a))) := by
  intro θ
  have hp := one_add_pos hI a
  have hT := Real.exp_pos (2 * a)
  have hs : Real.exp (logScale I a) ^ 2 * (1 + I * Real.exp (2 * a)) = Real.exp (2 * a) := by
    rw [exp_logScale hI, div_pow, ← Real.exp_natCast_mul, Real.sq_sqrt (by positivity)]
    push_cast
    rw [mul_comm _ I, div_mul_cancel₀ _ hp.ne']
  have hθ : θ = center I h a μ + Real.exp (logScale I a) * z := rfl
  have hls : logScale I a = a - 1 / 2 * Real.log (1 + I * Real.exp (2 * a)) := rfl
  have hc : center I h a μ = (μ + I * Real.exp (2 * a) * h) / (1 + I * Real.exp (2 * a)) := by
    unfold center weight
    field_simp
    ring
  rw [hθ, hc]
  generalize Real.exp (logScale I a) = s at *
  rw [hls]
  generalize Real.exp (2 * a) = T at *
  have key : -((μ + I * T * h) / (1 + I * T) + s * z - μ) ^ 2 / (2 * T) -
      I * ((μ + I * T * h) / (1 + I * T) + s * z - h) ^ 2 / 2 =
      -z ^ 2 / 2 + -I * (h - μ) ^ 2 / (2 * (1 + I * T)) -
        z ^ 2 / (2 * T) * (s ^ 2 * (1 + I * T) - T) := by
    field_simp
    ring
  rw [hs, sub_self, mul_zero, sub_zero] at key
  linarith

/-! ## 2. All children, with parents that are children themselves -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One hierarchical edge: a child whose prior location and log-scale read other coordinates. -/
structure Edge (ι : Type*) [DecidableEq ι] where
  child : ι
  loc : (ι → ℝ) → ℝ
  logTau : (ι → ℝ) → ℝ
  info : ℝ
  center : ℝ
  measurable_loc : Measurable loc
  measurable_logTau : Measurable logTau
  /-- The engine refuses an edge that reads its own child. -/
  loc_ignores : ∀ x y, loc (Function.update x child y) = loc x
  logTau_ignores : ∀ x y, logTau (Function.update x child y) = logTau x

namespace Edge

variable (e : Edge ι)

/-- Zero out evidence for one child (returned when the held-out validation gate rejects it). -/
def zeroEvidence : Edge ι := { e with info := 0, center := 0 }

/-- Apply a per-child held-out gate: keep evidence iff `accept = true`, otherwise zero it out. -/
def gate (accept : Bool) : Edge ι := if accept then e else e.zeroEvidence

/-- Center of the child given all other coordinates. -/
def mid (x : ι → ℝ) : ℝ := GroupWhitening.center e.info e.center (e.logTau x) (e.loc x)

/-- Log-scale of the child given all other coordinates. -/
def ls (x : ι → ℝ) : ℝ := logScale e.info (e.logTau x)

/-- Replace `z` by the child. -/
def fwd (x : ι → ℝ) : ι → ℝ :=
  Function.update x e.child (e.mid x + Real.exp (e.ls x) * x e.child)

/-- Replace the child by `z`. -/
def inv (x : ι → ℝ) : ι → ℝ :=
  Function.update x e.child ((x e.child - e.mid x) * Real.exp (-e.ls x))

omit [Fintype ι] in
/-- A child zeroed by the held-out gate reduces identically to standard non-centering. -/
theorem zeroEvidence_noncentered (x : ι → ℝ) :
    e.zeroEvidence.fwd x =
        Function.update x e.child (e.loc x + Real.exp (e.logTau x) * x e.child) ∧
      e.zeroEvidence.ls x = e.logTau x := by
  simp [zeroEvidence, fwd, mid, ls, GroupWhitening.center, logScale]

omit [Fintype ι] in
/-- Rejecting a child at the held-out gate reduces it identically to standard non-centering. -/
theorem gate_false_noncentered (x : ι → ℝ) :
    (e.gate false).fwd x =
        Function.update x e.child (e.loc x + Real.exp (e.logTau x) * x e.child) ∧
      (e.gate false).ls x = e.logTau x := by
  simpa [gate] using e.zeroEvidence_noncentered x

omit [Fintype ι] in
theorem mid_update (x : ι → ℝ) (y : ℝ) : e.mid (Function.update x e.child y) = e.mid x := by
  simp [mid, e.loc_ignores, e.logTau_ignores]

omit [Fintype ι] in
theorem ls_update (x : ι → ℝ) (y : ℝ) : e.ls (Function.update x e.child y) = e.ls x := by
  simp [ls, e.logTau_ignores]

omit [Fintype ι] in
theorem inv_fwd (x : ι → ℝ) : e.inv (e.fwd x) = x := by
  have : ∀ s y : ℝ, Real.exp s * y * Real.exp (-s) = y := fun s y => by
    rw [mul_right_comm, ← Real.exp_add]; simp
  simp [inv, fwd, mid_update, ls_update, this]

omit [Fintype ι] in
theorem fwd_inv (x : ι → ℝ) : e.fwd (e.inv x) = x := by
  have : ∀ s m y : ℝ, m + Real.exp s * ((y - m) * Real.exp (-s)) = y := fun s m y => by
    rw [mul_left_comm, ← Real.exp_add]; simp
  simp [inv, fwd, mid_update, ls_update, this]

omit [Fintype ι] in
theorem measurable_ls : Measurable e.ls := by
  unfold ls logScale; have := e.measurable_logTau; fun_prop

omit [Fintype ι] in
theorem measurable_mid : Measurable e.mid := by
  unfold mid GroupWhitening.center weight
  have := e.measurable_logTau; have := e.measurable_loc
  fun_prop

omit [Fintype ι] in
theorem measurable_fwd : Measurable e.fwd := by
  have h1 := e.measurable_ls; have h2 := e.measurable_mid
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = e.child
  · subst hi; simp only [fwd, Function.update_self]; fun_prop
  · simp only [fwd, Function.update_of_ne hi]; fun_prop

/-- One child: an affine change of a single coordinate. -/
theorem lintegral_affine (m s : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f (m + Real.exp s * y) * ENNReal.ofReal (Real.exp s) = ∫⁻ y, f y := by
  have he : MeasurableEmbedding fun y : ℝ => Real.exp s * y :=
    measurableEmbedding_mulLeft₀ (Real.exp_pos s).ne'
  rw [← lintegral_add_left_eq_self f m]
  conv_rhs => rw [← Real.smul_map_volume_mul_left (Real.exp_pos s).ne']
  rw [lintegral_smul_measure, he.lintegral_map, abs_of_pos (Real.exp_pos s), smul_eq_mul,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

theorem lintegral_fwd (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (e.fwd x) * ENNReal.ofReal (Real.exp (e.ls x)) = ∫⁻ x, f x := by
  have hg : Measurable fun x => f (e.fwd x) * ENNReal.ofReal (Real.exp (e.ls x)) :=
    (hf.comp e.measurable_fwd).mul (e.measurable_ls.exp.ennreal_ofReal)
  rw [volume_pi, lintegral_eq_lmarginal_univ (fun _ => (0 : ℝ)),
    lintegral_eq_lmarginal_univ (fun _ => (0 : ℝ)),
    lmarginal_erase' _ hg (Finset.mem_univ e.child), lmarginal_erase' _ hf (Finset.mem_univ e.child)]
  congr 1
  funext x
  have : ∀ y, e.fwd (Function.update x e.child y) =
      Function.update x e.child (e.mid x + Real.exp (e.ls x) * y) := fun y => by
    simp [fwd, mid_update, ls_update]
  simp only [this, ls_update]
  exact lintegral_affine (e.mid x) (e.ls x) fun y => f (Function.update x e.child y)

end Edge

/-- The engine's map: the edges in topological order. -/
def run : List (Edge ι) → (ι → ℝ) → ι → ℝ
  | [], x => x
  | e :: es, x => run es (e.fwd x)

/-- Exact inverse of `run`, unwinding the edges in reverse topological order. -/
def runInv : List (Edge ι) → (ι → ℝ) → ι → ℝ
  | [], x => x
  | e :: es, x => e.inv (runInv es x)

/-- The engine's log-Jacobian: the sum of the log-scales, each where its edge reads it. -/
def logDet : List (Edge ι) → (ι → ℝ) → ℝ
  | [], _ => 0
  | e :: es, x => e.ls x + logDet es (e.fwd x)

omit [Fintype ι] in
/-- Exact left inverse roundtrip across an arbitrary chain of funnel edges. -/
theorem runInv_run (es : List (Edge ι)) (x : ι → ℝ) : runInv es (run es x) = x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [run, runInv]
    rw [ih (e.fwd x), e.inv_fwd]

omit [Fintype ι] in
/-- Exact right inverse roundtrip across an arbitrary chain of funnel edges. -/
theorem run_runInv (es : List (Edge ι)) (x : ι → ℝ) : run es (runInv es x) = x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [run, runInv]
    rw [e.fwd_inv, ih x]

omit [Fintype ι] in
/-- Remapping `v_old -> u = run oldEs v_old -> v_new = runInv newEs u` preserves `u` identically,
and rolling back to `oldEs` recovers the exact prior coordinates `v_old`. -/
theorem remap_and_rollback_exact (oldEs newEs : List (Edge ι)) (v : ι → ℝ) :
    run newEs (runInv newEs (run oldEs v)) = run oldEs v ∧
      runInv oldEs (run oldEs v) = v :=
  ⟨run_runInv newEs (run oldEs v), runInv_run oldEs v⟩

omit [Fintype ι] in
/-- The coordinates are a bijection for every information and center, right or wrong. -/
theorem run_bijective (es : List (Edge ι)) : Function.Bijective (run es) :=
  Function.bijective_iff_has_inverse.2 ⟨runInv es, runInv_run es, run_runInv es⟩

omit [Fintype ι] in
theorem measurable_run (es : List (Edge ι)) : Measurable (run es) := by
  induction es with
  | nil => exact measurable_id
  | cons e es ih => exact ih.comp e.measurable_fwd

omit [Fintype ι] in
theorem measurable_logDet (es : List (Edge ι)) : Measurable (logDet es) := by
  induction es with
  | nil => exact measurable_const
  | cons e es ih => exact e.measurable_ls.add (ih.comp e.measurable_fwd)

/-- Every integral stays the same if the density is multiplied by `exp (logDet)`. -/
theorem lintegral_run (es : List (Edge ι)) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (run es x) * ENNReal.ofReal (Real.exp (logDet es x)) = ∫⁻ x, f x := by
  induction es with
  | nil => simp [run, logDet]
  | cons e es ih =>
    rw [← ih, ← e.lintegral_fwd
      (fun x => f (run es x) * ENNReal.ofReal (Real.exp (logDet es x)))
      ((hf.comp (measurable_run es)).mul (measurable_logDet es).exp.ennreal_ofReal)]
    refine lintegral_congr fun x => ?_
    simp only [run, logDet]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring

/-- Draws from the density in the new coordinates, mapped back, are draws from the target. -/
theorem map_run (es : List (Edge ι)) (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (run es) (volume.withDensity fun x =>
      p (run es x) * ENNReal.ofReal (Real.exp (logDet es x))) = volume.withDensity p := by
  ext s hs
  rw [Measure.map_apply (measurable_run es) hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_run es hs), ← lintegral_indicator hs,
    ← lintegral_indicator (measurable_run es hs), ← lintegral_run es _ (hp.indicator hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : run es x ∈ s <;> simp [Set.indicator, hx]

/-- Whether a candidate group-whitening install commits (`ok = true`) or rolls back (`ok = false`),
the resulting pushforward measure equals the exact target density `p`. -/
theorem map_run_commit_or_rollback (ok : Bool) (oldEs newEs : List (Edge ι))
    (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    let es := if ok then newEs else oldEs
    Measure.map (run es) (volume.withDensity fun x =>
      p (run es x) * ENNReal.ofReal (Real.exp (logDet es x))) = volume.withDensity p := by
  cases ok <;> exact map_run _ p hp

/-! ## 3. Frozen-transport pullback invariance and bridge evidence -/

/-- Exact pushforward and normalizing-constant preservation for any frozen `GroupWhitening`
transport `es` (including misfitted frozen transports): pushing forward the Jacobian-weighted
pulled-back measure `p (run es z) * exp (logDet es z) dz` through `run es` recovers the base
target measure `volume.withDensity p`, and both measures have the exact same total mass. -/
theorem map_run_base (es : List (Edge ι)) (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    Measure.map (run es) (volume.withDensity fun z =>
      p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))) = volume.withDensity p ∧
    (volume.withDensity fun z =>
      p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))) Set.univ =
      (volume.withDensity p) Set.univ := by
  refine ⟨map_run es p hp, ?_⟩
  have hm := congrArg (fun μ : Measure (ι → ℝ) => μ Set.univ) (map_run es p hp)
  simpa only [Measure.map_apply (measurable_run es) MeasurableSet.univ, Set.preimage_univ] using hm

/-- Lebesgue-integral density preservation under any frozen `GroupWhitening` transport `es`:
`∫⁻ z, p (run es z) * exp (logDet es z) = ∫⁻ u, p u`. -/
theorem lintegral_run_density (es : List (Edge ι)) (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    ∫⁻ z, p (run es z) * ENNReal.ofReal (Real.exp (logDet es z)) = ∫⁻ u, p u :=
  lintegral_run es p hp

/-- Normalizing-constant and log-evidence invariance under any frozen `GroupWhitening`
transport `es`: the total mass `Z`, `ENNReal.log Z`, and `Real.log Z.toReal` are identical
in base `u`-coordinates and frozen transport `z`-coordinates. -/
theorem totalMass_run_eq (es : List (Edge ι)) (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p) :
    let pulled := volume.withDensity fun z =>
      p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))
    let target := volume.withDensity p
    pulled Set.univ = target Set.univ ∧
    pulled Set.univ = ∫⁻ u, p u ∧
    ENNReal.log (pulled Set.univ) = ENNReal.log (target Set.univ) ∧
    Real.log (pulled Set.univ).toReal = Real.log (target Set.univ).toReal := by
  intro pulled target
  have hmass : pulled Set.univ = target Set.univ := (map_run_base es p hp).2
  have htarget : target Set.univ = ∫⁻ u, p u := by
    simp [target, withDensity_apply _ MeasurableSet.univ]
  exact ⟨hmass, hmass.trans htarget, congrArg ENNReal.log hmass,
    congrArg (fun Z => Real.log Z.toReal) hmass⟩

/-- Exact pushforward of the normalized target posterior under any frozen `GroupWhitening`
transport `es`: dividing the pulled-back density by `Z = ∫⁻ u, p u` (with `0 < Z < ∞`)
defines a probability measure in frozen `z`-coordinates whose pushforward through `run es`
equals the exact normalized base posterior `volume.withDensity (fun u => p u / Z)`. -/
theorem map_run_normalized (es : List (Edge ι)) (p : (ι → ℝ) → ℝ≥0∞) (hp : Measurable p)
    {Z : ℝ≥0∞} (hZ : Z = ∫⁻ u, p u) (hZ0 : Z ≠ 0) (hZtop : Z ≠ ∞) :
    let π_z := volume.withDensity fun z =>
      (p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))) / Z
    let π_u := volume.withDensity fun u => p u / Z
    Measure.map (run es) π_z = π_u ∧
      IsProbabilityMeasure π_z ∧
      IsProbabilityMeasure π_u := by
  intro π_z π_u
  have hdens :
      (fun z => (p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))) / Z) =
      (fun z => (p (run es z) / Z) * ENNReal.ofReal (Real.exp (logDet es z))) := by
    funext z
    simp only [div_eq_mul_inv]
    ring
  have hbase := map_run_base es (fun u => p u / Z) (hp.div_const Z)
  have hmap : Measure.map (run es) π_z = π_u := by
    simpa only [π_z, π_u, hdens] using hbase.1
  have hmass_u : π_u Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hp, ← hZ, ENNReal.mul_inv_cancel hZ0 hZtop]
  have hmass_z : π_z Set.univ = 1 := by
    have hz : π_z Set.univ = π_u Set.univ := by
      simpa only [π_z, π_u, hdens] using hbase.2
    exact hz.trans hmass_u
  exact ⟨hmap, ⟨hmass_z⟩, ⟨hmass_u⟩⟩

/-- Bochner-integral total-mass and log-evidence preservation under any frozen
`GroupWhitening` transport `es`: for any measurable nonnegative integrable target density
`p : (ι → ℝ) → ℝ`, the Jacobian-weighted pullback `p (run es z) * exp (logDet es z)` is
integrable with the exact same total mass `Z` and `Real.log Z`. -/
theorem integral_run_eq (es : List (Edge ι)) {p : (ι → ℝ) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) :
    let p_z := fun z => p (run es z) * Real.exp (logDet es z)
    Integrable p_z volume ∧
    (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume ∧
    Real.log (∫ z, p_z z ∂volume) = Real.log (∫ u, p u ∂volume) := by
  intro p_z
  have hmeas_pz : Measurable p_z :=
    (hp_meas.comp (measurable_run es)).mul (measurable_logDet es).exp
  have hnonneg_pz : ∀ z, 0 ≤ p_z z := fun z =>
    mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  have hlint :
      (∫⁻ z, ENNReal.ofReal (p_z z) ∂volume) = ∫⁻ u, ENNReal.ofReal (p u) ∂volume := by
    have hrun := lintegral_run es (fun u => ENNReal.ofReal (p u))
      (ENNReal.measurable_ofReal.comp hp_meas)
    rw [← hrun]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (hp_nonneg _)
  have hfin_orig : (∫⁻ u, ENNReal.ofReal (p u) ∂volume) < ∞ := by
    have hlt := hp_int.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hp_nonneg _)] using hlt
  have hint_pz : Integrable p_z volume := by
    refine ⟨hmeas_pz.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ z, ‖p_z z‖ₑ ∂volume) = ∫⁻ z, ENNReal.ofReal (p_z z) ∂volume :=
      lintegral_congr fun z => Real.eNorm_eq_ofReal (hnonneg_pz z)
    rw [heq, hlint]
    exact hfin_orig
  have hint_eq : (∫ z, p_z z ∂volume) = ∫ u, p u ∂volume := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_pz) hint_pz.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int.aestronglyMeasurable,
      hlint]
  exact ⟨hint_pz, hint_eq, congrArg Real.log hint_eq⟩

/-- **Bridge identity in frozen transport coordinates (`BasinEvidence` connection):**
For any frozen `GroupWhitening` transport `es`, measurable nonnegative integrable target
density `p` with positive total mass `Z = ∫ u, p u`, positive reference density `q_z` on
frozen `z`-coordinates, and bridge scale `c > 0`, evaluating Meng–Wong's bridge identity
(`BasinEvidence.log_mass_eq_bridge`) directly in frozen `z`-coordinates against the
Jacobian-weighted pullback `p_z (z) = p (run es z) * exp (logDet es z)` yields the exact
target normalizing constant `Z` and `Real.log Z`. -/
theorem bridge_in_frozen_transport_coords (es : List (Edge ι))
    {p q_z : (ι → ℝ) → ℝ} {c : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume)
    (hZ : 0 < ∫ u, p u ∂volume)
    (hq_z : ∀ z, 0 < q_z z) (hc : 0 < c)
    (hB : 0 < ∫ z, BasinEvidence.basinTerm
        (fun w => p (run es w) * Real.exp (logDet es w)) q_z c z *
        ((p (run es z) * Real.exp (logDet es z)) / (∫ u, p u ∂volume)) ∂volume) :
    let p_z := fun z => p (run es z) * Real.exp (logDet es z)
    let Z := ∫ u, p u ∂volume
    (∫ z, p_z z ∂volume) = Z ∧
    Real.log Z = Real.log c +
      Real.log (∫ z, BasinEvidence.referenceTerm p_z q_z c z * q_z z ∂volume) -
      Real.log (∫ z, BasinEvidence.basinTerm p_z q_z c z * (p_z z / Z) ∂volume) := by
  intro p_z Z
  have hmass := (integral_run_eq es hp_meas hp_nonneg hp_int).2.1
  have hpz_nonneg : ∀ z, 0 ≤ p_z z := fun z => mul_nonneg (hp_nonneg _) (Real.exp_pos _).le
  exact ⟨hmass, BasinEvidence.log_mass_eq_bridge volume hpz_nonneg hq_z hc hZ hB⟩

/-- **General bridge-weight identity in frozen transport coordinates:**
For any frozen `GroupWhitening` transport `es`, measurable target density `p : (ι → ℝ) → ℝ≥0∞`
with finite positive normalizing constant `Z = ∫⁻ u, p u`, normalized measurable reference
density `q_z` in transport `z`-coordinates (`∫⁻ z, q_z z = 1`), and arbitrary measurable bridge
weight `h : (ι → ℝ) → ℝ≥0∞`:
1. `Q_z = volume.withDensity q_z` and the normalized pullback
   `π_z = volume.withDensity (fun z => p_z z / Z)` are probability measures, and
   `Measure.map (run es) π_z` is the exact normalized target posterior in base coordinates.
2. The bridge expectations satisfy `∫⁻ z, h z * p_z z ∂Q_z = Z * ∫⁻ z, h z * q_z z ∂π_z`.
3. Whenever the denominator expectation `den = ∫⁻ z, h z * q_z z ∂π_z` is positive and finite,
   the bridge ratio recovers the exact target normalizing constant `Z = ∫⁻ u, p u` and
   `Real.log num.toReal - Real.log den.toReal = Real.log Z.toReal`. -/
theorem bridge_weight_in_frozen_transport_coords (es : List (Edge ι))
    {p q_z h : (ι → ℝ) → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q_z) (hh : Measurable h)
    (hq_norm : ∫⁻ z, q_z z = 1)
    (hZ0 : (∫⁻ u, p u) ≠ 0) (hZtop : (∫⁻ u, p u) ≠ ∞) :
    let Z := ∫⁻ u, p u
    let p_z := fun z => p (run es z) * ENNReal.ofReal (Real.exp (logDet es z))
    let Q_z := volume.withDensity q_z
    let π_z := volume.withDensity fun z => p_z z / Z
    let num := ∫⁻ z, h z * p_z z ∂Q_z
    let den := ∫⁻ z, h z * q_z z ∂π_z
    IsProbabilityMeasure Q_z ∧
    IsProbabilityMeasure π_z ∧
    Measure.map (run es) π_z = (volume.withDensity fun u => p u / Z) ∧
    num = Z * den ∧
    (den ≠ 0 → den ≠ ∞ →
      num / den = Z ∧
      Real.log num.toReal - Real.log den.toReal = Real.log Z.toReal) := by
  intro Z p_z Q_z π_z num den
  have hQ_prob : IsProbabilityMeasure Q_z := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hq_norm
  obtain ⟨hmap, hπ_prob, _⟩ := map_run_normalized es p hp rfl hZ0 hZtop
  have hpz_meas : Measurable p_z :=
    (hp.comp (measurable_run es)).mul (measurable_logDet es).exp.ennreal_ofReal
  have hbridge : num = Z * den := by
    have hnum : num = ∫⁻ z, q_z z * (h z * p_z z) :=
      lintegral_withDensity_eq_lintegral_mul _ hq (hh.mul hpz_meas)
    have hden : den = ∫⁻ z, (p_z z / Z) * (h z * q_z z) :=
      lintegral_withDensity_eq_lintegral_mul _ (hpz_meas.div_const Z) (hh.mul hq)
    rw [hnum, hden, ← lintegral_const_mul' _ _ hZtop]
    refine lintegral_congr fun z => ?_
    have hZcancel : Z * Z⁻¹ = 1 := ENNReal.mul_inv_cancel hZ0 hZtop
    calc q_z z * (h z * p_z z)
        = p_z z * (h z * q_z z) := by ring
      _ = (p_z z * (Z * Z⁻¹)) * (h z * q_z z) := by rw [hZcancel, mul_one]
      _ = Z * ((p_z z / Z) * (h z * q_z z)) := by rw [div_eq_mul_inv]; ring
  refine ⟨hQ_prob, hπ_prob, hmap, hbridge, fun hden0 hdentop => ?_⟩
  have hratio : num / den = Z := by
    rw [hbridge, ENNReal.mul_div_cancel_right hden0 hdentop]
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
  have hdenpos : 0 < den.toReal := ENNReal.toReal_pos hden0 hdentop
  have hlog : Real.log num.toReal - Real.log den.toReal = Real.log Z.toReal := by
    rw [hbridge, ENNReal.toReal_mul, Real.log_mul hZpos.ne' hdenpos.ne']
    ring
  exact ⟨hratio, hlog⟩

end Cascade.Transforms.GroupWhitening

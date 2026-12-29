import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.SoundRewrite

/-!
# LogQuad Gaussian marginalization and BlockDiag plate elimination

* `sufficient_stats_normal_sum` — collapsing `n` iid Normal observations into a single `LogQuad`.
* `sufficient_stats_normal_weighted_centered` — marginal density with unequal scales.
* `west_weighted_stats_exact` — equivalence of online and batch weighted statistics.
* `LogQuad.marginalLogZ` — closed-form marginal log-normalizer of a 1D `LogQuad`.
* `logQuad_add` — additive closure of `LogQuad` natural parameters.
* `logQuad_complete_square` — completing the square for `P > 0`.
* `logQuad_integral_eq` / `logQuad_lintegral_eq` — exact 1D Gaussian marginal integral
  (Bochner and `ENNReal` Lebesgue forms).
* `logQuad_eliminate_sound` — `SoundRewrite` eliminating one conditionally Gaussian latent
  variable `x : ℝ` given `θ : Θ`.
* `logQuad_blockDiag_sound` — `SoundRewrite` eliminating an independent finite plate `Fin G → ℝ`
  of conditionally Gaussian latent variables given `θ : Θ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumenomicsPPL

/-! ## Sufficient statistics and `LogQuad` algebra -/

/-- Collapsing `n` iid 1D Normal log-likelihood terms with shared mean `α` and scale `σ > 0`
yields a single `LogQuad` parameterized by the sufficient statistics `(n, ∑ y, ∑ y^2)`. -/
theorem sufficient_stats_normal_sum (n : ℕ) (y : Fin n → ℝ) (α σ : ℝ) (hσ : 0 < σ) :
    ∑ i : Fin n, (-(y i - α) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) =
      (LogQuad.mk ((n : ℝ) / σ ^ 2) ((∑ i, y i) / σ ^ 2)
        (-(∑ i, (y i) ^ 2) / (2 * σ ^ 2) -
          (n : ℝ) * (Real.log σ + (1 / 2) * Real.log (2 * Real.pi)))).eval α := by
  have hterm : ∀ i : Fin n,
      -(y i - α) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi) =
        (-(1 / 2) * (1 / σ ^ 2) * α ^ 2 + (1 / σ ^ 2) * α * y i +
          (-(1 / (2 * σ ^ 2)) * (y i) ^ 2)) -
          (Real.log σ + (1 / 2) * Real.log (2 * Real.pi)) := by
    intro i
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  unfold LogQuad.eval
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Marginal log-normalizer `log ∫ exp(q.eval x) dx` for a `LogQuad` with positive precision. -/
def LogQuad.marginalLogZ (q : LogQuad) : ℝ :=
  q.b ^ 2 / (2 * q.P) + (1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log q.P + q.c

/-- Pointwise addition of two `LogQuad`s adds their natural parameters componentwise. -/
theorem logQuad_add (q₁ q₂ : LogQuad) (x : ℝ) :
    q₁.eval x + q₂.eval x =
      (LogQuad.mk (q₁.P + q₂.P) (q₁.b + q₂.b) (q₁.c + q₂.c)).eval x := by
  unfold LogQuad.eval
  ring

/-- Completing the square for a `LogQuad` with positive precision `q.P > 0`. -/
theorem logQuad_complete_square (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    q.eval x = -(1 / 2) * q.P * (x - q.b / q.P) ^ 2 + (q.b ^ 2 / (2 * q.P) + q.c) := by
  unfold LogQuad.eval
  have hP0 : q.P ≠ 0 := hP.ne'
  field_simp
  ring

/-! ## Weighted Gaussian observations -/

/-- The Gaussian prior in the natural parameters of `normal_logQuad_eq`. -/
def normal_logQuad (μ τ : ℝ) : LogQuad :=
  ⟨1 / τ ^ 2, μ / τ ^ 2, -(μ ^ 2) / (2 * τ ^ 2) - Real.log τ -
    (1 / 2) * Real.log (2 * Real.pi)⟩

/-- Likelihood for a common location with observation-specific standard deviations. -/
def weightedNormalLogQuad {n : ℕ} (y s : Fin n → ℝ) : LogQuad :=
  ⟨∑ i, 1 / (s i) ^ 2, ∑ i, 1 / (s i) ^ 2 * y i,
    -(∑ i, 1 / (s i) ^ 2 * (y i) ^ 2) / 2 - ∑ i, Real.log (s i) -
      (n : ℝ) / 2 * Real.log (2 * Real.pi)⟩

/-- Combine natural parameters as in `logQuad_add`. -/
def LogQuad.combine (p q : LogQuad) : LogQuad :=
  ⟨p.P + q.P, p.b + q.b, p.c + q.c⟩

/-- The weighted first and second moments suffice for the heteroscedastic likelihood. -/
theorem sufficient_stats_normal_weighted (n : ℕ) (y s : Fin n → ℝ) (α : ℝ)
    (hs : ∀ i, 0 < s i) :
    ∑ i, (-(y i - α) ^ 2 / (2 * (s i) ^ 2) - Real.log (s i) -
      (1 / 2) * Real.log (2 * Real.pi)) = (weightedNormalLogQuad y s).eval α := by
  have term (i : Fin n) :
      -(y i - α) ^ 2 / (2 * (s i) ^ 2) =
        -(1 / 2) * (1 / (s i) ^ 2) * α ^ 2 + (1 / (s i) ^ 2 * y i) * α -
          (1 / (s i) ^ 2 * (y i) ^ 2) / 2 := by
    have := hs i
    field_simp
    ring
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_div, LogQuad.eval, weightedNormalLogQuad]
  ring

/-- Moving the center from the weighted mean to `a` adds a squared displacement.
The moment equation also covers the empty prefix of an online calculation. -/
theorem weighted_scatter_shift {n : ℕ} (w y : Fin n → ℝ) (m a : ℝ)
    (hm : ∑ i, w i * y i = (∑ i, w i) * m) :
    ∑ i, w i * (y i - a) ^ 2 =
      (∑ i, w i * (y i - m) ^ 2) + (∑ i, w i) * (m - a) ^ 2 := by
  have term (i : Fin n) :
      w i * (y i - a) ^ 2 = w i * (y i - m) ^ 2 + w i * (m - a) ^ 2 +
        (w i * y i - w i * m) * (2 * (m - a)) := by ring
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hm, sub_self, zero_mul, add_zero]

/-- With positive weights the batch mean satisfies the moment equation even for `n = 0`. -/
lemma weighted_mean_moment {n : ℕ} (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i, w i * y i = (∑ i, w i) * ((∑ i, w i * y i) / ∑ i, w i) := by
  cases n with
  | zero => simp
  | succ n =>
    have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    rw [mul_div_cancel₀ _ hW.ne']

/-- Centering isolates the within-group scatter from the prior-to-mean displacement.
For an empty group, Lean's total division sets the unused mean to zero. -/
theorem sufficient_stats_normal_weighted_centered (n : ℕ) (y s : Fin n → ℝ)
    (μ τ : ℝ) (hs : ∀ i, 0 < s i) (hτ : 0 < τ) :
    let w := fun i => 1 / (s i) ^ 2
    let W := ∑ i, w i
    let ybar := (∑ i, w i * y i) / W
    let S := ∑ i, w i * (y i - ybar) ^ 2
    let D := ∑ i, Real.log (s i)
    ((normal_logQuad μ τ).combine (weightedNormalLogQuad y s)).marginalLogZ =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - D - (1 / 2) * Real.log (1 + τ ^ 2 * W) -
        (1 / 2) * (S + W * (ybar - μ) ^ 2 / (1 + τ ^ 2 * W)) := by
  intro w W ybar S D
  have hw (i) : 0 < w i := one_div_pos.mpr (pow_pos (hs i) _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => (hw i).le
  have hm : ∑ i, w i * y i = W * ybar := weighted_mean_moment w y hw
  have hS : ∑ i, w i * (y i) ^ 2 = S + W * ybar ^ 2 := by
    simpa only [sub_zero] using weighted_scatter_shift w y ybar 0 hm
  have hlog : Real.log (1 / τ ^ 2 + W) = Real.log (1 + τ ^ 2 * W) - 2 * Real.log τ := by
    rw [show 1 / τ ^ 2 + W = (1 + τ ^ 2 * W) / τ ^ 2 by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hquad : (μ / τ ^ 2 + W * ybar) ^ 2 / (2 * (1 / τ ^ 2 + W)) =
      μ ^ 2 / (2 * τ ^ 2) + W * ybar ^ 2 / 2 -
        (1 / 2) * (W * (ybar - μ) ^ 2 / (1 + τ ^ 2 * W)) := by
    field_simp
    ring
  unfold LogQuad.marginalLogZ LogQuad.combine normal_logQuad weightedNormalLogQuad
  dsimp only
  rw [hm, hS, hlog, hquad]
  ring

/-- With no observations the normalized prior integrates to one. -/
theorem sufficient_stats_normal_weighted_empty (y s : Fin 0 → ℝ) (μ τ : ℝ) (hτ : 0 < τ) :
    ((normal_logQuad μ τ).combine (weightedNormalLogQuad y s)).marginalLogZ = 0 := by
  simpa using sufficient_stats_normal_weighted_centered 0 y s μ τ (fun i => Fin.elim0 i) hτ

/-! ## Online weighted scatter -/

/-- West's increment combines the cost of shifting the old center with the new residual. -/
theorem west_weighted_scatter_step (W₀ w ybar₀ y : ℝ) (hW₀ : 0 ≤ W₀) (hw : 0 < w) :
    let W := W₀ + w
    let ybar' := ybar₀ + (w / W) * (y - ybar₀)
    W₀ * (ybar₀ - ybar') ^ 2 + w * (y - ybar') ^ 2 =
      W₀ * (w / W) * (y - ybar₀) ^ 2 := by
  dsimp only
  field_simp
  ring

/-- Running weight, weighted mean and unnormalized centered sum of squares. -/
@[ext] structure CenteredStats where
  weight : ℝ
  mean : ℝ
  scatter : ℝ

/-- Update all three statistics using the old mean for both increments. -/
def CenteredStats.push (z : CenteredStats) (w y : ℝ) : CenteredStats :=
  let W := z.weight + w
  let r := w / W
  let δ := y - z.mean
  ⟨W, z.mean + r * δ, z.scatter + z.weight * r * δ ^ 2⟩

/-- Process the observations in index order, starting with the empty group. -/
def westWeightedStats : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → CenteredStats
  | 0, _, _ => ⟨0, 0, 0⟩
  | n + 1, w, y =>
    (westWeightedStats n (fun i => w i.castSucc) (fun i => y i.castSucc)).push
      (w (Fin.last n)) (y (Fin.last n))

/-- After every prefix, West's recurrence agrees with the batch statistics.
Thus the result depends only on the weighted observations, irrespective of their order. -/
theorem west_weighted_stats_exact (n : ℕ) (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let z := westWeightedStats n w y
    z.weight = ∑ i, w i ∧
    z.mean = (∑ i, w i * y i) / (∑ i, w i) ∧
    z.scatter = ∑ i, w i * (y i - z.mean) ^ 2 := by
  induction n with
  | zero => simp [westWeightedStats]
  | succ n ih =>
    let w₀ (i : Fin n) := w i.castSucc
    let y₀ (i : Fin n) := y i.castSucc
    let z := westWeightedStats n w₀ y₀
    let k := Fin.last n
    have hw₀ (i) : 0 < w₀ i := hw i.castSucc
    obtain ⟨hW, hm, hS⟩ := ih w₀ y₀ hw₀
    have hW₀ : 0 ≤ z.weight := hW.symm ▸ Finset.sum_nonneg fun i _ => (hw₀ i).le
    have hmoment : ∑ i, w₀ i * y₀ i = (∑ i, w₀ i) * z.mean := by
      rw [show z.mean = _ from hm]
      exact weighted_mean_moment w₀ y₀ hw₀
    let z' := z.push (w k) (y k)
    change z'.weight = _ ∧ z'.mean = _ ∧ z'.scatter = ∑ i, w i * (y i - z'.mean) ^ 2
    rw [Fin.sum_univ_castSucc w, Fin.sum_univ_castSucc (fun i => w i * y i),
      Fin.sum_univ_castSucc (fun i => w i * (y i - z'.mean) ^ 2)]
    rw [hmoment, weighted_scatter_shift w₀ y₀ z.mean z'.mean hmoment, ← hW, ← hS]
    refine ⟨rfl, ?_, ?_⟩
    · change z'.mean = (z.weight * z.mean + w k * y k) / (z.weight + w k)
      have hk := hw k
      dsimp only [z', CenteredStats.push]
      field_simp
      ring
    · rw [add_assoc]
      exact congrArg (z.scatter + ·)
        (west_weighted_scatter_step z.weight (w k) z.mean (y k) hW₀ (hw k)).symm

/-- Reordering the observation-weight pairs preserves all three online statistics. -/
theorem west_weighted_stats_perm (n : ℕ) (w y : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (e : Equiv.Perm (Fin n)) :
    westWeightedStats n (w ∘ e) (y ∘ e) = westWeightedStats n w y := by
  obtain ⟨hW, hm, hS⟩ := west_weighted_stats_exact n w y hw
  obtain ⟨hW', hm', hS'⟩ :=
    west_weighted_stats_exact n (w ∘ e) (y ∘ e) (fun i => hw (e i))
  have hmean : (westWeightedStats n (w ∘ e) (y ∘ e)).mean = (westWeightedStats n w y).mean := by
    simp only [hm', hm, Function.comp_apply, Equiv.sum_comp e w, Equiv.sum_comp e (fun i => w i * y i)]
  ext
  · rw [hW', hW]
    exact Equiv.sum_comp e w
  · exact hmean
  · rw [hS', hS, hmean]
    exact Equiv.sum_comp e (fun i => w i * (y i - (westWeightedStats n w y).mean) ^ 2)

/-! ## Conditional Gaussian parameters -/

/-- The observation and prior anchors give the same conditional mean. -/
theorem conditional_mean_obs_anchored (μ τ W ybar : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    ybar + (μ - ybar) / (1 + τ ^ 2 * W) =
      μ + (τ ^ 2 * W / (1 + τ ^ 2 * W)) * (ybar - μ) := by
  field_simp
  ring

/-- The observation anchor agrees with the natural-parameter conditional mean. -/
theorem conditional_mean_obs_anchored_eq_precision (μ τ W ybar : ℝ)
    (hτ : 0 < τ) (hW : 0 ≤ W) :
    ybar + (μ - ybar) / (1 + τ ^ 2 * W) =
      (μ / τ ^ 2 + W * ybar) / (1 / τ ^ 2 + W) := by
  field_simp
  ring

/-- The conditional variance can be expressed using the prior variance directly. -/
theorem conditional_var_obs_anchored (τ W : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    1 / (W + 1 / τ ^ 2) = τ ^ 2 / (1 + τ ^ 2 * W) := by
  field_simp
  ring

/-- The variance is the reciprocal of the combined precision. -/
theorem conditional_var_obs_anchored_eq_precision (τ W : ℝ) (hτ : 0 < τ) (hW : 0 ≤ W) :
    τ ^ 2 / (1 + τ ^ 2 * W) = 1 / (1 / τ ^ 2 + W) := by
  rw [← conditional_var_obs_anchored τ W hτ hW, add_comm W]

/-! ## Bridge to `gaussianPDFReal` and exact 1D integration -/

/-- Nonnegative variance `1 / P` as an `ℝ≥0` (using `Real.toNNReal` for clean measurability). -/
def invPrec (p : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / p)

private lemma coe_invPrec {p : ℝ} (hp : 0 < p) : (invPrec p : ℝ) = 1 / p :=
  Real.coe_toNNReal _ (by positivity)

private lemma invPrec_ne_zero {p : ℝ} (hp : 0 < p) : invPrec p ≠ 0 := by
  intro h
  have : (invPrec p : ℝ) = 0 := by rw [h]; rfl
  rw [coe_invPrec hp] at this
  exact (by positivity : (0 : ℝ) < 1 / p).ne' this

lemma measurable_invPrec {Θ : Type*} [MeasurableSpace Θ] {P : Θ → ℝ}
    (hP : Measurable P) : Measurable (fun θ => invPrec (P θ)) :=
  measurable_real_toNNReal.comp (measurable_const.div hP)

/-- Exact factorization of `exp(q.eval x)` into the marginal constant `exp(q.marginalLogZ)`
and the normalized Gaussian PDF `N(b / P, 1 / P)`. -/
lemma exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    Real.exp (q.eval x) =
      Real.exp q.marginalLogZ *
        gaussianPDFReal (q.b / q.P) (invPrec q.P) x := by
  rw [logQuad_complete_square q hP x, gaussianPDFReal, coe_invPrec hP]
  unfold LogQuad.marginalLogZ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hnorm : Real.exp ((1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log q.P) =
      Real.sqrt (2 * Real.pi * (1 / q.P)) := by
    rw [show (1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log q.P =
          Real.log (2 * Real.pi * (1 / q.P)) / 2 by
        rw [Real.log_mul h2pi.ne' (by positivity), Real.log_div one_ne_zero hP.ne', Real.log_one]
        ring]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    ring_nf
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (1 / q.P)) := by positivity
  have hsplit :
      Real.exp (q.b ^ 2 / (2 * q.P) + (1 / 2) * Real.log (2 * Real.pi) -
          (1 / 2) * Real.log q.P + q.c) =
        Real.exp (q.b ^ 2 / (2 * q.P) + q.c) *
          Real.exp ((1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log q.P) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, hnorm]
  have hcancel :
      Real.exp (q.b ^ 2 / (2 * q.P) + q.c) * Real.sqrt (2 * Real.pi * (1 / q.P)) *
        ((Real.sqrt (2 * Real.pi * (1 / q.P)))⁻¹ *
          Real.exp (-(x - q.b / q.P) ^ 2 / (2 * (1 / q.P)))) =
        Real.exp (q.b ^ 2 / (2 * q.P) + q.c) *
          Real.exp (-(x - q.b / q.P) ^ 2 / (2 * (1 / q.P))) := by
    field_simp
  rw [hcancel, ← Real.exp_add]
  congr 1
  have hP0 : q.P ≠ 0 := hP.ne'
  field_simp
  ring

/-- `ENNReal` version of `exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal`. -/
lemma ofReal_exp_logQuad_eval_eq (q : LogQuad) (hP : 0 < q.P) (x : ℝ) :
    ENNReal.ofReal (Real.exp (q.eval x)) =
      ENNReal.ofReal (Real.exp q.marginalLogZ) *
        gaussianPDF (q.b / q.P) (invPrec q.P) x := by
  rw [exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal q hP x,
    ENNReal.ofReal_mul (Real.exp_nonneg _), gaussianPDF]

/-- Exact 1D Gaussian marginal Bochner integral of a `LogQuad` with positive precision. -/
theorem logQuad_integral_eq (q : LogQuad) (hP : 0 < q.P) :
    ∫ x : ℝ, Real.exp (q.eval x) = Real.exp q.marginalLogZ := by
  simp_rw [exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal q hP]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (invPrec_ne_zero hP), mul_one]

/-- Exact 1D Gaussian marginal Lebesgue integral (`ENNReal`) of a `LogQuad` with positive
precision. -/
theorem logQuad_lintegral_eq (q : LogQuad) (hP : 0 < q.P) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (q.eval x)) ∂volume =
      ENNReal.ofReal (Real.exp q.marginalLogZ) := by
  simp_rw [ofReal_exp_logQuad_eval_eq q hP]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ (invPrec_ne_zero hP), mul_one]

/-! ## Conditional Gaussian kernels -/

/-- Measurable Markov kernel mapping `θ` to `gaussianReal (μ θ) (v θ)`. -/
def gaussKernel {Θ : Type*} [MeasurableSpace Θ] (μ : Θ → ℝ) (v : Θ → ℝ≥0)
    (hμ : Measurable μ) (hv : Measurable v) : Kernel Θ ℝ where
  toFun θ := gaussianReal (μ θ) (v θ)
  measurable' := measurable_gaussianReal.comp (hμ.prodMk hv)

instance instIsMarkovKernelGaussKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Θ → ℝ) (v : Θ → ℝ≥0) (hμ : Measurable μ) (hv : Measurable v) :
    IsMarkovKernel (gaussKernel μ v hμ hv) :=
  ⟨fun θ => instIsProbabilityMeasureGaussianReal (μ θ) (v θ)⟩

/-- Product Gaussian Markov kernel on `Fin G → ℝ`, defined recursively via `Kernel.prod` and
`MeasurableEquiv.piFinSuccAbove`. -/
def gaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    (G : ℕ) → (μ : Fin G → Θ → ℝ) → (v : Fin G → Θ → ℝ≥0) →
    (∀ g, Measurable (μ g)) → (∀ g, Measurable (v g)) →
    Kernel Θ (Fin G → ℝ)
  | 0, _, _, _, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | G + 1, μ, v, hμ, hv =>
    let k0 := gaussKernel (μ 0) (v 0) (hμ 0) (hv 0)
    let kRest := gaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
      (fun g => hμ g.succ) (fun g => hv g.succ)
    (k0 ×ₖ kRest).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm

instance instIsMarkovKernelGaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (μ : Fin G → Θ → ℝ) (v : Fin G → Θ → ℝ≥0)
      (hμ : ∀ g, Measurable (μ g)) (hv : ∀ g, Measurable (v g)),
      IsMarkovKernel (gaussBlockKernel G μ v hμ hv)
  | 0, _, _, _, _ => by
    change IsMarkovKernel (Kernel.deterministic (fun _ => Fin.elim0) measurable_const)
    infer_instance
  | G + 1, μ, v, hμ, hv => by
    let k0 := gaussKernel (μ 0) (v 0) (hμ 0) (hv 0)
    let kRest := gaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
      (fun g => hμ g.succ) (fun g => hv g.succ)
    have hRest : IsMarkovKernel kRest :=
      instIsMarkovKernelGaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
        (fun g => hμ g.succ) (fun g => hv g.succ)
    have hprod : IsMarkovKernel (k0 ×ₖ kRest) :=
      Kernel.IsMarkovKernel.prod k0 kRest
    exact Kernel.IsMarkovKernel.map (k0 ×ₖ kRest)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0).symm.measurable

/-- `gaussBlockKernel` evaluates at `θ` to the product measure `Measure.pi` of 1D Gaussians. -/
theorem gaussBlockKernel_apply {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (μ : Fin G → Θ → ℝ) (v : Fin G → Θ → ℝ≥0)
      (hμ : ∀ g, Measurable (μ g)) (hv : ∀ g, Measurable (v g)) (θ : Θ),
      gaussBlockKernel G μ v hμ hv θ =
        Measure.pi (fun g => gaussianReal (μ g θ) (v g θ))
  | 0, μ, v, _, _, θ => by
    change Kernel.deterministic (fun _ : Θ => (Fin.elim0 : Fin 0 → ℝ)) measurable_const θ = _
    rw [Kernel.deterministic_apply]
    refine (Measure.pi_eq fun s _ => ?_).symm
    have hset : Set.univ.pi s = Set.univ := by
      ext f
      simp only [Set.mem_pi, Set.mem_univ, forall_const, iff_true]
      intro g
      exact Fin.elim0 g
    rw [hset, measure_univ]
    simp
  | G + 1, μ, v, hμ, hv, θ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0
    let k0 := gaussKernel (μ 0) (v 0) (hμ 0) (hv 0)
    let kRest := gaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
      (fun g => hμ g.succ) (fun g => hv g.succ)
    have : IsMarkovKernel kRest :=
      instIsMarkovKernelGaussBlockKernel G (fun g => μ g.succ) (fun g => v g.succ)
        (fun g => hμ g.succ) (fun g => hv g.succ)
    change ((k0 ×ₖ kRest).map e.symm) θ = _
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
      gaussBlockKernel_apply G (fun g => μ g.succ) (fun g => v g.succ)
        (fun g => hμ g.succ) (fun g => hv g.succ) θ]
    have hmp := measurePreserving_piFinSuccAbove
      (fun g : Fin (G + 1) => gaussianReal (μ g θ) (v g θ)) 0
    exact hmp.symm.map_eq

/-! ## Measurability and integration helpers for `LogQuad` -/

private lemma measurable_logQuad_eval {Θ : Type*} [MeasurableSpace Θ]
    {P b c : Θ → ℝ} (hP : Measurable P) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun p : Θ × ℝ => (LogQuad.mk (P p.1) (b p.1) (c p.1)).eval p.2) := by
  unfold LogQuad.eval
  fun_prop

private lemma measurable_logQuad_marginalLogZ {Θ : Type*} [MeasurableSpace Θ]
    {P b c : Θ → ℝ} (hP : Measurable P) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun θ : Θ => (LogQuad.mk (P θ) (b θ) (c θ)).marginalLogZ) := by
  unfold LogQuad.marginalLogZ
  fun_prop

private lemma lintegral_logQuad_mul (q : LogQuad) (hP : 0 < q.P)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.exp q.marginalLogZ) *
        ∫⁻ x, f x ∂(gaussianReal (q.b / q.P) (invPrec q.P)) =
      ∫⁻ x, f x * ENNReal.ofReal (Real.exp (q.eval x)) ∂volume := by
  rw [gaussianReal_of_var_ne_zero _ (invPrec_ne_zero hP),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, ofReal_exp_logQuad_eval_eq q hP x]
  ring

/-! ## Soundness of Gaussian elimination -/

/-- Eliminating a single conditionally Gaussian latent variable `x : ℝ` from a joint measure
on `Θ × ℝ` whose log-density is a `LogQuad` in `x` with parameters `(P θ, b θ, c θ)`. -/
theorem logQuad_eliminate_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (P b c : Θ → ℝ) (hP : Measurable P) (hb : Measurable b) (hc : Measurable c)
    (hPpos : ∀ θ, 0 < P θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod volume).withDensity
        (fun p => ENNReal.ofReal (Real.exp ((LogQuad.mk (P p.1) (b p.1) (c p.1)).eval p.2))))
      (μΘ.withDensity
        (fun θ => ENNReal.ofReal (Real.exp ((LogQuad.mk (P θ) (b θ) (c θ)).marginalLogZ))))
      (Kernel.id ×ₖ gaussKernel (fun θ => b θ / P θ) (fun θ => invPrec (P θ))
        (hb.div hP) (measurable_invPrec hP)) where
  markov := by infer_instance
  sound := by
    let kGauss : Kernel Θ ℝ := gaussKernel (fun θ => b θ / P θ) (fun θ => invPrec (P θ))
      (hb.div hP) (measurable_invPrec hP)
    let w : Θ → ℝ≥0∞ := fun θ =>
      ENNReal.ofReal (Real.exp ((LogQuad.mk (P θ) (b θ) (c θ)).marginalLogZ))
    let d : Θ × ℝ → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp ((LogQuad.mk (P p.1) (b p.1) (c p.1)).eval p.2))
    have hw : Measurable w :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_logQuad_marginalLogZ hP hb hc))
    have hd : Measurable d :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_logQuad_eval hP hb hc))
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul μΘ hw (Kernel.measurable_coe _ hs),
      withDensity_apply _ hs,
      ← lintegral_indicator hs,
      MeasureTheory.lintegral_prod _ (hd.indicator hs).aemeasurable]
    refine lintegral_congr fun θ => ?_
    change w θ * (Kernel.id ×ₖ kGauss) θ s = _
    rw [Kernel.id_prod_apply' kGauss θ hs]
    have hKθ : kGauss θ (Prod.mk θ ⁻¹' s) =
        ∫⁻ x, s.indicator 1 (θ, x) ∂(gaussianReal (b θ / P θ) (invPrec (P θ))) := by
      have hm : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
      rw [← lintegral_indicator_one hm]
      rfl
    have hm_ind : Measurable (fun x : ℝ => s.indicator (1 : Θ × ℝ → ℝ≥0∞) (θ, x)) :=
      (measurable_const.indicator hs).comp measurable_prodMk_left
    rw [hKθ]
    refine (lintegral_logQuad_mul (LogQuad.mk (P θ) (b θ) (c θ)) (hPpos θ) hm_ind).trans ?_
    refine lintegral_congr fun x => ?_
    by_cases hmem : (θ, x) ∈ s <;> simp [hmem, d]
  fiberwise := isFiberwiseKernel_id_prod _

/-- Fiberwise preservation (`IsFiberwiseKernel`) for 1D `LogQuad` Gaussian elimination. -/
theorem logQuad_eliminate_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (P b : Θ → ℝ) (hP : Measurable P) (hb : Measurable b) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussKernel (fun θ => b θ / P θ) (fun θ => invPrec (P θ))
        (hb.div hP) (measurable_invPrec hP)) :=
  isFiberwiseKernel_id_prod _

/-- Inductive Fubini identity for a finite plate `Fin G → ℝ` of conditionally independent
1D `LogQuad` factors integrated against `gaussBlockKernel`. -/
private lemma lintegral_gaussBlockKernel {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (G : ℕ) (P b c : Fin G → Θ → ℝ)
      (hP : ∀ g, Measurable (P g)) (hb : ∀ g, Measurable (b g)), (∀ g, Measurable (c g)) →
      (∀ g θ, 0 < P g θ) → ∀ (θ : Θ)
      {f : (Fin G → ℝ) → ℝ≥0∞}, Measurable f →
      ENNReal.ofReal (Real.exp (∑ g, (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ)) *
        ∫⁻ x, f x ∂(gaussBlockKernel G
          (fun g θ => b g θ / P g θ)
          (fun g θ => invPrec (P g θ))
          (fun g => (hb g).div (hP g))
          (fun g => measurable_invPrec (hP g)) θ) =
      ∫⁻ x, f x *
          ENNReal.ofReal (Real.exp (∑ g, (LogQuad.mk (P g θ) (b g θ) (c g θ)).eval (x g)))
        ∂(Measure.pi fun _ => volume)
  | 0, _, _, _, _, _, _, _, θ, f, hf => by
    change ENNReal.ofReal (Real.exp 0) *
        ∫⁻ x, f x ∂(Kernel.deterministic (fun _ : Θ => (Fin.elim0 : Fin 0 → ℝ)) measurable_const θ) = _
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hf]
    have hvol : Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) =
        Measure.dirac Fin.elim0 :=
      Measure.pi_of_empty _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, mul_one]
    rw [hvol, lintegral_dirac' _ hf]
  | G + 1, P, b, c, hP, hb, hc, hPpos, θ, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (G + 1) => ℝ) 0
    let k0 := gaussKernel (fun θ => b 0 θ / P 0 θ) (fun θ => invPrec (P 0 θ))
      ((hb 0).div (hP 0)) (measurable_invPrec (hP 0))
    let kRest := gaussBlockKernel G
      (fun g θ => b g.succ θ / P g.succ θ)
      (fun g θ => invPrec (P g.succ θ))
      (fun g => (hb g.succ).div (hP g.succ))
      (fun g => measurable_invPrec (hP g.succ))
    have : IsMarkovKernel kRest :=
      instIsMarkovKernelGaussBlockKernel G
        (fun g θ => b g.succ θ / P g.succ θ)
        (fun g θ => invPrec (P g.succ θ))
        (fun g => (hb g.succ).div (hP g.succ))
        (fun g => measurable_invPrec (hP g.succ))
    let w0 : ℝ≥0∞ :=
      ENNReal.ofReal (Real.exp ((LogQuad.mk (P 0 θ) (b 0 θ) (c 0 θ)).marginalLogZ))
    let wRest : ℝ≥0∞ := ENNReal.ofReal
      (Real.exp (∑ g : Fin G, (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).marginalLogZ))
    have hw_split :
        ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ)) = w0 * wRest := by
      rw [Fin.sum_univ_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hLHS :
        ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ)) *
          ∫⁻ x, f x ∂(((k0 ×ₖ kRest).map e.symm) θ) =
        ∫⁻ y : ℝ, ∫⁻ rest : Fin G → ℝ,
          f (e.symm (y, rest)) *
            (ENNReal.ofReal (Real.exp ((LogQuad.mk (P 0 θ) (b 0 θ) (c 0 θ)).eval y)) *
              ENNReal.ofReal (Real.exp (∑ g : Fin G,
                (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).eval (rest g))))
          ∂(Measure.pi fun _ : Fin G => volume) ∂volume := by
      rw [hw_split, Kernel.map_apply _ e.symm.measurable,
        lintegral_map hf e.symm.measurable,
        Kernel.prod_apply,
        MeasureTheory.lintegral_prod (f := fun p => f (e.symm p))
          (hf.comp e.symm.measurable).aemeasurable]
      have hinner : ∀ y : ℝ,
          wRest * ∫⁻ rest, f (e.symm (y, rest)) ∂kRest θ =
            ∫⁻ rest, f (e.symm (y, rest)) *
              ENNReal.ofReal (Real.exp (∑ g : Fin G,
                (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).eval (rest g)))
              ∂(Measure.pi fun _ : Fin G => volume) := fun y =>
        lintegral_gaussBlockKernel G (fun g => P g.succ) (fun g => b g.succ) (fun g => c g.succ)
          (fun g => hP g.succ) (fun g => hb g.succ) (fun g => hc g.succ)
          (fun g => hPpos g.succ) θ ((hf.comp e.symm.measurable).comp measurable_prodMk_left)
      have hm_inner : Measurable (fun y : ℝ => ∫⁻ rest, f (e.symm (y, rest)) ∂kRest θ) :=
        (hf.comp e.symm.measurable).lintegral_prod_right'
      rw [mul_assoc, ← lintegral_const_mul _ hm_inner]
      simp_rw [hinner]
      have hm_prod : Measurable (fun p : ℝ × (Fin G → ℝ) =>
          f (e.symm p) *
            ENNReal.ofReal (Real.exp (∑ g : Fin G,
              (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).eval (p.2 g)))) := by
        refine (hf.comp e.symm.measurable).mul ?_
        refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
        refine Finset.measurable_sum _ fun g _ => ?_
        unfold LogQuad.eval
        fun_prop
      have hm_int : Measurable (fun y : ℝ =>
          ∫⁻ rest, f (e.symm (y, rest)) *
            ENNReal.ofReal (Real.exp (∑ g : Fin G,
              (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).eval (rest g)))
            ∂(Measure.pi fun _ : Fin G => volume)) :=
        hm_prod.lintegral_prod_right'
      refine (lintegral_logQuad_mul (LogQuad.mk (P 0 θ) (b 0 θ) (c 0 θ)) (hPpos 0 θ) hm_int).trans ?_
      refine lintegral_congr fun y => ?_
      rw [← lintegral_mul_const _ (by
        refine (hf.comp e.symm.measurable).comp measurable_prodMk_left |>.mul ?_
        refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
        refine Finset.measurable_sum _ fun g _ => ?_
        unfold LogQuad.eval
        fun_prop)]
      refine lintegral_congr fun rest => ?_
      ring
    have hRHS :
        ∫⁻ x, f x *
            ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
              (LogQuad.mk (P g θ) (b g θ) (c g θ)).eval (x g)))
          ∂(Measure.pi fun _ : Fin (G + 1) => volume) =
        ∫⁻ y : ℝ, ∫⁻ rest : Fin G → ℝ,
          f (e.symm (y, rest)) *
            (ENNReal.ofReal (Real.exp ((LogQuad.mk (P 0 θ) (b 0 θ) (c 0 θ)).eval y)) *
              ENNReal.ofReal (Real.exp (∑ g : Fin G,
                (LogQuad.mk (P g.succ θ) (b g.succ θ) (c g.succ θ)).eval (rest g))))
          ∂(Measure.pi fun _ : Fin G => volume) ∂volume := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (G + 1) => (volume : Measure ℝ)) 0).symm
      let gFn : (Fin (G + 1) → ℝ) → ℝ≥0∞ := fun x =>
        f x * ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
          (LogQuad.mk (P g θ) (b g θ) (c g θ)).eval (x g)))
      have hgFn : Measurable gFn := by
        refine hf.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_))
        refine Finset.measurable_sum _ fun g _ => ?_
        unfold LogQuad.eval
        fun_prop
      have hmap : ∫⁻ x, gFn x ∂(Measure.pi fun _ : Fin (G + 1) => volume) =
          ∫⁻ p, gFn (e.symm p) ∂(volume.prod (Measure.pi fun _ : Fin G => volume)) := by
        conv_lhs => rw [← hmp.map_eq]
        exact lintegral_map hgFn e.symm.measurable
      rw [hmap, MeasureTheory.lintegral_prod (f := fun p => gFn (e.symm p))
        (hgFn.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y => lintegral_congr fun rest => ?_
      change f (e.symm (y, rest)) *
          ENNReal.ofReal (Real.exp (∑ g : Fin (G + 1),
            (LogQuad.mk (P g θ) (b g θ) (c g θ)).eval (e.symm (y, rest) g))) = _
      rw [Fin.sum_univ_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have h0 : e.symm (y, rest) 0 = y := by simp [e]
      have hsucc : ∀ g : Fin G, e.symm (y, rest) g.succ = rest g := fun g => by simp [e]
      simp_rw [h0, hsucc]
    exact hLHS.trans hRHS.symm

/-- Eliminating an independent finite plate `Fin G → ℝ` of conditionally Gaussian `LogQuad`
factors from a joint measure on `Θ × (Fin G → ℝ)`, yielding the marginalized measure on `Θ`
with exact product-Gaussian conditional Markov kernel. -/
theorem logQuad_blockDiag_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (G : ℕ) (P b c : Fin G → Θ → ℝ)
    (hP : ∀ g, Measurable (P g)) (hb : ∀ g, Measurable (b g)) (hc : ∀ g, Measurable (c g))
    (hPpos : ∀ g θ, 0 < P g θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ => volume)).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          (∑ g : Fin G, (LogQuad.mk (P g p.1) (b g p.1) (c g p.1)).eval (p.2 g)))))
      (μΘ.withDensity
        (fun θ => ENNReal.ofReal (Real.exp
          (∑ g : Fin G, (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ))))
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) where
  markov := by
    have : IsMarkovKernel (gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) :=
      instIsMarkovKernelGaussBlockKernel G _ _ _ _
    infer_instance
  sound := by
    let kBlock : Kernel Θ (Fin G → ℝ) := gaussBlockKernel G
      (fun g θ => b g θ / P g θ)
      (fun g θ => invPrec (P g θ))
      (fun g => (hb g).div (hP g))
      (fun g => measurable_invPrec (hP g))
    have : IsMarkovKernel kBlock :=
      instIsMarkovKernelGaussBlockKernel G _ _ _ _
    let w : Θ → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp
      (∑ g : Fin G, (LogQuad.mk (P g θ) (b g θ) (c g θ)).marginalLogZ))
    let d : Θ × (Fin G → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
      (∑ g : Fin G, (LogQuad.mk (P g p.1) (b g p.1) (c g p.1)).eval (p.2 g)))
    have hw : Measurable w := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      exact Finset.measurable_sum _ fun g _ =>
        measurable_logQuad_marginalLogZ (hP g) (hb g) (hc g)
    have hd : Measurable d := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine Finset.measurable_sum _ fun g _ => ?_
      unfold LogQuad.eval
      fun_prop
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul μΘ hw (Kernel.measurable_coe _ hs),
      withDensity_apply _ hs,
      ← lintegral_indicator hs,
      MeasureTheory.lintegral_prod _ (hd.indicator hs).aemeasurable]
    refine lintegral_congr fun θ => ?_
    change w θ * (Kernel.id ×ₖ kBlock) θ s = _
    rw [Kernel.id_prod_apply' kBlock θ hs]
    have hKθ : kBlock θ (Prod.mk θ ⁻¹' s) =
        ∫⁻ x, s.indicator 1 (θ, x) ∂(kBlock θ) := by
      have hm : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
      rw [← lintegral_indicator_one hm]
      rfl
    have hm_ind : Measurable (fun x : Fin G → ℝ => s.indicator (1 : Θ × (Fin G → ℝ) → ℝ≥0∞) (θ, x)) :=
      (measurable_const.indicator hs).comp measurable_prodMk_left
    rw [hKθ]
    refine (lintegral_gaussBlockKernel G P b c hP hb hc hPpos θ hm_ind).trans ?_
    refine lintegral_congr fun x => ?_
    by_cases hmem : (θ, x) ∈ s <;> simp [hmem, d]
  fiberwise := by
    have : IsMarkovKernel (gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) :=
      instIsMarkovKernelGaussBlockKernel G _ _ _ _
    exact isFiberwiseKernel_id_prod _

/-- Fiberwise preservation (`IsFiberwiseKernel`) for block-diagonal plate `LogQuad` elimination. -/
theorem logQuad_blockDiag_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (G : ℕ) (P b : Fin G → Θ → ℝ)
    (hP : ∀ g, Measurable (P g)) (hb : ∀ g, Measurable (b g)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ => b g θ / P g θ)
        (fun g θ => invPrec (P g θ))
        (fun g => (hb g).div (hP g))
        (fun g => measurable_invPrec (hP g))) := by
  have : IsMarkovKernel (gaussBlockKernel G
      (fun g θ => b g θ / P g θ)
      (fun g θ => invPrec (P g θ))
      (fun g => (hb g).div (hP g))
      (fun g => measurable_invPrec (hP g))) :=
    instIsMarkovKernelGaussBlockKernel G _ _ _ _
  exact isFiberwiseKernel_id_prod _

end NumenomicsPPL

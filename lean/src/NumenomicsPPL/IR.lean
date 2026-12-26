import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.SoundRewrite

/-!
# IR v2 semantic types and density denotation for Numenomics PPL v2

Defines the core IR v2 metadata enums (`Stage`, `DimKind`, `Frame`, `Evidence`),
measurable additive log-density specifications (`LogFactor`, `DensitySpec`), the canonical
1D quadratic log-density form (`LogQuad`), and foundational soundness theorems:

* `DensitySpec.denote_nil` — empty factor list denotes `base`.
* `DensitySpec.denote_append` — concatenating factor lists composes `withDensity` via `exp_add`.
* `DensitySpec.denote_perm` — permuting factors preserves the denoted measure.
* `DensitySpec.denote_const_factor` — prepending a constant log-factor scales the measure.
* `normal_logQuad_eq` — 1D Gaussian log-density equals its canonical `LogQuad` form for `σ > 0`.
* `DensitySpec.soundRewrite_perm` — factor permutation yields a `SoundRewrite`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

/-! ## IR v2 semantic enums -/

/-- Execution stage of a binding or node in the IR v2 graph. -/
inductive Stage where
  | static
  | data
  | param
  | draw
  deriving DecidableEq, Repr, Inhabited

/-- Shape / indexing discipline of a dimension or plate. -/
inductive DimKind where
  | set
  | seq
  | nested
  deriving DecidableEq, Repr, Inhabited

/-- Coordinate frame of a parameter or density evaluation. -/
inductive Frame where
  | constrained
  | unconstrained
  deriving DecidableEq, Repr, Inhabited

/-- Verification evidence tier attached to a rewrite or property. -/
inductive Evidence where
  | proved
  | tested
  | assumed
  deriving DecidableEq, Repr, Inhabited

/-! ## Density specifications -/

/-- A measurable real-valued log-density factor on `X`. -/
structure LogFactor (X : Type*) [MeasurableSpace X] where
  /-- Log-density function `x ↦ log f(x)`. -/
  fn : X → ℝ
  /-- Measurability of `fn`. -/
  measurable : Measurable fn

namespace LogFactor

/-- Constant log-density factor `fun _ => c`. -/
def const {X : Type*} [MeasurableSpace X] (c : ℝ) : LogFactor X where
  fn := fun _ => c
  measurable := measurable_const

end LogFactor

/-- A density specification consisting of a base reference measure and a list of measurable
additive log-density factors. -/
structure DensitySpec (X : Type*) [MeasurableSpace X] where
  /-- Base (reference) measure. -/
  base : Measure X
  /-- Additive list of measurable log-density factors. -/
  factors : List (LogFactor X)

namespace DensitySpec

variable {X : Type*} [MeasurableSpace X]

/-- Sum of all factor log-densities at `x`. -/
def totalLogDensity (spec : DensitySpec X) (x : X) : ℝ :=
  (spec.factors.map (fun f => f.fn x)).sum

/-- `totalLogDensity` is measurable. -/
lemma measurable_totalLogDensity (spec : DensitySpec X) : Measurable spec.totalLogDensity := by
  unfold totalLogDensity
  induction spec.factors with
  | nil => exact measurable_const
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact f.measurable.add ih

/-- Radon–Nikodym density `x ↦ exp(totalLogDensity x)` valued in `ℝ≥0∞`. -/
def density (spec : DensitySpec X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (spec.totalLogDensity x))

/-- `density` is measurable. -/
lemma measurable_density (spec : DensitySpec X) : Measurable spec.density :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp spec.measurable_totalLogDensity)

/-- Denotational semantics of a `DensitySpec`: `base` tilted by `exp(totalLogDensity)`. -/
def denote (spec : DensitySpec X) : Measure X :=
  spec.base.withDensity (fun x => ENNReal.ofReal (Real.exp (spec.totalLogDensity x)))

/-- An empty factor list denotes the base measure unchanged. -/
theorem denote_nil (base : Measure X) :
    (⟨base, []⟩ : DensitySpec X).denote = base := by
  unfold denote totalLogDensity
  simp

/-- Concatenating factor lists corresponds to sequential `withDensity` composition
(multiplicative density factoring via `Real.exp_add`). -/
theorem denote_append (base : Measure X) (fs gs : List (LogFactor X)) :
    (⟨base, fs ++ gs⟩ : DensitySpec X).denote =
      (⟨(⟨base, fs⟩ : DensitySpec X).denote, gs⟩ : DensitySpec X).denote := by
  have heq :
      (fun x => ENNReal.ofReal (Real.exp ((⟨base, fs ++ gs⟩ : DensitySpec X).totalLogDensity x))) =
        (⟨base, fs⟩ : DensitySpec X).density * (⟨base, gs⟩ : DensitySpec X).density := by
    funext x
    simp only [Pi.mul_apply, density, totalLogDensity, List.map_append, List.sum_append,
      Real.exp_add]
    exact ENNReal.ofReal_mul (Real.exp_nonneg _)
  unfold denote
  change base.withDensity
      (fun x => ENNReal.ofReal (Real.exp ((⟨base, fs ++ gs⟩ : DensitySpec X).totalLogDensity x))) =
    (base.withDensity (⟨base, fs⟩ : DensitySpec X).density).withDensity
      (⟨base, gs⟩ : DensitySpec X).density
  rw [heq, withDensity_mul base (⟨base, fs⟩ : DensitySpec X).measurable_density
    (⟨base, gs⟩ : DensitySpec X).measurable_density]

/-- Permuting the factor list preserves the denoted measure. -/
theorem denote_perm {base : Measure X} {fs gs : List (LogFactor X)} (h : fs.Perm gs) :
    (⟨base, fs⟩ : DensitySpec X).denote = (⟨base, gs⟩ : DensitySpec X).denote := by
  unfold denote totalLogDensity
  congr 1
  funext x
  rw [(h.map (fun f => f.fn x)).sum_eq]

/-- Prepending a constant log-factor `c` scales the denoted measure by `exp(c)`. -/
theorem denote_const_factor (base : Measure X) (fs : List (LogFactor X)) (c : ℝ) :
    (⟨base, LogFactor.const c :: fs⟩ : DensitySpec X).denote =
      ENNReal.ofReal (Real.exp c) • (⟨base, fs⟩ : DensitySpec X).denote := by
  ext s hs
  unfold denote
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp ((⟨base, fs⟩ : DensitySpec X).totalLogDensity x))) :=
    (⟨base, fs⟩ : DensitySpec X).measurable_density
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul _ hmeas]
  refine lintegral_congr fun x => ?_
  simp only [totalLogDensity, LogFactor.const, List.map_cons, List.sum_cons, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_nonneg _)

/-- Permuting the factors of a `DensitySpec` induces a `SoundRewrite` (via `Kernel.id`). -/
def soundRewrite_perm {base : Measure X} {fs gs : List (LogFactor X)} (h : fs.Perm gs) :
    SoundRewrite X X (⟨base, fs⟩ : DensitySpec X).denote where
  ν := (⟨base, gs⟩ : DensitySpec X).denote
  K := Kernel.id
  markov := inferInstance
  sound := by
    rw [← denote_perm h]
    exact (SoundRewrite.refl (⟨base, fs⟩ : DensitySpec X).denote).sound

end DensitySpec

/-! ## Canonical 1D quadratic log-density -/

/-- A 1D quadratic log-density form `-(1 / 2) * P * x^2 + b * x + c`. -/
structure LogQuad where
  /-- Precision parameter `P = 1 / σ^2`. -/
  P : ℝ
  /-- Linear natural parameter `b = μ / σ^2`. -/
  b : ℝ
  /-- Constant offset (including log-normalizer terms). -/
  c : ℝ

/-- Evaluate a `LogQuad` at `x`. -/
def LogQuad.eval (q : LogQuad) (x : ℝ) : ℝ :=
  -(1 / 2) * q.P * x ^ 2 + q.b * x + q.c

/-- For `σ > 0`, the 1D Gaussian log-density in location-scale form equals its canonical
`LogQuad` natural form. -/
theorem normal_logQuad_eq (μ σ x : ℝ) (hσ : 0 < σ) :
    -((x - μ) ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi) =
      (LogQuad.mk (1 / σ ^ 2) (μ / σ ^ 2)
        (-(μ ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi))).eval x := by
  unfold LogQuad.eval
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end NumenomicsPPL

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cascade vNext Phase 3 — Stan-MIR categorical/ordinal/hmetad lifting, stable
# log-CDF primitives, and the exact cell-aggregation hoist (Frozen Spec)

Six frozen `Prop` targets for the `numenomics-ir` cell-aggregation pass
(`planner/cell_agg.rs`) and its stable primitives
(`special::normal_lcdf/normal_lccdf/log_diff_exp`, `graph/expr.rs`):

* **C1 (`cell_aggregation_identity`)**: trials in one cell share a single
  linear predictor, so `∑_{i in cell} log p = n_cell * log p`, and summing over
  cells gives the exact multinomial form `∑_c n_c * log p_c`.
* **C2 (`cell_aggregation_gradient`)**: the aggregated gradient is the cell
  multiplicity times the member gradient (`∇(n·l) = n·∇l`).
* **C3 (`log_diff_exp_identity`)**: for `b < a`,
  `log (e^a - e^b) = a + log (1 - e^{b-a})` (the `ordered_probit`/`hmetad`
  cell-probability identity).
* **C4 (`log_diff_exp_monotone`)**: `log_diff_exp` is monotone in `a`, and
  `log_diff_exp a b ≤ a` on `b < a`.
* **C5 (`normal_cdf_symmetry`)**: `1 - Φ(x) = Φ(-x)` for the standard normal CDF.
* **C6 (`normal_lccdf_symmetry`)**: `ln (1 - Φ(x)) = ln Φ(-x)` whenever
  `Φ(-x) > 0` (the stable `normal_lccdf` tail identity).
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CascadeVNext.Phase3CellAggregationSpec

/-- Standard normal density. -/
def normalPdf (t : ℝ) : ℝ := gaussianPDFReal 0 1 t

/-- Standard normal CDF `Φ(x) = ∫_{(-∞, x]} φ`. -/
def normalCdf (x : ℝ) : ℝ := ∫ t in Set.Iic x, normalPdf t

/-- Categorical log-probability at category `k` under logits `η`. -/
def catLogProb {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : ℝ :=
  η k - Real.log (∑ j, Real.exp (η j))

/-- Stable log-difference-of-exponentials `ln(e^a - e^b)`. -/
def logDiffExp (a b : ℝ) : ℝ := Real.log (Real.exp a - Real.exp b)

/-- `ln Φ(x)`. -/
def normalLcdf (x : ℝ) : ℝ := Real.log (normalCdf x)

/-- `ln (1 - Φ(x))`. -/
def normalLccdf (x : ℝ) : ℝ := Real.log (1 - normalCdf x)

/-! ## C1. Exact cell-aggregation identity -/

def cell_aggregation_identity : Prop :=
  ∀ {K : ℕ} (η : Fin K → ℝ) (counts : Fin K → ℕ),
    (∑ c, ∑ _ : Fin (counts c), catLogProb η c)
      = ∑ c, (counts c : ℝ) * catLogProb η c

/-! ## C2. Exact gradient scaling under aggregation -/

def cell_aggregation_gradient : Prop :=
  ∀ (f : ℝ → ℝ) (x d : ℝ) (n : ℕ),
    HasDerivAt f d x → HasDerivAt (fun y => (n : ℝ) * f y) ((n : ℝ) * d) x

/-! ## C3. `log_diff_exp` algebraic identity -/

def log_diff_exp_identity : Prop :=
  ∀ a b : ℝ, b < a → logDiffExp a b = a + Real.log (1 - Real.exp (b - a))

/-! ## C4. `log_diff_exp` monotonicity and bound -/

def log_diff_exp_monotone : Prop :=
  ∀ {a₁ a₂ b : ℝ}, b < a₁ → a₁ ≤ a₂ →
    logDiffExp a₁ b ≤ logDiffExp a₂ b ∧ logDiffExp a₁ b ≤ a₁

/-! ## C5. Normal CDF symmetry `1 - Φ(x) = Φ(-x)` -/

def normal_cdf_symmetry : Prop :=
  ∀ x : ℝ, 1 - normalCdf x = normalCdf (-x)

/-! ## C6. `normal_lccdf` symmetry -/

def normal_lccdf_symmetry : Prop :=
  ∀ x : ℝ, 0 < normalCdf (-x) → normalLccdf x = normalLcdf (-x)

end CascadeVNext.Phase3CellAggregationSpec

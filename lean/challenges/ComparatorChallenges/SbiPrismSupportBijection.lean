module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
Statement-only comparator challenge for `Sbi.Prism.SupportBijection`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

@[expose] public section
noncomputable section
namespace Prism.Support
open Real Set MeasureTheory
open scoped ContDiff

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
  sorry

theorem Chart.bijective (H : Chart S g inv jac) : BijOn g univ S := by
  sorry

theorem Chart.inverse_derivative (H : Chart S g inv jac) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivAt inv (jac (inv θ))⁻¹ θ := by
  sorry

def density (inv q : ℝ → ℝ) (θ : ℝ) := q (inv θ) * |deriv inv θ|

theorem Chart.normalized (H : Chart S g inv jac) {q : ℝ → ℝ}
    (hn : ∀ u, 0 ≤ q u) (hq : ∫ u, q u = 1) :
    (∀ θ ∈ S, 0 ≤ density inv q θ) ∧ (∫ θ in S, density inv q θ) = 1 := by
  sorry

def sigmoid (u : ℝ) := 1 / (1 + exp (-u))
def logisticBox (a b u : ℝ) := a + (b - a) / (1 + exp (-u))
def logitBox (a b θ : ℝ) := log ((θ - a) / (b - θ))
def boxJac (a b u : ℝ) := (b - a) * sigmoid u * (1 - sigmoid u)

variable {a b : ℝ}

theorem box_interior (hab : a < b) (u : ℝ) : logisticBox a b u ∈ Ioo a b := by
  sorry

theorem box_right {θ : ℝ} (hθ : θ ∈ Ioo a b) : logisticBox a b (logitBox a b θ) = θ := by
  sorry

theorem box_derivative (a b u : ℝ) :
    HasDerivAt (logisticBox a b) (boxJac a b u) u := by
  sorry

theorem sigmoid_complement (u : ℝ) : 1 - sigmoid u = 1 / (1 + exp u) := by
  sorry

theorem box_positive (hab : a < b) (u : ℝ) : 0 < boxJac a b u := by
  sorry

theorem box_chart (hab : a < b) :
    Chart (Ioo a b) (logisticBox a b) (logitBox a b) (boxJac a b) := by
  sorry

theorem box_logJac (hab : a < b) (u : ℝ) :
    log (deriv (logisticBox a b) u) =
      log (b - a) - log (1 + exp (-u)) - log (1 + exp u) := by
  sorry

theorem stable_softplus (x : ℝ) :
    log (1 + exp x) = max x 0 + log (1 + exp (-|x|)) := by
  sorry

def expShift (a u : ℝ) := a + exp u
def logShift (a θ : ℝ) := log (θ - a)

theorem shift_chart (a : ℝ) : Chart (Ioi a) (expShift a) (logShift a) exp := by
  sorry

theorem shift_logJac (a u : ℝ) : log (deriv (expShift a) u) = u := by
  sorry

def upperShift (b u : ℝ) := b - exp (-u)
def upperInv (b θ : ℝ) := -log (b - θ)

theorem upper_chart (b : ℝ) : Chart (Iio b) (upperShift b) (upperInv b) (fun u => exp (-u)) := by
  sorry

theorem upper_logJac (b u : ℝ) : log (deriv (upperShift b) u) = -u := by
  sorry

theorem clamp_counterexample (a : ℝ) :
    ¬ Function.Injective (fun u => expShift a (min (max u (-300)) 300)) := by
  sorry

def affineChart (μ σ u : ℝ) := μ + σ * u
def affineInv (μ σ θ : ℝ) := (θ - μ) / σ

theorem affine_chart (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Chart univ (affineChart μ σ) (affineInv μ σ) (fun _ => σ) := by
  sorry

theorem affine_logJac (μ u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    log (deriv (affineChart μ σ) u) = log σ := by
  sorry

theorem unnormalized_truncation_bias {q : ℝ → ℝ} {Z : ℝ}
    (hm : ∫ θ in S, q θ = Z) (hz : Z ∈ Ioo (0 : ℝ) 1) {θ p : ℝ}
    (hq : 0 < q θ) (hp : 0 < p) :
    (∫ x in S, q x) < 1 ∧ Z ≠ 1 ∧ (∫ x in S, q x / Z) = 1 ∧
    p / (q θ / Z) = Z * (p / q θ) ∧ p / (q θ / Z) < p / q θ := by
  sorry

theorem raw_evidence {q p : ℝ → ℝ} {Z : ℝ} (hs : MeasurableSet S)
    (hq : ∀ x ∈ S, 0 < q x) (hm : ∫ x in S, q x = Z) (hz : Z ∈ Ioo (0 : ℝ) 1)
    (hp : 0 < ∫ x in S, p x) :
    (∫ x in S, q x / Z * (p x / q x)) = (∫ x in S, p x) / Z ∧
    (∫ x in S, p x) < (∫ x in S, q x / Z * (p x / q x)) ∧
    (∫ x in S, q x / Z) = 1 := by
  sorry

theorem common_factor_cancels {n : ℕ} (w f : Fin n → ℝ) {Z : ℝ} (hz : 0 < Z) :
    (∑ i, Z * w i * f i) / (∑ i, Z * w i) = (∑ i, w i * f i) / (∑ i, w i) := by
  sorry

theorem unequal_factor_counterexample :
    (1 : ℝ) / (1 + 1) ≠ (1/2 : ℝ) / (1/2 + 1/4) := by
  sorry

def gaussian (x : ℝ) := exp (-1 * x ^ 2) / √π

theorem gaussian_witness : (∀ x, 0 < gaussian x) ∧ (∫ x, gaussian x) = 1 ∧
    (∫ x in Ioi (0 : ℝ), gaussian x) = 1/2 := by
  sorry

theorem chart_witness :
    Chart (Ioo 0 1) (logisticBox 0 1) (logitBox 0 1) (boxJac 0 1) ∧
    Chart (Ioi 0) (expShift 0) (logShift 0) exp ∧
    Chart (Iio 1) (upperShift 1) (upperInv 1) (fun u => exp (-u)) ∧
    Chart univ (affineChart 1 2) (affineInv 1 2) (fun _ => 2) ∧
    (∫ θ in Ioo (0 : ℝ) 1, density (logitBox 0 1) gaussian θ) = 1 := by
  sorry

end Prism.Support

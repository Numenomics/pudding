import Cascade.Specs.Milestone2Spec
import Cascade.Specs.Milestone3Spec

/-!
Statement-only comparator challenge for `Cascade.Kernels.SplitHarmonicWindow`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because `Cascade.Specs.*` are not yet Lean `module` files.
-/

noncomputable section
open Real Matrix
open scoped BigOperators
namespace Cascade.SplitHarmonicWindow
open Cascade

def harmonicStep (ω h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (ω * h) * qp.1 + (Real.sin (ω * h) / ω) * qp.2,
    -ω * Real.sin (ω * h) * qp.1 + Real.cos (ω * h) * qp.2)

def harmonicEnergy (ω : ℝ) (qp : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * qp.2 ^ 2 + (1 / 2 : ℝ) * ω ^ 2 * qp.1 ^ 2

def momFlip1D (qp : ℝ × ℝ) : ℝ × ℝ := (qp.1, -qp.2)

theorem harmonicStep_energy_invariant {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    harmonicEnergy ω (harmonicStep ω h qp) = harmonicEnergy ω qp := by
  sorry

theorem harmonicStep_zero (ω : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω 0 qp = qp := by
  sorry

theorem harmonicStep_add {ω : ℝ} (hω : ω ≠ 0) (h₁ h₂ : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω h₂ (harmonicStep ω h₁ qp) = harmonicStep ω (h₁ + h₂) qp := by
  sorry

theorem harmonicStep_inv {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    harmonicStep ω (-h) (harmonicStep ω h qp) = qp := by
  sorry

theorem harmonicStep_momFlip_conj (ω h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (harmonicStep ω h (momFlip1D qp)) = harmonicStep ω (-h) qp := by
  sorry

theorem harmonicStep_time_reversible {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (harmonicStep ω h (momFlip1D (harmonicStep ω h qp))) = qp := by
  sorry

def harmonicMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (ω * h), Real.sin (ω * h) / ω;
    -ω * Real.sin (ω * h), Real.cos (ω * h)]

theorem harmonicMat_det {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) :
    (harmonicMat ω h).det = 1 := by
  sorry

def harmonicStepLin (ω h : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Real.cos (ω * h) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((Real.sin (ω * h) / ω) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (((-ω * Real.sin (ω * h)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Real.cos (ω * h) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem harmonicStep_eq_lin (ω h : ℝ) : harmonicStep ω h = harmonicStepLin ω h := by
  sorry

theorem harmonicStep_hasFDerivAt (ω h : ℝ) (qp : ℝ × ℝ) :
    HasFDerivAt (harmonicStep ω h) (harmonicStepLin ω h) qp := by
  sorry

theorem harmonicStepLin_det {ω : ℝ} (hω : ω ≠ 0) (h : ℝ) :
    (harmonicStepLin ω h).det = 1 := by
  sorry

def resKick1D (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (qp.1, qp.2 + h * g qp.1)

def splitHarmonicStep (g : ℝ → ℝ) (ω h : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  resKick1D g (h / 2) (harmonicStep ω h (resKick1D g (h / 2) qp))

theorem resKick1D_momFlip_conj (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (resKick1D g h (momFlip1D qp)) = resKick1D g (-h) qp := by
  sorry

theorem resKick1D_inv (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    resKick1D g (-h) (resKick1D g h qp) = qp := by
  sorry

theorem resKick1D_reversible (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (resKick1D g h (momFlip1D (resKick1D g h qp))) = qp := by
  sorry

theorem splitHarmonicStep_momFlip_conj (g : ℝ → ℝ) (ω h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (splitHarmonicStep g ω h (momFlip1D qp)) = splitHarmonicStep g ω (-h) qp := by
  sorry

theorem splitHarmonicStep_inv {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    splitHarmonicStep g ω (-h) (splitHarmonicStep g ω h qp) = qp := by
  sorry

theorem splitHarmonicStep_reversible {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ) (qp : ℝ × ℝ) :
    momFlip1D (splitHarmonicStep g ω h (momFlip1D (splitHarmonicStep g ω h qp))) = qp := by
  sorry

theorem splitHarmonicStep_iterate_reversible {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) (h : ℝ)
    (n : ℕ) (qp : ℝ × ℝ) :
    momFlip1D ((splitHarmonicStep g ω h)^[n] (momFlip1D ((splitHarmonicStep g ω h)^[n] qp))) =
      qp := by
  sorry

def harmonicStepVec {d : ℕ} (ω : Vec d) (h : ℝ) (qp : Vec d × Vec d) : Vec d × Vec d :=
  (fun i => (harmonicStep (ω i) h (qp.1 i, qp.2 i)).1,
    fun i => (harmonicStep (ω i) h (qp.1 i, qp.2 i)).2)

def harmonicEnergyVec {d : ℕ} (ω : Vec d) (qp : Vec d × Vec d) : ℝ :=
  ∑ i : Fin d, harmonicEnergy (ω i) (qp.1 i, qp.2 i)

def splitHarmonicStepVec {d : ℕ} (g : Vec d → Vec d) (ω : Vec d) (h : ℝ)
    (qp : Vec d × Vec d) : Vec d × Vec d :=
  kickMap g (fun _ => 1) (h / 2)
    (harmonicStepVec ω h (kickMap g (fun _ => 1) (h / 2) qp))

theorem harmonicStepVec_energy_invariant {d : ℕ} (ω : Vec d) (hω : ∀ i, ω i ≠ 0)
    (h : ℝ) (qp : Vec d × Vec d) :
    harmonicEnergyVec ω (harmonicStepVec ω h qp) = harmonicEnergyVec ω qp := by
  sorry

theorem splitHarmonicStepVec_reversible {d : ℕ} (g : Vec d → Vec d) (ω : Vec d)
    (hω : ∀ i, ω i ≠ 0) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (splitHarmonicStepVec g ω h (momFlip (splitHarmonicStepVec g ω h qp))) = qp := by
  sorry

def antitheticKernel {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (i j : Fin L) : ℝ :=
  w j * (1 - η * ∑ m : Fin k, u i m * u j m)

theorem inner_abs_le_one {L k : ℕ} (u : Fin L → Fin k → ℝ)
    (hu_norm : ∀ i, ∑ m : Fin k, (u i m) ^ 2 ≤ 1) (i j : Fin L) :
    |∑ m : Fin k, u i m * u j m| ≤ 1 := by
  sorry

theorem antitheticKernel_nonneg {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hu_norm : ∀ i, ∑ m : Fin k, (u i m) ^ 2 ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (i j : Fin L) :
    0 ≤ antitheticKernel w u η i j := by
  sorry

theorem antitheticKernel_row_sum {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ) (η : ℝ)
    (hw_sum : ∑ j : Fin L, w j = 1) (hu_zero : ∀ m : Fin k, ∑ j : Fin L, w j * u j m = 0)
    (i : Fin L) :
    ∑ j : Fin L, antitheticKernel w u η i j = 1 := by
  sorry

theorem antitheticKernel_detailed_balance {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (i j : Fin L) :
    w i * antitheticKernel w u η i j = w j * antitheticKernel w u η j i := by
  sorry

theorem antitheticKernel_quadForm_eq {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (f : Fin L → ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, w i * f i * antitheticKernel w u η i j * f j =
      (∑ i : Fin L, w i * f i) ^ 2 -
        η * ∑ m : Fin k, (∑ i : Fin L, w i * f i * u i m) ^ 2 := by
  sorry

theorem antitheticKernel_variance_dominance {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (hη0 : 0 ≤ η) (f : Fin L → ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, w i * f i * antitheticKernel w u η i j * f j ≤
      (∑ i : Fin L, w i * f i) ^ 2 := by
  sorry

theorem antitheticKernel_lag1_cov_nonpos {L k : ℕ} (w : Fin L → ℝ) (u : Fin L → Fin k → ℝ)
    (η : ℝ) (hw_sum : ∑ i : Fin L, w i = 1) (hη0 : 0 ≤ η) (f : Fin L → ℝ) :
    let μf := ∑ i : Fin L, w i * f i
    ∑ i : Fin L, ∑ j : Fin L, w i * (f i - μf) * antitheticKernel w u η i j * (f j - μf) ≤ 0 := by
  sorry

def fixedOriginWindow2 {α : Type*} [DecidableEq α] (Phi : α → α) (H : α → ℝ) (z y : α) : ℝ :=
  let w0 := Real.exp (-H z)
  let w1 := Real.exp (-H (Phi z))
  let Z := w0 + w1
  (if y = z then w0 / Z else 0) + (if y = Phi z then w1 / Z else 0)

theorem fixedOriginWindow2_violates_detailed_balance {α : Type*} [DecidableEq α]
    (Phi : α → α) (H : α → ℝ) (z₀ : α)
    (hH : H (Phi z₀) ≠ H z₀) (hPhi : Phi (Phi z₀) ≠ z₀) :
    Real.exp (-H z₀) * fixedOriginWindow2 Phi H z₀ (Phi z₀) ≠
      Real.exp (-H (Phi z₀)) * fixedOriginWindow2 Phi H (Phi z₀) z₀ := by
  sorry

theorem fixedOriginWindow2_concrete_counterexample :
    ∃ (Phi : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ),
      Function.Bijective Phi ∧
      H (Phi z₀) ≠ H z₀ ∧
      Phi (Phi z₀) ≠ z₀ ∧
      Real.exp (-H z₀) * fixedOriginWindow2 Phi H z₀ (Phi z₀) ≠
        Real.exp (-H (Phi z₀)) * fixedOriginWindow2 Phi H (Phi z₀) z₀ := by
  sorry

def randomOriginWindow2 {α : Type*} [DecidableEq α]
    (Phi PhiInv : α → α) (H : α → ℝ) (z y : α) : ℝ :=
  (1 / 2 : ℝ) * fixedOriginWindow2 Phi H z y +
    (1 / 2 : ℝ) * fixedOriginWindow2 PhiInv H z y

theorem randomOriginWindow2_detailed_balance {α : Type*} [DecidableEq α]
    (Phi PhiInv : α → α) (hLeft : ∀ z, PhiInv (Phi z) = z) (hRight : ∀ z, Phi (PhiInv z) = z)
    (H : α → ℝ) (z y : α) :
    Real.exp (-H z) * randomOriginWindow2 Phi PhiInv H z y =
      Real.exp (-H y) * randomOriginWindow2 Phi PhiInv H y z := by
  sorry
end Cascade.SplitHarmonicWindow

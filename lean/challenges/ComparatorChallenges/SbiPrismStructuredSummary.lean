module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Statement-only comparator challenge for `Sbi.Prism.StructuredSummary`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

@[expose] public section
noncomputable section
namespace Prism.Summary

variable {N d : ℕ} {α : Type*}

def mean (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

def variance (ε : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, (x i - mean x) ^ 2) / N + ε

def countFeatures (n : ℕ) : ℝ × ℝ := (Real.log n, (Real.sqrt n)⁻¹)

theorem countFeatures_pos [NeZero N] : 0 < (countFeatures N).2 := by
  sorry

def pool (φ : α → Fin d → ℝ) (ε : ℝ) (x : Fin N → α) :=
  (countFeatures N, fun j : Fin d =>
    let z := fun i => φ (x i) j
    (mean z, variance ε z))

theorem mean_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    mean (x ∘ σ) = mean x := by
  sorry

theorem variance_perm (ε : ℝ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    variance ε (x ∘ σ) = variance ε x := by
  sorry

theorem std_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Real.sqrt (variance 0 (x ∘ σ)) = Real.sqrt (variance 0 x) := by
  sorry

def covariance (x y : Fin N → ℝ) : ℝ :=
  (∑ i, (x i - mean x) * (y i - mean y)) / N

theorem covariance_perm (x y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    covariance (x ∘ σ) (y ∘ σ) = covariance x y := by
  sorry

theorem variance_pos {ε : ℝ} (hε : 0 < ε) (x : Fin N → ℝ) :
    0 < variance ε x := by
  sorry

theorem pool_perm (φ : α → Fin d → ℝ) (ε : ℝ) (x : Fin N → α)
    (σ : Equiv.Perm (Fin N)) : pool φ ε (x ∘ σ) = pool φ ε x := by
  sorry

def pair (s : ℝ) (i : Fin 2) : ℝ := if i = 0 then -s else s

theorem scale_separation (ε : ℝ) :
    mean (pair 1) = 0 ∧ mean (pair 2) = 0 ∧
    variance ε (pair 1) < variance ε (pair 2) := by
  sorry

theorem two_moment_collision (ε : ℝ) :
    ∃ x y : Fin 3 → ℝ, mean x = mean y ∧ variance ε x = variance ε y ∧
      ¬ ∃ σ : Equiv.Perm (Fin 3), x = y ∘ σ := by
  sorry

theorem pool_witness :
    0 < variance 1 (pair 1) ∧
    pool (fun t _ => t : ℝ → Fin 1 → ℝ) 1 (pair 1 ∘ Equiv.swap 0 1) =
      pool (fun t _ => t : ℝ → Fin 1 → ℝ) 1 (pair 1) := by
  sorry

def gatedMass (g : α → ℝ) (x : Fin N → α) : ℝ := ∑ i, g (x i)

theorem gatedMass_pos [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z) (x : Fin N → α) :
    0 < gatedMass g x := by
  sorry

def gateWeight (g : α → ℝ) (x : Fin N → α) (i : Fin N) : ℝ :=
  g (x i) / gatedMass g x

theorem gateWeight_pos [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z)
    (x : Fin N → α) (i : Fin N) : 0 < gateWeight g x i := by
  sorry

theorem gateWeight_sum [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z) (x : Fin N → α) :
    ∑ i, gateWeight g x i = 1 := by
  sorry

def gatedMean (g : α → ℝ) (φ : α → ℝ) (x : Fin N → α) : ℝ :=
  (∑ i, g (x i) * φ (x i)) / gatedMass g x

theorem gatedMass_perm (g : α → ℝ) (x : Fin N → α) (σ : Equiv.Perm (Fin N)) :
    gatedMass g (x ∘ σ) = gatedMass g x := by
  sorry

theorem gatedMean_perm (g : α → ℝ) (φ : α → ℝ) (x : Fin N → α)
    (σ : Equiv.Perm (Fin N)) : gatedMean g φ (x ∘ σ) = gatedMean g φ x := by
  sorry

theorem gated_choice_separation (ε : ℝ) :
    let setA : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 1) else (-1, 3)
    let setB : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 3) else (-1, 1)
    let g : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then 2 else 1
    mean (Prod.fst ∘ setA) = mean (Prod.fst ∘ setB) ∧
    mean (Prod.snd ∘ setA) = mean (Prod.snd ∘ setB) ∧
    variance ε (Prod.snd ∘ setA) = variance ε (Prod.snd ∘ setB) ∧
    gatedMean g Prod.snd setA < gatedMean g Prod.snd setB := by
  sorry

end Prism.Summary

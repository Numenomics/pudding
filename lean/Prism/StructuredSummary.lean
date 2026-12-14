module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # P3. Coordinatewise DeepSet++ summaries of a nonempty sample. -/

@[expose] public section
noncomputable section
namespace Prism.Summary

variable {N d : ℕ} {α : Type*}

def mean (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

def variance (ε : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, (x i - mean x) ^ 2) / N + ε

def countFeatures (n : ℕ) : ℝ × ℝ := (Real.log n, (Real.sqrt n)⁻¹)

theorem countFeatures_pos [NeZero N] : 0 < (countFeatures N).2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact inv_pos.mpr (Real.sqrt_pos.mpr hn)

def pool (φ : α → Fin d → ℝ) (ε : ℝ) (x : Fin N → α) :=
  (countFeatures N, fun j : Fin d =>
    let z := fun i => φ (x i) j
    (mean z, variance ε z))

theorem mean_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    mean (x ∘ σ) = mean x := by
  simp only [mean, Function.comp_apply, Equiv.sum_comp σ]

theorem variance_perm (ε : ℝ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    variance ε (x ∘ σ) = variance ε x := by
  unfold variance
  simp only [mean_perm, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i - mean x) ^ 2)]

/-- The encoder reports the square root of the unregularized centered moment. -/
theorem std_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Real.sqrt (variance 0 (x ∘ σ)) = Real.sqrt (variance 0 x) := by rw [variance_perm]

def covariance (x y : Fin N → ℝ) : ℝ :=
  (∑ i, (x i - mean x) * (y i - mean y)) / N

theorem covariance_perm (x y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    covariance (x ∘ σ) (y ∘ σ) = covariance x y := by
  unfold covariance
  simp only [mean_perm, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i - mean x) * (y i - mean y))]

theorem variance_pos {ε : ℝ} (hε : 0 < ε) (x : Fin N → ℝ) :
    0 < variance ε x := by
  unfold variance
  positivity

theorem pool_perm (φ : α → Fin d → ℝ) (ε : ℝ) (x : Fin N → α)
    (σ : Equiv.Perm (Fin N)) : pool φ ε (x ∘ σ) = pool φ ε x := by
  refine Prod.ext rfl (funext fun j => ?_)
  let z := fun i => φ (x i) j
  exact Prod.ext (mean_perm z σ) (variance_perm ε z σ)

def pair (s : ℝ) (i : Fin 2) : ℝ := if i = 0 then -s else s

theorem scale_separation (ε : ℝ) :
    mean (pair 1) = 0 ∧ mean (pair 2) = 0 ∧
    variance ε (pair 1) < variance ε (pair 2) := by
  norm_num [variance, mean, pair, Fin.sum_univ_two]

/-- Even two moments cannot identify the multiset. The first sample contains zero. -/
theorem two_moment_collision (ε : ℝ) :
    ∃ x y : Fin 3 → ℝ, mean x = mean y ∧ variance ε x = variance ε y ∧
      ¬ ∃ σ : Equiv.Perm (Fin 3), x = y ∘ σ := by
  let x := fun i : Fin 3 => if i = 0 then (0 : ℝ) else if i = 1 then 7 else -7
  let y := fun i : Fin 3 => if i = 0 then (3 : ℝ) else if i = 1 then 5 else -8
  refine ⟨x, y, ?_, ?_, ?_⟩
  · norm_num [mean, x, y, Fin.sum_univ_succ]
  · norm_num [variance, mean, x, y, Fin.sum_univ_succ]
  · rintro ⟨σ, h⟩
    have hz := congrFun h 0
    simp only [Function.comp_apply, x, y, ite_true] at hz
    split_ifs at hz <;> norm_num at hz

theorem pool_witness :
    0 < variance 1 (pair 1) ∧
    pool (fun t _ => t : ℝ → Fin 1 → ℝ) 1 (pair 1 ∘ Equiv.swap 0 1) =
      pool (fun t _ => t : ℝ → Fin 1 → ℝ) 1 (pair 1) :=
  ⟨variance_pos one_pos _, pool_perm _ _ _ _⟩

/-- Total positive gate mass across an exchangeable sample. -/
def gatedMass (g : α → ℝ) (x : Fin N → α) : ℝ := ∑ i, g (x i)

theorem gatedMass_pos [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z) (x : Fin N → α) :
    0 < gatedMass g x :=
  Finset.sum_pos (fun i _ => hg (x i)) Finset.univ_nonempty

def gateWeight (g : α → ℝ) (x : Fin N → α) (i : Fin N) : ℝ :=
  g (x i) / gatedMass g x

theorem gateWeight_pos [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z)
    (x : Fin N → α) (i : Fin N) : 0 < gateWeight g x i :=
  div_pos (hg (x i)) (gatedMass_pos hg x)

theorem gateWeight_sum [NeZero N] {g : α → ℝ} (hg : ∀ z, 0 < g z) (x : Fin N → α) :
    ∑ i, gateWeight g x i = 1 := by
  unfold gateWeight
  rw [← Finset.sum_div]
  exact div_self (gatedMass_pos hg x).ne'

/-- Positive-gated conditional expectation summary for heterogeneous trial sets. -/
def gatedMean (g : α → ℝ) (φ : α → ℝ) (x : Fin N → α) : ℝ :=
  (∑ i, g (x i) * φ (x i)) / gatedMass g x

theorem gatedMass_perm (g : α → ℝ) (x : Fin N → α) (σ : Equiv.Perm (Fin N)) :
    gatedMass g (x ∘ σ) = gatedMass g x := by
  unfold gatedMass
  exact Equiv.sum_comp σ (fun i => g (x i))

theorem gatedMean_perm (g : α → ℝ) (φ : α → ℝ) (x : Fin N → α)
    (σ : Equiv.Perm (Fin N)) : gatedMean g φ (x ∘ σ) = gatedMean g φ x := by
  unfold gatedMean
  rw [gatedMass_perm]
  congr 1
  exact Equiv.sum_comp σ (fun i => g (x i) * φ (x i))

/-- Mirrored choice-conditioned reaction times share identical coordinate marginals
but are separated strictly by positive-gated subpopulation pooling. -/
theorem gated_choice_separation (ε : ℝ) :
    let setA : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 1) else (-1, 3)
    let setB : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 3) else (-1, 1)
    let g : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then 2 else 1
    mean (Prod.fst ∘ setA) = mean (Prod.fst ∘ setB) ∧
    mean (Prod.snd ∘ setA) = mean (Prod.snd ∘ setB) ∧
    variance ε (Prod.snd ∘ setA) = variance ε (Prod.snd ∘ setB) ∧
    gatedMean g Prod.snd setA < gatedMean g Prod.snd setB := by
  norm_num [mean, variance, gatedMean, gatedMass, Fin.sum_univ_two]

end Prism.Summary

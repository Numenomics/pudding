import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
Statement-only comparator challenge for `NumenomicsPPL.V010MixtureImhSuwaTodo`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Frozen Multi-Component Defensive Mixture IMH -/

def frozenMixtureDensity {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α) : ℝ :=
  ∑ m : Fin M, w m * qComp m x

def imhAccept {α : Type*} (π q : α → ℝ) (x y : α) : ℝ :=
  min 1 ((π y * q x) / (π x * q y))

theorem frozenMixtureDensity_nonneg {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x) :
    0 ≤ frozenMixtureDensity w qComp x := by
  sorry

theorem frozenMixtureDensity_pos {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x)
    (hpos : ∃ m : Fin M, 0 < w m ∧ 0 < qComp m x) :
    0 < frozenMixtureDensity w qComp x := by
  sorry

theorem frozenMixtureDensity_defensive_lower {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (π : α → ℝ) (δ : ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x)
    (m₀ : Fin M) (hdef : δ * π x ≤ w m₀ * qComp m₀ x) :
    δ * π x ≤ frozenMixtureDensity w qComp x := by
  sorry

theorem imhAccept_nonneg {α : Type*} (π q : α → ℝ) (x y : α)
    (hπx : 0 ≤ π x) (hπy : 0 ≤ π y) (hqx : 0 ≤ q x) (hqy : 0 ≤ q y) :
    0 ≤ imhAccept π q x y := by
  sorry

theorem imhAccept_le_one {α : Type*} (π q : α → ℝ) (x y : α) :
    imhAccept π q x y ≤ 1 := by
  sorry

theorem frozenMixture_imh_detailed_balance {α : Type*} {M : ℕ}
    (π : α → ℝ) (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x y : α)
    (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hw : ∀ m, 0 ≤ w m) (hqx : ∀ m, 0 ≤ qComp m x) (hqy : ∀ m, 0 ≤ qComp m y) :
    let q := frozenMixtureDensity w qComp
    π x * q y * imhAccept π q x y = π y * q x * imhAccept π q y x := by
  sorry

theorem componentDensity_imh_breaks_detailed_balance :
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let qComp : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]]
     let q := frozenMixtureDensity w qComp
     π 0 * q 1 * imhAccept π (qComp 0) 0 1 ≠ π 1 * q 0 * imhAccept π (qComp 0) 1 0) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let π : Fin 2 → ℝ := ![3 / 5, 2 / 5]
     let qComp : Fin 2 → Fin 2 → ℝ := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
     let q := frozenMixtureDensity w qComp
     let buggyFlow (x y : Fin 2) : ℝ :=
       π x * ∑ m : Fin 2, w m * qComp m y * min 1 ((π y * q x) / (π x * qComp m y))
     buggyFlow 0 1 ≠ buggyFlow 1 0) := by
  sorry

theorem frozenMixture_imh_accept_floor {α : Type*}
    (π q : α → ℝ) (δ : ℝ) (x y : α)
    (hπx : 0 < π x) (hπy : 0 ≤ π y) (hqy : 0 < q y)
    (hdom : δ * π x ≤ q x) :
    min 1 (δ * (π y / q y)) ≤ imhAccept π q x y := by
  sorry

theorem frozenMixture_imh_transition_density_minorization {α : Type*}
    (π q : α → ℝ) (δ : ℝ) (x y : α)
    (hπx : 0 < π x) (hπy : 0 ≤ π y) (hqy : 0 < q y)
    (hdomx : δ * π x ≤ q x) (hdomy : δ * π y ≤ q y) :
    δ * π y ≤ q y * imhAccept π q x y := by
  sorry

def imhStepMass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (π q : α → ℝ) (rej : α → ℝ≥0∞) (x : α) (A : Set α) : ℝ≥0∞ :=
  (∫⁻ y in A, ENNReal.ofReal (q y * imhAccept π q x y) ∂μ) + rej x * Measure.dirac x A

theorem frozenMixture_imh_doeblin_minorization {α : Type*} [MeasurableSpace α] {M : ℕ}
    (μ : Measure α) (π : α → ℝ) (w : Fin M → ℝ) (qComp : Fin M → α → ℝ)
    (rej : α → ℝ≥0∞) (δ : ℝ) (x : α) (A : Set α) (hA : MeasurableSet A)
    (hδ : 0 ≤ δ) (hπx : 0 < π x) (hπ : ∀ y, 0 ≤ π y)
    (hq_pos : ∀ y, 0 < frozenMixtureDensity w qComp y)
    (hdom : ∀ y, δ * π y ≤ frozenMixtureDensity w qComp y) :
    ENNReal.ofReal δ * (μ.withDensity (fun y => ENNReal.ofReal (π y))) A ≤
      imhStepMass μ π (frozenMixtureDensity w qComp) rej x A := by
  sorry

def stepDist {n : ℕ} (μ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, μ i * P i j

def iterDist {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, μ => μ
  | k + 1, μ => stepDist (iterDist P k μ) P

def l1Dist {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |μ i - ν i|

theorem doeblin_minorization_l1_contraction {n : ℕ}
    (P : Fin n → Fin n → ℝ) (π μ ν : Fin n → ℝ) (δ : ℝ)
    (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hπsum : ∑ j : Fin n, π j = 1)
    (hμsum : ∑ i : Fin n, μ i = 1)
    (hνsum : ∑ i : Fin n, ν i = 1)
    (hmin : ∀ i j, δ * π j ≤ P i j) :
    l1Dist (stepDist μ P) (stepDist ν P) ≤ (1 - δ) * l1Dist μ ν := by
  sorry

theorem doeblin_minorization_l1_geometric {n : ℕ}
    (P : Fin n → Fin n → ℝ) (π μ : Fin n → ℝ) (δ : ℝ)
    (hδ1 : δ ≤ 1)
    (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hπsum : ∑ j : Fin n, π j = 1)
    (hπstat : stepDist π P = π)
    (hμsum : ∑ i : Fin n, μ i = 1)
    (hmin : ∀ i j, δ * π j ≤ P i j) :
    ∀ k : ℕ, l1Dist (iterDist P k μ) π ≤ (1 - δ) ^ k * l1Dist μ π := by
  sorry

/-! ## Section 2: Exact Non-Reversible Suwa–Todo Geometric Allocation (`Fin n`) -/

def intervalOverlap (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  max 0 (min b₁ b₂ - max a₁ a₂)

def cumWeight {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin n, if m.1 < k then w m else 0

def suwaTargetLo {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then ∑ m : Fin n, w m else cumWeight w j.1

def suwaTargetHi {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then (∑ m : Fin n, w m) + w j else cumWeight w (j.1 + 1)

def suwaTodoFlow {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if h : 0 < n then
    intervalOverlap
      (cumWeight w i.1 + w ⟨0, h⟩)
      (cumWeight w (i.1 + 1) + w ⟨0, h⟩)
      (suwaTargetLo w j)
      (suwaTargetHi w j)
  else 0

def suwaTodoKernel {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  suwaTodoFlow w i j / w i

theorem suwaTodoFlow_nonneg {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    0 ≤ suwaTodoFlow w i j := by
  sorry

theorem suwaTodoKernel_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin n) :
    0 ≤ suwaTodoKernel w i j := by
  sorry

theorem suwaTodoFlow_row_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i : Fin n) :
    ∑ j : Fin n, suwaTodoFlow w i j = w i := by
  sorry

theorem suwaTodoKernel_row_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (i : Fin n) :
    ∑ j : Fin n, suwaTodoKernel w i j = 1 := by
  sorry

theorem suwaTodoFlow_col_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : Fin n) :
    ∑ i : Fin n, suwaTodoFlow w i j = w j := by
  sorry

theorem suwaTodoKernel_global_balance {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (j : Fin n) :
    ∑ i : Fin n, w i * suwaTodoKernel w i j = w j := by
  sorry

theorem suwaTodoFlow_diag {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩) (i : Fin n) :
    suwaTodoFlow w i i = max 0 (2 * w i - ∑ k : Fin n, w k) := by
  sorry

theorem suwaTodoKernel_rejection_free {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩)
    (hdom : ∀ i, 2 * w i ≤ ∑ k : Fin n, w k) (i : Fin n) :
    suwaTodoKernel w i i = 0 := by
  sorry

theorem suwaTodo_total_self_flow_optimal {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩)
    (P : Fin n → Fin n → ℝ)
    (hPnn : ∀ i j, 0 ≤ P i j) (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hbal : ∀ j, ∑ i : Fin n, w i * P i j = w j) :
    ∑ i : Fin n, suwaTodoFlow w i i ≤ ∑ i : Fin n, w i * P i i := by
  sorry

def mhOffDiag3 (w : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then
    1 - ∑ k : Fin 3, if k = i then 0 else (1 / 2 : ℝ) * min 1 (w k / w i)
  else
    (1 / 2 : ℝ) * min 1 (w j / w i)

theorem suwaTodo_three_state_nonreversible_witness :
    let w : Fin 3 → ℝ := ![5, 4, 3]
    (∀ j : Fin 3, ∑ i : Fin 3, w i * suwaTodoKernel w i j = w j) ∧
    (w 0 * suwaTodoKernel w 0 1 ≠ w 1 * suwaTodoKernel w 1 0) ∧
    (∀ i : Fin 3, suwaTodoKernel w i i = 0) ∧
    (∑ i : Fin 3, w i * suwaTodoKernel w i i < ∑ i : Fin 3, w i * mhOffDiag3 w i i) := by
  sorry

end NumenomicsPPL

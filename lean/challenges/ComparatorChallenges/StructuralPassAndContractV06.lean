import Cascade.Transforms.SchurCollapseV06
import Mathlib.Data.Fintype.BigOperators

/-!
Statement-only comparator challenge for `Cascade.Transforms.StructuralPassAndContractV06`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.StructuralPassAndContractV06

open Cascade.Transforms.SchurCollapseV06

/-! ## 1. Structural Hierarchical Non-Centering & Horseshoe Scale-Location Bijection -/

def nonCenterFwd {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (x.1, fun j => μ x.1 j + Real.exp (φ x.1 j) * x.2 j)

def nonCenterInv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (y.1, fun j => Real.exp (-(φ y.1 j)) * (y.2 j - μ y.1 j))

def nonCenterJacobian {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks 1 0 C (diagonal fun j => Real.exp (φu j))

theorem nonCenter_left_inv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterInv μ φ (nonCenterFwd μ φ x) = x := by
  sorry

theorem nonCenter_right_inv {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterFwd μ φ (nonCenterInv μ φ y) = y := by
  sorry

theorem nonCenter_bijective {m n : ℕ}
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ)) :
    Function.Bijective (nonCenterFwd μ φ) := by
  sorry

theorem nonCenterJacobian_det {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    (nonCenterJacobian C φu).det = ∏ j : Fin n, Real.exp (φu j) := by
  sorry

theorem nonCenterJacobian_det_pos {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    0 < (nonCenterJacobian C φu).det := by
  sorry

theorem nonCenterJacobian_logDet {m n : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ) :
    Real.log (nonCenterJacobian C φu).det = ∑ j : Fin n, φu j := by
  sorry

theorem nonCenter_pullback_logDensity {m n : ℕ}
    (logP : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin n) (Fin m) ℝ)
    (x y : (Fin m → ℝ) × (Fin n → ℝ)) :
    (logP (nonCenterFwd μ φ x) + Real.log |(nonCenterJacobian C (φ x.1)).det| =
      logP (nonCenterFwd μ φ x) + ∑ j : Fin n, φ x.1 j) ∧
    (logP (nonCenterFwd μ φ (nonCenterInv μ φ y)) + ∑ j : Fin n, φ (nonCenterInv μ φ y).1 j -
      ∑ j : Fin n, φ y.1 j = logP y) := by
  sorry

def horseshoeLogScale (logTau logC2 logLam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (min logC2 (2 * (logTau + logLam)) -
    Real.log (1 + Real.exp (-|logC2 - 2 * (logTau + logLam)|)))

theorem horseshoe_scale_eq_harmonic (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) =
      (Real.exp logC2 * Real.exp (2 * (logTau + logLam))) /
        (Real.exp logC2 + Real.exp (2 * (logTau + logLam))) := by
  sorry

theorem horseshoe_scale_pos (logTau logC2 logLam : ℝ) :
    0 < Real.exp (2 * horseshoeLogScale logTau logC2 logLam) := by
  sorry

theorem horseshoe_scale_lt_slab (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) < Real.exp logC2 := by
  sorry

theorem horseshoe_scale_lt_local (logTau logC2 logLam : ℝ) :
    Real.exp (2 * horseshoeLogScale logTau logC2 logLam) < Real.exp (2 * (logTau + logLam)) := by
  sorry

theorem horseshoe_prior_cancellation {n : ℕ}
    (φ v θ : Fin n → ℝ)
    (hθ : ∀ j, θ j = Real.exp (φ j) * v j) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, (θ j / Real.exp (φ j)) ^ 2 -
        ∑ j : Fin n, φ j + ∑ j : Fin n, φ j =
      -(1 / 2 : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
  sorry

theorem horseshoe_prior_cancellation_regularized {n : ℕ}
    (logTau logC2 : ℝ) (logLam v θ : Fin n → ℝ)
    (hθ : ∀ j, θ j = Real.exp (horseshoeLogScale logTau logC2 (logLam j)) * v j) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, (θ j / Real.exp (horseshoeLogScale logTau logC2 (logLam j))) ^ 2 -
        ∑ j : Fin n, horseshoeLogScale logTau logC2 (logLam j) +
        ∑ j : Fin n, horseshoeLogScale logTau logC2 (logLam j) =
      -(1 / 2 : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
  sorry

def peelThenNonCenter {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (x : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  nonCenterFwd μ φ (peel A b x.1, x.2)

def nonCenterThenUnpeel {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (y : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let x := nonCenterInv μ φ y
  (unpeel A b x.1, x.2)

theorem affinePeel_nonCenter_left_inv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det)
    (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    nonCenterThenUnpeel A b μ φ (peelThenNonCenter A b μ φ x) = x := by
  sorry

theorem affinePeel_nonCenter_right_inv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det)
    (y : (Fin m → ℝ) × (Fin n → ℝ)) :
    peelThenNonCenter A b μ φ (nonCenterThenUnpeel A b μ φ y) = y := by
  sorry

theorem affinePeel_nonCenter_bijective {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (μ φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : IsUnit A.det) :
    Function.Bijective (peelThenNonCenter A b μ φ) := by
  sorry

theorem affinePeel_nonCenter_logJacobian {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (φu : Fin n → ℝ)
    (hA : IsUnit A.det) :
    Real.log |(fromBlocks A 0 C (diagonal fun j => Real.exp (φu j))).det| =
      Real.log |A.det| + ∑ j : Fin n, φu j := by
  sorry

theorem affinePeel_nonCenter_logJacobian_cancel {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (φu : Fin n → ℝ) (hA : IsUnit A.det) :
    Real.log |A⁻¹.det| + Real.log |A.det| = 0 ∧
      (-Real.log |A.det| + ∑ j : Fin n, φu j) + Real.log |A.det| = ∑ j : Fin n, φu j := by
  sorry

/-! ## 2. Structural-Support Superset CPR Coloring & IR Admission Soundness -/

def IsSupportSuperset {d : ℕ}
    (S : Fin d → Fin d → Prop) (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, S i i) ∧ (∀ i j, H i j ≠ 0 → S i j)

def IsStructuralCprColoring {d K : ℕ}
    (S : Fin d → Fin d → Prop) (color : Fin d → Fin K) : Prop :=
  ∀ i j₁ j₂, j₁ ≠ j₂ → S i j₁ → S i j₂ → color j₁ ≠ color j₂

def maskedCprDecode {d K : ℕ}
    (S : Fin d → Fin d → Prop) [DecidableRel S]
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (i j : Fin d) : ℝ :=
  if S i j then (H *ᵥ colorVec color (color j)) i else 0

theorem isCprColoring_of_structural {d K : ℕ}
    (S : Fin d → Fin d → Prop) (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hS : IsSupportSuperset S H) (hcol : IsStructuralCprColoring S color) :
    IsCprColoring H color := by
  sorry

theorem masked_cpr_decode_eq_entry {d K : ℕ}
    (S : Fin d → Fin d → Prop) [DecidableRel S]
    (H : Matrix (Fin d) (Fin d) ℝ) (color : Fin d → Fin K)
    (hS : IsSupportSuperset S H) (hcol : IsStructuralCprColoring S color)
    (i j : Fin d) :
    maskedCprDecode S H color i j = H i j := by
  sorry

theorem global_quadratic_sum_sound {ι : Type*} {d : ℕ}
    (s : Finset ι) (c : ι → ℝ) (b : ι → Fin d → ℝ)
    (P : ι → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ∑ k ∈ s, quadPotential (c k) (b k) (P k) w =
      quadPotential (∑ k ∈ s, c k) (∑ k ∈ s, b k) (∑ k ∈ s, P k) w := by
  sorry

theorem global_quadratic_admission_sound {ι : Type*} {d : ℕ}
    (s : Finset ι) (c : ι → ℝ) (b : ι → Fin d → ℝ)
    (P : ι → Matrix (Fin d) (Fin d) ℝ)
    (hP_symm : ∀ k ∈ s, (P k)ᵀ = P k) :
    (∑ k ∈ s, P k)ᵀ = ∑ k ∈ s, P k ∧
      ∀ w : Fin d → ℝ,
        ∑ k ∈ s, quadPotential (c k) (b k) (P k) w =
          quadPotential (∑ k ∈ s, c k) (∑ k ∈ s, b k) (∑ k ∈ s, P k) w := by
  sorry

theorem quadPotential_linear_pullback {d r : ℕ}
    (c : ℝ) (b : Fin r → ℝ) (P : Matrix (Fin r) (Fin r) ℝ)
    (L : Matrix (Fin r) (Fin d) ℝ)
    (hP : Pᵀ = P) :
    (Lᵀ * P * L)ᵀ = Lᵀ * P * L ∧
      ∀ w : Fin d → ℝ,
        quadPotential c b P (L *ᵥ w) =
          quadPotential c (Lᵀ *ᵥ b) (Lᵀ * P * L) w := by
  sorry

/-! ## 3. `OutputContract` Separation & Digital-Shift RQMC Unbiasedness -/

def finTV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

def antitheticPairLaw {α : Type*} [DecidableEq α]
    (p : α → ℝ) (σ : α → α) (z : α × α) : ℝ :=
  if z.2 = σ z.1 then p z.1 else 0

def iidPairLaw {α : Type*} (p : α → ℝ) (z : α × α) : ℝ :=
  p z.1 * p z.2

theorem antitheticPairLaw_valid {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (σ : α → α)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1) :
    (∀ z, 0 ≤ antitheticPairLaw p σ z) ∧ ∑ z : α × α, antitheticPairLaw p σ z = 1 := by
  sorry

theorem iidPairLaw_valid {α : Type*} [Fintype α]
    (p : α → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1) :
    (∀ z, 0 ≤ iidPairLaw p z) ∧ ∑ z : α × α, iidPairLaw p z = 1 := by
  sorry

theorem antithetic_pair_sum_prob_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (σ : α → α) (val : α → ℝ) (μ : ℝ)
    (hp_sum : ∑ x : α, p x = 1)
    (hsym : ∀ x, val x + val (σ x) = 2 * μ) :
    ∑ z : α × α, (if val z.1 + val z.2 = 2 * μ then antitheticPairLaw p σ z else 0) = 1 := by
  sorry

theorem iid_pair_sum_prob_lt_one {α : Type*} [Fintype α]
    (p : α → ℝ) (val : α → ℝ) (μ : ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : α, p x = 1)
    (x₀ y₀ : α) (hx₀ : 0 < p x₀) (hy₀ : 0 < p y₀)
    (hne : val x₀ + val y₀ ≠ 2 * μ) :
    ∑ z : α × α, (if val z.1 + val z.2 = 2 * μ then iidPairLaw p z else 0) < 1 := by
  sorry

theorem finTV_event_lower_bound {β : Type*} [Fintype β]
    (P Q : β → ℝ) (E : β → Prop) [DecidablePred E]
    (hP_sum : ∑ z : β, P z = 1) (hQ_sum : ∑ z : β, Q z = 1) :
    |(∑ z : β, if E z then P z else 0) - (∑ z : β, if E z then Q z else 0)| ≤ finTV P Q := by
  sorry

theorem antithetic_vs_iid_separation_witness :
    let p : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
    let σ : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
    let val : Fin 2 → ℝ := fun i => if i = 0 then -1 else 1
    let P_anti := antitheticPairLaw p σ
    let P_iid := iidPairLaw p
    (∑ z : Fin 2 × Fin 2, if val z.1 + val z.2 = 0 then P_anti z else 0) = 1 ∧
    (∑ z : Fin 2 × Fin 2, if val z.1 + val z.2 = 0 then P_iid z else 0) = 1 / 2 ∧
    finTV P_anti P_iid = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ finTV P_anti P_iid ∧
    0 < finTV P_anti P_iid := by
  sorry

def bitVecEquivFin (k : ℕ) : BitVec k ≃ Fin (2 ^ k) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

instance instFintypeBitVec (k : ℕ) : Fintype (BitVec k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) (bitVecEquivFin k).symm

def digitalShift {k : ℕ} (s x : BitVec k) : BitVec k :=
  x ^^^ s

def rqmcEstimator {k N : ℕ} (f : BitVec k → ℝ) (pts : Fin N → BitVec k) (s : BitVec k) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, f (digitalShift s (pts i))

theorem digitalShift_involutive {k : ℕ} (s : BitVec k) :
    Function.Involutive (digitalShift s) := by
  sorry

theorem digitalShift_bijective {k : ℕ} (s : BitVec k) :
    Function.Bijective (digitalShift s) := by
  sorry

theorem digitalShift_uniform_marginal {k : ℕ}
    (x : BitVec k) (g : BitVec k → ℝ) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, g (digitalShift s x) =
      (1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, g y := by
  sorry

theorem digitalShift_marginal_prob {k : ℕ} (x y₀ : BitVec k) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, (if digitalShift s x = y₀ then (1 : ℝ) else 0) =
      1 / (2 ^ k : ℝ) := by
  sorry

theorem digitalShift_rqmc_unbiased {k N : ℕ} (hN : 0 < N)
    (f : BitVec k → ℝ) (pts : Fin N → BitVec k) :
    (1 / (2 ^ k : ℝ)) * ∑ s : BitVec k, rqmcEstimator f pts s =
      (1 / (2 ^ k : ℝ)) * ∑ y : BitVec k, f y := by
  sorry

end Cascade.Transforms.StructuralPassAndContractV06

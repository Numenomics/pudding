import Cascade.Kernels.SkippingWalnuts
import Cascade.Metrics.SpdLdlGram

/-!
Statement-only comparator challenge for `Cascade.Kernels.SkippingWalnutsGeneralMetric`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory Matrix Cascade.SkippingWalnuts Cascade.Metrics.SpdLdlGram
open scoped ENNReal BigOperators

namespace Cascade.SkippingWalnutsGeneralMetric

open Kernels.AdaptiveWalnutsV06 RandomizedWalnuts LabelledMH PartialWalnuts

/-! ## Section 1: General-Metric Symplectic Shears & Palindromic `OmelyanMn2` Micro-Step -/

section SymplecticShears

variable {n : ℕ}

/-- General-metric drift shear `D_eps(q, p) = (q + eps • M⁻¹ p, p)` for an arbitrary inverse mass
matrix `invMass : Matrix (Fin n) (Fin n) ℝ`. -/
def generalDrift (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (z : Verlet.Phase (Fin n)) : Verlet.Phase (Fin n) :=
  (z.1 + eps • (invMass *ᵥ z.2), z.2)

theorem generalDrift_generalDrift (invMass : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalDrift invMass a (generalDrift invMass b z) = generalDrift invMass (a + b) z := by
  sorry

theorem generalDrift_zero (invMass : Matrix (Fin n) (Fin n) ℝ) (z : Verlet.Phase (Fin n)) :
    generalDrift invMass 0 z = z := by
  sorry

theorem generalDrift_flip (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalDrift invMass eps (Verlet.flip z) = Verlet.flip (generalDrift invMass (-eps) z) := by
  sorry

theorem flip_generalDrift_flip (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (z : Verlet.Phase (Fin n)) :
    Verlet.flip (generalDrift invMass eps (Verlet.flip z)) = generalDrift invMass (-eps) z := by
  sorry

theorem flip_kick_flip (F : (Fin n → ℝ) → (Fin n → ℝ)) (c : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (Verlet.kick F c (Verlet.flip z)) = Verlet.kick F (-c) z := by
  sorry

theorem measurePreserving_generalDrift (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) :
    MeasurePreserving (generalDrift invMass eps)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

/-- Stage-2 midpoint state `D_{eps/2} (K_{λ·eps} z)` at which `omelyan_mn2_step_in_place`
(`nuts.rs:5629-5640`) performs its Stage-3 midpoint gradient evaluation. -/
def omelyanMidpoint (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) (z : Verlet.Phase (Fin n)) : Verlet.Phase (Fin n) :=
  generalDrift invMass (eps / 2) (Verlet.kick F (lam * eps) z)

/-- 5-stage palindromic Omelyan MN2 / symmetric splitting step matching
`omelyan_mn2_step_in_place` (`nuts.rs:5569-5701`):
`K(λ·eps) ∘ D(eps/2) ∘ K((1 - 2λ)·eps) ∘ D(eps/2) ∘ K(λ·eps)`. -/
def omelyanStep (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) (z : Verlet.Phase (Fin n)) : Verlet.Phase (Fin n) :=
  Verlet.kick F (lam * eps)
    (generalDrift invMass (eps / 2)
      (Verlet.kick F ((1 - 2 * lam) * eps)
        (generalDrift invMass (eps / 2)
          (Verlet.kick F (lam * eps) z))))

/-- At `λ = 1/2`, `omelyanStep` reduces identically to general-metric velocity Verlet (KDK). -/
theorem omelyanStep_half_eq_kdk (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) (z : Verlet.Phase (Fin n)) :
    omelyanStep F invMass eps (1 / 2) z =
      Verlet.kick F (eps / 2) (generalDrift invMass eps (Verlet.kick F (eps / 2) z)) := by
  sorry

/-- At `λ = 1/2` and diagonal `invMass = Matrix.diagonal im`, `omelyanStep` reduces identically to
`Verlet.leapfrog`. -/
theorem omelyanStep_half_diag_eq_leapfrog (F : (Fin n → ℝ) → (Fin n → ℝ))
    (im : Fin n → ℝ) (eps : ℝ) (z : Verlet.Phase (Fin n)) :
    omelyanStep F (Matrix.diagonal im) eps (1 / 2) z = Verlet.leapfrog F im eps z := by
  sorry

/-- At `λ = 0`, `omelyanStep` reduces identically to general-metric position Verlet (DKD). -/
theorem omelyanStep_zero_eq_dkd (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) (z : Verlet.Phase (Fin n)) :
    omelyanStep F invMass eps 0 z =
      generalDrift invMass (eps / 2) (Verlet.kick F eps (generalDrift invMass (eps / 2) z)) := by
  sorry

/-- Conjugating `omelyanStep` by the momentum flip yields its exact inverse. -/
theorem flip_omelyanStep_flip (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (omelyanStep F invMass eps lam (Verlet.flip z)) =
      Verlet.kick F (-(lam * eps))
        (generalDrift invMass (-(eps / 2))
          (Verlet.kick F (-((1 - 2 * lam) * eps))
            (generalDrift invMass (-(eps / 2))
              (Verlet.kick F (-(lam * eps)) z)))) := by
  sorry

/-- Exact 1-step time reversibility of `omelyanStep` for any position-only force `F`, any
`invMass`, and any `lam : ℝ`. -/
theorem omelyanStep_reversible (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (omelyanStep F invMass eps lam
      (Verlet.flip (omelyanStep F invMass eps lam z))) = z := by
  sorry

/-- Exact `L`-step iterate reversibility of `omelyanStep`. -/
theorem omelyanStep_iterate_reversible (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (L : ℕ) :
    ∀ z : Verlet.Phase (Fin n),
      Verlet.flip ((omelyanStep F invMass eps lam)^[L]
        (Verlet.flip ((omelyanStep F invMass eps lam)^[L] z))) = z := by
  sorry

/-- Exact midpoint-position symmetry under momentum reversal: reversing after one `omelyanStep`
evaluates the Stage-3 midpoint gradient at the exact same position `q_mid`! -/
theorem omelyanMidpoint_reverse_fst (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    (omelyanMidpoint F invMass eps lam
        (Verlet.flip (omelyanStep F invMass eps lam z))).1 =
      (omelyanMidpoint F invMass eps lam z).1 := by
  sorry

/-- Single level-`k` micro-step `omelyanStep` with step size `h / 2^k`. -/
def omelyanMicro (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (h lam : ℝ) (k : ℕ) : Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
  omelyanStep F invMass (h / (2 : ℝ) ^ k) lam

/-- Total level-`k` macro-step `(omelyanMicro F invMass h lam k)^[2^k]`. -/
def omelyanMacro (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (h lam : ℝ) (k : ℕ) : Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
  (omelyanMicro F invMass h lam k)^[2 ^ k]

theorem omelyanMicro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurePreserving (omelyanMicro F invMass h lam k)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

theorem omelyanMacro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurePreserving (omelyanMacro F invMass h lam k)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

theorem omelyanMicro_rev (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (h lam : ℝ) (k : ℕ) (z : Verlet.Phase (Fin n)) :
    omelyanMicro F invMass h lam k (Verlet.flip (omelyanMicro F invMass h lam k z)) =
      Verlet.flip z := by
  sorry

/-- Total volume-preserving, momentum-reversible `MeasurableEquiv` for the level-`k` general-metric
`OmelyanMn2` macro-step. -/
def omelyanMacroEquiv (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    Verlet.Phase (Fin n) ≃ᵐ Verlet.Phase (Fin n) where
  toFun := omelyanMacro F invMass h lam k
  invFun z := Verlet.flip (omelyanMacro F invMass h lam k (Verlet.flip z))
  left_inv z := omelyanStep_iterate_reversible F invMass (h / (2 : ℝ) ^ k) lam (2 ^ k) z
  right_inv z := by
    have h1 := omelyanStep_iterate_reversible F invMass (h / (2 : ℝ) ^ k) lam (2 ^ k)
      (Verlet.flip z)
    unfold omelyanMacro omelyanMicro
    simpa [Verlet.flip_flip] using congrArg Verlet.flip h1
  measurable_toFun := (omelyanMacro_mp F hF invMass h lam k).measurable
  measurable_invFun := Verlet.measurePreserving_flip.measurable.comp
    ((omelyanMacro_mp F hF invMass h lam k).measurable.comp
      Verlet.measurePreserving_flip.measurable)

theorem omelyanMacroEquiv_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurePreserving (omelyanMacroEquiv F hF invMass h lam k)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  sorry

end SymplecticShears

/-! ## Section 2: General-Metric Hamiltonian, `Law`, General-Metric U-Turn Guard & Obligation 4 -/

section GeneralMetricLawAndGrowth

variable {n : ℕ}

/-- General-metric Hamiltonian `H(q, p) = U(q) + ½ pᵀ M⁻¹ p`. -/
def generalHam (U : (Fin n → ℝ) → ℝ) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (z : Verlet.Phase (Fin n)) : ℝ :=
  U z.1 + (1 / 2 : ℝ) * (z.2 ⬝ᵥ (invMass *ᵥ z.2))

theorem generalHam_flip (U : (Fin n → ℝ) → ℝ) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalHam U invMass (Verlet.flip z) = generalHam U invMass z := by
  sorry

theorem measurable_generalHam (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (invMass : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (generalHam U invMass) := by
  sorry

theorem generalHam_diagonal_eq_leapfrogHam (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalHam U (Matrix.diagonal im) z = leapfrogHam U im z := by
  sorry

/-- `m` Omelyan MN2 micro-steps checking BOTH that every micro-step boundary state lies in `D_fin`
AND that every Stage-3 midpoint position (`nuts.rs:5629-5640`) lies in `D_pos`. -/
def omelyanRun (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) : ℕ → Verlet.Phase (Fin n) → Option (Verlet.Phase (Fin n))
  | 0, z => if z ∈ D_fin then some z else none
  | m + 1, z =>
      if z ∈ D_fin ∧ (omelyanMidpoint F invMass eps lam z).1 ∈ D_pos then
        omelyanRun D_pos D_fin F invMass eps lam m (omelyanStep F invMass eps lam z)
      else none

theorem omelyanRun_eq_some (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) (m : ℕ) (z w : Verlet.Phase (Fin n)) :
    omelyanRun D_pos D_fin F invMass eps lam m z = some w ↔
      (omelyanStep F invMass eps lam)^[m] z = w ∧
      (∀ i ≤ m, (omelyanStep F invMass eps lam)^[i] z ∈ D_fin) ∧
      (∀ i < m, (omelyanMidpoint F invMass eps lam
        ((omelyanStep F invMass eps lam)^[i] z)).1 ∈ D_pos) := by
  sorry

theorem omelyanRun_isSome_iff (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) (m : ℕ) (z : Verlet.Phase (Fin n)) :
    (omelyanRun D_pos D_fin F invMass eps lam m z).isSome ↔
      (∀ i ≤ m, (omelyanStep F invMass eps lam)^[i] z ∈ D_fin) ∧
      (∀ i < m, (omelyanMidpoint F invMass eps lam
        ((omelyanStep F invMass eps lam)^[i] z)).1 ∈ D_pos) := by
  sorry

/-- Stage-3 midpoint finite-domain guard: requires `q ∈ D_pos` for `lam ≠ 1/2` (matching
`omelyan_mn2_step_in_place` at `nuts.rs:5629-5640`), and is vacuous at `lam = 1/2` (matching
`leapfrog_step_in_place` at `nuts.rs:5481`, which performs no midpoint evaluation, even on
non-convex `D_pos`). -/
def midGuard (D_pos : Set (Fin n → ℝ)) (lam : ℝ) : Set (Fin n → ℝ) :=
  {q | lam = 1 / 2 ∨ q ∈ D_pos}

instance (D_pos : Set (Fin n → ℝ)) (lam : ℝ) : DecidablePred (· ∈ midGuard D_pos lam) :=
  fun _ => Classical.propDecidable _

/-- `midGuard D_pos lam` is measurable whenever `D_pos` is measurable. -/
theorem measurableSet_midGuard {D_pos : Set (Fin n → ℝ)} (h : MeasurableSet D_pos) (lam : ℝ) :
    MeasurableSet (midGuard D_pos lam) := by
  sorry

/-- Concrete skipping trials on `ℝ^n × ℝ^n` using `maskedForce D_pos gradU`, arbitrary inverse
mass `invMass`, and Omelyan parameter `lam`, checking `D_fin` at all micro-step boundaries and
`midGuard D_pos lam` at all Stage-3 midpoints. -/
def omelyanTrials (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) : Trials (Verlet.Phase (Fin n)) :=
  fun k z =>
    (omelyanRun (midGuard D_pos lam) D_fin (maskedForce D_pos gradU) invMass
      (h / (2 : ℝ) ^ k) lam (2 ^ k) z).map
      fun w => (Verlet.flip w, |generalHam U invMass w - generalHam U invMass z|)

/-- At `lam = 1/2` and diagonal `invMass = Matrix.diagonal im`, `omelyanTrials` coincides
identically with `SkippingWalnuts.leapfrogTrials`, even on non-convex `D_pos`. -/
theorem omelyanTrials_half_diag_eq_leapfrogTrials (D_pos : Set (Fin n → ℝ))
    [DecidablePred (· ∈ D_pos)] (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (im : Fin n → ℝ) (h : ℝ) :
    omelyanTrials D_pos D_fin U gradU (Matrix.diagonal im) h (1 / 2) =
      leapfrogTrials D_pos D_fin U gradU im h := by
  sorry

/-- Exact trial symmetry: discharges `Law.inverse` from `OmelyanMn2` reversibility and midpoint
symmetry (`omelyanMidpoint_reverse_fst`). -/
theorem omelyanTrials_inverse
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (hDfin_flip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (k : ℕ) (x y : Verlet.Phase (Fin n)) (e : ℝ)
    (ht : omelyanTrials D_pos D_fin U gradU invMass h lam k x = some (y, e)) :
    omelyanTrials D_pos D_fin U gradU invMass h lam k y = some (x, e) := by
  sorry

theorem measurableSet_omelyanTrials_isSome
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurableSet {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome} := by
  sorry

theorem measurable_omelyanTrials_errors
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    Measurable fun z => errors (omelyanTrials D_pos D_fin U gradU invMass h lam) z k := by
  sorry

theorem measurable_skipMass_omelyanTrials (K : ℕ) (δ : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ (omelyanTrials D_pos D_fin U gradU invMass h lam) k) := by
  sorry

/-- Concrete 1-step `SkippingWalnuts.Law` instance on `ℝ^n × ℝ^n` for arbitrary inverse mass
matrix `invMass` and Omelyan parameter `lam`. -/
theorem omelyanLaw (K : ℕ) (δ : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (hDfin : MeasurableSet D_fin) (hDfin_flip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) :
    Law (volume : Measure (Verlet.Phase (Fin n))) K δ
      (omelyanTrials D_pos D_fin U gradU invMass h lam) (generalHam U invMass) := by
  sorry

/-- Shipped general-metric U-turn predicate on a depth-`d` phase-space orbit matching
`check_merged_no_u_turn` (`nuts.rs:5273-5295`, called at `6279` and `6428`): `True` at depth `0`,
and `mergedNoUTurn invMass (decide (1 ≤ d))` on the left and right halves at depth `d + 1`,
checking `⟨ρ, M⁻¹ p_-⟩ ≥ 0 ∧ ⟨ρ, M⁻¹ p_+⟩ ≥ 0` on the cumulative momentum sum `ρ = ∑ p_k` (and on
both cross-boundary spans when `d ≥ 1`). -/
def shippedNoUTurnGeneral (invMass : Matrix (Fin n) (Fin n) ℝ) :
    ∀ d, (Root d → Verlet.Phase (Fin n)) → Prop
  | 0, _ => True
  | d + 1, O =>
      let OL := leftHalf O
      let OR := rightHalf O
      let pSumL : Vec n := fun j => ∑ k : Root d, (OL k).2 j
      let pSumR : Vec n := fun j => ∑ k : Root d, (OR k).2 j
      mergedNoUTurn invMass (decide (1 ≤ d))
        (OL (firstRoot d)).2 (OL (lastRoot d)).2 pSumL
        (OR (firstRoot d)).2 (OR (lastRoot d)).2 pSumR

theorem shippedNoUTurnGeneral_diagonal (im : Fin n → ℝ) :
    shippedNoUTurnGeneral (Matrix.diagonal im) = shippedNoUTurn im := by
  sorry

theorem measurableSet_shippedNoUTurnGeneral (invMass : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    MeasurableSet {O : Root d → Verlet.Phase (Fin n) | shippedNoUTurnGeneral invMass d O} := by
  sorry

/-- Concrete `SkippingWalnuts.Growth` instance on `ℝ^n × ℝ^n` for general inverse mass `invMass`,
parameterized palindromic `OmelyanMn2` integrator `lam`, `orbitEnergyGuard`, and
`shippedNoUTurnGeneral invMass`. -/
def omelyanGrowth (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) :
    Growth (volume : Measure (Verlet.Phase (Fin n))) D K δ where
  H := generalHam U invMass
  measH := measurable_generalHam U hU invMass
  flip := Verlet.flip
  measFlip := Verlet.measurePreserving_flip.measurable
  step k := omelyanMacroEquiv (maskedForce D_pos gradU)
    (measurable_maskedForce D_pos hDpos gradU hgrad) invMass h lam k.1
  stepMP k := omelyanMacroEquiv_mp (maskedForce D_pos gradU)
    (measurable_maskedForce D_pos hDpos gradU hgrad) invMass h lam k.1
  t := omelyanTrials D_pos D_fin U gradU invMass h lam
  measSkip _ hk :=
    measurable_skipMass_omelyanTrials K δ D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam hk
  diamOk _ O := orbitEnergyGuard (fun i => generalHam U invMass (O i)) maxDeltaH
  measDiamOk d :=
    measurableSet_orbitEnergyGuard (generalHam U invMass) (measurable_generalHam U hU invMass)
      maxDeltaH d
  noUTurn := shippedNoUTurnGeneral invMass
  noUTurn_zero _ := trivial
  measNoUTurn := measurableSet_shippedNoUTurnGeneral invMass

/-- Concrete `SkippingWalnuts.Stopped` kernel for the general-metric `OmelyanMn2` skipping
WALNUTS variable-depth doubling tree on `ℝ^n × ℝ^n`. -/
def omelyanStopped (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) :
    Stopped (volume : Measure (Verlet.Phase (Fin n))) D :=
  (omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam).toStopped

/-- Any depth `d ≥ 1` orbit touching outside the flip-symmetric finite domain `D_fin` receives
exact generation probability `gen = 0`. -/
theorem omelyanStopped_gen_eq_zero_of_outside (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (hDfin : MeasurableSet D_fin) (hDfin_flip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (d : Fin (D + 1)) (hd : 1 ≤ d.1) (ℓ : EdgeLabels K d) (z : Verlet.Phase (Fin n))
    (i v : Root d)
    (hout : (omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam).orb d.1 ℓ z v ∉ D_fin) :
    (omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam).gen d ℓ z i = 0 := by
  sorry

/-- Discharges the symmetric edge-trial hypothesis `ht` of Obligation 4 directly on the concrete
general-metric `OmelyanMn2` instance from flip-symmetry of `D_fin` and positive forward
`skipMass`. -/
theorem omelyan_edge_trials (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (k : Fin (K + 1)) (x : Verlet.Phase (Fin n)) :
    let g := omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam
    0 < skipMass K δ g.t k x →
    ∃ err, g.t k x = some (g.flip (g.step k x), err) ∧
      g.t k (g.flip (g.step k x)) = some (x, err) := by
  sorry

/-- Concrete Obligation 4 corollary for general-metric `OmelyanMn2`: positive forward and reverse
`skipMass` along every edge directly yields the exact `nuts.rs:6141-6145` log-weight ratio
identity `exp(-(H_i - H_s) + log_path) = wt(i) / wt(s)` with no separate `ht` assumption. -/
theorem omelyan_exp_logWeight_eq_wt_ratio (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (d : Fin (D + 1)) (ℓ : EdgeLabels K d) (z : Verlet.Phase (Fin n)) (s i : Root d) :
    let g := omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam
    g.reach d.1 (g.orb d.1 ℓ z) →
    0 < g.stopProb d (g.orb d.1 ℓ z) →
    (∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.orb d.1 ℓ z ⟨e, by omega⟩)) →
    (∀ e (he : e < 2 ^ d.1 - 1),
      0 < skipMass K δ g.t (ℓ ⟨e, he⟩) (g.flip (g.orb d.1 ℓ z ⟨e + 1, by omega⟩))) →
    Real.exp (-(g.H (g.orb d.1 ℓ z i) - g.H (g.orb d.1 ℓ z s)) + g.orbitLogPath d.1 ℓ z s i) =
      g.toStopped.wt d ℓ z i / g.toStopped.wt d ℓ z s := by
  sorry

end GeneralMetricLawAndGrowth

/-! ## Section 3: Discharged Multivariate Correlated Gaussian Momentum Normalizer (`PosDef`) -/

section CorrelatedGaussianMomentum

variable {n : ℕ}

/-- Exact normalizing constant `√(det M⁻¹) · (2π)^(-n/2)` for the correlated Gaussian momentum
density `p ↦ exp(-½ pᵀ M⁻¹ p)` (`p ~ N(0, M)`). -/
def gaussMomentumNormConst (invMass : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt invMass.det * (2 * Real.pi) ^ (-(n : ℝ) / 2)

/-- Normalized correlated Gaussian momentum density `√(det M⁻¹) (2π)^(-n/2) exp(-½ pᵀ M⁻¹ p)`. -/
def gaussMomentumDensity (invMass : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  gaussMomentumNormConst invMass * Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))

/-- Normalized correlated Gaussian momentum refresh measure `p ~ N(0, M)` for any
`invMass.PosDef`. -/
def gaussMomentumMeasure (invMass : Matrix (Fin n) (Fin n) ℝ) (_hpos : invMass.PosDef) :
    Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).withDensity fun p =>
    ENNReal.ofReal (gaussMomentumDensity invMass p)

theorem gaussMomentumNormConst_pos {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) : 0 < gaussMomentumNormConst invMass := by
  sorry

theorem measurable_gaussMomentumDensity (invMass : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (gaussMomentumDensity invMass) := by
  sorry

/-- Exact partition function of the multivariate correlated Gaussian kinetic energy for ANY
`invMass.PosDef`: `∫ exp(-½ pᵀ M⁻¹ p) dp = (2π)^(n/2) / √(det M⁻¹)`, proved via unit-lower-
triangular LDL factorization (`SpdLdlGram.exists_unitriangular_ldl_factorization`) and linear
change of variables (`Measure.map_linearMap_addHaar_eq_smul_addHaar`). -/
theorem lintegral_exp_neg_half_quad {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) =
    ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt invMass.det) := by
  sorry

/-- The unnormalized correlated Gaussian momentum partition function is strictly positive and
finite (`0 < Z_p < ⊤`) for every `invMass.PosDef`. -/
theorem lintegral_exp_neg_half_quad_pos_lt_top {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (0 : ℝ≥0∞) < (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) ∧
    (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) < ⊤ := by
  sorry

/-- Exact unit normalization of `gaussMomentumDensity invMass` for ANY `invMass.PosDef`. -/
theorem lintegral_gaussMomentumDensity {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (∫⁻ p : Fin n → ℝ, ENNReal.ofReal (gaussMomentumDensity invMass p) ∂volume) = 1 := by
  sorry

/-- `gaussMomentumMeasure invMass hpos` is a genuine probability measure (`IsProbabilityMeasure`)
for EVERY symmetric positive definite `invMass`. -/
theorem gaussMomentumMeasure_isProbabilityMeasure {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    IsProbabilityMeasure (gaussMomentumMeasure invMass hpos) := by
  sorry

end CorrelatedGaussianMomentum

/-! ## Section 4: Headline Restricted-Support Invariance Theorems & Concrete Non-Diagonal Witness -/

section HeadlineTheorems

variable {n : ℕ}

/-- **Headline General-Metric Detailed Balance Theorem on `ℝ^n × ℝ^n`** for the variable-depth
stopped skipping-WALNUTS doubling tree with arbitrary inverse mass `invMass` (in particular any
`invMass.PosDef`) and arbitrary palindromic `OmelyanMn2` parameter `lam : ℝ`. -/
theorem omelyan_general_stopped_detailed_balance (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ)
    (f g : Verlet.Phase (Fin n) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    let s := omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam
    (∫⁻ z, ENNReal.ofReal (Real.exp (-generalHam U invMass z)) * (f z * s.step g z) ∂volume) =
    ∫⁻ z, ENNReal.ofReal (Real.exp (-generalHam U invMass z)) * (g z * s.step f z) ∂volume := by
  sorry

/-- **Unrestricted Phase-Space Target Invariance** on `ℝ^n × ℝ^n` for arbitrary inverse mass
`invMass` (in particular any `invMass.PosDef`) and arbitrary palindromic `OmelyanMn2` parameter
`lam : ℝ`. -/
theorem omelyan_general_stopped_invariant (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) :
    let s := omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam
    IsInvariantOp
      ((volume : Measure (Verlet.Phase (Fin n))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-generalHam U invMass z)))
      s.step := by
  sorry

/-- **Headline Restricted-Support Phase-Space Invariance on `D_fin`:**
For any flip-symmetric measurable finite domain `D_fin`, any inverse mass `invMass` (in particular
any `invMass.PosDef`), and any `OmelyanMn2` parameter `lam : ℝ`, positive-mass orbits never cross
the boundary of `D_fin`, so the stopped skipping-WALNUTS doubling tree leaves
`(volume.withDensity (exp (-H))).restrict D_fin` invariant. -/
theorem omelyan_general_stopped_invariant_restrict (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) :
    let s := omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam
    IsInvariantOp
      (((volume : Measure (Verlet.Phase (Fin n))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-generalHam U invMass z))).restrict D_fin) s.step := by
  sorry

/-- **Unrestricted Position-Marginal Invariance** after exact correlated Gaussian momentum refresh
`p ~ gaussMomentumMeasure invMass hpos` (`hprob` completely discharged for EVERY
`invMass.PosDef`!). -/
theorem omelyan_general_stopped_marginal_invariant (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (hpos : invMass.PosDef) (h lam : ℝ) :
    let s := omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam
    IsInvariantOp
      ((volume : Measure (Fin n → ℝ)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q)))
      (nutsMarginalExpect (gaussMomentumMeasure invMass hpos) s.step) := by
  sorry

/-- **Headline Restricted-Support Position-Marginal Invariance on `D_pos`:**
For EVERY symmetric positive definite inverse mass matrix `invMass.PosDef` (diagonal, low-rank,
block-diagonal, plate-shared, or dense), EVERY palindromic `OmelyanMn2` parameter `lam : ℝ`, and
every flip-symmetric `D_fin` lying over `D_pos` (`∀ z ∈ D_fin, z.1 ∈ D_pos`), refreshing
correlated momentum `p ~ gaussMomentumMeasure invMass hpos` followed by one variable-depth
stopped skipping-WALNUTS doubling transition leaves the truncated target
`(volume.withDensity (exp (-U))).restrict D_pos` invariant — with the multivariate Gaussian
normalizer `hprob` completely discharged! -/
theorem omelyan_general_stopped_marginal_invariant_restrict (D K : ℕ) (δ maxDeltaH : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (hflip : ∀ z, Verlet.flip z ∈ D_fin ↔ z ∈ D_fin) (hsub : ∀ z ∈ D_fin, z.1 ∈ D_pos)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (hpos : invMass.PosDef) (h lam : ℝ) :
    let s := omelyanStopped D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam
    IsInvariantOp
      (((volume : Measure (Fin n → ℝ)).withDensity
        fun q => ENNReal.ofReal (Real.exp (-U q))).restrict D_pos)
      (nutsMarginalExpect (gaussMomentumMeasure invMass hpos) s.step) := by
  sorry

/-! ### Concrete Non-Diagonal `2 × 2` SPD + `OmelyanMn2` Non-Vacuity Witness -/

/-- **Concrete Non-Diagonal SPD + `OmelyanMn2` Witness:**
Instantiates `omelyan_general_stopped_marginal_invariant_restrict` with:
- Non-diagonal `2 × 2` SPD inverse mass `invMass = !![4, 2; 2, 5]` (`invMass 0 1 = 2 ≠ 0`,
  `invMass.PosDef` proved via `SpdLdlGram.witness_2x2_spd_ldl`),
- Non-zero Omelyan parameter `λ = 193 / 1000` (`λ ≠ 0`, `λ ≠ 1/2`),
- Restricted-support domain `D_pos = {q | -2 < q 0}` / `D_fin = {z | -2 < z.1 0}`,
- `U(q) = ((q 0)² + (q 1)²) / 2`, `D = 1`, `K = 1`, `h = 1 / 2`, `δ = 1 / 4`, `maxDeltaH = 1`
  (this `K = 1, λ = 193 / 1000` configuration exercises the general theorem jointly across both
  micro-stepping and non-leapfrog `OmelyanMn2`; shipped Rust dispatches `OmelyanMn2` at `K = 0`
  and leapfrog `λ = 1 / 2` at `K ≥ 1`, `nuts.rs:5969-6059`),
proving:
1. `invMass.PosDef` and `invMass 0 1 ≠ 0`,
2. `IsProbabilityMeasure (gaussMomentumMeasure invMass hpos)` (correlated Gaussian momentum),
3. Restricted-support position-marginal invariance on `D_pos` under `gaussMomentumMeasure`,
4. Strictly positive terminal generation probability `0 < s.gen d1 ℓ0 z₀ r0`, strictly positive
   transition mass `0 < s.q a z₀`, and nontrivial displacement `s.T a z₀ ≠ z₀`! -/
theorem omelyan_general_nondiag_witness :
    let invMass : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 5]
    let hpos : invMass.PosDef := witness_2x2_spd_ldl.1
    let lam : ℝ := 193 / 1000
    let D_pos : Set (Fin 2 → ℝ) := {q | -2 < q 0}
    let D_fin : Set (Verlet.Phase (Fin 2)) := {z | -2 < z.1 0}
    letI : DecidablePred (· ∈ D_pos) := fun _ => Classical.propDecidable _
    letI : DecidablePred (· ∈ D_fin) := fun _ => Classical.propDecidable _
    let U : (Fin 2 → ℝ) → ℝ := fun q => ((q 0) ^ 2 + (q 1) ^ 2) / 2
    let gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q => q
    let hDpos : MeasurableSet D_pos := measurableSet_lt measurable_const (measurable_pi_apply 0)
    let hDfin : MeasurableSet D_fin :=
      measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_fst)
    let hU : Measurable U :=
      (((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).div_const 2
    let s := omelyanStopped 1 1 (1 / 4) 1 D_pos hDpos D_fin hDfin U hU gradU measurable_id
      invMass (1 / 2) lam
    let d1 : Fin 2 := ⟨1, by decide⟩
    let ℓ0 : EdgeLabels 1 1 := fun _ => ⟨0, by decide⟩
    let r0 : Root 1 := ⟨0, by decide⟩
    let r1 : Root 1 := ⟨1, by decide⟩
    let a : s.Lab := ⟨d1, ℓ0, r0, r1⟩
    let z₀ : Verlet.Phase (Fin 2) := (![0, 0], ![1, 0])
    invMass.PosDef ∧
    invMass 0 1 ≠ 0 ∧
    lam ≠ 0 ∧
    lam ≠ 1 / 2 ∧
    IsProbabilityMeasure (gaussMomentumMeasure invMass hpos) ∧
    IsInvariantOp
      (((volume : Measure (Fin 2 → ℝ)).withDensity
        fun q => ENNReal.ofReal (Real.exp (-U q))).restrict D_pos)
      (nutsMarginalExpect (gaussMomentumMeasure invMass hpos) s.step) ∧
    0 < s.gen d1 ℓ0 z₀ r0 ∧
    0 < s.q a z₀ ∧
    s.T a z₀ ≠ z₀ := by
  sorry

end HeadlineTheorems

end Cascade.SkippingWalnutsGeneralMetric

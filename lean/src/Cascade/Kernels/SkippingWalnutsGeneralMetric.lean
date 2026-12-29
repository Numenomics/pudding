import Cascade.Kernels.SkippingWalnuts
import Cascade.Metrics.SpdLdlGram

/-!
# General-Metric (`M⁻¹` SPD) & Palindromic `OmelyanMn2` Skipping Randomized WALNUTS

Lifts the concrete diagonal-metric velocity-Verlet instantiation of
`Cascade.Kernels.SkippingWalnuts` to:
1. **Arbitrary symmetric positive definite inverse mass matrices**
   `invMass : Matrix (Fin n) (Fin n) ℝ` (`invMass.PosDef`), covering diagonal,
   `LowRankDiagMetric`, `BlockDiagLowRankFisher`, plate-shared, and dense Fisher metrics.
2. **Parameterized 5-stage palindromic `OmelyanMn2` symplectic integrators** (`lam : ℝ`)
   matching `numenomics` (`crates/numenomics-algo/src/nuts.rs:5555-5701` at `numenomics@0ea0b12`):
   `K(λh) ∘ D(h/2) ∘ K((1 - 2λ)h) ∘ D(h/2) ∘ K(λh)`
   (covering Omelyan–Mryglod–Folk MN2 `λ ≈ 0.1931833275`, velocity Verlet KDK at `λ = 1/2`, and
   position Verlet DKD at `λ = 0`), with midpoint guard `midGuard D_pos lam` enforcing the
   Stage-3 midpoint finite-domain check (`nuts.rs:5629-5640`) for `λ ≠ 1/2` while omitting it at
   `λ = 1/2` to match `leapfrog_step_in_place` (`nuts.rs:5481`) verbatim even on non-convex
   `D_pos` (`omelyanTrials_half_diag_eq_leapfrogTrials`).
3. **General-metric U-turn guard** (`shippedNoUTurnGeneral invMass`) matching
   `check_merged_no_u_turn` (`nuts.rs:5273-5295`, called at `6279` and `6428`).
4. **Discharged multivariate correlated Gaussian momentum normalizer** for EVERY
   `invMass.PosDef`: via `SpdLdlGram.exists_unitriangular_ldl_factorization`, proves the exact
   partition function `∫ exp(-½ pᵀ M⁻¹ p) dp = (2π)^(n/2) / √(det M⁻¹)` and constructs a genuine
   `IsProbabilityMeasure` correlated Gaussian momentum refresh measure `gaussMomentumMeasure` with
   zero `im = 1` restriction.
5. **End-to-end detailed balance, restricted-support phase-space invariance, and
   restricted-support position-marginal invariance** (`omelyan_general_stopped_detailed_balance`,
   `omelyan_general_stopped_invariant_restrict`,
   `omelyan_general_stopped_marginal_invariant_restrict`), plus a concrete non-diagonal `2 × 2`
   witness (`invMass = !![4, 2; 2, 5]`, `λ = 193 / 1000`, `q 0 > -2`).

## Scope & Trusted Computing Base Note

This module formalizes exact real (`ℝ`) arithmetic, deterministic density/gradient evaluation on a
measurable finite position domain `D_pos` and flip-symmetric phase-space domain `D_fin`, a finite
starting state, and fixed post-warmup tuning parameters (`h`, `λ`, `δ`, `K`, `D`, `maxDeltaH`,
SPD inverse mass `invMass`). Note that:
- In `numenomics@0ea0b12` (`nuts.rs:5969-6059`), `OmelyanMn2` is dispatched on the `K = 0`
  macro-step path (which returns before `walnuts_randomized` is read, so the `K = 0` path holds in
  both randomized and deterministic modes; with WALNUTS disabled, Rust caps the Omelyan doubling
  depth at `max(max_tree_depth - 1, 1)`, `nuts.rs:6362`), while `K ≥ 1` WALNUTS micro-stepping
  currently uses leapfrog (`λ = 1/2`, `nuts.rs:5481`, randomized mode `walnuts_randomized = true`
  only). Proving invariance for all `K : ℕ` and all `λ : ℝ` covers both shipped paths and
  arbitrary Omelyan micro-stepping simultaneously.
- `gaussMomentumMeasure` defines `N(0, M)` directly by its normalized Lebesgue density; it does
  not verify Rust's factorized `LowRankDiagMetric::sample_momentum` (`nuts.rs:2939`).
- IEEE-754 `f64` rounding, finite-bit `Substream` PRNG discretization, and Rust-to-model
  refinement remain outside the formalized theorem boundary.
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
  simp only [generalDrift, add_smul]
  refine Prod.ext ?_ rfl
  funext i
  simp only [Pi.add_apply]
  ring

theorem generalDrift_zero (invMass : Matrix (Fin n) (Fin n) ℝ) (z : Verlet.Phase (Fin n)) :
    generalDrift invMass 0 z = z := by
  simp [generalDrift]

theorem generalDrift_flip (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalDrift invMass eps (Verlet.flip z) = Verlet.flip (generalDrift invMass (-eps) z) := by
  simp only [generalDrift, Verlet.flip, Matrix.mulVec_neg, smul_neg, neg_smul]

theorem flip_generalDrift_flip (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (z : Verlet.Phase (Fin n)) :
    Verlet.flip (generalDrift invMass eps (Verlet.flip z)) = generalDrift invMass (-eps) z := by
  rw [generalDrift_flip, Verlet.flip_flip]

theorem flip_kick_flip (F : (Fin n → ℝ) → (Fin n → ℝ)) (c : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (Verlet.kick F c (Verlet.flip z)) = Verlet.kick F (-c) z := by
  rw [Verlet.kick_flip, Verlet.flip_flip]

theorem measurePreserving_generalDrift (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) :
    MeasurePreserving (generalDrift invMass eps)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  have hmul : Measurable fun p : Fin n → ℝ => invMass *ᵥ p :=
    (Matrix.mulVecLin invMass).continuous_of_finiteDimensional.measurable
  have hg : Measurable (Function.uncurry fun (p q : Fin n → ℝ) => q + eps • (invMass *ᵥ p)) :=
    measurable_snd.add ((hmul.comp measurable_fst).const_smul eps)
  have h := (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product
    (μc := (volume : Measure (Fin n → ℝ))) (μd := (volume : Measure (Fin n → ℝ))) hg
    (Filter.Eventually.of_forall fun p => by
      simpa [add_comm] using (measurePreserving_add_right
        (volume : Measure (Fin n → ℝ)) (eps • (invMass *ᵥ p))).map_eq)
  have hs : MeasurePreserving (Prod.swap : Verlet.Phase (Fin n) → Verlet.Phase (Fin n))
      volume volume :=
    Measure.measurePreserving_swap
  have hfun : generalDrift invMass eps = Prod.swap ∘
      (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => (id pq.1, pq.2 + eps • (invMass *ᵥ pq.1))) ∘
      Prod.swap := by
    funext z
    rfl
  rw [hfun]
  exact hs.comp (h.comp hs)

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
  have h0 : (1 - 2 * (1 / 2 : ℝ)) * eps = 0 := by ring
  have h1 : (1 / 2 : ℝ) * eps = eps / 2 := by ring
  have h2 : eps / 2 + eps / 2 = eps := by ring
  simp only [omelyanStep, h0, h1, Verlet.kick_zero, generalDrift_generalDrift, h2]

/-- At `λ = 1/2` and diagonal `invMass = Matrix.diagonal im`, `omelyanStep` reduces identically to
`Verlet.leapfrog`. -/
theorem omelyanStep_half_diag_eq_leapfrog (F : (Fin n → ℝ) → (Fin n → ℝ))
    (im : Fin n → ℝ) (eps : ℝ) (z : Verlet.Phase (Fin n)) :
    omelyanStep F (Matrix.diagonal im) eps (1 / 2) z = Verlet.leapfrog F im eps z := by
  rw [omelyanStep_half_eq_kdk]
  have hdrift : ∀ w : Verlet.Phase (Fin n),
      generalDrift (Matrix.diagonal im) eps w = Verlet.drift im eps w := by
    intro w
    refine Prod.ext ?_ rfl
    funext i
    simp [generalDrift, Verlet.drift, Matrix.mulVec_diagonal]
  simp [Verlet.leapfrog, hdrift]

/-- At `λ = 0`, `omelyanStep` reduces identically to general-metric position Verlet (DKD). -/
theorem omelyanStep_zero_eq_dkd (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) (z : Verlet.Phase (Fin n)) :
    omelyanStep F invMass eps 0 z =
      generalDrift invMass (eps / 2) (Verlet.kick F eps (generalDrift invMass (eps / 2) z)) := by
  have h0 : (0 : ℝ) * eps = 0 := by ring
  have h1 : (1 - 2 * (0 : ℝ)) * eps = eps := by ring
  simp only [omelyanStep, h0, h1, Verlet.kick_zero]

/-- Conjugating `omelyanStep` by the momentum flip yields its exact inverse. -/
theorem flip_omelyanStep_flip (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (omelyanStep F invMass eps lam (Verlet.flip z)) =
      Verlet.kick F (-(lam * eps))
        (generalDrift invMass (-(eps / 2))
          (Verlet.kick F (-((1 - 2 * lam) * eps))
            (generalDrift invMass (-(eps / 2))
              (Verlet.kick F (-(lam * eps)) z)))) := by
  simp only [omelyanStep, Verlet.kick_flip, generalDrift_flip, Verlet.flip_flip]

/-- Exact 1-step time reversibility of `omelyanStep` for any position-only force `F`, any
`invMass`, and any `lam : ℝ`. -/
theorem omelyanStep_reversible (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    Verlet.flip (omelyanStep F invMass eps lam
      (Verlet.flip (omelyanStep F invMass eps lam z))) = z := by
  rw [flip_omelyanStep_flip]
  simp only [omelyanStep, Verlet.kick_kick, generalDrift_generalDrift, neg_add_cancel,
    Verlet.kick_zero, generalDrift_zero]

/-- Exact `L`-step iterate reversibility of `omelyanStep`. -/
theorem omelyanStep_iterate_reversible (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (L : ℕ) :
    ∀ z : Verlet.Phase (Fin n),
      Verlet.flip ((omelyanStep F invMass eps lam)^[L]
        (Verlet.flip ((omelyanStep F invMass eps lam)^[L] z))) = z := by
  induction L with
  | zero => intro z; simp [Verlet.flip_flip]
  | succ L ih =>
    intro z
    have hs : ∀ y : Verlet.Phase (Fin n),
        omelyanStep F invMass eps lam (Verlet.flip (omelyanStep F invMass eps lam y)) =
          Verlet.flip y := by
      intro y
      rw [← Verlet.flip_flip (omelyanStep F invMass eps lam _), omelyanStep_reversible]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hs, ih]

/-- Exact midpoint-position symmetry under momentum reversal: reversing after one `omelyanStep`
evaluates the Stage-3 midpoint gradient at the exact same position `q_mid`! -/
theorem omelyanMidpoint_reverse_fst (F : (Fin n → ℝ) → (Fin n → ℝ))
    (invMass : Matrix (Fin n) (Fin n) ℝ) (eps lam : ℝ) (z : Verlet.Phase (Fin n)) :
    (omelyanMidpoint F invMass eps lam
        (Verlet.flip (omelyanStep F invMass eps lam z))).1 =
      (omelyanMidpoint F invMass eps lam z).1 := by
  simp only [omelyanMidpoint, omelyanStep, Verlet.kick_flip, generalDrift_flip,
    Verlet.kick_kick, generalDrift_generalDrift, neg_add_cancel, Verlet.kick_zero,
    generalDrift_zero]
  rfl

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
      (volume : Measure (Verlet.Phase (Fin n))) volume :=
  (Verlet.measurePreserving_kick F hF _).comp
    ((measurePreserving_generalDrift invMass _).comp
      ((Verlet.measurePreserving_kick F hF _).comp
        ((measurePreserving_generalDrift invMass _).comp
          (Verlet.measurePreserving_kick F hF _))))

theorem omelyanMacro_mp (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Measurable F)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurePreserving (omelyanMacro F invMass h lam k)
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
  have hiter : ∀ m : ℕ, MeasurePreserving ((omelyanMicro F invMass h lam k)^[m])
      (volume : Measure (Verlet.Phase (Fin n))) volume := by
    intro m
    induction m with
    | zero => exact MeasurePreserving.id _
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp (omelyanMicro_mp F hF invMass h lam k)
  exact hiter (2 ^ k)

theorem omelyanMicro_rev (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (h lam : ℝ) (k : ℕ) (z : Verlet.Phase (Fin n)) :
    omelyanMicro F invMass h lam k (Verlet.flip (omelyanMicro F invMass h lam k z)) =
      Verlet.flip z := by
  have h1 := omelyanStep_reversible F invMass (h / (2 : ℝ) ^ k) lam z
  rw [← Verlet.flip_flip (omelyanMicro F invMass h lam k
    (Verlet.flip (omelyanMicro F invMass h lam k z)))]
  exact congrArg Verlet.flip h1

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
      (volume : Measure (Verlet.Phase (Fin n))) volume :=
  omelyanMacro_mp F hF invMass h lam k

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
  simp [generalHam, Verlet.flip, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

theorem measurable_generalHam (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (invMass : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (generalHam U invMass) := by
  unfold generalHam
  refine (hU.comp measurable_fst).add (measurable_const.mul ?_)
  have hmul : Measurable fun p : Fin n → ℝ => invMass *ᵥ p :=
    (Matrix.mulVecLin invMass).continuous_of_finiteDimensional.measurable
  have hquad : Measurable fun p : Fin n → ℝ => p ⬝ᵥ (invMass *ᵥ p) := by
    unfold dotProduct
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hmul)
  exact hquad.comp measurable_snd

theorem generalHam_diagonal_eq_leapfrogHam (U : (Fin n → ℝ) → ℝ) (im : Fin n → ℝ)
    (z : Verlet.Phase (Fin n)) :
    generalHam U (Matrix.diagonal im) z = leapfrogHam U im z := by
  simp only [generalHam, leapfrogHam, Matrix.mulVec_diagonal, dotProduct]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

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
  induction m generalizing z with
  | zero =>
    by_cases h : z ∈ D_fin <;> simp [omelyanRun, h]
  | succ m ih =>
    by_cases h : z ∈ D_fin ∧ (omelyanMidpoint F invMass eps lam z).1 ∈ D_pos
    · simp only [omelyanRun, h, and_self, ↓reduceIte, ih, Function.iterate_succ_apply]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · constructor
        · intro a i hi
          cases i with
          | zero => exact h.1
          | succ i => exact a i (by omega)
        · intro a i hi
          exact a (i + 1) (by omega)
      · constructor
        · intro a i hi
          cases i with
          | zero => exact h.2
          | succ i => exact a i (by omega)
        · intro a i hi
          exact a (i + 1) (by omega)
    · simp only [omelyanRun, h, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, hfin, hmid⟩
      exact h ⟨hfin 0 (Nat.zero_le _), hmid 0 (Nat.zero_lt_succ _)⟩

theorem omelyanRun_isSome_iff (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)]
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (invMass : Matrix (Fin n) (Fin n) ℝ)
    (eps lam : ℝ) (m : ℕ) (z : Verlet.Phase (Fin n)) :
    (omelyanRun D_pos D_fin F invMass eps lam m z).isSome ↔
      (∀ i ≤ m, (omelyanStep F invMass eps lam)^[i] z ∈ D_fin) ∧
      (∀ i < m, (omelyanMidpoint F invMass eps lam
        ((omelyanStep F invMass eps lam)^[i] z)).1 ∈ D_pos) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact ((omelyanRun_eq_some D_pos D_fin F invMass eps lam m z w).mp hw).2
  · intro h
    have hw : omelyanRun D_pos D_fin F invMass eps lam m z =
        some ((omelyanStep F invMass eps lam)^[m] z) :=
      (omelyanRun_eq_some D_pos D_fin F invMass eps lam m z _).mpr ⟨rfl, h⟩
    simp [hw]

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
    MeasurableSet (midGuard D_pos lam) :=
  (MeasurableSet.const (lam = 1 / 2)).union h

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
  funext k z
  have hs : omelyanStep (maskedForce D_pos gradU) (Matrix.diagonal im) (h / 2 ^ k) (1 / 2) =
      leapfrogMicro (maskedForce D_pos gradU) im h k :=
    funext fun w => omelyanStep_half_diag_eq_leapfrog _ _ _ _
  have hH : generalHam U (Matrix.diagonal im) = leapfrogHam U im :=
    funext fun w => generalHam_diagonal_eq_leapfrogHam _ _ _
  have hr : omelyanRun (midGuard D_pos (1 / 2)) D_fin (maskedForce D_pos gradU)
      (Matrix.diagonal im) (h / 2 ^ k) (1 / 2) (2 ^ k) z =
      run (· ∈ D_fin) (leapfrogMicro (maskedForce D_pos gradU) im h k) (2 ^ k) z := by
    ext w
    rw [omelyanRun_eq_some, run_eq_some, hs]
    simp [midGuard]
  simp only [omelyanTrials, leapfrogTrials, trials, hr, hH]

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
  let F := maskedForce D_pos gradU
  let eps := h / (2 : ℝ) ^ k
  let φ := omelyanStep F invMass eps lam
  simp only [omelyanTrials, Option.map_eq_some_iff, Prod.mk.injEq, omelyanRun_eq_some] at ht ⊢
  obtain ⟨z, ⟨rfl, hfin, hmid⟩, rfl, rfl⟩ := ht
  have hrev : ∀ u, φ (Verlet.flip (φ u)) = Verlet.flip u :=
    fun u => omelyanMicro_rev F invMass h lam k u
  have key : ∀ i ≤ 2 ^ k, φ^[i] (Verlet.flip (φ^[2 ^ k] x)) = Verlet.flip (φ^[2 ^ k - i] x) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        show 2 ^ k - i = (2 ^ k - (i + 1)) + 1 by omega, Function.iterate_succ_apply', hrev]
  refine ⟨Verlet.flip x, ⟨by simpa using key _ le_rfl, fun i hi => ?_, fun i hi => ?_⟩,
    Verlet.flip_flip x, ?_⟩
  · rw [key i hi, hDfin_flip]
    exact hfin _ (by omega)
  · have hidx : 2 ^ k - i = (2 ^ k - 1 - i) + 1 := by omega
    rw [key i (le_of_lt hi), hidx, Function.iterate_succ_apply']
    change (omelyanMidpoint F invMass eps lam
      (Verlet.flip (omelyanStep F invMass eps lam (φ^[2 ^ k - 1 - i] x)))).1 ∈ midGuard D_pos lam
    rw [omelyanMidpoint_reverse_fst]
    exact hmid (2 ^ k - 1 - i) (by omega)
  · rw [generalHam_flip, generalHam_flip, abs_sub_comm]

theorem measurableSet_omelyanTrials_isSome
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    MeasurableSet {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome} := by
  let F := maskedForce D_pos gradU
  have hF : Measurable F := measurable_maskedForce D_pos hDpos gradU hgrad
  have hφ : Measurable (omelyanMicro F invMass h lam k) :=
    (omelyanMicro_mp F hF invMass h lam k).measurable
  have hmid : Measurable fun z : Verlet.Phase (Fin n) =>
      (omelyanMidpoint F invMass (h / (2 : ℝ) ^ k) lam z).1 :=
    measurable_fst.comp ((measurePreserving_generalDrift invMass _).measurable.comp
      (Verlet.measurePreserving_kick F hF _).measurable)
  have heq : {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome} =
      (⋂ i : Fin (2 ^ k + 1), ((omelyanMicro F invMass h lam k)^[i.1]) ⁻¹' D_fin) ∩
      (⋂ i : Fin (2 ^ k), (fun z => (omelyanMidpoint F invMass (h / (2 : ℝ) ^ k) lam
        ((omelyanMicro F invMass h lam k)^[i.1] z)).1) ⁻¹' (midGuard D_pos lam)) := by
    ext z
    simp only [Set.mem_ofPred_eq, omelyanTrials, Option.isSome_map, omelyanRun_isSome_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine and_congr ?_ ?_
    · exact ⟨fun h (i : Fin (2 ^ k + 1)) => h i.1 (by omega),
        fun h i hi => h ⟨i, by omega⟩⟩
    · exact ⟨fun h (i : Fin (2 ^ k)) => h i.1 i.2,
        fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun (i : Fin (2 ^ k + 1)) => hDfin.preimage (hφ.iterate i.1)).inter
    (MeasurableSet.iInter fun (i : Fin (2 ^ k)) =>
      (measurableSet_midGuard hDpos lam).preimage (hmid.comp (hφ.iterate i.1)))

theorem measurable_omelyanTrials_errors
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) (k : ℕ) :
    Measurable fun z => errors (omelyanTrials D_pos D_fin U gradU invMass h lam) z k := by
  let F := maskedForce D_pos gradU
  have hF : Measurable F := measurable_maskedForce D_pos hDpos gradU hgrad
  have hH : Measurable (generalHam U invMass) := measurable_generalHam U hU invMass
  have hS : MeasurableSet {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome} :=
    measurableSet_omelyanTrials_isSome D_pos hDpos D_fin hDfin U gradU hgrad invMass h lam k
  have heq : (fun z => errors (omelyanTrials D_pos D_fin U gradU invMass h lam) z k) =
      Set.piecewise {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome}
        (fun z => |generalHam U invMass (omelyanMacro F invMass h lam k z) -
          generalHam U invMass z|) (fun _ => 0) := by
    ext z
    by_cases hs : (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome
    · simp only [Set.piecewise, Set.mem_ofPred_eq, hs, ↓reduceIte]
      have hrun : (omelyanRun (midGuard D_pos lam) D_fin F invMass
          (h / (2 : ℝ) ^ k) lam (2 ^ k) z).isSome := by
        simpa [omelyanTrials, F] using hs
      have hval : omelyanRun (midGuard D_pos lam) D_fin F invMass
          (h / (2 : ℝ) ^ k) lam (2 ^ k) z =
          some (omelyanMacro F invMass h lam k z) :=
        (omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mpr
          ⟨rfl, (omelyanRun_isSome_iff _ _ _ _ _ _ _ _).mp hrun⟩
      simp [errors, omelyanTrials, F, hval]
    · have hnone : omelyanTrials D_pos D_fin U gradU invMass h lam k z = none :=
        Option.not_isSome_iff_eq_none.mp hs
      simp [Set.piecewise, errors, hnone]
  rw [heq]
  exact (continuous_abs.measurable.comp
    ((hH.comp (omelyanMacro_mp F hF invMass h lam k).measurable).sub hH)).piecewise
    hS measurable_const

theorem measurable_skipMass_omelyanTrials (K : ℕ) (δ : ℝ)
    (D_pos : Set (Fin n → ℝ)) [DecidablePred (· ∈ D_pos)] (hDpos : MeasurableSet D_pos)
    (D_fin : Set (Verlet.Phase (Fin n))) [DecidablePred (· ∈ D_fin)] (hDfin : MeasurableSet D_fin)
    (U : (Fin n → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin n → ℝ) → (Fin n → ℝ)) (hgrad : Measurable gradU)
    (invMass : Matrix (Fin n) (Fin n) ℝ) (h lam : ℝ) {k : ℕ} (hk : k ≤ K) :
    Measurable (skipMass K δ (omelyanTrials D_pos D_fin U gradU invMass h lam) k) :=
  measurable_skipMass K δ (omelyanTrials D_pos D_fin U gradU invMass h lam)
    (fun j _ => measurableSet_omelyanTrials_isSome D_pos hDpos D_fin hDfin U gradU hgrad
      invMass h lam j)
    (fun j _ => measurable_omelyanTrials_errors D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam j) hk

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
  have hF : Measurable (maskedForce D_pos gradU) :=
    measurable_maskedForce D_pos hDpos gradU hgrad
  have hH : Measurable (generalHam U invMass) := measurable_generalHam U hU invMass
  have hinv : ∀ k ≤ K, ∀ x y e,
      omelyanTrials D_pos D_fin U gradU invMass h lam k x = some (y, e) →
      omelyanTrials D_pos D_fin U gradU invMass h lam k y = some (x, e) :=
    fun k _ x y e ht =>
      omelyanTrials_inverse D_pos D_fin hDfin_flip U gradU invMass h lam k x y e ht
  refine ⟨hinv, ?_, ?_, ?_, hH⟩
  · intro k _ x y e ht
    simp only [omelyanTrials, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨w, _, rfl, rfl⟩ := ht
    rw [generalHam_flip]
  · intro k hk
    let S : Set (Verlet.Phase (Fin n)) :=
      {z | (omelyanTrials D_pos D_fin U gradU invMass h lam k z).isSome}
    let Φ : Verlet.Phase (Fin n) → Verlet.Phase (Fin n) :=
      fun z => Verlet.flip (omelyanMacro (maskedForce D_pos gradU) invMass h lam k z)
    have hS : MeasurableSet S :=
      measurableSet_omelyanTrials_isSome D_pos hDpos D_fin hDfin U gradU hgrad invMass h lam k
    have hΦmp : MeasurePreserving Φ volume volume :=
      Verlet.measurePreserving_flip.comp (omelyanMacro_mp _ hF invMass h lam k)
    refine endpoint_mp _ k Φ hΦmp S hS ?_ ?_ ?_
    · intro x hx
      have hrun : (omelyanRun (midGuard D_pos lam) D_fin (maskedForce D_pos gradU) invMass
          (h / (2 : ℝ) ^ k) lam (2 ^ k) x).isSome := by
        simpa [S, omelyanTrials] using hx
      have hval : omelyanRun (midGuard D_pos lam) D_fin (maskedForce D_pos gradU) invMass
          (h / (2 : ℝ) ^ k) lam (2 ^ k) x =
          some (omelyanMacro (maskedForce D_pos gradU) invMass h lam k x) :=
        (omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mpr
          ⟨rfl, (omelyanRun_isSome_iff _ _ _ _ _ _ _ _).mp hrun⟩
      simp [endpoint, omelyanTrials, hval, Φ]
    · intro x hx
      have hnone : omelyanTrials D_pos D_fin U gradU invMass h lam k x = none :=
        Option.not_isSome_iff_eq_none.mp hx
      simp [endpoint, hnone]
    · intro x
      have hΦinv : Φ (Φ x) = x :=
        omelyanStep_iterate_reversible _ invMass (h / (2 : ℝ) ^ k) lam (2 ^ k) x
      constructor
      · intro hΦx
        dsimp only [S] at hΦx
        rw [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hΦx
        obtain ⟨⟨y, e⟩, hy⟩ := hΦx
        have hrun : omelyanRun (midGuard D_pos lam) D_fin (maskedForce D_pos gradU) invMass
            (h / (2 : ℝ) ^ k) lam (2 ^ k) (Φ x) =
            some (omelyanMacro (maskedForce D_pos gradU) invMass h lam k (Φ x)) :=
          (omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mpr ⟨rfl, by
            simp only [omelyanTrials, Option.map_eq_some_iff] at hy
            obtain ⟨w, hw, _⟩ := hy
            exact ((omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mp hw).2⟩
        have hy_eq : y = x := by
          simp only [omelyanTrials, hrun, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hy
          rw [← hy.1]
          exact hΦinv
        rw [hy_eq] at hy
        have hback := hinv k hk (Φ x) x e hy
        simp [S, hback]
      · intro hx
        dsimp only [S] at hx
        rw [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hx
        obtain ⟨⟨y, e⟩, hy⟩ := hx
        have hrun : omelyanRun (midGuard D_pos lam) D_fin (maskedForce D_pos gradU) invMass
            (h / (2 : ℝ) ^ k) lam (2 ^ k) x =
            some (omelyanMacro (maskedForce D_pos gradU) invMass h lam k x) :=
          (omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mpr ⟨rfl, by
            simp only [omelyanTrials, Option.map_eq_some_iff] at hy
            obtain ⟨w, hw, _⟩ := hy
            exact ((omelyanRun_eq_some _ _ _ _ _ _ _ _ _).mp hw).2⟩
        have hy_eq : y = Φ x := by
          simp only [omelyanTrials, hrun, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hy
          exact hy.1.symm
        subst hy_eq
        have hback := hinv k hk x (Φ x) e hy
        simp [S, hback]
  · intro k hk
    exact measurable_skipMass_omelyanTrials K δ D_pos hDpos D_fin hDfin U hU gradU hgrad
      invMass h lam hk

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
    shippedNoUTurnGeneral (Matrix.diagonal im) = shippedNoUTurn im :=
  rfl

theorem measurableSet_shippedNoUTurnGeneral (invMass : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    MeasurableSet {O : Root d → Verlet.Phase (Fin n) | shippedNoUTurnGeneral invMass d O} := by
  cases d with
  | zero => simp [shippedNoUTurnGeneral]
  | succ d =>
    have hdot : ∀ (f g : (Root (d + 1) → Verlet.Phase (Fin n)) → Vec n),
        (∀ j, Measurable fun O => f O j) → (∀ j, Measurable fun O => g O j) →
        MeasurableSet {O | 0 ≤ vecDot (f O) (invMass *ᵥ g O)} := by
      intro f g hf hg
      have hmeas : Measurable fun O => vecDot (f O) (invMass *ᵥ g O) := by
        unfold vecDot
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        refine (hf i).mul ?_
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (hg j)
      exact measurableSet_le measurable_const hmeas
    have hnoU : ∀ (rho pM pP : (Root (d + 1) → Verlet.Phase (Fin n)) → Vec n),
        (∀ j, Measurable fun O => rho O j) →
        (∀ j, Measurable fun O => pM O j) →
        (∀ j, Measurable fun O => pP O j) →
        MeasurableSet {O | noUTurnRho invMass (rho O) (pM O) (pP O)} := by
      intro rho pM pP hr hm hp
      exact (hdot rho pM hr hm).inter (hdot rho pP hr hp)
    have hcoord (k : Root (d + 1)) (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) => (O k).2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply k))
    have hpSumL (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) =>
          ∑ k : Root d, (leftHalf O k).2 j :=
      Finset.measurable_sum Finset.univ fun k _ => hcoord (leftIdx d k) j
    have hpSumR (j : Fin n) :
        Measurable fun O : Root (d + 1) → Verlet.Phase (Fin n) =>
          ∑ k : Root d, (rightHalf O k).2 j :=
      Finset.measurable_sum Finset.univ fun k _ => hcoord (rightIdx d k) j
    have hmain := hnoU
      (fun O => (fun j => ∑ k : Root d, (leftHalf O k).2 j) +
                (fun j => ∑ k : Root d, (rightHalf O k).2 j))
      (fun O => (leftHalf O (firstRoot d)).2)
      (fun O => (rightHalf O (lastRoot d)).2)
      (fun j => (hpSumL j).add (hpSumR j))
      (fun j => hcoord (leftIdx d (firstRoot d)) j)
      (fun j => hcoord (rightIdx d (lastRoot d)) j)
    have hcross1 := hnoU
      (fun O => (fun j => ∑ k : Root d, (leftHalf O k).2 j) + (rightHalf O (firstRoot d)).2)
      (fun O => (leftHalf O (firstRoot d)).2)
      (fun O => (rightHalf O (firstRoot d)).2)
      (fun j => (hpSumL j).add (hcoord (rightIdx d (firstRoot d)) j))
      (fun j => hcoord (leftIdx d (firstRoot d)) j)
      (fun j => hcoord (rightIdx d (firstRoot d)) j)
    have hcross2 := hnoU
      (fun O => (leftHalf O (lastRoot d)).2 + (fun j => ∑ k : Root d, (rightHalf O k).2 j))
      (fun O => (leftHalf O (lastRoot d)).2)
      (fun O => (rightHalf O (lastRoot d)).2)
      (fun j => (hcoord (leftIdx d (lastRoot d)) j).add (hpSumR j))
      (fun j => hcoord (leftIdx d (lastRoot d)) j)
      (fun j => hcoord (rightIdx d (lastRoot d)) j)
    by_cases h1 : 1 ≤ d
    · have heq : {O : Root (d + 1) → Verlet.Phase (Fin n) |
            shippedNoUTurnGeneral invMass (d + 1) O} =
          {O | noUTurnRho invMass
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) +
             (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (firstRoot d)).2 (rightHalf O (lastRoot d)).2} ∩
          ({O | noUTurnRho invMass
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) + (rightHalf O (firstRoot d)).2)
            (leftHalf O (firstRoot d)).2 (rightHalf O (firstRoot d)).2} ∩
          {O | noUTurnRho invMass
            ((leftHalf O (lastRoot d)).2 + (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (lastRoot d)).2 (rightHalf O (lastRoot d)).2}) := by
        ext O
        simp [shippedNoUTurnGeneral, mergedNoUTurn, h1]
      rw [heq]
      exact hmain.inter (hcross1.inter hcross2)
    · have heq : {O : Root (d + 1) → Verlet.Phase (Fin n) |
            shippedNoUTurnGeneral invMass (d + 1) O} =
          {O | noUTurnRho invMass
            ((fun j => ∑ k : Root d, (leftHalf O k).2 j) +
             (fun j => ∑ k : Root d, (rightHalf O k).2 j))
            (leftHalf O (firstRoot d)).2 (rightHalf O (lastRoot d)).2} := by
        ext O
        simp [shippedNoUTurnGeneral, mergedNoUTurn, h1]
      rw [heq]
      exact hmain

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
  let g := omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam
  have hpath0 : g.path d.1 ℓ z i = 0 := by
    unfold Growth.path intervalRootedProb
    have h2 : 2 ≤ 2 ^ d.1 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d.1 := Nat.pow_le_pow_right (by norm_num) hd
    have hedge_zero : ∀ (e : ℕ) (he : e < 2 ^ d.1 - 1),
        (g.orb d.1 ℓ z ⟨e, by omega⟩ ∉ D_fin ∨ g.orb d.1 ℓ z ⟨e + 1, by omega⟩ ∉ D_fin) →
        (if e < i.1 then g.revEdge d.1 ℓ z e else g.fwdEdge d.1 ℓ z e) = 0 := by
      intro e he hbad
      let k := (ℓ ⟨e, he⟩).1
      let x := g.orb d.1 ℓ z ⟨e, by omega⟩
      let y := g.orb d.1 ℓ z ⟨e + 1, by omega⟩
      have hxy : omelyanMacro (maskedForce D_pos gradU) invMass h lam k x = y := rfl
      have hyx : omelyanMacro (maskedForce D_pos gradU) invMass h lam k (Verlet.flip y) =
          Verlet.flip x := by
        rw [← hxy]
        have hr := omelyanStep_iterate_reversible (maskedForce D_pos gradU) invMass
          (h / (2 : ℝ) ^ k) lam (2 ^ k) x
        rw [← Verlet.flip_flip (omelyanMacro _ invMass h lam k
          (Verlet.flip (omelyanMacro _ invMass h lam k x)))]
        exact congrArg Verlet.flip hr
      have hnone_x : g.t k x = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hs
        have hrun : ∀ m ≤ 2 ^ k,
            (omelyanMicro (maskedForce D_pos gradU) invMass h lam k)^[m] x ∈ D_fin :=
          ((omelyanRun_isSome_iff _ _ _ _ _ _ _ _).mp
            (by simpa [g, omelyanGrowth, omelyanTrials] using hs)).1
        rcases hbad with hbx | hby
        · exact hbx (hrun 0 (Nat.zero_le _))
        · exact hby (by change y ∈ D_fin; rw [← hxy]; exact hrun (2 ^ k) le_rfl)
      have hnone_y : g.t k (Verlet.flip y) = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hs
        have hrun : ∀ m ≤ 2 ^ k,
            (omelyanMicro (maskedForce D_pos gradU) invMass h lam k)^[m] (Verlet.flip y) ∈ D_fin :=
          ((omelyanRun_isSome_iff _ _ _ _ _ _ _ _).mp
            (by simpa [g, omelyanGrowth, omelyanTrials] using hs)).1
        rcases hbad with hbx | hby
        · exact hbx ((hDfin_flip x).mp (by rw [← hyx]; exact hrun (2 ^ k) le_rfl))
        · exact hby ((hDfin_flip y).mp (hrun 0 (Nat.zero_le _)))
      by_cases hlt : e < i.1
      · have hflip : g.flip = Verlet.flip := rfl
        simp only [hlt, ↓reduceIte, Growth.revEdge, he, ↓reduceDIte, hflip, skipMass]
        change (if (g.t k (Verlet.flip y)).isSome then _ else 0) = 0
        simp [hnone_y]
      · simp only [hlt, ↓reduceIte, Growth.fwdEdge, he, ↓reduceDIte, skipMass]
        change (if (g.t k x).isSome then _ else 0) = 0
        simp [hnone_x]
    by_cases hv : v.1 < 2 ^ d.1 - 1
    · exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hv⟩)
        (hedge_zero v.1 hv (Or.inl (by simpa using hout)))
    · have hv_eq : v.1 = 2 ^ d.1 - 1 := by have := v.2; omega
      have he : 2 ^ d.1 - 2 < 2 ^ d.1 - 1 := by omega
      have hv' : (⟨(2 ^ d.1 - 2) + 1, by omega⟩ : Root d.1) = v := by ext; dsimp; omega
      exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨Nat.zero_le _, he⟩)
        (hedge_zero (2 ^ d.1 - 2) he (Or.inr (by simpa [hv'] using hout)))
  simp [omelyanStopped, Growth.toStopped, Growth.gen, g, hpath0]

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
  intro g hp
  have hs : (g.t k x).isSome := by
    by_contra hn
    simp [skipMass, hn] at hp
  have law := omelyanLaw K δ D_pos hDpos D_fin hDfin hflip U hU gradU hgrad invMass h lam
  obtain ⟨⟨y, e⟩, hy⟩ := Option.isSome_iff_exists.mp hs
  have hyx : y = g.flip (g.step k x) := by
    have hy' := hy
    simp only [g, omelyanGrowth, omelyanTrials, Option.map_eq_some_iff, Prod.mk.injEq,
      omelyanRun_eq_some] at hy'
    obtain ⟨w, ⟨hw, _⟩, rfl, _⟩ := hy'
    rw [← hw]
    rfl
  subst hyx
  exact ⟨e, hy, law.inverse k (Nat.le_of_lt_succ k.2) _ _ _ hy⟩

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
  intro g hreach hstop hfwd hrev
  refine g.exp_logWeight_eq_wt_ratio d ℓ z s i hreach hstop ?_ hfwd hrev
  intro e he
  exact omelyan_edge_trials D K δ maxDeltaH D_pos hDpos D_fin hDfin hflip U hU gradU hgrad
    invMass h lam (ℓ ⟨e, he⟩) (g.orb d.1 ℓ z ⟨e, by omega⟩) (hfwd e he)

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
  unfold gaussMomentumNormConst
  have hdet : 0 < invMass.det := posDef_det_pos_of_ldl invMass hpos
  exact mul_pos (Real.sqrt_pos.mpr hdet) (Real.rpow_pos_of_pos (by positivity) _)

theorem measurable_gaussMomentumDensity (invMass : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (gaussMomentumDensity invMass) := by
  unfold gaussMomentumDensity
  have hmul : Measurable fun p : Fin n → ℝ => invMass *ᵥ p :=
    (Matrix.mulVecLin invMass).continuous_of_finiteDimensional.measurable
  have hquad : Measurable fun p : Fin n → ℝ => p ⬝ᵥ (invMass *ᵥ p) := by
    unfold dotProduct
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hmul)
  exact measurable_const.mul ((measurable_const.mul hquad).neg.exp)

/-- Exact partition function of the multivariate correlated Gaussian kinetic energy for ANY
`invMass.PosDef`: `∫ exp(-½ pᵀ M⁻¹ p) dp = (2π)^(n/2) / √(det M⁻¹)`, proved via unit-lower-
triangular LDL factorization (`SpdLdlGram.exists_unitriangular_ldl_factorization`) and linear
change of variables (`Measure.map_linearMap_addHaar_eq_smul_addHaar`). -/
theorem lintegral_exp_neg_half_quad {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) =
    ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt invMass.det) := by
  obtain ⟨L, D, _, _, hLdet, hDpos, hfac, hdet, hdet_pos⟩ :=
    exists_unitriangular_ldl_factorization invMass hpos
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (D i)) * Lᵀ
  have hSdet_eq : S.det = Real.sqrt invMass.det := by
    have hprod_pos : 0 < ∏ i : Fin n, Real.sqrt (D i) :=
      Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hDpos i)
    have hprod_sq : (∏ i : Fin n, Real.sqrt (D i)) ^ 2 = invMass.det := by
      rw [← Finset.prod_pow, hdet]
      refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hDpos i).le
    have hSdet : S.det = ∏ i : Fin n, Real.sqrt (D i) := by
      simp only [S, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, hLdet, mul_one]
    rw [hSdet, ← hprod_sq, Real.sqrt_sq hprod_pos.le]
  have hSdet_pos : 0 < S.det := by
    rw [hSdet_eq]
    exact Real.sqrt_pos.mpr hdet_pos
  have hlin_det : S.mulVecLin.det ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    exact hSdet_pos.ne'
  have hquad : ∀ p : Fin n → ℝ, p ⬝ᵥ (invMass *ᵥ p) = sqn (S.mulVecLin p) := by
    intro p
    rw [hfac, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simp only [sqn, dotProduct, S, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (D i) ^ 2 = D i := Real.sq_sqrt (hDpos i).le
    calc
      (Lᵀ *ᵥ p) i * (D i * (Lᵀ *ᵥ p) i) = D i * (Lᵀ *ᵥ p) i ^ 2 := by ring
      _ = Real.sqrt (D i) ^ 2 * (Lᵀ *ᵥ p) i ^ 2 := by rw [hsq]
      _ = (Real.sqrt (D i) * (Lᵀ *ᵥ p) i) ^ 2 := by ring
  have hg_meas : Measurable fun u : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * sqn u))) :=
    (measurable_const.mul (Normalization.continuous_sqn n).measurable).neg.exp.ennreal_ofReal
  have hS_meas : Measurable (S.mulVecLin : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (LinearMap.continuous_of_finiteDimensional S.mulVecLin).measurable
  simp_rw [hquad]
  rw [← lintegral_map hg_meas hS_meas,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ)) hlin_det,
    lintegral_smul_measure, Matrix.det_mulVecLin, hSdet_eq,
    Normalization.lintegral_exp_neg_mul_sqn n (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsqrt_pos : 0 < Real.sqrt invMass.det := Real.sqrt_pos.mpr hdet_pos
  have habs : |(Real.sqrt invMass.det)⁻¹| = (Real.sqrt invMass.det)⁻¹ :=
    abs_of_pos (inv_pos.mpr hsqrt_pos)
  rw [smul_eq_mul, habs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le)]
  congr 1
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  ring

/-- The unnormalized correlated Gaussian momentum partition function is strictly positive and
finite (`0 < Z_p < ⊤`) for every `invMass.PosDef`. -/
theorem lintegral_exp_neg_half_quad_pos_lt_top {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (0 : ℝ≥0∞) < (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) ∧
    (∫⁻ p : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) ∂volume) < ⊤ := by
  rw [lintegral_exp_neg_half_quad hpos]
  have hdet_pos : 0 < invMass.det := posDef_det_pos_of_ldl invMass hpos
  have hval_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt invMass.det :=
    div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hdet_pos)
  exact ⟨ENNReal.ofReal_pos.mpr hval_pos, ENNReal.ofReal_lt_top⟩

/-- Exact unit normalization of `gaussMomentumDensity invMass` for ANY `invMass.PosDef`. -/
theorem lintegral_gaussMomentumDensity {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    (∫⁻ p : Fin n → ℝ, ENNReal.ofReal (gaussMomentumDensity invMass p) ∂volume) = 1 := by
  have hc : 0 < gaussMomentumNormConst invMass := gaussMomentumNormConst_pos hpos
  have hdet_pos : 0 < invMass.det := posDef_det_pos_of_ldl invMass hpos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmeas : Measurable fun p : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) := by
    have hmul : Measurable fun p : Fin n → ℝ => invMass *ᵥ p :=
      (Matrix.mulVecLin invMass).continuous_of_finiteDimensional.measurable
    have hquad : Measurable fun p : Fin n → ℝ => p ⬝ᵥ (invMass *ᵥ p) := by
      unfold dotProduct
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hmul)
    exact (measurable_const.mul hquad).neg.exp.ennreal_ofReal
  have hfactor : ∀ p : Fin n → ℝ,
      ENNReal.ofReal (gaussMomentumDensity invMass p) =
        ENNReal.ofReal (gaussMomentumNormConst invMass) *
          ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))))) := fun p =>
    ENNReal.ofReal_mul hc.le
  simp_rw [hfactor]
  rw [lintegral_const_mul _ hmeas, lintegral_exp_neg_half_quad hpos, ← ENNReal.ofReal_mul hc.le]
  have hone : gaussMomentumNormConst invMass *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt invMass.det) = 1 := by
    unfold gaussMomentumNormConst
    have hsqrt_ne : Real.sqrt invMass.det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    have hrpow_ne : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
    rw [neg_div, Real.rpow_neg h2pi.le]
    field_simp [hsqrt_ne, hrpow_ne]
  rw [hone, ENNReal.ofReal_one]

/-- `gaussMomentumMeasure invMass hpos` is a genuine probability measure (`IsProbabilityMeasure`)
for EVERY symmetric positive definite `invMass`. -/
theorem gaussMomentumMeasure_isProbabilityMeasure {invMass : Matrix (Fin n) (Fin n) ℝ}
    (hpos : invMass.PosDef) :
    IsProbabilityMeasure (gaussMomentumMeasure invMass hpos) := by
  refine ⟨?_⟩
  rw [gaussMomentumMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_gaussMomentumDensity hpos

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
    ∫⁻ z, ENNReal.ofReal (Real.exp (-generalHam U invMass z)) * (g z * s.step f z) ∂volume :=
  (omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
    invMass h lam).toStopped_detailed_balance f g hf hg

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
      s.step :=
  (omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad
    invMass h lam).toStopped_invariant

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
  intro s
  let g := omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam
  refine Stopped.invariant_restrict g.toStopped g.toStopped_q_measurable g.gen_total D_fin hDfin ?_
  intro d l z i j hne
  by_cases hd : 1 ≤ d.1
  · have key : ∀ v, g.point d.1 l v z ∈ D_fin := by
      intro v
      by_contra hv
      exact hne (omelyanStopped_gen_eq_zero_of_outside D K δ maxDeltaH D_pos hDpos D_fin hDfin
        hflip U hU gradU hgrad invMass h lam d hd l z i v hv)
    exact ⟨fun _ => key j, fun _ => key i⟩
  · have h0 : d.1 = 0 := by omega
    have hij : i = j := by
      apply Fin.ext
      have hi := i.2
      have hj := j.2
      simp only [h0, pow_zero] at hi hj
      omega
    rw [hij]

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
  let g := omelyanGrowth D K δ maxDeltaH D_pos hDpos D_fin hDfin U hU gradU hgrad invMass h lam
  have hKkin : Measurable fun p : Fin n → ℝ => (1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p)) := by
    have hmul : Measurable fun p : Fin n → ℝ => invMass *ᵥ p :=
      (Matrix.mulVecLin invMass).continuous_of_finiteDimensional.measurable
    have hquad : Measurable fun p : Fin n → ℝ => p ⬝ᵥ (invMass *ᵥ p) := by
      unfold dotProduct
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hmul)
    exact measurable_const.mul hquad
  exact stopped_marginal_invariant_of_separable g.toStopped g.toStopped_q_measurable g.gen_total
    U hU (fun p => (1 / 2 : ℝ) * (p ⬝ᵥ (invMass *ᵥ p))) hKkin (fun _ => rfl)
    (gaussMomentumNormConst invMass) (gaussMomentumNormConst_pos hpos)
    (gaussMomentumMeasure invMass hpos) rfl (lintegral_gaussMomentumDensity hpos)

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
  classical
  intro s f hf
  have hS : ∀ d l z i j, s.gen d l z i ≠ 0 →
      ((s.point d l i z).1 ∈ D_pos ↔ (s.point d l j z).1 ∈ D_pos) := by
    intro d l z i j hne
    by_cases hd : 1 ≤ d.1
    · have key : ∀ v, (s.point d l v z).1 ∈ D_pos := by
        intro v
        refine hsub _ ?_
        by_contra hv
        exact hne (omelyanStopped_gen_eq_zero_of_outside D K δ maxDeltaH D_pos hDpos D_fin hDfin
          hflip U hU gradU hgrad invMass h lam d hd l z i v hv)
      exact ⟨fun _ => key j, fun _ => key i⟩
    · have hij : i = j := by
        apply Fin.ext
        have hi := i.2
        have hj := j.2
        have h0 : d.1 = 0 := by omega
        simp only [h0, pow_zero] at hi hj
        omega
      rw [hij]
  have hin : ∀ q ∈ D_pos, ∀ p, s.step (fun qp => D_pos.indicator f qp.1) (q, p) =
      s.step (fun qp => f qp.1) (q, p) := by
    intro q hq p
    unfold Stopped.step
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hg : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm (q, p)) a.2.2.1 = 0
    · simp [Stopped.q, hg]
    · have h1 : (s.T a (q, p)).1 ∈ D_pos :=
        (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hg).mp (by simpa using hq)
      dsimp only
      rw [Set.indicator_of_mem h1]
  have hout : ∀ q ∉ D_pos, ∀ p, s.step (fun qp => D_pos.indicator f qp.1) (q, p) = 0 := by
    intro q hq p
    unfold Stopped.step
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hg : s.gen a.1 a.2.1 ((s.point a.1 a.2.1 a.2.2.1).symm (q, p)) a.2.2.1 = 0
    · simp [Stopped.q, hg]
    · have h1 : (s.T a (q, p)).1 ∉ D_pos :=
        (hS a.1 a.2.1 _ a.2.2.1 a.2.2.2 hg).not.mp (by simpa using hq)
      dsimp only
      rw [Set.indicator_of_notMem h1, mul_zero]
  have hbase := omelyan_general_stopped_marginal_invariant D K δ maxDeltaH D_pos hDpos D_fin hDfin
    U hU gradU hgrad invMass hpos h lam (D_pos.indicator f) (hf.indicator hDpos)
  rw [lintegral_indicator hDpos] at hbase
  rw [← hbase, ← lintegral_indicator hDpos]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ D_pos
  · rw [Set.indicator_of_mem hq]
    exact lintegral_congr fun p => (hin q hq p).symm
  · rw [Set.indicator_of_notMem hq]
    unfold nutsMarginalExpect
    rw [lintegral_congr (hout q hq), lintegral_zero]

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
  intro invMass hpos lam D_pos D_fin U gradU hDpos hDfin hU s d1 ℓ0 r0 r1 a z₀
  have hoff : invMass 0 1 ≠ 0 := witness_2x2_spd_ldl.2.1
  have hlam0 : lam ≠ 0 := by norm_num [lam]
  have hlamHalf : lam ≠ 1 / 2 := by norm_num [lam]
  have hprob : IsProbabilityMeasure (gaussMomentumMeasure invMass hpos) :=
    gaussMomentumMeasure_isProbabilityMeasure hpos
  have hflip : ∀ z : Verlet.Phase (Fin 2), Verlet.flip z ∈ D_fin ↔ z ∈ D_fin :=
    fun z => by simp [D_fin, Verlet.flip]
  have hsub : ∀ z ∈ D_fin, z.1 ∈ D_pos := fun z hz => hz
  have hinv := omelyan_general_stopped_marginal_invariant_restrict 1 1 (1 / 4) 1
    D_pos hDpos D_fin hDfin hflip hsub U hU gradU measurable_id invMass hpos (1 / 2) lam
  -- Compute exact Stage-2 midpoint and Stage-5 endpoint for level `k = 0` (`eps = 1/2`):
  let F := maskedForce D_pos gradU
  have hq0_mem : z₀.1 ∈ D_pos := by norm_num [D_pos, z₀]
  have hF0 : F z₀.1 = ![0, 0] := by
    ext i
    fin_cases i <;> simp only [F, maskedForce, hq0_mem, ↓reduceIte, gradU, z₀, Pi.neg_apply] <;>
      norm_num
  have hmid : omelyanMidpoint F invMass (1 / 2) lam z₀ = (![1, 1 / 2], ![1, 0]) := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i)
    · simp only [omelyanMidpoint, generalDrift, Verlet.kick, hF0, invMass, z₀,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [omelyanMidpoint, generalDrift, Verlet.kick, hF0, invMass, z₀,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [omelyanMidpoint, generalDrift, Verlet.kick, hF0, z₀,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
    · simp only [omelyanMidpoint, generalDrift, Verlet.kick, hF0, z₀,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
  have hmid_mem : (omelyanMidpoint (maskedForce D_pos gradU) invMass (1 / 2) lam z₀).1 ∈
      midGuard D_pos lam := by
    refine Or.inr ?_
    change (omelyanMidpoint F invMass (1 / 2) lam z₀).1 ∈ D_pos
    rw [hmid]; norm_num [D_pos]
  let q_mid : Fin 2 → ℝ := ![1, 1 / 2]
  have hqmid_mem : q_mid ∈ D_pos := by norm_num [D_pos, q_mid]
  have hFmid : F q_mid = ![-1, -1 / 2] := by
    ext i
    fin_cases i <;>
      simp only [F, maskedForce, hqmid_mem, ↓reduceIte, gradU, q_mid, Pi.neg_apply] <;>
      norm_num
  let p₂ : Fin 2 → ℝ := ![693 / 1000, -307 / 2000]
  have hkick2 : Verlet.kick F ((1 - 2 * lam) * (1 / 2)) (q_mid, ![1, 0]) = (q_mid, p₂) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;>
      simp only [Verlet.kick, hFmid, lam, p₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  let q₁ : Fin 2 → ℝ := ![6465 / 4000, 5237 / 8000]
  have hdrift2 : generalDrift invMass ((1 / 2) / 2) (q_mid, p₂) = (q₁, p₂) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;>
      simp only [generalDrift, invMass, q_mid, p₂, q₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hq1_mem : q₁ ∈ D_pos := by norm_num [D_pos, q₁]
  have hF1 : F q₁ = ![-6465 / 4000, -5237 / 8000] := by
    ext i
    fin_cases i <;>
      simp only [F, maskedForce, hq1_mem, ↓reduceIte, gradU, q₁, Pi.neg_apply] <;>
      norm_num
  let p₃ : Fin 2 → ℝ := ![4296255 / 8000000, -3466741 / 16000000]
  have hkick3 : Verlet.kick F (lam * (1 / 2)) (q₁, p₂) = (q₁, p₃) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;>
      simp only [Verlet.kick, hF1, lam, p₂, p₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  let z₁ : Verlet.Phase (Fin 2) := (q₁, p₃)
  have hstep : omelyanStep F invMass (1 / 2) lam z₀ = z₁ := by
    change Verlet.kick F (lam * (1 / 2))
      (generalDrift invMass ((1 / 2) / 2)
        (Verlet.kick F ((1 - 2 * lam) * (1 / 2))
          (omelyanMidpoint F invMass (1 / 2) lam z₀))) = z₁
    rw [hmid, hkick2, hdrift2, hkick3]
  have hmacro : omelyanMacro F invMass (1 / 2) lam 0 z₀ = z₁ := by
    simp only [omelyanMacro, omelyanMicro, pow_zero, div_one, Function.iterate_one]
    exact hstep
  have hT_eq : s.T a z₀ = z₁ := hmacro
  have hT_ne : s.T a z₀ ≠ z₀ := by
    rw [hT_eq]
    intro heq
    have h0 := congrFun (congrArg Prod.fst heq) 0
    norm_num [z₁, q₁, z₀] at h0
  -- Verify level-0 trial succeeds both forward and backward, so `skipMass > 0` on both ends:
  let t := omelyanTrials D_pos D_fin U gradU invMass (1 / 2) lam
  have hz0_fin : z₀ ∈ D_fin := by norm_num [D_fin, z₀]
  have hz1_fin : z₁ ∈ D_fin := by norm_num [D_fin, z₁, q₁]
  have ht0_some : t 0 z₀ = some (Verlet.flip z₁,
      |generalHam U invMass z₁ - generalHam U invMass z₀|) := by
    simp only [t, omelyanTrials, pow_zero, div_one, omelyanRun, hz0_fin, hmid_mem, and_self,
      ↓reduceIte]
    change (if omelyanStep F invMass (1 / 2) lam z₀ ∈ D_fin then
      some (omelyanStep F invMass (1 / 2) lam z₀) else none).map _ = _
    rw [hstep]
    simp [hz1_fin]
  have hlaw := omelyanLaw 1 (1 / 4) D_pos hDpos D_fin hDfin hflip U hU gradU measurable_id
    invMass (1 / 2) lam
  have ht0_back : t 0 (Verlet.flip z₁) = some (z₀,
      |generalHam U invMass z₁ - generalHam U invMass z₀|) :=
    hlaw.inverse 0 (Nat.zero_le 1) z₀ (Verlet.flip z₁) _ ht0_some
  have hskip0_pos : 0 < skipMass 1 (1 / 4) t 0 z₀ := by
    simp only [skipMass, ht0_some, Option.isSome_some, ↓reduceIte, walnutsLevelProb,
      Nat.zero_lt_one, Finset.range_zero, Finset.prod_empty, mul_one, acc, pAcc]
    exact walnutsSoftAccept_pos _ _
  have hskip1_pos : 0 < skipMass 1 (1 / 4) t 0 (Verlet.flip z₁) := by
    simp only [skipMass, ht0_back, Option.isSome_some, ↓reduceIte, walnutsLevelProb,
      Nat.zero_lt_one, Finset.range_zero, Finset.prod_empty, mul_one, acc, pAcc]
    exact walnutsSoftAccept_pos _ _
  -- Check energy conservation `|H(z₁) - H(z₀)| ≤ 1`:
  have hH0 : generalHam U invMass z₀ = 2 := by
    simp [generalHam, U, invMass, z₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hHdiff : |generalHam U invMass z₁ - generalHam U invMass z₀| ≤ 1 := by
    rw [hH0]
    simp only [generalHam, U, invMass, z₁, q₁, p₃, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  -- Verify `reach`, `gen > 0`, and `q > 0`:
  let g := omelyanGrowth 1 1 (1 / 4) 1 D_pos hDpos D_fin hDfin U hU gradU measurable_id
    invMass (1 / 2) lam
  have horb0 : g.orb 1 ℓ0 z₀ r0 = z₀ := rfl
  have horb1 : g.orb 1 ℓ0 z₀ r1 = z₁ := hmacro
  have hreach : g.reach 1 (g.orb 1 ℓ0 z₀) := by
    have hbounds := abs_le.mp hHdiff
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro i j
      have hi : i = r0 ∨ i = r1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hj : j = r0 ∨ j = r1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> dsimp only
      · rw [horb0]; norm_num
      · rw [horb0, horb1]; linarith
      · rw [horb0, horb1]; linarith
      · rw [horb1]; norm_num
    · intro i hi
      have hi0 : i = 0 := by norm_num at hi; omega
      subst hi0
      change |generalHam U invMass (g.orb 1 ℓ0 z₀ r1) -
        generalHam U invMass (g.orb 1 ℓ0 z₀ r0)| ≤ 1
      rw [horb0, horb1]
      exact hHdiff
  have hpath0_pos : 0 < g.path 1 ℓ0 z₀ r0 := by
    unfold Growth.path intervalRootedProb
    simp only [pow_one, Nat.reduceSub, Nat.Ico_succ_singleton, Finset.prod_singleton,
      r0, lt_irrefl, ↓reduceIte, Growth.fwdEdge, Nat.zero_lt_one, ↓reduceDIte]
    exact hskip0_pos
  have hpath1_pos : 0 < g.path 1 ℓ0 z₀ r1 := by
    unfold Growth.path intervalRootedProb
    simp only [pow_one, Nat.reduceSub, Nat.Ico_succ_singleton, Finset.prod_singleton,
      r1, Nat.zero_lt_one, ↓reduceIte, Growth.revEdge, ↓reduceDIte]
    change 0 < skipMass 1 (1 / 4) t 0 (Verlet.flip (g.orb 1 ℓ0 z₀ r1))
    rw [horb1]
    exact hskip1_pos
  have hgen0_pos : 0 < s.gen d1 ℓ0 z₀ r0 := by
    change 0 < g.gen d1 ℓ0 z₀ r0
    unfold Growth.gen Growth.stopProb
    simp only [d1, ↓reduceIte, pow_one, mul_one, hreach]
    positivity
  have hgen1_pos : 0 < s.gen d1 ℓ0 z₀ r1 := by
    change 0 < g.gen d1 ℓ0 z₀ r1
    unfold Growth.gen Growth.stopProb
    simp only [d1, ↓reduceIte, pow_one, mul_one, hreach]
    positivity
  have hwt0 : 0 < g.toStopped.wt d1 ℓ0 z₀ r0 :=
    mul_pos (Real.exp_pos _) hgen0_pos
  have hwt1 : 0 < g.toStopped.wt d1 ℓ0 z₀ r1 :=
    mul_pos (Real.exp_pos _) hgen1_pos
  have hsel_pos : ∀ {A : Type} (O : Root 1 → A) (w : Root 1 → ℝ), 0 < w r0 → 0 < w r1 →
      0 < nutsDoublingKernel (fun _ _ => True) (fun _ _ _ => True) 1 O w r0 r1 := by
    intro A O w hw0 hw1
    have hsum0 : (∑ k : Fin (2 ^ 0), w ⟨k.1, by omega⟩) = w r0 :=
      Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0)) (fun k hk =>
        (hk (Fin.ext (by have := k.2; norm_num at this; omega))).elim)
    have hsum1 : (∑ k : Fin (2 ^ 0), w ⟨1 + k.1, by omega⟩) = w r1 :=
      Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (2 ^ 0)) (fun k hk =>
        (hk (Fin.ext (by have := k.2; norm_num at this; omega))).elim)
    unfold nutsDoublingKernel
    simp only [r0, r1, pow_zero, Nat.zero_lt_one, ↓reduceDIte, lt_irrefl, and_self, ↓reduceIte,
      Nat.sub_self]
    rw [hsum0, hsum1]
    have hr1 : w ⟨1 + 0, by decide⟩ = w r1 := rfl
    rw [hr1, div_self hw1.ne', mul_one]
    exact lt_min zero_lt_one (div_pos hw1 hw0)
  have hq_pos : 0 < s.q a z₀ :=
    mul_pos hgen0_pos (hsel_pos (fun i => g.point 1 ℓ0 i z₀) (g.toStopped.wt d1 ℓ0 z₀) hwt0 hwt1)
  exact ⟨hpos, hoff, hlam0, hlamHalf, hprob, hinv, hgen0_pos, hq_pos, hT_ne⟩

end HeadlineTheorems

end Cascade.SkippingWalnutsGeneralMetric

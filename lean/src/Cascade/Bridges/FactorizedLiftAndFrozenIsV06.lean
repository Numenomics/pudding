import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 — Exact Conditional Lift, Frozen Dependent IS, and Factorized Random Lift

Formalizes Theorems 1, 3, and 4 from GPT-6.3 Astra's Cascade v0.6 mathematical specification:

1. **Exact Conditional Lift Preserves TV & KL (Astra Theorem 1)**:
   - For any shared Markov conditional lift kernel `K : U → Z → ℝ` (`0 ≤ K`, `∑ z, K u z = 1`),
     `lift P_U K (u, z) := P_U u * K u z` preserves nonnegativity, exact core marginals, and total
     mass `1`.
   - `lift_preserves_tv`: exact total variation preservation `tv (lift P_U K) (lift Q_U K) = tv P_U Q_U`.
   - `lift_preserves_kl` / `lift_preserves_kl_reverse`: exact KL preservation in both directions
     under shared conditional lifting (assuming absolute continuity).
   - `gaussian_1d_marginal_exact` and `gaussian_diag_product_marginal_exact`: measure-theoretic
     continuous 1D and diagonal `Fin b → ℝ` Gaussian fiber elimination via Mathlib's
     `integral_gaussian`, plus the log-marginal formula `gaussian_diag_log_marginal_exact`.

2. **Frozen Random Proposal with Dependent Production & SNIS MSE/Bias Bounds (Astra Theorem 3)**:
   - `frozen_dependent_unnormalized_unbiased_cond`: given a frozen pilot proposal `q` and a
     **dependent** production batch of size `N ≥ 1` whose only assumption is that every coordinate
     marginal equals `q`, the unnormalized IS estimator is exactly unbiased.
   - `frozen_dependent_unnormalized_unbiased_tower`: averaging over any pilot law `ν` preserves
     exact unbiasedness (both iterated and joint forms).
   - `snis_mse_bound` and `snis_bias_bound` (and combined `snis_mse_and_bias_bounds`): Astra §2.3(5)
     denominator-split MSE bound `E[Δ²] ≤ v_C / (1 - a)² + 4 H² v_B / a²` and Cauchy–Schwarz bias
     bound `|E[Δ]| ≤ √(E[Δ²] · v_B)`.

3. **Exact Factorized Random Lift & Exact Product Relative Variance (Astra Theorem 4)**:
   - `blockPoolEst_mul_selProb`: exact algebraic cancellation of selection denominators, including
     zero-sum fallback pools.
   - `factorized_lift_single_block_unbiased`: exact single-block unbiasedness under arbitrary
     (possibly dependent) candidate pools with coordinate marginal `r j`.
   - `factorized_lift_multi_block_unbiased_cond` and `factorized_lift_multi_block_unbiased_joint`:
     exact multi-block conditional and joint unbiasedness across `J` independent blocks with
     independent per-block proportional selections and outer core reweighting.
   - `single_block_second_moment_iid` and `factorized_lift_exact_product_rel_var`: exact
     product relative variance identity `∏ j (1 + v j / K j) - 1` under i.i.d. draws within blocks.
   - `blockRelVar_nonneg` and `factorized_lift_log_budget`: sufficient log budget corollary
     `∑ j, v j / K j ≤ log (1 + V) → ∏ j (1 + v j / K j) - 1 ≤ V`.
-/

namespace Cascade.Bridges.FactorizedLiftAndFrozenIsV06

open scoped BigOperators
open MeasureTheory

/-! ## Helper: Finite Expectation -/

/-- Weighted expectation on a finite space. -/
def expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

/-! ## 1. Exact Conditional Lift Preserves TV & KL (Astra Theorem 1) -/

section ConditionalLift

variable {U Z : Type*} [Fintype U] [Fintype Z]

/-- Lift a core law `P_U : U → ℝ` through a conditional kernel `K : U → Z → ℝ`. -/
def lift (P_U : U → ℝ) (K : U → Z → ℝ) (p : U × Z) : ℝ :=
  P_U p.1 * K p.1 p.2

/-- Total variation distance on a finite space. -/
noncomputable def tv {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x : α, |P x - Q x|

/-- KL divergence `∑ x, P x * log (P x / Q x)` on a finite space. -/
noncomputable def kl {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ x : α, P x * Real.log (P x / Q x)

omit [Fintype U] [Fintype Z] in
/-- Lifting preserves nonnegativity. -/
theorem lift_nonneg (P_U : U → ℝ) (K : U → Z → ℝ)
    (hP : ∀ u, 0 ≤ P_U u) (hK : ∀ u z, 0 ≤ K u z) (p : U × Z) :
    0 ≤ lift P_U K p :=
  mul_nonneg (hP p.1) (hK p.1 p.2)

omit [Fintype U] in
/-- Marginalizing out the lifted fiber recovers the exact core law. -/
theorem lift_marginal_eq (P_U : U → ℝ) (K : U → Z → ℝ)
    (hK_sum : ∀ u, ∑ z : Z, K u z = 1) (u : U) :
    ∑ z : Z, lift P_U K (u, z) = P_U u := by
  simp only [lift, ← Finset.mul_sum, hK_sum u, mul_one]

/-- Lifting a normalized core law by a Markov kernel yields a normalized joint law. -/
theorem lift_sum_one (P_U : U → ℝ) (K : U → Z → ℝ)
    (hP_sum : ∑ u : U, P_U u = 1) (hK_sum : ∀ u, ∑ z : Z, K u z = 1) :
    ∑ p : U × Z, lift P_U K p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [lift_marginal_eq P_U K hK_sum]
  exact hP_sum

/-- Shared Markov conditional lifting preserves total variation distance exactly. -/
theorem lift_preserves_tv (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1) :
    tv (lift P_U K) (lift Q_U K) = tv P_U Q_U := by
  unfold tv lift
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    ∑ z : Z, |P_U u * K u z - Q_U u * K u z|
        = ∑ z : Z, |(P_U u - Q_U u) * K u z| := by
            refine Finset.sum_congr rfl fun z _ => by ring_nf
    _ = ∑ z : Z, |P_U u - Q_U u| * K u z := by
            refine Finset.sum_congr rfl fun z _ => by
              rw [abs_mul, abs_of_nonneg (hK u z)]
    _ = |P_U u - Q_U u| * ∑ z : Z, K u z := by rw [← Finset.mul_sum]
    _ = |P_U u - Q_U u| := by rw [hK_sum u, mul_one]

/-- Shared Markov conditional lifting preserves KL divergence exactly under absolute continuity. -/
theorem lift_preserves_kl (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (_hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1)
    (_h_ac : ∀ u, Q_U u = 0 → P_U u = 0) :
    kl (lift P_U K) (lift Q_U K) = kl P_U Q_U := by
  unfold kl lift
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    ∑ z : Z, P_U u * K u z * Real.log (P_U u * K u z / (Q_U u * K u z))
        = ∑ z : Z, K u z * (P_U u * Real.log (P_U u / Q_U u)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : K u z = 0
            · simp [hz]
            · rw [mul_div_mul_right (P_U u) (Q_U u) hz]
              ring
    _ = (∑ z : Z, K u z) * (P_U u * Real.log (P_U u / Q_U u)) := by
            rw [← Finset.sum_mul]
    _ = P_U u * Real.log (P_U u / Q_U u) := by
            rw [hK_sum u, one_mul]

/-- Shared Markov conditional lifting preserves reverse KL divergence `KL(Q ‖ P)` exactly. -/
theorem lift_preserves_kl_reverse (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1)
    (h_ac_rev : ∀ u, P_U u = 0 → Q_U u = 0) :
    kl (lift Q_U K) (lift P_U K) = kl Q_U P_U :=
  lift_preserves_kl Q_U P_U K hK hK_sum h_ac_rev

end ConditionalLift

/-! ### Measure-Theoretic Continuous Gaussian Fiber Elimination -/

/-- Exact 1D Gaussian fiber integral:
`∫ z : ℝ, exp (c - (1/2) * h * (z - μ)²) = exp c * √(2π / h)` for `h > 0`. -/
theorem gaussian_1d_marginal_exact {h : ℝ} (hh : 0 < h) (c μ : ℝ) :
    ∫ z : ℝ, Real.exp (c - (1 / 2) * h * (z - μ) ^ 2) =
      Real.exp c * Real.sqrt (2 * Real.pi / h) := by
  have h_rewrite : (fun z : ℝ => Real.exp (c - (1 / 2) * h * (z - μ) ^ 2)) =
      (fun z : ℝ => Real.exp c * Real.exp (-(h / 2) * (z - μ) ^ 2)) := by
    ext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_rewrite, MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(h / 2) * z ^ 2)) μ]
  rw [integral_gaussian (h / 2)]
  congr 1
  field_simp [hh.ne']

/-- Exact diagonal product Gaussian fiber integral over `Fin b → ℝ`. -/
theorem gaussian_diag_product_marginal_exact {b : ℕ} (h : Fin b → ℝ)
    (hh : ∀ i, 0 < h i) (c : ℝ) (μ : Fin b → ℝ) :
    ∫ z : Fin b → ℝ, Real.exp (c - (1 / 2) * ∑ i : Fin b, h i * (z i - μ i) ^ 2) =
      Real.exp c * ∏ i : Fin b, Real.sqrt (2 * Real.pi / h i) := by
  have h_factor :
      (fun z : Fin b → ℝ => Real.exp (c - (1 / 2) * ∑ i : Fin b, h i * (z i - μ i) ^ 2)) =
      (fun z : Fin b → ℝ => Real.exp c * ∏ i : Fin b, Real.exp (-(h i / 2) * (z i - μ i) ^ 2)) := by
    ext z
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum]
    have : ∑ i : Fin b, -(h i / 2) * (z i - μ i) ^ 2 =
        -(∑ i : Fin b, (1 / 2) * (h i * (z i - μ i) ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  rw [h_factor, MeasureTheory.integral_const_mul]
  congr 1
  have h_prod :
      ∫ z : Fin b → ℝ, ∏ i : Fin b, Real.exp (-(h i / 2) * (z i - μ i) ^ 2) =
        ∏ i : Fin b, ∫ x : ℝ, Real.exp (-(h i / 2) * (x - μ i) ^ 2) :=
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun i x => Real.exp (-(h i / 2) * (x - μ i) ^ 2))
  rw [h_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(h i / 2) * x ^ 2)) (μ i)]
  rw [integral_gaussian (h i / 2)]
  congr 1
  field_simp [(hh i).ne']

/-- Log-marginal formula for a diagonal Gaussian fiber `Fin b → ℝ`, matching Astra §1.1. -/
theorem gaussian_diag_log_marginal_exact {b : ℕ} (h : Fin b → ℝ)
    (hh : ∀ i, 0 < h i) (c : ℝ) (μ : Fin b → ℝ) :
    Real.log (∫ z : Fin b → ℝ, Real.exp (c - (1 / 2) * ∑ i : Fin b, h i * (z i - μ i) ^ 2)) =
      c + (b : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2) * ∑ i : Fin b, Real.log (h i) := by
  rw [gaussian_diag_product_marginal_exact h hh c μ]
  have h_sqrt_pos : ∀ i : Fin b, 0 < Real.sqrt (2 * Real.pi / h i) := fun i =>
    Real.sqrt_pos.mpr (div_pos (by positivity) (hh i))
  have h_prod_ne : (∏ i : Fin b, Real.sqrt (2 * Real.pi / h i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (h_sqrt_pos i).ne')
  rw [Real.log_mul (Real.exp_pos c).ne' h_prod_ne, Real.log_exp]
  rw [Real.log_prod (fun i _ => (h_sqrt_pos i).ne')]
  have h_term : ∀ i : Fin b,
      Real.log (Real.sqrt (2 * Real.pi / h i)) =
        (1 / 2) * (Real.log (2 * Real.pi) - Real.log (h i)) := fun i => by
    rw [Real.log_sqrt (div_nonneg (by positivity) (hh i).le)]
    rw [Real.log_div (by positivity) (hh i).ne']
    ring
  simp_rw [h_term]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## 2. Frozen Random Proposal with Dependent Production & SNIS Bounds (Astra Theorem 3) -/

section FrozenDependentIS

/-- Unnormalized importance sampling batch estimator on `N` draws. -/
noncomputable def condUnnormEst {X Ω : Type*} {N : ℕ}
    (γ q : X → ℝ) (X_draw : Fin N → Ω → X) (h : X → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)

/-- Conditional unbiasedness for a **dependent** production batch whose coordinate marginals
all equal the frozen proposal `q`. No independence across `i : Fin N` is assumed. -/
theorem frozen_dependent_unnormalized_unbiased_cond {X Ω : Type*}
    [Fintype X] [DecidableEq X] [Fintype Ω]
    {N : ℕ} (hN : 0 < N) (γ q : X → ℝ) (hq : ∀ x, 0 < q x)
    (ρ : Ω → ℝ) (X_draw : Fin N → Ω → X)
    (h_marg : ∀ (i : Fin N) (x : X),
      ∑ ω : Ω with X_draw i ω = x, ρ ω = q x)
    (h : X → ℝ) :
    expect ρ (condUnnormEst γ q X_draw h) = ∑ x : X, γ x * h x := by
  classical
  unfold expect condUnnormEst
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ∑ ω : Ω, ρ ω * ((1 / (N : ℝ)) * ∑ i : Fin N, (γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω))
        = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ ω : Ω, ρ ω * ((γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)) := by
            simp_rw [← mul_assoc, mul_comm (ρ _) (1 / (N : ℝ)), mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ x : X, γ x * h x := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have h_fiber :
                ∑ ω : Ω, ρ ω * ((γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)) =
                  ∑ x : X, ∑ ω : Ω with X_draw i ω = x,
                    ρ ω * ((γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)) := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := X_draw i) (fun _ _ => Finset.mem_univ _)]
            rw [h_fiber]
            refine Finset.sum_congr rfl fun x _ => ?_
            have h_const :
                ∑ ω : Ω with X_draw i ω = x,
                  ρ ω * ((γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)) =
                (∑ ω : Ω with X_draw i ω = x, ρ ω) * ((γ x / q x) * h x) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω hω => ?_
              rw [Finset.mem_filter] at hω
              rw [hω.2]
            rw [h_const, h_marg i x]
            field_simp [(hq x).ne']
    _ = ∑ x : X, γ x * h x := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_ne]

/-- Tower unbiasedness: averaging over any frozen pilot distribution `ν` preserves exact
unbiasedness even when production batches are arbitrarily dependent within each pilot. -/
theorem frozen_dependent_unnormalized_unbiased_tower {F X Ω : Type*}
    [Fintype F] [Fintype X] [DecidableEq X] [Fintype Ω] {N : ℕ} (hN : 0 < N)
    (ν : F → ℝ) (hν_sum : ∑ f : F, ν f = 1)
    (γ : X → ℝ) (q : F → X → ℝ) (hq : ∀ f x, 0 < q f x)
    (ρ : F → Ω → ℝ) (X_draw : F → Fin N → Ω → X)
    (h_marg : ∀ (f : F) (i : Fin N) (x : X),
      ∑ ω : Ω with X_draw f i ω = x, ρ f ω = q f x)
    (h : X → ℝ) :
    ∑ f : F, ν f * expect (ρ f) (condUnnormEst γ (q f) (X_draw f) h) = ∑ x : X, γ x * h x := by
  have h_inner : ∀ f : F,
      expect (ρ f) (condUnnormEst γ (q f) (X_draw f) h) = ∑ x : X, γ x * h x := fun f =>
    frozen_dependent_unnormalized_unbiased_cond hN γ (q f) (hq f) (ρ f) (X_draw f) (h_marg f) h
  simp_rw [h_inner, ← Finset.sum_mul, hν_sum, one_mul]

/-- Joint-law form of tower unbiasedness over `(pilot, production)` pairs `F × Ω`. -/
theorem frozen_dependent_unnormalized_unbiased_joint {F X Ω : Type*}
    [Fintype F] [Fintype X] [DecidableEq X] [Fintype Ω] {N : ℕ} (hN : 0 < N)
    (ν : F → ℝ) (hν_sum : ∑ f : F, ν f = 1)
    (γ : X → ℝ) (q : F → X → ℝ) (hq : ∀ f x, 0 < q f x)
    (ρ : F → Ω → ℝ) (X_draw : F → Fin N → Ω → X)
    (h_marg : ∀ (f : F) (i : Fin N) (x : X),
      ∑ ω : Ω with X_draw f i ω = x, ρ f ω = q f x)
    (h : X → ℝ) :
    expect (fun p : F × Ω => ν p.1 * ρ p.1 p.2)
      (fun p : F × Ω => condUnnormEst γ (q p.1) (X_draw p.1) h p.2) = ∑ x : X, γ x * h x := by
  unfold expect
  rw [Fintype.sum_prod_type]
  calc
    ∑ f : F, ∑ ω : Ω, (ν f * ρ f ω) * condUnnormEst γ (q f) (X_draw f) h ω
        = ∑ f : F, ν f * ∑ ω : Ω, ρ f ω * condUnnormEst γ (q f) (X_draw f) h ω := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ x : X, γ x * h x :=
          frozen_dependent_unnormalized_unbiased_tower hN ν hν_sum γ q hq ρ X_draw h_marg h

/-! ### SNIS MSE and Bias Bounds (Astra §2.3(5)) -/

/-- Bounded SNIS error `Δ ω = C ω / B ω` when `B ω > 0`, and `Δ_fallback ω` otherwise. -/
noncomputable def snisErr {Ω : Type*} (B C Δ_fallback : Ω → ℝ) (ω : Ω) : ℝ :=
  if 0 < B ω then C ω / B ω else Δ_fallback ω

/-- Astra §2.3(5) SNIS MSE bound via splitting at `B = 1 - a`:
`E[Δ²] ≤ v_C / (1 - a)² + 4 H² v_B / a²`. -/
theorem snis_mse_bound {Ω : Type*} [Fintype Ω]
    (w B C Δ_fallback : Ω → ℝ) (H a : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hH : 0 ≤ H) (ha0 : 0 < a) (ha1 : a < 1)
    (_hB_nn : ∀ ω, 0 ≤ B ω)
    (h_bd : ∀ ω, |snisErr B C Δ_fallback ω| ≤ 2 * H) :
    expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) ≤
      expect w (fun ω => (C ω) ^ 2) / (1 - a) ^ 2 +
        4 * H ^ 2 * expect w (fun ω => (B ω - 1) ^ 2) / a ^ 2 := by
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have h_pt : ∀ ω : Ω,
      (snisErr B C Δ_fallback ω) ^ 2 ≤
        (C ω) ^ 2 / (1 - a) ^ 2 + 4 * H ^ 2 * (B ω - 1) ^ 2 / a ^ 2 := by
    intro ω
    by_cases hbig : 1 - a ≤ B ω
    · have hB_pos : 0 < B ω := lt_of_lt_of_le h1a_pos hbig
      have h_eq : snisErr B C Δ_fallback ω = C ω / B ω := by
        simp [snisErr, hB_pos]
      rw [h_eq, div_pow]
      have hsq : (1 - a) ^ 2 ≤ (B ω) ^ 2 := by nlinarith
      have h1 : (C ω) ^ 2 / (B ω) ^ 2 ≤ (C ω) ^ 2 / (1 - a) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h1a_pos) hsq
      have h2 : 0 ≤ 4 * H ^ 2 * (B ω - 1) ^ 2 / a ^ 2 := by positivity
      linarith
    · push Not at hbig
      have h_gap : a < 1 - B ω := by linarith
      have h_sq_gap : a ^ 2 ≤ (B ω - 1) ^ 2 := by nlinarith
      have h_ratio : 1 ≤ (B ω - 1) ^ 2 / a ^ 2 :=
        (one_le_div (sq_pos_of_pos ha0)).mpr h_sq_gap
      have h_Δ_sq : (snisErr B C Δ_fallback ω) ^ 2 ≤ 4 * H ^ 2 := by
        have habs := h_bd ω
        have hsq : (snisErr B C Δ_fallback ω) ^ 2 ≤ (2 * H) ^ 2 := by
          rw [← sq_abs (snisErr B C Δ_fallback ω)]
          nlinarith [abs_nonneg (snisErr B C Δ_fallback ω)]
        linarith
      have h2 : (snisErr B C Δ_fallback ω) ^ 2 ≤ 4 * H ^ 2 * (B ω - 1) ^ 2 / a ^ 2 := by
        have : 4 * H ^ 2 = 4 * H ^ 2 * 1 := by ring
        calc
          (snisErr B C Δ_fallback ω) ^ 2 ≤ 4 * H ^ 2 * 1 := by linarith
          _ ≤ 4 * H ^ 2 * ((B ω - 1) ^ 2 / a ^ 2) :=
                mul_le_mul_of_nonneg_left h_ratio (by positivity)
          _ = 4 * H ^ 2 * (B ω - 1) ^ 2 / a ^ 2 := by ring
      have h1 : 0 ≤ (C ω) ^ 2 / (1 - a) ^ 2 := by positivity
      linarith
  unfold expect
  calc
    ∑ ω : Ω, w ω * (snisErr B C Δ_fallback ω) ^ 2
        ≤ ∑ ω : Ω, w ω * ((C ω) ^ 2 / (1 - a) ^ 2 + 4 * H ^ 2 * (B ω - 1) ^ 2 / a ^ 2) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h_pt ω) (hw ω)
    _ = (∑ ω : Ω, w ω * (C ω) ^ 2) / (1 - a) ^ 2 +
          4 * H ^ 2 * (∑ ω : Ω, w ω * (B ω - 1) ^ 2) / a ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => by ring
            · rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => by ring

/-- Astra §2.3(5) SNIS bias bound via `E[Δ] = E[Δ (1 - B)]` and Cauchy–Schwarz:
`|E[Δ]| ≤ √(E[Δ²] · v_B)`. -/
theorem snis_bias_bound {Ω : Type*} [Fintype Ω]
    (w B C Δ_fallback : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (h_EC : expect w C = 0)
    (h_mul : ∀ ω, B ω * snisErr B C Δ_fallback ω = C ω) :
    |expect w (snisErr B C Δ_fallback)| ≤
      Real.sqrt (expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) *
        expect w (fun ω => (B ω - 1) ^ 2)) := by
  let Δ := snisErr B C Δ_fallback
  have h_shift : expect w Δ = expect w (fun ω => Δ ω * (1 - B ω)) := by
    unfold expect at h_EC ⊢
    have h_sub :
        ∑ ω : Ω, w ω * (Δ ω * (1 - B ω)) =
          (∑ ω : Ω, w ω * Δ ω) - ∑ ω : Ω, w ω * (B ω * Δ ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [h_sub]
    have h_zero : ∑ ω : Ω, w ω * (B ω * Δ ω) = 0 := by
      simp_rw [show ∀ ω, B ω * Δ ω = C ω from h_mul]
      exact h_EC
    rw [h_zero, sub_zero]
  have h_cs : (expect w Δ) ^ 2 ≤
      expect w (fun ω => (Δ ω) ^ 2) * expect w (fun ω => (B ω - 1) ^ 2) := by
    rw [h_shift]
    unfold expect
    have h_eq1 :
        ∑ ω : Ω, w ω * (Δ ω * (1 - B ω)) =
          ∑ ω : Ω, (Real.sqrt (w ω) * Δ ω) * (Real.sqrt (w ω) * (1 - B ω)) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw ω)
      calc
        w ω * (Δ ω * (1 - B ω)) = (Real.sqrt (w ω) * Real.sqrt (w ω)) * (Δ ω * (1 - B ω)) := by
          rw [hsq]
        _ = (Real.sqrt (w ω) * Δ ω) * (Real.sqrt (w ω) * (1 - B ω)) := by ring
    rw [h_eq1]
    have h_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
      (fun ω => Real.sqrt (w ω) * Δ ω) (fun ω => Real.sqrt (w ω) * (1 - B ω))
    refine h_raw.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw ω)]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw ω)]
      ring
  exact Real.abs_le_sqrt h_cs

/-- Combined SNIS MSE and bias bounds (Astra §2.3(5)) on a finite probability space. -/
theorem snis_mse_and_bias_bounds {Ω : Type*} [Fintype Ω]
    (w B C Δ_fallback : Ω → ℝ) (H a : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (_hw_sum : ∑ ω, w ω = 1)
    (hH : 0 ≤ H) (ha0 : 0 < a) (ha1 : a < 1)
    (hB_nn : ∀ ω, 0 ≤ B ω) (_h_EB : expect w B = 1) (h_EC : expect w C = 0)
    (h_bd : ∀ ω, |snisErr B C Δ_fallback ω| ≤ 2 * H)
    (h_mul : ∀ ω, B ω * snisErr B C Δ_fallback ω = C ω) :
    expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) ≤
        expect w (fun ω => (C ω) ^ 2) / (1 - a) ^ 2 +
          4 * H ^ 2 * expect w (fun ω => (B ω - 1) ^ 2) / a ^ 2 ∧
      |expect w (snisErr B C Δ_fallback)| ≤
        Real.sqrt (expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) *
          expect w (fun ω => (B ω - 1) ^ 2)) :=
  ⟨snis_mse_bound w B C Δ_fallback H a hw hH ha0 ha1 hB_nn h_bd,
   snis_bias_bound w B C Δ_fallback hw h_EC h_mul⟩

end FrozenDependentIS

/-! ## 3. Exact Factorized Random Lift & Exact Product Relative Variance (Astra Theorem 4) -/

section FactorizedLift

variable {J : ℕ} {Z : Fin J → Type*} [∀ j, Fintype (Z j)]

/-- Fiber integral `I j := ∑ z, f j z`. -/
def fiberIntegral (f : (j : Fin J) → Z j → ℝ) (j : Fin J) : ℝ :=
  ∑ z : Z j, f j z

/-- Block importance weight `w j z := f j z / r j z`. -/
noncomputable def blockWeight (f r : (j : Fin J) → Z j → ℝ) (j : Fin J) (z : Z j) : ℝ :=
  f j z / r j z

/-- Block marginal estimate `I_hat j pool := (1 / K j) * ∑ k, w j (pool k)`. -/
noncomputable def blockPoolEst (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (pool : Fin (K j) → Z j) : ℝ :=
  (1 / (K j : ℝ)) * ∑ k : Fin (K j), blockWeight f r j (pool k)

/-- Conditional proportional selection probability with arbitrary fallback on zero-sum pools. -/
noncomputable def selProb (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (fallback : (Fin (K j) → Z j) → Fin (K j) → ℝ)
    (pool : Fin (K j) → Z j) (k : Fin (K j)) : ℝ :=
  let s := ∑ k' : Fin (K j), blockWeight f r j (pool k')
  if s = 0 then fallback pool k else blockWeight f r j (pool k) / s

omit [(j : Fin J) → Fintype (Z j)] in
/-- Algebraic cancellation identity: `I_hat * selProb = (1 / K) * w_k`, including zero-sum pools
when all weights are nonnegative. -/
theorem blockPoolEst_mul_selProb
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J)
    (hf : ∀ z, 0 ≤ f j z) (hr : ∀ z, 0 < r j z)
    (fallback : (Fin (K j) → Z j) → Fin (K j) → ℝ)
    (pool : Fin (K j) → Z j) (k : Fin (K j)) :
    blockPoolEst f r K j pool * selProb f r K j fallback pool k =
      (1 / (K j : ℝ)) * blockWeight f r j (pool k) := by
  unfold blockPoolEst selProb
  dsimp only
  set s := ∑ k' : Fin (K j), blockWeight f r j (pool k')
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, mul_zero, zero_mul]
    have h_nn : ∀ k' ∈ (Finset.univ : Finset (Fin (K j))), 0 ≤ blockWeight f r j (pool k') :=
      fun k' _ => div_nonneg (hf (pool k')) (hr (pool k')).le
    have h_zero := (Finset.sum_eq_zero_iff_of_nonneg h_nn).mp hs k (Finset.mem_univ k)
    simp [h_zero]
  · simp only [hs, ↓reduceIte]
    field_simp [hs]

section FactorizedLiftDec

variable [∀ j, DecidableEq (Z j)]

/-- Exact single-block unbiasedness under any (possibly dependent) candidate pool law whose
coordinate marginals all equal `r j`. -/
theorem factorized_lift_single_block_unbiased
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J) (hKj : 0 < K j)
    (hf : ∀ z, 0 ≤ f j z) (hr : ∀ z, 0 < r j z)
    (fallback : (Fin (K j) → Z j) → Fin (K j) → ℝ)
    (ρ : (Fin (K j) → Z j) → ℝ)
    (h_marg : ∀ (k : Fin (K j)) (z : Z j),
      ∑ pool : Fin (K j) → Z j with pool k = z, ρ pool = r j z)
    (h : Z j → ℝ) :
    expect ρ (fun pool =>
      blockPoolEst f r K j pool *
        ∑ k : Fin (K j), selProb f r K j fallback pool k * h (pool k)) =
      ∑ z : Z j, f j z * h z := by
  have h_simp : ∀ pool : Fin (K j) → Z j,
      blockPoolEst f r K j pool *
        ∑ k : Fin (K j), selProb f r K j fallback pool k * h (pool k) =
      condUnnormEst (f j) (r j) (fun k pool => pool k) h pool := by
    intro pool
    unfold condUnnormEst
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, blockPoolEst_mul_selProb f r K j hf hr fallback pool k]
    unfold blockWeight
    ring
  simp_rw [h_simp]
  exact frozen_dependent_unnormalized_unbiased_cond hKj (f j) (r j) hr ρ
    (fun k pool => pool k) h_marg h

/-- Helper: product of coordinate marginals across independent blocks. -/
private lemma prod_pool_marginal {K : Fin J → ℕ}
    (ρ : (j : Fin J) → (Fin (K j) → Z j) → ℝ)
    (r : (j : Fin J) → Z j → ℝ)
    (h_marg : ∀ (j : Fin J) (k : Fin (K j)) (z : Z j),
      ∑ pool : Fin (K j) → Z j with pool k = z, ρ j pool = r j z)
    (k_tuple : (j : Fin J) → Fin (K j))
    (z_tuple : (j : Fin J) → Z j) :
    ∑ pools : (j : Fin J) → Fin (K j) → Z j with (fun j => pools j (k_tuple j)) = z_tuple,
      ∏ j : Fin J, ρ j (pools j) =
    ∏ j : Fin J, r j (z_tuple j) := by
  classical
  have h_eq :
      ∑ pools : (j : Fin J) → Fin (K j) → Z j with (fun j => pools j (k_tuple j)) = z_tuple,
        ∏ j : Fin J, ρ j (pools j) =
      ∑ pools : (j : Fin J) → Fin (K j) → Z j,
        ∏ j : Fin J, (if pools j (k_tuple j) = z_tuple j then ρ j (pools j) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pools _ => ?_
    by_cases hp : (fun j => pools j (k_tuple j)) = z_tuple
    · simp only [hp, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [congr_fun hp j, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      have ⟨j0, hj0⟩ : ∃ j0, pools j0 (k_tuple j0) ≠ z_tuple j0 := by
        by_contra h
        push Not at h
        exact hp (funext h)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp only [hj0, ↓reduceIte])
  rw [h_eq]
  rw [← Fintype.prod_sum (fun j pool =>
    if pool (k_tuple j) = z_tuple j then ρ j pool else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  exact h_marg j (k_tuple j) (z_tuple j)

/-- Exact multi-block conditional unbiasedness (Astra Theorem 4, conditional on core `u`):
across `J` independent blocks with independent per-block proportional selections and outer core
weight `g u / q_U u`, the lifted estimator is exact for every test function `h`. -/
theorem factorized_lift_multi_block_unbiased_cond
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (hK : ∀ j, 0 < K j)
    (hf : ∀ j z, 0 ≤ f j z) (hr : ∀ j z, 0 < r j z)
    (fallback : (j : Fin J) → (Fin (K j) → Z j) → Fin (K j) → ℝ)
    (ρ : (j : Fin J) → (Fin (K j) → Z j) → ℝ)
    (h_marg : ∀ (j : Fin J) (k : Fin (K j)) (z : Z j),
      ∑ pool : Fin (K j) → Z j with pool k = z, ρ j pool = r j z)
    (c_u : ℝ) (h : ((j : Fin J) → Z j) → ℝ) :
    expect (fun pools : (j : Fin J) → Fin (K j) → Z j => ∏ j : Fin J, ρ j (pools j))
      (fun pools =>
        c_u * (∏ j : Fin J, blockPoolEst f r K j (pools j)) *
          ∑ k_tuple : (j : Fin J) → Fin (K j),
            (∏ j : Fin J, selProb f r K j (fallback j) (pools j) (k_tuple j)) *
              h (fun j => pools j (k_tuple j))) =
      c_u * ∑ z_tuple : (j : Fin J) → Z j, (∏ j : Fin J, f j (z_tuple j)) * h z_tuple := by
  classical
  have hK_prod_ne : (∏ j : Fin J, (K j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (hK j).ne'
  have h_cancel : ∀ (pools : (j : Fin J) → Fin (K j) → Z j) (k_tuple : (j : Fin J) → Fin (K j)),
      (∏ j : Fin J, blockPoolEst f r K j (pools j)) *
        (∏ j : Fin J, selProb f r K j (fallback j) (pools j) (k_tuple j)) =
      (1 / ∏ j : Fin J, (K j : ℝ)) *
        ∏ j : Fin J, blockWeight f r j (pools j (k_tuple j)) := by
    intro pools k_tuple
    rw [← Finset.prod_mul_distrib]
    simp_rw [blockPoolEst_mul_selProb f r K _ (hf _) (hr _) (fallback _)]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  unfold expect
  calc
    ∑ pools : (j : Fin J) → Fin (K j) → Z j,
        (∏ j, ρ j (pools j)) *
          (c_u * (∏ j, blockPoolEst f r K j (pools j)) *
            ∑ k_tuple : (j : Fin J) → Fin (K j),
              (∏ j, selProb f r K j (fallback j) (pools j) (k_tuple j)) *
                h (fun j => pools j (k_tuple j)))
        = c_u * (1 / ∏ j : Fin J, (K j : ℝ)) *
            ∑ k_tuple : (j : Fin J) → Fin (K j),
              ∑ pools : (j : Fin J) → Fin (K j) → Z j,
                (∏ j, ρ j (pools j)) *
                  ((∏ j, blockWeight f r j (pools j (k_tuple j))) *
                    h (fun j => pools j (k_tuple j))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k_tuple _ => ?_
            refine Finset.sum_congr rfl fun pools _ => ?_
            have hc := h_cancel pools k_tuple
            calc
              (∏ j, ρ j (pools j)) *
                  (c_u * (∏ j, blockPoolEst f r K j (pools j)) *
                    ((∏ j, selProb f r K j (fallback j) (pools j) (k_tuple j)) *
                      h (fun j => pools j (k_tuple j))))
                  = c_u * ((∏ j, blockPoolEst f r K j (pools j)) *
                      (∏ j, selProb f r K j (fallback j) (pools j) (k_tuple j))) *
                    ((∏ j, ρ j (pools j)) * h (fun j => pools j (k_tuple j))) := by ring
              _ = c_u * ((1 / ∏ j : Fin J, (K j : ℝ)) *
                      ∏ j, blockWeight f r j (pools j (k_tuple j))) *
                    ((∏ j, ρ j (pools j)) * h (fun j => pools j (k_tuple j))) := by rw [hc]
              _ = c_u * (1 / ∏ j : Fin J, (K j : ℝ)) *
                    ((∏ j, ρ j (pools j)) *
                      ((∏ j, blockWeight f r j (pools j (k_tuple j))) *
                        h (fun j => pools j (k_tuple j)))) := by ring
    _ = c_u * (1 / ∏ j : Fin J, (K j : ℝ)) *
          ∑ _k_tuple : (j : Fin J) → Fin (K j),
            ∑ z_tuple : (j : Fin J) → Z j, (∏ j, f j (z_tuple j)) * h z_tuple := by
          congr 1
          refine Finset.sum_congr rfl fun k_tuple _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun pools j => pools j (k_tuple j)) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun z_tuple _ => ?_
          have h_const :
              ∑ pools : (j : Fin J) → Fin (K j) → Z j with (fun j => pools j (k_tuple j)) = z_tuple,
                (∏ j, ρ j (pools j)) *
                  ((∏ j, blockWeight f r j (pools j (k_tuple j))) *
                    h (fun j => pools j (k_tuple j))) =
              (∑ pools : (j : Fin J) → Fin (K j) → Z j with (fun j => pools j (k_tuple j)) = z_tuple,
                ∏ j, ρ j (pools j)) *
                ((∏ j, blockWeight f r j (z_tuple j)) * h z_tuple) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun pools hpools => ?_
            rw [Finset.mem_filter] at hpools
            have heq : (fun j => pools j (k_tuple j)) = z_tuple := hpools.2
            have heqj : ∀ j, pools j (k_tuple j) = z_tuple j := fun j => congr_fun heq j
            simp_rw [heqj]
          rw [h_const, prod_pool_marginal ρ r h_marg k_tuple z_tuple]
          have h_rw :
              (∏ j, r j (z_tuple j)) * (∏ j, blockWeight f r j (z_tuple j)) =
                ∏ j, f j (z_tuple j) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            unfold blockWeight
            field_simp [(hr j (z_tuple j)).ne']
          rw [← mul_assoc, h_rw]
    _ = c_u * ∑ z_tuple : (j : Fin J) → Z j, (∏ j, f j (z_tuple j)) * h z_tuple := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_prod]
          field_simp [hK_prod_ne]

/-- Exact multi-block joint unbiasedness over core `u ~ q_U` and conditional factorized pools. -/
theorem factorized_lift_multi_block_unbiased_joint {U : Type*} [Fintype U]
    (g q_U : U → ℝ) (hq_U : ∀ u, 0 < q_U u)
    (f r : U → (j : Fin J) → Z j → ℝ) (K : U → Fin J → ℕ) (hK : ∀ u j, 0 < K u j)
    (hf : ∀ u j z, 0 ≤ f u j z) (hr : ∀ u j z, 0 < r u j z)
    (fallback : ∀ u, (j : Fin J) → (Fin (K u j) → Z j) → Fin (K u j) → ℝ)
    (ρ : ∀ u, (j : Fin J) → (Fin (K u j) → Z j) → ℝ)
    (h_marg : ∀ u (j : Fin J) (k : Fin (K u j)) (z : Z j),
      ∑ pool : Fin (K u j) → Z j with pool k = z, ρ u j pool = r u j z)
    (h : U → ((j : Fin J) → Z j) → ℝ) :
    ∑ u : U, q_U u *
      expect (fun pools : (j : Fin J) → Fin (K u j) → Z j => ∏ j : Fin J, ρ u j (pools j))
        (fun pools =>
          (g u / q_U u) * (∏ j : Fin J, blockPoolEst (f u) (r u) (K u) j (pools j)) *
            ∑ k_tuple : (j : Fin J) → Fin (K u j),
              (∏ j : Fin J, selProb (f u) (r u) (K u) j (fallback u j) (pools j) (k_tuple j)) *
                h u (fun j => pools j (k_tuple j))) =
      ∑ u : U, g u * ∑ z_tuple : (j : Fin J) → Z j, (∏ j : Fin J, f u j (z_tuple j)) * h u z_tuple := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [factorized_lift_multi_block_unbiased_cond (f u) (r u) (K u) (hK u) (hf u) (hr u)
    (fallback u) (ρ u) (h_marg u) (g u / q_U u) (h u)]
  field_simp [(hq_U u).ne']

/-! ### Exact Product Relative Variance under I.I.D. Block Draws -/

/-- I.i.d. product law for a candidate pool of size `K j` drawn from `r j`. -/
def iidPoolLaw (r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (pool : Fin (K j) → Z j) : ℝ :=
  ∏ k : Fin (K j), r j (pool k)

omit [(j : Fin J) → DecidableEq (Z j)] in
/-- The i.i.d. pool law sums to `1`. -/
theorem iidPoolLaw_sum_one (r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J)
    (hr_sum : ∑ z : Z j, r j z = 1) :
    ∑ pool : Fin (K j) → Z j, iidPoolLaw r K j pool = 1 := by
  unfold iidPoolLaw
  rw [← Fintype.prod_sum (fun _ z => r j z)]
  simp [hr_sum]

/-- Every coordinate marginal of `iidPoolLaw` equals `r j`. -/
theorem iidPoolLaw_marginal (r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J)
    (hr_sum : ∑ z : Z j, r j z = 1) (k : Fin (K j)) (z : Z j) :
    ∑ pool : Fin (K j) → Z j with pool k = z, iidPoolLaw r K j pool = r j z := by
  classical
  unfold iidPoolLaw
  have h_eq :
      ∑ pool : Fin (K j) → Z j with pool k = z, ∏ m : Fin (K j), r j (pool m) =
      ∑ pool : Fin (K j) → Z j,
        ∏ m : Fin (K j), (if m = k then (if pool m = z then r j (pool m) else 0) else r j (pool m)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pool _ => ?_
    by_cases hp : pool k = z
    · simp only [hp, ↓reduceIte]
      refine Finset.prod_congr rfl fun m _ => ?_
      by_cases hm : m = k
      · subst hm; simp [hp]
      · simp [hm]
    · simp only [hp, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hp])
  rw [h_eq]
  rw [← Fintype.prod_sum (fun m y =>
    if m = k then (if y = z then r j y else 0) else r j y)]
  have h_each : ∀ m : Fin (K j),
      ∑ y : Z j, (if m = k then (if y = z then r j y else 0) else r j y) =
        if m = k then r j z else 1 := by
    intro m
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm, hr_sum]
  simp_rw [h_each]
  simp

/-- Block relative chi-squared variance `v j := (∑ z, (f j z)² / r j z) / (I j)² - 1`. -/
noncomputable def blockRelVar (f r : (j : Fin J) → Z j → ℝ) (j : Fin J) : ℝ :=
  (∑ z : Z j, (f j z) ^ 2 / r j z) / (fiberIntegral f j) ^ 2 - 1

omit [(j : Fin J) → DecidableEq (Z j)] in
/-- Block relative chi-squared variance is always nonnegative by Cauchy–Schwarz. -/
theorem blockRelVar_nonneg (f r : (j : Fin J) → Z j → ℝ) (j : Fin J)
    (hr : ∀ z, 0 < r j z) (hr_sum : ∑ z : Z j, r j z = 1)
    (hI : fiberIntegral f j ≠ 0) :
    0 ≤ blockRelVar f r j := by
  unfold blockRelVar
  have h_cs : (fiberIntegral f j) ^ 2 ≤ ∑ z : Z j, (f j z) ^ 2 / r j z := by
    unfold fiberIntegral
    have h_eq : ∑ z : Z j, f j z = ∑ z : Z j, Real.sqrt (r j z) * (f j z / Real.sqrt (r j z)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hne : Real.sqrt (r j z) ≠ 0 := (Real.sqrt_pos.mpr (hr z)).ne'
      field_simp [hne]
    rw [h_eq]
    have h_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Z j))
      (fun z => Real.sqrt (r j z)) (fun z => f j z / Real.sqrt (r j z))
    refine h_raw.trans_eq ?_
    have h1 : ∑ z : Z j, (Real.sqrt (r j z)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hr _).le]
      exact hr_sum
    have h2 : ∑ z : Z j, (f j z / Real.sqrt (r j z)) ^ 2 = ∑ z : Z j, (f j z) ^ 2 / r j z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [div_pow, Real.sq_sqrt (hr z).le]
    rw [h1, h2, one_mul]
  have h_div : 1 ≤ (∑ z : Z j, (f j z) ^ 2 / r j z) / (fiberIntegral f j) ^ 2 :=
    (one_le_div (sq_pos_of_ne_zero hI)).mpr h_cs
  linarith

omit [(j : Fin J) → DecidableEq (Z j)] in
/-- Pair second moment of `blockWeight` under `iidPoolLaw`. -/
private lemma iidPoolLaw_pair_second_moment
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J)
    (hr : ∀ z, 0 < r j z) (hr_sum : ∑ z : Z j, r j z = 1)
    (k₁ k₂ : Fin (K j)) :
    expect (iidPoolLaw r K j) (fun pool => blockWeight f r j (pool k₁) * blockWeight f r j (pool k₂)) =
      if k₁ = k₂ then ∑ z : Z j, (f j z) ^ 2 / r j z else (fiberIntegral f j) ^ 2 := by
  classical
  unfold expect iidPoolLaw
  by_cases hkk : k₁ = k₂
  · subst hkk
    simp only [↓reduceIte]
    have h_eq :
        ∑ pool : Fin (K j) → Z j,
          (∏ m : Fin (K j), r j (pool m)) * (blockWeight f r j (pool k₁) * blockWeight f r j (pool k₁)) =
        ∑ pool : Fin (K j) → Z j,
          ∏ m : Fin (K j),
            (if m = k₁ then r j (pool m) * (blockWeight f r j (pool m)) ^ 2 else r j (pool m)) := by
      refine Finset.sum_congr rfl fun pool _ => ?_
      have h_split :
          ∏ m : Fin (K j),
            (if m = k₁ then r j (pool m) * (blockWeight f r j (pool m)) ^ 2 else r j (pool m)) =
          (∏ m : Fin (K j), r j (pool m)) *
            ∏ m : Fin (K j), (if m = k₁ then (blockWeight f r j (pool m)) ^ 2 else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hm : m = k₁ <;> simp [hm]
      rw [h_split]
      simp [sq]
    rw [h_eq]
    rw [← Fintype.prod_sum (fun m y =>
      if m = k₁ then r j y * (blockWeight f r j y) ^ 2 else r j y)]
    have h_each : ∀ m : Fin (K j),
        ∑ y : Z j, (if m = k₁ then r j y * (blockWeight f r j y) ^ 2 else r j y) =
          if m = k₁ then ∑ z : Z j, (f j z) ^ 2 / r j z else 1 := by
      intro m
      by_cases hm : m = k₁
      · subst hm
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold blockWeight
        field_simp [(hr z).ne']
      · simp [hm, hr_sum]
    simp_rw [h_each]
    simp
  · simp only [hkk, ↓reduceIte]
    have h_eq :
        ∑ pool : Fin (K j) → Z j,
          (∏ m : Fin (K j), r j (pool m)) * (blockWeight f r j (pool k₁) * blockWeight f r j (pool k₂)) =
        ∑ pool : Fin (K j) → Z j,
          ∏ m : Fin (K j),
            (if m = k₁ ∨ m = k₂ then r j (pool m) * blockWeight f r j (pool m) else r j (pool m)) := by
      refine Finset.sum_congr rfl fun pool _ => ?_
      have h_split :
          ∏ m : Fin (K j),
            (if m = k₁ ∨ m = k₂ then r j (pool m) * blockWeight f r j (pool m) else r j (pool m)) =
          (∏ m : Fin (K j), r j (pool m)) *
            ∏ m : Fin (K j), (if m = k₁ ∨ m = k₂ then blockWeight f r j (pool m) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hm : m = k₁ ∨ m = k₂ <;> simp [hm]
      rw [h_split]
      congr 1
      have h_pair :
          ∏ m : Fin (K j), (if m = k₁ ∨ m = k₂ then blockWeight f r j (pool m) else 1) =
            blockWeight f r j (pool k₁) * blockWeight f r j (pool k₂) := by
        rw [← Finset.prod_filter]
        have h_set : Finset.univ.filter (fun m : Fin (K j) => m = k₁ ∨ m = k₂) = {k₁, k₂} := by
          ext m; simp
        rw [h_set, Finset.prod_pair hkk]
      exact h_pair.symm
    rw [h_eq]
    rw [← Fintype.prod_sum (fun m y =>
      if m = k₁ ∨ m = k₂ then r j y * blockWeight f r j y else r j y)]
    have h_each : ∀ m : Fin (K j),
        ∑ y : Z j, (if m = k₁ ∨ m = k₂ then r j y * blockWeight f r j y else r j y) =
          if m = k₁ ∨ m = k₂ then fiberIntegral f j else 1 := by
      intro m
      by_cases hm : m = k₁ ∨ m = k₂
      · simp only [hm, ↓reduceIte, fiberIntegral]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold blockWeight
        field_simp [(hr z).ne']
      · simp [hm, hr_sum]
    simp_rw [h_each]
    rw [← Finset.prod_filter]
    have h_set : Finset.univ.filter (fun m : Fin (K j) => m = k₁ ∨ m = k₂) = {k₁, k₂} := by
      ext m; simp
    rw [h_set, Finset.prod_pair hkk, sq]

omit [(j : Fin J) → DecidableEq (Z j)] in
/-- Exact single-block normalized second moment under i.i.d. inner draws:
`E[(I_hat j / I j)²] = 1 + v j / K j`. -/
theorem single_block_second_moment_iid
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J) (hKj : 0 < K j)
    (hr : ∀ z, 0 < r j z) (hr_sum : ∑ z : Z j, r j z = 1)
    (hI : fiberIntegral f j ≠ 0) :
    expect (iidPoolLaw r K j) (fun pool => (blockPoolEst f r K j pool / fiberIntegral f j) ^ 2) =
      1 + blockRelVar f r j / (K j : ℝ) := by
  classical
  have hK_ne : (K j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKj.ne'
  set S2 := ∑ z : Z j, (f j z) ^ 2 / r j z
  set I := fiberIntegral f j
  have h_sum_sq :
      expect (iidPoolLaw r K j) (fun pool => (∑ k : Fin (K j), blockWeight f r j (pool k)) ^ 2) =
        (K j : ℝ) * S2 + (K j : ℝ) * ((K j : ℝ) - 1) * I ^ 2 := by
    unfold expect
    calc
      ∑ pool : Fin (K j) → Z j,
          iidPoolLaw r K j pool * (∑ k : Fin (K j), blockWeight f r j (pool k)) ^ 2
          = ∑ k₁ : Fin (K j), ∑ k₂ : Fin (K j),
              expect (iidPoolLaw r K j)
                (fun pool => blockWeight f r j (pool k₁) * blockWeight f r j (pool k₂)) := by
              unfold expect
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_comm]
      _ = ∑ k₁ : Fin (K j), ∑ k₂ : Fin (K j), (if k₁ = k₂ then S2 else I ^ 2) := by
              refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
              exact iidPoolLaw_pair_second_moment f r K j hr hr_sum k₁ k₂
      _ = ∑ k₁ : Fin (K j), (S2 + ((K j : ℝ) - 1) * I ^ 2) := by
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              have h_split :
                  ∑ k₂ : Fin (K j), (if k₁ = k₂ then S2 else I ^ 2) =
                    (∑ k₂ : Fin (K j), if k₁ = k₂ then S2 - I ^ 2 else 0) +
                      ∑ _k₂ : Fin (K j), I ^ 2 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k₂ _ => by
                  by_cases h : k₁ = k₂ <;> simp [h]
              rw [h_split]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ = (K j : ℝ) * S2 + (K j : ℝ) * ((K j : ℝ) - 1) * I ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
  unfold expect blockPoolEst blockRelVar
  calc
    ∑ pool : Fin (K j) → Z j,
        iidPoolLaw r K j pool *
          ((1 / (K j : ℝ)) * (∑ k : Fin (K j), blockWeight f r j (pool k)) / I) ^ 2
        = (1 / ((K j : ℝ) ^ 2 * I ^ 2)) *
            expect (iidPoolLaw r K j) (fun pool => (∑ k : Fin (K j), blockWeight f r j (pool k)) ^ 2) := by
            unfold expect
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pool _ => by
              field_simp [hK_ne, hI]
    _ = (1 / ((K j : ℝ) ^ 2 * I ^ 2)) * ((K j : ℝ) * S2 + (K j : ℝ) * ((K j : ℝ) - 1) * I ^ 2) := by
            rw [h_sum_sq]
    _ = 1 + (S2 / I ^ 2 - 1) / (K j : ℝ) := by
            field_simp [hK_ne, hI]
            ring

omit [(j : Fin J) → DecidableEq (Z j)] in
/-- Exact multi-block product relative variance (Astra Theorem 4):
across `J` independent blocks with i.i.d. inner draws of size `K j`,
`E[(∏ j, I_hat j / I j)²] - 1 = (∏ j, (1 + v j / K j)) - 1`. -/
theorem factorized_lift_exact_product_rel_var
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (hK : ∀ j, 0 < K j)
    (hr : ∀ j z, 0 < r j z) (hr_sum : ∀ j, ∑ z : Z j, r j z = 1)
    (hI : ∀ j, fiberIntegral f j ≠ 0) :
    expect (fun pools : (j : Fin J) → Fin (K j) → Z j => ∏ j : Fin J, iidPoolLaw r K j (pools j))
      (fun pools => (∏ j : Fin J, blockPoolEst f r K j (pools j) / fiberIntegral f j) ^ 2) - 1 =
      (∏ j : Fin J, (1 + blockRelVar f r j / (K j : ℝ))) - 1 := by
  congr 1
  unfold expect
  have h_prod :
      ∑ pools : (j : Fin J) → Fin (K j) → Z j,
        (∏ j : Fin J, iidPoolLaw r K j (pools j)) *
          (∏ j : Fin J, blockPoolEst f r K j (pools j) / fiberIntegral f j) ^ 2 =
      ∏ j : Fin J,
        ∑ pool : Fin (K j) → Z j,
          iidPoolLaw r K j pool * (blockPoolEst f r K j pool / fiberIntegral f j) ^ 2 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun pools _ => ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  rw [h_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact single_block_second_moment_iid f r K j (hK j) (hr j) (hr_sum j) (hI j)

/-- Sufficient log budget corollary (Astra §2.2):
if `0 ≤ v j` and `∑ j, v j / K j ≤ log (1 + V)` (`V ≥ 0`), then
`(∏ j, (1 + v j / K j)) - 1 ≤ V`.

Note: kept without `(hK : ∀ j, 0 < K j)` to match the pinned comparator spec at `ebad2c0`;
for `K j = 0`, Lean's total division evaluates `v j / (0 : ℝ) = 0`. See
`factorized_lift_log_budget_pos` for the version with explicit positive-denominator hypothesis. -/
theorem factorized_lift_log_budget {v : Fin J → ℝ} {K : Fin J → ℕ} {V : ℝ}
    (hv : ∀ j, 0 ≤ v j) (hV : 0 ≤ V)
    (h_budget : ∑ j : Fin J, v j / (K j : ℝ) ≤ Real.log (1 + V)) :
    (∏ j : Fin J, (1 + v j / (K j : ℝ))) - 1 ≤ V := by
  have h_le_exp : ∏ j : Fin J, (1 + v j / (K j : ℝ)) ≤
      ∏ j : Fin J, Real.exp (v j / (K j : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · have : 0 ≤ v j / (K j : ℝ) := div_nonneg (hv j) (Nat.cast_nonneg _)
      linarith
    · linarith [Real.add_one_le_exp (v j / (K j : ℝ))]
  have h_exp_sum : ∏ j : Fin J, Real.exp (v j / (K j : ℝ)) =
      Real.exp (∑ j : Fin J, v j / (K j : ℝ)) :=
    (Real.exp_sum _ _).symm
  have h_bound : Real.exp (∑ j : Fin J, v j / (K j : ℝ)) ≤ 1 + V := by
    calc
      Real.exp (∑ j : Fin J, v j / (K j : ℝ)) ≤ Real.exp (Real.log (1 + V)) :=
        Real.exp_le_exp.mpr h_budget
      _ = 1 + V := Real.exp_log (by linarith)
  linarith

/-- Strengthened sufficient log budget corollary with explicit positive sample counts
`hK : ∀ j, 0 < K j` (preventing Lean's total-division convention `v j / 0 = 0`). -/
theorem factorized_lift_log_budget_pos {v : Fin J → ℝ} {K : Fin J → ℕ} {V : ℝ}
    (_hK : ∀ j, 0 < K j) (hv : ∀ j, 0 ≤ v j) (hV : 0 ≤ V)
    (h_budget : ∑ j : Fin J, v j / (K j : ℝ) ≤ Real.log (1 + V)) :
    (∏ j : Fin J, (1 + v j / (K j : ℝ))) - 1 ≤ V :=
  factorized_lift_log_budget hv hV h_budget

end FactorizedLiftDec

end FactorizedLift

end Cascade.Bridges.FactorizedLiftAndFrozenIsV06

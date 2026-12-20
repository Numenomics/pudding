import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
Statement-only comparator challenge for `Cascade.Bridges.FactorizedLiftAndFrozenIsV06`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because Lean v4.37.0 computes a different
`ReducibilityHints.regular` height for `lift` under `module`, causing
`lake comparator`'s strict `ConstantInfo` equality check to reject it.
-/

namespace Cascade.Bridges.FactorizedLiftAndFrozenIsV06
open scoped BigOperators
open MeasureTheory

def expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω
section ConditionalLift
variable {U Z : Type*} [Fintype U] [Fintype Z]

def lift (P_U : U → ℝ) (K : U → Z → ℝ) (p : U × Z) : ℝ :=
  P_U p.1 * K p.1 p.2

noncomputable def tv {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x : α, |P x - Q x|

noncomputable def kl {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ x : α, P x * Real.log (P x / Q x)

theorem lift_preserves_tv (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1) :
    tv (lift P_U K) (lift Q_U K) = tv P_U Q_U := by
  sorry

theorem lift_preserves_kl (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (_hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1)
    (_h_ac : ∀ u, Q_U u = 0 → P_U u = 0) :
    kl (lift P_U K) (lift Q_U K) = kl P_U Q_U := by
  sorry

theorem lift_preserves_kl_reverse (P_U Q_U : U → ℝ) (K : U → Z → ℝ)
    (hK : ∀ u z, 0 ≤ K u z) (hK_sum : ∀ u, ∑ z : Z, K u z = 1)
    (h_ac_rev : ∀ u, P_U u = 0 → Q_U u = 0) :
    kl (lift Q_U K) (lift P_U K) = kl Q_U P_U := by
  sorry
end ConditionalLift

theorem gaussian_1d_marginal_exact {h : ℝ} (hh : 0 < h) (c μ : ℝ) :
    ∫ z : ℝ, Real.exp (c - (1 / 2) * h * (z - μ) ^ 2) =
      Real.exp c * Real.sqrt (2 * Real.pi / h) := by
  sorry

theorem gaussian_diag_product_marginal_exact {b : ℕ} (h : Fin b → ℝ)
    (hh : ∀ i, 0 < h i) (c : ℝ) (μ : Fin b → ℝ) :
    ∫ z : Fin b → ℝ, Real.exp (c - (1 / 2) * ∑ i : Fin b, h i * (z i - μ i) ^ 2) =
      Real.exp c * ∏ i : Fin b, Real.sqrt (2 * Real.pi / h i) := by
  sorry

theorem gaussian_diag_log_marginal_exact {b : ℕ} (h : Fin b → ℝ)
    (hh : ∀ i, 0 < h i) (c : ℝ) (μ : Fin b → ℝ) :
    Real.log (∫ z : Fin b → ℝ, Real.exp (c - (1 / 2) * ∑ i : Fin b, h i * (z i - μ i) ^ 2)) =
      c + (b : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2) * ∑ i : Fin b, Real.log (h i) := by
  sorry
section FrozenDependentIS

noncomputable def condUnnormEst {X Ω : Type*} {N : ℕ}
    (γ q : X → ℝ) (X_draw : Fin N → Ω → X) (h : X → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (γ (X_draw i ω) / q (X_draw i ω)) * h (X_draw i ω)

theorem frozen_dependent_unnormalized_unbiased_cond {X Ω : Type*}
    [Fintype X] [DecidableEq X] [Fintype Ω]
    {N : ℕ} (hN : 0 < N) (γ q : X → ℝ) (hq : ∀ x, 0 < q x)
    (ρ : Ω → ℝ) (X_draw : Fin N → Ω → X)
    (h_marg : ∀ (i : Fin N) (x : X),
      ∑ ω : Ω with X_draw i ω = x, ρ ω = q x)
    (h : X → ℝ) :
    expect ρ (condUnnormEst γ q X_draw h) = ∑ x : X, γ x * h x := by
  sorry

theorem frozen_dependent_unnormalized_unbiased_tower {F X Ω : Type*}
    [Fintype F] [Fintype X] [DecidableEq X] [Fintype Ω] {N : ℕ} (hN : 0 < N)
    (ν : F → ℝ) (hν_sum : ∑ f : F, ν f = 1)
    (γ : X → ℝ) (q : F → X → ℝ) (hq : ∀ f x, 0 < q f x)
    (ρ : F → Ω → ℝ) (X_draw : F → Fin N → Ω → X)
    (h_marg : ∀ (f : F) (i : Fin N) (x : X),
      ∑ ω : Ω with X_draw f i ω = x, ρ f ω = q f x)
    (h : X → ℝ) :
    ∑ f : F, ν f * expect (ρ f) (condUnnormEst γ (q f) (X_draw f) h) = ∑ x : X, γ x * h x := by
  sorry

noncomputable def snisErr {Ω : Type*} (B C Δ_fallback : Ω → ℝ) (ω : Ω) : ℝ :=
  if 0 < B ω then C ω / B ω else Δ_fallback ω

theorem snis_mse_bound {Ω : Type*} [Fintype Ω]
    (w B C Δ_fallback : Ω → ℝ) (H a : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hH : 0 ≤ H) (ha0 : 0 < a) (ha1 : a < 1)
    (_hB_nn : ∀ ω, 0 ≤ B ω)
    (h_bd : ∀ ω, |snisErr B C Δ_fallback ω| ≤ 2 * H) :
    expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) ≤
      expect w (fun ω => (C ω) ^ 2) / (1 - a) ^ 2 +
        4 * H ^ 2 * expect w (fun ω => (B ω - 1) ^ 2) / a ^ 2 := by
  sorry

theorem snis_bias_bound {Ω : Type*} [Fintype Ω]
    (w B C Δ_fallback : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (h_EC : expect w C = 0)
    (h_mul : ∀ ω, B ω * snisErr B C Δ_fallback ω = C ω) :
    |expect w (snisErr B C Δ_fallback)| ≤
      Real.sqrt (expect w (fun ω => (snisErr B C Δ_fallback ω) ^ 2) *
        expect w (fun ω => (B ω - 1) ^ 2)) := by
  sorry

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
          expect w (fun ω => (B ω - 1) ^ 2)) := by
  sorry
end FrozenDependentIS
section FactorizedLift
variable {J : ℕ} {Z : Fin J → Type*} [∀ j, Fintype (Z j)]

def fiberIntegral (f : (j : Fin J) → Z j → ℝ) (j : Fin J) : ℝ :=
  ∑ z : Z j, f j z

noncomputable def blockWeight (f r : (j : Fin J) → Z j → ℝ) (j : Fin J) (z : Z j) : ℝ :=
  f j z / r j z

noncomputable def blockPoolEst (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (pool : Fin (K j) → Z j) : ℝ :=
  (1 / (K j : ℝ)) * ∑ k : Fin (K j), blockWeight f r j (pool k)

noncomputable def selProb (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (fallback : (Fin (K j) → Z j) → Fin (K j) → ℝ)
    (pool : Fin (K j) → Z j) (k : Fin (K j)) : ℝ :=
  let s := ∑ k' : Fin (K j), blockWeight f r j (pool k')
  if s = 0 then fallback pool k else blockWeight f r j (pool k) / s
section FactorizedLiftDec
variable [∀ j, DecidableEq (Z j)]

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
  sorry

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
  sorry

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
  sorry

def iidPoolLaw (r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ)
    (j : Fin J) (pool : Fin (K j) → Z j) : ℝ :=
  ∏ k : Fin (K j), r j (pool k)

noncomputable def blockRelVar (f r : (j : Fin J) → Z j → ℝ) (j : Fin J) : ℝ :=
  (∑ z : Z j, (f j z) ^ 2 / r j z) / (fiberIntegral f j) ^ 2 - 1

omit [∀ j, DecidableEq (Z j)] in
theorem single_block_second_moment_iid
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (j : Fin J) (hKj : 0 < K j)
    (hr : ∀ z, 0 < r j z) (hr_sum : ∑ z : Z j, r j z = 1)
    (hI : fiberIntegral f j ≠ 0) :
    expect (iidPoolLaw r K j) (fun pool => (blockPoolEst f r K j pool / fiberIntegral f j) ^ 2) =
      1 + blockRelVar f r j / (K j : ℝ) := by
  sorry

omit [∀ j, DecidableEq (Z j)] in
theorem factorized_lift_exact_product_rel_var
    (f r : (j : Fin J) → Z j → ℝ) (K : Fin J → ℕ) (hK : ∀ j, 0 < K j)
    (hr : ∀ j z, 0 < r j z) (hr_sum : ∀ j, ∑ z : Z j, r j z = 1)
    (hI : ∀ j, fiberIntegral f j ≠ 0) :
    expect (fun pools : (j : Fin J) → Fin (K j) → Z j => ∏ j : Fin J, iidPoolLaw r K j (pools j))
      (fun pools => (∏ j : Fin J, blockPoolEst f r K j (pools j) / fiberIntegral f j) ^ 2) - 1 =
      (∏ j : Fin J, (1 + blockRelVar f r j / (K j : ℝ))) - 1 := by
  sorry

theorem factorized_lift_log_budget {v : Fin J → ℝ} {K : Fin J → ℕ} {V : ℝ}
    (hv : ∀ j, 0 ≤ v j) (hV : 0 ≤ V)
    (h_budget : ∑ j : Fin J, v j / (K j : ℝ) ≤ Real.log (1 + V)) :
    (∏ j : Fin J, (1 + v j / (K j : ℝ))) - 1 ≤ V := by
  sorry
end FactorizedLiftDec
end FactorizedLift
end Cascade.Bridges.FactorizedLiftAndFrozenIsV06

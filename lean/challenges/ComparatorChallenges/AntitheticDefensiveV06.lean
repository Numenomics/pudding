import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Statement-only comparator challenge for `Cascade.Bridges.AntitheticDefensiveV06`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because Lean v4.37.0 computes a different
`ReducibilityHints.regular` height for `qMix` under `module`, causing
`lake comparator`'s strict `ConstantInfo` equality check to reject it.
-/

noncomputable section
open scoped BigOperators Matrix
namespace Cascade.Bridges.AntitheticDefensiveV06
section Antithetic
variable {Ω : Type*} [Fintype Ω]

def expectation (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, w x * f x

def cov (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expectation w (fun x => (f x - expectation w f) * (g x - expectation w g))

def variance (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  cov w f f

def antithetic (σ : Ω → Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (f x + f (σ x)) / 2

theorem antithetic_unbiased {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    expectation w (antithetic σ f) = expectation w f := by
  sorry

theorem antithetic_variance_eq {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w (antithetic σ f) = (variance w f + cov w f (f ∘ σ)) / 2 := by
  sorry

theorem antithetic_variance_le {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w (antithetic σ f) ≤ variance w f := by
  sorry

theorem antithetic_variance_lt_half_of_cov_neg {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ)
    (hcov : cov w f (f ∘ σ) < 0) :
    variance w (antithetic σ f) < variance w f / 2 := by
  sorry

theorem antithetic_ess_gt_pair_count {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ)
    {M : ℕ} (hM : 0 < M)
    (hcov : cov w f (f ∘ σ) < 0)
    (hvar_pos : 0 < variance w (antithetic σ f)) :
    (2 * M : ℝ) < variance w f / (variance w (antithetic σ f) / (M : ℝ)) := by
  sorry

theorem antithetic_affine_variance_zero {d : ℕ} {w : Ω → ℝ} {σ : Ω → Ω}
    (hsum : ∑ x : Ω, w x = 1)
    (coords : Ω → Fin d → ℝ) (μ : Fin d → ℝ)
    (hrefl : ∀ x, coords (σ x) = fun j => 2 * μ j - coords x j)
    (a : ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    variance w (antithetic σ (fun y => a + L (coords y))) = 0 := by
  sorry
end Antithetic
section SchurLifting
variable {U I : Type*} [Fintype U] [Fintype I] {m k : ℕ}

def schurLift (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (u : U) (e : Fin k → ℝ) : Fin m → ℝ :=
  μ_B u + L_B u *ᵥ e

def schurLiftNeg (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (u : U) (e : Fin k → ℝ) : Fin m → ℝ :=
  μ_B u - L_B u *ᵥ e

def schurAntithetic (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ) (u : U) (e : Fin k → ℝ) : ℝ :=
  (h u (schurLift μ_B L_B u e) + h u (schurLiftNeg μ_B L_B u e)) / 2

omit [Fintype U] in
theorem schur_antithetic_cond_unbiased
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ)
    (wE : I → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hinv : Function.Involutive neg)
    (hneg : ∀ j, eps (neg j) = -eps j)
    (hw_sym : ∀ j, wE (neg j) = wE j)
    (u : U) :
    expectation wE (fun j => schurAntithetic μ_B L_B h u (eps j)) =
      expectation wE (fun j => h u (schurLift μ_B L_B u (eps j))) := by
  sorry

theorem schur_antithetic_joint_unbiased
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ)
    (w : U × I → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hinv : Function.Involutive neg)
    (hneg : ∀ j, eps (neg j) = -eps j)
    (hw_sym : ∀ u j, w (u, neg j) = w (u, j)) :
    expectation w (fun p => schurAntithetic μ_B L_B h p.1 (eps p.2)) =
      expectation w (fun p => h p.1 (schurLift μ_B L_B p.1 (eps p.2))) := by
  sorry

omit [Fintype U] in
theorem schur_antithetic_linear_cond_variance_zero
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (a : U → ℝ) (c : U → Fin m → ℝ)
    (wE : I → ℝ) (hw_sum : ∑ j : I, wE j = 1)
    (eps : I → Fin k → ℝ) (u : U) :
    variance wE
      (fun j => schurAntithetic μ_B L_B (fun u' θ => a u' + dotProduct (c u') θ) u (eps j)) =
        0 := by
  sorry
end SchurLifting
section DefensiveMixture
variable {M : ℕ}

def qMix (α : ℝ) (q_fit q_def : Fin M → ℝ) (i : Fin M) : ℝ :=
  (1 - α) * q_fit i + α * q_def i

def secondMoment (π q : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (π i) ^ 2 / q i

def chi2Div (π q : Fin M → ℝ) : ℝ :=
  secondMoment π q - 1

def idealEssFrac (π q : Fin M → ℝ) : ℝ :=
  1 / secondMoment π q

theorem secondMoment_qMix_two_regime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : Fin M → ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 < q_fit i) (hdef : ∀ i, 0 < q_def i) :
    secondMoment π (qMix α q_fit q_def) ≤ (1 / (1 - α)) * secondMoment π q_fit ∧
      secondMoment π (qMix α q_fit q_def) ≤ (1 / α) * secondMoment π q_def := by
  sorry

theorem cascade_v06_defensive_shrink
    {π q_fit q_def : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hfit_pos : ∀ i, 0 < q_fit i)
    (hdef_pos : ∀ i, 0 < q_def i) (hdef_sum : ∑ i : Fin M, q_def i = 1) :
    ((88 : ℝ) / 100 ≤ idealEssFrac π (qMix (12 / 100) π q_def)) ∧
    ((98 : ℝ) / 100 ≤ idealEssFrac π (qMix (2 / 100) π q_def)) ∧
    ((88 : ℝ) / 100 < (98 : ℝ) / 100) ∧
    (idealEssFrac π (qMix (12 / 100) π q_def) ≤ idealEssFrac π (qMix (2 / 100) π q_def)) ∧
    (secondMoment π (qMix (2 / 100) π q_def) ≤ 50 * secondMoment π q_def) ∧
    (secondMoment π (qMix (2 / 100) q_fit q_def) ≤ 50 * secondMoment π q_def) := by
  sorry
end DefensiveMixture
section T1Gate
variable {N : ℕ}

def kishEss (w : Fin N → ℝ) : ℝ :=
  1 / ∑ i : Fin N, (w i) ^ 2

theorem kishEss_bounds {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) :
    1 ≤ kishEss w ∧ kishEss w ≤ (N : ℝ) := by
  sorry

theorem cascade_v06_t1_gate_max_weight {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1)
    (hgate : ((55 : ℝ) / 100) * (N : ℝ) ≤ kishEss w) (i : Fin N) :
    (w i) ^ 2 ≤ 1 / (((55 : ℝ) / 100) * (N : ℝ)) ∧
      w i ≤ 1 / Real.sqrt (((55 : ℝ) / 100) * (N : ℝ)) := by
  sorry
end T1Gate
end Cascade.Bridges.AntitheticDefensiveV06

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Cross-Fitted Optimal Bridge Sampling & Frozen IMH Thinning (`numenomics#231`, `numenomics#232`)

Formalizes the algebraic and finite-space structural identities used by Cascade's cross-fitted
log-scale bridge-sampling evidence estimator (`#231`) and frozen pilot-calibrated IMH thinning
(`#232`):

1. **Meng–Wong bridge identities, monotonicity, and finite-space variance bounds (`#231`)**:
   - `bridgeF1_bounds`, `bridgeF2_bounds`: for all `s₁, s₂ > 0`, `r ≥ 0`, `Z > 0`, the Meng–Wong
     bridge integrands lie in `(0, 1/s₂]` and `[0, 1/s₁)`, ensuring bounded summands even when
     `p / q` is unbounded.
   - `bridge_pointwise_identity`: exact pointwise identity `q * f₂(p/q; Z) = (p/Z) * f₁(p/q; Z)`.
   - `logF1_strictMono`, `logF2_strictAnti`, `bridgeScore_strictAnti`: for finite log-ratios, the
     empirical log-bridge score `c ↦ log(mean f₂(l₂; c)) - log(mean f₁(l₁; c))` is strictly
     decreasing on `ℝ`, establishing uniqueness of any Meng–Wong root.
   - `bridgeScore_shift_invariant`: adding a constant `Δ` to all log-ratios shifts the score by
     the exact log-scale offset `Δ`.
   - `popoviciu_var_bound`: on a finite probability space, any `[0, B]`-bounded observable has
     variance `≤ B² / 4`.
   - `cross_fit_var_eq`, `cross_fit_var_le_avg`: exact variance identity and correlation-safe
     upper bound `Var((X₀ + X₁)/2) ≤ (Var X₀ + Var X₁)/2` for a 2-fold average `(X₀ + X₁)/2`.
   - `two_component_mixture_valid`: a convex two-component mixture preserves normalization and
     dominates each weighted component pointwise.
   (Note: these theorems do not claim finite-sample unbiasedness of the nonlinear bridge root or
   of the cross-fitted log-scale average.)

2. **Frozen IMH `k`-step invariance and geometric IAT bounds (`#232`)**:
   - `markov_pow_invariant`: conditional on a fixed `p`-invariant Markov kernel `P` (determined
     before production sampling starts), its `k`-step composition `P^k` preserves `p`.
   - `imh_thinned_autocorr_le`, `imh_thinned_iat_le`: for a geometric lag-`t` autocorrelation
     model `ρ^t` (`0 ≤ ρ < 1`) and `k ≥ 1`, `ρ^k ≤ ρ` and `geomIat (ρ^k) ≤ geomIat ρ`.
   - `imh_thinned_iat_le_two`, `imh_thinned_iat_le_five_fourths`: whenever `0 ≤ ρ` and
     `ρ^k ≤ 1/3` (resp. `ρ^k ≤ 1/9`), `geomIat (ρ^k) ≤ 2` (resp. `geomIat (ρ^k) ≤ 5/4`).
   (Note: the IAT bounds apply to a geometric lag-`t` autocorrelation rate `ρ`, not directly to
   empirical pilot-rate dominance on arbitrary non-geometric chains.)
-/

noncomputable section

open Real Finset
open scoped BigOperators

namespace Cascade.Bridges.CrossFitBridgeAndImhThin

/-! ## Part 1: Optimal Cross-Fitted Bridge Sampling -/

/-- Posterior-side Meng–Wong optimal bridge integrand `1 / (s₁ (r / Z) + s₂)`. -/
def bridgeF1 (s₁ s₂ r Z : ℝ) : ℝ :=
  1 / (s₁ * (r / Z) + s₂)

/-- Proposal-side Meng–Wong optimal bridge integrand `(r / Z) / (s₁ (r / Z) + s₂)`. -/
def bridgeF2 (s₁ s₂ r Z : ℝ) : ℝ :=
  (r / Z) / (s₁ * (r / Z) + s₂)

/-- `bridgeF1` is strictly positive and bounded above by `1 / s₂` even as `r → ∞`. -/
theorem bridgeF1_bounds {s₁ s₂ r Z : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hr : 0 ≤ r) (hZ : 0 < Z) :
    0 < bridgeF1 s₁ s₂ r Z ∧ bridgeF1 s₁ s₂ r Z ≤ 1 / s₂ := by
  unfold bridgeF1
  have hterm : 0 ≤ s₁ * (r / Z) := mul_nonneg hs₁.le (div_nonneg hr hZ.le)
  have hden : 0 < s₁ * (r / Z) + s₂ := by linarith
  refine ⟨div_pos one_pos hden, ?_⟩
  exact one_div_le_one_div_of_le hs₂ (by linarith)

/-- `bridgeF2` is non-negative and strictly bounded above by `1 / s₁` even as `r → ∞`. -/
theorem bridgeF2_bounds {s₁ s₂ r Z : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hr : 0 ≤ r) (hZ : 0 < Z) :
    0 ≤ bridgeF2 s₁ s₂ r Z ∧ bridgeF2 s₁ s₂ r Z < 1 / s₁ := by
  unfold bridgeF2
  have hrz : 0 ≤ r / Z := div_nonneg hr hZ.le
  have hden : 0 < s₁ * (r / Z) + s₂ := by nlinarith
  refine ⟨div_nonneg hrz hden.le, ?_⟩
  rw [div_lt_div_iff₀ hden hs₁]
  nlinarith

/-- Pointwise Meng–Wong bridge identity: `q * f₂(p/q; Z) = (p/Z) * f₁(p/q; Z)`.
Integrating both sides yields `E_q[f₂(p/q; Z)] = E_p[f₁(p/q; Z)]` without requiring `p/q` to
have a finite second moment. -/
theorem bridge_pointwise_identity {s₁ s₂ p q Z : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hp : 0 ≤ p) (hq : 0 < q) (hZ : 0 < Z) :
    q * bridgeF2 s₁ s₂ (p / q) Z = (p / Z) * bridgeF1 s₁ s₂ (p / q) Z := by
  unfold bridgeF1 bridgeF2
  have hden : s₁ * (p / q / Z) + s₂ ≠ 0 := by
    have : 0 ≤ s₁ * (p / q / Z) := mul_nonneg hs₁.le (div_nonneg (div_nonneg hp hq.le) hZ.le)
    linarith
  have hq0 : q ≠ 0 := hq.ne'
  have hZ0 : Z ≠ 0 := hZ.ne'
  field_simp [hden, hq0, hZ0]

/-- Log-space posterior-side bridge integrand `1 / (s₁ exp(l - c) + s₂)`. -/
def logF1 (s₁ s₂ l c : ℝ) : ℝ :=
  1 / (s₁ * exp (l - c) + s₂)

/-- Log-space proposal-side bridge integrand `exp(l - c) / (s₁ exp(l - c) + s₂)`. -/
def logF2 (s₁ s₂ l c : ℝ) : ℝ :=
  exp (l - c) / (s₁ * exp (l - c) + s₂)

lemma logF1_pos {s₁ s₂ l c : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    0 < logF1 s₁ s₂ l c := by
  unfold logF1
  have hden : 0 < s₁ * exp (l - c) + s₂ := by positivity
  exact div_pos one_pos hden

lemma logF2_pos {s₁ s₂ l c : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    0 < logF2 s₁ s₂ l c := by
  unfold logF2
  have hden : 0 < s₁ * exp (l - c) + s₂ := by positivity
  exact div_pos (exp_pos _) hden

/-- `logF1` is strictly increasing in the log-evidence candidate `c`. -/
theorem logF1_strictMono {s₁ s₂ l : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    StrictMono (fun c => logF1 s₁ s₂ l c) := by
  intro c₁ c₂ hlt
  unfold logF1
  have hexp : exp (l - c₂) < exp (l - c₁) := exp_lt_exp.mpr (by linarith)
  have hden₂ : 0 < s₁ * exp (l - c₂) + s₂ := by positivity
  have hden₁ : 0 < s₁ * exp (l - c₁) + s₂ := by positivity
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- `logF2` is strictly decreasing in the log-evidence candidate `c`. -/
theorem logF2_strictAnti {s₁ s₂ l : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    StrictAnti (fun c => logF2 s₁ s₂ l c) := by
  intro c₁ c₂ hlt
  unfold logF2
  have hexp : exp (l - c₂) < exp (l - c₁) := exp_lt_exp.mpr (by linarith)
  have hden₂ : 0 < s₁ * exp (l - c₂) + s₂ := by positivity
  have hden₁ : 0 < s₁ * exp (l - c₁) + s₂ := by positivity
  rw [div_lt_div_iff₀ hden₂ hden₁]
  nlinarith

/-- Empirical log-bridge score `log(mean f₂(l₂; c)) - log(mean f₁(l₁; c))`.
Its unique zero `c*` is the Meng–Wong optimal bridge log-evidence estimate. -/
def bridgeScore (s₁ s₂ : ℝ) {n₁ n₂ : ℕ} (l₁ : Fin n₁ → ℝ) (l₂ : Fin n₂ → ℝ) (c : ℝ) : ℝ :=
  log ((∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c) / (n₂ : ℝ)) -
    log ((∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c) / (n₁ : ℝ))

/-- The empirical log-bridge score is strictly decreasing in `c`, guaranteeing uniqueness of
the Meng–Wong fixed point. -/
theorem bridgeScore_strictAnti {s₁ s₂ : ℝ} {n₁ n₂ : ℕ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (l₁ : Fin n₁ → ℝ) (l₂ : Fin n₂ → ℝ) :
    StrictAnti (bridgeScore s₁ s₂ l₁ l₂) := by
  intro c₁ c₂ hlt
  unfold bridgeScore
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hnonempty₁ : (Finset.univ : Finset (Fin n₁)).Nonempty := by
    exact ⟨⟨0, hn₁⟩, Finset.mem_univ _⟩
  have hnonempty₂ : (Finset.univ : Finset (Fin n₂)).Nonempty := by
    exact ⟨⟨0, hn₂⟩, Finset.mem_univ _⟩
  have hsum₂_lt :
      ∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c₂ < ∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c₁ :=
    Finset.sum_lt_sum_of_nonempty hnonempty₂ fun j _ => logF2_strictAnti hs₁ hs₂ hlt
  have hsum₁_lt :
      ∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c₁ < ∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c₂ :=
    Finset.sum_lt_sum_of_nonempty hnonempty₁ fun i _ => logF1_strictMono hs₁ hs₂ hlt
  have hsum₂_pos : 0 < ∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c₂ :=
    Finset.sum_pos (fun j _ => logF2_pos hs₁ hs₂) hnonempty₂
  have hsum₁_pos : 0 < ∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c₁ :=
    Finset.sum_pos (fun i _ => logF1_pos hs₁ hs₂) hnonempty₁
  have hlog₂ :
      log ((∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c₂) / (n₂ : ℝ)) <
        log ((∑ j : Fin n₂, logF2 s₁ s₂ (l₂ j) c₁) / (n₂ : ℝ)) :=
    log_lt_log (div_pos hsum₂_pos hn₂_pos) (div_lt_div_of_pos_right hsum₂_lt hn₂_pos)
  have hlog₁ :
      log ((∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c₁) / (n₁ : ℝ)) <
        log ((∑ i : Fin n₁, logF1 s₁ s₂ (l₁ i) c₂) / (n₁ : ℝ)) :=
    log_lt_log (div_pos hsum₁_pos hn₁_pos) (div_lt_div_of_pos_right hsum₁_lt hn₁_pos)
  linarith

/-- Translation equivariance: adding a constant `Δ` to all log target-to-proposal ratios shifts
the bridge root by exactly `+Δ`. -/
theorem bridgeScore_shift_invariant (s₁ s₂ : ℝ) {n₁ n₂ : ℕ}
    (l₁ : Fin n₁ → ℝ) (l₂ : Fin n₂ → ℝ) (c Δ : ℝ) :
    bridgeScore s₁ s₂ (fun i => l₁ i + Δ) (fun j => l₂ j + Δ) (c + Δ) =
      bridgeScore s₁ s₂ l₁ l₂ c := by
  unfold bridgeScore logF1 logF2
  have hsub : ∀ x : ℝ, (x + Δ) - (c + Δ) = x - c := fun x => by ring
  simp_rw [hsub]

/-! ## Finite-space variance bounds: Popoviciu & Cross-Fitting -/

section Variance

variable {Ω : Type*} [Fintype Ω]

/-- Discrete expectation on `(Ω, w)`. -/
def expW (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, w x * f x

/-- Discrete covariance on `(Ω, w)`. -/
def covW (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expW w (fun x => (f x - expW w f) * (g x - expW w g))

/-- Discrete variance on `(Ω, w)`. -/
def varW (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  covW w f f

/-- Popoviciu's inequality: any `[0, B]`-bounded observable has variance at most `B² / 4`.
Applied to `bridgeF1` (`B = 1/s₂`) and `bridgeF2` (`B = 1/s₁`), this guarantees finite
bridge-sampling variance even when `p / q` is unbounded. -/
theorem popoviciu_var_bound {w : Ω → ℝ} {f : Ω → ℝ} {B : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : Ω, w x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    varW w f ≤ B ^ 2 / 4 := by
  let μ : ℝ := expW w f
  have hvar_eq : varW w f = ∑ x : Ω, w x * (f x - μ) ^ 2 := by
    change ∑ x : Ω, w x * ((f x - μ) * (f x - μ)) = ∑ x : Ω, w x * (f x - μ) ^ 2
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hshift :
      ∑ x : Ω, w x * (f x - B / 2) ^ 2 =
        (∑ x : Ω, w x * (f x - μ) ^ 2) + (μ - B / 2) ^ 2 := by
    have hpt : ∀ x : Ω,
        w x * (f x - B / 2) ^ 2 =
          w x * (f x - μ) ^ 2 + (w x * f x - w x * μ) * (2 * (μ - B / 2)) +
            w x * (μ - B / 2) ^ 2 := fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum, one_mul]
    have hμ : ∑ x : Ω, w x * f x = μ := rfl
    rw [hμ, sub_self, zero_mul, add_zero]
  have hbound : ∑ x : Ω, w x * (f x - B / 2) ^ 2 ≤ B ^ 2 / 4 := by
    have hpt : ∀ x : Ω, w x * (f x - B / 2) ^ 2 ≤ w x * (B ^ 2 / 4) := fun x => by
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      have ⟨h0, hB⟩ := hf x
      nlinarith
    calc ∑ x : Ω, w x * (f x - B / 2) ^ 2
        ≤ ∑ x : Ω, w x * (B ^ 2 / 4) := Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : Ω, w x) * (B ^ 2 / 4) := (Finset.sum_mul _ _ _).symm
      _ = B ^ 2 / 4 := by rw [hsum, one_mul]
  rw [hvar_eq]
  nlinarith [sq_nonneg (μ - B / 2)]

/-- Exact variance of the 2-fold cross-fit average `(X₀ + X₁) / 2`. -/
theorem cross_fit_var_eq (w : Ω → ℝ) (X₀ X₁ : Ω → ℝ) :
    varW w (fun x => (X₀ x + X₁ x) / 2) =
      (varW w X₀ + varW w X₁ + 2 * covW w X₀ X₁) / 4 := by
  let μ₀ : ℝ := expW w X₀
  let μ₁ : ℝ := expW w X₁
  have hμ : expW w (fun x => (X₀ x + X₁ x) / 2) = (μ₀ + μ₁) / 2 := by
    change ∑ x : Ω, w x * ((X₀ x + X₁ x) / 2) = (∑ x : Ω, w x * X₀ x + ∑ x : Ω, w x * X₁ x) / 2
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hlhs : varW w (fun x => (X₀ x + X₁ x) / 2) =
      ∑ x : Ω, w x * (((X₀ x + X₁ x) / 2 - (μ₀ + μ₁) / 2) * ((X₀ x + X₁ x) / 2 - (μ₀ + μ₁) / 2)) := by
    unfold varW covW
    rw [hμ]
    rfl
  rw [hlhs]
  change _ = (∑ x : Ω, w x * ((X₀ x - μ₀) * (X₀ x - μ₀)) +
    ∑ x : Ω, w x * ((X₁ x - μ₁) * (X₁ x - μ₁)) +
    2 * ∑ x : Ω, w x * ((X₀ x - μ₀) * (X₁ x - μ₁))) / 4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Correlation-safe cross-fit variance upper bound: for arbitrary dependence between folds
`X₀` and `X₁`, `Var((X₀ + X₁)/2) ≤ (Var X₀ + Var X₁)/2`. -/
theorem cross_fit_var_le_avg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (X₀ X₁ : Ω → ℝ) :
    varW w (fun x => (X₀ x + X₁ x) / 2) ≤ (varW w X₀ + varW w X₁) / 2 := by
  let μ₀ : ℝ := expW w X₀
  let μ₁ : ℝ := expW w X₁
  have hdiff_nn : 0 ≤ varW w (fun x => X₀ x - X₁ x) := by
    unfold varW covW expW
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (mul_self_nonneg _)
  have hdiff_eq :
      varW w (fun x => X₀ x - X₁ x) = varW w X₀ + varW w X₁ - 2 * covW w X₀ X₁ := by
    have hμ : expW w (fun x => X₀ x - X₁ x) = μ₀ - μ₁ := by
      change ∑ x : Ω, w x * (X₀ x - X₁ x) = ∑ x : Ω, w x * X₀ x - ∑ x : Ω, w x * X₁ x
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have hlhs : varW w (fun x => X₀ x - X₁ x) =
        ∑ x : Ω, w x * ((X₀ x - X₁ x - (μ₀ - μ₁)) * (X₀ x - X₁ x - (μ₀ - μ₁))) := by
      unfold varW covW
      rw [hμ]
      rfl
    rw [hlhs]
    change _ = ∑ x : Ω, w x * ((X₀ x - μ₀) * (X₀ x - μ₀)) +
      ∑ x : Ω, w x * ((X₁ x - μ₁) * (X₁ x - μ₁)) -
      2 * ∑ x : Ω, w x * ((X₀ x - μ₀) * (X₁ x - μ₁))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [cross_fit_var_eq]
  linarith

/-- Convex two-component mixture `w₁ q₁ + (1 - w₁) q₂` (e.g., neck + mouth Student-t mixture
for centered funnels) preserves normalization and dominates each component pointwise. -/
theorem two_component_mixture_valid {q₁ q₂ : Ω → ℝ} {w₁ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : w₁ < 1)
    (hq₁_nn : ∀ x, 0 ≤ q₁ x) (hq₂_nn : ∀ x, 0 ≤ q₂ x)
    (hq₁_sum : ∑ x : Ω, q₁ x = 1) (hq₂_sum : ∑ x : Ω, q₂ x = 1) :
    let qMix := fun x => w₁ * q₁ x + (1 - w₁) * q₂ x
    (∀ x, 0 ≤ qMix x) ∧
    (∑ x : Ω, qMix x = 1) ∧
    (∀ x, w₁ * q₁ x ≤ qMix x) ∧
    (∀ x, (1 - w₁) * q₂ x ≤ qMix x) := by
  intro qMix
  refine ⟨fun x => by have := hq₁_nn x; have := hq₂_nn x; nlinarith, ?_,
    fun x => by have := hq₂_nn x; nlinarith,
    fun x => by have := hq₁_nn x; nlinarith⟩
  change ∑ x : Ω, (w₁ * q₁ x + (1 - w₁) * q₂ x) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq₁_sum, hq₂_sum]
  ring

end Variance

/-! ## Part 2: Frozen Pilot-Calibrated IMH Thinning (`#232`) -/

section ImhThinning

variable {Ω : Type*} [Fintype Ω]

/-- One Markov transition step on a finite state space. -/
def markovStep (P : Ω → Ω → ℝ) (μ : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x : Ω, μ x * P x y

/-- `k`-step thinned Markov transition applied to a distribution `μ`. -/
def markovIter (P : Ω → Ω → ℝ) : ℕ → (Ω → ℝ) → (Ω → ℝ)
  | 0, μ => μ
  | k + 1, μ => markovStep P (markovIter P k μ)

/-- Any frozen `k`-step thinning of a `p`-invariant Markov kernel remains exact `p`-invariant. -/
theorem markov_pow_invariant (P : Ω → Ω → ℝ) (p : Ω → ℝ)
    (hinv : markovStep P p = p) :
    ∀ k : ℕ, markovIter P k p = p
  | 0 => rfl
  | k + 1 => by
    simp only [markovIter, markov_pow_invariant P p hinv k, hinv]

/-- Integrated autocorrelation time `(1 + ρ) / (1 - ρ)` for geometric lag-`t` autocorrelation `ρ^t`. -/
def geomIat (ρ : ℝ) : ℝ :=
  (1 + ρ) / (1 - ρ)

/-- For `0 ≤ ρ < 1` and any thinning factor `k ≥ 1`, `ρ^k ≤ ρ`. -/
theorem imh_thinned_autocorr_le {ρ : ℝ} {k : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hk : 1 ≤ k) :
    ρ ^ k ≤ ρ := by
  have hk' : ρ ^ k ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hk
  simpa using hk'

/-- Thinning a geometrically mixing IMH chain by `k ≥ 1` never increases its integrated
autocorrelation time. -/
theorem imh_thinned_iat_le {ρ : ℝ} {k : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hk : 1 ≤ k) :
    geomIat (ρ ^ k) ≤ geomIat ρ := by
  unfold geomIat
  have hle : ρ ^ k ≤ ρ := imh_thinned_autocorr_le hρ0 hρ1 hk
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - ρ ^ k := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- Whenever `0 ≤ ρ < 1` and `ρ^k ≤ 1 / 3`, the thinned IMH integrated autocorrelation time is
at most `2` (`ESS ≥ N / 2`). -/
theorem imh_thinned_iat_le_two {ρ : ℝ} {k : ℕ} (hρ0 : 0 ≤ ρ) (hbound : ρ ^ k ≤ 1 / 3) :
    geomIat (ρ ^ k) ≤ 2 := by
  unfold geomIat
  have hnn : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hden : 0 < 1 - ρ ^ k := by linarith
  rw [div_le_iff₀ hden]
  linarith

/-- Whenever `0 ≤ ρ < 1` and `ρ^k ≤ 1 / 9`, the thinned IMH integrated autocorrelation time is
at most `5 / 4` (`ESS ≥ 0.8 N`). -/
theorem imh_thinned_iat_le_five_fourths {ρ : ℝ} {k : ℕ} (hρ0 : 0 ≤ ρ) (hbound : ρ ^ k ≤ 1 / 9) :
    geomIat (ρ ^ k) ≤ 5 / 4 := by
  unfold geomIat
  have hnn : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hden : 0 < 1 - ρ ^ k := by linarith
  rw [div_le_iff₀ hden]
  linarith

end ImhThinning

end Cascade.Bridges.CrossFitBridgeAndImhThin

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 — Antithetic QMC Readout, Schur Lifting, Defensive Mixture Shrink & T1 Gate

Formalizes the mathematical foundations for Cascade v0.6 (`numenomics#78` and `numenomics#76`):

1. **Antithetic pairing on finite probability spaces `(Ω, w)`** with a measure-preserving
   involution `σ`:
   - exact unbiasedness `E[antithetic σ f] = E[f]`;
   - exact variance decomposition `Var(antithetic σ f) = (Var(f) + Cov(f, f ∘ σ)) / 2` and
     nonnegative reduction identity `Var(f) - Var(antithetic σ f) = E[((f - f ∘ σ) / 2)²]`;
   - universal non-degradation `Var(antithetic σ f) ≤ Var(f)`;
   - super-i.i.d. variance reduction `Var(antithetic σ f) < Var(f) / 2` and pair-level
     effective sample size `ESS > N` whenever `Cov(f, f ∘ σ) < 0`;
   - exact zero variance for odd-around-constant and affine/linear functionals under reflection
     `x ↦ 2μ - x`.

2. **Antithetic conditional Schur lifting** `lift u ε := μ_B u + L_B u *ᵥ ε`:
   - exact conditional and joint unbiasedness under any law where `ε | u` is symmetric;
   - conditional variance non-degradation for every leaf functional `h`;
   - exact zero conditional variance given `u` for affine/linear leaf functionals
     `h u θ = a u + dotProduct (c u) θ`.

3. **Adaptive defensive mixture `χ²` bound & Kish ESS floor recovery (`numenomics#78`)**:
   - validity (strict positivity, sum to `1`) of `q_mix α q_fit q_def`;
   - exact two-regime second-moment upper bounds `≤ (1 / (1 - α)) * secondMoment π q_fit` and
     `≤ (1 / α) * secondMoment π q_def`, plus convexity in `α` and `secondMoment ≥ 1`;
   - exact-fit monotonicity in `α` and Kish ESS floor `idealEssFrac π (q_mix α π q_def) ≥ 1 - α`;
   - concrete Cascade v0.6 theorem comparing `α₁ = 12/100` against `α₂ = 2/100`: the exact-fit
     Kish ESS floor strictly improves from `88/100` to `98/100`, while retaining defensive
     tail protection `secondMoment π (q_mix (2/100) q_fit q_def) ≤ 50 * secondMoment π q_def`.

4. **Strict T1 certification gate bounds (`numenomics#76`)**:
   - `1 ≤ kishEss w ≤ N` for normalized importance weights `w : Fin N → ℝ` (with tight uniform
     and delta witnesses);
   - max-weight anti-degeneracy certificates: `kishEss w ≥ c * N` implies
     `(w i)² ≤ 1 / (c * N)` and `w i ≤ 1 / √(c * N)` for all `i`, instantiated for the Cascade
     v0.6 gate `c = 55/100`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace Cascade.Bridges.AntitheticDefensiveV06

/-! ## 1. Antithetic Pairing Unbiasedness, Variance Reduction & Super-i.i.d. ESS -/

section Antithetic

variable {Ω : Type*} [Fintype Ω]

/-- Discrete expectation `E_w[f] = ∑ x, w x * f x`. -/
def expectation (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, w x * f x

/-- Discrete covariance `Cov_w(f, g) = E_w[(f - E_w[f]) (g - E_w[g])]`. -/
def cov (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expectation w (fun x => (f x - expectation w f) * (g x - expectation w g))

/-- Discrete variance `Var_w(f) = Cov_w(f, f)`. -/
def variance (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  cov w f f

/-- Antithetic symmetrization of `f` under an involution `σ`. -/
def antithetic (σ : Ω → Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (f x + f (σ x)) / 2

lemma variance_eq_expectation_sq (w : Ω → ℝ) (f : Ω → ℝ) :
    variance w f = expectation w (fun x => (f x - expectation w f) ^ 2) := by
  unfold variance cov expectation
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma variance_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    0 ≤ variance w f := by
  rw [variance_eq_expectation_sq]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

lemma expectation_const {w : Ω → ℝ} (hsum : ∑ x : Ω, w x = 1) (c : ℝ) :
    expectation w (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul, hsum, one_mul]

lemma variance_const {w : Ω → ℝ} (hsum : ∑ x : Ω, w x = 1) (c : ℝ) :
    variance w (fun _ => c) = 0 := by
  rw [variance_eq_expectation_sq, expectation_const hsum c]
  simp [expectation]

/-- A measure-preserving involution preserves discrete expectation. -/
theorem expectation_comp_involution {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    expectation w (f ∘ σ) = expectation w f := by
  unfold expectation
  have h := Equiv.sum_comp hinv.toPerm (fun x => w x * f x)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  change w x * f (σ x) = w (σ x) * f (σ x)
  rw [hw_sym x]

/-- A measure-preserving involution preserves discrete variance. -/
theorem variance_comp_involution {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w (f ∘ σ) = variance w f := by
  rw [variance_eq_expectation_sq, variance_eq_expectation_sq,
    expectation_comp_involution hinv hw_sym f]
  exact expectation_comp_involution hinv hw_sym (fun x => (f x - expectation w f) ^ 2)

/-- Exact unbiasedness of antithetic pairing under a measure-preserving involution. -/
theorem antithetic_unbiased {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    expectation w (antithetic σ f) = expectation w f := by
  have hcomp := expectation_comp_involution hinv hw_sym f
  have hsplit : expectation w (antithetic σ f) =
      (expectation w f + expectation w (f ∘ σ)) / 2 := by
    unfold expectation antithetic Function.comp
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsplit, hcomp]
  ring

/-- Exact variance decomposition: `Var(antithetic σ f) = (Var(f) + Cov(f, f ∘ σ)) / 2`. -/
theorem antithetic_variance_eq {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w (antithetic σ f) = (variance w f + cov w f (f ∘ σ)) / 2 := by
  set μ := expectation w f
  have hμ_anti : expectation w (antithetic σ f) = μ :=
    antithetic_unbiased hinv hw_sym f
  have hμ_comp : expectation w (f ∘ σ) = μ :=
    expectation_comp_involution hinv hw_sym f
  have hsq_comp : expectation w (fun x => (f (σ x) - μ) ^ 2) = variance w f := by
    rw [variance_eq_expectation_sq]
    exact expectation_comp_involution hinv hw_sym (fun x => (f x - μ) ^ 2)
  have hexpand : variance w (antithetic σ f) =
      (expectation w (fun x => (f x - μ) ^ 2)
        + expectation w (fun x => (f (σ x) - μ) ^ 2)
        + 2 * cov w f (f ∘ σ)) / 4 := by
    rw [variance_eq_expectation_sq, hμ_anti]
    unfold cov expectation antithetic Function.comp
    dsimp only
    have hμ_comp' : ∑ x : Ω, w x * f (σ x) = μ := hμ_comp
    have hμ_eq : ∑ x : Ω, w x * f x = μ := rfl
    rw [hμ_comp', hμ_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hexpand, hsq_comp, ← variance_eq_expectation_sq]
  ring

/-- Exact variance reduction gap:
`Var(f) - Var(antithetic σ f) = E[((f x - f (σ x)) / 2)²]`. -/
theorem antithetic_variance_reduction_eq {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w f - variance w (antithetic σ f) =
      expectation w (fun x => ((f x - f (σ x)) / 2) ^ 2) := by
  set μ := expectation w f
  have hμ_anti : expectation w (antithetic σ f) = μ :=
    antithetic_unbiased hinv hw_sym f
  have hsq_comp : expectation w (fun x => (f (σ x) - μ) ^ 2) = variance w f := by
    rw [variance_eq_expectation_sq]
    exact expectation_comp_involution hinv hw_sym (fun x => (f x - μ) ^ 2)
  have havg : variance w f =
      (expectation w (fun x => (f x - μ) ^ 2) + expectation w (fun x => (f (σ x) - μ) ^ 2)) / 2 := by
    rw [hsq_comp, ← variance_eq_expectation_sq]
    ring
  rw [havg, variance_eq_expectation_sq, hμ_anti]
  unfold expectation antithetic
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Universal non-degradation: antithetic pairing never increases variance. -/
theorem antithetic_variance_le {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    variance w (antithetic σ f) ≤ variance w f := by
  have hgap : 0 ≤ variance w f - variance w (antithetic σ f) := by
    rw [antithetic_variance_reduction_eq hinv hw_sym f]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw_nonneg x) (sq_nonneg _)
  linarith

/-- Self-covariance under a measure-preserving involution is bounded by variance. -/
theorem cov_self_comp_le_variance {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ) :
    cov w f (f ∘ σ) ≤ variance w f := by
  have hle := antithetic_variance_le hinv hw_nonneg hw_sym f
  rw [antithetic_variance_eq hinv hw_sym f] at hle
  linarith

/-- Super-i.i.d. variance reduction: negative antithetic covariance strictly beats two
independent draws per pair (`Var(antithetic σ f) < Var(f) / 2`). -/
theorem antithetic_variance_lt_half_of_cov_neg {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ)
    (hcov : cov w f (f ∘ σ) < 0) :
    variance w (antithetic σ f) < variance w f / 2 := by
  rw [antithetic_variance_eq hinv hw_sym f]
  linarith

/-- Super-i.i.d. ESS (`ESS > N = 2M`): for `M` independent antithetic pairs (total `2M`
evaluations), negative covariance yields strictly more effective samples than `2M` i.i.d.
draws whenever the antithetic variance remains strictly positive. -/
theorem antithetic_ess_gt_pair_count {w : Ω → ℝ} {σ : Ω → Ω}
    (hinv : Function.Involutive σ) (hw_sym : ∀ x, w (σ x) = w x) (f : Ω → ℝ)
    {M : ℕ} (hM : 0 < M)
    (hcov : cov w f (f ∘ σ) < 0)
    (hvar_pos : 0 < variance w (antithetic σ f)) :
    (2 * M : ℝ) < variance w f / (variance w (antithetic σ f) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt := antithetic_variance_lt_half_of_cov_neg hinv hw_sym f hcov
  have hdiv_pos : 0 < variance w (antithetic σ f) / (M : ℝ) := div_pos hvar_pos hMpos
  rw [lt_div_iff₀ hdiv_pos]
  have hsimp : (2 * (M : ℝ)) * (variance w (antithetic σ f) / (M : ℝ)) =
      2 * variance w (antithetic σ f) := by
    field_simp [hMpos.ne']
  rw [hsimp]
  linarith

omit [Fintype Ω] in
/-- Functionals odd around a constant `c` satisfy `antithetic σ f x = c` identically. -/
theorem antithetic_eq_const_of_sum_eq {σ : Ω → Ω} {f : Ω → ℝ} {c : ℝ}
    (hodd : ∀ x, f x + f (σ x) = 2 * c) (x : Ω) :
    antithetic σ f x = c := by
  unfold antithetic
  rw [hodd x]
  ring

/-- Functionals odd around a constant `c` have exact zero antithetic variance. -/
theorem antithetic_variance_zero_of_sum_eq {w : Ω → ℝ} {σ : Ω → Ω} {f : Ω → ℝ} {c : ℝ}
    (hsum : ∑ x : Ω, w x = 1) (hodd : ∀ x, f x + f (σ x) = 2 * c) :
    variance w (antithetic σ f) = 0 := by
  have hfun : antithetic σ f = fun _ => c := funext (antithetic_eq_const_of_sum_eq hodd)
  rw [hfun]
  exact variance_const hsum c

omit [Fintype Ω] in
/-- Every affine functional `x ↦ a + L (coords x)` is collapsed to its exact mean `a + L μ`
by an involution implementing reflection `coords (σ x) = 2 • μ - coords x`. -/
theorem antithetic_affine_eq_mean {d : ℕ} {σ : Ω → Ω}
    (coords : Ω → Fin d → ℝ) (μ : Fin d → ℝ)
    (hrefl : ∀ x, coords (σ x) = fun j => 2 * μ j - coords x j)
    (a : ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Ω) :
    antithetic σ (fun y => a + L (coords y)) x = a + L μ := by
  refine antithetic_eq_const_of_sum_eq (c := a + L μ) (fun y => ?_) x
  have hsum_vec : coords y + coords (σ y) = (2 : ℝ) • μ := by
    ext j
    rw [hrefl y]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    (a + L (coords y)) + (a + L (coords (σ y)))
        = 2 * a + L (coords y + coords (σ y)) := by rw [map_add]; ring
    _ = 2 * a + L ((2 : ℝ) • μ) := by rw [hsum_vec]
    _ = 2 * (a + L μ) := by rw [map_smul, smul_eq_mul]; ring

/-- Every affine functional `x ↦ a + L (coords x)` has exact zero antithetic variance under
reflection around `μ`. -/
theorem antithetic_affine_variance_zero {d : ℕ} {w : Ω → ℝ} {σ : Ω → Ω}
    (hsum : ∑ x : Ω, w x = 1)
    (coords : Ω → Fin d → ℝ) (μ : Fin d → ℝ)
    (hrefl : ∀ x, coords (σ x) = fun j => 2 * μ j - coords x j)
    (a : ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    variance w (antithetic σ (fun y => a + L (coords y))) = 0 := by
  have hfun : antithetic σ (fun y => a + L (coords y)) = fun _ => a + L μ :=
    funext (antithetic_affine_eq_mean coords μ hrefl a L)
  rw [hfun]
  exact variance_const hsum (a + L μ)

/-- Linear dot-product specialization of `antithetic_affine_variance_zero`. -/
theorem antithetic_dotProduct_variance_zero {d : ℕ} {w : Ω → ℝ} {σ : Ω → Ω}
    (hsum : ∑ x : Ω, w x = 1)
    (coords : Ω → Fin d → ℝ) (μ c : Fin d → ℝ)
    (hrefl : ∀ x, coords (σ x) = fun j => 2 * μ j - coords x j)
    (a : ℝ) :
    variance w (antithetic σ (fun y => a + dotProduct c (coords y))) = 0 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => dotProduct c v
      map_add' := fun u v => dotProduct_add c u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  exact antithetic_affine_variance_zero hsum coords μ hrefl a L

end Antithetic

/-! ## 2. Antithetic Conditional Schur Lifting Unbiasedness -/

section SchurLifting

variable {U I : Type*} [Fintype U] [Fintype I] {m k : ℕ}

/-- Conditional Schur lift `θ = μ_B u + L_B u *ᵥ ε`. -/
def schurLift (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (u : U) (e : Fin k → ℝ) : Fin m → ℝ :=
  μ_B u + L_B u *ᵥ e

/-- Negated conditional Schur lift `θ⁻ = μ_B u - L_B u *ᵥ ε`. -/
def schurLiftNeg (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (u : U) (e : Fin k → ℝ) : Fin m → ℝ :=
  μ_B u - L_B u *ᵥ e

/-- Antithetic average of a leaf functional `h` over `(μ_B u + L_B u *ᵥ ε, μ_B u - L_B u *ᵥ ε)`. -/
def schurAntithetic (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ) (u : U) (e : Fin k → ℝ) : ℝ :=
  (h u (schurLift μ_B L_B u e) + h u (schurLiftNeg μ_B L_B u e)) / 2

omit [Fintype U] in
lemma schurLift_neg (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (u : U) (e : Fin k → ℝ) :
    schurLift μ_B L_B u (-e) = schurLiftNeg μ_B L_B u e := by
  unfold schurLift schurLiftNeg
  rw [Matrix.mulVec_neg, sub_eq_add_neg]

omit [Fintype U] [Fintype I] in
lemma schurAntithetic_eq_antithetic (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hneg : ∀ j, eps (neg j) = -eps j) (u : U) (j : I) :
    schurAntithetic μ_B L_B h u (eps j) =
      antithetic neg (fun r => h u (schurLift μ_B L_B u (eps r))) j := by
  unfold schurAntithetic antithetic
  dsimp only
  rw [hneg j, schurLift_neg]

omit [Fintype U] in
/-- Conditional unbiasedness of antithetic Schur lifting for any fixed `u` and any leaf `h`. -/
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
  have hfun : (fun j => schurAntithetic μ_B L_B h u (eps j)) =
      antithetic neg (fun r => h u (schurLift μ_B L_B u (eps r))) :=
    funext (schurAntithetic_eq_antithetic μ_B L_B h eps neg hneg u)
  rw [hfun]
  exact antithetic_unbiased hinv hw_sym _

/-- Joint unbiasedness of antithetic Schur lifting for any joint law `w : U × I → ℝ` whose
conditional law of `ε` given `u` is symmetric (`w (u, neg j) = w (u, j)`). -/
theorem schur_antithetic_joint_unbiased
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ)
    (w : U × I → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hinv : Function.Involutive neg)
    (hneg : ∀ j, eps (neg j) = -eps j)
    (hw_sym : ∀ u j, w (u, neg j) = w (u, j)) :
    expectation w (fun p => schurAntithetic μ_B L_B h p.1 (eps p.2)) =
      expectation w (fun p => h p.1 (schurLift μ_B L_B p.1 (eps p.2))) := by
  let σ : U × I → U × I := fun p => (p.1, neg p.2)
  have hσ_inv : Function.Involutive σ := fun p => by
    ext
    · rfl
    · exact hinv p.2
  have hσ_sym : ∀ p : U × I, w (σ p) = w p := fun p => hw_sym p.1 p.2
  have hfun : (fun p : U × I => schurAntithetic μ_B L_B h p.1 (eps p.2)) =
      antithetic σ (fun p => h p.1 (schurLift μ_B L_B p.1 (eps p.2))) := by
    funext p
    exact schurAntithetic_eq_antithetic μ_B L_B h eps neg hneg p.1 p.2
  rw [hfun]
  exact antithetic_unbiased hσ_inv hσ_sym _

/-- Product-law specialization of `schur_antithetic_joint_unbiased`. -/
theorem schur_antithetic_product_unbiased
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ)
    (wU : U → ℝ) (wE : I → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hinv : Function.Involutive neg)
    (hneg : ∀ j, eps (neg j) = -eps j)
    (hw_sym : ∀ j, wE (neg j) = wE j) :
    expectation wU (fun u => expectation wE (fun j => schurAntithetic μ_B L_B h u (eps j))) =
      expectation wU (fun u => expectation wE (fun j => h u (schurLift μ_B L_B u (eps j)))) := by
  unfold expectation
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact schur_antithetic_cond_unbiased μ_B L_B h wE eps neg hinv hneg hw_sym u

omit [Fintype U] in
/-- Conditional variance non-degradation of antithetic Schur lifting for any leaf `h`. -/
theorem schur_antithetic_cond_variance_le
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (h : U → (Fin m → ℝ) → ℝ)
    (wE : I → ℝ) (eps : I → Fin k → ℝ) (neg : I → I)
    (hinv : Function.Involutive neg)
    (hneg : ∀ j, eps (neg j) = -eps j)
    (hw_nonneg : ∀ j, 0 ≤ wE j)
    (hw_sym : ∀ j, wE (neg j) = wE j)
    (u : U) :
    variance wE (fun j => schurAntithetic μ_B L_B h u (eps j)) ≤
      variance wE (fun j => h u (schurLift μ_B L_B u (eps j))) := by
  have hfun : (fun j => schurAntithetic μ_B L_B h u (eps j)) =
      antithetic neg (fun r => h u (schurLift μ_B L_B u (eps r))) :=
    funext (schurAntithetic_eq_antithetic μ_B L_B h eps neg hneg u)
  rw [hfun]
  exact antithetic_variance_le hinv hw_nonneg hw_sym _

omit [Fintype U] in
/-- For every linear leaf functional `h u θ = a u + dotProduct (c u) θ`, antithetic Schur
lifting evaluates identically to the conditional mean `a u + dotProduct (c u) (μ_B u)`. -/
theorem schur_antithetic_linear_eq
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (a : U → ℝ) (c : U → Fin m → ℝ)
    (u : U) (e : Fin k → ℝ) :
    schurAntithetic μ_B L_B (fun u' θ => a u' + dotProduct (c u') θ) u e =
      a u + dotProduct (c u) (μ_B u) := by
  unfold schurAntithetic schurLift schurLiftNeg
  dsimp only
  rw [dotProduct_add, dotProduct_sub]
  ring

omit [Fintype U] in
/-- For every linear leaf functional `h u θ = a u + dotProduct (c u) θ`, antithetic Schur
lifting reduces conditional variance given `u` to exactly `0`. -/
theorem schur_antithetic_linear_cond_variance_zero
    (μ_B : U → Fin m → ℝ) (L_B : U → Matrix (Fin m) (Fin k) ℝ)
    (a : U → ℝ) (c : U → Fin m → ℝ)
    (wE : I → ℝ) (hw_sum : ∑ j : I, wE j = 1)
    (eps : I → Fin k → ℝ) (u : U) :
    variance wE
      (fun j => schurAntithetic μ_B L_B (fun u' θ => a u' + dotProduct (c u') θ) u (eps j)) =
        0 := by
  have hfun :
      (fun j => schurAntithetic μ_B L_B (fun u' θ => a u' + dotProduct (c u') θ) u (eps j)) =
        fun _ => a u + dotProduct (c u) (μ_B u) :=
    funext fun j => schur_antithetic_linear_eq μ_B L_B a c u (eps j)
  rw [hfun]
  exact variance_const hw_sum _

end SchurLifting

/-! ## 3. Adaptive Defensive Mixture `χ²` Bound & Kish ESS Floor Recovery (`numenomics#78`) -/

section DefensiveMixture

variable {M : ℕ}

/-- Defensive mixture proposal `q_mix α i = (1 - α) * q_fit i + α * q_def i`. -/
def qMix (α : ℝ) (q_fit q_def : Fin M → ℝ) (i : Fin M) : ℝ :=
  (1 - α) * q_fit i + α * q_def i

/-- Importance-weight second moment `∫ π² / q = 1 + χ²(π || q)`. -/
def secondMoment (π q : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (π i) ^ 2 / q i

/-- Pearson `χ²`-divergence `χ²(π || q) = secondMoment π q - 1`. -/
def chi2Div (π q : Fin M → ℝ) : ℝ :=
  secondMoment π q - 1

/-- Ideal Kish ESS fraction `1 / (1 + χ²(π || q)) = 1 / secondMoment π q`. -/
def idealEssFrac (π q : Fin M → ℝ) : ℝ :=
  1 / secondMoment π q

/-- Strict positivity of the defensive mixture for `α ∈ (0, 1)`. -/
theorem qMix_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 < q_fit i) (hdef : ∀ i, 0 < q_def i) (i : Fin M) :
    0 < qMix α q_fit q_def i := by
  unfold qMix
  have h1 : 0 < (1 - α) * q_fit i := mul_pos (sub_pos.mpr hα1) (hfit i)
  have h2 : 0 < α * q_def i := mul_pos hα0 (hdef i)
  linarith

/-- Normalization of the defensive mixture when both components sum to `1`. -/
theorem qMix_sum_eq_one (α : ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit_sum : ∑ i : Fin M, q_fit i = 1) (hdef_sum : ∑ i : Fin M, q_def i = 1) :
    ∑ i : Fin M, qMix α q_fit q_def i = 1 := by
  unfold qMix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfit_sum, hdef_sum]
  ring

private lemma nonempty_of_sum_eq_one {p : Fin M → ℝ} (hsum : ∑ i : Fin M, p i = 1) :
    Nonempty (Fin M) := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hsum

/-- Strict positivity of `secondMoment π q` for strictly positive distributions. -/
theorem secondMoment_pos {π q : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hq_pos : ∀ i, 0 < q i) :
    0 < secondMoment π q := by
  obtain ⟨i₀⟩ := nonempty_of_sum_eq_one hπ_sum
  unfold secondMoment
  exact Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hπ_pos i)) (hq_pos i))
    ⟨i₀, Finset.mem_univ i₀⟩

/-- Exact self second moment: `secondMoment π π = 1`. -/
theorem secondMoment_self {π : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1) :
    secondMoment π π = 1 := by
  unfold secondMoment
  have h : ∑ i : Fin M, (π i) ^ 2 / π i = ∑ i : Fin M, π i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : π i ≠ 0 := (hπ_pos i).ne'
    field_simp [hne]
  rw [h, hπ_sum]

/-- Cauchy-Schwarz lower bound `1 ≤ secondMoment π q` (equivalently `0 ≤ χ²(π || q)`). -/
theorem secondMoment_ge_one {π q : Fin M → ℝ}
    (hπ_sum : ∑ i : Fin M, π i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin M, q i = 1) :
    1 ≤ secondMoment π q := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun i => π i / Real.sqrt (q i)) (fun i => Real.sqrt (q i))
  have hlhs : ∑ i : Fin M, (π i / Real.sqrt (q i)) * Real.sqrt (q i) = 1 := by
    calc
      ∑ i : Fin M, (π i / Real.sqrt (q i)) * Real.sqrt (q i)
          = ∑ i : Fin M, π i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact div_mul_cancel₀ (π i) (Real.sqrt_pos.mpr (hq_pos i)).ne'
      _ = 1 := hπ_sum
  have hrhs1 : ∑ i : Fin M, (π i / Real.sqrt (q i)) ^ 2 = secondMoment π q := by
    unfold secondMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hq_pos i).le]
  have hrhs2 : ∑ i : Fin M, (Real.sqrt (q i)) ^ 2 = 1 := by
    calc
      ∑ i : Fin M, (Real.sqrt (q i)) ^ 2 = ∑ i : Fin M, q i := by
        refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq_pos i).le
      _ = 1 := hq_sum
  rw [hlhs, hrhs1, hrhs2, one_pow, mul_one] at hcs
  exact hcs

/-- Nonnegativity of `χ²(π || q)`. -/
theorem chi2Div_nonneg {π q : Fin M → ℝ}
    (hπ_sum : ∑ i : Fin M, π i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin M, q i = 1) :
    0 ≤ chi2Div π q := by
  unfold chi2Div
  linarith [secondMoment_ge_one hπ_sum hq_pos hq_sum]

/-- First regime of the exact two-regime `χ²` upper bound (fitted-proposal regime):
`secondMoment π (qMix α q_fit q_def) ≤ (1 / (1 - α)) * secondMoment π q_fit`. -/
theorem secondMoment_qMix_le_fit {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (π : Fin M → ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 < q_fit i) (hdef : ∀ i, 0 ≤ q_def i) :
    secondMoment π (qMix α q_fit q_def) ≤ (1 / (1 - α)) * secondMoment π q_fit := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  unfold secondMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlow : (1 - α) * q_fit i ≤ qMix α q_fit q_def i := by
    unfold qMix
    linarith [mul_nonneg hα0 (hdef i)]
  have hdiv : (π i) ^ 2 / qMix α q_fit q_def i ≤ (π i) ^ 2 / ((1 - α) * q_fit i) :=
    div_le_div_of_nonneg_left (sq_nonneg (π i)) (mul_pos h1mα (hfit i)) hlow
  have heq : (π i) ^ 2 / ((1 - α) * q_fit i) = (1 / (1 - α)) * ((π i) ^ 2 / q_fit i) := by
    field_simp [h1mα.ne', (hfit i).ne']
  exact heq ▸ hdiv

/-- Second regime of the exact two-regime `χ²` upper bound (defensive heavy-tail regime):
`secondMoment π (qMix α q_fit q_def) ≤ (1 / α) * secondMoment π q_def`. -/
theorem secondMoment_qMix_le_def {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (π : Fin M → ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 ≤ q_fit i) (hdef : ∀ i, 0 < q_def i) :
    secondMoment π (qMix α q_fit q_def) ≤ (1 / α) * secondMoment π q_def := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  unfold secondMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlow : α * q_def i ≤ qMix α q_fit q_def i := by
    unfold qMix
    linarith [mul_nonneg h1mα (hfit i)]
  have hdiv : (π i) ^ 2 / qMix α q_fit q_def i ≤ (π i) ^ 2 / (α * q_def i) :=
    div_le_div_of_nonneg_left (sq_nonneg (π i)) (mul_pos hα0 (hdef i)) hlow
  have heq : (π i) ^ 2 / (α * q_def i) = (1 / α) * ((π i) ^ 2 / q_def i) := by
    field_simp [hα0.ne', (hdef i).ne']
  exact heq ▸ hdiv

/-- Exact two-regime upper bound on `secondMoment π (qMix α q_fit q_def)`. -/
theorem secondMoment_qMix_two_regime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : Fin M → ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 < q_fit i) (hdef : ∀ i, 0 < q_def i) :
    secondMoment π (qMix α q_fit q_def) ≤ (1 / (1 - α)) * secondMoment π q_fit ∧
      secondMoment π (qMix α q_fit q_def) ≤ (1 / α) * secondMoment π q_def :=
  ⟨secondMoment_qMix_le_fit hα0.le hα1 π hfit (fun i => (hdef i).le),
   secondMoment_qMix_le_def hα0 hα1.le π (fun i => (hfit i).le) hdef⟩

/-- Convexity of `secondMoment π (qMix α q_fit q_def)` in the defensive weight `α`. -/
theorem secondMoment_qMix_convex {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : Fin M → ℝ) {q_fit q_def : Fin M → ℝ}
    (hfit : ∀ i, 0 < q_fit i) (hdef : ∀ i, 0 < q_def i) :
    secondMoment π (qMix α q_fit q_def) ≤
      (1 - α) * secondMoment π q_fit + α * secondMoment π q_def := by
  unfold secondMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set u := q_fit i
  set v := q_def i
  have hu : 0 < u := hfit i
  have hv : 0 < v := hdef i
  have hm : 0 < qMix α q_fit q_def i := by
    unfold qMix
    have h1 : 0 ≤ (1 - α) * u := mul_nonneg (sub_nonneg.mpr hα1) hu.le
    have h2 : 0 ≤ α * v := mul_nonneg hα0 hv.le
    by_cases h : α = 0
    · subst h; simpa using hu
    · linarith [mul_pos (lt_of_le_of_ne hα0 (Ne.symm h)) hv]
  have hterm : 1 ≤ qMix α q_fit q_def i * ((1 - α) / u + α / v) := by
    unfold qMix
    have hdiff : ((1 - α) * u + α * v) * ((1 - α) / u + α / v) - 1 =
        α * (1 - α) * (u - v) ^ 2 / (u * v) := by
      field_simp [hu.ne', hv.ne']
      ring
    have hnn : 0 ≤ α * (1 - α) * (u - v) ^ 2 / (u * v) :=
      div_nonneg (mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _))
        (mul_pos hu hv).le
    linarith
  have hmul : (π i) ^ 2 ≤ qMix α q_fit q_def i * ((π i) ^ 2 * ((1 - α) / u + α / v)) := by
    calc
      (π i) ^ 2 = (π i) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (π i) ^ 2 * (qMix α q_fit q_def i * ((1 - α) / u + α / v)) :=
          mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
      _ = qMix α q_fit q_def i * ((π i) ^ 2 * ((1 - α) / u + α / v)) := by ring
  rw [div_le_iff₀ hm]
  calc
    (π i) ^ 2 ≤ qMix α q_fit q_def i * ((π i) ^ 2 * ((1 - α) / u + α / v)) := hmul
    _ = ((1 - α) * ((π i) ^ 2 / u) + α * ((π i) ^ 2 / v)) * qMix α q_fit q_def i := by ring

/-- On an exact-fit target (`q_fit = π`), `secondMoment π (qMix α π q_def) ≤ 1 / (1 - α)`. -/
theorem secondMoment_qMix_exact_fit_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {π q_def : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hdef : ∀ i, 0 ≤ q_def i) :
    secondMoment π (qMix α π q_def) ≤ 1 / (1 - α) := by
  have h := secondMoment_qMix_le_fit hα0 hα1 π hπ_pos hdef
  rw [secondMoment_self hπ_pos hπ_sum, mul_one] at h
  exact h

/-- On an exact-fit target (`q_fit = π`), the ideal Kish ESS fraction is at least `1 - α`. -/
theorem idealEssFrac_qMix_exact_fit_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {π q_def : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hdef : ∀ i, 0 ≤ q_def i) :
    1 - α ≤ idealEssFrac π (qMix α π q_def) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hm_pos : ∀ i, 0 < qMix α π q_def i := fun i => by
    unfold qMix
    linarith [mul_pos h1mα (hπ_pos i), mul_nonneg hα0 (hdef i)]
  have hsm_pos : 0 < secondMoment π (qMix α π q_def) := secondMoment_pos hπ_pos hπ_sum hm_pos
  have hsm_le : secondMoment π (qMix α π q_def) ≤ 1 / (1 - α) :=
    secondMoment_qMix_exact_fit_le hα0 hα1 hπ_pos hπ_sum hdef
  unfold idealEssFrac
  have hinv := one_div_le_one_div_of_le hsm_pos hsm_le
  simpa [one_div_one_div] using hinv

/-- Monotonicity of `secondMoment π (qMix α π q_def)` in defensive weight `α` on an exact-fit
target (`q_fit = π`): smaller defensive weight strictly reduces or preserves `χ²`. -/
theorem secondMoment_qMix_exact_fit_mono {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂1 : α₂ < 1)
    {π q_def : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hdef_pos : ∀ i, 0 < q_def i) (hdef_sum : ∑ i : Fin M, q_def i = 1) :
    secondMoment π (qMix α₁ π q_def) ≤ secondMoment π (qMix α₂ π q_def) := by
  have hα₁1 : α₁ < 1 := lt_of_le_of_lt hα₁₂ hα₂1
  have hα₂0 : 0 ≤ α₂ := le_trans hα₁0 hα₁₂
  have hm₁ : ∀ i, 0 < qMix α₁ π q_def i := fun i => by
    unfold qMix
    linarith [mul_pos (sub_pos.mpr hα₁1) (hπ_pos i), mul_nonneg hα₁0 (hdef_pos i).le]
  have hm₂ : ∀ i, 0 < qMix α₂ π q_def i := fun i => by
    unfold qMix
    linarith [mul_pos (sub_pos.mpr hα₂1) (hπ_pos i), mul_nonneg hα₂0 (hdef_pos i).le]
  have hdiff_eq : secondMoment π (qMix α₂ π q_def) - secondMoment π (qMix α₁ π q_def) =
      (α₂ - α₁) * ∑ i : Fin M, (π i - q_def i) *
        ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1) := by
    have hzero : ∑ i : Fin M, (π i - q_def i) = 0 := by
      rw [Finset.sum_sub_distrib, hπ_sum, hdef_sum, sub_self]
    have hsum_eq :
        ∑ i : Fin M, (π i - q_def i) *
          ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1) =
        ∑ i : Fin M, (π i - q_def i) *
          ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i)) := by
      have : ∑ i : Fin M, (π i - q_def i) *
            ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1) =
          (∑ i : Fin M, (π i - q_def i) *
            ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i))) -
          ∑ i : Fin M, (π i - q_def i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hzero, sub_zero]
    rw [hsum_eq]
    unfold secondMoment
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (hm₁ i).ne'
    have h2 := (hm₂ i).ne'
    have hsub : qMix α₁ π q_def i - qMix α₂ π q_def i = (α₂ - α₁) * (π i - q_def i) := by
      unfold qMix; ring
    field_simp [h1, h2]
    rw [hsub]
    ring
  have hterm_nonneg : ∀ i : Fin M,
      0 ≤ (π i - q_def i) * ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1) := by
    intro i
    have hp := mul_pos (hm₁ i) (hm₂ i)
    have hfac : (π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1 =
        (π i - q_def i) * (α₁ * qMix α₂ π q_def i + α₂ * π i) /
          (qMix α₁ π q_def i * qMix α₂ π q_def i) := by
      have h1 := (hm₁ i).ne'
      have h2 := (hm₂ i).ne'
      have hprod : π i ^ 2 - qMix α₁ π q_def i * qMix α₂ π q_def i =
          (π i - q_def i) * (α₁ * qMix α₂ π q_def i + α₂ * π i) := by
        unfold qMix; ring
      field_simp [h1, h2]
      linarith [hprod]
    rw [hfac]
    have hnum : 0 ≤ (π i - q_def i) * ((π i - q_def i) * (α₁ * qMix α₂ π q_def i + α₂ * π i)) := by
      have hpos : 0 ≤ α₁ * qMix α₂ π q_def i + α₂ * π i :=
        add_nonneg (mul_nonneg hα₁0 (hm₂ i).le) (mul_nonneg hα₂0 (hπ_pos i).le)
      have heq : (π i - q_def i) * ((π i - q_def i) * (α₁ * qMix α₂ π q_def i + α₂ * π i)) =
          (π i - q_def i) ^ 2 * (α₁ * qMix α₂ π q_def i + α₂ * π i) := by ring
      rw [heq]
      exact mul_nonneg (sq_nonneg _) hpos
    rw [← mul_div_assoc]
    exact div_nonneg hnum hp.le
  have hsum_nonneg : 0 ≤ ∑ i : Fin M, (π i - q_def i) *
      ((π i) ^ 2 / (qMix α₁ π q_def i * qMix α₂ π q_def i) - 1) :=
    Finset.sum_nonneg fun i _ => hterm_nonneg i
  have hdiff_nonneg : 0 ≤ secondMoment π (qMix α₂ π q_def) - secondMoment π (qMix α₁ π q_def) := by
    rw [hdiff_eq]
    exact mul_nonneg (sub_nonneg.mpr hα₁₂) hsum_nonneg
  linarith

/-- Anti-monotonicity of the ideal Kish ESS fraction on an exact-fit target: shrinking the
defensive weight from `α₂` down to `α₁` can only improve ESS. -/
theorem idealEssFrac_qMix_exact_fit_anti {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂1 : α₂ < 1)
    {π q_def : Fin M → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin M, π i = 1)
    (hdef_pos : ∀ i, 0 < q_def i) (hdef_sum : ∑ i : Fin M, q_def i = 1) :
    idealEssFrac π (qMix α₂ π q_def) ≤ idealEssFrac π (qMix α₁ π q_def) := by
  have hα₁1 : α₁ < 1 := lt_of_le_of_lt hα₁₂ hα₂1
  have hm₁ : ∀ i, 0 < qMix α₁ π q_def i := fun i => by
    unfold qMix
    linarith [mul_pos (sub_pos.mpr hα₁1) (hπ_pos i), mul_nonneg hα₁0 (hdef_pos i).le]
  have hsm_pos : 0 < secondMoment π (qMix α₁ π q_def) := secondMoment_pos hπ_pos hπ_sum hm₁
  have hmono := secondMoment_qMix_exact_fit_mono hα₁0 hα₁₂ hα₂1 hπ_pos hπ_sum hdef_pos hdef_sum
  unfold idealEssFrac
  exact one_div_le_one_div_of_le hsm_pos hmono

/-- Concrete Cascade v0.6 (`numenomics#78`) theorem:
shrinking the defensive weight from `α₁ = 12/100` (v0.5/166 default) to `α₂ = 2/100`
(adaptive Round-2 shrink when `k̂ ≤ 0.15`):
1. raises the exact-fit Kish ESS floor from `88/100` to `98/100` (`(98 : ℝ)/100 > 88/100`);
2. never decreases the exact-fit Kish ESS fraction;
3. still guarantees finite defensive tail protection
   `secondMoment π (qMix (2/100) q_fit q_def) ≤ 50 * secondMoment π q_def` for every `q_fit`. -/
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
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · have h := idealEssFrac_qMix_exact_fit_ge (α := (12 : ℝ) / 100) (by norm_num) (by norm_num)
      hπ_pos hπ_sum (fun i => (hdef_pos i).le)
    linarith
  · have h := idealEssFrac_qMix_exact_fit_ge (α := (2 : ℝ) / 100) (by norm_num) (by norm_num)
      hπ_pos hπ_sum (fun i => (hdef_pos i).le)
    linarith
  · exact idealEssFrac_qMix_exact_fit_anti (α₁ := (2 : ℝ) / 100) (α₂ := (12 : ℝ) / 100)
      (by norm_num) (by norm_num) (by norm_num) hπ_pos hπ_sum hdef_pos hdef_sum
  · have h := secondMoment_qMix_le_def (α := (2 : ℝ) / 100) (by norm_num) (by norm_num)
      π (fun i => (hπ_pos i).le) hdef_pos
    have hcoef : (1 : ℝ) / ((2 : ℝ) / 100) = 50 := by norm_num
    rwa [hcoef] at h
  · have h := secondMoment_qMix_le_def (α := (2 : ℝ) / 100) (by norm_num) (by norm_num)
      π (fun i => (hfit_pos i).le) hdef_pos
    have hcoef : (1 : ℝ) / ((2 : ℝ) / 100) = 50 := by norm_num
    rwa [hcoef] at h

end DefensiveMixture

/-! ## 4. Strict T1 Certification Gate Bounds (`numenomics#76`) -/

section T1Gate

variable {N : ℕ}

/-- Kish effective sample size `ESS(w) = 1 / ∑ i, (w i)²` for normalized weights `w`. -/
def kishEss (w : Fin N → ℝ) : ℝ :=
  1 / ∑ i : Fin N, (w i) ^ 2

lemma weight_le_one {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) (i : Fin N) :
    w i ≤ 1 := by
  have h := Finset.single_le_sum (f := w) (fun j _ => hw_nonneg j) (Finset.mem_univ i)
  linarith

lemma sum_sq_pos_of_sum_eq_one {w : Fin N → ℝ} (hw_sum : ∑ i : Fin N, w i = 1) :
    0 < ∑ i : Fin N, (w i) ^ 2 := by
  have hex : ∃ i : Fin N, w i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ∑ i : Fin N, w i = 0 := Finset.sum_eq_zero fun i _ => h i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => sq_nonneg (w i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

lemma sum_sq_le_one {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) :
    ∑ i : Fin N, (w i) ^ 2 ≤ 1 := by
  calc
    ∑ i : Fin N, (w i) ^ 2 ≤ ∑ i : Fin N, w i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 := hw_nonneg i
      have h1 := weight_le_one hw_nonneg hw_sum i
      nlinarith
    _ = 1 := hw_sum

lemma one_le_mul_sum_sq {w : Fin N → ℝ} (hw_sum : ∑ i : Fin N, w i = 1) :
    1 ≤ (N : ℝ) * ∑ i : Fin N, (w i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ : Fin N => (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hw_sum] at hcs
  exact hcs

/-- Lower bound `1 ≤ kishEss w` for normalized nonnegative weights. -/
theorem kishEss_ge_one {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) :
    1 ≤ kishEss w := by
  unfold kishEss
  exact (one_le_div (sum_sq_pos_of_sum_eq_one hw_sum)).mpr (sum_sq_le_one hw_nonneg hw_sum)

/-- Upper bound `kishEss w ≤ N` for normalized weights (Cauchy-Schwarz). -/
theorem kishEss_le_card {w : Fin N → ℝ} (hw_sum : ∑ i : Fin N, w i = 1) :
    kishEss w ≤ (N : ℝ) := by
  unfold kishEss
  have hpos := sum_sq_pos_of_sum_eq_one hw_sum
  rw [div_le_iff₀ hpos]
  exact one_le_mul_sum_sq hw_sum

/-- Combined Kish ESS bounds `1 ≤ kishEss w ≤ N`. -/
theorem kishEss_bounds {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) :
    1 ≤ kishEss w ∧ kishEss w ≤ (N : ℝ) :=
  ⟨kishEss_ge_one hw_nonneg hw_sum, kishEss_le_card hw_sum⟩

/-- Tightness of the upper bound: uniform weights attain `kishEss = N`. -/
theorem kishEss_uniform (hN : 0 < N) :
    kishEss (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) = (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold kishEss
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- Tightness of the lower bound: a point mass attains `kishEss = 1`. -/
theorem kishEss_delta (i₀ : Fin N) :
    kishEss (fun i : Fin N => if i = i₀ then (1 : ℝ) else 0) = 1 := by
  unfold kishEss
  have hsum : ∑ i : Fin N, (if i = i₀ then (1 : ℝ) else 0) ^ 2 = 1 := by
    trans ∑ i : Fin N, if i = i₀ then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    · simp
  rw [hsum, div_one]

/-- Squared max-weight anti-degeneracy certificate:
if `kishEss w ≥ c * N` (with `c > 0`), then `(w i)² ≤ 1 / (c * N)` for every `i`. -/
theorem weight_sq_le_of_kishEss_ge {w : Fin N → ℝ}
    (hw_sum : ∑ i : Fin N, w i = 1)
    {c : ℝ} (hc : 0 < c) (hgate : c * (N : ℝ) ≤ kishEss w) (i : Fin N) :
    (w i) ^ 2 ≤ 1 / (c * (N : ℝ)) := by
  obtain ⟨i₀⟩ := nonempty_of_sum_eq_one hw_sum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h0; subst h0; exact Fin.elim0 i₀))
  have hcN : 0 < c * (N : ℝ) := mul_pos hc hNpos
  have hsum_pos : 0 < ∑ j : Fin N, (w j) ^ 2 := sum_sq_pos_of_sum_eq_one hw_sum
  have hsum_le : ∑ j : Fin N, (w j) ^ 2 ≤ 1 / (c * (N : ℝ)) := by
    unfold kishEss at hgate
    rw [le_div_iff₀ hsum_pos] at hgate
    rw [le_div_iff₀ hcN]
    linarith
  have hsingle : (w i) ^ 2 ≤ ∑ j : Fin N, (w j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (w j) ^ 2) (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  exact le_trans hsingle hsum_le

/-- Linear max-weight anti-degeneracy certificate:
if `kishEss w ≥ c * N` (with `c > 0`), then `w i ≤ 1 / √(c * N)` for every `i`. -/
theorem weight_le_of_kishEss_ge {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1)
    {c : ℝ} (hc : 0 < c) (hgate : c * (N : ℝ) ≤ kishEss w) (i : Fin N) :
    w i ≤ 1 / Real.sqrt (c * (N : ℝ)) := by
  have hsq := weight_sq_le_of_kishEss_ge hw_sum hc hgate i
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (hw_nonneg i), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hsqrt
  exact hsqrt

/-- Concrete Cascade v0.6 T1 certification gate (`numenomics#76`, `c = 55/100`):
every normalized weight satisfies `(w i)² ≤ 1 / ((55/100) * N)` and
`w i ≤ 1 / √((55/100) * N)`. -/
theorem cascade_v06_t1_gate_max_weight {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1)
    (hgate : ((55 : ℝ) / 100) * (N : ℝ) ≤ kishEss w) (i : Fin N) :
    (w i) ^ 2 ≤ 1 / (((55 : ℝ) / 100) * (N : ℝ)) ∧
      w i ≤ 1 / Real.sqrt (((55 : ℝ) / 100) * (N : ℝ)) :=
  ⟨weight_sq_le_of_kishEss_ge hw_sum (by norm_num) hgate i,
   weight_le_of_kishEss_ge hw_nonneg hw_sum (by norm_num) hgate i⟩

end T1Gate

end Cascade.Bridges.AntitheticDefensiveV06

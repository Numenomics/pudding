module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Exact runtime identities for `numenomics-sbi`

Formalizes the mathematical equivalences underlying four zero-approximation
runtime optimizations in `numenomics-sbi`:

1. **ResMLP analytical Jacobian trace** (`tailflow.rs`): exact trace of the
   2-layer residual SiLU MLP velocity field equals the matrix trace
   `tr(W₂ (I + diag(σ₁') W₁) diag(σ₀') W₀ₓ)` and factors into the bilinear form
   `∑ k, P k k * σ₀'(z₀ k) + ∑ m, ∑ k, σ₁'(z₁ m) * (W₁ m k * P k m) * σ₀'(z₀ k)`
   with `P = W₀ₓ W₂`, independent of weight-gradient terms.
2. **Bandwidth-scaling Mahalanobis & log-det identity** (`prism/local_kde.rs`):
   for `h > 0` and Cholesky factor `L₀`, `(h L₀)⁻¹ (u - c) = h⁻¹ (L₀⁻¹ (u - c))`,
   so `‖(h L₀)⁻¹ (u - c)‖² = ‖L₀⁻¹ (u - c)‖² / h²` and
   `log |det(h L₀)| = d log h + log |det L₀|`.
3. **IRLS iteration-0 permutation invariance** (`calibration.rs`): at `w^(0) = 0`,
   the logistic Fisher weights `p_r (1 - p_r) = 1/4` do not depend on the
   permutation labels, so `H₀ = (1 / (8n)) Φᵀ Φ + diag(reg)` is identical across
   all permutations and strictly positive definite whenever `n ≥ 1` and `reg > 0`.
4. **Column-major transpose GEMM equivalence** (`nn.rs`): `(X Wᵀ)ᵀ = W Xᵀ`,
   `(dYᵀ X)ᵀ = Xᵀ dY`, and `(dY W)ᵀ = Wᵀ dYᵀ`. -/

@[expose] public section
noncomputable section
namespace Prism.ExactRuntime
open Real Matrix

-- ============================================================================
-- 1. ResMLP Analytical Jacobian Trace & Bilinear Factorization
-- ============================================================================

/-- Logistic sigmoid `1 / (1 + exp(-x))`. -/
def sigmoid (x : ℝ) : ℝ := (1 + exp (-x))⁻¹

/-- Smooth activation `SiLU(x) = x * sigmoid(x)`. -/
def silu (x : ℝ) : ℝ := x * sigmoid x

/-- Analytical derivative `SiLU'(x) = sigmoid(x) * (1 + x * (1 - sigmoid(x)))`. -/
def siluDeriv (x : ℝ) : ℝ := sigmoid x * (1 + x * (1 - sigmoid x))

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  positivity

theorem sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid
  norm_num

theorem one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = exp (-x) * sigmoid x := by
  unfold sigmoid
  have hpos : (0 : ℝ) < 1 + exp (-x) := by positivity
  field_simp [hpos.ne']
  ring

theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hpos : (0 : ℝ) < 1 + exp (-x) := by positivity
  have hden : HasDerivAt (fun t => 1 + exp (-t)) (-exp (-x)) x := by
    have h1 := ((hasDerivAt_id x).neg.exp).const_add (1 : ℝ)
    simpa [mul_comm] using h1
  have hinv := hden.inv hpos.ne'
  convert hinv using 1
  · ext t
    rfl
  · rw [one_sub_sigmoid]
    unfold sigmoid
    field_simp [hpos.ne']

theorem hasDerivAt_silu (x : ℝ) : HasDerivAt silu (siluDeriv x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_sigmoid x)
  convert h using 1
  · ext t
    rfl
  · unfold siluDeriv
    simp only [id_eq]
    ring

/-- First hidden pre-activation `z₀(x) = W₀ₓ x + b₀`. -/
def resMlpZ0 {D H : ℕ} (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) : Fin H → ℝ :=
  W0x.mulVec x + b0

/-- First hidden post-activation `h₀(x) = σ₀(z₀(x))`. -/
def resMlpH0 {D H : ℕ} (σ₀ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) : Fin H → ℝ :=
  fun k => σ₀ (resMlpZ0 W0x b0 x k)

/-- Second hidden pre-activation `z₁(x) = W₁ h₀(x) + b₁`. -/
def resMlpZ1 {D H : ℕ} (σ₀ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ) (x : Fin D → ℝ) : Fin H → ℝ :=
  W1.mulVec (resMlpH0 σ₀ W0x b0 x) + b1

/-- Residual hidden representation `h₁(x) = h₀(x) + σ₁(z₁(x))`. -/
def resMlpH1 {D H : ℕ} (σ₀ σ₁ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ) (x : Fin D → ℝ) : Fin H → ℝ :=
  fun m => resMlpH0 σ₀ W0x b0 x m + σ₁ (resMlpZ1 σ₀ W0x b0 W1 b1 x m)

/-- Output of the 2-hidden-layer residual MLP `f(x) = W₂ h₁(x) + b₂`. -/
def resMlp {D H : ℕ} (σ₀ σ₁ : ℝ → ℝ)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (b2 : Fin D → ℝ)
    (x : Fin D → ℝ) : Fin D → ℝ :=
  W2.mulVec (resMlpH1 σ₀ σ₁ W0x b0 W1 b1 x) + b2

/-- Analytical Jacobian `J = W₂ (I + diag(σ₁'(z₁)) W₁) diag(σ₀'(z₀)) W₀ₓ`. -/
def resMlpJacobian {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (W1 : Matrix (Fin H) (Fin H) ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (s0' s1' : Fin H → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  W2 * ((1 : Matrix (Fin H) (Fin H) ℝ) + Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x

/-- Coordinate perturbation `x + t e_j`. -/
def perturb {D : ℕ} (x : Fin D → ℝ) (j : Fin D) (t : ℝ) : Fin D → ℝ :=
  Function.update x j (x j + t)

private lemma perturb_zero {D : ℕ} (x : Fin D → ℝ) (j : Fin D) :
    perturb x j 0 = x := by
  ext l
  unfold perturb
  by_cases h : l = j
  · subst h; simp
  · simp [h]

private lemma hasDerivAt_resMlpZ0 {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) (k : Fin H) (j : Fin D) :
    HasDerivAt (fun t => resMlpZ0 W0x b0 (perturb x j t) k) (W0x k j) 0 := by
  have hfun : (fun t => resMlpZ0 W0x b0 (perturb x j t) k) =
      (fun t => W0x k j * t + resMlpZ0 W0x b0 x k) := by
    funext t
    simp only [resMlpZ0, Pi.add_apply, Matrix.mulVec, dotProduct, perturb]
    have hsum :
        (∑ l : Fin D, W0x k l * Function.update x j (x j + t) l) =
          W0x k j * t + ∑ l : Fin D, W0x k l * x l := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun l : Fin D => W0x k l * Function.update x j (x j + t) l) (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun l : Fin D => W0x k l * x l) (Finset.mem_univ j)
      have heq : ∑ l ∈ Finset.univ.erase j, W0x k l * Function.update x j (x j + t) l =
          ∑ l ∈ Finset.univ.erase j, W0x k l * x l := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [← h1, ← h2, heq, Function.update_self]
      ring
    linarith
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (W0x k j)).add_const (resMlpZ0 W0x b0 x k)

private lemma hasDerivAt_resMlpH0 {D H : ℕ} {σ₀ σ₀' : ℝ → ℝ}
    (hσ₀ : ∀ u, HasDerivAt σ₀ (σ₀' u) u)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) (k : Fin H) (j : Fin D) :
    HasDerivAt (fun t => resMlpH0 σ₀ W0x b0 (perturb x j t) k)
      (σ₀' (resMlpZ0 W0x b0 x k) * W0x k j) 0 := by
  have hz := hasDerivAt_resMlpZ0 W0x b0 x k j
  have hcomp := (hσ₀ (resMlpZ0 W0x b0 (perturb x j 0) k)).comp (0 : ℝ) hz
  rw [perturb_zero] at hcomp
  exact hcomp

private lemma hasDerivAt_resMlpZ1 {D H : ℕ} {σ₀ σ₀' : ℝ → ℝ}
    (hσ₀ : ∀ u, HasDerivAt σ₀ (σ₀' u) u)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (x : Fin D → ℝ) (m : Fin H) (j : Fin D) :
    HasDerivAt (fun t => resMlpZ1 σ₀ W0x b0 W1 b1 (perturb x j t) m)
      (∑ k : Fin H, W1 m k * (σ₀' (resMlpZ0 W0x b0 x k) * W0x k j)) 0 := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin H)),
      HasDerivAt (fun t => W1 m k * resMlpH0 σ₀ W0x b0 (perturb x j t) k)
        (W1 m k * (σ₀' (resMlpZ0 W0x b0 x k) * W0x k j)) 0 :=
    fun k _ => (hasDerivAt_resMlpH0 hσ₀ W0x b0 x k j).const_mul (W1 m k)
  have hsum := HasDerivAt.sum hterm
  have hadd := hsum.add_const (b1 m)
  convert hadd using 1
  ext t
  simp [resMlpZ1, Matrix.mulVec, dotProduct]

private lemma hasDerivAt_resMlpH1 {D H : ℕ} {σ₀ σ₀' σ₁ σ₁' : ℝ → ℝ}
    (hσ₀ : ∀ u, HasDerivAt σ₀ (σ₀' u) u) (hσ₁ : ∀ u, HasDerivAt σ₁ (σ₁' u) u)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (x : Fin D → ℝ) (m : Fin H) (j : Fin D) :
    HasDerivAt (fun t => resMlpH1 σ₀ σ₁ W0x b0 W1 b1 (perturb x j t) m)
      (σ₀' (resMlpZ0 W0x b0 x m) * W0x m j +
        σ₁' (resMlpZ1 σ₀ W0x b0 W1 b1 x m) *
          ∑ k : Fin H, W1 m k * (σ₀' (resMlpZ0 W0x b0 x k) * W0x k j)) 0 := by
  have hh0 := hasDerivAt_resMlpH0 hσ₀ W0x b0 x m j
  have hz1 := hasDerivAt_resMlpZ1 hσ₀ W0x b0 W1 b1 x m j
  have hs1 := (hσ₁ (resMlpZ1 σ₀ W0x b0 W1 b1 (perturb x j 0) m)).comp (0 : ℝ) hz1
  rw [perturb_zero] at hs1
  exact hh0.add hs1

/-- Exact coordinate partial derivative `∂f_i / ∂x_j` of the 2-layer ResMLP matches
entry `(i, j)` of the analytical Jacobian `W₂ (I + diag(σ₁') W₁) diag(σ₀') W₀ₓ`. -/
theorem hasDerivAt_resMlp_entry {D H : ℕ} {σ₀ σ₀' σ₁ σ₁' : ℝ → ℝ}
    (hσ₀ : ∀ u, HasDerivAt σ₀ (σ₀' u) u) (hσ₁ : ∀ u, HasDerivAt σ₁ (σ₁' u) u)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (b2 : Fin D → ℝ)
    (x : Fin D → ℝ) (i j : Fin D) :
    HasDerivAt (fun t => resMlp σ₀ σ₁ W0x b0 W1 b1 W2 b2 (perturb x j t) i)
      (resMlpJacobian W0x W1 W2
        (fun k => σ₀' (resMlpZ0 W0x b0 x k))
        (fun m => σ₁' (resMlpZ1 σ₀ W0x b0 W1 b1 x m)) i j) 0 := by
  set s0' : Fin H → ℝ := fun k => σ₀' (resMlpZ0 W0x b0 x k)
  set s1' : Fin H → ℝ := fun m => σ₁' (resMlpZ1 σ₀ W0x b0 W1 b1 x m)
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin H)),
      HasDerivAt (fun t => W2 i m * resMlpH1 σ₀ σ₁ W0x b0 W1 b1 (perturb x j t) m)
        (W2 i m * (s0' m * W0x m j + s1' m * ∑ k : Fin H, W1 m k * (s0' k * W0x k j))) 0 :=
    fun m _ => (hasDerivAt_resMlpH1 hσ₀ hσ₁ W0x b0 W1 b1 x m j).const_mul (W2 i m)
  have hsum := (HasDerivAt.sum hterm).add_const (b2 i)
  convert hsum using 1
  · ext t
    simp [resMlp, Matrix.mulVec, dotProduct]
  · simp only [resMlpJacobian, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      ∑ k : Fin H,
          (∑ m : Fin H, W2 i m * ((if m = k then (1 : ℝ) else 0) + s1' m * W1 m k)) *
            s0' k * W0x k j
        = ∑ k : Fin H,
            (W2 i k + ∑ m : Fin H, W2 i m * (s1' m * W1 m k)) * (s0' k * W0x k j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hinner :
              (∑ m : Fin H, W2 i m * ((if m = k then (1 : ℝ) else 0) + s1' m * W1 m k)) =
                W2 i k + ∑ m : Fin H, W2 i m * (s1' m * W1 m k) := by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hinner]
          ring
      _ = ∑ k : Fin H, W2 i k * (s0' k * W0x k j) +
            ∑ k : Fin H, ∑ m : Fin H, W2 i m * (s1' m * W1 m k) * (s0' k * W0x k j) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ m : Fin H, W2 i m * (s0' m * W0x m j) +
            ∑ m : Fin H, ∑ k : Fin H, W2 i m * (s1' m * (W1 m k * (s0' k * W0x k j))) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ m : Fin H,
            W2 i m * (s0' m * W0x m j + s1' m * ∑ k : Fin H, W1 m k * (s0' k * W0x k j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-- Exact divergence `∑ j, ∂f_j/∂x_j` equals the trace of the analytical Jacobian,
and is independent of `b₂` or any weight-gradient accumulator. -/
theorem resMlp_divergence_eq_trace {D H : ℕ} {σ₀ σ₀' σ₁ σ₁' : ℝ → ℝ}
    (hσ₀ : ∀ u, HasDerivAt σ₀ (σ₀' u) u) (hσ₁ : ∀ u, HasDerivAt σ₁ (σ₁' u) u)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (b2 : Fin D → ℝ)
    (x : Fin D → ℝ) :
    (∑ j : Fin D, deriv (fun t => resMlp σ₀ σ₁ W0x b0 W1 b1 W2 b2 (perturb x j t) j) 0) =
      Matrix.trace (resMlpJacobian W0x W1 W2
        (fun k => σ₀' (resMlpZ0 W0x b0 x k))
        (fun m => σ₁' (resMlpZ1 σ₀ W0x b0 W1 b1 x m))) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (hasDerivAt_resMlp_entry hσ₀ hσ₁ W0x b0 W1 b1 W2 b2 x j j).deriv

/-- `O(H²)` bilinear factorization of the ResMLP Jacobian trace:
with precomputed weight product `P = W₀ₓ W₂ : ℝ^{H × H}`,
`tr(J) = ∑ k, P k k * s0' k + ∑ m, ∑ k, s1' m * (W1 m k * P k m) * s0' k`,
eliminating any `O(D H²)` per-stage work and any weight-gradient terms. -/
theorem resMlp_trace_bilinear {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (W1 : Matrix (Fin H) (Fin H) ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (s0' s1' : Fin H → ℝ) :
    Matrix.trace (resMlpJacobian W0x W1 W2 s0' s1') =
      (∑ k : Fin H, (W0x * W2) k k * s0' k) +
      (∑ m : Fin H, ∑ k : Fin H, s1' m * (W1 m k * (W0x * W2) k m) * s0' k) := by
  have h1 : resMlpJacobian W0x W1 W2 s0' s1' =
      W2 * Matrix.diagonal s0' * W0x +
      W2 * (Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x := by
    unfold resMlpJacobian
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  rw [h1, Matrix.trace_add]
  congr 1
  · calc
      Matrix.trace (W2 * Matrix.diagonal s0' * W0x)
        = Matrix.trace (W0x * (W2 * Matrix.diagonal s0')) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((W0x * W2) * Matrix.diagonal s0') := by rw [Matrix.mul_assoc]
      _ = ∑ k : Fin H, (W0x * W2) k k * s0' k := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  · calc
      Matrix.trace (W2 * (Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x)
        = Matrix.trace (W2 * ((Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x) * W2) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * (W0x * W2)) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ m : Fin H, ∑ k : Fin H, s1' m * (W1 m k * (W0x * W2) k m) * s0' k := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring

/-- Concrete instantiation for `SiLU` activations used in `TailFlowSbi`. -/
theorem tailflow_silu_divergence_bilinear {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (b2 : Fin D → ℝ)
    (x : Fin D → ℝ) :
    (∑ j : Fin D, deriv (fun t => resMlp silu silu W0x b0 W1 b1 W2 b2 (perturb x j t) j) 0) =
      (∑ k : Fin H, (W0x * W2) k k * siluDeriv (resMlpZ0 W0x b0 x k)) +
      (∑ m : Fin H, ∑ k : Fin H,
        siluDeriv (resMlpZ1 silu W0x b0 W1 b1 x m) *
          (W1 m k * (W0x * W2) k m) * siluDeriv (resMlpZ0 W0x b0 x k)) := by
  rw [resMlp_divergence_eq_trace hasDerivAt_silu hasDerivAt_silu, resMlp_trace_bilinear]

-- ============================================================================
-- 2. Bandwidth-Scaling Mahalanobis & Log-Det Identity (`LocalBankKde`)
-- ============================================================================

/-- Squared Euclidean norm on `Fin D → ℝ`. -/
def sqNorm {D : ℕ} (v : Fin D → ℝ) : ℝ := ∑ i : Fin D, (v i) ^ 2

theorem smul_inv_eq {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) :
    (h • L₀)⁻¹ = h⁻¹ • L₀⁻¹ := by
  have huL : IsUnit L₀.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (h • L₀) * (h⁻¹ • L₀⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
      Matrix.mul_nonsing_inv L₀ huL]
  exact Matrix.inv_eq_right_inv hmul

/-- Whitened residual scales as `(h L₀)⁻¹ (u - c) = h⁻¹ (L₀⁻¹ (u - c))`. -/
theorem kde_bandwidth_whiten {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (u c : Fin D → ℝ) :
    (h • L₀)⁻¹.mulVec (u - c) = h⁻¹ • (L₀⁻¹.mulVec (u - c)) := by
  rw [smul_inv_eq hh hdet, Matrix.smul_mulVec]

/-- Squared Mahalanobis distance scales as `‖(h L₀)⁻¹ (u - c)‖² = ‖L₀⁻¹ (u - c)‖² / h²`. -/
theorem kde_bandwidth_mahalanobis_sq {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (u c : Fin D → ℝ) :
    sqNorm ((h • L₀)⁻¹.mulVec (u - c)) = sqNorm (L₀⁻¹.mulVec (u - c)) / h ^ 2 := by
  rw [kde_bandwidth_whiten hh hdet, sqNorm, sqNorm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hh.ne']

/-- Log-determinant scaling `log |det(h L₀)| = d log h + log |det L₀|`. -/
theorem kde_bandwidth_log_abs_det {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) :
    log |(h • L₀).det| = (D : ℝ) * log h + log |L₀.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hh,
    log_mul (pow_pos hh D).ne' (abs_pos.mpr hdet).ne', log_pow]

/-- Combined Gaussian component log-density identity for `LocalBankKde` bandwidth sweeps:
`-(d/2) ln(2π) - log |det(h L₀)| - (1/2) ‖(h L₀)⁻¹(u - c)‖²` equals
`-(d/2) ln(2π) - log |det L₀| - d log h - (1/2) ‖L₀⁻¹(u - c)‖² / h²`. -/
theorem kde_bandwidth_component_log_density {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (constHalfLn2Pi : ℝ) (u c : Fin D → ℝ) :
    -(D : ℝ) * constHalfLn2Pi - log |(h • L₀).det| -
        (1 / 2 : ℝ) * sqNorm ((h • L₀)⁻¹.mulVec (u - c)) =
      -(D : ℝ) * constHalfLn2Pi - log |L₀.det| - (D : ℝ) * log h -
        (1 / 2 : ℝ) * (sqNorm (L₀⁻¹.mulVec (u - c)) / h ^ 2) := by
  rw [kde_bandwidth_log_abs_det hh hdet, kde_bandwidth_mahalanobis_sq hh hdet]
  ring

-- ============================================================================
-- 3. IRLS Iteration-0 Permutation Invariance (`Lc2stTest`)
-- ============================================================================

/-- Conditional pair-swap map on `2n` paired rows: for pair `i = r / 2`, swaps
`2i ↔ 2i + 1` whenever `signs i = true`, and leaves pair `i` fixed otherwise. -/
def pairSwapFn {n : ℕ} (signs : Fin n → Bool) (r : Fin (2 * n)) : Fin (2 * n) :=
  if signs ⟨r.val / 2, by omega⟩ then
    if h : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  else
    r

theorem pairSwapFn_involutive {n : ℕ} (signs : Fin n → Bool) :
    Function.Involutive (pairSwapFn signs) := by
  intro r
  unfold pairSwapFn
  by_cases hs : signs ⟨r.val / 2, by omega⟩ = true
  · by_cases he : r.val % 2 = 0
    · have hdiv : (r.val + 1) / 2 = r.val / 2 := by omega
      have hmod : (r.val + 1) % 2 ≠ 0 := by omega
      have hs' : signs ⟨(r.val + 1) / 2, by omega⟩ = true := by
        simpa [hdiv] using hs
      simp only [hs, ↓reduceIte, he, ↓reduceDIte, hs', hmod]
      ext
      dsimp
    · have hdiv : (r.val - 1) / 2 = r.val / 2 := by omega
      have hmod : (r.val - 1) % 2 = 0 := by omega
      have hs' : signs ⟨(r.val - 1) / 2, by omega⟩ = true := by
        simpa [hdiv] using hs
      simp only [hs, ↓reduceIte, he, ↓reduceDIte, hs', hmod]
      ext
      dsimp
      omega
  · simp [hs]

/-- Conditional pair-swap permutation `Equiv.Perm (Fin (2 * n))` induced by `signs`. -/
def pairSwap {n : ℕ} (signs : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) where
  toFun := pairSwapFn signs
  invFun := pairSwapFn signs
  left_inv := pairSwapFn_involutive signs
  right_inv := pairSwapFn_involutive signs

/-- Row-permuted design matrix `Φ_s` obtained by applying `pairSwap signs` to the rows of `Φ`. -/
def permutePairs {n p : ℕ} (signs : Fin n → Bool)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) : Matrix (Fin (2 * n)) (Fin p) ℝ :=
  Φ.submatrix (pairSwap signs) id

/-- Canonical binary labels `y₀` on `2n` paired rows: `0` on even rows `2i`, `1` on odd rows `2i + 1`. -/
def pairLabels {n : ℕ} (r : Fin (2 * n)) : ℝ :=
  if r.val % 2 = 0 then 0 else 1

/-- IRLS logistic Fisher weight `p (1 - p) / (2n)` at linear predictor `η`. -/
def irlsWeight (n : ℕ) (η : ℝ) : ℝ :=
  sigmoid η * (1 - sigmoid η) / (2 * (n : ℝ))

/-- IRLS Hessian `H(Φ_s, w, reg) = Φ_sᵀ diag(wt(Φ_s w)) Φ_s + diag(reg)` for the
pair-swapped design matrix `Φ_s = permutePairs signs Φ`. -/
def irlsHessian {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (w reg : Fin p → ℝ) (signs : Fin n → Bool) : Matrix (Fin p) (Fin p) ℝ :=
  let Φs := permutePairs signs Φ
  Φs.transpose * Matrix.diagonal (fun r => irlsWeight n (Φs.mulVec w r)) * Φs +
    Matrix.diagonal reg

/-- IRLS ridge-regularized logistic gradient
`g(Φ_s, w, reg) = (1 / (2n)) Φ_sᵀ (σ(Φ_s w) - y₀) + reg ⊙ w`. -/
def irlsGrad {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (w reg : Fin p → ℝ) (signs : Fin n → Bool) : Fin p → ℝ :=
  let Φs := permutePairs signs Φ
  (1 / (2 * (n : ℝ))) • (Φs.transpose.mulVec (fun r => sigmoid (Φs.mulVec w r) - pairLabels r)) +
    fun j => reg j * w j

/-- Permuting paired rows via `pairSwap signs` preserves the Gram matrix `Φᵀ Φ` identically. -/
theorem permutePairs_gram {n p : ℕ} (signs : Fin n → Bool)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) :
    (permutePairs signs Φ).transpose * permutePairs signs Φ = Φ.transpose * Φ := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permutePairs, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp (pairSwap signs) (fun r => Φ r j * Φ r k)

/-- At `w = 0`, every logistic probability is `1/2`, so `p(1 - p) = 1/4`. -/
theorem irls_iter0_fisher_weight (n : ℕ) :
    irlsWeight n 0 = 1 / (8 * (n : ℝ)) := by
  unfold irlsWeight
  rw [sigmoid_zero]
  ring

/-- At `w^(0) = 0`, the IRLS Hessian for ANY pair-swap permutation `signs` equals
`(1 / (8n)) Φᵀ Φ + diag(reg)`, proved via Gram-matrix invariance under `pairSwap signs`. -/
theorem irls_iter0_hessian_eq {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (signs : Fin n → Bool) :
    irlsHessian Φ 0 reg signs =
      (1 / (8 * (n : ℝ))) • (Φ.transpose * Φ) + Matrix.diagonal reg := by
  unfold irlsHessian
  dsimp only
  have hwt : (fun r : Fin (2 * n) => irlsWeight n ((permutePairs signs Φ).mulVec 0 r)) =
      fun _ => (1 / (8 * (n : ℝ))) := by
    funext r
    simp [Matrix.mulVec_zero, irls_iter0_fisher_weight]
  rw [hwt]
  have hdiag : Matrix.diagonal (fun _ : Fin (2 * n) => (1 / (8 * (n : ℝ)))) =
      (1 / (8 * (n : ℝ))) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, permutePairs_gram]

/-- Exact permutation invariance: any two conditional pair-swap permutations `s₁, s₂`
share the identical iteration-0 IRLS Hessian `H₀` (proved via `pairSwap` Gram invariance). -/
theorem irls_iter0_permutation_invariant {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (s₁ s₂ : Fin n → Bool) :
    irlsHessian Φ 0 reg s₁ = irlsHessian Φ 0 reg s₂ := by
  rw [irls_iter0_hessian_eq, irls_iter0_hessian_eq]

/-- Explicit dependence of the iteration-0 IRLS gradient on `signs`: at `w^(0) = 0`,
`pairSwap signs` flips the sign of each pair's difference `Φ_{2i} - Φ_{2i+1}` whenever
`signs i = true` (showing that `signs` genuinely enters the IRLS step even though `H₀`
is invariant). -/
theorem irls_iter0_grad_eq {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (signs : Fin n → Bool) (j : Fin p) :
    irlsGrad Φ 0 reg signs j =
      (1 / (4 * (n : ℝ))) *
        ∑ i : Fin n,
          (if signs i then (-1 : ℝ) else 1) *
            (Φ ⟨2 * i.val, by omega⟩ j - Φ ⟨2 * i.val + 1, by omega⟩ j) := by
  unfold irlsGrad
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero,
    Matrix.mulVec_zero, sigmoid_zero]
  have hmv :
      (permutePairs signs Φ).transpose.mulVec (fun r => (1 / 2 : ℝ) - pairLabels r) j =
        ∑ r : Fin (2 * n),
          Φ (pairSwap signs r) j * ((1 / 2 : ℝ) - pairLabels r) := by
    simp [Matrix.mulVec, dotProduct, permutePairs]
  rw [hmv]
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨i, b⟩ => ⟨2 * i.val + b.val, by omega⟩
      invFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
      left_inv := fun ⟨i, b⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun r => by
        ext; dsimp; omega }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hpair : ∀ i : Fin n,
      (∑ b : Fin 2, Φ (pairSwap signs (e (i, b))) j * ((1 / 2 : ℝ) - pairLabels (e (i, b)))) =
        (1 / 2 : ℝ) * ((if signs i then (-1 : ℝ) else 1) *
          (Φ ⟨2 * i.val, by omega⟩ j - Φ ⟨2 * i.val + 1, by omega⟩ j)) := by
    intro i
    rw [Fin.sum_univ_two]
    have he0 : pairLabels (e (i, 0)) = 0 := by
      unfold pairLabels e
      simp
    have he1 : pairLabels (e (i, 1)) = 1 := by
      unfold pairLabels e
      simp
    rw [he0, he1]
    have hp0 : pairSwap signs (e (i, 0)) =
        if signs i then ⟨2 * i.val + 1, by omega⟩ else ⟨2 * i.val, by omega⟩ := by
      change pairSwapFn signs ⟨2 * i.val + 0, by omega⟩ = _
      unfold pairSwapFn
      have hdiv : (2 * i.val + 0) / 2 = i.val := by omega
      have hfin : (⟨(2 * i.val + 0) / 2, by omega⟩ : Fin n) = i := Fin.ext hdiv
      rw [hfin]
      by_cases hs : signs i = true
      · simp [hs]
      · simp [hs]
    have hp1 : pairSwap signs (e (i, 1)) =
        if signs i then ⟨2 * i.val, by omega⟩ else ⟨2 * i.val + 1, by omega⟩ := by
      change pairSwapFn signs ⟨2 * i.val + 1, by omega⟩ = _
      unfold pairSwapFn
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hfin : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext hdiv
      rw [hfin]
      by_cases hs : signs i = true
      · simp only [hs, ↓reduceIte, hmod, ↓reduceDIte]
        ext; dsimp
      · simp [hs]
    rw [hp0, hp1]
    by_cases hs : signs i = true <;> simp [hs] <;> ring
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-- Whenever `n ≥ 1` and every ridge penalty `reg j > 0`, the shared iteration-0
Hessian `H₀` is strictly positive definite (so its Cholesky factor exists). -/
theorem irls_iter0_hessian_posDef {n p : ℕ} (hn : 0 < n)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) (reg : Fin p → ℝ)
    (hreg : ∀ j, 0 < reg j) (signs : Fin n → Bool) :
    (irlsHessian Φ 0 reg signs).PosDef := by
  rw [irls_iter0_hessian_eq]
  have hcoeff : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)) := by positivity
  have hgram : (Φ.transpose * Φ).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Φ
  have hscaled : ((1 / (8 * (n : ℝ))) • (Φ.transpose * Φ)).PosSemidef := hgram.smul hcoeff
  have hdiag : (Matrix.diagonal reg).PosDef := Matrix.PosDef.diagonal hreg
  exact Matrix.PosDef.posSemidef_add hscaled hdiag

-- ============================================================================
-- 4. Column-Major Transpose GEMM Identities (`nn.rs`)
-- ============================================================================

/-- Row-major forward GEMM `Out = X Wᵀ` is identical to column-major `Outᵀ = W Xᵀ`. -/
theorem linear_forward_transpose {B I O : ℕ}
    (X : Matrix (Fin B) (Fin I) ℝ) (W : Matrix (Fin O) (Fin I) ℝ) :
    (X * W.transpose).transpose = W * X.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Row-major backward weight gradient `dW = dYᵀ X` is identical to column-major `dWᵀ = Xᵀ dY`. -/
theorem linear_backward_gw_transpose {B I O : ℕ}
    (X : Matrix (Fin B) (Fin I) ℝ) (dY : Matrix (Fin B) (Fin O) ℝ) :
    (dY.transpose * X).transpose = X.transpose * dY := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Row-major backward input gradient `dX = dY W` is identical to column-major `dXᵀ = Wᵀ dYᵀ`. -/
theorem linear_backward_dx_transpose {B I O : ℕ}
    (dY : Matrix (Fin B) (Fin O) ℝ) (W : Matrix (Fin O) (Fin I) ℝ) :
    (dY * W).transpose = W.transpose * dY.transpose := by
  rw [Matrix.transpose_mul]

end Prism.ExactRuntime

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

/-!
Statement-only comparator challenge for `Sbi.Prism.ExactRuntimeIdentities`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

@[expose] public section
noncomputable section
namespace Prism.ExactRuntime
open Real Matrix

def sigmoid (x : ℝ) : ℝ := (1 + exp (-x))⁻¹

def silu (x : ℝ) : ℝ := x * sigmoid x

def siluDeriv (x : ℝ) : ℝ := sigmoid x * (1 + x * (1 - sigmoid x))

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  sorry

theorem sigmoid_zero : sigmoid 0 = 1 / 2 := by
  sorry

theorem one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = exp (-x) * sigmoid x := by
  sorry

theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  sorry

theorem hasDerivAt_silu (x : ℝ) : HasDerivAt silu (siluDeriv x) x := by
  sorry

def resMlpZ0 {D H : ℕ} (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) : Fin H → ℝ :=
  W0x.mulVec x + b0

def resMlpH0 {D H : ℕ} (σ₀ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (x : Fin D → ℝ) : Fin H → ℝ :=
  fun k => σ₀ (resMlpZ0 W0x b0 x k)

def resMlpZ1 {D H : ℕ} (σ₀ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ) (x : Fin D → ℝ) : Fin H → ℝ :=
  W1.mulVec (resMlpH0 σ₀ W0x b0 x) + b1

def resMlpH1 {D H : ℕ} (σ₀ σ₁ : ℝ → ℝ) (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ) (x : Fin D → ℝ) : Fin H → ℝ :=
  fun m => resMlpH0 σ₀ W0x b0 x m + σ₁ (resMlpZ1 σ₀ W0x b0 W1 b1 x m)

def resMlp {D H : ℕ} (σ₀ σ₁ : ℝ → ℝ)
    (W0x : Matrix (Fin H) (Fin D) ℝ) (b0 : Fin H → ℝ)
    (W1 : Matrix (Fin H) (Fin H) ℝ) (b1 : Fin H → ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (b2 : Fin D → ℝ)
    (x : Fin D → ℝ) : Fin D → ℝ :=
  W2.mulVec (resMlpH1 σ₀ σ₁ W0x b0 W1 b1 x) + b2

def resMlpJacobian {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (W1 : Matrix (Fin H) (Fin H) ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (s0' s1' : Fin H → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  W2 * ((1 : Matrix (Fin H) (Fin H) ℝ) + Matrix.diagonal s1' * W1) * Matrix.diagonal s0' * W0x

def perturb {D : ℕ} (x : Fin D → ℝ) (j : Fin D) (t : ℝ) : Fin D → ℝ :=
  Function.update x j (x j + t)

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
  sorry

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
  sorry

theorem resMlp_trace_bilinear {D H : ℕ}
    (W0x : Matrix (Fin H) (Fin D) ℝ) (W1 : Matrix (Fin H) (Fin H) ℝ)
    (W2 : Matrix (Fin D) (Fin H) ℝ) (s0' s1' : Fin H → ℝ) :
    Matrix.trace (resMlpJacobian W0x W1 W2 s0' s1') =
      (∑ k : Fin H, (W0x * W2) k k * s0' k) +
      (∑ m : Fin H, ∑ k : Fin H, s1' m * (W1 m k * (W0x * W2) k m) * s0' k) := by
  sorry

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
  sorry

def sqNorm {D : ℕ} (v : Fin D → ℝ) : ℝ := ∑ i : Fin D, (v i) ^ 2

theorem smul_inv_eq {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) :
    (h • L₀)⁻¹ = h⁻¹ • L₀⁻¹ := by
  sorry

theorem kde_bandwidth_whiten {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (u c : Fin D → ℝ) :
    (h • L₀)⁻¹.mulVec (u - c) = h⁻¹ • (L₀⁻¹.mulVec (u - c)) := by
  sorry

theorem kde_bandwidth_mahalanobis_sq {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (u c : Fin D → ℝ) :
    sqNorm ((h • L₀)⁻¹.mulVec (u - c)) = sqNorm (L₀⁻¹.mulVec (u - c)) / h ^ 2 := by
  sorry

theorem kde_bandwidth_log_abs_det {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) :
    log |(h • L₀).det| = (D : ℝ) * log h + log |L₀.det| := by
  sorry

theorem kde_bandwidth_component_log_density {D : ℕ} {L₀ : Matrix (Fin D) (Fin D) ℝ} {h : ℝ}
    (hh : 0 < h) (hdet : L₀.det ≠ 0) (constHalfLn2Pi : ℝ) (u c : Fin D → ℝ) :
    -(D : ℝ) * constHalfLn2Pi - log |(h • L₀).det| -
        (1 / 2 : ℝ) * sqNorm ((h • L₀)⁻¹.mulVec (u - c)) =
      -(D : ℝ) * constHalfLn2Pi - log |L₀.det| - (D : ℝ) * log h -
        (1 / 2 : ℝ) * (sqNorm (L₀⁻¹.mulVec (u - c)) / h ^ 2) := by
  sorry

def pairSwapFn {n : ℕ} (signs : Fin n → Bool) (r : Fin (2 * n)) : Fin (2 * n) :=
  if signs ⟨r.val / 2, by omega⟩ then
    if h : r.val % 2 = 0 then ⟨r.val + 1, by omega⟩ else ⟨r.val - 1, by omega⟩
  else
    r

theorem pairSwapFn_involutive {n : ℕ} (signs : Fin n → Bool) :
    Function.Involutive (pairSwapFn signs) := by
  sorry

def pairSwap {n : ℕ} (signs : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) where
  toFun := pairSwapFn signs
  invFun := pairSwapFn signs
  left_inv := pairSwapFn_involutive signs
  right_inv := pairSwapFn_involutive signs

def permutePairs {n p : ℕ} (signs : Fin n → Bool)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) : Matrix (Fin (2 * n)) (Fin p) ℝ :=
  Φ.submatrix (pairSwap signs) id

def pairLabels {n : ℕ} (r : Fin (2 * n)) : ℝ :=
  if r.val % 2 = 0 then 0 else 1

def irlsWeight (n : ℕ) (η : ℝ) : ℝ :=
  sigmoid η * (1 - sigmoid η) / (2 * (n : ℝ))

def irlsHessian {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (w reg : Fin p → ℝ) (signs : Fin n → Bool) : Matrix (Fin p) (Fin p) ℝ :=
  let Φs := permutePairs signs Φ
  Φs.transpose * Matrix.diagonal (fun r => irlsWeight n (Φs.mulVec w r)) * Φs +
    Matrix.diagonal reg

def irlsGrad {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (w reg : Fin p → ℝ) (signs : Fin n → Bool) : Fin p → ℝ :=
  let Φs := permutePairs signs Φ
  (1 / (2 * (n : ℝ))) • (Φs.transpose.mulVec (fun r => sigmoid (Φs.mulVec w r) - pairLabels r)) +
    fun j => reg j * w j

theorem permutePairs_gram {n p : ℕ} (signs : Fin n → Bool)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) :
    (permutePairs signs Φ).transpose * permutePairs signs Φ = Φ.transpose * Φ := by
  sorry

theorem irls_iter0_fisher_weight (n : ℕ) :
    irlsWeight n 0 = 1 / (8 * (n : ℝ)) := by
  sorry

theorem irls_iter0_hessian_eq {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (signs : Fin n → Bool) :
    irlsHessian Φ 0 reg signs =
      (1 / (8 * (n : ℝ))) • (Φ.transpose * Φ) + Matrix.diagonal reg := by
  sorry

theorem irls_iter0_permutation_invariant {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (s₁ s₂ : Fin n → Bool) :
    irlsHessian Φ 0 reg s₁ = irlsHessian Φ 0 reg s₂ := by
  sorry

theorem irls_iter0_grad_eq {n p : ℕ} (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ)
    (reg : Fin p → ℝ) (signs : Fin n → Bool) (j : Fin p) :
    irlsGrad Φ 0 reg signs j =
      (1 / (4 * (n : ℝ))) *
        ∑ i : Fin n,
          (if signs i then (-1 : ℝ) else 1) *
            (Φ ⟨2 * i.val, by omega⟩ j - Φ ⟨2 * i.val + 1, by omega⟩ j) := by
  sorry

theorem irls_iter0_hessian_posDef {n p : ℕ} (hn : 0 < n)
    (Φ : Matrix (Fin (2 * n)) (Fin p) ℝ) (reg : Fin p → ℝ)
    (hreg : ∀ j, 0 < reg j) (signs : Fin n → Bool) :
    (irlsHessian Φ 0 reg signs).PosDef := by
  sorry

theorem linear_forward_transpose {B I O : ℕ}
    (X : Matrix (Fin B) (Fin I) ℝ) (W : Matrix (Fin O) (Fin I) ℝ) :
    (X * W.transpose).transpose = W * X.transpose := by
  sorry

theorem linear_backward_gw_transpose {B I O : ℕ}
    (X : Matrix (Fin B) (Fin I) ℝ) (dY : Matrix (Fin B) (Fin O) ℝ) :
    (dY.transpose * X).transpose = X.transpose * dY := by
  sorry

theorem linear_backward_dx_transpose {B I O : ℕ}
    (dY : Matrix (Fin B) (Fin O) ℝ) (W : Matrix (Fin O) (Fin I) ℝ) :
    (dY * W).transpose = W.transpose * dY.transpose := by
  sorry

end Prism.ExactRuntime

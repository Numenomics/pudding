import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact reverse-mode adjoints for `LogSumExpRows`, `BinomialLogit`, and tiled fused tanh MLP

Formalizes the analytical identities behind `numenomics-ir` Track 1b:

1. **Shift-invariant `LogSumExpRows` and softmax VJP**:
   exact shift invariance of `log_sum_exp` and `softmax`, positivity and normalization of
   softmax weights, exact coordinate derivative `∂ lse(x) / ∂ x_k = softmax(x)_k`, and exact
   multiclass cross-entropy gradient `∂ (x_y - lse(x)) / ∂ x_k = 1_{k=y} - softmax(x)_k`.
2. **Binomial-logit likelihood derivative**:
   exact derivative `d/dz (y * z - n * log(1 + exp(z))) = y - n * sigmoid(z)`.
3. **Fused 2-layer affine–tanh–affine reverse-mode adjoints**:
   exact `HasDerivAt` identities for `W2`, `b2`, `b1`, and `W1` of
   `L(tanh(x W1 + b1) W2 + b2)`, matching the 24-row L1-tiled forward+backward microkernel.
4. **Tiled partition equivalence**:
   exact equality between un-tiled sums over `N` observations and sums over `B`-row tiles.
-/

noncomputable section

namespace Cascade.Transforms.FusedDenseAdjoints

open scoped BigOperators

/-! ## 1. `LogSumExpRows` and softmax reverse-mode adjoints -/

/-- Row-wise `log_sum_exp` over `C` categories. -/
def lse {C : ℕ} (x : Fin C → ℝ) : ℝ :=
  Real.log (∑ j : Fin C, Real.exp (x j))

/-- Softmax probability vector for `x : Fin C → ℝ`. -/
def softmax {C : ℕ} (x : Fin C → ℝ) (k : Fin C) : ℝ :=
  Real.exp (x k) / ∑ j : Fin C, Real.exp (x j)

private lemma sum_exp_pos {C : ℕ} (hC : 0 < C) (x : Fin C → ℝ) :
    0 < ∑ j : Fin C, Real.exp (x j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hC⟩, Finset.mem_univ _⟩

private lemma sum_exp_pos_of_fin {C : ℕ} (x : Fin C → ℝ) (k : Fin C) :
    0 < ∑ j : Fin C, Real.exp (x j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩

/-- Exact shift invariance of `log_sum_exp`: `m + lse(x - m) = lse(x)`. -/
theorem lse_shift_invariance {C : ℕ} (hC : 0 < C) (x : Fin C → ℝ) (m : ℝ) :
    m + lse (fun j => x j - m) = lse x := by
  unfold lse
  have hfac : ∑ j : Fin C, Real.exp (x j - m) = Real.exp (-m) * ∑ j : Fin C, Real.exp (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    ring_nf
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' (sum_exp_pos hC x).ne', Real.log_exp]
  ring

/-- Exact shift invariance of `softmax`: `softmax(x - m) = softmax(x)`. -/
theorem softmax_shift_invariance {C : ℕ} (x : Fin C → ℝ) (m : ℝ) (k : Fin C) :
    softmax (fun j => x j - m) k = softmax x k := by
  unfold softmax
  have hfac : ∑ j : Fin C, Real.exp (x j - m) = Real.exp (-m) * ∑ j : Fin C, Real.exp (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    ring_nf
  have hnum : Real.exp (x k - m) = Real.exp (-m) * Real.exp (x k) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hfac, hnum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Every softmax probability is strictly positive. -/
theorem softmax_pos {C : ℕ} (x : Fin C → ℝ) (k : Fin C) : 0 < softmax x k :=
  div_pos (Real.exp_pos _) (sum_exp_pos_of_fin x k)

/-- Softmax weights sum to `1` for every nonempty category set. -/
theorem softmax_sum_one {C : ℕ} (hC : 0 < C) (x : Fin C → ℝ) :
    ∑ k : Fin C, softmax x k = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (sum_exp_pos hC x).ne'

/-- Exact coordinate derivative of `lse`: `∂ lse(x) / ∂ x_k = softmax(x)_k`. -/
theorem lse_hasDerivAt_coord {C : ℕ} (x : Fin C → ℝ) (k : Fin C) :
    HasDerivAt (fun t => lse (Function.update x k t)) (softmax x k) (x k) := by
  unfold lse softmax
  have hsum : HasDerivAt (fun t => ∑ j : Fin C, Real.exp (Function.update x k t j))
      (Real.exp (x k)) (x k) := by
    have hsplit : ∀ t : ℝ, (∑ j : Fin C, Real.exp (Function.update x k t j)) =
        Real.exp t + ∑ j ∈ Finset.univ.erase k, Real.exp (x j) := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [hsplit]
    simpa using (Real.hasDerivAt_exp (x k)).add_const (∑ j ∈ Finset.univ.erase k, Real.exp (x j))
  have hval : (∑ j : Fin C, Real.exp (Function.update x k (x k) j)) =
      ∑ j : Fin C, Real.exp (x j) := by
    simp
  have hne : (∑ j : Fin C, Real.exp (Function.update x k (x k) j)) ≠ 0 := by
    rw [hval]
    exact (sum_exp_pos_of_fin x k).ne'
  simpa [hval] using hsum.log hne

/-- Multiclass softmax cross-entropy log-likelihood `x_y - lse(x)`. -/
def softmaxCrossEntropy {C : ℕ} (y : Fin C) (x : Fin C → ℝ) : ℝ :=
  x y - lse x

/-- Exact coordinate derivative of multiclass cross-entropy:
    `∂ (x_y - lse(x)) / ∂ x_k = 1_{k = y} - softmax(x)_k`. -/
theorem softmaxCrossEntropy_hasDerivAt_coord {C : ℕ} (y k : Fin C) (x : Fin C → ℝ) :
    HasDerivAt (fun t => softmaxCrossEntropy y (Function.update x k t))
      ((if k = y then (1 : ℝ) else 0) - softmax x k) (x k) := by
  unfold softmaxCrossEntropy
  have hlin : HasDerivAt (fun t => Function.update x k t y)
      (if k = y then (1 : ℝ) else 0) (x k) := by
    by_cases h : k = y
    · subst h
      have hid : (fun t : ℝ => Function.update x k t k) = id := by
        funext t
        simp
      simp only [↓reduceIte]
      rw [hid]
      exact hasDerivAt_id (x k)
    · have hne : y ≠ k := Ne.symm h
      simp [h, Function.update_of_ne hne, hasDerivAt_const]
  exact hlin.sub (lse_hasDerivAt_coord x k)

/-! ## 2. `BinomialLogit` likelihood derivative -/

/-- Softplus `log(1 + exp(z))`. -/
def softplus (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp z)

/-- Logistic sigmoid `exp(z) / (1 + exp(z))`. -/
def sigmoid (z : ℝ) : ℝ :=
  Real.exp z / (1 + Real.exp z)

/-- Exact derivative of softplus is sigmoid. -/
theorem softplus_hasDerivAt (z : ℝ) : HasDerivAt softplus (sigmoid z) z := by
  unfold softplus sigmoid
  have h1 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  have hpos : (1 : ℝ) + Real.exp z ≠ 0 := by positivity
  exact h1.log hpos

/-- Exact derivative of binomial-logit log-likelihood `y * z - n * softplus(z)` is
    `y - n * sigmoid(z)`. -/
theorem binomialLogit_hasDerivAt (y n z : ℝ) :
    HasDerivAt (fun t => y * t - n * softplus t) (y - n * sigmoid z) z := by
  have h1 : HasDerivAt (fun t => y * t) y z := by
    simpa using (hasDerivAt_id z).const_mul y
  have h2 : HasDerivAt (fun t => n * softplus t) (n * sigmoid z) z :=
    (softplus_hasDerivAt z).const_mul n
  exact h1.sub h2

/-! ## 3. Fused 2-layer affine–tanh–affine reverse-mode adjoints -/

/-- Exact derivative of `Real.tanh`: `d/dz tanh(z) = 1 - tanh(z)^2`. -/
theorem tanh_hasDerivAt_one_sub_sq (z : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh z) ^ 2) z := by
  have hcosh_ne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hsq : (Real.cosh z) ^ 2 - (Real.sinh z) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  have hderiv : HasDerivAt Real.tanh (1 / (Real.cosh z) ^ 2) z := by
    have hq : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
        ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / (Real.cosh z) ^ 2) z :=
      (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hcosh_ne
    have hfun : (fun t => Real.sinh t / Real.cosh t) = Real.tanh := by
      funext t
      exact (Real.tanh_eq_sinh_div_cosh t).symm
    rw [hfun] at hq
    convert hq using 1
    have : Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z = 1 := by
      nlinarith [hsq]
    rw [this]
  convert hderiv using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  nlinarith [hsq]

/-- Single-row pre-activation `pre_j = ∑_k x_k W1_{k, j} + b1_j`. -/
def mlpPre {D H : ℕ} (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (j : Fin H) : ℝ :=
  (∑ k : Fin D, x k * W1 k j) + b1 j

/-- Single-row hidden activation `act_j = tanh(pre_j)`. -/
def mlpAct {D H : ℕ} (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (j : Fin H) : ℝ :=
  Real.tanh (mlpPre x W1 b1 j)

/-- Single-row output logit `logit_l = ∑_j act_j W2_{j, l} + b2_l`. -/
def mlpLogit {D H C : ℕ} (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (W2 : Fin H → Fin C → ℝ) (b2 : Fin C → ℝ) (l : Fin C) : ℝ :=
  (∑ j : Fin H, mlpAct x W1 b1 j * W2 j l) + b2 l

/-- Coordinate projection `v ↦ v l` on `Fin C → ℝ`. -/
abbrev coordProj {C : ℕ} (l : Fin C) : (Fin C → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C => ℝ) l

/-- Coordinatewise chain rule for a differentiable loss `L : (Fin C → ℝ) → ℝ` composed with
    a single-parameter curve `g : ℝ → (Fin C → ℝ)`. -/
private lemma hasDerivAt_comp_loss {C : ℕ}
    {L : (Fin C → ℝ) → ℝ} {dL : Fin C → ℝ} {z : Fin C → ℝ}
    (hL : HasFDerivAt L (∑ l : Fin C, dL l • coordProj l) z)
    {g : ℝ → (Fin C → ℝ)} {g' : Fin C → ℝ} {t0 : ℝ}
    (hg0 : g t0 = z)
    (hg : ∀ l : Fin C, HasDerivAt (fun t => g t l) (g' l) t0) :
    HasDerivAt (fun t => L (g t)) (∑ l : Fin C, dL l * g' l) t0 := by
  have hg_fderiv : HasFDerivAt g
      (ContinuousLinearMap.pi fun l => ContinuousLinearMap.toSpanSingleton ℝ (g' l)) t0 :=
    hasFDerivAt_pi'' fun l => (hg l).hasFDerivAt
  have hcomp := (hg0 ▸ hL).comp t0 hg_fderiv
  have hderiv := hcomp.hasDerivAt
  have hval : ((∑ l : Fin C, dL l • coordProj l).comp
      (ContinuousLinearMap.pi fun l => ContinuousLinearMap.toSpanSingleton ℝ (g' l))) 1 =
      ∑ l : Fin C, dL l * g' l := by
    rw [ContinuousLinearMap.comp_apply]
    have hsum : ∀ (s : Finset (Fin C)) (v : Fin C → ℝ),
        (∑ l ∈ s, dL l • coordProj l) v = ∑ l ∈ s, dL l * v l := by
      intro s v
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (dL a • coordProj a) v + (∑ x ∈ s, dL x • coordProj x) v = _
        rw [ih]
        simp [coordProj]
    rw [hsum]
    simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [hval] at hderiv
  exact hderiv

/-- Exact reverse-mode adjoint w.r.t. output bias `b2_l0`: `∂ L / ∂ b2_{l0} = dL_{l0}`. -/
theorem fusedMlp_hasDerivAt_b2 {D H C : ℕ}
    (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (W2 : Fin H → Fin C → ℝ) (b2 : Fin C → ℝ) (l0 : Fin C)
    (L : (Fin C → ℝ) → ℝ) (dL : Fin C → ℝ)
    (hL : HasFDerivAt L (∑ l : Fin C, dL l • coordProj l)
      (mlpLogit x W1 b1 W2 b2)) :
    HasDerivAt (fun t => L (mlpLogit x W1 b1 W2 (Function.update b2 l0 t)))
      (dL l0) (b2 l0) := by
  have h := hasDerivAt_comp_loss hL
    (g := fun t => mlpLogit x W1 b1 W2 (Function.update b2 l0 t))
    (g' := fun l => if l = l0 then 1 else 0)
    (t0 := b2 l0)
    (by simp)
    (fun l => by
      unfold mlpLogit
      by_cases hl : l = l0
      · subst hl
        simp only [Function.update_self, ↓reduceIte]
        simpa using (hasDerivAt_id (b2 l)).const_add (∑ j : Fin H, mlpAct x W1 b1 j * W2 j l)
      · simp [hl, hasDerivAt_const])
  convert h using 1
  simp [mul_ite]

/-- Exact reverse-mode adjoint w.r.t. output weight `W2_{j0, l0}`:
    `∂ L / ∂ W2_{j0, l0} = act_{j0} * dL_{l0}`. -/
theorem fusedMlp_hasDerivAt_w2 {D H C : ℕ}
    (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (W2 : Fin H → Fin C → ℝ) (b2 : Fin C → ℝ) (j0 : Fin H) (l0 : Fin C)
    (L : (Fin C → ℝ) → ℝ) (dL : Fin C → ℝ)
    (hL : HasFDerivAt L (∑ l : Fin C, dL l • coordProj l)
      (mlpLogit x W1 b1 W2 b2)) :
    HasDerivAt
      (fun t => L (mlpLogit x W1 b1
        (Function.update W2 j0 (Function.update (W2 j0) l0 t)) b2))
      (mlpAct x W1 b1 j0 * dL l0) (W2 j0 l0) := by
  have h := hasDerivAt_comp_loss hL
    (g := fun t => mlpLogit x W1 b1
      (Function.update W2 j0 (Function.update (W2 j0) l0 t)) b2)
    (g' := fun l => if l = l0 then mlpAct x W1 b1 j0 else 0)
    (t0 := W2 j0 l0)
    (by
      funext l
      simp [mlpLogit])
    (fun l => by
      unfold mlpLogit
      have hsplit : ∀ t : ℝ,
          (∑ j : Fin H, mlpAct x W1 b1 j *
              Function.update W2 j0 (Function.update (W2 j0) l0 t) j l) + b2 l =
          mlpAct x W1 b1 j0 * Function.update (W2 j0) l0 t l +
            ((∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l) + b2 l) := by
        intro t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase j0,
            mlpAct x W1 b1 j * Function.update W2 j0 (Function.update (W2 j0) l0 t) j l =
            ∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        ring
      simp_rw [hsplit]
      by_cases hl : l = l0
      · subst hl
        simp only [Function.update_self, ↓reduceIte]
        simpa using ((hasDerivAt_id (W2 j0 l)).const_mul (mlpAct x W1 b1 j0)).add_const
          ((∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l) + b2 l)
      · simp [hl, hasDerivAt_const])
  convert h using 1
  simp [mul_ite, mul_comm]

/-- Exact reverse-mode adjoint w.r.t. hidden bias `b1_{j0}`:
    `∂ L / ∂ b1_{j0} = (∑_l dL_l * W2_{j0, l}) * (1 - act_{j0}^2)`. -/
theorem fusedMlp_hasDerivAt_b1 {D H C : ℕ}
    (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (W2 : Fin H → Fin C → ℝ) (b2 : Fin C → ℝ) (j0 : Fin H)
    (L : (Fin C → ℝ) → ℝ) (dL : Fin C → ℝ)
    (hL : HasFDerivAt L (∑ l : Fin C, dL l • coordProj l)
      (mlpLogit x W1 b1 W2 b2)) :
    HasDerivAt (fun t => L (mlpLogit x W1 (Function.update b1 j0 t) W2 b2))
      ((∑ l : Fin C, dL l * W2 j0 l) * (1 - (mlpAct x W1 b1 j0) ^ 2)) (b1 j0) := by
  have hact : HasDerivAt (fun t => mlpAct x W1 (Function.update b1 j0 t) j0)
      (1 - (mlpAct x W1 b1 j0) ^ 2) (b1 j0) := by
    have hpre : HasDerivAt (fun t => mlpPre x W1 (Function.update b1 j0 t) j0) 1 (b1 j0) := by
      unfold mlpPre
      simp only [Function.update_self]
      simpa using (hasDerivAt_id (b1 j0)).const_add (∑ k : Fin D, x k * W1 k j0)
    have hpre0 : mlpPre x W1 (Function.update b1 j0 (b1 j0)) j0 = mlpPre x W1 b1 j0 := by
      simp
    have h1 : HasDerivAt Real.tanh (1 - (Real.tanh (mlpPre x W1 b1 j0)) ^ 2)
        (mlpPre x W1 (Function.update b1 j0 (b1 j0)) j0) := by
      simpa [hpre0] using tanh_hasDerivAt_one_sub_sq (mlpPre x W1 b1 j0)
    have ht := h1.comp (b1 j0) hpre
    rw [mul_one] at ht
    exact ht
  have h := hasDerivAt_comp_loss hL
    (g := fun t => mlpLogit x W1 (Function.update b1 j0 t) W2 b2)
    (g' := fun l => (1 - (mlpAct x W1 b1 j0) ^ 2) * W2 j0 l)
    (t0 := b1 j0)
    (by simp)
    (fun l => by
      unfold mlpLogit
      have hsplit : ∀ t : ℝ,
          (∑ j : Fin H, mlpAct x W1 (Function.update b1 j0 t) j * W2 j l) + b2 l =
          mlpAct x W1 (Function.update b1 j0 t) j0 * W2 j0 l +
            ((∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l) + b2 l) := by
        intro t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0,
            mlpAct x W1 (Function.update b1 j0 t) j * W2 j l =
            ∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [mlpAct, mlpPre, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        ring
      simp_rw [hsplit]
      exact (hact.mul_const (W2 j0 l)).add_const _)
  convert h using 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Exact reverse-mode adjoint w.r.t. first-layer weight `W1_{k0, j0}`:
    `∂ L / ∂ W1_{k0, j0} = x_{k0} * ((∑_l dL_l * W2_{j0, l}) * (1 - act_{j0}^2))`. -/
theorem fusedMlp_hasDerivAt_w1 {D H C : ℕ}
    (x : Fin D → ℝ) (W1 : Fin D → Fin H → ℝ) (b1 : Fin H → ℝ)
    (W2 : Fin H → Fin C → ℝ) (b2 : Fin C → ℝ) (k0 : Fin D) (j0 : Fin H)
    (L : (Fin C → ℝ) → ℝ) (dL : Fin C → ℝ)
    (hL : HasFDerivAt L (∑ l : Fin C, dL l • coordProj l)
      (mlpLogit x W1 b1 W2 b2)) :
    HasDerivAt
      (fun t => L (mlpLogit x
        (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 W2 b2))
      (x k0 * ((∑ l : Fin C, dL l * W2 j0 l) * (1 - (mlpAct x W1 b1 j0) ^ 2)))
      (W1 k0 j0) := by
  have hpre : HasDerivAt
      (fun t => mlpPre x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j0)
      (x k0) (W1 k0 j0) := by
    unfold mlpPre
    have hsplit : ∀ t : ℝ,
        (∑ k : Fin D, x k * Function.update W1 k0 (Function.update (W1 k0) j0 t) k j0) + b1 j0 =
        x k0 * t + ((∑ k ∈ Finset.univ.erase k0, x k * W1 k j0) + b1 j0) := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), Function.update_self,
        Function.update_self]
      have hrest : ∑ k ∈ Finset.univ.erase k0,
          x k * Function.update W1 k0 (Function.update (W1 k0) j0 t) k j0 =
          ∑ k ∈ Finset.univ.erase k0, x k * W1 k j0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]
      ring
    simp_rw [hsplit]
    simpa using ((hasDerivAt_id (W1 k0 j0)).const_mul (x k0)).add_const
      ((∑ k ∈ Finset.univ.erase k0, x k * W1 k j0) + b1 j0)
  have hpre0 : mlpPre x (Function.update W1 k0 (Function.update (W1 k0) j0 (W1 k0 j0))) b1 j0 =
      mlpPre x W1 b1 j0 := by
    simp
  have hact : HasDerivAt
      (fun t => mlpAct x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j0)
      ((1 - (mlpAct x W1 b1 j0) ^ 2) * x k0) (W1 k0 j0) := by
    have h1 : HasDerivAt Real.tanh (1 - (Real.tanh (mlpPre x W1 b1 j0)) ^ 2)
        (mlpPre x (Function.update W1 k0 (Function.update (W1 k0) j0 (W1 k0 j0))) b1 j0) := by
      simpa [hpre0] using tanh_hasDerivAt_one_sub_sq (mlpPre x W1 b1 j0)
    exact h1.comp (W1 k0 j0) hpre
  have h := hasDerivAt_comp_loss hL
    (g := fun t => mlpLogit x
      (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 W2 b2)
    (g' := fun l => ((1 - (mlpAct x W1 b1 j0) ^ 2) * x k0) * W2 j0 l)
    (t0 := W1 k0 j0)
    (by
      funext l
      simp [mlpLogit, mlpAct, mlpPre])
    (fun l => by
      unfold mlpLogit
      have hsplit : ∀ t : ℝ,
          (∑ j : Fin H, mlpAct x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j *
              W2 j l) + b2 l =
          mlpAct x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j0 * W2 j0 l +
            ((∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l) + b2 l) := by
        intro t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0,
            mlpAct x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j * W2 j l =
            ∑ j ∈ Finset.univ.erase j0, mlpAct x W1 b1 j * W2 j l := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ j0 := Finset.ne_of_mem_erase hj
          have hact_eq : mlpAct x (Function.update W1 k0 (Function.update (W1 k0) j0 t)) b1 j =
              mlpAct x W1 b1 j := by
            unfold mlpAct mlpPre
            congr 2
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k = k0
            · subst hk
              simp [Function.update_self, Function.update_of_ne hjne]
            · simp [Function.update_of_ne hk]
          rw [hact_eq]
        rw [hrest]
        ring
      simp_rw [hsplit]
      exact (hact.mul_const (W2 j0 l)).add_const _)
  convert h using 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ## 4. Exact equivalence of tiled row-block accumulation -/

/-- Summing any per-row quantity (scalar loss or parameter gradient) over `N` observations in
    contiguous `B`-row tiles plus a remainder tile equals the untiled sum. -/
theorem tiled_sum_eq (B N : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ Finset.range (N / B), ∑ r ∈ Finset.range B, f (b * B + r)) +
      (∑ r ∈ Finset.range (N % B), f ((N / B) * B + r)) =
    ∑ i ∈ Finset.range N, f i := by
  have hfull : ∀ q : ℕ,
      ∑ b ∈ Finset.range q, ∑ r ∈ Finset.range B, f (b * B + r) =
      ∑ i ∈ Finset.range (q * B), f i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  rw [hfull (N / B), ← Finset.sum_range_add]
  have hdiv : N / B * B + N % B = N := by
    have := Nat.div_add_mod N B
    linarith
  rw [hdiv]

end Cascade.Transforms.FusedDenseAdjoints

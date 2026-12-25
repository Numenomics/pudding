import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Exact identities for `numenomics-ir` discrete contraction, Taylor jets, and ODE sensitivity decoupling

This module formalizes the mathematical identities backing the `numenomics-ir` performance
optimizations:

1. **Two-pass forward-backward chain marginal identity (`planner/discrete.rs`)**:
   For a chain factor graph on `T + 1` discrete variables with unary potentials `φ_t(x_t)` and
   pairwise transition potentials `ψ_t(x_t, x_{t+1})`, the product of forward and backward
   messages `α_t(s) * β_t(s)` equals the exact unnormalized marginal sum over all assignments
   with `x_t = s`. Consequently the partition function `Z = ∑_s α_t(s) β_t(s)` is invariant
   across all positions `t`, and the normalized marginal `(α_t(s) β_t(s)) / Z` equals the exact
   conditional probability `P(x_t = s)`.
2. **Elementwise second-order jet locality (`graph/eval.rs`)**:
   For a coordinate-wise transform `F(y)_i = f_i(y_i)` and elementwise log-Jacobian
   `logJac(y) = ∑_i g_i(y_i)`, the directional first and second derivatives along the `k`-th
   coordinate ray `y + t e_k` vanish identically on all `i ≠ k` and equal
   `(f_k'(y_k), f_k''(y_k))` at `i = k` (and `(g_k'(y_k), g_k''(y_k))` for the log-Jacobian).
   Evaluating a single slot's 2-jet therefore matches constraining the entire block.
3. **ODE state-sensitivity decoupling (`ode.rs`)**:
   The forward state trajectory `y(t)` solving `y' = f(t, y)` is decoupled from the augmented
   variational sensitivity equations `S' = g(t, y, S)`. Under a Lipschitz condition on `f`,
   any solution `(y_c, S)` of the coupled system has `y_c(t) = y(t)` identically for all `t`,
   and every explicit Runge-Kutta step produces identical state updates with or without
   sensitivities.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Transforms.IrDiscreteAndJetIdentities

/-! ## 1. Two-pass forward-backward chain marginal identity -/

section ChainForwardBackward

variable {S : Type*} [Fintype S]

/-- Unnormalized weight of an assignment `x : Fin (T + 1) → S` on a chain factor graph with
unary potentials `φ` and pairwise transition potentials `ψ`. -/
def chainWeight (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (x : Fin (T + 1) → S) : ℝ :=
  (∏ i : Fin (T + 1), φ i.val (x i)) * (∏ i : Fin T, ψ i.val (x i.castSucc) (x i.succ))

/-- Partition function `Z = ∑_x chainWeight T φ ψ x`. -/
def chainPartition (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) : ℝ :=
  ∑ x : Fin (T + 1) → S, chainWeight T φ ψ x

/-- Exact unnormalized marginal at position `t` and state `s`. -/
def chainMarginal [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (t : Fin (T + 1)) (s : S) : ℝ :=
  ∑ x : Fin (T + 1) → S, if x t = s then chainWeight T φ ψ x else 0

/-- Forward sum-product message `α_t(s)`. -/
def alpha (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) : ℕ → S → ℝ
  | 0, s => φ 0 s
  | t + 1, s => φ (t + 1) s * ∑ s' : S, alpha φ ψ t s' * ψ t s' s

/-- Backward message indexed by steps `d` from the right endpoint `T`. -/
def betaFrom (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (T : ℕ) : ℕ → S → ℝ
  | 0, _ => 1
  | d + 1, s => ∑ s' : S, ψ (T - (d + 1)) s s' * φ (T - d) s' * betaFrom φ ψ T d s'

/-- Backward sum-product message `β_t(s)` for a chain ending at index `T`. -/
def beta (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (t : ℕ) (s : S) : ℝ :=
  betaFrom φ ψ T (T - t) s

@[simp]
lemma beta_last (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (s : S) :
    beta T φ ψ T s = 1 := by
  simp [beta, betaFrom]

lemma beta_step (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) {t : ℕ} (ht : t < T) (s : S) :
    beta T φ ψ t s = ∑ s' : S, ψ t s s' * φ (t + 1) s' * beta T φ ψ (t + 1) s' := by
  unfold beta
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub, betaFrom]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have h1 : T - (T - (t + 1) + 1) = t := by omega
  have h2 : T - (T - (t + 1)) = t + 1 := by omega
  rw [h1, h2]

omit [Fintype S] in
/-- Peeling off the last variable `u = x (Fin.last (T + 1))` factors `chainWeight`. -/
private lemma chainWeight_snoc (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (y : Fin (T + 1) → S) (u : S) :
    chainWeight (T + 1) φ ψ (Fin.snoc y u) =
      chainWeight T φ ψ y * (φ (T + 1) u * ψ T (y (Fin.last T)) u) := by
  let x : Fin (T + 2) → S := Fin.snoc y u
  change chainWeight (T + 1) φ ψ x = _
  unfold chainWeight
  have h1 : (∏ i : Fin (T + 2), φ i.val (x i)) =
      (∏ i : Fin (T + 1), φ i.val (y i)) * φ (T + 1) u := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [x, Fin.snoc_castSucc]
    · simp [x, Fin.snoc_last]
  have h2 : (∏ i : Fin (T + 1), ψ i.val (x i.castSucc) (x i.succ)) =
      (∏ i : Fin T, ψ i.val (y i.castSucc) (y i.succ)) * ψ T (y (Fin.last T)) u := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hx1 : x i.castSucc.castSucc = y i.castSucc :=
        Fin.snoc_castSucc (α := fun _ => S) u y i.castSucc
      have hx2 : x i.castSucc.succ = y i.succ := by
        change Fin.snoc (α := fun _ => S) y u i.succ.castSucc = y i.succ
        exact Fin.snoc_castSucc (α := fun _ => S) u y i.succ
      rw [Fin.val_castSucc, hx1, hx2]
    · have hx1 : x (Fin.last T).castSucc = y (Fin.last T) :=
        Fin.snoc_castSucc (α := fun _ => S) u y (Fin.last T)
      have hx2 : x (Fin.last T).succ = u := by
        change Fin.snoc (α := fun _ => S) y u (Fin.last (T + 1)) = u
        exact Fin.snoc_last (α := fun _ => S) u y
      rw [Fin.val_last, hx1, hx2]
  rw [h1, h2]
  ring

/-- Equivalence splitting `Fin (T + 2) → S` into prefix `Fin (T + 1) → S` and last entry `S`. -/
private def snocEquiv (T : ℕ) : (Fin (T + 1) → S) × S ≃ (Fin (T + 2) → S) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last (T + 1)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.init, Fin.snoc_castSucc]

/-- Absorbing the last variable `T + 1` into unary potential `T`. -/
private def absorbLast (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (i : ℕ) (r : S) : ℝ :=
  if i = T then φ T r * ∑ u : S, ψ T r u * φ (T + 1) u else φ i r

private lemma alpha_congr_lt (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    {k : ℕ} (hk : k < T) (s : S) :
    alpha (absorbLast T φ ψ) ψ k s = alpha φ ψ k s := by
  induction k generalizing s with
  | zero =>
    simp [alpha, absorbLast, Nat.ne_of_lt hk]
  | succ k ih =>
    simp only [alpha, absorbLast, Nat.ne_of_lt hk, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [ih (Nat.lt_of_succ_lt hk)]

private lemma alpha_absorbLast_eq (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ) (s : S) :
    alpha (absorbLast T φ ψ) ψ T s =
      alpha φ ψ T s * ∑ u : S, ψ T s u * φ (T + 1) u := by
  cases T with
  | zero =>
    simp [alpha, absorbLast]
  | succ m =>
    simp only [alpha, absorbLast, ↓reduceIte]
    have hsum :
        (∑ s' : S, alpha (absorbLast (m + 1) φ ψ) ψ m s' * ψ m s' s) =
          ∑ s' : S, alpha φ ψ m s' * ψ m s' s := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [alpha_congr_lt (m + 1) φ ψ (Nat.lt_succ_self m) s']
    rw [hsum]
    ring

private lemma betaFrom_absorbLast (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    {d : ℕ} (hd1 : 1 ≤ d) (hdT : d ≤ T) (s : S) :
    betaFrom (absorbLast T φ ψ) ψ T d s = betaFrom φ ψ (T + 1) (d + 1) s := by
  induction d generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [betaFrom, mul_one, absorbLast]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hsub1 : T + 1 - 2 = T - 1 := by omega
      have hsub2 : T + 1 - 1 = T := by omega
      have hsub3 : T - 0 = T := by omega
      have hsub4 : T + 1 - 0 = T + 1 := by omega
      rw [hsub1, hsub2, hsub3, hsub4]
      simp only [↓reduceIte]
      ring
    | succ m =>
      rw [betaFrom, betaFrom]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hne : T - (m + 1) ≠ T := by omega
      have h1 : T + 1 - (m + 1 + 1 + 1) = T - (m + 1 + 1) := by omega
      have h2 : T + 1 - (m + 1 + 1) = T - (m + 1) := by omega
      rw [h1, h2]
      simp only [absorbLast, hne, ↓reduceIte]
      rw [ih (by omega) (by omega) s']

private lemma chainWeight_absorbLast (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (y : Fin (T + 1) → S) :
    chainWeight T (absorbLast T φ ψ) ψ y =
      chainWeight T φ ψ y * ∑ u : S, ψ T (y (Fin.last T)) u * φ (T + 1) u := by
  unfold chainWeight
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hprefix :
      (∏ i : Fin T, absorbLast T φ ψ i.castSucc.val (y i.castSucc)) =
        ∏ i : Fin T, φ i.castSucc.val (y i.castSucc) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [absorbLast, Nat.ne_of_lt i.isLt]
  rw [hprefix]
  simp only [Fin.val_last, absorbLast, ↓reduceIte]
  ring

/-- **Forward-backward exact unnormalized marginal identity**:
`∑_{x : x_t = s} chainWeight T φ ψ x = α_t(s) * β_t(s)`. -/
theorem chainMarginal_eq_alpha_mul_beta [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ)
    (ψ : ℕ → S → S → ℝ) (t : Fin (T + 1)) (s : S) :
    chainMarginal T φ ψ t s = alpha φ ψ t.val s * beta T φ ψ t.val s := by
  induction T generalizing φ s with
  | zero =>
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    unfold chainMarginal chainWeight
    simp only [Fin.val_zero, alpha, beta_last, mul_one, Finset.univ_eq_empty, Finset.prod_empty]
    let e : S ≃ (Fin 1 → S) := Equiv.funUnique (Fin 1) S |>.symm
    rw [← Equiv.sum_comp e]
    simp [e]
  | succ T ih =>
    unfold chainMarginal
    rw [← Equiv.sum_comp (snocEquiv T)]
    rw [Fintype.sum_prod_type]
    refine Fin.lastCases ?_ ?_ t
    · -- Right endpoint `t = Fin.last (T + 1)`
      simp only [snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, Fin.val_last, beta_last, mul_one]
      have hinner :
          ∀ y : Fin (T + 1) → S,
            (∑ u : S, if u = s then chainWeight (T + 1) φ ψ (Fin.snoc y u) else 0) =
              chainWeight T φ ψ y * (φ (T + 1) s * ψ T (y (Fin.last T)) s) := by
        intro y
        rw [Finset.sum_ite_eq' Finset.univ s]
        simp [chainWeight_snoc]
      simp_rw [hinner]
      have hpart :
          (∑ y : Fin (T + 1) → S, chainWeight T φ ψ y * (φ (T + 1) s * ψ T (y (Fin.last T)) s)) =
            φ (T + 1) s *
              ∑ s' : S,
                (∑ y : Fin (T + 1) → S, if y (Fin.last T) = s' then chainWeight T φ ψ y else 0) *
                  ψ T s' s := by
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hstep :
            (∑ s' : S, φ (T + 1) s * ((if y (Fin.last T) = s' then chainWeight T φ ψ y else 0) *
              ψ T s' s)) =
              ∑ s' : S, if y (Fin.last T) = s' then
                φ (T + 1) s * (chainWeight T φ ψ y * ψ T s' s) else 0 := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          split_ifs <;> ring
        rw [hstep, Finset.sum_ite_eq Finset.univ (y (Fin.last T))]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [hpart, alpha]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hih := ih φ (Fin.last T) s'
      unfold chainMarginal at hih
      simp only [Fin.val_last, beta_last, mul_one] at hih
      rw [hih]
    · -- Interior position `t = t₀.castSucc`
      intro t₀
      simp only [snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.val_castSucc]
      have hcollapse :
          (∑ y : Fin (T + 1) → S, ∑ u : S,
              if y t₀ = s then chainWeight (T + 1) φ ψ (Fin.snoc y u) else 0) =
            chainMarginal T (absorbLast T φ ψ) ψ t₀ s := by
        unfold chainMarginal
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y t₀ = s
        · simp only [hy, ↓reduceIte]
          simp_rw [chainWeight_snoc]
          rw [chainWeight_absorbLast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
        · simp [hy]
      rw [hcollapse, ih (absorbLast T φ ψ) t₀ s]
      by_cases hlt : t₀.val < T
      · rw [alpha_congr_lt T φ ψ hlt s]
        congr 1
        unfold beta
        have hsub : T + 1 - t₀.val = (T - t₀.val) + 1 := by omega
        rw [hsub]
        exact betaFrom_absorbLast T φ ψ (by omega) (by omega) s
      · have heq : t₀.val = T := by omega
        rw [heq, alpha_absorbLast_eq, beta_last, mul_one]
        congr 1
        unfold beta
        have hsub : T + 1 - T = 1 := by omega
        rw [hsub, betaFrom]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : T + 1 - 1 = T := by omega
        have h2 : T + 1 - 0 = T + 1 := by omega
        rw [h1, h2, betaFrom, mul_one]

/-- The partition function equals `∑_s α_t(s) β_t(s)` at every position `t`. -/
theorem chainPartition_eq_sum_alpha_mul_beta [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ)
    (ψ : ℕ → S → S → ℝ) (t : Fin (T + 1)) :
    chainPartition T φ ψ = ∑ s : S, alpha φ ψ t.val s * beta T φ ψ t.val s := by
  simp_rw [← chainMarginal_eq_alpha_mul_beta T φ ψ t]
  unfold chainPartition chainMarginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (x t)]
  simp

/-- Invariance of `∑_s α_t(s) β_t(s)` across all chain positions `t₁, t₂`. -/
theorem chainPartition_invariant [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (t₁ t₂ : Fin (T + 1)) :
    (∑ s : S, alpha φ ψ t₁.val s * beta T φ ψ t₁.val s) =
      ∑ s : S, alpha φ ψ t₂.val s * beta T φ ψ t₂.val s := by
  rw [← chainPartition_eq_sum_alpha_mul_beta T φ ψ t₁,
      ← chainPartition_eq_sum_alpha_mul_beta T φ ψ t₂]

/-- **Exact normalized forward-backward marginal**:
`α_t(s) β_t(s) / Z = (∑_{x : x_t = s} weight(x)) / Z`. -/
theorem chainNormalizedMarginal_eq [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (t : Fin (T + 1)) (s : S) :
    (alpha φ ψ t.val s * beta T φ ψ t.val s) / chainPartition T φ ψ =
      chainMarginal T φ ψ t s / chainPartition T φ ψ := by
  rw [chainMarginal_eq_alpha_mul_beta]

/-- The normalized forward-backward marginals sum to 1 whenever `Z ≠ 0`. -/
theorem chainNormalizedMarginal_sum_one [DecidableEq S] (T : ℕ) (φ : ℕ → S → ℝ)
    (ψ : ℕ → S → S → ℝ) (t : Fin (T + 1)) (hZ : chainPartition T φ ψ ≠ 0) :
    (∑ s : S, (alpha φ ψ t.val s * beta T φ ψ t.val s) / chainPartition T φ ψ) = 1 := by
  rw [← Finset.sum_div, ← chainPartition_eq_sum_alpha_mul_beta T φ ψ t, div_self hZ]

/-- Strictly positive potentials (e.g., `exp` of finite log-potentials) give `Z > 0`. -/
theorem chainPartition_pos [Nonempty S] (T : ℕ) (φ : ℕ → S → ℝ) (ψ : ℕ → S → S → ℝ)
    (hφ : ∀ t s, 0 < φ t s) (hψ : ∀ t s₁ s₂, 0 < ψ t s₁ s₂) :
    0 < chainPartition T φ ψ := by
  unfold chainPartition
  refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
  unfold chainWeight
  exact mul_pos (Finset.prod_pos fun i _ => hφ _ _) (Finset.prod_pos fun i _ => hψ _ _ _)

end ChainForwardBackward

/-! ## 2. Elementwise second-order jet locality (`graph/eval.rs`) -/

section ElementwiseJet

variable {d : ℕ}

/-- Coordinate-wise map `F(y)_i = f_i(y_i)`. -/
def elemMap (f : Fin d → ℝ → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => f i (y i)

/-- Coordinate ray `γ_k(t) = y + t e_k`. -/
def coordRay (y : Fin d → ℝ) (k : Fin d) (t : ℝ) : Fin d → ℝ :=
  Function.update y k (y k + t)

/-- Off-diagonal coordinates (`i ≠ k`) are constant along the `k`-th ray, so their first and
second directional derivatives both vanish identically. -/
theorem elemMap_ray_off_diag (f : Fin d → ℝ → ℝ) (y : Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) :
    HasDerivAt (fun t => elemMap f (coordRay y k t) i) 0 0 ∧
      HasDerivAt (deriv fun t => elemMap f (coordRay y k t) i) 0 0 := by
  have hconst : (fun t => elemMap f (coordRay y k t) i) = fun _ => f i (y i) := by
    funext t
    simp [elemMap, coordRay, Function.update_of_ne hik]
  rw [hconst]
  refine ⟨hasDerivAt_const 0 (f i (y i)), ?_⟩
  have hderiv : (deriv fun _ : ℝ => f i (y i)) = fun _ => 0 := by
    funext t
    exact deriv_const t (f i (y i))
  rw [hderiv]
  exact hasDerivAt_const 0 0

/-- Along the `k`-th coordinate ray, the `k`-th output's first and second derivatives at `t = 0`
equal `(f_k'(y_k), f_k''(y_k))` independently of all other coordinates `y_i` (`i ≠ k`). -/
theorem elemMap_ray_diag (f : Fin d → ℝ → ℝ) (y : Fin d → ℝ) (k : Fin d) (f1 f2 : ℝ)
    (h1 : HasDerivAt (f k) f1 (y k))
    (h2 : HasDerivAt (deriv (f k)) f2 (y k)) :
    HasDerivAt (fun t => elemMap f (coordRay y k t) k) f1 0 ∧
      HasDerivAt (deriv fun t => elemMap f (coordRay y k t) k) f2 0 := by
  have heq : (fun t => elemMap f (coordRay y k t) k) = fun t => f k (y k + t) := by
    funext t
    simp [elemMap, coordRay]
  rw [heq]
  have hshift : HasDerivAt (fun t : ℝ => y k + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (y k)
  have hd1 : HasDerivAt (fun t : ℝ => f k (y k + t)) f1 0 := by
    have h1' : HasDerivAt (f k) f1 (y k + 0) := by simpa [add_zero] using h1
    have hcomp := h1'.comp (0 : ℝ) hshift
    simpa [Function.comp_def, mul_one] using hcomp
  have hderiv_eq : (deriv fun t : ℝ => f k (y k + t)) = fun t => deriv (f k) (y k + t) := by
    funext t
    exact deriv_comp_const_add (f k) (y k) t
  have hd2 : HasDerivAt (deriv fun t : ℝ => f k (y k + t)) f2 0 := by
    rw [hderiv_eq]
    have h2' : HasDerivAt (deriv (f k)) f2 (y k + 0) := by simpa [add_zero] using h2
    have hcomp := h2'.comp (0 : ℝ) hshift
    simpa [Function.comp_def, mul_one] using hcomp
  exact ⟨hd1, hd2⟩

/-- For an elementwise log-Jacobian `∑_i g_i(y_i)`, the first and second derivatives along the
`k`-th coordinate ray depend solely on the `k`-th term `g_k(y_k)`. -/
theorem elemLogJac_ray_jet (g : Fin d → ℝ → ℝ) (y : Fin d → ℝ) (k : Fin d) (g1 g2 : ℝ)
    (h1 : HasDerivAt (g k) g1 (y k))
    (h2 : HasDerivAt (deriv (g k)) g2 (y k)) :
    HasDerivAt (fun t => ∑ i : Fin d, g i (coordRay y k t i)) g1 0 ∧
      HasDerivAt (deriv fun t => ∑ i : Fin d, g i (coordRay y k t i)) g2 0 := by
  let rest : ℝ := ∑ i ∈ Finset.univ.erase k, g i (y i)
  have hsplit :
      (fun t => ∑ i : Fin d, g i (coordRay y k t i)) = fun t => g k (y k + t) + rest := by
    funext t
    rw [← Finset.add_sum_erase Finset.univ (fun i => g i (coordRay y k t i)) (Finset.mem_univ k)]
    simp only [coordRay, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsplit]
  have hshift : HasDerivAt (fun t : ℝ => y k + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (y k)
  have hbase1 : HasDerivAt (fun t : ℝ => g k (y k + t)) g1 0 := by
    have h1' : HasDerivAt (g k) g1 (y k + 0) := by simpa [add_zero] using h1
    have hcomp := h1'.comp (0 : ℝ) hshift
    simpa [Function.comp_def, mul_one] using hcomp
  have hd1 : HasDerivAt (fun t : ℝ => g k (y k + t) + rest) g1 0 :=
    hbase1.add_const rest
  have hderiv_eq :
      (deriv fun t : ℝ => g k (y k + t) + rest) = fun t => deriv (g k) (y k + t) := by
    funext t
    rw [deriv_add_const, deriv_comp_const_add]
  have hd2 : HasDerivAt (deriv fun t : ℝ => g k (y k + t) + rest) g2 0 := by
    rw [hderiv_eq]
    have h2' : HasDerivAt (deriv (g k)) g2 (y k + 0) := by simpa [add_zero] using h2
    have hcomp := h2'.comp (0 : ℝ) hshift
    simpa [Function.comp_def, mul_one] using hcomp
  exact ⟨hd1, hd2⟩

end ElementwiseJet

/-! ## 3. ODE state-sensitivity decoupling (`ode.rs`) -/

section OdeDecoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Solution `(y, S)` of a coupled state-sensitivity ODE system
`y' = f(t, y)`, `S' = g(t, y, S)` with initial condition `(y0, S0)` at `t0`. -/
def CoupledOdeSol (f : ℝ → E → E) (g : ℝ → E → M → M)
    (t0 : ℝ) (y0 : E) (S0 : M) (y : ℝ → E) (S : ℝ → M) : Prop :=
  y t0 = y0 ∧ S t0 = S0 ∧ ∀ t : ℝ, HasDerivAt (fun τ => (y τ, S τ)) (f t (y t), g t (y t) (S t)) t

/-- Solution `y` of the decoupled state-only ODE `y' = f(t, y)` with `y(t0) = y0`. -/
def StateOdeSol (f : ℝ → E → E) (t0 : ℝ) (y0 : E) (y : ℝ → E) : Prop :=
  y t0 = y0 ∧ ∀ t : ℝ, HasDerivAt y (f t (y t)) t

/-- Projecting a coupled state-sensitivity trajectory onto its state component solves the
decoupled state-only ODE. -/
theorem coupled_ode_projects_to_state (f : ℝ → E → E) (g : ℝ → E → M → M)
    (t0 : ℝ) (y0 : E) (S0 : M) (y : ℝ → E) (S : ℝ → M)
    (h : CoupledOdeSol f g t0 y0 S0 y S) :
    StateOdeSol f t0 y0 y := by
  refine ⟨h.1, fun t => ?_⟩
  have hfst := (ContinuousLinearMap.fst ℝ E M).hasFDerivAt.comp_hasDerivAt t (h.2.2 t)
  simpa [Function.comp_def] using hfst

/-- **ODE state-sensitivity uniqueness decoupling**:
If `f` is globally Lipschitz in the state variable, then the state trajectory `y_c` of any
coupled state-sensitivity solution `(y_c, S)` agrees identically with any solution `y` of
the state-only ODE sharing the same initial condition `y0` at `t0`, at every output time `t ≥ t0`. -/
theorem coupled_ode_state_eq_decoupled (f : ℝ → E → E) (g : ℝ → E → M → M)
    (K : NNReal) (hLip : ∀ t, LipschitzWith K (f t))
    (t0 : ℝ) (y0 : E) (S0 : M) (y_c y : ℝ → E) (S : ℝ → M)
    (hc : CoupledOdeSol f g t0 y0 S0 y_c S)
    (hs : StateOdeSol f t0 y0 y) :
    ∀ t : ℝ, t0 ≤ t → y_c t = y t := by
  have hproj := coupled_ode_projects_to_state f g t0 y0 S0 y_c S hc
  intro t ht
  have hcont_c : ContinuousOn y_c (Set.Icc t0 t) :=
    (continuous_iff_continuousAt.mpr fun τ => (hproj.2 τ).continuousAt).continuousOn
  have hcont_s : ContinuousOn y (Set.Icc t0 t) :=
    (continuous_iff_continuousAt.mpr fun τ => (hs.2 τ).continuousAt).continuousOn
  have hdist :=
    dist_le_of_trajectories_ODE hLip hcont_c
      (fun τ _ => (hproj.2 τ).hasDerivWithinAt)
      hcont_s
      (fun τ _ => (hs.2 τ).hasDerivWithinAt)
      (δ := 0)
      (by rw [hproj.1, hs.1, dist_self])
      t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- Explicit `s`-stage Runge-Kutta stages for a state-only ODE `y' = f(t, y)`. -/
def rkStagesState {s : ℕ} (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ)
    (f : ℝ → E → E) (t h : ℝ) (y : E) : (i : ℕ) → i ≤ s → (Fin i → E)
  | 0, _ => Fin.elim0
  | i + 1, hi =>
      let prev := rkStagesState a c f t h y i (Nat.le_of_succ_le hi)
      let idx : Fin s := ⟨i, hi⟩
      let stageY : E := y + ∑ j : Fin i, (h * a idx ⟨j.val, lt_trans j.isLt hi⟩) • prev j
      let ki : E := f (t + c idx * h) stageY
      Fin.snoc prev ki

/-- Explicit `s`-stage Runge-Kutta stages for the coupled ODE `(y', S') = (f(t, y), g(t, y, S))`. -/
def rkStagesCoupled {s : ℕ} (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ)
    (f : ℝ → E → E) (g : ℝ → E → M → M) (t h : ℝ) (y : E) (S : M) :
    (i : ℕ) → i ≤ s → (Fin i → E × M)
  | 0, _ => Fin.elim0
  | i + 1, hi =>
      let prev := rkStagesCoupled a c f g t h y S i (Nat.le_of_succ_le hi)
      let idx : Fin s := ⟨i, hi⟩
      let stageY : E := y + ∑ j : Fin i, (h * a idx ⟨j.val, lt_trans j.isLt hi⟩) • (prev j).1
      let stageS : M := S + ∑ j : Fin i, (h * a idx ⟨j.val, lt_trans j.isLt hi⟩) • (prev j).2
      let ki : E × M := (f (t + c idx * h) stageY, g (t + c idx * h) stageY stageS)
      Fin.snoc prev ki

private lemma rkStagesCoupled_fst {s : ℕ} (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ)
    (f : ℝ → E → E) (g : ℝ → E → M → M) (t h : ℝ) (y : E) (S : M)
    (i : ℕ) (hi : i ≤ s) (j : Fin i) :
    (rkStagesCoupled a c f g t h y S i hi j).1 = rkStagesState a c f t h y i hi j := by
  induction i with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp only [rkStagesCoupled, rkStagesState, Fin.snoc_last]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih (Nat.le_of_succ_le hi) r]
    · intro r
      simp only [rkStagesCoupled, rkStagesState, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hi) r

/-- **Explicit Runge-Kutta state-sensitivity decoupling**:
For any explicit `s`-stage Runge-Kutta method (including Dormand-Prince RK45) and any step `h`,
the state update of the coupled step on `(y, S)` equals the state-only step on `y`. -/
theorem rk_step_state_decoupled {s : ℕ} (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (g : ℝ → E → M → M) (t h : ℝ) (y : E) (S : M) :
    y + ∑ j : Fin s, (h * b j) • (rkStagesCoupled a c f g t h y S s le_rfl j).1 =
      y + ∑ j : Fin s, (h * b j) • rkStagesState a c f t h y s le_rfl j := by
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rkStagesCoupled_fst]

end OdeDecoupling

end Cascade.Transforms.IrDiscreteAndJetIdentities

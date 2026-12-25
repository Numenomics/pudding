import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Linear predictors with crossed group effects

`numenomics-ir` compiles many predictors `eta i = c i + sum_j k_j(i) x(a_j(i))` into one
operation. `x` holds the atoms (coefficients, group effects), `a_j(i)` is the atom that column `j`
of row `i` reads, and `k_j(i)` its coefficient. This file proves over the reals what that rests on.
Floating-point sums in another order agree with these only up to rounding.

1. **The reverse pass is the transpose.** The loop that adds `k_j(i) g(i)` to position `a_j(i)`
   (`scatter`) computes the vector-Jacobian product (`scatter_eq_vjp`, `vjp_adjoint`), also for
   repeated atoms and for atoms that no row reads (`vjp_eq_zero`).
2. **Tables of cells.** If the columns of a block depend on the row only through a cell number,
   their sum can be computed once per cell and looked up (`predictor_eq_table`). The reverse pass
   may then add up the rows of each cell first (`vjp_eq_table`).
3. **The order of the rows is free.** Permuting them permutes the predictors (`predictor_reindex`)
   and leaves the density and its gradient unchanged (`density_reindex`, `vjp_reindex`).
4. **The gradient.** The derivative of any differentiable function of the predictors is the
   reverse pass applied to its partial derivatives (`hasFDerivAt_density`).
-/

noncomputable section

open Finset

namespace Cascade.Transforms.SparsePredictor

variable {ι κ J γ : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype γ]
  [DecidableEq κ] [DecidableEq γ]

/-- Predictor of row `i`: its constant plus one term per column. -/
def predictor (c : ι → ℝ) (a : J → ι → κ) (k : J → ι → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  c i + ∑ j, k j i * x (a j i)

/-- Vector-Jacobian product of `predictor` with the row adjoints `g`. -/
def vjp (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (p : κ) : ℝ :=
  ∑ j, ∑ i, if a j i = p then k j i * g i else 0

/-! ## 1. The reverse pass -/

/-- The loop of the reverse pass: visit the entries `(column, row)` in the order of `l` and add
each contribution to the position it was read from. -/
def scatter (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (l : List (J × ι)) (adj : κ → ℝ) :
    κ → ℝ :=
  l.foldl (fun s e => Function.update s (a e.1 e.2) (s (a e.1 e.2) + k e.1 e.2 * g e.2)) adj

omit [Fintype ι] [Fintype κ] [Fintype J] in
lemma scatter_apply (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (l : List (J × ι))
    (adj : κ → ℝ) (p : κ) :
    scatter a k g l adj p =
      adj p + (l.map fun e => if a e.1 e.2 = p then k e.1 e.2 * g e.2 else 0).sum := by
  induction l generalizing adj with
  | nil => simp [scatter]
  | cons e l ih =>
    have h : scatter a k g (e :: l) adj = scatter a k g l
        (Function.update adj (a e.1 e.2) (adj (a e.1 e.2) + k e.1 e.2 * g e.2)) := rfl
    rw [h, ih, List.map_cons, List.sum_cons]
    by_cases hp : a e.1 e.2 = p
    · subst hp
      simp [add_assoc]
    · simp [hp, Function.update_of_ne (Ne.symm hp)]

omit [Fintype κ] in
/-- Scattering every entry once, in any order, adds the vector-Jacobian product. -/
theorem scatter_eq_vjp (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (l : List (J × ι))
    (hl : l.Nodup) (hmem : ∀ e, e ∈ l) (adj : κ → ℝ) (p : κ) :
    scatter a k g l adj p = adj p + vjp a k g p := by
  classical
  have hu : l.toFinset = (univ : Finset (J × ι)) := by
    ext e
    simp [hmem e]
  rw [scatter_apply, ← List.sum_toFinset _ hl, hu, Fintype.sum_prod_type]
  rfl

/-- The adjoint identity: `⟨g, eta(x) - c⟩ = ⟨vjp g, x⟩`. -/
theorem vjp_adjoint (c : ι → ℝ) (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (x : κ → ℝ) :
    ∑ i, g i * (predictor c a k x i - c i) = ∑ p, vjp a k g p * x p := by
  have hr : ∀ p, vjp a k g p * x p =
      ∑ j, ∑ i, if a j i = p then k j i * g i * x p else 0 := fun p => by
    simp only [vjp, sum_mul, ite_mul, zero_mul]
  simp only [hr, predictor, add_sub_cancel_left, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq univ (a j i) fun p => k j i * g i * x p]
  simp only [mem_univ, ite_true]
  ring

omit [Fintype κ] in
/-- An atom that no row reads (an empty group) gets no adjoint. -/
theorem vjp_eq_zero (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (p : κ)
    (h : ∀ j i, a j i ≠ p) : vjp a k g p = 0 := by
  simp [vjp, h]

/-! ## 2. Tables of cells -/

omit [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq κ] [DecidableEq γ] in
/-- Columns that depend on the row only through its cell are a lookup in the table of their
sums. -/
theorem predictor_eq_table (cell : ι → γ) (c : ι → ℝ) (a : J → γ → κ) (k : J → γ → ℝ)
    (x : κ → ℝ) (i : ι) :
    predictor c (fun j i => a j (cell i)) (fun j i => k j (cell i)) x i =
      predictor c (fun (_ : Unit) i => cell i) (fun _ _ => 1) (predictor 0 a k x) i := by
  simp [predictor]

omit [Fintype κ] in
/-- The reverse pass through the table equals the direct one. -/
theorem vjp_eq_table (cell : ι → γ) (a : J → γ → κ) (k : J → γ → ℝ) (g : ι → ℝ) (p : κ) :
    vjp (fun j i => a j (cell i)) (fun j i => k j (cell i)) g p =
      vjp a k (vjp (fun (_ : Unit) i => cell i) (fun _ _ => 1) g) p := by
  simp only [vjp, univ_unique, sum_singleton, one_mul]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ q, (if a j q = p then k j q * ∑ i, (if cell i = q then g i else 0) else 0) =
      ∑ i, if cell i = q then (if a j q = p then k j q * g i else 0) else 0 := fun q => by
    by_cases hq : a j q = p <;> simp [hq, mul_sum]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Columns may be split into blocks: the terms of two blocks add. -/
theorem predictor_blocks {K : Type*} [Fintype K] (c : ι → ℝ) (a : J → ι → κ) (k : J → ι → ℝ)
    (b : K → ι → κ) (l : K → ι → ℝ) (x : κ → ℝ) (i : ι) :
    predictor c (Sum.elim a b) (Sum.elim k l) x i =
      predictor (predictor c a k x) b l x i := by
  simp [predictor, add_assoc]

omit [Fintype κ] in
/-- The vector-Jacobian products of two blocks add. -/
theorem vjp_blocks {K : Type*} [Fintype K] (a : J → ι → κ) (k : J → ι → ℝ)
    (b : K → ι → κ) (l : K → ι → ℝ) (g : ι → ℝ) (p : κ) :
    vjp (Sum.elim a b) (Sum.elim k l) g p = vjp a k g p + vjp b l g p := by
  simp only [vjp, Fintype.sum_sum_type]
  rfl

/-! ## 3. The order of the rows -/

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Permuting the rows permutes the predictors. -/
theorem predictor_reindex (s : ι ≃ ι) (c : ι → ℝ) (a : J → ι → κ) (k : J → ι → ℝ) (x : κ → ℝ) :
    predictor (c ∘ s) (fun j => a j ∘ s) (fun j => k j ∘ s) x = predictor c a k x ∘ s := rfl

omit [Fintype κ] in
/-- The vector-Jacobian product does not depend on the order of the rows. -/
theorem vjp_reindex (s : ι ≃ ι) (a : J → ι → κ) (k : J → ι → ℝ) (g : ι → ℝ) (p : κ) :
    vjp (fun j => a j ∘ s) (fun j => k j ∘ s) (g ∘ s) p = vjp a k g p :=
  sum_congr rfl fun j _ => Equiv.sum_comp s fun i => if a j i = p then k j i * g i else 0

omit [Fintype κ] [DecidableEq κ] in
/-- A log density that adds one term per row does not depend on the order of the rows. -/
theorem density_reindex (s : ι ≃ ι) (phi : ι → ℝ → ℝ) (c : ι → ℝ) (a : J → ι → κ)
    (k : J → ι → ℝ) (x : κ → ℝ) :
    ∑ i, phi (s i) (predictor (c ∘ s) (fun j => a j ∘ s) (fun j => k j ∘ s) x i) =
      ∑ i, phi i (predictor c a k x i) :=
  Equiv.sum_comp s fun i => phi i (predictor c a k x i)

/-! ## 4. The gradient -/

/-- The derivative of `sum_i phi_i(eta_i(x))` in direction `v` is `⟨vjp g, v⟩` for the partial
derivatives `g i = phi_i'(eta_i(x))`. -/
theorem hasFDerivAt_density (phi : ι → ℝ → ℝ) (g : ι → ℝ) (c : ι → ℝ) (a : J → ι → κ)
    (k : J → ι → ℝ) (x : κ → ℝ) (h : ∀ i, HasDerivAt (phi i) (g i) (predictor c a k x i)) :
    HasFDerivAt (fun x => ∑ i, phi i (predictor c a k x i))
      (∑ p, vjp a k g p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) p) x := by
  have hp : ∀ i, HasFDerivAt (fun x => predictor c a k x i)
      (∑ j, k j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (a j i)) x := by
    intro i
    refine HasFDerivAt.const_add (c i) (HasFDerivAt.fun_sum fun j _ => ?_)
    exact (hasFDerivAt_apply (a j i) x).const_mul (k j i)
  have hs := HasFDerivAt.fun_sum (u := univ) fun i _ => (h i).comp_hasFDerivAt x (hp i)
  refine hs.congr_fderiv ?_
  ext v
  have e := vjp_adjoint 0 a k g v
  simpa [predictor] using e

end Cascade.Transforms.SparsePredictor

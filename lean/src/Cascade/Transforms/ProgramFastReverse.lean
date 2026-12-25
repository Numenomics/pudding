import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Fast Batched Evaluation and Reverse-Mode Differentiation (`ProgramFastReverse`)

This module formalizes the three mathematical equivalences behind the compiled-density
`Program` and `vmath` optimizations:

1. **Dual-`Index` `ArrayMap` Equivalence (`Op::Map2`):**
   Splitting a concatenated operand index `Fin.addCases idxA idxB` of a two-operand
   `ArrayMap` (e.g., `MatMul(A, B)` or `SolveLower(L, b)`) into two independent index maps
   `(idxA, idxB)` yields identical gathered forward inputs (`gather_append`) and identical
   reverse-mode adjoint accumulation (`scatterAdd_append`), even when `idxA` and `idxB`
   alias or overlap arbitrarily (`scatterAdd_comm`, `scatterAdd_aliased_self`). When an
   index is a contiguous run (`Index::Run`), scatter-add reduces to direct in-place slice
   accumulation (`scatterAdd_run`, `scatterAdd_disjoint_runs`).

2. **Exact Unary Adjoint Identities:**
   Exact derivative and VJP formulas for the five specialized unary ops in `Program::reverse`:
   - `Square`: `d/dx (x²) = 2x`
   - `Ln`: `d/dx (ln x) = 1/x` (`x > 0`)
   - `Recip`: `d/dx (1/x) = -(1/x)²` (`x ≠ 0`)
   - `Sqrt`: `d/dx (√x) = 1 / (2 √x)` (`x > 0`)
   - `Sigmoid`: `d/dx (σ(x)) = σ(x)(1 - σ(x)) = exp(-|x|) / (1 + exp(-|x|))²`
     (the cancellation-free form cached by `vmath::sigmoid`).

3. **Algebraic Identities for Single-Path `vmath::tanh`:**
   - Odd symmetry: `tanh(-x) = -tanh(x)`
   - Exponential form: `tanh(x) = (1 - exp(-2x)) / (1 + exp(-2x))`
   - Cancellation-free `expm1` form: `tanh(x) = -(exp(-2x) - 1) / (2 + (exp(-2x) - 1))`
   - Strict unit bound: `|tanh(x)| < 1`
   - Exact derivative: `d/dx tanh(x) = 1 - tanh(x)²`.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Transforms.ProgramFastReverse

/-! ## 1. Dual-`Index` Gather and Scatter-Add Equivalence -/

/-- Gather values from `vals` according to an index map `idx`. -/
def gather {m s : ℕ} (idx : Fin m → Fin s) (vals : Fin s → ℝ) : Fin m → ℝ :=
  fun i => vals (idx i)

/-- Reverse-mode scatter-add: transpose of `gather`, adding `g i` into `adj (idx i)`. -/
def scatterAdd {m s : ℕ} (idx : Fin m → Fin s) (g : Fin m → ℝ) (adj : Fin s → ℝ) : Fin s → ℝ :=
  fun j => adj j + ∑ i : Fin m, if idx i = j then g i else 0

/-- A contiguous run index `start, start + 1, ..., start + m - 1`. -/
def runIdx {m s : ℕ} (start : ℕ) (h : start + m ≤ s) : Fin m → Fin s :=
  fun i => ⟨start + i.1, by omega⟩

/-- Splitting a concatenated operand index into two independent indices gathers the exact
same inputs as concatenating the two individual gathers. -/
theorem gather_append {na nb s : ℕ}
    (idxA : Fin na → Fin s) (idxB : Fin nb → Fin s) (vals : Fin s → ℝ) :
    gather (Fin.addCases idxA idxB) vals =
      Fin.addCases (gather idxA vals) (gather idxB vals) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [gather]
  · simp [gather]

/-- Scattering a concatenated adjoint `(gA, gB)` through a concatenated index `(idxA, idxB)`
equals accumulating `gA` through `idxA` followed by `gB` through `idxB`, even when `idxA`
and `idxB` alias or overlap arbitrarily. -/
theorem scatterAdd_append {na nb s : ℕ}
    (idxA : Fin na → Fin s) (idxB : Fin nb → Fin s)
    (gA : Fin na → ℝ) (gB : Fin nb → ℝ) (adj : Fin s → ℝ) :
    scatterAdd (Fin.addCases idxA idxB) (Fin.addCases gA gB) adj =
      scatterAdd idxB gB (scatterAdd idxA gA adj) := by
  funext k
  simp only [scatterAdd, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  ring

/-- Additive scatter-add steps commute regardless of overlap or aliasing. -/
theorem scatterAdd_comm {na nb s : ℕ}
    (idxA : Fin na → Fin s) (idxB : Fin nb → Fin s)
    (gA : Fin na → ℝ) (gB : Fin nb → ℝ) (adj : Fin s → ℝ) :
    scatterAdd idxB gB (scatterAdd idxA gA adj) =
      scatterAdd idxA gA (scatterAdd idxB gB adj) := by
  funext k
  simp only [scatterAdd]
  ring

/-- When both operands share the exact same index (e.g. `MatMul(A, A)`), sequential
scatter-add accumulates the sum of both adjoints without overwriting either. -/
theorem scatterAdd_aliased_self {m s : ℕ}
    (idx : Fin m → Fin s) (gA gB : Fin m → ℝ) (adj : Fin s → ℝ) :
    scatterAdd idx gB (scatterAdd idx gA adj) =
      scatterAdd idx (fun i => gA i + gB i) adj := by
  funext k
  simp only [scatterAdd]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Contiguous `runIdx` is injective. -/
theorem runIdx_injective {m s : ℕ} (start : ℕ) (h : start + m ≤ s) :
    Function.Injective (runIdx start h) := by
  intro i j hij
  ext
  have : start + i.1 = start + j.1 := congrArg Fin.val hij
  omega

/-- For a contiguous `Index::Run`, scatter-add adds `g i` directly to slot `start + i`
and leaves all slots outside `[start, start + m)` untouched. -/
theorem scatterAdd_run {m s : ℕ} (start : ℕ) (h : start + m ≤ s)
    (g : Fin m → ℝ) (adj : Fin s → ℝ) (k : Fin s) :
    scatterAdd (runIdx start h) g adj k =
      if hk : start ≤ k.1 ∧ k.1 < start + m then
        adj k + g ⟨k.1 - start, by omega⟩
      else
        adj k := by
  simp only [scatterAdd]
  split_ifs with hk
  · set i0 : Fin m := ⟨k.1 - start, by omega⟩
    have hi0 : runIdx start h i0 = k := by
      ext
      simp only [runIdx, i0]
      omega
    have hsum : (∑ i : Fin m, if runIdx start h i = k then g i else 0) = g i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [hi0]
      · intro i _ hne
        have : runIdx start h i ≠ k := fun heq => hne (runIdx_injective start h (heq.trans hi0.symm))
        simp [this]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    rw [hsum]
  · have hsum : (∑ i : Fin m, if runIdx start h i = k then g i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : runIdx start h i ≠ k := by
        intro heq
        have : start + i.1 = k.1 := congrArg Fin.val heq
        exact hk ⟨by omega, by omega⟩
      simp [hne]
    rw [hsum, add_zero]

/-- Two disjoint contiguous runs accumulate independently in-place into their respective
slices and equal the concatenated scatter-add. -/
theorem scatterAdd_disjoint_runs {na nb s : ℕ}
    (sa sb : ℕ) (ha : sa + na ≤ s) (hb : sb + nb ≤ s)
    (hdisj : sa + na ≤ sb ∨ sb + nb ≤ sa)
    (gA : Fin na → ℝ) (gB : Fin nb → ℝ) (adj : Fin s → ℝ) (k : Fin s) :
    scatterAdd (Fin.addCases (runIdx sa ha) (runIdx sb hb)) (Fin.addCases gA gB) adj k =
      if hka : sa ≤ k.1 ∧ k.1 < sa + na then
        adj k + gA ⟨k.1 - sa, by omega⟩
      else if hkb : sb ≤ k.1 ∧ k.1 < sb + nb then
        adj k + gB ⟨k.1 - sb, by omega⟩
      else
        adj k := by
  rw [scatterAdd_append, scatterAdd_run, scatterAdd_run]
  split_ifs with hkb hka hka'
  · exfalso; omega
  · rfl
  · rfl
  · rfl

/-! ## 2. Exact Unary Adjoint Identities -/

/-- Exact derivative of `Square`: `d/dx (x²) = 2x`. -/
theorem hasDerivAt_square (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x)

/-- Exact VJP of `Square`: `g * (2 * x) = 2 * x * g`. -/
theorem vjp_square (g x : ℝ) : g * (2 * x) = 2 * x * g := by ring

/-- Exact derivative of `Ln`: `d/dx (ln x) = 1/x` for `x > 0`. -/
theorem hasDerivAt_ln {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.log (1 / x) x := by
  simpa [one_div] using Real.hasDerivAt_log hx.ne'

/-- Exact VJP of `Ln`: `g * (1 / x) = g / x`. -/
theorem vjp_ln (g x : ℝ) : g * (1 / x) = g / x := by
  rw [mul_one_div]

/-- Exact derivative of `Recip`: `d/dx (1/x) = -(1/x)²` for `x ≠ 0`. -/
theorem hasDerivAt_recip {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t) (-((1 / x) ^ 2)) x := by
  have h : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  convert h using 1
  · ext t; simp [one_div]
  · field_simp [hx]

/-- Exact derivative of `Sqrt`: `d/dx (√x) = 1 / (2 √x)` for `x > 0`. -/
theorem hasDerivAt_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hr : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have heq : (fun t : ℝ => t ^ ((1 : ℝ) / 2)) = Real.sqrt := by
    funext t
    exact (Real.sqrt_eq_rpow t).symm
  rw [heq] at hr
  convert hr using 1
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hpow : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [hsq_pos.ne']

/-- Exact VJP of `Sqrt`: `g * (1 / (2 * √x)) = (0.5 * g) / √x`. -/
theorem vjp_sqrt (g s : ℝ) : g * (1 / (2 * s)) = ((1 / 2 : ℝ) * g) / s := by
  ring

/-- Logistic sigmoid `σ(x) = (1 + exp(-x))⁻¹`. -/
def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

theorem sigmoid_denom_pos (x : ℝ) : 0 < 1 + Real.exp (-x) := by
  linarith [Real.exp_pos (-x)]

/-- Exact derivative of `Sigmoid`: `d/dx σ(x) = σ(x) * (1 - σ(x))`. -/
theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hpos : 1 + Real.exp (-x) ≠ 0 := (sigmoid_denom_pos x).ne'
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa [mul_neg_one] using h2.const_add 1
  have h4 : HasDerivAt sigmoid (-(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2) x :=
    h3.inv hpos
  convert h4 using 1
  simp only [sigmoid]
  field_simp [hpos]
  ring

/-- Cancellation-free identity for the sigmoid derivative cached by `vmath::sigmoid`:
`σ(x) (1 - σ(x)) = exp(-|x|) / (1 + exp(-|x|))²` for all `x : ℝ`. -/
theorem sigmoid_deriv_stable_form (x : ℝ) :
    sigmoid x * (1 - sigmoid x) = Real.exp (-|x|) / (1 + Real.exp (-|x|)) ^ 2 := by
  have h1 : 1 + Real.exp (-x) ≠ 0 := (sigmoid_denom_pos x).ne'
  have h2 : 1 + Real.exp (-|x|) ≠ 0 := by linarith [Real.exp_pos (-|x|)]
  simp only [sigmoid]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    field_simp [h1]
    ring
  · rw [abs_of_neg hx, neg_neg]
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [h1, h2]
    nlinarith [hmul, Real.exp_pos x, Real.exp_pos (-x)]

/-! ## 3. Algebraic Identities for Single-Path `vmath::tanh` -/

/-- Odd symmetry: `tanh(-x) = -tanh(x)`. -/
theorem tanh_neg (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
    neg_div]

/-- Positive-argument exponential form: `tanh(x) = (1 - exp(-2x)) / (1 + exp(-2x))`. -/
theorem tanh_eq_exp_neg_two (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos_cosh : Real.exp x + Real.exp (-x) ≠ 0 := by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]
  have hpos_den : 1 + Real.exp (-2 * x) ≠ 0 := by
    linarith [Real.exp_pos (-2 * x)]
  have hsq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hsq]
  field_simp [hpos_cosh, hpos_den]
  have hmul : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
    calc Real.exp x * Real.exp (-x) ^ 2
        = (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
      _ = Real.exp (-x) := by rw [hinv, one_mul]
  linear_combination 2 * hmul

/-- Cancellation-free `expm1` form used by single-path `vmath::tanh`:
`tanh(x) = -(exp(-2x) - 1) / (2 + (exp(-2x) - 1))`. -/
theorem tanh_eq_expm1_form (x : ℝ) :
    Real.tanh x = -(Real.exp (-2 * x) - 1) / (2 + (Real.exp (-2 * x) - 1)) := by
  rw [tanh_eq_exp_neg_two]
  congr 1 <;> ring

/-- Strict unit bound: `|tanh(x)| < 1` for all `x : ℝ`. -/
theorem tanh_abs_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [tanh_eq_exp_neg_two]
  have he : 0 < Real.exp (-2 * x) := Real.exp_pos (-2 * x)
  have hden : 0 < 1 + Real.exp (-2 * x) := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- Exact derivative: `d/dx tanh(x) = 1 - tanh(x)²`. -/
theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun t : ℝ => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have heq : (fun t : ℝ => Real.sinh t / Real.cosh t) = Real.tanh := by
    funext t
    exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [heq] at hdiv
  convert hdiv using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]

end Cascade.Transforms.ProgramFastReverse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Centered Softplus Ordered Bijector (`OrderedSoftplus`)

Formalizes the mean-centered softplus bijection
`T : ℝ^(n+1) → {x : ℝ^(n+1) | StrictMono x}` used for `ordered[K]` parameters:

* `c_0 = 0`, `c_k = ∑_{j=1}^k softplus(u_j)` for `k ≥ 1`,
* `x_k = u_0 + c_k - (1 / (n+1)) ∑_m c_m`.

Compared to Stan's `OrderedExp` (`x_0 = u_0`, `x_k = x_{k-1} + exp(u_k)`):
1. Mean-centering makes `T` symmetric between lower and upper endpoints.
2. `softplus'(u) = sigmoid(u) ∈ (0, 1)` is globally 1-Lipschitz with second
   derivative `sigmoid(u) (1 - sigmoid(u)) ≤ 1/4`, eliminating the unbounded
   `exp(2 u_k)` Hessian explosion along pinned upper-order-statistic ridges.
3. `det(DT(u)) = ∏_{j=1}^n sigmoid(u_j) > 0` and
   `log |det(DT(u))| = -∑_{j=1}^n softplus(-u_j)`.
-/

namespace NumenomicsPPL

open scoped BigOperators
open Finset Matrix

/-- Softplus `log(1 + exp(u))`. -/
noncomputable def softplus (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp u)

/-- Logistic sigmoid `1 / (1 + exp(-u))`. -/
noncomputable def sigmoidSp (u : ℝ) : ℝ :=
  (1 + Real.exp (-u))⁻¹

/-- Inverse softplus `log(exp(d) - 1)` on `(0, ∞)`. -/
noncomputable def softplusInv (d : ℝ) : ℝ :=
  Real.log (Real.exp d - 1)

theorem softplus_pos (u : ℝ) : 0 < softplus u := by
  unfold softplus
  apply Real.log_pos
  linarith [Real.exp_pos u]

theorem sigmoidSp_pos (u : ℝ) : 0 < sigmoidSp u := by
  unfold sigmoidSp
  exact inv_pos.mpr (by linarith [Real.exp_pos (-u)])

theorem sigmoidSp_lt_one (u : ℝ) : sigmoidSp u < 1 := by
  unfold sigmoidSp
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-u)]

/-- Derivative of `sigmoidSp` is `sigmoidSp u * (1 - sigmoidSp u)`. -/
theorem hasDerivAt_sigmoidSp (u : ℝ) :
    HasDerivAt sigmoidSp (sigmoidSp u * (1 - sigmoidSp u)) u := by
  have hpos : 0 < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [Function.comp_def] using h
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u :=
    hexp.const_add 1
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (-(-Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2) u := hden.inv hpos.ne'
  have hfun : (fun x : ℝ => (1 + Real.exp (-x))⁻¹) = sigmoidSp := rfl
  rw [hfun] at hinv
  convert hinv using 1
  unfold sigmoidSp
  field_simp [hpos.ne']
  ring

/-- Global curvature bound: `softplus''(u) = sigmoid(u) (1 - sigmoid(u)) ≤ 1 / 4`. -/
theorem sigmoidSp_mul_one_sub_le_quarter (u : ℝ) :
    sigmoidSp u * (1 - sigmoidSp u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sigmoidSp u - 1 / 2)]

/-- Overflow-free log-Jacobian identity `log(sigmoid(u)) = -softplus(-u)`. -/
theorem log_sigmoidSp_eq_neg_softplus_neg (u : ℝ) :
    Real.log (sigmoidSp u) = -softplus (-u) := by
  unfold sigmoidSp softplus
  rw [Real.log_inv]

/-- Derivative of `softplus` is `sigmoidSp`. -/
theorem hasDerivAt_softplus (u : ℝ) : HasDerivAt softplus (sigmoidSp u) u := by
  have hpos : (1 : ℝ) + Real.exp u ≠ 0 := by linarith [Real.exp_pos u]
  have h1 : HasDerivAt (fun t => (1 : ℝ) + Real.exp t) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add (1 : ℝ)
  have h2 : HasDerivAt softplus (Real.exp u / (1 + Real.exp u)) u := h1.log hpos
  have heq : Real.exp u / (1 + Real.exp u) = sigmoidSp u := by
    unfold sigmoidSp
    rw [Real.exp_neg]
    have hexp : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
    field_simp [hexp]
    ring
  rw [← heq]
  exact h2

theorem deriv_softplus_eq_sigmoidSp : deriv softplus = sigmoidSp := by
  funext u
  exact (hasDerivAt_softplus u).deriv

/-- Exact second derivative of `softplus`: `(deriv softplus)'(u) = sigmoidSp u * (1 - sigmoidSp u)`. -/
theorem hasDerivAt_deriv_softplus (u : ℝ) :
    HasDerivAt (deriv softplus) (sigmoidSp u * (1 - sigmoidSp u)) u := by
  rw [deriv_softplus_eq_sigmoidSp]
  exact hasDerivAt_sigmoidSp u

theorem softplus_softplusInv {d : ℝ} (hd : 0 < d) : softplus (softplusInv d) = d := by
  unfold softplus softplusInv
  have hpos : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)
  rw [Real.exp_log hpos]
  simp [Real.log_exp]

theorem softplusInv_softplus (u : ℝ) : softplusInv (softplus u) = u := by
  unfold softplus softplusInv
  have hpos : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
  rw [Real.exp_log hpos]
  simp [Real.log_exp]

/-- Cumulative softplus gaps `c_k = ∑_{1 ≤ j ≤ k} softplus(u_j)`. -/
noncomputable def cumSoftplus (n : ℕ) (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ k.val), softplus (u j)

/-- Mean-centered softplus ordered bijector `T : ℝ^(n+1) → ℝ^(n+1)`. -/
noncomputable def orderedSoftplus (n : ℕ) (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  u 0 + cumSoftplus n u k - (∑ m : Fin (n + 1), cumSoftplus n u m) / (n + 1 : ℝ)

/-- Inverse of `orderedSoftplus` on strictly increasing vectors. -/
noncomputable def orderedSoftplusInv (n : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if h : j.val = 0 then
    (∑ m : Fin (n + 1), x m) / (n + 1 : ℝ)
  else
    softplusInv (x j - x ⟨j.val - 1, by omega⟩)

theorem cumSoftplus_zero (n : ℕ) (u : Fin (n + 1) → ℝ) :
    cumSoftplus n u 0 = 0 := by
  unfold cumSoftplus
  have hempty : univ.filter (fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ (0 : Fin (n + 1)).val) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    simp only [Fin.val_zero, not_and, not_le]
    intro h
    omega
  rw [hempty, sum_empty]

theorem cumSoftplus_step (n : ℕ) (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : 0 < j.val) :
    cumSoftplus n u j - cumSoftplus n u ⟨j.val - 1, by omega⟩ = softplus (u j) := by
  unfold cumSoftplus
  set S_prev := univ.filter (fun r : Fin (n + 1) => 0 < r.val ∧ r.val ≤ j.val - 1)
  set S_curr := univ.filter (fun r : Fin (n + 1) => 0 < r.val ∧ r.val ≤ j.val)
  have hmem : j ∉ S_prev := by
    simp only [S_prev, mem_filter, mem_univ, true_and]
    omega
  have hinsert : S_curr = insert j S_prev := by
    ext r
    simp only [S_curr, S_prev, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hinsert, sum_insert hmem]
  ring

theorem orderedSoftplus_step (n : ℕ) (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : 0 < j.val) :
    orderedSoftplus n u j - orderedSoftplus n u ⟨j.val - 1, by omega⟩ = softplus (u j) := by
  unfold orderedSoftplus
  have := cumSoftplus_step n u j hj
  linarith

/-- `orderedSoftplus n u` is strictly increasing for every unconstrained `u ∈ ℝ^(n+1)`. -/
theorem orderedSoftplus_strictMono (n : ℕ) (u : Fin (n + 1) → ℝ) :
    StrictMono (orderedSoftplus n u) := by
  have hsucc : ∀ (k : ℕ) (hk : k + 1 < n + 1),
      orderedSoftplus n u ⟨k, by omega⟩ < orderedSoftplus n u ⟨k + 1, hk⟩ := by
    intro k hk
    have hstep := orderedSoftplus_step n u ⟨k + 1, hk⟩ (by simp)
    have hpos := softplus_pos (u ⟨k + 1, hk⟩)
    simp only [Nat.add_sub_cancel] at hstep
    linarith
  have hdiff : ∀ (d : ℕ) (a b : Fin (n + 1)), b.val = a.val + d + 1 →
      orderedSoftplus n u a < orderedSoftplus n u b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb]
      exact hsucc a.val (by omega)
    | succ d ih =>
      intro a b hab
      have hmid_lt : a.val + 1 < n + 1 := by omega
      have h1 : orderedSoftplus n u a < orderedSoftplus n u ⟨a.val + 1, hmid_lt⟩ :=
        hsucc a.val hmid_lt
      have h2 : orderedSoftplus n u ⟨a.val + 1, hmid_lt⟩ < orderedSoftplus n u b :=
        ih ⟨a.val + 1, hmid_lt⟩ b (by simp; omega)
      exact lt_trans h1 h2
  intro a b hab
  have hlt : a.val < b.val := hab
  exact hdiff (b.val - a.val - 1) a b (by omega)

/-- The arithmetic mean of `orderedSoftplus n u` is identically `u 0`. -/
theorem orderedSoftplus_mean (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), orderedSoftplus n u k) / (n + 1 : ℝ) = u 0 := by
  unfold orderedSoftplus
  have hcard : ((univ : Finset (Fin (n + 1))).card : ℝ) = (n + 1 : ℝ) := by simp
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hpos]
  ring

theorem orderedSoftplus_left_inv (n : ℕ) (u : Fin (n + 1) → ℝ) :
    orderedSoftplusInv n (orderedSoftplus n u) = u := by
  funext j
  unfold orderedSoftplusInv
  split_ifs with hj
  · have hj0 : j = 0 := Fin.ext hj
    rw [hj0, orderedSoftplus_mean]
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
    rw [orderedSoftplus_step n u j hpos, softplusInv_softplus]

theorem orderedSoftplus_right_inv (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    orderedSoftplus n (orderedSoftplusInv n x) = x := by
  have hcum : ∀ k : Fin (n + 1),
      cumSoftplus n (orderedSoftplusInv n x) k = x k - x 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [cumSoftplus_zero, sub_self]
    | succ k ih =>
      have hpos : 0 < k.succ.val := Nat.succ_pos k.val
      have hstep := cumSoftplus_step n (orderedSoftplusInv n x) k.succ hpos
      have hprev : (⟨k.succ.val - 1, by omega⟩ : Fin (n + 1)) = k.castSucc :=
        Fin.ext (by simp)
      rw [hprev, ih] at hstep
      have hinv : orderedSoftplusInv n x k.succ = softplusInv (x k.succ - x k.castSucc) := by
        unfold orderedSoftplusInv
        have hne : k.succ.val ≠ 0 := Nat.succ_ne_zero k.val
        rw [dite_eq_right hne, hprev]
      have hdiff_pos : 0 < x k.succ - x k.castSucc :=
        sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := k)))
      rw [hinv, softplus_softplusInv hdiff_pos] at hstep
      linarith
  funext k
  unfold orderedSoftplus
  have h0 : orderedSoftplusInv n x 0 = (∑ m : Fin (n + 1), x m) / (n + 1 : ℝ) := by
    unfold orderedSoftplusInv
    simp
  rw [h0, hcum k]
  have hsum : ∑ m : Fin (n + 1), cumSoftplus n (orderedSoftplusInv n x) m =
      (∑ m : Fin (n + 1), x m) - (n + 1 : ℝ) * x 0 := by
    simp only [hcum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hsum]
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-! ## Exact Jacobian determinant of `orderedSoftplus` -/

/-- The constant linear mixing matrix `C` mapping `(u_0, Δ_1, …, Δ_n)` to `orderedSoftplus`:
column `0` is all ones, and column `j ≥ 1` is `1_{i ≥ j} - (n + 1 - j) / (n + 1)`. -/
noncomputable def orderedCenterMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if j.val = 0 then 1
    else (if j.val ≤ i.val then (1 : ℝ) else 0) - ((n + 1 - j.val : ℕ) : ℝ) / (n + 1 : ℝ)

/-- Unit lower-triangular first-difference matrix `E`: row `0` is `e_0^T`, row `i ≥ 1` is
`e_i^T - e_{i-1}^T`. -/
def firstDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k =>
    if i.val = 0 then (if k.val = 0 then 1 else 0)
    else if k.val = i.val then 1
    else if k.val + 1 = i.val then -1
    else 0

theorem firstDiffMatrix_det (n : ℕ) : (firstDiffMatrix n).det = 1 := by
  have hlt : (firstDiffMatrix n).BlockTriangular OrderDual.toDual := by
    intro i k hik
    have hlt_val : i.val < k.val := hik
    unfold firstDiffMatrix
    simp only [Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  rw [Matrix.det_of_isLowerTriangular (firstDiffMatrix n) hlt]
  apply Finset.prod_eq_one
  intro i _
  unfold firstDiffMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

theorem firstDiff_mul_orderedCenter_det (n : ℕ) :
    (firstDiffMatrix n * orderedCenterMatrix n).det = 1 := by
  have hut : (firstDiffMatrix n * orderedCenterMatrix n).BlockTriangular id := by
    intro i j hij
    have hgt : j.val < i.val := hij
    have hi0 : i.val ≠ 0 := by omega
    rw [Matrix.mul_apply]
    have hrow : ∀ k : Fin (n + 1), firstDiffMatrix n i k * orderedCenterMatrix n k j =
        if k.val = i.val then orderedCenterMatrix n k j
        else if k.val + 1 = i.val then -orderedCenterMatrix n k j
        else 0 := by
      intro k
      unfold firstDiffMatrix
      simp only [Matrix.of_apply, hi0, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hrow]
    set ip : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hne : i ≠ ip := by
      intro h
      have := congrArg Fin.val h
      simp [ip] at this
      omega
    have hsum : ∑ k : Fin (n + 1),
        (if k.val = i.val then orderedCenterMatrix n k j
         else if k.val + 1 = i.val then -orderedCenterMatrix n k j
         else 0) = orderedCenterMatrix n i j - orderedCenterMatrix n ip j := by
      rw [← Finset.sum_subset (Finset.subset_univ {i, ip})]
      · rw [Finset.sum_pair hne]
        have hip_ne : ip.val ≠ i.val := by simp [ip]; omega
        have hip_eq : ip.val + 1 = i.val := by simp [ip]; omega
        simp [hip_ne, hip_eq, sub_eq_add_neg]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, ip] at hk
        split_ifs <;> first | rfl | omega
    rw [hsum]
    unfold orderedCenterMatrix
    simp only [Matrix.of_apply, ip]
    split_ifs <;> first | omega | ring
  rw [Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_eq_one
  intro i _
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [firstDiffMatrix, orderedCenterMatrix]
    · intro k _ hk
      simp [firstDiffMatrix, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · set ip : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hne : i ≠ ip := by
      intro h
      have := congrArg Fin.val h
      simp [ip] at this
      omega
    have hrow : ∀ k : Fin (n + 1), firstDiffMatrix n i k * orderedCenterMatrix n k i =
        if k.val = i.val then orderedCenterMatrix n k i
        else if k.val + 1 = i.val then -orderedCenterMatrix n k i
        else 0 := by
      intro k
      unfold firstDiffMatrix
      simp only [Matrix.of_apply, hi0, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hrow]
    rw [← Finset.sum_subset (Finset.subset_univ {i, ip})]
    · rw [Finset.sum_pair hne]
      have hip_ne : ip.val ≠ i.val := by simp [ip]; omega
      have hip_eq : ip.val + 1 = i.val := by simp [ip]; omega
      simp only [↓reduceIte, hip_ne, hip_eq]
      unfold orderedCenterMatrix
      simp only [Matrix.of_apply, hi0, ↓reduceIte, le_refl, ip]
      have hnotle : ¬ i.val ≤ i.val - 1 := by omega
      simp [hnotle]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, ip] at hk
      split_ifs <;> first | rfl | omega

/-- The centering-cumsum linear matrix `orderedCenterMatrix n` is unimodular (`det = 1`). -/
theorem orderedCenterMatrix_det (n : ℕ) : (orderedCenterMatrix n).det = 1 := by
  have h := firstDiff_mul_orderedCenter_det n
  rw [Matrix.det_mul, firstDiffMatrix_det, one_mul] at h
  exact h

/-- Jacobian matrix of `orderedSoftplus n` at `u`:
`J(u) = orderedCenterMatrix n * diag(1, sigmoid(u_1), …, sigmoid(u_n))`. -/
noncomputable def orderedSoftplusJac (n : ℕ) (u : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  orderedCenterMatrix n *
    Matrix.diagonal (fun j : Fin (n + 1) => if j.val = 0 then (1 : ℝ) else sigmoidSp (u j))

theorem orderedSoftplusJac_det (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (orderedSoftplusJac n u).det =
      ∏ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val), sigmoidSp (u j) := by
  unfold orderedSoftplusJac
  rw [Matrix.det_mul, orderedCenterMatrix_det, one_mul, Matrix.det_diagonal]
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j : Fin (n + 1) => 0 < j.val)]
  have h0 : ∏ j ∈ univ.filter (fun j : Fin (n + 1) => ¬ 0 < j.val),
      (if j.val = 0 then (1 : ℝ) else sigmoidSp (u j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have : j.val = 0 := by omega
    simp [this]
  rw [h0, mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj
  have : j.val ≠ 0 := by omega
  simp [this]

/-- Exact log-absolute-determinant of `orderedSoftplus`:
`log |det J(u)| = -∑_{j=1}^n softplus(-u_j)`. -/
theorem orderedSoftplusJac_log_abs_det (n : ℕ) (u : Fin (n + 1) → ℝ) :
    Real.log |(orderedSoftplusJac n u).det| =
      -(∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val), softplus (-u j)) := by
  rw [orderedSoftplusJac_det]
  have hpos : 0 < ∏ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val), sigmoidSp (u j) :=
    Finset.prod_pos fun j _ => sigmoidSp_pos (u j)
  rw [abs_of_pos hpos, Real.log_prod (fun j _ => ne_of_gt (sigmoidSp_pos (u j)))]
  simp_rw [log_sigmoidSp_eq_neg_softplus_neg, Finset.sum_neg_distrib]

/-! ## Fréchet Derivative Link: `DT(u) = orderedSoftplusJac n u` -/

/-- Componentwise gap map `(u_0, softplus(u_1), …, softplus(u_n))`. -/
noncomputable def orderedSoftplusGap (n : ℕ) (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if j.val = 0 then u 0 else softplus (u j)

private lemma card_fin_ge (n : ℕ) (j : Fin (n + 1)) :
    (univ.filter (fun m : Fin (n + 1) => j.val ≤ m.val)).card = n + 1 - j.val := by
  have hbi :
      (univ.filter (fun m : Fin (n + 1) => j.val ≤ m.val)).image Fin.val =
        Finset.Ico j.val (n + 1) := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨m, hjm, rfl⟩
      exact ⟨hjm, m.isLt⟩
    · rintro ⟨hjk, hkn⟩
      exact ⟨⟨k, hkn⟩, hjk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Nat.card_Ico]

/-- Sum of cumulative softplus gaps equals the tail-weighted sum of `softplus(u_j)`. -/
theorem sum_cumSoftplus (n : ℕ) (u : Fin (n + 1) → ℝ) :
    ∑ m : Fin (n + 1), cumSoftplus n u m =
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val),
        ((n + 1 - j.val : ℕ) : ℝ) * softplus (u j) := by
  unfold cumSoftplus
  have hite : ∀ m : Fin (n + 1),
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ m.val), softplus (u j) =
        ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val),
          if j.val ≤ m.val then softplus (u j) else 0 := by
    intro m
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : 0 < j.val <;> by_cases hle : j.val ≤ m.val <;> simp [h0, hle]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_ge]

/-- Exact linear factorization `orderedSoftplus n u = orderedCenterMatrix n *ᵥ orderedSoftplusGap n u`. -/
theorem orderedSoftplus_eq_mulVec (n : ℕ) (u : Fin (n + 1) → ℝ) :
    orderedSoftplus n u = orderedCenterMatrix n *ᵥ orderedSoftplusGap n u := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin (n + 1) => j.val = 0)]
  have h0 :
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val = 0),
        orderedCenterMatrix n i j * orderedSoftplusGap n u j = u 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [orderedCenterMatrix, orderedSoftplusGap]
    · intro j hj hne
      simp only [mem_filter, mem_univ, true_and] at hj
      exact absurd (Fin.ext hj) hne
    · intro h
      exact absurd (by simp) h
  have hpos_filter :
      univ.filter (fun j : Fin (n + 1) => ¬ j.val = 0) =
        univ.filter (fun j : Fin (n + 1) => 0 < j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [h0, hpos_filter]
  have hterm :
      ∀ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val),
        orderedCenterMatrix n i j * orderedSoftplusGap n u j =
          (if j.val ≤ i.val then softplus (u j) else 0) -
            (((n + 1 - j.val : ℕ) : ℝ) * softplus (u j)) / (n + 1 : ℝ) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have hjne : j.val ≠ 0 := by omega
    unfold orderedCenterMatrix orderedSoftplusGap
    simp only [Matrix.of_apply, hjne, ↓reduceIte]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hcum_eq :
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val),
        (if j.val ≤ i.val then softplus (u j) else 0) = cumSoftplus n u i := by
    unfold cumSoftplus
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : 0 < j.val <;> by_cases h2 : j.val ≤ i.val <;> simp [h1, h2]
  rw [hcum_eq, ← sum_cumSoftplus n u]
  unfold orderedSoftplus
  ring

/-- Continuous linear map representing the Fréchet derivative `DT(u)` of `orderedSoftplus n` at `u`. -/
noncomputable def orderedSoftplusFDeriv (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin (n + 1),
      (orderedCenterMatrix n i j *
        (if j.val = 0 then (1 : ℝ) else sigmoidSp (u j))) •
        ContinuousLinearMap.proj (R := ℝ) j

/-- `orderedSoftplus n` has Fréchet derivative `orderedSoftplusFDeriv n u` at every `u`. -/
theorem orderedSoftplus_hasFDerivAt (n : ℕ) (u : Fin (n + 1) → ℝ) :
    HasFDerivAt (orderedSoftplus n) (orderedSoftplusFDeriv n u) u := by
  have hgap : ∀ j : Fin (n + 1),
      HasFDerivAt (fun x : Fin (n + 1) → ℝ => orderedSoftplusGap n x j)
        ((if j.val = 0 then (1 : ℝ) else sigmoidSp (u j)) •
          ContinuousLinearMap.proj (R := ℝ) j) u := by
    intro j
    unfold orderedSoftplusGap
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      simp only [hj, ↓reduceIte, one_smul]
      rw [hj0]
      exact hasFDerivAt_apply (0 : Fin (n + 1)) u
    · simp only [hj, ↓reduceIte]
      have hproj : HasFDerivAt (fun x : Fin (n + 1) → ℝ => x j)
          (ContinuousLinearMap.proj (R := ℝ) j) u :=
        hasFDerivAt_apply j u
      exact HasDerivAt.comp_hasFDerivAt (h₂ := softplus) u (hasDerivAt_softplus (u j)) hproj
  have hfun : orderedSoftplus n = fun x => orderedCenterMatrix n *ᵥ orderedSoftplusGap n x := by
    funext x
    exact orderedSoftplus_eq_mulVec n x
  rw [hfun]
  refine hasFDerivAt_pi.mpr fun i => ?_
  change HasFDerivAt
    (fun x : Fin (n + 1) → ℝ => ∑ j : Fin (n + 1), orderedCenterMatrix n i j * orderedSoftplusGap n x j)
    (∑ j : Fin (n + 1),
      (orderedCenterMatrix n i j * (if j.val = 0 then (1 : ℝ) else sigmoidSp (u j))) •
        ContinuousLinearMap.proj (R := ℝ) j) u
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hcm := (hgap j).const_mul (orderedCenterMatrix n i j)
  simpa [mul_smul] using hcm

/-- The Fréchet derivative `orderedSoftplusFDeriv n u` acts as matrix-vector multiplication by
`orderedSoftplusJac n u`. -/
theorem orderedSoftplusFDeriv_eq_mulVec (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    orderedSoftplusFDeriv n u v = orderedSoftplusJac n u *ᵥ v := by
  funext i
  simp [orderedSoftplusFDeriv, orderedSoftplusJac, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_assoc]

/-- The matrix representation of the Fréchet derivative `DT(u)` in the standard basis equals
`orderedSoftplusJac n u`. -/
theorem orderedSoftplusFDeriv_matrix_eq_jac (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (Matrix.of fun i j =>
      orderedSoftplusFDeriv n u (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) i) =
      orderedSoftplusJac n u := by
  ext i j
  rw [Matrix.of_apply, orderedSoftplusFDeriv_eq_mulVec]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Certified Jacobian determinant directly on the Fréchet derivative matrix of `orderedSoftplus n`. -/
theorem orderedSoftplus_fderiv_det (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (Matrix.of fun i j =>
      orderedSoftplusFDeriv n u (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) i).det =
      ∏ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val), sigmoidSp (u j) := by
  rw [orderedSoftplusFDeriv_matrix_eq_jac, orderedSoftplusJac_det]

/-- Certified log-absolute-determinant directly on the Fréchet derivative matrix of `orderedSoftplus n`. -/
theorem orderedSoftplus_fderiv_log_abs_det (n : ℕ) (u : Fin (n + 1) → ℝ) :
    Real.log |(Matrix.of fun i j =>
      orderedSoftplusFDeriv n u (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) i).det| =
      -(∑ j ∈ univ.filter (fun j : Fin (n + 1) => 0 < j.val), softplus (-u j)) := by
  rw [orderedSoftplusFDeriv_matrix_eq_jac, orderedSoftplusJac_log_abs_det]

end NumenomicsPPL

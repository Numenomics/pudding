import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import NumenomicsPPL.BijectorStability

/-!
# Dependent Triangular Bijector Change of Variables

Formalizes Item 3 of `Numenomics/pudding#132`:

* `lower_triangular_det_eq_prod` — the determinant of any lower-triangular `n × n` matrix
  (`∀ i j, i < j → J i j = 0`) equals the product of its diagonal entries `∏ i, J i i`.
* `lower_triangular_log_abs_det` — when all diagonal entries are strictly positive,
  `Real.log |J.det| = ∑ i, Real.log (J i i)`.
* `dependent_interval_log_jac_sum` — general `n`-step dependent-interval log-Jacobian under
  topological ordering (`lo_i(x_{<i}) < hi_i(x_{<i})`) in tail-stable `log1pExp` form.
* `garch11Forward`, `garch11Jac` — exact GARCH(1,1) dependent interval bijector
  `α = sigmoid u₀ ∈ (0, 1)`, `β = (1 - α) * sigmoid u₁ ∈ (0, 1 - α)` and its lower-triangular
  Jacobian matrix.
* `garch11_hasFDerivAt` — exact Fréchet derivative proof matching `garch11Jac`.
* `garch11_det_eq`, `garch11_det_pos` — `det J = a (1 - a)^2 s (1 - s) > 0`.
* `garch11_log_abs_det` — exact identity `log |det J| = log a + 2 log(1 - a) + log s + log(1 - s)`.
* `garch11_log_abs_det_stable` — tail-stable `log1pExp` form matching Pass 6 runtime.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace NumenomicsPPL

/-! ## General Lower-Triangular Jacobian Determinant -/

/-- The determinant of a lower-triangular matrix (`∀ i j, i < j → J i j = 0`) is the product of
its diagonal entries. -/
theorem lower_triangular_det_eq_prod {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hlow : ∀ i j : Fin n, i < j → J i j = 0) :
    J.det = ∏ i : Fin n, J i i := by
  have hup : Jᵀ.BlockTriangular id := by
    intro i j hij
    exact hlow j i hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  rfl

/-- For a lower-triangular Jacobian matrix with strictly positive diagonal entries,
`log |det J| = ∑ i, log (J i i)`. -/
theorem lower_triangular_log_abs_det {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hlow : ∀ i j : Fin n, i < j → J i j = 0)
    (hpos : ∀ i : Fin n, 0 < J i i) :
    Real.log |J.det| = ∑ i : Fin n, Real.log (J i i) := by
  rw [lower_triangular_det_eq_prod J hlow]
  have hprod_pos : 0 < ∏ i : Fin n, J i i :=
    Finset.prod_pos fun i _ => hpos i
  rw [abs_of_pos hprod_pos, Real.log_prod fun i _ => (hpos i).ne']

/-- General `n`-step dependent-interval change of variables under topological ordering:
if each coordinate `i` maps `u_i ↦ lo_i + (hi_i - lo_i) * sigmoid(u_i)` where `lo_i < hi_i` depend
only on strictly earlier coordinates `j < i`, then the Jacobian is lower-triangular with diagonal
`(hi_i - lo_i) * sigmoid(u_i) * (1 - sigmoid(u_i))` and log-Jacobian
`∑ i, (log(hi_i - lo_i) - log1pExp(-u_i) - log1pExp(u_i))`. -/
theorem dependent_interval_log_jac_sum {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ)
    (lo hi u : Fin n → ℝ)
    (hlow : ∀ i j : Fin n, i < j → J i j = 0)
    (hbounds : ∀ i : Fin n, lo i < hi i)
    (hdiag : ∀ i : Fin n, J i i = (hi i - lo i) * sigmoid (u i) * (1 - sigmoid (u i))) :
    Real.log |J.det| =
      ∑ i : Fin n, (Real.log (hi i - lo i) - log1pExp (-u i) - log1pExp (u i)) := by
  have hpos : ∀ i : Fin n, 0 < J i i := fun i => by
    rw [hdiag i]
    have h1 : 0 < hi i - lo i := sub_pos.mpr (hbounds i)
    have h2 : 0 < sigmoid (u i) := sigmoid_pos (u i)
    have h3 : 0 < 1 - sigmoid (u i) := one_sub_sigmoid (u i) ▸ sigmoid_pos (-u i)
    positivity
  rw [lower_triangular_log_abs_det J hlow hpos]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdiag i]
  exact interval_log_jac (hbounds i) (u i)

/-! ## Derivative of `sigmoid` -/

theorem hasDerivAt_sigmoid (u : ℝ) :
    HasDerivAt sigmoid (sigmoid u * (1 - sigmoid u)) u := by
  have hpos : 0 < 1 + Real.exp (-u) := by positivity
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [Function.comp_def] using h
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u :=
    hexp.const_add 1
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (-(-Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2) u := hden.inv hpos.ne'
  have hfun : (fun x : ℝ => (1 + Real.exp (-x))⁻¹) = sigmoid := by
    funext x
    simp [sigmoid]
  rw [hfun] at hinv
  convert hinv using 1
  unfold sigmoid
  field_simp [hpos.ne']
  ring

/-! ## Exact GARCH(1,1) Dependent Interval Bijector (`β ∈ (0, 1 - α)`) -/

/-- Forward dependent triangular bijector for GARCH(1,1) stationarity bounds
`α ∈ (0, 1)` and `β ∈ (0, 1 - α)`. -/
def garch11Forward (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![sigmoid (u 0), (1 - sigmoid (u 0)) * sigmoid (u 1)]

/-- Lower-triangular `2 × 2` Jacobian matrix of `garch11Forward` at `u`. -/
def garch11Jac (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := sigmoid (u 0)
  let s := sigmoid (u 1)
  !![a * (1 - a), 0;
     -(a * (1 - a) * s), (1 - a) * s * (1 - s)]

/-- `garch11Forward` lands strictly inside the GARCH(1,1) stationarity simplex
`0 < α`, `0 < β`, `α + β < 1`. -/
theorem garch11_in_support (u : Fin 2 → ℝ) :
    0 < garch11Forward u 0 ∧
      0 < garch11Forward u 1 ∧
      garch11Forward u 0 + garch11Forward u 1 < 1 := by
  have ha0 : 0 < sigmoid (u 0) := sigmoid_pos (u 0)
  have ha1 : 0 < 1 - sigmoid (u 0) := one_sub_sigmoid (u 0) ▸ sigmoid_pos (-u 0)
  have hs0 : 0 < sigmoid (u 1) := sigmoid_pos (u 1)
  have hs1 : 0 < 1 - sigmoid (u 1) := one_sub_sigmoid (u 1) ▸ sigmoid_pos (-u 1)
  refine ⟨ha0, mul_pos ha1 hs0, ?_⟩
  simp only [garch11Forward, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- Exact Fréchet derivative of `garch11Forward` equals the linear map of `garch11Jac u`. -/
theorem garch11_hasFDerivAt (u : Fin 2 → ℝ) :
    HasFDerivAt garch11Forward (Matrix.toLin' (garch11Jac u)).toContinuousLinearMap u := by
  have hproj0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) u :=
    hasFDerivAt_apply (0 : Fin 2) u
  have hproj1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) u :=
    hasFDerivAt_apply (1 : Fin 2) u
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (sigmoid (u 0) * (1 - sigmoid (u 0))) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let L1s : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (sigmoid (u 1) * (1 - sigmoid (u 1))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hs0 : HasFDerivAt (fun x : Fin 2 → ℝ => sigmoid (x 0)) L0 u :=
    HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) u (hasDerivAt_sigmoid (u 0)) hproj0
  have hs1 : HasFDerivAt (fun x : Fin 2 → ℝ => sigmoid (x 1)) L1s u :=
    HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) u (hasDerivAt_sigmoid (u 1)) hproj1
  have h1ma : HasFDerivAt (fun x : Fin 2 → ℝ => 1 - sigmoid (x 0)) (-L0) u :=
    hs0.const_sub 1
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 - sigmoid (u 0)) • L1s + sigmoid (u 1) • (-L0)
  have hprod : HasFDerivAt (fun x : Fin 2 → ℝ => (1 - sigmoid (x 0)) * sigmoid (x 1)) L1 u :=
    h1ma.mul hs1
  have hpi : HasFDerivAt garch11Forward (ContinuousLinearMap.pi ![L0, L1]) u := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hs0
    · exact hprod
  convert hpi using 1
  ext v i
  fin_cases i
  · simp [L0, garch11Jac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [L1, L1s, L0, garch11Jac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- `garch11Jac u` is strictly lower-triangular. -/
theorem garch11Jac_lower (u : Fin 2 → ℝ) :
    ∀ i j : Fin 2, i < j → garch11Jac u i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [garch11Jac]

/-- Exact Jacobian determinant for GARCH(1,1): `det J = a (1 - a)^2 s (1 - s)`. -/
theorem garch11_det_eq (u : Fin 2 → ℝ) :
    (garch11Jac u).det =
      sigmoid (u 0) * (1 - sigmoid (u 0)) ^ 2 * sigmoid (u 1) * (1 - sigmoid (u 1)) := by
  rw [lower_triangular_det_eq_prod _ (garch11Jac_lower u), Fin.prod_univ_two]
  simp only [garch11Jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem garch11_det_pos (u : Fin 2 → ℝ) : 0 < (garch11Jac u).det := by
  rw [garch11_det_eq]
  have ha0 : 0 < sigmoid (u 0) := sigmoid_pos (u 0)
  have ha1 : 0 < 1 - sigmoid (u 0) := one_sub_sigmoid (u 0) ▸ sigmoid_pos (-u 0)
  have hs0 : 0 < sigmoid (u 1) := sigmoid_pos (u 1)
  have hs1 : 0 < 1 - sigmoid (u 1) := one_sub_sigmoid (u 1) ▸ sigmoid_pos (-u 1)
  positivity

/-- Exact GARCH(1,1) log-Jacobian identity from `Numenomics/pudding#132`:
`log |det J| = log a + 2 log(1 - a) + log s + log(1 - s)`. -/
theorem garch11_log_abs_det (u : Fin 2 → ℝ) :
    let a := sigmoid (u 0)
    let s := sigmoid (u 1)
    Real.log |(garch11Jac u).det| =
      Real.log a + 2 * Real.log (1 - a) + Real.log s + Real.log (1 - s) := by
  intro a s
  have ha0 : 0 < a := sigmoid_pos (u 0)
  have ha1 : 0 < 1 - a := one_sub_sigmoid (u 0) ▸ sigmoid_pos (-u 0)
  have hs0 : 0 < s := sigmoid_pos (u 1)
  have hs1 : 0 < 1 - s := one_sub_sigmoid (u 1) ▸ sigmoid_pos (-u 1)
  rw [abs_of_pos (garch11_det_pos u), garch11_det_eq]
  change Real.log (a * (1 - a) ^ 2 * s * (1 - s)) = _
  rw [Real.log_mul (by positivity) hs1.ne',
    Real.log_mul (by positivity) hs0.ne',
    Real.log_mul ha0.ne' (by positivity),
    Real.log_pow]
  push_cast
  ring

/-- Tail-stable `log1pExp` form of the GARCH(1,1) log-Jacobian matching Pass 6 runtime. -/
theorem garch11_log_abs_det_stable (u : Fin 2 → ℝ) :
    Real.log |(garch11Jac u).det| =
      -log1pExp (-u 0) - 2 * log1pExp (u 0) - log1pExp (-u 1) - log1pExp (u 1) := by
  rw [garch11_log_abs_det u, fp_log_sigmoid, fp_log_one_sub_sigmoid, fp_log_sigmoid,
    fp_log_one_sub_sigmoid]
  ring

end NumenomicsPPL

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

* `lower_triangular_det_eq_prod` & `lower_triangular_log_abs_det` — determinant and log-Jacobian
  of any lower-triangular `n × n` matrix.
* **First-principles DAG topological derivation** (deriving — not assuming — triangularity and
  diagonal entries from DAG ordering):
  * `DependsOnlyOnEarlier` — bound function `g : (Fin n → ℝ) → ℝ` depends only on strictly earlier
    coordinates `k < i`.
  * `hasFDerivAt_single_zero_of_depends_earlier` — proves partial derivative along `e_j` vanishes
    for all `j ≥ i`.
  * `dependentIntervalMap` & `dependentIntervalMap_hasFDerivAt` — exact Fréchet derivative of a
    general `n`-step DAG dependent-interval bijector `x_i = lo_i(u_{<i}) + (hi_i(u_{<i}) - lo_i(u_{<i})) * sigmoid(u_i)`.
  * `dependentIntervalMap_jacobian_lower` & `dependentIntervalMap_jacobian_diag` — **derives**
    lower-triangularity and exact diagonal `(hi_i - lo_i) * sigmoid(u_i) * (1 - sigmoid(u_i))`
    solely from DAG topological ordering.
  * `dependentIntervalMap_log_abs_det` — derives the tail-stable `log1pExp` log-Jacobian sum
    for any topologically ordered dependent-interval DAG.
* **Concrete GARCH(1,1) instantiation:** `garch11Forward`, `garch11Jac`, `garch11_in_support`,
  `garch11_hasFDerivAt`, `garch11_det_eq`, `garch11_log_abs_det`, `garch11_log_abs_det_stable`.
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

/-- General `n`-step dependent-interval change of variables given a lower-triangular Jacobian. -/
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

/-! ## First-Principles Derivation of Triangularity & Diagonal from DAG Topological Ordering -/

/-- DAG topological ordering constraint on coordinate `i`: `g` depends only on strictly earlier
coordinates `k < i`. -/
def DependsOnlyOnEarlier {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ u v : Fin n → ℝ, (∀ k : Fin n, k < i → u k = v k) → g u = g v

/-- Core DAG lemma: if `g` depends only on strictly earlier coordinates `k < i` and has Fréchet
derivative `L` at `u`, then its partial derivative along every basis vector `e_j` with `i ≤ j`
vanishes (`L (Pi.single j 1) = 0`). -/
theorem hasFDerivAt_single_zero_of_depends_earlier {n : ℕ} {i j : Fin n}
    {g : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ} {u : Fin n → ℝ}
    (hdep : DependsOnlyOnEarlier i g)
    (hg : HasFDerivAt g L u)
    (hij : i ≤ j) :
    L (Pi.single j (1 : ℝ)) = 0 := by
  let γ : ℝ → (Fin n → ℝ) := fun t => u + t • Pi.single j (1 : ℝ)
  have hγ : HasDerivAt γ (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) 0 := by
    have h1 :
        HasDerivAt (fun t : ℝ => t • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))
          ((1 : ℝ) • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))
    simpa [γ] using h1.const_add u
  have hcomp : HasDerivAt (g ∘ γ) (L (Pi.single j (1 : ℝ))) 0 := by
    have h0 : γ 0 = u := by simp [γ]
    rw [← h0] at hg
    exact hg.comp_hasDerivAt 0 hγ
  have hconst : g ∘ γ = fun _ => g u := by
    funext t
    apply hdep
    intro k hk
    have hkj : k ≠ j := ne_of_lt (lt_of_lt_of_le hk hij)
    simp [γ, Pi.single_eq_of_ne hkj]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (g u))

/-- General `n`-step dependent-interval forward bijector `u ↦ x` where coordinate `i` maps
`u_i ↦ lo_i(u) + (hi_i(u) - lo_i(u)) * sigmoid(u_i)`. -/
def dependentIntervalMap {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  lo_fn i u + (hi_fn i u - lo_fn i u) * sigmoid (u i)

/-- Continuous linear map for the exact Fréchet derivative of `dependentIntervalMap` at `u`. -/
def dependentIntervalFDeriv {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ)
    (dLo dHi : Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    dLo i
      + (hi_fn i u - lo_fn i u) •
          ((sigmoid (u i) * (1 - sigmoid (u i))) • ContinuousLinearMap.proj (R := ℝ) i)
      + sigmoid (u i) • (dHi i - dLo i)

/-- Exact Fréchet derivative of `dependentIntervalMap` at `u` for arbitrary differentiable bound
functions `lo_fn`, `hi_fn`. -/
theorem dependentIntervalMap_hasFDerivAt {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ)
    (dLo dHi : Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (u : Fin n → ℝ)
    (hLo : ∀ i, HasFDerivAt (lo_fn i) (dLo i) u)
    (hHi : ∀ i, HasFDerivAt (hi_fn i) (dHi i) u) :
    HasFDerivAt (dependentIntervalMap lo_fn hi_fn)
      (dependentIntervalFDeriv lo_fn hi_fn dLo dHi u) u := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  have hwidth : HasFDerivAt (fun x => hi_fn i x - lo_fn i x) (dHi i - dLo i) u :=
    (hHi i).sub (hLo i)
  have hproj : HasFDerivAt (fun x : Fin n → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) i) u :=
    hasFDerivAt_apply i u
  have hsig : HasFDerivAt (fun x : Fin n → ℝ => sigmoid (x i))
      ((sigmoid (u i) * (1 - sigmoid (u i))) • ContinuousLinearMap.proj (R := ℝ) i) u :=
    HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) u (hasDerivAt_sigmoid (u i)) hproj
  have hmul := hwidth.mul hsig
  have hadd := (hLo i).add hmul
  change HasFDerivAt
    (fun x => lo_fn i x + (hi_fn i x - lo_fn i x) * sigmoid (x i)) _ u
  refine hadd.congr_fderiv ?_
  ext v
  simp [add_assoc]

/-- Matrix representation `(J)_{i,j} = (DF (e_j))_i` of a linear map `DF : ℝ^n →L ℝ^n`. -/
def jacobianMatrix {n : ℕ} (DF : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => DF (Pi.single j (1 : ℝ)) i

/-- **Derived lower-triangularity:** under DAG topological ordering (`lo_fn i`, `hi_fn i` depend
only on strictly earlier coordinates `k < i`), every strictly upper-triangular entry `(i < j)` of
the Fréchet Jacobian vanishes. -/
theorem dependentIntervalMap_jacobian_lower {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ)
    (dLo dHi : Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (u : Fin n → ℝ)
    (hLo : ∀ i, HasFDerivAt (lo_fn i) (dLo i) u)
    (hHi : ∀ i, HasFDerivAt (hi_fn i) (dHi i) u)
    (hLo_dep : ∀ i, DependsOnlyOnEarlier i (lo_fn i))
    (hHi_dep : ∀ i, DependsOnlyOnEarlier i (hi_fn i)) :
    ∀ i j : Fin n, i < j →
      jacobianMatrix (dependentIntervalFDeriv lo_fn hi_fn dLo dHi u) i j = 0 := by
  intro i j hij
  have hlo0 : dLo i (Pi.single j (1 : ℝ)) = 0 :=
    hasFDerivAt_single_zero_of_depends_earlier (hLo_dep i) (hLo i) (le_of_lt hij)
  have hhi0 : dHi i (Pi.single j (1 : ℝ)) = 0 :=
    hasFDerivAt_single_zero_of_depends_earlier (hHi_dep i) (hHi i) (le_of_lt hij)
  have hne : i ≠ j := ne_of_lt hij
  simp [jacobianMatrix, dependentIntervalFDeriv, hlo0, hhi0, Pi.single_eq_of_ne hne]

/-- **Derived diagonal formula:** under DAG topological ordering, the `i`-th diagonal entry of the
Fréchet Jacobian equals `(hi_fn i u - lo_fn i u) * sigmoid(u i) * (1 - sigmoid(u i))`. -/
theorem dependentIntervalMap_jacobian_diag {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ)
    (dLo dHi : Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (u : Fin n → ℝ)
    (hLo : ∀ i, HasFDerivAt (lo_fn i) (dLo i) u)
    (hHi : ∀ i, HasFDerivAt (hi_fn i) (dHi i) u)
    (hLo_dep : ∀ i, DependsOnlyOnEarlier i (lo_fn i))
    (hHi_dep : ∀ i, DependsOnlyOnEarlier i (hi_fn i)) :
    ∀ i : Fin n,
      jacobianMatrix (dependentIntervalFDeriv lo_fn hi_fn dLo dHi u) i i =
        (hi_fn i u - lo_fn i u) * sigmoid (u i) * (1 - sigmoid (u i)) := by
  intro i
  have hlo0 : dLo i (Pi.single i (1 : ℝ)) = 0 :=
    hasFDerivAt_single_zero_of_depends_earlier (hLo_dep i) (hLo i) le_rfl
  have hhi0 : dHi i (Pi.single i (1 : ℝ)) = 0 :=
    hasFDerivAt_single_zero_of_depends_earlier (hHi_dep i) (hHi i) le_rfl
  simp [jacobianMatrix, dependentIntervalFDeriv, hlo0, hhi0, Pi.single_eq_same]
  ring

/-- **End-to-end DAG dependent-interval change-of-variables theorem:**
from ONLY DAG topological ordering (`DependsOnlyOnEarlier`), differentiability of the bound maps,
and strict ordering `lo_fn i u < hi_fn i u`, derives the exact tail-stable `log1pExp` log-Jacobian
of the Fréchet derivative matrix without assuming triangularity or the diagonal formula. -/
theorem dependentIntervalMap_log_abs_det {n : ℕ}
    (lo_fn hi_fn : Fin n → (Fin n → ℝ) → ℝ)
    (dLo dHi : Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (u : Fin n → ℝ)
    (hLo : ∀ i, HasFDerivAt (lo_fn i) (dLo i) u)
    (hHi : ∀ i, HasFDerivAt (hi_fn i) (dHi i) u)
    (hLo_dep : ∀ i, DependsOnlyOnEarlier i (lo_fn i))
    (hHi_dep : ∀ i, DependsOnlyOnEarlier i (hi_fn i))
    (hbounds : ∀ i, lo_fn i u < hi_fn i u) :
    Real.log |(jacobianMatrix (dependentIntervalFDeriv lo_fn hi_fn dLo dHi u)).det| =
      ∑ i : Fin n, (Real.log (hi_fn i u - lo_fn i u) - log1pExp (-u i) - log1pExp (u i)) :=
  dependent_interval_log_jac_sum
    (jacobianMatrix (dependentIntervalFDeriv lo_fn hi_fn dLo dHi u))
    (fun i => lo_fn i u)
    (fun i => hi_fn i u)
    u
    (dependentIntervalMap_jacobian_lower lo_fn hi_fn dLo dHi u hLo hHi hLo_dep hHi_dep)
    hbounds
    (dependentIntervalMap_jacobian_diag lo_fn hi_fn dLo dHi u hLo hHi hLo_dep hHi_dep)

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

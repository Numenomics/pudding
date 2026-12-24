import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Many children, each with a scale of its own

A hierarchical posterior can hold many coefficients ("children"), each a narrow Gaussian given
the other coordinates ("drivers"), with a precision `w_j(t)` that depends on the drivers. A
regularized horseshoe has one such precision per coefficient. This file proves what the black-box
transport for such posteriors rests on.

1. **The transport is exact for every fit.** In any frame, orthogonal or not, dividing the
   children by scales that depend on the drivers is a bijection, and the log-determinant is the sum
   of the log-scales (`fwd_bijective`, `lintegral_rescale_children`). An inaccurate fit costs
   efficiency, never correctness.
2. **The probe is exact for every step size.** If the density is Gaussian in the children, two
   gradients at `s ± h e_j` give row `j` of the precision matrix, and with the gradient at `s` the
   derivative of `w_j` in every driver (`child_score_first_diff`, `driver_score_second_diff`). The
   same difference in the children's scores vanishes, which tests the assumption
   (`child_score_second_diff_zero`).
3. **Hessians at several points identify the children** as soon as no two of them have the same
   precision at all points (`joint_eigenvector_unique`).
4. **Refinement.** Estimated children that contain a little of each other show it in the
   off-diagonal precisions to first order (`pair_leak_expansion`), and the scores reveal whether
   the center of a child moves with the drivers (`center_drift`).
5. **Probes in the neck.** Drivers can be moved so that one child becomes narrow and no other
   changes (`neck_move_isolated`). There a single probe reads off its covector with an error
   inversely proportional to its precision (`deep_probe_error`, `deep_probe_tendsto`).
6. **A constant floor plus an exponential.** Log-scales of this form have the derivative used by
   the engine, are bounded above, and change at most half as fast as the exponent
   (`hasDerivAt_logScale`, `scale_le_floor`, `logScale_lipschitz`).
-/

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace Cascade.Transforms.ChildFunnels

variable {d p q : ℕ}

/-! ## 1. The transport -/

/-- Coordinates `s = C x` of the children and `t = F x` of the drivers, with `x = D s + G t`. -/
structure Frame (d p q : ℕ) where
  /-- Covectors of the children. -/
  C : Matrix (Fin p) (Fin d) ℝ
  /-- Covectors of the drivers. -/
  F : Matrix (Fin q) (Fin d) ℝ
  /-- Directions that move one child and no driver. -/
  D : Matrix (Fin d) (Fin p) ℝ
  /-- Directions that move one driver and no child. -/
  G : Matrix (Fin d) (Fin q) ℝ
  CD : C * D = 1
  FG : F * G = 1
  CG : C * G = 0
  FD : F * D = 0
  total : D * C + G * F = 1

/-- `x = μ + D (m + exp (φ t) y) + G t`. -/
def fwd (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ) (m : Fin p → ℝ)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : Fin d → ℝ :=
  μ + (A.D *ᵥ (fun j => m j + Real.exp (φ z.2 j) * z.1 j) + A.G *ᵥ z.2)

/-- `t = F (x - μ)` and `y = exp (-φ t) (C (x - μ) - m)`. -/
def inv (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ) (m : Fin p → ℝ)
    (x : Fin d → ℝ) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (fun j => Real.exp (-φ (A.F *ᵥ (x - μ)) j) * ((A.C *ᵥ (x - μ)) j - m j), A.F *ᵥ (x - μ))

theorem inv_fwd (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    inv A φ μ m (fwd A φ μ m z) = z := by
  have hF : A.F *ᵥ (fwd A φ μ m z - μ) = z.2 := by
    simp [fwd, Matrix.mulVec_add, Matrix.mulVec_mulVec, A.FD, A.FG]
  have hC : A.C *ᵥ (fwd A φ μ m z - μ) = fun j => m j + Real.exp (φ z.2 j) * z.1 j := by
    simp [fwd, Matrix.mulVec_add, Matrix.mulVec_mulVec, A.CD, A.CG]
  refine Prod.ext ?_ hF
  funext j
  simp only [inv, hF, hC]
  rw [add_sub_cancel_left, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem fwd_inv (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) (x : Fin d → ℝ) :
    fwd A φ μ m (inv A φ μ m x) = x := by
  have hs : (fun j => m j + Real.exp (φ (A.F *ᵥ (x - μ)) j) *
      (Real.exp (-φ (A.F *ᵥ (x - μ)) j) * ((A.C *ᵥ (x - μ)) j - m j))) = A.C *ᵥ (x - μ) := by
    funext j
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    ring
  simp only [fwd, inv]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, A.total,
    Matrix.one_mulVec]
  abel

/-- The transport is a bijection whatever the fitted log-scales `φ` and centers `m` are. -/
theorem fwd_bijective (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) : Function.Bijective (fwd A φ μ m) :=
  Function.bijective_iff_has_inverse.2 ⟨inv A φ μ m, inv_fwd A φ μ m, fwd_inv A φ μ m⟩

/-- Shifting and scaling the children at fixed drivers changes volume by `exp (∑ φ_j)`. -/
theorem lintegral_scale_shift (a m : Fin p → ℝ) (f : (Fin p → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : Fin p → ℝ, f (fun j => m j + Real.exp (a j) * y j) * ENNReal.ofReal (Real.exp (∑ j, a j)) =
      ∫⁻ s, f s := by
  have hdet : |∏ j, Real.exp (a j)| = Real.exp (∑ j, a j) := by
    rw [← Real.exp_sum, abs_of_pos (Real.exp_pos _)]
  have hvol := Real.smul_map_diagonal_volume_pi (ι := Fin p) (D := fun j => Real.exp (a j))
    (by rw [Matrix.det_diagonal, ← Real.exp_sum]; exact (Real.exp_pos _).ne')
  rw [Matrix.det_diagonal, hdet] at hvol
  have hg : Measurable fun s : Fin p → ℝ => f (m + s) := hf.comp (measurable_const_add m)
  have hlin : Measurable (Matrix.toLin' (Matrix.diagonal fun j => Real.exp (a j))) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  calc ∫⁻ y : Fin p → ℝ, f (fun j => m j + Real.exp (a j) * y j) * ENNReal.ofReal (Real.exp (∑ j, a j))
      = ENNReal.ofReal (Real.exp (∑ j, a j)) *
          ∫⁻ y, f (m + Matrix.toLin' (Matrix.diagonal fun j => Real.exp (a j)) y) := by
        have hc : Measurable fun y : Fin p → ℝ =>
            f (m + Matrix.toLin' (Matrix.diagonal fun j => Real.exp (a j)) y) := hg.comp hlin
        rw [← lintegral_const_mul _ hc]
        refine lintegral_congr fun y => ?_
        rw [mul_comm]
        congr 2
        funext j
        simp [Matrix.mulVec_diagonal]
    _ = ∫⁻ s, f (m + s) := by
        rw [← lintegral_map hg hlin, ← smul_eq_mul, ← lintegral_smul_measure]
        exact congrArg (fun ν => ∫⁻ s, f (m + s) ∂ν) hvol
    _ = ∫⁻ s, f s := lintegral_add_left_eq_self f m

/-- Change of variables: rescaling all children by scales that depend on the drivers keeps every
integral if the density is multiplied by `exp (∑ φ_j)`. With a constant linear map in front this
is the log-determinant that the engine adds. -/
theorem lintegral_rescale_children (φ : (Fin q → ℝ) → Fin p → ℝ) (hφ : Measurable φ)
    (m : Fin p → ℝ) (f : (Fin p → ℝ) × (Fin q → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : (Fin p → ℝ) × (Fin q → ℝ), f (fun j => m j + Real.exp (φ z.2 j) * z.1 j, z.2) *
        ENNReal.ofReal (Real.exp (∑ j, φ z.2 j)) ∂(volume.prod volume) =
      ∫⁻ z, f z ∂(volume.prod volume) := by
  have hφj : ∀ j, Measurable fun z : (Fin p → ℝ) × (Fin q → ℝ) => φ z.2 j := fun j =>
    (measurable_pi_apply j).comp (hφ.comp measurable_snd)
  have hT : Measurable fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
      ((fun j => m j + Real.exp (φ z.2 j) * z.1 j, z.2) : (Fin p → ℝ) × (Fin q → ℝ)) := by
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_snd
    exact measurable_const.add
      ((Real.measurable_exp.comp (hφj j)).mul ((measurable_pi_apply j).comp measurable_fst))
  have hJ : Measurable fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
      ENNReal.ofReal (Real.exp (∑ j, φ z.2 j)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hφj j))
  have hfT : Measurable fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
      f (fun j => m j + Real.exp (φ z.2 j) * z.1 j, z.2) *
        ENNReal.ofReal (Real.exp (∑ j, φ z.2 j)) := (hf.comp hT).mul hJ
  rw [lintegral_prod_symm _ hfT.aemeasurable,
    lintegral_prod_symm _ hf.aemeasurable]
  refine lintegral_congr fun t => ?_
  exact lintegral_scale_shift (φ t) m (fun s => f (s, t)) (hf.comp measurable_prodMk_right)

/-! ## 2. The probe -/

/-- Log-density that is Gaussian in the children `s` given the drivers `t`. -/
def logDensity {E : Type*} (a : E → ℝ) (b : E → Fin p → ℝ) (P : E → Matrix (Fin p) (Fin p) ℝ)
    (s : Fin p → ℝ) (t : E) : ℝ :=
  a t + b t ⬝ᵥ s - (1 / 2) * (s ⬝ᵥ P t *ᵥ s)

/-- Its gradient in the children, for a symmetric precision matrix. -/
def childScore {E : Type*} (b : E → Fin p → ℝ) (P : E → Matrix (Fin p) (Fin p) ℝ)
    (s : Fin p → ℝ) (t : E) : Fin p → ℝ :=
  b t - P t *ᵥ s

/-- Two gradients at `s ± h e_k` give column `k` of the precision matrix, for every `h ≠ 0`. -/
theorem child_score_first_diff {E : Type*} (b : E → Fin p → ℝ)
    (P : E → Matrix (Fin p) (Fin p) ℝ) (s : Fin p → ℝ) (t : E) (j k : Fin p) {h : ℝ}
    (hh : h ≠ 0) :
    -(childScore b P (s + h • Pi.single k 1) t j - childScore b P (s - h • Pi.single k 1) t j) /
      (2 * h) = P t j k := by
  simp only [childScore, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
  field_simp
  ring

/-- The second difference of the children's scores vanishes. A probe that finds otherwise refutes
that the density is Gaussian in the children. -/
theorem child_score_second_diff_zero {E : Type*} (b : E → Fin p → ℝ)
    (P : E → Matrix (Fin p) (Fin p) ℝ) (s v : Fin p → ℝ) (t : E) :
    childScore b P (s + v) t + childScore b P (s - v) t - (2 : ℝ) • childScore b P s t = 0 := by
  simp only [childScore, Matrix.mulVec_add, Matrix.mulVec_sub, two_smul]
  abel

/-- The second difference of the log-density along child `j` is `-h² P_jj`, wherever `s` is. -/
theorem logDensity_second_diff {E : Type*} (a : E → ℝ) (b : E → Fin p → ℝ)
    (P : E → Matrix (Fin p) (Fin p) ℝ) (s : Fin p → ℝ) (t : E) (j : Fin p) (h : ℝ) :
    logDensity a b P (s + h • Pi.single j 1) t + logDensity a b P (s - h • Pi.single j 1) t -
      2 * logDensity a b P s t = -h ^ 2 * P t j j := by
  have hjj : (Pi.single j (1 : ℝ) : Fin p → ℝ) ⬝ᵥ P t *ᵥ Pi.single j 1 = P t j j := by
    simp
  simp only [logDensity, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hjj]
  ring

/-- The gradients at `s` and `s ± h e_j` give the derivative of the precision of child `j` in
every driver, for every step size: the second difference of the drivers' scores is `-h² ∇ P_jj`. -/
theorem driver_score_second_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℝ) (b : E → Fin p → ℝ) (P : E → Matrix (Fin p) (Fin p) ℝ) (s : Fin p → ℝ) (t : E)
    (j : Fin p) (h : ℝ) {gp gm g0 w' : E →L[ℝ] ℝ}
    (hp : HasFDerivAt (logDensity a b P (s + h • Pi.single j 1)) gp t)
    (hm : HasFDerivAt (logDensity a b P (s - h • Pi.single j 1)) gm t)
    (h0 : HasFDerivAt (logDensity a b P s) g0 t)
    (hw : HasFDerivAt (fun t => P t j j) w' t) :
    gp + gm - (2 : ℝ) • g0 = (-h ^ 2) • w' := by
  have hL := (hp.add hm).sub (h0.const_smul (2 : ℝ))
  have hR := hw.const_smul (-h ^ 2)
  refine hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_))
  simpa [smul_eq_mul] using logDensity_second_diff a b P s u j h

/-! ## 3. Hessians at several points identify the children -/

/-- In the basis of the children the Hessian at point `i` is diagonal with entries `w i j`. If
every two children differ in precision at some point, a common eigenvector is a single child. -/
theorem joint_eigenvector_unique {ι κ : Type*} (w : ι → κ → ℝ)
    (hw : ∀ j k, j ≠ k → ∃ i, w i j ≠ w i k) (x : κ → ℝ) (l : ι → ℝ)
    (hx : ∀ i j, w i j * x j = l i * x j) {j k : κ} (hj : x j ≠ 0) (hk : x k ≠ 0) : j = k := by
  by_contra hjk
  obtain ⟨i, hi⟩ := hw j k hjk
  exact hi ((mul_right_cancel₀ hj (hx i j)).trans (mul_right_cancel₀ hk (hx i k)).symm)

/-- Children with the same precision at every point cannot be told apart, and need not be: every
combination of them is a common eigenvector with that same precision. -/
theorem equal_children_interchangeable {ι κ : Type*} (w : ι → κ → ℝ) {j k : κ}
    (hjk : ∀ i, w i j = w i k) (x : κ → ℝ) (hx : ∀ m, m ≠ j → m ≠ k → x m = 0) (i : ι) (m : κ) :
    w i m * x m = w i j * x m := by
  by_cases hj : m = j
  · rw [hj]
  by_cases hk : m = k
  · rw [hk, hjk i]
  · rw [hx m hj hk, mul_zero, mul_zero]

/-! ## 4. Refinement -/

/-- Let the true covectors be `c_m + ∑ j, E m j • c_j` in terms of the estimated ones, with
`E m m = 0`. The precision between the estimated children `j ≠ k` is then
`w_j E_jk + w_k E_kj` up to second order in `E`. Over points with different ratios `w_j / w_k`
this determines both leaks. -/
theorem pair_leak_expansion {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ)
    (E : Matrix κ κ ℝ) {j k : κ} (hjk : j ≠ k) :
    ∑ m, w m * ((1 + E) m j * (1 + E) m k) =
      w j * E j k + w k * E k j + ∑ m, w m * (E m j * E m k) := by
  have h : ∀ m, w m * ((1 + E) m j * (1 + E) m k) =
      (if m = j then w m * E m k else 0) + (if m = k then w m * E m j else 0) +
        w m * (E m j * E m k) := by
    intro m
    simp only [Matrix.add_apply, Matrix.one_apply]
    by_cases h1 : m = j
    · subst h1
      simp [hjk]
      ring
    · by_cases h2 : m = k
      · subst h2
        simp [h1]
        ring
      · simp [h1, h2]
  simp_rw [h, Finset.sum_add_distrib]
  simp

/-- Two ratios of precisions suffice to separate the two leaks from each other. -/
theorem pair_leak_identified {w₁ v₁ w₂ v₂ a b a' b' : ℝ} (hr : w₁ * v₂ ≠ w₂ * v₁)
    (h₁ : w₁ * a + v₁ * b = w₁ * a' + v₁ * b') (h₂ : w₂ * a + v₂ * b = w₂ * a' + v₂ * b') :
    a = a' ∧ b = b' := by
  have hd : w₁ * v₂ - w₂ * v₁ ≠ 0 := sub_ne_zero.2 hr
  constructor
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hd)
    linear_combination v₂ * h₁ - v₁ * h₂
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hd)
    linear_combination w₁ * h₂ - w₂ * h₁

/-- With the score `g = -w (s - m)` of a child, `(-∂g + g ∂(log w)) / w = -∂m`. What the engine
extrapolates to large `w` is thus the drift of the child's center with a driver, wherever the
probe was. It is zero for the right covector of a child whose center does not move. -/
theorem center_drift {w m : ℝ → ℝ} {w' m' t : ℝ} (s : ℝ) (hw0 : w t ≠ 0)
    (hw : HasDerivAt w w' t) (hm : HasDerivAt m m' t) :
    ∃ g', HasDerivAt (fun t => -(w t * (s - m t))) g' t ∧
      (-g' + -(w t * (s - m t)) * (w' / w t)) / w t = -m' := by
  refine ⟨_, (hw.mul ((hasDerivAt_const t s).sub hm)).neg, ?_⟩
  simp only [Pi.sub_apply]
  field_simp
  ring

/-! ## 5. Probes in the neck -/

/-- A probe where child `j` has precision `w` reads its covector `c` off the Hessian times the
child's direction, which is `w c` plus a rest `r` that comes from the likelihood and the other
children. The error is exactly `‖r‖ / w`: probing deeper in the neck is as good as probing more. In
`ℝ`, with `s + g / w = (w m + r) / w` for the score `g = r - w (s - m)`, the same holds for the
center `m`. -/
theorem deep_probe_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c r : E) {w : ℝ}
    (hw : 0 < w) : ‖w⁻¹ • (w • c + r) - c‖ = ‖r‖ / w := by
  rw [smul_add, inv_smul_smul₀ hw.ne', add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg hw.le, inv_mul_eq_div]

/-- As the precision grows and the rest stays bounded, the probe converges to the covector. -/
theorem deep_probe_tendsto {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} (c : E) (r : ι → E) (w : ι → ℝ) {B : ℝ} (hr : ∀ i, ‖r i‖ ≤ B)
    (hw : Filter.Tendsto w l Filter.atTop) :
    Filter.Tendsto (fun i => (w i)⁻¹ • (w i • c + r i)) l (nhds c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hw.const_div_atTop B)
  filter_upwards [hw.eventually_gt_atTop 0] with i hi
  rw [deep_probe_error c (r i) hi]
  exact div_le_div_of_nonneg_right (hr i) hi.le

/-- The log-precisions of the children are `B t` up to constants, where they are exponential in the
drivers. If `V` is a right inverse of `B`, moving the drivers along its column `j` changes that of
child `j` alone. A probe of its neck thus leaves the rest `r` of `deep_probe_error` bounded. -/
theorem neck_move_isolated {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin q) (Fin p) ℝ)
    (hBV : B * V = 1) (t : Fin q → ℝ) (r : ℝ) (j : Fin p) :
    B *ᵥ (t + r • V.col j) = B *ᵥ t + r • Pi.single j 1 := by
  have hcol : B *ᵥ V.col j = Pi.single j 1 := by
    rw [← Matrix.mulVec_single_one V j, Matrix.mulVec_mulVec, hBV, Matrix.one_mulVec]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcol]

/-! ## 6. A floor plus an exponential -/

/-- Log-scale of a child with precision `exp κ + exp u`. -/
def logScale (κ u : ℝ) : ℝ := -(1 / 2) * Real.log (Real.exp κ + Real.exp u)

/-- The scale is the inverse root of the precision. -/
theorem exp_logScale_sq (κ u : ℝ) :
    Real.exp (logScale κ u) ^ 2 * (Real.exp κ + Real.exp u) = 1 := by
  have hpos : 0 < Real.exp κ + Real.exp u := by positivity
  rw [← Real.exp_natCast_mul, logScale]
  have h : ((2 : ℕ) : ℝ) * (-(1 / 2) * Real.log (Real.exp κ + Real.exp u)) =
      -Real.log (Real.exp κ + Real.exp u) := by
    push_cast; ring
  rw [h, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']

/-- Share of the exponential in the precision. -/
def share (κ u : ℝ) : ℝ := Real.exp u / (Real.exp κ + Real.exp u)

theorem share_mem (κ u : ℝ) : 0 < share κ u ∧ share κ u < 1 := by
  have hκ := Real.exp_pos κ
  have hu := Real.exp_pos u
  exact ⟨by unfold share; positivity, by unfold share; rw [div_lt_one (by positivity)]; linarith⟩

theorem hasDerivAt_logScale (κ u : ℝ) :
    HasDerivAt (logScale κ) (-(1 / 2) * share κ u) u := by
  have hpos : Real.exp κ + Real.exp u ≠ 0 := by positivity
  exact (((Real.hasDerivAt_exp u).const_add (Real.exp κ)).log hpos).const_mul (-(1 / 2))

/-- However far a trajectory runs, the floor bounds the scale by its own. -/
theorem scale_le_floor (κ u : ℝ) : Real.exp (logScale κ u) ≤ Real.exp (-κ / 2) := by
  refine Real.exp_le_exp.2 ?_
  have h : κ ≤ Real.log (Real.exp κ + Real.exp u) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (le_add_of_nonneg_right (Real.exp_pos u).le)
  unfold logScale
  linarith

/-- Log-scales change at most half as fast as the exponent. -/
theorem logScale_lipschitz (κ u v : ℝ) : |logScale κ u - logScale κ v| ≤ |u - v| / 2 := by
  have key : ∀ x y : ℝ,
      Real.log (Real.exp κ + Real.exp x) ≤ |x - y| + Real.log (Real.exp κ + Real.exp y) := by
    intro x y
    have hy : 0 < Real.exp κ + Real.exp y := by positivity
    rw [← Real.log_exp |x - y|, ← Real.log_mul (Real.exp_pos _).ne' hy.ne']
    refine Real.log_le_log (by positivity) ?_
    have h1 : Real.exp κ ≤ Real.exp |x - y| * Real.exp κ :=
      le_mul_of_one_le_left (Real.exp_pos κ).le (Real.one_le_exp (abs_nonneg _))
    have h2 : Real.exp x ≤ Real.exp |x - y| * Real.exp y := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [le_abs_self (x - y)])
    rw [mul_add]
    exact add_le_add h1 h2
  have h1 := key u v
  have h2 := key v u
  rw [abs_sub_comm v u] at h2
  unfold logScale
  rw [abs_le]
  constructor <;> linarith

/-- Derivative of the transported log-density along `(δy, δt)`: the gradient `g` of the target at
the image point, pulled back, plus the derivative of the log-determinant. -/
theorem hasDerivAt_pullback (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) (y δy : Fin p → ℝ) (t δt : Fin q → ℝ) (φ' : Fin p → ℝ)
    (hφ : ∀ j, HasDerivAt (fun r : ℝ => φ (t + r • δt) j) (φ' j) 0)
    (l : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) →L[ℝ] ℝ) (hl : HasFDerivAt l g (fwd A φ μ m (y, t))) :
    HasDerivAt (fun r : ℝ => l (fwd A φ μ m (y + r • δy, t + r • δt)) + ∑ j, φ (t + r • δt) j)
      (g (A.D *ᵥ (fun j => Real.exp (φ t j) * (δy j + φ' j * y j)) + A.G *ᵥ δt) +
        ∑ j, φ' j) 0 := by
  have hcurve : HasDerivAt (fun r : ℝ => fwd A φ μ m (y + r • δy, t + r • δt))
      (A.D *ᵥ (fun j => Real.exp (φ t j) * (δy j + φ' j * y j)) + A.G *ᵥ δt) 0 := by
    have hs : HasDerivAt (fun r : ℝ => fun j => m j + Real.exp (φ (t + r • δt) j) * (y + r • δy) j)
        (fun j => Real.exp (φ t j) * (δy j + φ' j * y j)) 0 := by
      refine hasDerivAt_pi.2 fun j => ?_
      have hy : HasDerivAt (fun r : ℝ => (y + r • δy) j) (δy j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δy j)).const_add (y j)
      have h := ((hφ j).exp.mul hy).const_add (m j)
      refine h.congr_deriv ?_
      simp
      ring
    have ht : HasDerivAt (fun r : ℝ => t + r • δt) δt 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δt).const_add t
    have hD := (Matrix.toLin' A.D).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
    have hG := (Matrix.toLin' A.G).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ht
    exact (hD.add hG).const_add μ
  have h0 : fwd A φ μ m (y + (0 : ℝ) • δy, t + (0 : ℝ) • δt) = fwd A φ μ m (y, t) := by simp
  have hl0 : HasFDerivAt l g (fwd A φ μ m (y + (0 : ℝ) • δy, t + (0 : ℝ) • δt)) := by
    rw [h0]; exact hl
  have hsum : HasDerivAt (fun r : ℝ => ∑ j, φ (t + r • δt) j) (∑ j, φ' j) 0 :=
    HasDerivAt.fun_sum fun j _ => hφ j
  exact (hl0.comp_hasDerivAt (0 : ℝ) hcurve).add hsum

end Cascade.Transforms.ChildFunnels

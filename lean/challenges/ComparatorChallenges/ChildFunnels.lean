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
Statement-only comparator challenge for `Cascade.Transforms.ChildFunnels`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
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
  sorry

theorem fwd_inv (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) (x : Fin d → ℝ) :
    fwd A φ μ m (inv A φ μ m x) = x := by
  sorry

/-- The transport is a bijection whatever the fitted log-scales `φ` and centers `m` are. -/
theorem fwd_bijective (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) : Function.Bijective (fwd A φ μ m) := by
  sorry

/-- Shifting and scaling the children at fixed drivers changes volume by `exp (∑ φ_j)`. -/
theorem lintegral_scale_shift (a m : Fin p → ℝ) (f : (Fin p → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : Fin p → ℝ, f (fun j => m j + Real.exp (a j) * y j) * ENNReal.ofReal (Real.exp (∑ j, a j)) =
      ∫⁻ s, f s := by
  sorry

/-- Change of variables: rescaling all children by scales that depend on the drivers keeps every
integral if the density is multiplied by `exp (∑ φ_j)`. With a constant linear map in front this
is the log-determinant that the engine adds. -/
theorem lintegral_rescale_children (φ : (Fin q → ℝ) → Fin p → ℝ) (hφ : Measurable φ)
    (m : Fin p → ℝ) (f : (Fin p → ℝ) × (Fin q → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : (Fin p → ℝ) × (Fin q → ℝ), f (fun j => m j + Real.exp (φ z.2 j) * z.1 j, z.2) *
        ENNReal.ofReal (Real.exp (∑ j, φ z.2 j)) ∂(volume.prod volume) =
      ∫⁻ z, f z ∂(volume.prod volume) := by
  sorry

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
  sorry

/-- The second difference of the children's scores vanishes. A probe that finds otherwise refutes
that the density is Gaussian in the children. -/
theorem child_score_second_diff_zero {E : Type*} (b : E → Fin p → ℝ)
    (P : E → Matrix (Fin p) (Fin p) ℝ) (s v : Fin p → ℝ) (t : E) :
    childScore b P (s + v) t + childScore b P (s - v) t - (2 : ℝ) • childScore b P s t = 0 := by
  sorry

/-- The second difference of the log-density along child `j` is `-h² P_jj`, wherever `s` is. -/
theorem logDensity_second_diff {E : Type*} (a : E → ℝ) (b : E → Fin p → ℝ)
    (P : E → Matrix (Fin p) (Fin p) ℝ) (s : Fin p → ℝ) (t : E) (j : Fin p) (h : ℝ) :
    logDensity a b P (s + h • Pi.single j 1) t + logDensity a b P (s - h • Pi.single j 1) t -
      2 * logDensity a b P s t = -h ^ 2 * P t j j := by
  sorry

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
  sorry

/-! ## 3. Hessians at several points identify the children -/

/-- In the basis of the children the Hessian at point `i` is diagonal with entries `w i j`. If
every two children differ in precision at some point, a common eigenvector is a single child. -/
theorem joint_eigenvector_unique {ι κ : Type*} (w : ι → κ → ℝ)
    (hw : ∀ j k, j ≠ k → ∃ i, w i j ≠ w i k) (x : κ → ℝ) (l : ι → ℝ)
    (hx : ∀ i j, w i j * x j = l i * x j) {j k : κ} (hj : x j ≠ 0) (hk : x k ≠ 0) : j = k := by
  sorry

/-- Children with the same precision at every point cannot be told apart, and need not be: every
combination of them is a common eigenvector with that same precision. -/
theorem equal_children_interchangeable {ι κ : Type*} (w : ι → κ → ℝ) {j k : κ}
    (hjk : ∀ i, w i j = w i k) (x : κ → ℝ) (hx : ∀ m, m ≠ j → m ≠ k → x m = 0) (i : ι) (m : κ) :
    w i m * x m = w i j * x m := by
  sorry

/-! ## 4. Refinement -/

/-- Let the true covectors be `c_m + ∑ j, E m j • c_j` in terms of the estimated ones, with
`E m m = 0`. The precision between the estimated children `j ≠ k` is then
`w_j E_jk + w_k E_kj` up to second order in `E`. Over points with different ratios `w_j / w_k`
this determines both leaks. -/
theorem pair_leak_expansion {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ)
    (E : Matrix κ κ ℝ) {j k : κ} (hjk : j ≠ k) :
    ∑ m, w m * ((1 + E) m j * (1 + E) m k) =
      w j * E j k + w k * E k j + ∑ m, w m * (E m j * E m k) := by
  sorry

/-- Two ratios of precisions suffice to separate the two leaks from each other. -/
theorem pair_leak_identified {w₁ v₁ w₂ v₂ a b a' b' : ℝ} (hr : w₁ * v₂ ≠ w₂ * v₁)
    (h₁ : w₁ * a + v₁ * b = w₁ * a' + v₁ * b') (h₂ : w₂ * a + v₂ * b = w₂ * a' + v₂ * b') :
    a = a' ∧ b = b' := by
  sorry

/-- With the score `g = -w (s - m)` of a child, `(-∂g + g ∂(log w)) / w = -∂m`. What the engine
extrapolates to large `w` is thus the drift of the child's center with a driver, wherever the
probe was. It is zero for the right covector of a child whose center does not move. -/
theorem center_drift {w m : ℝ → ℝ} {w' m' t : ℝ} (s : ℝ) (hw0 : w t ≠ 0)
    (hw : HasDerivAt w w' t) (hm : HasDerivAt m m' t) :
    ∃ g', HasDerivAt (fun t => -(w t * (s - m t))) g' t ∧
      (-g' + -(w t * (s - m t)) * (w' / w t)) / w t = -m' := by
  sorry

/-! ## 5. Probes in the neck -/

/-- A probe where child `j` has precision `w` reads its covector `c` off the Hessian times the
child's direction, which is `w c` plus a rest `r` that comes from the likelihood and the other
children. The error is exactly `‖r‖ / w`: probing deeper in the neck is as good as probing more. In
`ℝ`, with `s + g / w = (w m + r) / w` for the score `g = r - w (s - m)`, the same holds for the
center `m`. -/
theorem deep_probe_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c r : E) {w : ℝ}
    (hw : 0 < w) : ‖w⁻¹ • (w • c + r) - c‖ = ‖r‖ / w := by
  sorry

/-- As the precision grows and the rest stays bounded, the probe converges to the covector. -/
theorem deep_probe_tendsto {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} (c : E) (r : ι → E) (w : ι → ℝ) {B : ℝ} (hr : ∀ i, ‖r i‖ ≤ B)
    (hw : Filter.Tendsto w l Filter.atTop) :
    Filter.Tendsto (fun i => (w i)⁻¹ • (w i • c + r i)) l (nhds c) := by
  sorry

/-- The log-precisions of the children are `B t` up to constants, where they are exponential in the
drivers. If `V` is a right inverse of `B`, moving the drivers along its column `j` changes that of
child `j` alone. A probe of its neck thus leaves the rest `r` of `deep_probe_error` bounded. -/
theorem neck_move_isolated {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin q) (Fin p) ℝ)
    (hBV : B * V = 1) (t : Fin q → ℝ) (r : ℝ) (j : Fin p) :
    B *ᵥ (t + r • V.col j) = B *ᵥ t + r • Pi.single j 1 := by
  sorry

/-! ## 6. A floor plus an exponential -/

/-- Log-scale of a child with precision `exp κ + exp u`. -/
def logScale (κ u : ℝ) : ℝ := -(1 / 2) * Real.log (Real.exp κ + Real.exp u)

/-- The scale is the inverse root of the precision. -/
theorem exp_logScale_sq (κ u : ℝ) :
    Real.exp (logScale κ u) ^ 2 * (Real.exp κ + Real.exp u) = 1 := by
  sorry

/-- Share of the exponential in the precision. -/
def share (κ u : ℝ) : ℝ := Real.exp u / (Real.exp κ + Real.exp u)

theorem share_mem (κ u : ℝ) : 0 < share κ u ∧ share κ u < 1 := by
  sorry

theorem hasDerivAt_logScale (κ u : ℝ) :
    HasDerivAt (logScale κ) (-(1 / 2) * share κ u) u := by
  sorry

/-- However far a trajectory runs, the floor bounds the scale by its own. -/
theorem scale_le_floor (κ u : ℝ) : Real.exp (logScale κ u) ≤ Real.exp (-κ / 2) := by
  sorry

/-- Log-scales change at most half as fast as the exponent. -/
theorem logScale_lipschitz (κ u v : ℝ) : |logScale κ u - logScale κ v| ≤ |u - v| / 2 := by
  sorry

/-- Derivative of the transported log-density along `(δy, δt)`: the gradient `g` of the target at
the image point, pulled back, plus the derivative of the log-determinant. -/
theorem hasDerivAt_pullback (A : Frame d p q) (φ : (Fin q → ℝ) → Fin p → ℝ) (μ : Fin d → ℝ)
    (m : Fin p → ℝ) (y δy : Fin p → ℝ) (t δt : Fin q → ℝ) (φ' : Fin p → ℝ)
    (hφ : ∀ j, HasDerivAt (fun r : ℝ => φ (t + r • δt) j) (φ' j) 0)
    (l : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) →L[ℝ] ℝ) (hl : HasFDerivAt l g (fwd A φ μ m (y, t))) :
    HasDerivAt (fun r : ℝ => l (fwd A φ μ m (y + r • δy, t + r • δt)) + ∑ j, φ (t + r • δt) j)
      (g (A.D *ᵥ (fun j => Real.exp (φ t j) * (δy j + φ' j * y j)) + A.G *ᵥ δt) +
        ∑ j, φ' j) 0 := by
  sorry

end Cascade.Transforms.ChildFunnels

import Cascade.Transforms.StructuralPassAndContractV06
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cascade v0.6.3 — invariants behind the lifter, scout and warmup fixes

Each section states the property that one part of the Rust implementation relies on.

1. **Composed affine peel** (`numenomics-ir::stan_mir::AffinePeel::after`): consecutive leading
   maps compose to one affine map with inverse `A₁⁻¹ A₂⁻¹` and additive log-determinants.
2. **Additive target splitting** (`stan_mir::additive_summands`, `Exec::target_additive`): the
   signed summands of a scalar sum evaluate to that sum, and separating the opaque ones from the
   liftable ones preserves the log-density under every change of variables.
3. **Scale-equivariant metric** (`numenomics-algo::nuts::shrink_inv_mass`): the shrunken Fisher
   geometric mean commutes with rescaling a coordinate, and a clamp to fixed bounds does not.
4. **Funnel log-scale identity**: position and score determine the local log-scale of a
   conditionally Gaussian block exactly, at every single point.
5. **Separating-hyperplane barrier** (`v06::scout`): every continuous path between two modes meets
   any hyperplane that separates them, so the supremum of the log-density over the hyperplane
   bounds the best saddle between the modes from above.
6. **Divergence escalation gate** (`numenomics-kernels::v06_schedule::v06_divergences_escalate`):
   the expensive WALNUTS policy is switched on by three divergences, or by a nonzero count at a
   rate of at least 1%, so one stray warmup divergence in a long run does not switch it on.
7. **Subspace funnel** (`v06::subspace_funnel::SubspaceFunnel`): rescaling orthonormal children by
   a function of an orthogonal driver is a bijection with log-determinant `r φ`.
8. **Child equation** (`subspace_funnel::Pairs`, `shared_log_scale`): a direction whose density is
   Gaussian given the rest satisfies one equation between position and score at every point and in
   every affine frame, no child satisfies it with the scale of another driver, and its best
   solution is a canonical correlation. Explained variance alone cannot tell two drivers apart.
9. **Curvature mass** (`v06::scout::laplace_log_mass`): central gradient differences of any step
   recover the Hessian of a quadratic, so the Laplace mass of a Gaussian mode is exact.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.PrincipledFixesV063

/-! ## 1. Composed affine peel -/

/-- The affine map `z ↦ A z + b`. -/
def affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b z : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ z + b

/-- The inverse of the composed peel as implemented: `w ↦ A₁⁻¹ (A₂⁻¹ (w - b₂) - b₁)`. -/
def affineCompInv {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ) :
    Fin n → ℝ :=
  A₁⁻¹ *ᵥ (A₂⁻¹ *ᵥ (w - b₂) - b₁)

/-- `(A₂, b₂) ∘ (A₁, b₁) = (A₂ A₁, A₂ b₁ + b₂)`. -/
theorem affine_comp {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ z : Fin n → ℝ) :
    affine A₂ b₂ (affine A₁ b₁ z) = affine (A₂ * A₁) (A₂ *ᵥ b₁ + b₂) z := by
  simp only [affine, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The nested inverse agrees with the single composed inverse `(A₁⁻¹ A₂⁻¹) (w - b)`. -/
theorem affineCompInv_eq {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₂ : IsUnit A₂.det) :
    affineCompInv A₁ A₂ b₁ b₂ w = (A₁⁻¹ * A₂⁻¹) *ᵥ (w - (A₂ *ᵥ b₁ + b₂)) := by
  have hb : A₂⁻¹ *ᵥ (A₂ *ᵥ b₁) = b₁ := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h₂, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, affineCompInv]
  congr 1
  rw [show w - (A₂ *ᵥ b₁ + b₂) = (w - b₂) - A₂ *ᵥ b₁ by abel,
    Matrix.mulVec_sub A₂⁻¹ (w - b₂), hb]

/-- Exact left inverse of the composed peel. -/
theorem affineComp_left_inv {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ z : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    affineCompInv A₁ A₂ b₁ b₂ (affine A₂ b₂ (affine A₁ b₁ z)) = z := by
  simp only [affineCompInv, affine, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ h₁, Matrix.nonsing_inv_mul _ h₂, Matrix.one_mulVec]

/-- Exact right inverse of the composed peel. -/
theorem affineComp_right_inv {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    affine A₂ b₂ (affine A₁ b₁ (affineCompInv A₁ A₂ b₁ b₂ w)) = w := by
  simp only [affineCompInv, affine, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h₁,
    Matrix.mul_nonsing_inv _ h₂, Matrix.one_mulVec, sub_add_cancel]

/-- The composed peel is a bijection. -/
theorem affineComp_bijective {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    Function.Bijective fun z => affine A₂ b₂ (affine A₁ b₁ z) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨affineCompInv A₁ A₂ b₁ b₂, fun z => affineComp_left_inv A₁ A₂ b₁ b₂ z h₁ h₂,
      fun w => affineComp_right_inv A₁ A₂ b₁ b₂ w h₁ h₂⟩

/-- Log-determinants add: `log |det (A₂ A₁)| = log |det A₂| + log |det A₁|`. -/
theorem affineComp_logAbsDet {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) :
    Real.log |(A₂ * A₁).det| = Real.log |A₂.det| + Real.log |A₁.det| := by
  rw [Matrix.det_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr h₂) (abs_ne_zero.mpr h₁)]

/-- Pushing `log p_Z` through both maps one after the other gives the same log-density as the
composed map with the composed log-determinant. -/
theorem affineComp_logDensity {n : ℕ} (logP : (Fin n → ℝ) → ℝ)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) :
    (logP (affineCompInv A₁ A₂ b₁ b₂ w) - Real.log |A₁.det|) - Real.log |A₂.det| =
      logP ((A₁⁻¹ * A₂⁻¹) *ᵥ (w - (A₂ *ᵥ b₁ + b₂))) - Real.log |(A₂ * A₁).det| := by
  rw [affineCompInv_eq A₁ A₂ b₁ b₂ w (isUnit_iff_ne_zero.mpr h₂),
    affineComp_logAbsDet A₁ A₂ h₁ h₂]
  ring

/-! ## 2. Additive target splitting -/

/-- A scalar `target +=` expression seen through its top-level signs. -/
inductive SumExpr (X : Type*) where
  /-- A summand that is not itself a sum. -/
  | term (f : X → ℝ)
  /-- `a + b` -/
  | add (a b : SumExpr X)
  /-- `a - b` -/
  | sub (a b : SumExpr X)
  /-- `- a` -/
  | neg (a : SumExpr X)

namespace SumExpr

variable {X : Type*}

/-- Value of the expression at `x`. -/
def eval : SumExpr X → X → ℝ
  | term f, x => f x
  | add a b, x => a.eval x + b.eval x
  | sub a b, x => a.eval x - b.eval x
  | neg a, x => -a.eval x

/-- Left-to-right `(negated, summand)` list, as computed by `additive_summands`. -/
def summands : Bool → SumExpr X → List (Bool × (X → ℝ))
  | s, term f => [(s, f)]
  | s, add a b => a.summands s ++ b.summands s
  | s, sub a b => a.summands s ++ b.summands (!s)
  | s, neg a => a.summands (!s)

end SumExpr

/-- Value of a signed summand. -/
def signedValue {X : Type*} (x : X) (t : Bool × (X → ℝ)) : ℝ :=
  if t.1 then -t.2 x else t.2 x

/-- Flattening keeps every sign: the signed summands add up to the (negated) expression. -/
theorem summands_sum {X : Type*} (e : SumExpr X) (s : Bool) (x : X) :
    ((e.summands s).map (signedValue x)).sum = if s then -e.eval x else e.eval x := by
  induction e generalizing s with
  | term f => simp [SumExpr.summands, SumExpr.eval, signedValue]
  | add a b iha ihb =>
    cases s <;> simp [SumExpr.summands, SumExpr.eval, iha, ihb, add_comm]
  | sub a b iha ihb =>
    cases s <;> simp [SumExpr.summands, SumExpr.eval, iha, ihb] <;> ring
  | neg a ih => cases s <;> simp [SumExpr.summands, SumExpr.eval, ih]

/-- Separating the liftable summands from the opaque ones keeps the total. -/
theorem split_sum {α : Type*} (p : α → Bool) (v : α → ℝ) (l : List α) :
    ((l.filter p).map v).sum + ((l.filter fun a => !p a).map v).sum = (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h, ← ih] <;> ring

/-- Structured part plus opaque part is the original target, pulled back through any map `T`
with any log-Jacobian `J`. -/
theorem split_target_pullback {X W : Type*} (e : SumExpr X) (liftable : Bool × (X → ℝ) → Bool)
    (T : W → X) (J : W → ℝ) (w : W) :
    (((e.summands false).filter liftable).map (signedValue (T w))).sum +
        (((e.summands false).filter fun t => !liftable t).map (signedValue (T w))).sum + J w =
      e.eval (T w) + J w := by
  rw [split_sum, summands_sum]
  simp

/-! ## 3. Scale-equivariant metric adaptation -/

/-- Fisher geometric mean `√(v_z / v_g)`, shrunk in log space toward the incumbent `m₀`. -/
def shrinkInvMass (w m₀ vz vg : ℝ) : ℝ :=
  Real.exp (w * (1 / 2 * (Real.log vz - Real.log vg)) + (1 - w) * Real.log m₀)

/-- Measuring a coordinate in units `c` times smaller multiplies positions by `c` and scores by
`c⁻¹`, hence variances by `c²` and `(c²)⁻¹`. On the unclamped domain, the fitted inverse mass
follows exactly. -/
theorem shrinkInvMass_equivariant (w m₀ vz vg k : ℝ) (hk : 0 < k) (hm : 0 < m₀) (hz : 0 < vz)
    (hg : 0 < vg) :
    shrinkInvMass w (k * m₀) (k * vz) (vg / k) = k * shrinkInvMass w m₀ vz vg := by
  unfold shrinkInvMass
  rw [Real.log_mul hk.ne' hm.ne', Real.log_mul hk.ne' hz.ne', Real.log_div hg.ne' hk.ne']
  have h (x : ℝ) : k * Real.exp x = Real.exp (Real.log k + x) := by
    rw [Real.exp_add, Real.exp_log hk]
  rw [h]
  congr 1
  ring

/-- The fit is exact for a Gaussian coordinate (`v_g = 1 / v_z`) already at its fixed point. -/
theorem shrinkInvMass_gaussian_fixedPoint (w v : ℝ) (hv : 0 < v) :
    shrinkInvMass w v v v⁻¹ = v := by
  unfold shrinkInvMass
  rw [Real.log_inv, show w * (1 / 2 * (Real.log v - -Real.log v)) + (1 - w) * Real.log v =
    Real.log v by ring, Real.exp_log hv]

/-- A clamp to fixed positive bounds is never scale equivariant: some rescaling breaks it. This
is the v0.6.2 defect, where variances were clamped to `[10⁻³, 10³]`. -/
theorem clamp_not_equivariant (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∃ k v : ℝ, 0 < k ∧ 0 < v ∧ max lo (min hi (k * v)) ≠ k * max lo (min hi v) := by
  refine ⟨1 / 2, lo, by norm_num, hlo, ?_⟩
  rw [min_eq_right hhi, max_self, min_eq_right (by linarith), max_eq_left (by linarith)]
  intro h
  linarith

/-! ## 4. Funnel log-scale identity -/

/-- If a block `y` is Gaussian with standard deviation `exp φ` given the drivers, its score is
`s = -exp (-2 φ) y`. Then `φ` is recovered exactly from the squared norms of `y` and `s`. -/
theorem logScale_of_score {ι : Type*} [Fintype ι] (y s : ι → ℝ) (φ : ℝ)
    (hs : ∀ i, s i = -(Real.exp (-2 * φ) * y i)) (hy : 0 < ∑ i, y i ^ 2) :
    1 / 4 * (Real.log (∑ i, y i ^ 2) - Real.log (∑ i, s i ^ 2)) = φ := by
  have h : ∑ i, s i ^ 2 = Real.exp (-4 * φ) * ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i, show (-4 : ℝ) * φ = -2 * φ + -2 * φ by ring, Real.exp_add]
    ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp]
  ring

/-- The signal is constant exactly where the block scale is constant, so a Gaussian target, whose
whitened score is `s = -y`, offers no signal to fit. -/
theorem logScale_gaussian_zero {ι : Type*} [Fintype ι] (y s : ι → ℝ) (hs : ∀ i, s i = -y i) :
    1 / 4 * (Real.log (∑ i, y i ^ 2) - Real.log (∑ i, s i ^ 2)) = 0 := by
  have h : ∑ i, s i ^ 2 = ∑ i, y i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hs i]; ring
  rw [h, sub_self, mul_zero]

/-! ## 5. Separating-hyperplane barrier -/

/-- A continuous path whose ends lie on opposite sides of `{x | ℓ x = c}` meets that set. -/
theorem path_crosses {E : Type*} [TopologicalSpace E] (ℓ : E → ℝ) (hℓ : Continuous ℓ) (c : ℝ)
    (γ : unitInterval → E) (hγ : Continuous γ) (h₀ : ℓ (γ 0) ≤ c) (h₁ : c ≤ ℓ (γ 1)) :
    ∃ t, ℓ (γ t) = c := by
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hℓ.comp hγ) ⟨0, h₀⟩ ⟨1, h₁⟩
  exact ⟨t, ht⟩

/-- If the log-density stays below `S` on a separating level set (a global upper bound over the
entire hyperplane `{x | ℓ x = c}`), then every path between the two modes drops to `S` or lower
somewhere, i.e. the barrier is at least `min(modes) - S`. Note that the finite-query ascent in
`v06::scout` estimates this upper bound heuristically rather than certifying it globally. -/
theorem barrier_lower_bound {E : Type*} [TopologicalSpace E] (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (c S : ℝ) (logp : E → ℝ) (hS : ∀ x, ℓ x = c → logp x ≤ S)
    (γ : unitInterval → E) (hγ : Continuous γ) (h₀ : ℓ (γ 0) ≤ c) (h₁ : c ≤ ℓ (γ 1)) :
    ∃ t, min (logp (γ 0)) (logp (γ 1)) - S ≤
      min (logp (γ 0)) (logp (γ 1)) - logp (γ t) := by
  obtain ⟨t, ht⟩ := path_crosses ℓ hℓ c γ hγ h₀ h₁
  exact ⟨t, by linarith [hS _ ht]⟩

/-! ## 6. Divergence escalation gate -/

/-- Escalate iff there are at least three divergences, or a nonzero number of them at a rate of at
least 1% (`divergences / transitions ≥ 1/100`, cleared of the division). Same logic and constants
as the Rust kernel, over `ℕ`; the kernel forms `divergences * 100` only when `divergences < 3`, so
its `u32` product does not wrap. -/
def divergencesEscalate (divergences transitions : ℕ) : Bool :=
  decide (3 ≤ divergences) ||
    (decide (0 < divergences) && decide (transitions ≤ divergences * 100))

/-- Complete characterization of the gate. -/
theorem divergencesEscalate_iff (d n : ℕ) :
    divergencesEscalate d n = true ↔ 3 ≤ d ∨ (0 < d ∧ n ≤ d * 100) := by
  simp [divergencesEscalate]

/-- More divergences never switch escalation off. -/
theorem divergencesEscalate_monotone (n : ℕ) :
    Monotone fun d => divergencesEscalate d n := by
  intro d d' h
  rw [Bool.le_iff_imp]
  simp only [divergencesEscalate_iff]
  omega

/-- A longer run with the same count never switches escalation on. -/
theorem divergencesEscalate_antitone (d : ℕ) : Antitone (divergencesEscalate d) := by
  intro n n' h
  rw [Bool.le_iff_imp]
  simp only [divergencesEscalate_iff]
  omega

/-- A run without divergences never escalates. -/
theorem divergencesEscalate_zero (n : ℕ) : divergencesEscalate 0 n = false := by
  simp [divergencesEscalate]

/-- One divergence in more than 100 transitions does not escalate. -/
theorem divergencesEscalate_one_of_lt (n : ℕ) (hn : 100 < n) :
    divergencesEscalate 1 n = false := by
  rw [← Bool.not_eq_true, divergencesEscalate_iff]
  omega

/-! ## 7. Subspace funnel -/

/-- The transform as implemented (`FunnelBlock::rescale`):
`y ↦ y + U ((exp φ(v ⬝ y) - 1) Uᵀ y)`, with the children in the columns of `U`. -/
def rescale {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ) (φ : ℝ → ℝ)
    (y : Fin d → ℝ) : Fin d → ℝ :=
  y + U *ᵥ ((Real.exp (φ (v ⬝ᵥ y)) - 1) • (Uᵀ *ᵥ y))

/-- A direction orthogonal to the children is unchanged, and so is the driver. -/
theorem rescale_orthogonal {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v u : Fin d → ℝ)
    (φ : ℝ → ℝ) (y : Fin d → ℝ) (hu : u ᵥ* U = 0) :
    u ⬝ᵥ rescale U v φ y = u ⬝ᵥ y := by
  rw [rescale, dotProduct_add, dotProduct_mulVec, hu, zero_dotProduct, add_zero]

/-- The children scale by `exp φ`. -/
theorem rescale_children {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (y : Fin d → ℝ) (hU : Uᵀ * U = 1) :
    Uᵀ *ᵥ rescale U v φ y = Real.exp (φ (v ⬝ᵥ y)) • (Uᵀ *ᵥ y) := by
  rw [rescale, Matrix.mulVec_add, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_smul, one_smul]
  abel

/-- Exact inverse: the same map with `-φ`. -/
theorem rescale_left_inv {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (y : Fin d → ℝ) (hU : Uᵀ * U = 1) (hv : v ᵥ* U = 0) :
    rescale U v (fun t => -φ t) (rescale U v φ y) = y := by
  have ht := rescale_orthogonal U v v φ y hv
  have hc := rescale_children U v φ y hU
  rw [rescale, ht, hc, rescale, add_assoc, ← Matrix.mulVec_add, smul_smul, ← add_smul]
  have h : Real.exp (φ (v ⬝ᵥ y)) - 1
      + (Real.exp (-φ (v ⬝ᵥ y)) - 1) * Real.exp (φ (v ⬝ᵥ y)) = 0 := by
    rw [sub_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  rw [h, zero_smul, Matrix.mulVec_zero, add_zero]

/-- The rescaling is a bijection of `ℝᵈ`. -/
theorem rescale_bijective {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (hU : Uᵀ * U = 1) (hv : v ᵥ* U = 0) :
    Function.Bijective (rescale U v φ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨rescale U v (fun t => -φ t), fun y => rescale_left_inv U v φ y hU hv, fun y => ?_⟩
  have h := rescale_left_inv U v (fun t => -φ t) y hU hv
  simpa only [neg_neg] using h

/-- Jacobian in the orthonormal coordinates (rest and driver, children): the first part passes
through, the children scale by `exp φ`, and `C` holds the derivatives along the driver. -/
def blockFunnelJacobian {m r : ℕ} (φ : ℝ) (C : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
  Matrix.fromBlocks 1 0 C (Matrix.diagonal fun _ => Real.exp φ)

/-- `ln |det| = r φ`, whatever the driver does. -/
theorem blockFunnel_logAbsDet {m r : ℕ} (φ : ℝ) (C : Matrix (Fin r) (Fin m) ℝ) :
    Real.log |(blockFunnelJacobian φ C).det| = (r : ℝ) * φ := by
  rw [blockFunnelJacobian, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_diagonal, ← Real.exp_sum, abs_of_pos (Real.exp_pos _), Real.log_exp]
  simp

/-- `dual`: if Gram-Schmidt turns the functionals in the rows of `A` into the orthogonal `T A`, then
the columns of `(T A)ᵀ T` are the directions that move one functional at a time. -/
theorem dual_of_orthonormal {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℝ)
    (h : (T * A) * (T * A)ᵀ = 1) : A * ((T * A)ᵀ * T) = 1 := by
  have h₁ : T * (A * (T * A)ᵀ) = 1 := by rwa [← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.mp h₁

/-- A frame `F` factors as `F = L Q` with `L Lᵀ = F Fᵀ`, and then `Q` is orthogonal: turning the
block directions by `Q` keeps them orthonormal (`SubspaceFunnel::from_dense`). -/
theorem frame_rotation_orthogonal {d : ℕ} (F L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (h : L * Lᵀ = F * Fᵀ) : (L⁻¹ * F) * (L⁻¹ * F)ᵀ = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, ← h, Matrix.mul_assoc L,
    ← Matrix.mul_assoc L⁻¹, Matrix.nonsing_inv_mul _ hL, Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hL, Matrix.transpose_one]

/-- The spread gate: the ratio of the scales two sds either side is `exp (4 σ)`, so it falls by a
factor of at least 2 iff the sd of the log-scale falls by at least `ln 2 / 4`. -/
theorem spread_reduction_iff (before after : ℝ) :
    2 ≤ Real.exp (4 * (before - after)) ↔ Real.log 2 / 4 ≤ before - after := by
  rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- A direction whose scales span less than the gate cannot pass it, whatever the driver, so
directions of constant scale can be left out of the search. -/
theorem flat_cannot_pass (gate before after : ℝ) (ha : 0 ≤ after)
    (h : Real.exp (4 * before) < gate) : Real.exp (4 * (before - after)) < gate :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) h

/-! ## 8. Child equation -/

/-- Score of a child. Let `p x = a ⬝ x + c` read the child in units of its innovation, and let
moving by `t b` change `p` by `t` and leave the log-scale `φ` and the rest `g` of the log-density
alone. Then the score along `b` is `-exp (-2φ) p`. The center may depend on everything else:
that is part of `a` and `c`. -/
theorem childEquation_score {E : Type*} [AddCommGroup E] [Module ℝ E] (g φ p : E → ℝ) (x b : E)
    (hg : ∀ t : ℝ, g (x + t • b) = g x) (hφ : ∀ t : ℝ, φ (x + t • b) = φ x)
    (hp : ∀ t : ℝ, p (x + t • b) = p x + t) :
    HasDerivAt
      (fun t : ℝ => g (x + t • b) - Real.exp (-2 * φ (x + t • b)) * p (x + t • b) ^ 2 / 2)
      (-(Real.exp (-2 * φ x) * p x)) 0 := by
  simp only [hg, hφ, hp]
  have h : HasDerivAt (fun t : ℝ => (p x + t) ^ 2) (2 * p x) 0 := by
    have h₀ : HasDerivAt (fun t : ℝ => p x + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p x)
    have h₁ := h₀.fun_pow 2
    norm_num at h₁
    exact h₁
  have h' := ((h.const_mul (Real.exp (-2 * φ x))).div_const 2).const_sub (g x)
  convert h' using 1
  ring

/-- The equation that `Pairs` solves, for the score of `childEquation_score`. -/
theorem childEquation_exact (φ p : ℝ) :
    Real.exp (-φ) * p + Real.exp φ * -(Real.exp (-2 * φ) * p) = 0 := by
  have h : Real.exp φ * Real.exp (-2 * φ) = Real.exp (-φ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_neg, ← mul_assoc, h, add_neg_cancel]

/-- With a proposed log-scale `h` in place of `φ`, and any units `α, β > 0` of the pair, the
equation holds at a draw with innovation `ε ≠ 0` iff `h - φ` equals a constant fixed by the
units. The scale of another driver fails as soon as two draws disagree on `h - φ`. -/
theorem childEquation_residual (α β φ h ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : ε ≠ 0) :
    Real.exp (-h) * (α * (Real.exp φ * ε)) + Real.exp h * (β * -(Real.exp (-φ) * ε)) = 0
      ↔ h - φ = Real.log (α / β) / 2 := by
  have e₁ : Real.exp (-h) * Real.exp φ = Real.exp (-(h - φ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e₂ : Real.exp h * Real.exp (-φ) = Real.exp (h - φ) := by
    rw [← Real.exp_add]; congr 1
  have e₃ : Real.exp (-(h - φ)) * Real.exp (2 * (h - φ)) = Real.exp (h - φ) := by
    rw [← Real.exp_add]; congr 1; ring
  have key : Real.exp (-h) * (α * (Real.exp φ * ε)) + Real.exp h * (β * -(Real.exp (-φ) * ε))
      = ε * Real.exp (-(h - φ)) * (α - β * Real.exp (2 * (h - φ))) := by
    calc _ = ε * (α * (Real.exp (-h) * Real.exp φ) - β * (Real.exp h * Real.exp (-φ))) := by ring
      _ = _ := by rw [e₁, e₂, ← e₃]; ring
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero hε (Real.exp_ne_zero _)), sub_eq_zero]
  constructor
  · intro he
    have hd : α / β = Real.exp (2 * (h - φ)) := by rw [he, mul_div_cancel_left₀ _ hβ.ne']
    rw [hd, Real.log_exp]
    ring
  · intro he
    rw [he, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (div_pos hα hβ),
      mul_div_cancel₀ _ hβ.ne']

/-- Positive weights on the draws keep the exact solutions and add none. -/
theorem childEquation_weight (w l m : ℝ) (hw : 0 < w) : w * l + w * m = 0 ↔ l + m = 0 := by
  rw [← mul_add, mul_eq_zero, or_iff_right hw.ne']

/-- For sides of unit length the squared residual is `2 (1 - ρ)`, with `ρ` the correlation of one
side with minus the other: the best pair is the first canonical pair. -/
theorem residual_eq_correlation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l m : E) (hl : ‖l‖ = 1) (hm : ‖m‖ = 1) : ‖l + m‖ ^ 2 = 2 * (1 - inner ℝ l (-m)) := by
  rw [norm_add_sq_real, hl, hm, inner_neg_right]
  ring

/-- Why the explained variance does not separate drivers. For two uncorrelated log-scales of equal
variance (`‖·‖²`), their average explains half the variance of either. Summed over the children of
both, that is as much as either driver explains on its own. -/
theorem blend_explains_both {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ₁ φ₂ : E) (h : inner ℝ φ₁ φ₂ = 0) (heq : ‖φ₁‖ = ‖φ₂‖) :
    ‖φ₁‖ ^ 2 - ‖φ₁ - (1 / 2 : ℝ) • (φ₁ + φ₂)‖ ^ 2 = ‖φ₁‖ ^ 2 / 2
      ∧ ‖φ₂‖ ^ 2 - ‖φ₂ - (1 / 2 : ℝ) • (φ₁ + φ₂)‖ ^ 2 = ‖φ₁‖ ^ 2 / 2 := by
  have e₁ : φ₁ - (1 / 2 : ℝ) • (φ₁ + φ₂) = (1 / 2 : ℝ) • (φ₁ - φ₂) := by module
  have e₂ : φ₂ - (1 / 2 : ℝ) • (φ₁ + φ₂) = (1 / 2 : ℝ) • (φ₂ - φ₁) := by module
  have h' : inner ℝ φ₂ φ₁ = 0 := by rwa [real_inner_comm]
  rw [e₁, e₂, norm_smul, norm_smul, mul_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real, h, h',
    ← heq, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  constructor <;> ring

/-! ## 9. Curvature mass -/

/-- For the gradient `-H (x - m)` of a Gaussian log-density, the central difference with any step
`h ≠ 0` is column `i` of the precision `H`. -/
theorem central_difference_exact {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (m x : Fin d → ℝ)
    (i : Fin d) (h : ℝ) (hh : h ≠ 0) :
    (2 * h)⁻¹ • (-(H *ᵥ (x - Pi.single i h - m)) - -(H *ᵥ (x + Pi.single i h - m)))
      = H.col i := by
  have : -(H *ᵥ (x - Pi.single i h - m)) - -(H *ᵥ (x + Pi.single i h - m))
      = H *ᵥ ((2 * h) • Pi.single i (1 : ℝ)) := by
    rw [neg_sub_neg, ← Matrix.mulVec_sub]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      simp
      ring
    · simp [hj]
  rw [this, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (by simpa using hh), one_smul,
    Matrix.mulVec_single_one]

end Cascade.Transforms.PrincipledFixesV063

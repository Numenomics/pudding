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
Statement-only comparator challenge for `Cascade.Transforms.PrincipledFixesV063`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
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
  sorry

/-- The nested inverse agrees with the single composed inverse `(A₁⁻¹ A₂⁻¹) (w - b)`. -/
theorem affineCompInv_eq {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₂ : IsUnit A₂.det) :
    affineCompInv A₁ A₂ b₁ b₂ w = (A₁⁻¹ * A₂⁻¹) *ᵥ (w - (A₂ *ᵥ b₁ + b₂)) := by
  sorry

/-- Exact left inverse of the composed peel. -/
theorem affineComp_left_inv {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ z : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    affineCompInv A₁ A₂ b₁ b₂ (affine A₂ b₂ (affine A₁ b₁ z)) = z := by
  sorry

/-- Exact right inverse of the composed peel. -/
theorem affineComp_right_inv {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    affine A₂ b₂ (affine A₁ b₁ (affineCompInv A₁ A₂ b₁ b₂ w)) = w := by
  sorry

/-- The composed peel is a bijection. -/
theorem affineComp_bijective {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    Function.Bijective fun z => affine A₂ b₂ (affine A₁ b₁ z) := by
  sorry

/-- Log-determinants add: `log |det (A₂ A₁)| = log |det A₂| + log |det A₁|`. -/
theorem affineComp_logAbsDet {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) :
    Real.log |(A₂ * A₁).det| = Real.log |A₂.det| + Real.log |A₁.det| := by
  sorry

/-- Pushing `log p_Z` through both maps one after the other gives the same log-density as the
composed map with the composed log-determinant. -/
theorem affineComp_logDensity {n : ℕ} (logP : (Fin n → ℝ) → ℝ)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ w : Fin n → ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) :
    (logP (affineCompInv A₁ A₂ b₁ b₂ w) - Real.log |A₁.det|) - Real.log |A₂.det| =
      logP ((A₁⁻¹ * A₂⁻¹) *ᵥ (w - (A₂ *ᵥ b₁ + b₂))) - Real.log |(A₂ * A₁).det| := by
  sorry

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
  sorry

/-- Separating the liftable summands from the opaque ones keeps the total. -/
theorem split_sum {α : Type*} (p : α → Bool) (v : α → ℝ) (l : List α) :
    ((l.filter p).map v).sum + ((l.filter fun a => !p a).map v).sum = (l.map v).sum := by
  sorry

/-- Structured part plus opaque part is the original target, pulled back through any map `T`
with any log-Jacobian `J`. -/
theorem split_target_pullback {X W : Type*} (e : SumExpr X) (liftable : Bool × (X → ℝ) → Bool)
    (T : W → X) (J : W → ℝ) (w : W) :
    (((e.summands false).filter liftable).map (signedValue (T w))).sum +
        (((e.summands false).filter fun t => !liftable t).map (signedValue (T w))).sum + J w =
      e.eval (T w) + J w := by
  sorry

/-! ## 3. Scale-equivariant metric adaptation -/

/-- Fisher geometric mean `√(v_z / v_g)`, shrunk in log space toward the incumbent `m₀`. -/
def shrinkInvMass (w m₀ vz vg : ℝ) : ℝ :=
  Real.exp (w * (1 / 2 * (Real.log vz - Real.log vg)) + (1 - w) * Real.log m₀)

/-- Measuring a coordinate in units `c` times smaller multiplies positions by `c` and scores by
`c⁻¹`, hence variances by `c²` and `(c²)⁻¹`. The fitted inverse mass follows exactly. -/
theorem shrinkInvMass_equivariant (w m₀ vz vg k : ℝ) (hk : 0 < k) (hm : 0 < m₀) (hz : 0 < vz)
    (hg : 0 < vg) :
    shrinkInvMass w (k * m₀) (k * vz) (vg / k) = k * shrinkInvMass w m₀ vz vg := by
  sorry

/-- The fit is exact for a Gaussian coordinate (`v_g = 1 / v_z`) already at its fixed point. -/
theorem shrinkInvMass_gaussian_fixedPoint (w v : ℝ) (hv : 0 < v) :
    shrinkInvMass w v v v⁻¹ = v := by
  sorry

/-- A clamp to fixed positive bounds is never scale equivariant: some rescaling breaks it. This
is the v0.6.2 defect, where variances were clamped to `[10⁻³, 10³]`. -/
theorem clamp_not_equivariant (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo ≤ hi) :
    ∃ k v : ℝ, 0 < k ∧ 0 < v ∧ max lo (min hi (k * v)) ≠ k * max lo (min hi v) := by
  sorry

/-! ## 4. Funnel log-scale identity -/

/-- If a block `y` is Gaussian with standard deviation `exp φ` given the drivers, its score is
`s = -exp (-2 φ) y`. Then `φ` is recovered exactly from the squared norms of `y` and `s`. -/
theorem logScale_of_score {ι : Type*} [Fintype ι] (y s : ι → ℝ) (φ : ℝ)
    (hs : ∀ i, s i = -(Real.exp (-2 * φ) * y i)) (hy : 0 < ∑ i, y i ^ 2) :
    1 / 4 * (Real.log (∑ i, y i ^ 2) - Real.log (∑ i, s i ^ 2)) = φ := by
  sorry

/-- The signal is constant exactly where the block scale is constant, so a Gaussian target, whose
whitened score is `s = -y`, offers no signal to fit. -/
theorem logScale_gaussian_zero {ι : Type*} [Fintype ι] (y s : ι → ℝ) (hs : ∀ i, s i = -y i) :
    1 / 4 * (Real.log (∑ i, y i ^ 2) - Real.log (∑ i, s i ^ 2)) = 0 := by
  sorry

/-! ## 5. Separating-hyperplane barrier -/

/-- A continuous path whose ends lie on opposite sides of `{x | ℓ x = c}` meets that set. -/
theorem path_crosses {E : Type*} [TopologicalSpace E] (ℓ : E → ℝ) (hℓ : Continuous ℓ) (c : ℝ)
    (γ : unitInterval → E) (hγ : Continuous γ) (h₀ : ℓ (γ 0) ≤ c) (h₁ : c ≤ ℓ (γ 1)) :
    ∃ t, ℓ (γ t) = c := by
  sorry

/-- If the log-density stays below `S` on a separating level set, then every path between the
two modes drops to `S` or lower somewhere, i.e. the barrier is at least `min(modes) - S`. -/
theorem barrier_lower_bound {E : Type*} [TopologicalSpace E] (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (c S : ℝ) (logp : E → ℝ) (hS : ∀ x, ℓ x = c → logp x ≤ S)
    (γ : unitInterval → E) (hγ : Continuous γ) (h₀ : ℓ (γ 0) ≤ c) (h₁ : c ≤ ℓ (γ 1)) :
    ∃ t, min (logp (γ 0)) (logp (γ 1)) - S ≤
      min (logp (γ 0)) (logp (γ 1)) - logp (γ t) := by
  sorry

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
  sorry

/-- More divergences never switch escalation off. -/
theorem divergencesEscalate_monotone (n : ℕ) :
    Monotone fun d => divergencesEscalate d n := by
  sorry

/-- A longer run with the same count never switches escalation on. -/
theorem divergencesEscalate_antitone (d : ℕ) : Antitone (divergencesEscalate d) := by
  sorry

/-- A run without divergences never escalates. -/
theorem divergencesEscalate_zero (n : ℕ) : divergencesEscalate 0 n = false := by
  sorry

/-- One divergence in more than 100 transitions does not escalate. -/
theorem divergencesEscalate_one_of_lt (n : ℕ) (hn : 100 < n) :
    divergencesEscalate 1 n = false := by
  sorry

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
  sorry

/-- The children scale by `exp φ`. -/
theorem rescale_children {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (y : Fin d → ℝ) (hU : Uᵀ * U = 1) :
    Uᵀ *ᵥ rescale U v φ y = Real.exp (φ (v ⬝ᵥ y)) • (Uᵀ *ᵥ y) := by
  sorry

/-- Exact inverse: the same map with `-φ`. -/
theorem rescale_left_inv {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (y : Fin d → ℝ) (hU : Uᵀ * U = 1) (hv : v ᵥ* U = 0) :
    rescale U v (fun t => -φ t) (rescale U v φ y) = y := by
  sorry

/-- The rescaling is a bijection of `ℝᵈ`. -/
theorem rescale_bijective {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ)
    (φ : ℝ → ℝ) (hU : Uᵀ * U = 1) (hv : v ᵥ* U = 0) :
    Function.Bijective (rescale U v φ) := by
  sorry

/-- Jacobian in the orthonormal coordinates (rest and driver, children): the first part passes
through, the children scale by `exp φ`, and `C` holds the derivatives along the driver. -/
def blockFunnelJacobian {m r : ℕ} (φ : ℝ) (C : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ :=
  Matrix.fromBlocks 1 0 C (Matrix.diagonal fun _ => Real.exp φ)

/-- `ln |det| = r φ`, whatever the driver does. -/
theorem blockFunnel_logAbsDet {m r : ℕ} (φ : ℝ) (C : Matrix (Fin r) (Fin m) ℝ) :
    Real.log |(blockFunnelJacobian φ C).det| = (r : ℝ) * φ := by
  sorry

/-- `dual`: if Gram-Schmidt turns the functionals in the rows of `A` into the orthogonal `T A`, then
the columns of `(T A)ᵀ T` are the directions that move one functional at a time. -/
theorem dual_of_orthonormal {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℝ)
    (h : (T * A) * (T * A)ᵀ = 1) : A * ((T * A)ᵀ * T) = 1 := by
  sorry

/-- A frame `F` factors as `F = L Q` with `L Lᵀ = F Fᵀ`, and then `Q` is orthogonal: turning the
block directions by `Q` keeps them orthonormal (`SubspaceFunnel::from_dense`). -/
theorem frame_rotation_orthogonal {d : ℕ} (F L : Matrix (Fin d) (Fin d) ℝ) (hL : IsUnit L.det)
    (h : L * Lᵀ = F * Fᵀ) : (L⁻¹ * F) * (L⁻¹ * F)ᵀ = 1 := by
  sorry

/-- The spread gate: the ratio of the scales two sds either side is `exp (4 σ)`, so it falls by a
factor of at least 2 iff the sd of the log-scale falls by at least `ln 2 / 4`. -/
theorem spread_reduction_iff (before after : ℝ) :
    2 ≤ Real.exp (4 * (before - after)) ↔ Real.log 2 / 4 ≤ before - after := by
  sorry

/-- A direction whose scales span less than the gate cannot pass it, whatever the driver, so
directions of constant scale can be left out of the search. -/
theorem flat_cannot_pass (gate before after : ℝ) (ha : 0 ≤ after)
    (h : Real.exp (4 * before) < gate) : Real.exp (4 * (before - after)) < gate := by
  sorry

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
  sorry

/-- The equation that `Pairs` solves, for the score of `childEquation_score`. -/
theorem childEquation_exact (φ p : ℝ) :
    Real.exp (-φ) * p + Real.exp φ * -(Real.exp (-2 * φ) * p) = 0 := by
  sorry

/-- With a proposed log-scale `h` in place of `φ`, and any units `α, β > 0` of the pair, the
equation holds at a draw with innovation `ε ≠ 0` iff `h - φ` equals a constant fixed by the
units. The scale of another driver fails as soon as two draws disagree on `h - φ`. -/
theorem childEquation_residual (α β φ h ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : ε ≠ 0) :
    Real.exp (-h) * (α * (Real.exp φ * ε)) + Real.exp h * (β * -(Real.exp (-φ) * ε)) = 0
      ↔ h - φ = Real.log (α / β) / 2 := by
  sorry

/-- Positive weights on the draws keep the exact solutions and add none. -/
theorem childEquation_weight (w l m : ℝ) (hw : 0 < w) : w * l + w * m = 0 ↔ l + m = 0 := by
  sorry

/-- For sides of unit length the squared residual is `2 (1 - ρ)`, with `ρ` the correlation of one
side with minus the other: the best pair is the first canonical pair. -/
theorem residual_eq_correlation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l m : E) (hl : ‖l‖ = 1) (hm : ‖m‖ = 1) : ‖l + m‖ ^ 2 = 2 * (1 - inner ℝ l (-m)) := by
  sorry

/-- Why the explained variance does not separate drivers. For two uncorrelated log-scales of equal
variance (`‖·‖²`), their average explains half the variance of either. Summed over the children of
both, that is as much as either driver explains on its own. -/
theorem blend_explains_both {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ₁ φ₂ : E) (h : inner ℝ φ₁ φ₂ = 0) (heq : ‖φ₁‖ = ‖φ₂‖) :
    ‖φ₁‖ ^ 2 - ‖φ₁ - (1 / 2 : ℝ) • (φ₁ + φ₂)‖ ^ 2 = ‖φ₁‖ ^ 2 / 2
      ∧ ‖φ₂‖ ^ 2 - ‖φ₂ - (1 / 2 : ℝ) • (φ₁ + φ₂)‖ ^ 2 = ‖φ₁‖ ^ 2 / 2 := by
  sorry

/-! ## 9. Curvature mass -/

/-- For the gradient `-H (x - m)` of a Gaussian log-density, the central difference with any step
`h ≠ 0` is column `i` of the precision `H`. -/
theorem central_difference_exact {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (m x : Fin d → ℝ)
    (i : Fin d) (h : ℝ) (hh : h ≠ 0) :
    (2 * h)⁻¹ • (-(H *ᵥ (x - Pi.single i h - m)) - -(H *ᵥ (x + Pi.single i h - m)))
      = H.col i := by
  sorry

end Cascade.Transforms.PrincipledFixesV063

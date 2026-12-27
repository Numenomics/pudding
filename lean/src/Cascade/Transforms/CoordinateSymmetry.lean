import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic

/-!
# Signed permutations of the coordinates that preserve a density

Relabelling the hidden units of a neural network, or flipping the signs of the weights into and
out of a `tanh` unit, gives other weights for the same function and the same prior density. Every
solution of such a posterior has many copies, and chains in different copies look like chains in
different basins. Cascade finds these symmetries from gradients, warms up in one copy, and
spreads the draws over all copies afterwards
(`numenomics-cascade/src/cascade/v06/coordinate_symmetry.rs`). This file proves what that rests on.

1. **The search looks in the right place.** Gradients move with a symmetry (`partial_signedPerm`),
   so at a point it fixes, coordinates that it exchanges have gradients equal up to its sign
   (`partial_fixed`). Splitting coordinates by gradient hence never separates two that a symmetry
   exchanges. Every step of the search commutes with the symmetry (`refine_equivariant`,
   `refine_iterate_equivariant`), and once all coordinates differ, two runs that a symmetry relates
   determine it (`leaf_determines`).
2. **What the search returns is checked.** A candidate has to reproduce the density at random
   points. If the density is analytic and the candidate is not a symmetry, almost every point of a
   line through one counterexample is a counterexample (`false_candidate_exposed`).
   That is a statement about real numbers. In floating point a term that is small enough vanishes,
   so the code checks inside every basin that it knows, and the final draws too. A symmetry that
   fails for a share `p` of the posterior passes a check of `n` independent draws so seldom that
   the mass it could misplace is below `1 / (n + 1)` on average (`audit_damage_le`).
3. **Spreading draws is harmless.** A symmetry preserves the posterior (`posterior_invariant`), and so
   does one that is drawn without regard to the point, from any law on any set of symmetries
   (`randomize_law`). A search that misses some of them therefore costs efficiency, not
   correctness.
4. **What spreading draws restores.** A uniform choice from the group turns the law of the draws
   into the posterior if and only if the two agree on every set that no symmetry changes
   (`spread_restores_iff`). So it repairs any imbalance between copies, and none between basins that
   are no copies of each other: their masses have to be right before. The choice has to come from a
   group. Products of the symmetries found are one as soon as no generator leads out of them
   (`closed_products_are_group`), and a uniform choice on each level is a uniform choice from it
   (`sum_over_levels`). The integer choice of the code is off by less than `2⁻³²` per element, which
   moves no probability by more than the sum of these errors (`nearly_uniform_choice`).
5. **Copies count when basins are weighed.** The copies of a basin that `n` symmetries leave in place
   hold at most `|G| / n` times its mass (`orbit_mass_le`). Those symmetries can be counted level by
   level through cosets (`card_kept_eq`), and one that is overlooked makes the count of copies err
   upwards. The rule that drops a basin stays sound if that count goes into the upper bound on the
   basin (`drop_orbit`) and not into the lower bound on the whole (`lower_shift_unsound`).
6. **Why chains should share a copy.** The spread of chains pooled over copies is the spread within
   a copy plus that of the copies (`pooled_spread`), so a metric fitted to them fits none. The
   largest overlap with a reference is the least distance to it (`align_minimises_distance`).
7. **Symmetry-invariant metrics.** If a frozen inverse mass matrix `M` is `G`-invariant
   (`Q M Qᵀ = M` for orthogonal `Q`), then the preconditioned Hessian across symmetry copies is
   orthogonally similar (`invariant_metric_precond_similar`) and the quadratic form / kinetic
   energy is exact across copies (`invariant_metric_quadForm`). Averaging any positive-definite
   matrix over the group (`reynoldsAvg`) preserves strict positive definiteness
   (`reynolds_average_posDef`) and yields a `G`-invariant metric (`reynolds_average_invariant`).
8. **Generator-BFS Reynolds projection, deadline fallback, and origin-fixed IMH-first soundness.**
   For any generating set `S` of a finite group `G = ⟨S⟩` acting on a set `α`, forward reachability
   by single steps from `S` equals the full `G`-orbit (`genStep_reflTransGen_iff_orbit`). Applied to
   signed index pairs `(i, j, ±1)`, averaging `M` over generator-BFS orbits equals the exact
   Reynolds average `reynoldsAvg` (`reynolds_signed_pair_zero_of_flip`,
   `reynolds_signed_pair_orbit_avg`) and therefore preserves strict SPD and `G`-invariance.
   Aborting symmetry discovery on a deadline (returning the trivial subgroup `⊥`) leaves spreading
   as the identity (`trivial_spread_eq_id`, `subgroup_spread_preserves_posterior`). Every signed
   permutation fixes the origin (`signedPerm_fixes_zero`) and displaces any mode `m` by at most
   `4 ‖m‖²` in squared norm (`signedPerm_displacement_sq_le`), so an origin-fixed unimodal target
   admitting exact IMH sampling requires no symmetry unfolding or post-hoc spreading
   (`imh_skip_symmetry_invariant`).

Not covered: that the search finds every symmetry, that equality up to rounding is equality, and
that the chains cover their part of the posterior.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cascade.Transforms.CoordinateSymmetry

/-! ## 1. Signed permutations and the search -/

/-- `(g x)_i = s_i x_{σ i}`. -/
def signedPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ((s i : ℤ) : ℝ) * x (σ i)

theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- A signed permutation preserves volume. -/
theorem signedPerm_measurePreserving {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    MeasurePreserving (signedPerm σ s) (volume : Measure (Fin d → ℝ)) volume := by
  have hσ : MeasurePreserving (fun x : Fin d → ℝ => fun i => x (σ i)) volume volume := by
    have h := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
    convert h using 1
    funext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hs : MeasurePreserving (fun x : Fin d → ℝ => fun i => ((s i : ℤ) : ℝ) * x i)
      volume volume := by
    refine volume_preserving_pi (fun i => ?_)
    rcases Int.units_eq_one_or (s i) with h | h
    · convert MeasurePreserving.id (volume : Measure ℝ) using 1
      funext x
      simp [h]
    · convert Measure.measurePreserving_neg (volume : Measure ℝ) using 1
      funext x
      simp [h]
  exact hs.comp hσ

/-- Signed permutations are orthogonal, so gradients move like points. -/
theorem signedPerm_dot {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x y : Fin d → ℝ) :
    ∑ i, signedPerm σ s x i * signedPerm σ s y i = ∑ i, x i * y i := by
  rw [← Equiv.sum_comp σ (fun i => x i * y i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold signedPerm
  calc _ = (((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ)) * (x (σ i) * y (σ i)) := by ring
    _ = _ := by rw [sign_mul_self, one_mul]

/-- `signedPerm` as a continuous linear map. -/
def signedPermL {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ((s i : ℤ) : ℝ) • ContinuousLinearMap.proj (σ i)

theorem signedPermL_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Fin d → ℝ) :
    signedPermL σ s x = signedPerm σ s x := by
  funext i
  simp [signedPermL, signedPerm]

/-- Partial derivative in coordinate `i`. -/
def partialD {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The gradient at the image of a point is the image of the gradient. -/
theorem partial_signedPerm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (hsym : ∀ x, f (signedPerm σ s x) = f x)
    (x : Fin d → ℝ) :
    partialD f (signedPerm σ s x) = signedPerm σ s (partialD f x) := by
  funext i
  have hcomp : f ∘ (signedPermL σ s) = f := by
    funext y
    simp [signedPermL_apply, hsym]
  have hchain : fderiv ℝ f x = (fderiv ℝ f (signedPerm σ s x)).comp (signedPermL σ s) := by
    conv_lhs => rw [← hcomp]
    rw [fderiv_comp x (hf _) (signedPermL σ s).differentiableAt, ContinuousLinearMap.fderiv,
      signedPermL_apply]
  have hbasis : signedPermL σ s (Pi.single (σ i) 1) = ((s i : ℤ) : ℝ) • Pi.single i (1 : ℝ) := by
    rw [signedPermL_apply]
    funext j
    by_cases h : j = i
    · subst h; simp [signedPerm]
    · have : σ j ≠ σ i := fun e => h (σ.injective e)
      simp [signedPerm, h, this]
  have hi : partialD f x (σ i) = ((s i : ℤ) : ℝ) * partialD f (signedPerm σ s x) i := by
    unfold partialD
    rw [hchain, ContinuousLinearMap.comp_apply, hbasis, map_smul, smul_eq_mul]
  unfold signedPerm at hi ⊢
  rw [hi, ← mul_assoc, sign_mul_self, one_mul]

/-- At a point that a symmetry fixes, the coordinates it exchanges have equal gradients up to its
sign. In particular the gradient vanishes where a coordinate is only negated. -/
theorem partial_fixed {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (hsym : ∀ x, f (signedPerm σ s x) = f x)
    {x : Fin d → ℝ} (hx : signedPerm σ s x = x) (i : Fin d) :
    partialD f x i = ((s i : ℤ) : ℝ) * partialD f x (σ i) := by
  have h := congrFun (partial_signedPerm hf σ s hsym x) i
  rwa [hx] at h

/-- One step of the search: every coordinate gets a new value from its old one, its gradient, and
what is seen in total. -/
def refine' {d : ℕ} {C : Type*} (f : (Fin d → ℝ) → ℝ) (seen : (Fin d → ℝ) → C)
    (value : C → ℝ → ℝ → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => value (seen x) (x i) (partialD f x i)

/-- A step commutes with a symmetry if the total does not depend on the order and the signs of the
coordinates and the new value is odd. -/
theorem refine_equivariant {d : ℕ} {C : Type*} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (hsym : ∀ x, f (signedPerm σ s x) = f x)
    (seen : (Fin d → ℝ) → C) (hseen : ∀ x, seen (signedPerm σ s x) = seen x)
    (value : C → ℝ → ℝ → ℝ) (hodd : ∀ c a b, value c (-a) (-b) = -value c a b)
    (x : Fin d → ℝ) :
    refine' f seen value (signedPerm σ s x) = signedPerm σ s (refine' f seen value x) := by
  funext i
  have hp := congrFun (partial_signedPerm hf σ s hsym x) i
  unfold refine'
  rw [hp, hseen]
  unfold signedPerm
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, hodd]

theorem refine_iterate_equivariant {d : ℕ} {C : Type*} {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (hsym : ∀ x, f (signedPerm σ s x) = f x)
    (seen : (Fin d → ℝ) → C) (hseen : ∀ x, seen (signedPerm σ s x) = seen x)
    (value : C → ℝ → ℝ → ℝ) (hodd : ∀ c a b, value c (-a) (-b) = -value c a b)
    (n : ℕ) (x : Fin d → ℝ) :
    (refine' f seen value)^[n] (signedPerm σ s x) =
      signedPerm σ s ((refine' f seen value)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      refine_equivariant hf σ s hsym seen hseen value hodd, ih]

/-- Once all coordinates have nonzero values of different size, the image of a point under a
signed permutation determines the permutation and the signs. -/
theorem leaf_determines {d : ℕ} {x : Fin d → ℝ} (hne : ∀ i, x i ≠ 0)
    (hinj : ∀ i j, |x i| = |x j| → i = j)
    {σ τ : Equiv.Perm (Fin d)} {s t : Fin d → ℤˣ}
    (h : signedPerm σ s x = signedPerm τ t x) : σ = τ ∧ s = t := by
  have habs : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u => by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hσ : σ = τ := by
    ext i
    have hi := congrArg abs (congrFun h i)
    unfold signedPerm at hi
    rw [abs_mul, abs_mul, habs, habs, one_mul, one_mul] at hi
    exact congrArg Fin.val (hinj _ _ hi)
  refine ⟨hσ, ?_⟩
  subst hσ
  funext i
  have hi := congrFun h i
  unfold signedPerm at hi
  have := mul_right_cancel₀ (hne (σ i)) hi
  exact Units.ext (by exact_mod_cast this)

/-! ## 2. Checking a candidate at random points -/

/-- Zeros of an analytic function on the line that is not zero everywhere have measure zero. -/
theorem analytic_zeros_null {h : ℝ → ℝ} (ha : AnalyticOnNhd ℝ h univ) {t₀ : ℝ} (h₀ : h t₀ ≠ 0) :
    volume {t | h t = 0} = 0 := by
  have hd : h ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ :=
    ha.preimage_zero_mem_codiscrete (x := t₀) h₀
  have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ hd
  rw [Measure.restrict_univ, mem_ae_iff] at hae
  convert hae using 2
  ext t
  simp

/-- If `f ∘ g` and `f` differ at `x₀ + t₀ v`, they differ at almost every point of that line. -/
theorem false_candidate_exposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (g : E →L[ℝ] E) (x₀ v : E) {t₀ : ℝ}
    (h₀ : f (g (x₀ + t₀ • v)) ≠ f (x₀ + t₀ • v)) :
    ∀ᵐ t ∂(volume : Measure ℝ), f (g (x₀ + t • v)) ≠ f (x₀ + t • v) := by
  have hline : AnalyticOnNhd ℝ (fun t : ℝ => x₀ + t • v) univ :=
    fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h1 : AnalyticOnNhd ℝ (fun t : ℝ => f (x₀ + t • v)) univ :=
    hf.comp hline (mapsTo_univ _ _)
  have h2 : AnalyticOnNhd ℝ (fun t : ℝ => f (g (x₀ + t • v))) univ :=
    hf.comp (fun t ht => (g.analyticAt _).comp (hline t ht)) (mapsTo_univ _ _)
  have hz := analytic_zeros_null (h2.sub h1) (t₀ := t₀) (sub_ne_zero.mpr h₀)
  rw [ae_iff]
  convert hz using 2
  ext t
  simp [sub_eq_zero]

/-- A symmetry that fails for a share `p` of independent draws is released by a check of `n` of them
with probability `(1 - p) ^ n`, so the mass that it misplaces is small on average. -/
theorem audit_damage_le {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (n : ℕ) :
    p * (1 - p) ^ n ≤ 1 / (n + 1) := by
  -- `(n + 1) p (1 - p)^n` is one term of the binomial expansion of `(p + (1 - p))^(n + 1)`.
  have hterm := Finset.single_le_sum (s := Finset.range (n + 1 + 1))
    (f := fun k => p ^ k * (1 - p) ^ (n + 1 - k) * ((n + 1).choose k : ℝ))
    (fun k _ => by have := sub_nonneg.2 h₁; positivity) (Finset.mem_range.2 (by omega : 1 < n + 1 + 1))
  rw [← add_pow] at hterm
  have : p * (1 - p) ^ n * (n + 1) ≤ 1 := by simpa using hterm
  rw [le_div_iff₀ (by positivity)]
  exact this

/-! ## 3. Spreading draws is harmless -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A map that preserves the reference measure and the density preserves the posterior. -/
theorem posterior_invariant {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : Ω → Ω}
    (hg : MeasurePreserving g μ μ) (hsym : ∀ x, f (g x) = f x) :
    MeasurePreserving g (μ.withDensity f) (μ.withDensity f) := by
  refine ⟨hg.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hg.measurable hA, withDensity_apply _ (hg.measurable hA),
    withDensity_apply _ hA, ← hg.setLIntegral_comp_preimage hA hf]
  simp only [hsym]

/-- Moving each draw by a symmetry that is chosen without regard to it leaves its law as it is,
whatever the law of the choice and whichever symmetries are known. -/
theorem randomize_law {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : Measure Ω} [SFinite π] {g : ι → Ω → Ω} (hg : ∀ i, MeasurePreserving (g i) π π)
    (ν : Measure ι) [IsProbabilityMeasure ν] :
    (ν.prod π).map (fun p => g p.1 p.2) = π := by
  have hm : Measurable fun p : ι × Ω => g p.1 p.2 :=
    measurable_from_prod_countable_right fun i => (hg i).measurable
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  have : ∀ i, π (Prod.mk i ⁻¹' ((fun p : ι × Ω => g p.1 p.2) ⁻¹' A)) = π A := fun i =>
    (hg i).measure_preimage hA.nullMeasurableSet
  simp [this]

/-! ## 4. What spreading draws restores -/

variable {G : Type*} [Group G] [Fintype G] [MulAction G Ω]

/-- Moving draws by a uniform symmetry gives the posterior exactly if their law `Q` agrees with it on
every set that the symmetries leave as it is. How unevenly the copies were visited does not
matter. How the mass is divided between basins that are no copies of each other does, and no
symmetry repairs that. -/
theorem spread_restores_iff {π Q : Measure Ω} [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hg : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) π π) :
    (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, Q.map (g • · : Ω → Ω) = π ↔
      ∀ A, MeasurableSet A → (∀ g : G, (g • · : Ω → Ω) ⁻¹' A = A) → Q A = π A := by
  classical
  have hG : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have hG' : (Fintype.card G : ℝ≥0∞) ≠ ∞ := by simp
  constructor
  · intro h A hA hinv
    rw [← h]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      Measure.map_apply (hg _).measurable hA, hinv, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hG hG', one_mul]
  · intro h
    ext B hB
    have hpre : ∀ g : G, MeasurableSet ((g • · : Ω → Ω) ⁻¹' B) := fun g => (hg g).measurable hB
    -- `count x` symmetries move `x` into `B`.
    let count : Ω → ℕ := fun x => (Finset.univ.filter fun g : G => g • x ∈ B).card
    have hcount : Measurable count := by
      have : count = fun x => ∑ g : G, ((g • · : Ω → Ω) ⁻¹' B).indicator (fun _ => 1) x := by
        funext x
        simp [count, indicator, Finset.sum_boole]
      rw [this]
      exact Finset.measurable_fun_sum _ fun g _ => measurable_const.indicator (hpre g)
    have hinv : ∀ (h : G) x, count (h • x) = count x := by
      intro h x
      refine Finset.card_bij (fun g _ => g * h) ?_ ?_ ?_
      · intro g hg'
        simpa [mul_smul] using hg'
      · intro a _ b _ hab
        exact mul_right_cancel hab
      · intro g hg'
        exact ⟨g * h⁻¹, by simpa [mul_smul] using hg', by simp⟩
    have hle : ∀ x, count x ≤ Fintype.card G := fun x => Finset.card_filter_le _ _
    have key : ∀ (μ : Measure Ω), ∑ g : G, μ ((g • · : Ω → Ω) ⁻¹' B) =
        ∑ k ∈ Finset.range (Fintype.card G), μ {x | k < count x} := by
      intro μ
      have hm : ∀ k, MeasurableSet {x | k < count x} := fun k => hcount measurableSet_Ioi
      calc ∑ g : G, μ ((g • · : Ω → Ω) ⁻¹' B)
          = ∫⁻ x, ∑ g : G, ((g • · : Ω → Ω) ⁻¹' B).indicator 1 x ∂μ := by
            rw [lintegral_finsetSum _ fun g _ => measurable_one.indicator (hpre g)]
            exact Finset.sum_congr rfl fun g _ => (lintegral_indicator_one (hpre g)).symm
        _ = ∫⁻ x, ∑ k ∈ Finset.range (Fintype.card G),
              {x | k < count x}.indicator (1 : Ω → ℝ≥0∞) x ∂μ := by
            refine lintegral_congr fun x => ?_
            have h1 : ∑ g : G, ((g • · : Ω → Ω) ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) x = count x := by
              simp [count, indicator, Finset.sum_boole]
            have h2 : ∑ k ∈ Finset.range (Fintype.card G),
                {x | k < count x}.indicator (1 : Ω → ℝ≥0∞) x = count x := by
              have : (Finset.range (Fintype.card G)).filter (fun k => k < count x) =
                  Finset.range (count x) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_range]
                exact ⟨fun h => h.2, fun h => ⟨h.trans_le (hle x), h⟩⟩
              simp [indicator, Finset.sum_boole, this]
            rw [h1, h2]
        _ = _ := by
            rw [lintegral_finsetSum _ fun k _ => measurable_one.indicator (hm k)]
            exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (hm k)
    have heq : ∑ g : G, Q ((g • · : Ω → Ω) ⁻¹' B) = Fintype.card G * π B := by
      rw [key Q]
      have : ∀ k, Q {x | k < count x} = π {x | k < count x} := fun k =>
        h _ (hcount measurableSet_Ioi) fun g => by
          ext x
          simp [hinv]
      simp only [this]
      rw [← key π]
      simp [(hg _).measure_preimage hB.nullMeasurableSet]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      Measure.map_apply (hg _).measurable hB, heq]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hG hG', one_mul]

/-- A choice that is only nearly uniform: the probability of any event is off by at most the total
distance of the weights from uniform ones. `p g` is the probability of the event for a draw moved
by `g`. -/
theorem nearly_uniform_choice {ι : Type*} [Fintype ι] (w p : ι → ℝ) (u : ℝ)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) :
    |∑ i, w i * p i - ∑ i, u * p i| ≤ ∑ i, |w i - u| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (h₀ i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (h₁ i)

/-- When products of verified symmetries are all of them: a set of products of the generators that
contains the identity, and that no generator leads out of, is the group they generate. -/
theorem closed_products_are_group {G : Type*} [Group G] [Finite G] (gens P : Set G)
    (hone : 1 ∈ P) (hsub : P ⊆ Subgroup.closure gens) (hclosed : ∀ s ∈ gens, ∀ p ∈ P, s * p ∈ P) :
    P = Subgroup.closure gens := by
  refine hsub.antisymm fun x hx => ?_
  have hinv : ∀ s ∈ gens, ∀ p ∈ P, s⁻¹ * p ∈ P := by
    intro s hs p hp
    let f : P → P := fun q => ⟨s * q, hclosed s hs q q.2⟩
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective hf ⟨p, hp⟩
    have hqp : s * (q : G) = p := congrArg Subtype.val hq
    rw [← hqp, inv_mul_cancel_left]
    exact q.2
  induction hx using Subgroup.closure_induction_left with
  | one => exact hone
  | mul_left s hs y _ ih => exact hclosed s hs y ih
  | inv_mul_cancel s hs y _ ih => exact hinv s hs y ih

/-- The levels of the search: choosing a representative of a coset and then an element of the
subgroup visits every symmetry exactly once. -/
theorem sum_over_levels {H : Subgroup G} [Fintype H] {T : Finset G}
    (hT : Subgroup.IsComplement (T : Set G) (H : Set G)) {M : Type*} [AddCommMonoid M]
    (F : G → M) : ∑ t ∈ T, ∑ h : H, F (t * h) = ∑ g : G, F g := by
  classical
  rw [← Finset.sum_coe_sort T, ← Fintype.sum_prod_type']
  exact Fintype.sum_bijective (fun p : T × H => (p.1 : G) * (p.2 : G)) hT _ _ fun _ => rfl

/-! ## 5. Copies count when basins are weighed -/

/-- The copies of a basin hold at most `|G| / n` times its mass if at least `n` symmetries leave
it in place. -/
theorem orbit_mass_le {π : Measure Ω} (hg : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) π π)
    {B : Set Ω} (hB : MeasurableSet B) {n : ℕ} (K : Finset G) (hn : n ≤ K.card)
    (hK : ∀ g ∈ K, ∀ x, g • x ∈ B ↔ x ∈ B) :
    n * π {x | ∃ g : G, g • x ∈ B} ≤ Fintype.card G * π B := by
  classical
  set O : Set Ω := {x | ∃ g : G, g • x ∈ B} with hO
  have hpre : ∀ g : G, MeasurableSet ((g • · : Ω → Ω) ⁻¹' B) := fun g => (hg g).measurable hB
  have hOm : MeasurableSet O := by
    have : O = ⋃ g : G, (g • · : Ω → Ω) ⁻¹' B := by ext x; simp [hO]
    rw [this]
    exact MeasurableSet.iUnion hpre
  have hpoint : ∀ x, O.indicator (fun _ => (n : ℝ≥0∞)) x ≤
      ∑ g : G, ((g • · : Ω → Ω) ⁻¹' B).indicator 1 x := by
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨g₀, hg₀⟩ := hx
      rw [indicator_of_mem (show x ∈ O from ⟨g₀, hg₀⟩)]
      calc (n : ℝ≥0∞) ≤ (K.card : ℝ≥0∞) := by exact_mod_cast hn
        _ = ∑ _g ∈ K, (1 : ℝ≥0∞) := by simp
        _ = ∑ g ∈ K, (((g * g₀) • · : Ω → Ω) ⁻¹' B).indicator 1 x := by
          refine Finset.sum_congr rfl fun g hgK => ?_
          rw [indicator_of_mem]
          · rfl
          · show (g * g₀) • x ∈ B
            rw [mul_smul]
            exact (hK g hgK _).mpr hg₀
        _ ≤ ∑ g : G, (((g * g₀) • · : Ω → Ω) ⁻¹' B).indicator 1 x :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ K)
        _ = _ := Equiv.sum_comp (Equiv.mulRight g₀)
          (fun g => ((g • · : Ω → Ω) ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) x)
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc (n : ℝ≥0∞) * π O = ∫⁻ x, O.indicator (fun _ => (n : ℝ≥0∞)) x ∂π := by
        rw [lintegral_indicator_const hOm]
    _ ≤ ∫⁻ x, ∑ g : G, ((g • · : Ω → Ω) ⁻¹' B).indicator 1 x ∂π := lintegral_mono hpoint
    _ = ∑ g : G, π ((g • · : Ω → Ω) ⁻¹' B) := by
        rw [lintegral_finsetSum _ fun g _ => measurable_one.indicator (hpre g)]
        exact Finset.sum_congr rfl fun g _ => lintegral_indicator_one (hpre g)
    _ = Fintype.card G * π B := by
        simp [(hg _).measure_preimage hB.nullMeasurableSet]

end Measure

/-- The symmetries that keep a basin, counted one level at a time: as many cosets as contain one,
times the count on the levels below. A coset that contains one and is overlooked makes the count
too low, never too high. -/
theorem card_kept_eq {G : Type*} [Group G] [Fintype G] {H S : Subgroup G} {T K : Finset G}
    (hT : Subgroup.IsComplement (T : Set G) (H : Set G))
    (hK : ∀ t, t ∈ K ↔ t ∈ T ∧ ∃ h ∈ H, t * h ∈ S) :
    Nat.card S = K.card * Nat.card (S ⊓ H : Subgroup G) := by
  classical
  choose r hr hrS using fun t : K => ((hK t).1 t.2).2
  let e : K × (S ⊓ H : Subgroup G) → S := fun p =>
    ⟨(p.1 : G) * r p.1 * p.2, S.mul_mem (hrS p.1) (Subgroup.mem_inf.1 p.2.2).1⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨t, a⟩ ⟨t', a'⟩ h
      have h' : (t : G) * (r t * a) = t' * (r t' * a') := by
        simpa [e, mul_assoc] using congrArg Subtype.val h
      have hm : ∀ (t : K) (a : (S ⊓ H : Subgroup G)), r t * (a : G) ∈ (H : Set G) :=
        fun t a => H.mul_mem (hr t) (Subgroup.mem_inf.1 a.2).2
      have := hT.1 (a₁ := ⟨⟨t, ((hK t).1 t.2).1⟩, ⟨r t * a, hm t a⟩⟩)
        (a₂ := ⟨⟨t', ((hK t').1 t'.2).1⟩, ⟨r t' * a', hm t' a'⟩⟩) h'
      have ht : t = t' := Subtype.ext (congrArg (fun p => (p.1 : G)) this)
      subst ht
      have ha : (a : G) = a' := by
        have := congrArg (fun p => (p.2 : G)) this
        simpa using this
      exact Prod.ext rfl (Subtype.ext ha)
    · intro s
      obtain ⟨⟨t, h⟩, hth⟩ := hT.2 (s : G)
      have hth' : (t : G) * h = s := hth
      have htK : (t : G) ∈ K := (hK t).2 ⟨t.2, h, h.2, by rw [hth']; exact s.2⟩
      have ha : (r ⟨t, htK⟩)⁻¹ * (h : G) ∈ S ⊓ H := by
        refine Subgroup.mem_inf.2 ⟨?_, H.mul_mem (H.inv_mem (hr _)) h.2⟩
        have : (r ⟨t, htK⟩)⁻¹ * (h : G) = ((t : G) * r ⟨t, htK⟩)⁻¹ * s := by
          rw [← hth']; group
        rw [this]
        exact S.mul_mem (S.inv_mem (hrS ⟨t, htK⟩)) s.2
      refine ⟨⟨⟨t, htK⟩, ⟨_, ha⟩⟩, Subtype.ext ?_⟩
      simp [e, mul_assoc, hth']
  rw [← Nat.card_eq_of_bijective e he, Nat.card_prod]
  simp

/-- The rule that drops a basin, with copies. `lower` bounds the log mass of the whole posterior,
copies included, and is not raised by a count of copies. `upper` bounds one copy of the basin,
and `c` the number of its copies, both from above. -/
theorem drop_orbit {total orbit copy c lower upper τ : ℝ} (hcopy : 0 < copy) (hc : 0 < c)
    (htotal : 0 < total) (hlower : lower ≤ Real.log total) (hupper : Real.log copy ≤ upper)
    (horbit : orbit ≤ c * copy) (hgap : τ ≤ lower - (upper + Real.log c)) :
    orbit ≤ Real.exp (-τ) * total := by
  have h : Real.log (c * copy) ≤ -τ + Real.log total := by
    rw [Real.log_mul hc.ne' hcopy.ne']
    linarith
  calc orbit ≤ c * copy := horbit
    _ = Real.exp (Real.log (c * copy)) := (Real.exp_log (mul_pos hc hcopy)).symm
    _ ≤ Real.exp (-τ + Real.log total) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_add, Real.exp_log htotal]

/-- Raising the lower bound by the count of copies as well can drop a basin that holds half of the
mass: a bound on the whole posterior already contains the copies. Here `c` copies of mass one face
a rest of the same mass, and all bounds are sharp. -/
theorem lower_shift_unsound (τ : ℝ) : ∃ c : ℕ, 0 < c ∧
    τ ≤ (Real.log (2 * c) + Real.log c) - (Real.log 1 + Real.log c) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp τ)
  have hpos : (0 : ℝ) < n := (Real.exp_pos τ).trans hn
  refine ⟨n, by exact_mod_cast hpos, ?_⟩
  have : τ ≤ Real.log (2 * n) := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  simpa using this

/-! ## 6. Why chains should share a copy -/

/-- Spread of draws pooled over groups with centres `m c`: that within the groups plus that of the
centres. -/
theorem pooled_spread {C N : ℕ} (x : Fin C → Fin N → ℝ) (m : Fin C → ℝ) (M : ℝ)
    (hm : ∀ c, ∑ i, x c i = N * m c) :
    ∑ c, ∑ i, (x c i - M) ^ 2 =
      ∑ c, ∑ i, (x c i - m c) ^ 2 + N * ∑ c, (m c - M) ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hexp : ∀ i, (x c i - M) ^ 2 =
      (x c i - m c) ^ 2 + (2 * (m c - M) * x c i + (M ^ 2 - m c ^ 2)) := fun i => by ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Among images of a point under signed permutations, the one of largest overlap with a reference
is the closest to it. -/
theorem align_minimises_distance {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (s t : Fin d → ℤˣ)
    (x r : Fin d → ℝ)
    (h : ∑ i, signedPerm τ t x i * r i ≤ ∑ i, signedPerm σ s x i * r i) :
    ∑ i, (signedPerm σ s x i - r i) ^ 2 ≤ ∑ i, (signedPerm τ t x i - r i) ^ 2 := by
  have hexp : ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ),
      ∑ i, (signedPerm σ s x i - r i) ^ 2 =
        ∑ i, x i * x i + ∑ i, r i * r i - 2 * ∑ i, signedPerm σ s x i * r i := by
    intro σ s
    rw [← signedPerm_dot σ s x x, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hexp]
  linarith

/-! ## 7. Symmetry-invariant metrics -/

/-- If a frozen inverse mass matrix `M` is invariant under an orthogonal symmetry `Q`
(`Q M Qᵀ = M`), then the preconditioned Hessian `M (Q H Qᵀ)` at the transformed copy is
orthogonally similar to `M H`. -/
theorem invariant_metric_precond_similar {d : ℕ} (Q M H : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q * Q.transpose = 1) (hM : Q * M * Q.transpose = M) :
    M * (Q * H * Q.transpose) = Q * (M * H) * Q.transpose := by
  have hQtQ : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  calc M * (Q * H * Q.transpose)
      = (Q * M * Q.transpose) * (Q * H * Q.transpose) := by rw [hM]
    _ = Q * M * (Q.transpose * Q) * H * Q.transpose := by simp only [Matrix.mul_assoc]
    _ = Q * M * 1 * H * Q.transpose := by rw [hQtQ]
    _ = Q * (M * H) * Q.transpose := by simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Under an orthogonal symmetry `Q` preserving `M` (`Q M Qᵀ = M`), the quadratic form
`v ↦ vᵀ M v` (kinetic energy / preconditioned norm) is invariant across copies. -/
theorem invariant_metric_quadForm {d : ℕ} (Q M : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q * Q.transpose = 1) (hM : Q * M * Q.transpose = M) (v : Fin d → ℝ) :
    dotProduct (Q.mulVec v) (M.mulVec (Q.mulVec v)) = dotProduct v (M.mulVec v) := by
  have hQtQ : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hM' : Q.transpose * M * Q = M := by
    calc Q.transpose * M * Q
        = Q.transpose * (Q * M * Q.transpose) * Q := by rw [hM]
      _ = (Q.transpose * Q) * M * (Q.transpose * Q) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  calc dotProduct (Q.mulVec v) (M.mulVec (Q.mulVec v))
      = dotProduct (Matrix.vecMul v Q.transpose) (M.mulVec (Q.mulVec v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Q.transpose.mulVec (M.mulVec (Q.mulVec v))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct v ((Q.transpose * M * Q).mulVec v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v (M.mulVec v) := by rw [hM']

/-- Reynolds average `|ι|⁻¹ ∑ᵢ Qᵢ M Qᵢᵀ` of a matrix `M` over a finite family of matrices `Q`. -/
def reynoldsAvg {d : ℕ} {ι : Type*} [Fintype ι] (Q : ι → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, Q i * M * (Q i).transpose

/-- The Reynolds average of a strictly positive-definite matrix `M` over any finite nonempty
family of orthogonal matrices is strictly positive definite. -/
theorem reynolds_average_posDef {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hQ : ∀ i, Q i * (Q i).transpose = 1)
    (hM : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v))
    (v : Fin d → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((reynoldsAvg Q M).mulVec v) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι, 0 < dotProduct v ((Q i * M * (Q i).transpose).mulVec v) := by
    intro i
    have hne : (Q i).transpose.mulVec v ≠ 0 := by
      intro hzero
      apply hv
      calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (Q i * (Q i).transpose).mulVec v := by rw [hQ i]
        _ = (Q i).mulVec ((Q i).transpose.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    have hquad : dotProduct v ((Q i * M * (Q i).transpose).mulVec v) =
        dotProduct ((Q i).transpose.mulVec v) (M.mulVec ((Q i).transpose.mulVec v)) := by
      calc dotProduct v ((Q i * M * (Q i).transpose).mulVec v)
          = dotProduct v ((Q i).mulVec (M.mulVec ((Q i).transpose.mulVec v))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Matrix.vecMul v (Q i)) (M.mulVec ((Q i).transpose.mulVec v)) := by
              rw [Matrix.dotProduct_mulVec]
        _ = dotProduct ((Q i).transpose.mulVec v) (M.mulVec ((Q i).transpose.mulVec v)) := by
              rw [Matrix.mulVec_transpose]
    rw [hquad]
    exact hM _ hne
  have hsum : 0 < ∑ i : ι, dotProduct v ((Q i * M * (Q i).transpose).mulVec v) :=
    Finset.sum_pos (fun i _ => hterm i) Finset.univ_nonempty
  have hmul : dotProduct v ((reynoldsAvg Q M).mulVec v) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dotProduct v ((Q i * M * (Q i).transpose).mulVec v) := by
    unfold reynoldsAvg
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [hmul]
  exact mul_pos (inv_pos.mpr hcard) hsum

/-- The Reynolds average over a finite group representation `Q` is `G`-invariant:
`Q g * reynoldsAvg Q M * (Q g)ᵀ = reynoldsAvg Q M`. -/
theorem reynolds_average_invariant {d : ℕ} {G : Type*} [Group G] [Fintype G]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hQmul : ∀ g h : G, Q (g * h) = Q g * Q h) (g : G) :
    Q g * reynoldsAvg Q M * (Q g).transpose = reynoldsAvg Q M := by
  unfold reynoldsAvg
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ h : G, Q g * (Q h * M * (Q h).transpose) * (Q g).transpose
      = ∑ h : G, Q (g * h) * M * (Q (g * h)).transpose := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [hQmul g h, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = ∑ h : G, Q h * M * (Q h).transpose :=
          Equiv.sum_comp (Equiv.mulLeft g) (fun h => Q h * M * (Q h).transpose)

/-! ## 8. Generator-BFS Reynolds projection, deadline fallback, and origin-fixed IMH-first -/

/-- Orthogonal matrix representing a signed permutation `(σ, s)`: `(Q x)_i = s_i x_{σ i}`. -/
def signedPermMatrix {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j = σ i then ((s i : ℤ) : ℝ) else 0

theorem signedPermMatrix_mulVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (x : Fin d → ℝ) :
    (signedPermMatrix σ s).mulVec x = signedPerm σ s x := by
  funext i
  simp [signedPermMatrix, signedPerm, Matrix.mulVec, dotProduct]

theorem signedPermMatrix_orthogonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    signedPermMatrix σ s * (signedPermMatrix σ s).transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp [sign_mul_self]
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hne]
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Orthogonal congruence of `M` by a signed permutation matrix evaluates entry `(i, j)` at
`(σ i, σ j)` with sign `s_i s_j`. -/
theorem signedPermMatrix_conj_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (signedPermMatrix σ s * M * (signedPermMatrix σ s).transpose) i j =
      ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) * M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte]; ring
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro l _ hl; simp [hl]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Single-step relation induced by a generator set `S` acting on `α`. -/
def genStep {G α : Type*} [Group G] [MulAction G α] (S : Set G) (a b : α) : Prop :=
  ∃ s ∈ S, s • a = b

/-- In a finite group, forward reachability by single generator steps from `S` (as in BFS)
equals the full `G`-orbit whenever `S` generates `G`. -/
theorem genStep_reflTransGen_iff_orbit {G α : Type*} [Group G] [Finite G] [MulAction G α]
    (S : Set G) (hgen : Subgroup.closure S = ⊤) (a b : α) :
    Relation.ReflTransGen (genStep S) a b ↔ ∃ g : G, g • a = b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, one_smul G a⟩
    | tail _ hstep ih =>
      obtain ⟨g, rfl⟩ := ih
      obtain ⟨s, _, rfl⟩ := hstep
      exact ⟨s * g, mul_smul s g a⟩
  · rintro ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure S := hgen.symm ▸ Subgroup.mem_top g
    have hpow : ∀ s ∈ S, ∀ (k : ℕ) (x : α),
        Relation.ReflTransGen (genStep S) x ((s ^ k) • x) := by
      intro s hs k x
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        rw [pow_succ', mul_smul]
        exact ih.tail ⟨s, hs, rfl⟩
    induction hg using Subgroup.closure_induction_left with
    | one => simpa using Relation.ReflTransGen.refl
    | mul_left s hs y _ ih =>
      rw [mul_smul]
      exact ih.tail ⟨s, hs, rfl⟩
    | inv_mul_cancel s hs y _ ih =>
      have hord : 0 < orderOf s := orderOf_pos s
      have hinv : s⁻¹ = s ^ (orderOf s - 1) := by
        apply mul_left_cancel (a := s)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [mul_smul, hinv]
      exact ih.trans (hpow s hs (orderOf s - 1) (y • a))

/-- Fiber-counting identity for any finite group action: the average of `f (g • x₀)` over `g ∈ G`
equals the uniform average of `f` over the orbit `O = {g • x₀ | g ∈ G}`. -/
theorem group_avg_eq_orbit_avg {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    [MulAction G α] (x₀ : α) (f : α → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f (g • x₀) =
      (((Finset.univ.image fun g : G => g • x₀).card : ℝ)⁻¹) *
        ∑ y ∈ Finset.univ.image (fun g : G => g • x₀), f y := by
  classical
  set O : Finset α := Finset.univ.image (fun g : G => g • x₀) with hO
  set stab : Finset G := Finset.univ.filter (fun g : G => g • x₀ = x₀) with hstab
  have hfiber : ∀ y ∈ O, (Finset.univ.filter (fun g : G => g • x₀ = y)).card = stab.card := by
    intro y hy
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      have hgy : g • x₀ = g₀ • x₀ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mul_smul, hgy, inv_smul_smul]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro h hh
      have hhx : h • x₀ = x₀ := (Finset.mem_filter.mp hh).2
      refine ⟨g₀ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [mul_smul, hhx]
  have hsum : ∀ gfun : α → ℝ, ∑ g : G, gfun (g • x₀) = (stab.card : ℝ) * ∑ y ∈ O, gfun y := by
    intro gfun
    rw [Finset.mul_sum]
    calc ∑ g : G, gfun (g • x₀)
        = ∑ y ∈ O, ∑ g ∈ Finset.univ.filter (fun g : G => g • x₀ = y), gfun (g • x₀) :=
            (Finset.sum_fiberwise_of_maps_to (fun g _ => Finset.mem_image_of_mem _ (Finset.mem_univ g)) _).symm
      _ = ∑ y ∈ O, ∑ _g ∈ Finset.univ.filter (fun g : G => g • x₀ = y), gfun y := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g hg => ?_
            rw [(Finset.mem_filter.mp hg).2]
      _ = ∑ y ∈ O, (stab.card : ℝ) * gfun y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [Finset.sum_const, nsmul_eq_mul, hfiber y hy]
  have hcard : (Fintype.card G : ℝ) = (stab.card : ℝ) * (O.card : ℝ) := by
    have h1 := hsum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hstab_pos : (0 : ℝ) < stab.card := by
    have : (1 : G) ∈ stab := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul G x₀⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, this⟩)
  have hO_pos : (0 : ℝ) < O.card := by
    have : x₀ ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul G x₀⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, this⟩)
  rw [hsum f, hcard]
  field_simp [hstab_pos.ne', hO_pos.ne']

/-- If some group element flips the sign of entry `(i, j)` while fixing `(i, j)`, then the exact
Reynolds average vanishes at `(i, j)`. This justifies the `flips` branch of `symmetrize_spd`. -/
theorem reynolds_signed_pair_zero_of_flip {d : ℕ} {G : Type*} [Group G] [Fintype G]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hQmul : ∀ g h : G, Q (g * h) = Q g * Q h)
    {g : G} {σ : Equiv.Perm (Fin d)} {s : Fin d → ℤˣ}
    (hQg : Q g = signedPermMatrix σ s)
    {i j : Fin d} (hi : σ i = i) (hj : σ j = j) (hflip : s i * s j = -1) :
    reynoldsAvg Q M i j = 0 := by
  have hinv := congrFun (congrFun (reynolds_average_invariant Q M hQmul g) i) j
  rw [hQg, signedPermMatrix_conj_apply, hi, hj] at hinv
  have hs : ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) = -1 := by
    have : ((s i * s j : ℤˣ) : ℤ) = (-1 : ℤ) := by rw [hflip]; rfl
    push_cast at this
    exact_mod_cast this
  rw [hs] at hinv
  linarith

open Classical in
/-- For a finite group `G` of signed permutations acting on signed index pairs
`p = (i, j, ε) : Fin d × Fin d × ℤˣ`, the `(i, j)` entry of the exact Reynolds average
`reynoldsAvg Q M` equals the uniform average of `ε * M a b` over the generator-BFS orbit of
`(i, j, 1)` (under any generating set `S` with `Subgroup.closure S = ⊤`). -/
theorem reynolds_signed_pair_orbit_avg {d : ℕ} {G : Type*} [Group G] [Fintype G]
    [MulAction G (Fin d × Fin d × ℤˣ)]
    (Q : G → Matrix (Fin d) (Fin d) ℝ)
    (σ : G → Equiv.Perm (Fin d)) (s : G → Fin d → ℤˣ)
    (hQ : ∀ g, Q g = signedPermMatrix (σ g) (s g))
    (hact : ∀ (g : G) (i j : Fin d) (ε : ℤˣ),
      g • (i, j, ε) = (σ g i, σ g j, ε * s g i * s g j))
    (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    let bfsOrbit : Finset (Fin d × Fin d × ℤˣ) :=
      Finset.univ.filter (fun p => Relation.ReflTransGen (genStep S) (i, j, 1) p)
    reynoldsAvg Q M i j =
      ((bfsOrbit.card : ℝ)⁻¹) * ∑ p ∈ bfsOrbit, ((p.2.2 : ℤ) : ℝ) * M p.1 p.2.1 := by
  intro bfsOrbit
  have hOeq : bfsOrbit = Finset.univ.image (fun g : G => g • (i, j, (1 : ℤˣ))) := by
    ext p
    simp only [bfsOrbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact genStep_reflTransGen_iff_orbit S hgen (i, j, 1) p
  rw [hOeq, ← group_avg_eq_orbit_avg (i, j, (1 : ℤˣ))
    (fun p : Fin d × Fin d × ℤˣ => ((p.2.2 : ℤ) : ℝ) * M p.1 p.2.1)]
  unfold reynoldsAvg
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hQ g, signedPermMatrix_conj_apply, hact g i j 1]
  simp [Units.val_mul, Int.cast_mul]

/-- Early-abort / deadline fallback soundness (trivial subgroup): spreading draws over the
trivial subgroup `⊥` is the exact identity on any draw measure `Q`. -/
theorem trivial_spread_eq_id {Ω G : Type*} [MeasurableSpace Ω] [Group G] [MulAction G Ω]
    (Q : Measure Ω) :
    (Fintype.card (⊥ : Subgroup G) : ℝ≥0∞)⁻¹ •
      ∑ g : (⊥ : Subgroup G), Q.map ((g : G) • · : Ω → Ω) = Q := by
  have hcard : Fintype.card (⊥ : Subgroup G) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, Subgroup.one_mem _⟩, fun ⟨x, hx⟩ => Subtype.ext (Subgroup.mem_bot.mp hx)⟩
  have huniv : (Finset.univ : Finset (⊥ : Subgroup G)) = {⟨1, Subgroup.one_mem _⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Subgroup.mem_bot.mp hx
  rw [hcard, huniv]
  simp only [Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
  have hid : (fun x : Ω => (1 : G) • x) = id := by funext x; exact one_smul G x
  simp [hid]

/-- Spreading draws from `π` over any verified subgroup `H ≤ G` (including the trivial subgroup
`⊥` returned upon a deadline abort) leaves `π` invariant. -/
theorem subgroup_spread_preserves_posterior {Ω G : Type*} [MeasurableSpace Ω] [Group G]
    [Fintype G] [MulAction G Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    (hg : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) π π)
    (H : Subgroup G) [Fintype H] :
    (Fintype.card H : ℝ≥0∞)⁻¹ • ∑ h : H, π.map ((h : G) • · : Ω → Ω) = π := by
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := by simp
  have hH' : (Fintype.card H : ℝ≥0∞) ≠ ∞ := by simp
  have hmap : ∀ h : H, π.map ((h : G) • · : Ω → Ω) = π := fun h => (hg h).map_eq
  simp only [hmap, Finset.sum_const, Finset.card_univ]
  ext A _
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hH hH', one_mul]

/-- Every signed permutation fixes the origin `0`. -/
theorem signedPerm_fixes_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    signedPerm σ s 0 = 0 := by
  funext i
  simp [signedPerm]

/-- For any mode `m` and any signed permutation `(σ, s)`, the squared Euclidean displacement
`‖g(m) - m‖²` is at most `4 ‖m‖²`. Hence a mode within radius `r` of the origin cannot be mapped
further than `2 r` away by any signed permutation in `B_d`. -/
theorem signedPerm_displacement_sq_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (m : Fin d → ℝ) :
    ∑ i, (signedPerm σ s m i - m i) ^ 2 ≤ 4 * ∑ i, m i ^ 2 := by
  have hpt : ∀ i, (signedPerm σ s m i - m i) ^ 2 ≤ 2 * (signedPerm σ s m i) ^ 2 + 2 * m i ^ 2 := by
    intro i
    nlinarith [sq_nonneg (signedPerm σ s m i + m i)]
  have hnorm : ∑ i, (signedPerm σ s m i) ^ 2 = ∑ i, m i ^ 2 := by
    simpa [sq] using signedPerm_dot σ s m m
  calc ∑ i, (signedPerm σ s m i - m i) ^ 2
      ≤ ∑ i, (2 * (signedPerm σ s m i) ^ 2 + 2 * m i ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
    _ = 2 * ∑ i, (signedPerm σ s m i) ^ 2 + 2 * ∑ i, m i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ i, m i ^ 2 := by rw [hnorm]; ring

/-- Fixed-mode / exact-sampler IMH-first soundness: if a sampler's marginal draw law `Q` already
equals the target `π` (e.g., an exact `π`-invariant IMH kernel targeting an origin-fixed unimodal
posterior without basin collapse), skipping symmetry folding and spreading leaves the output law
identical to both `π` and the symmetry-spread output. -/
theorem imh_skip_symmetry_invariant {Ω G : Type*} [MeasurableSpace Ω] [Group G] [Fintype G]
    [MulAction G Ω] {π Q : Measure Ω} [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hg : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) π π) (hQ : Q = π) :
    Q = π ∧ (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, Q.map (g • · : Ω → Ω) = π := by
  refine ⟨hQ, ?_⟩
  rw [hQ, spread_restores_iff hg]
  intro A _ _
  rfl

end Cascade.Transforms.CoordinateSymmetry

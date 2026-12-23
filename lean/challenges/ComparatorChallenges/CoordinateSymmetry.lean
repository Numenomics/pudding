import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.GroupTheory.Complement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic

/-!
Statement-only comparator challenge for `Cascade.Transforms.CoordinateSymmetry`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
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
  sorry

/-- A signed permutation preserves volume. -/
theorem signedPerm_measurePreserving {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    MeasurePreserving (signedPerm σ s) (volume : Measure (Fin d → ℝ)) volume := by
  sorry

/-- Signed permutations are orthogonal, so gradients move like points. -/
theorem signedPerm_dot {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x y : Fin d → ℝ) :
    ∑ i, signedPerm σ s x i * signedPerm σ s y i = ∑ i, x i * y i := by
  sorry

/-- `signedPerm` as a continuous linear map. -/
def signedPermL {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ((s i : ℤ) : ℝ) • ContinuousLinearMap.proj (σ i)

theorem signedPermL_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Fin d → ℝ) :
    signedPermL σ s x = signedPerm σ s x := by
  sorry

/-- Partial derivative in coordinate `i`. -/
def partialD {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The gradient at the image of a point is the image of the gradient. -/
theorem partial_signedPerm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (hsym : ∀ x, f (signedPerm σ s x) = f x)
    (x : Fin d → ℝ) :
    partialD f (signedPerm σ s x) = signedPerm σ s (partialD f x) := by
  sorry

/-- At a point that a symmetry fixes, the coordinates it exchanges have equal gradients up to its
sign. In particular the gradient vanishes where a coordinate is only negated. -/
theorem partial_fixed {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (hsym : ∀ x, f (signedPerm σ s x) = f x)
    {x : Fin d → ℝ} (hx : signedPerm σ s x = x) (i : Fin d) :
    partialD f x i = ((s i : ℤ) : ℝ) * partialD f x (σ i) := by
  sorry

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
  sorry

theorem refine_iterate_equivariant {d : ℕ} {C : Type*} {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (hsym : ∀ x, f (signedPerm σ s x) = f x)
    (seen : (Fin d → ℝ) → C) (hseen : ∀ x, seen (signedPerm σ s x) = seen x)
    (value : C → ℝ → ℝ → ℝ) (hodd : ∀ c a b, value c (-a) (-b) = -value c a b)
    (n : ℕ) (x : Fin d → ℝ) :
    (refine' f seen value)^[n] (signedPerm σ s x) =
      signedPerm σ s ((refine' f seen value)^[n] x) := by
  sorry

/-- Once all coordinates have nonzero values of different size, the image of a point under a
signed permutation determines the permutation and the signs. -/
theorem leaf_determines {d : ℕ} {x : Fin d → ℝ} (hne : ∀ i, x i ≠ 0)
    (hinj : ∀ i j, |x i| = |x j| → i = j)
    {σ τ : Equiv.Perm (Fin d)} {s t : Fin d → ℤˣ}
    (h : signedPerm σ s x = signedPerm τ t x) : σ = τ ∧ s = t := by
  sorry

/-! ## 2. Checking a candidate at random points -/

/-- Zeros of an analytic function on the line that is not zero everywhere have measure zero. -/
theorem analytic_zeros_null {h : ℝ → ℝ} (ha : AnalyticOnNhd ℝ h univ) {t₀ : ℝ} (h₀ : h t₀ ≠ 0) :
    volume {t | h t = 0} = 0 := by
  sorry

/-- If `f ∘ g` and `f` differ at `x₀ + t₀ v`, they differ at almost every point of that line. -/
theorem false_candidate_exposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (g : E →L[ℝ] E) (x₀ v : E) {t₀ : ℝ}
    (h₀ : f (g (x₀ + t₀ • v)) ≠ f (x₀ + t₀ • v)) :
    ∀ᵐ t ∂(volume : Measure ℝ), f (g (x₀ + t • v)) ≠ f (x₀ + t • v) := by
  sorry

/-- A symmetry that fails for a share `p` of independent draws is released by a check of `n` of them
with probability `(1 - p) ^ n`, so the mass that it misplaces is small on average. -/
theorem audit_damage_le {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (n : ℕ) :
    p * (1 - p) ^ n ≤ 1 / (n + 1) := by
  sorry

/-! ## 3. Spreading draws is harmless -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A map that preserves the reference measure and the density preserves the posterior. -/
theorem posterior_invariant {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : Ω → Ω}
    (hg : MeasurePreserving g μ μ) (hsym : ∀ x, f (g x) = f x) :
    MeasurePreserving g (μ.withDensity f) (μ.withDensity f) := by
  sorry

/-- Moving each draw by a symmetry that is chosen without regard to it leaves its law as it is,
whatever the law of the choice and whichever symmetries are known. -/
theorem randomize_law {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : Measure Ω} [SFinite π] {g : ι → Ω → Ω} (hg : ∀ i, MeasurePreserving (g i) π π)
    (ν : Measure ι) [IsProbabilityMeasure ν] :
    (ν.prod π).map (fun p => g p.1 p.2) = π := by
  sorry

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
  sorry

/-- A choice that is only nearly uniform: the probability of any event is off by at most the total
distance of the weights from uniform ones. `p g` is the probability of the event for a draw moved
by `g`. -/
theorem nearly_uniform_choice {ι : Type*} [Fintype ι] (w p : ι → ℝ) (u : ℝ)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) :
    |∑ i, w i * p i - ∑ i, u * p i| ≤ ∑ i, |w i - u| := by
  sorry

/-- When products of verified symmetries are all of them: a set of products of the generators that
contains the identity, and that no generator leads out of, is the group they generate. -/
theorem closed_products_are_group {G : Type*} [Group G] [Finite G] (gens P : Set G)
    (hone : 1 ∈ P) (hsub : P ⊆ Subgroup.closure gens) (hclosed : ∀ s ∈ gens, ∀ p ∈ P, s * p ∈ P) :
    P = Subgroup.closure gens := by
  sorry

/-- The levels of the search: choosing a representative of a coset and then an element of the
subgroup visits every symmetry exactly once. -/
theorem sum_over_levels {H : Subgroup G} [Fintype H] {T : Finset G}
    (hT : Subgroup.IsComplement (T : Set G) (H : Set G)) {M : Type*} [AddCommMonoid M]
    (F : G → M) : ∑ t ∈ T, ∑ h : H, F (t * h) = ∑ g : G, F g := by
  sorry

/-! ## 5. Copies count when basins are weighed -/

/-- The copies of a basin hold at most `|G| / n` times its mass if at least `n` symmetries leave
it in place. -/
theorem orbit_mass_le {π : Measure Ω} (hg : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) π π)
    {B : Set Ω} (hB : MeasurableSet B) {n : ℕ} (K : Finset G) (hn : n ≤ K.card)
    (hK : ∀ g ∈ K, ∀ x, g • x ∈ B ↔ x ∈ B) :
    n * π {x | ∃ g : G, g • x ∈ B} ≤ Fintype.card G * π B := by
  sorry

end Measure

/-- The symmetries that keep a basin, counted one level at a time: as many cosets as contain one,
times the count on the levels below. A coset that contains one and is overlooked makes the count
too low, never too high. -/
theorem card_kept_eq {G : Type*} [Group G] [Fintype G] {H S : Subgroup G} {T K : Finset G}
    (hT : Subgroup.IsComplement (T : Set G) (H : Set G))
    (hK : ∀ t, t ∈ K ↔ t ∈ T ∧ ∃ h ∈ H, t * h ∈ S) :
    Nat.card S = K.card * Nat.card (S ⊓ H : Subgroup G) := by
  sorry

/-- The rule that drops a basin, with copies. `lower` bounds the log mass of the whole posterior,
copies included, and is not raised by a count of copies. `upper` bounds one copy of the basin,
and `c` the number of its copies, both from above. -/
theorem drop_orbit {total orbit copy c lower upper τ : ℝ} (hcopy : 0 < copy) (hc : 0 < c)
    (htotal : 0 < total) (hlower : lower ≤ Real.log total) (hupper : Real.log copy ≤ upper)
    (horbit : orbit ≤ c * copy) (hgap : τ ≤ lower - (upper + Real.log c)) :
    orbit ≤ Real.exp (-τ) * total := by
  sorry

/-- Raising the lower bound by the count of copies as well can drop a basin that holds half of the
mass: a bound on the whole posterior already contains the copies. Here `c` copies of mass one face
a rest of the same mass, and all bounds are sharp. -/
theorem lower_shift_unsound (τ : ℝ) : ∃ c : ℕ, 0 < c ∧
    τ ≤ (Real.log (2 * c) + Real.log c) - (Real.log 1 + Real.log c) := by
  sorry

/-! ## 6. Why chains should share a copy -/

/-- Spread of draws pooled over groups with centres `m c`: that within the groups plus that of the
centres. -/
theorem pooled_spread {C N : ℕ} (x : Fin C → Fin N → ℝ) (m : Fin C → ℝ) (M : ℝ)
    (hm : ∀ c, ∑ i, x c i = N * m c) :
    ∑ c, ∑ i, (x c i - M) ^ 2 =
      ∑ c, ∑ i, (x c i - m c) ^ 2 + N * ∑ c, (m c - M) ^ 2 := by
  sorry

/-- Among images of a point under signed permutations, the one of largest overlap with a reference
is the closest to it. -/
theorem align_minimises_distance {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (s t : Fin d → ℤˣ)
    (x r : Fin d → ℝ)
    (h : ∑ i, signedPerm τ t x i * r i ≤ ∑ i, signedPerm σ s x i * r i) :
    ∑ i, (signedPerm σ s x i - r i) ^ 2 ≤ ∑ i, (signedPerm τ t x i - r i) ^ 2 := by
  sorry

end Cascade.Transforms.CoordinateSymmetry

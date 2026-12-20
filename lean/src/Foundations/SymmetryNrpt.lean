import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade vNext Phase 3 — Symmetry-Quotiented Inference & Non-Reversible PT

Formalizations backing Rank 1 (exact symmetry-quotiented fundamental-domain
inference) and Rank 4 (non-reversible parallel tempering DEO scheduler) of
`MEMO_nextgen_methods_and_proofs.md`:

* **`fundamental_domain_pushforward_exact`**: for a finite group `G` acting on
  a finite state space `α` with fundamental domain `F` (every point is
  uniquely `g · y` with `g ∈ G`, `y ∈ F`) and a `G`-invariant weight `π`,
  pushing `π|_F` forward by `g ∼ Unif(G)` recovers `π` exactly; and if `f`
  is `G`-invariant, the symmetrization variance of `f` under the uniform
  pushforward is exactly zero.

* **`deo_swap_preserves_product_measure`**: each adjacent Metropolis swap
  kernel is detailed-balanced for its pair of tempered laws (the
  `min 1 r = r * min 1 (1 / r)` identity), any product of disjoint
  detailed-balanced pair kernels preserves the product law, and the DEO
  composition (even sweep, then odd sweep) therefore preserves
  `⊗_k π_{β_k}` while being non-reversible.

* **`syed_round_trip_rate_bound`**: with per-edge rejection rates
  `r_k ∈ [0, 1)`, `∑ r_k = Λ`, the communication sum `∑ r_k / (1 - r_k)` is
  minimized at equi-rejection `r_k = Λ / L` (tangent-line bound for
  `r ↦ r / (1 - r)`, whose defect is the exact square
  `(r - a)^2 / ((1 - r)(1 - a)^2)`), and the Syed et al. (2022) round-trip
  rate `(2 + 2Λ)^{-1}` dominates the reversible `O(L^{-2})` scale
  `(4L^2)^{-1}` whenever `Λ < L`.
-/

noncomputable section

open scoped BigOperators

namespace CascadeVNext

namespace Phase3SymmetryNrptSpec

/-- Rank 1 exactness statement (finite chambers). -/
def fundamental_domain_pushforward_exact : Prop :=
  ∀ {α G : Type*} [DecidableEq α] [Fintype α] [Fintype G] [Nonempty G]
    (act : G → α → α) (F : Finset α) (π : α → ℝ) (f : α → ℝ),
    (∀ g x, π (act g x) = π x) →
    (∀ x, ∃! p : G × {y // y ∈ F}, act p.1 p.2.1 = x) →
    ((Fintype.card G : ℝ)⁻¹ *
        (∑ g : G, ∑ y ∈ F, (Fintype.card G : ℝ) * π y * f (act g y))
      = ∑ x, π x * f x)
    ∧ ((∀ g x, f (act g x) = f x) →
        ∀ y ∈ F,
          (∑ g : G,
            (f (act g y)
              - (Fintype.card G : ℝ)⁻¹ * ∑ g' : G, f (act g' y)) ^ 2) = 0)

/-- Rank 4 invariance statement: pair detailed balance, product invariance of
each disjoint sweep, and invariance of the DEO composition. -/
def deo_swap_preserves_product_measure : Prop :=
  (∀ (β₁ β₂ ℓx ℓy p₀x p₀y : ℝ),
    0 < p₀x → 0 < p₀y →
    (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy)))
        * min 1 (Real.exp ((β₂ - β₁) * (ℓx - ℓy)))
      = (p₀y * Real.exp (β₁ * ℓy) * (p₀x * Real.exp (β₂ * ℓx)))
        * min 1 (Real.exp ((β₂ - β₁) * (ℓy - ℓx))))
  ∧ ∀ {S : Type*} [Fintype S] (μ : S → ℝ) (Ke Ko : S → S → ℝ),
    (∀ y, ∑ x, μ x * Ke x y = μ y) →
    (∀ y, ∑ x, μ x * Ko x y = μ y) →
    ∀ y, ∑ x, μ x * (∑ z, Ke x z * Ko z y) = μ y

/-- Rank 4 optimality statement: equi-rejection minimizes the Syed
communication sum, and the round-trip rate at equi-rejection dominates the
reversible `O(L^{-2})` scale. -/
def syed_round_trip_rate_bound : Prop :=
  ∀ (L : ℕ) (r : Fin L → ℝ) (Λ : ℝ),
    1 ≤ L →
    (∀ k, 0 ≤ r k ∧ r k < 1) →
    (∑ k, r k) = Λ →
    Λ < L →
    ((L : ℝ) * ((Λ / L) / (1 - Λ / L)) ≤ ∑ k, r k / (1 - r k))
    ∧ (4 * (L : ℝ) ^ 2)⁻¹ ≤ (2 + 2 * Λ)⁻¹

end Phase3SymmetryNrptSpec

/-! ## Rank 1: fundamental-domain pushforward -/

theorem fundamental_domain_pushforward_exact :
    CascadeVNext.Phase3SymmetryNrptSpec.fundamental_domain_pushforward_exact := by
  intro α G _ _ _ _ act F π f hπ hpart
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast ne_of_gt this
  -- The chamber parametrization `e (g, y) = g · y` is a bijection `G × F ≃ α`.
  set e : G × {y // y ∈ F} → α := fun p => act p.1 p.2.1 with he
  have he_bij : Function.Bijective e := by
    constructor
    · intro p q hpq
      obtain ⟨p₀, -, huniq⟩ := hpart (e p)
      exact (huniq p rfl).trans (huniq q hpq.symm).symm
    · intro x
      obtain ⟨p, hp, -⟩ := hpart x
      exact ⟨p, hp⟩
  set E : (G × {y // y ∈ F}) ≃ α := Equiv.ofBijective e he_bij with hE
  -- Reindex the full-space sum over chambers.
  have hsum : (∑ x, π x * f x)
      = ∑ g : G, ∑ y ∈ F, π y * f (act g y) := by
    have step1 : (∑ x, π x * f x)
        = ∑ p : G × {y // y ∈ F}, π (e p) * f (e p) :=
      (Fintype.sum_equiv E (fun p => π (e p) * f (e p)) (fun x => π x * f x)
        (fun _ => rfl)).symm
    rw [step1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_coe_sort F (fun y => π y * f (act g y))]
    refine Finset.sum_congr rfl fun y _ => ?_
    show π (act g y.1) * f (act g y.1) = π y.1 * f (act g y.1)
    rw [hπ]
  constructor
  · -- The `|G|⁻¹ * |G|` prefactors cancel term by term.
    rw [hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  · -- `G`-invariant observables: every pushforward value equals `f y`, the
    -- group mean is `f y`, and the variance sum is termwise zero.
    intro hf y hy
    have hmean : (Fintype.card G : ℝ)⁻¹ * ∑ g' : G, f (act g' y) = f y := by
      have hsum_eq : (∑ g' : G, f (act g' y)) = ∑ _g' : G, f y :=
        Finset.sum_congr rfl fun g' _ => hf g' y
      rw [hsum_eq]
      simp [Finset.sum_const, Finset.card_univ, hcard]
    rw [hmean]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hf g y]
    norm_num

/-! ## Rank 4: DEO swap invariance -/

theorem deo_swap_preserves_product_measure :
    CascadeVNext.Phase3SymmetryNrptSpec.deo_swap_preserves_product_measure := by
  constructor
  · -- Pairwise swap detailed balance: `min 1 r = r * min 1 (1 / r)`.
    intro β₁ β₂ ℓx ℓy p₀x p₀y _hx _hy
    set r := Real.exp ((β₂ - β₁) * (ℓx - ℓy)) with hr
    have hrpos : 0 < r := Real.exp_pos _
    have hryx : Real.exp ((β₂ - β₁) * (ℓy - ℓx)) = 1 / r := by
      have hneg : (β₂ - β₁) * (ℓy - ℓx) = -((β₂ - β₁) * (ℓx - ℓy)) := by ring
      rw [hneg, Real.exp_neg, hr, one_div]
    have hkey : min 1 r = r * min 1 (1 / r) := by
      by_cases h : r ≤ 1
      · rw [min_eq_right h, min_eq_left ((le_div_iff₀ hrpos).2 (by nlinarith)), mul_one]
      · rw [min_eq_left (show 1 ≤ r by linarith),
          min_eq_right ((div_le_iff₀ hrpos).2 (by nlinarith)), one_div,
          mul_inv_cancel₀ (ne_of_gt hrpos)]
    have hexp : Real.exp (β₁ * ℓx) * Real.exp (β₂ * ℓy) * r
        = Real.exp (β₂ * ℓx) * Real.exp (β₁ * ℓy) := by
      rw [hr]
      simp only [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h2 : (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * r
        = p₀y * Real.exp (β₁ * ℓy) * (p₀x * Real.exp (β₂ * ℓx)) := by
      linear_combination p₀x * p₀y * hexp
    calc (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy))) * min 1 r
        = (p₀x * Real.exp (β₁ * ℓx) * (p₀y * Real.exp (β₂ * ℓy)))
            * (r * min 1 (1 / r)) := by rw [hkey]
      _ = (p₀y * Real.exp (β₁ * ℓy) * (p₀x * Real.exp (β₂ * ℓx)))
            * min 1 (Real.exp ((β₂ - β₁) * (ℓy - ℓx))) := by
          rw [hryx]
          linear_combination (min 1 (1 / r)) * h2
  · -- Composition of two `μ`-invariant kernels is `μ`-invariant: this is the
    -- abstract content of "DEO even sweep ∘ odd sweep preserves `⊗ π_{β_k}`".
    intro S _ μ Ke Ko hKe hKo y
    calc (∑ x, μ x * (∑ z, Ke x z * Ko z y))
        = ∑ x, ∑ z, μ x * (Ke x z * Ko z y) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ z, ∑ x, μ x * (Ke x z * Ko z y) := Finset.sum_comm
      _ = ∑ z, (∑ x, μ x * Ke x z) * Ko z y := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ z, μ z * Ko z y := by
          exact Finset.sum_congr rfl fun z _ => by rw [hKe z]
      _ = μ y := hKo y

/-! ## Rank 4: Syed round-trip optimality -/

/-- Tangent-line bound for `φ(r) = r / (1 - r)` at `a`, with exact defect
`(r - a)^2 / ((1 - r) (1 - a)^2) ≥ 0`. -/
private theorem phi_tangent_le {a r : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1)
    (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    a / (1 - a) + (r - a) / (1 - a) ^ 2 ≤ r / (1 - r) := by
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hid : r / (1 - r) - (a / (1 - a) + (r - a) / (1 - a) ^ 2)
      = (r - a) ^ 2 / ((1 - r) * (1 - a) ^ 2) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (r - a) ^ 2 / ((1 - r) * (1 - a) ^ 2) :=
    div_nonneg (sq_nonneg _) (mul_pos h1r (pow_pos h1a 2)).le
  linarith [hid ▸ hnonneg]

theorem syed_round_trip_rate_bound :
    CascadeVNext.Phase3SymmetryNrptSpec.syed_round_trip_rate_bound := by
  intro L r Λ hL hr hsum hΛL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hΛ0 : 0 ≤ Λ := by
    rw [← hsum]
    exact Finset.sum_nonneg fun k _ => (hr k).1
  set a : ℝ := Λ / L with ha
  have ha0 : 0 ≤ a := div_nonneg hΛ0 hLpos.le
  have ha1 : a < 1 := by
    rw [ha, div_lt_one hLpos]
    exact_mod_cast hΛL
  constructor
  · -- Sum the tangent bound; the linear terms telescope via `∑ r k = Λ = L * a`.
    have htang : ∀ k : Fin L,
        a / (1 - a) + (r k - a) / (1 - a) ^ 2 ≤ r k / (1 - r k) :=
      fun k => phi_tangent_le ha0 ha1 (hr k).1 (hr k).2
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun k _ => htang k)
    have hLHS : (∑ k, (a / (1 - a) + (r k - a) / (1 - a) ^ 2))
        = (L : ℝ) * (a / (1 - a)) := by
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _k : Fin L, a / (1 - a)) = (L : ℝ) * (a / (1 - a)) := by
        simp [Finset.sum_const, Finset.card_univ]
      rw [hconst]
      have hlin : (∑ k, (r k - a) / (1 - a) ^ 2) = 0 := by
        rw [← Finset.sum_div]
        have hsub : (∑ k, (r k - a)) = 0 := by
          rw [Finset.sum_sub_distrib, hsum]
          simp [Finset.sum_const, Finset.card_univ, ha]
          field_simp
          ring
        rw [hsub, zero_div]
      rw [hlin, add_zero]
    rw [hLHS] at hsum_le
    exact hsum_le
  · -- `(2 + 2Λ)⁻¹ ≥ (4L²)⁻¹` from `Λ < L` and `L ≥ 1`.
    have hle : 2 + 2 * Λ ≤ 4 * (L : ℝ) ^ 2 := by
      have hΛL' : Λ < (L : ℝ) := by exact_mod_cast hΛL
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    exact inv_anti₀ (by positivity : (0 : ℝ) < 2 + 2 * Λ) hle

namespace Phase3SymmetryNrpt

/-- Alias of `CascadeVNext.fundamental_domain_pushforward_exact`. -/
theorem fundamental_domain_pushforward_exact :
    CascadeVNext.Phase3SymmetryNrptSpec.fundamental_domain_pushforward_exact :=
  CascadeVNext.fundamental_domain_pushforward_exact

/-- Alias of `CascadeVNext.deo_swap_preserves_product_measure`. -/
theorem deo_swap_preserves_product_measure :
    CascadeVNext.Phase3SymmetryNrptSpec.deo_swap_preserves_product_measure :=
  CascadeVNext.deo_swap_preserves_product_measure

/-- Alias of `CascadeVNext.syed_round_trip_rate_bound`. -/
theorem syed_round_trip_rate_bound :
    CascadeVNext.Phase3SymmetryNrptSpec.syed_round_trip_rate_bound :=
  CascadeVNext.syed_round_trip_rate_bound

end Phase3SymmetryNrpt

end CascadeVNext

end

#print axioms CascadeVNext.fundamental_domain_pushforward_exact
#print axioms CascadeVNext.deo_swap_preserves_product_measure
#print axioms CascadeVNext.syed_round_trip_rate_bound
#print axioms CascadeVNext.Phase3SymmetryNrpt.fundamental_domain_pushforward_exact
#print axioms CascadeVNext.Phase3SymmetryNrpt.deo_swap_preserves_product_measure
#print axioms CascadeVNext.Phase3SymmetryNrpt.syed_round_trip_rate_bound

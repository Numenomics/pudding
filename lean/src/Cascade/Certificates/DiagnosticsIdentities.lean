import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Exact Diagnostic Identities (10WH Win #6)

This module formalizes the algebraic and order-theoretic identities underlying the
O(N) / O(N log N) diagnostic optimizations in `numenomics-diag`:

1. **Stein Control-Variate Fold-Mean Identity** (`cascade_audit.rs::cv_fold_mean`):
   Evaluating the weighted fold mean of `θ_i - βᵀ s_i` reduces from an `O(n d²)`
   per-sample matrix-vector loop to `O(n d + d²)` by pulling `β` outside the sample sum:
   `∑_i w_i (θ_{i,j} - ∑_a β_{a,j} s_{i,a}) = (∑_i w_i θ_{i,j}) - ∑_a β_{a,j} (∑_i w_i s_{i,a})`.
   We prove the general weighted form, the normalized-weight form, the unweighted `1/n` form,
   and the single-pass weighted variance expansion used in `stein_moments`.

2. **Straggler Suffix-Sum Counting Identity** (`straggler.rs::compute_straggler_telemetry`):
   Counting surviving units `|{u : c_u ≥ t}|` across `t = 1..=T` reduces from `O(T U)`
   nested scans to an `O(T + U)` histogram plus reverse suffix scan:
   - `|{u : t ≤ c_u}| = ∑_{k=t}^T |{u : c_u = k}|` when `∀ u, c_u ≤ T`,
   - `alive(T) = hist(T)` and `alive(t) = alive(t + 1) + hist(t)` for `t < T`,
   - Clamping raw counts at `T` leaves `t ≤ min(raw_u, T) ↔ t ≤ raw_u` exact for `t ≤ T`,
   - `∑_{t=1}^T alive(t) = ∑_u c_u`.

3. **Folded-Rank Two-Way Merge Order Identity** (`rhat.rs` / `ess.rs`):
   Given sorted draws `a_0 ≤ a_1 ≤ … ≤ a_{n-1}` and any pivot `m` (in particular the median):
   - `i ↦ |a_i - m|` is antitone on `{i : a_i ≤ m}` (hence non-decreasing when traversed downward),
   - `i ↦ |a_i - m|` is monotone on `{i : m ≤ a_i}` (non-decreasing when traversed upward),
   - Every index lies in either `{i : a_i ≤ m}` or `{i : m < a_i}`, justifying an `O(n)`
     two-way merge of the two sorted halves for folded ranks without a second `O(n log n)` sort,
   - Scaling by `1/2` before subtracting (`|x/2 - m/2|`) strictly preserves both order and tie
     equality of `|x - m|`, preventing floating-point overflow on extreme finite draws.
-/

open scoped BigOperators

namespace Cascade.Certificates.DiagnosticsIdentities

/-! ## 1. Stein Control-Variate Fold-Mean & Weighted Variance Identities -/

/-- Exact weighted Stein control-variate fold-mean identity:
`∑_i w_i (θ_{i,j} - ∑_a β_{a,j} s_{i,a}) = (∑_i w_i θ_{i,j}) - ∑_a β_{a,j} (∑_i w_i s_{i,a})`.
Justifies replacing the `O(n d²)` inner loop in `cv_fold_mean` with `O(n d + d²)`. -/
theorem stein_cv_fold_mean_weighted {n d : ℕ}
    (w : Fin n → ℝ) (θ s : Fin n → Fin d → ℝ) (β : Fin d → Fin d → ℝ) (j : Fin d) :
    ∑ i : Fin n, w i * (θ i j - ∑ a : Fin d, β a j * s i a) =
      (∑ i : Fin n, w i * θ i j) - ∑ a : Fin d, β a j * (∑ i : Fin n, w i * s i a) := by
  have h1 : ∀ i : Fin n,
      w i * (θ i j - ∑ a : Fin d, β a j * s i a) =
        w i * θ i j - ∑ a : Fin d, β a j * (w i * s i a) := by
    intro i
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]

/-- Normalized-weight Stein control-variate fold-mean identity matching `cv_fold_mean`
with normalized fold weights `w_i / W`. -/
theorem stein_cv_fold_mean_normalized {n d : ℕ}
    (w : Fin n → ℝ) (W : ℝ) (θ s : Fin n → Fin d → ℝ) (β : Fin d → Fin d → ℝ) (j : Fin d) :
    ∑ i : Fin n, (w i / W) * (θ i j - ∑ a : Fin d, β a j * s i a) =
      (∑ i : Fin n, (w i / W) * θ i j) -
        ∑ a : Fin d, β a j * (∑ i : Fin n, (w i / W) * s i a) :=
  stein_cv_fold_mean_weighted (fun i => w i / W) θ s β j

/-- Unweighted `(1/n)` Stein control-variate fold-mean identity:
`(1/n) ∑_i (θ_{i,j} - ⟨β_j, s_i⟩) = ((1/n) ∑_i θ_{i,j}) - ⟨β_j, (1/n) ∑_i s_i⟩`. -/
theorem stein_cv_fold_mean_unweighted {n d : ℕ}
    (θ s : Fin n → Fin d → ℝ) (β : Fin d → Fin d → ℝ) (j : Fin d) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i j - ∑ a : Fin d, β a j * s i a) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, θ i j) -
        ∑ a : Fin d, β a j * ((n : ℝ)⁻¹ * ∑ i : Fin n, s i a) := by
  have h := stein_cv_fold_mean_weighted (fun _ : Fin n => (n : ℝ)⁻¹) θ s β j
  simpa only [← Finset.mul_sum] using h

/-- Single-pass weighted second-central-moment expansion used to fuse `stein_moments`
passes over row-major draws and scores:
`∑_i w_i² (h_i - μ)² = (∑_i w_i² h_i²) - 2 μ (∑_i w_i² h_i) + μ² (∑_i w_i²)`. -/
theorem weighted_central_sq_expansion {n : ℕ} (w h : Fin n → ℝ) (μ : ℝ) :
    ∑ i : Fin n, w i ^ 2 * (h i - μ) ^ 2 =
      (∑ i : Fin n, w i ^ 2 * h i ^ 2) -
        2 * μ * (∑ i : Fin n, w i ^ 2 * h i) +
        μ ^ 2 * (∑ i : Fin n, w i ^ 2) := by
  have hexp : ∀ i : Fin n,
      w i ^ 2 * (h i - μ) ^ 2 =
        w i ^ 2 * h i ^ 2 - 2 * μ * (w i ^ 2 * h i) + μ ^ 2 * w i ^ 2 := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ## 2. Straggler Suffix-Sum Counting Identity -/

/-- Exact straggler survival histogram identity:
when every unit's clamped count satisfies `c_u ≤ T`, the number of units with `c_u ≥ t`
equals the suffix sum `∑_{k=t}^T |{u : c_u = k}|`.
Justifies replacing the `O(T U)` nested filter loop with an `O(T + U)` histogram + reverse scan. -/
theorem straggler_suffix_sum_card {U : ℕ} (c : Fin U → ℕ) (T t : ℕ)
    (hbound : ∀ u : Fin U, c u ≤ T) :
    (Finset.univ.filter (fun u : Fin U => t ≤ c u)).card =
      ∑ k ∈ Finset.Icc t T, (Finset.univ.filter (fun u : Fin U => c u = k)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro ht
      exact ⟨c u, ⟨ht, hbound u⟩, rfl⟩
    · rintro ⟨k, ⟨htk, _⟩, hck⟩
      omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)

/-- Base case of the reverse suffix scan at `t = T`:
when `∀ u, c_u ≤ T`, `|{u : T ≤ c_u}| = |{u : c_u = T}|`. -/
theorem straggler_suffix_base {U : ℕ} (c : Fin U → ℕ) (T : ℕ)
    (hbound : ∀ u : Fin U, c u ≤ T) :
    (Finset.univ.filter (fun u : Fin U => T ≤ c u)).card =
      (Finset.univ.filter (fun u : Fin U => c u = T)).card := by
  rw [straggler_suffix_sum_card c T T hbound]
  simp

/-- Inductive step of the reverse suffix scan (`O(1)` per time step):
`alive(t) = alive(t + 1) + hist(t)` for every `t < T`. -/
theorem straggler_suffix_step {U : ℕ} (c : Fin U → ℕ) (T t : ℕ)
    (ht : t < T) (hbound : ∀ u : Fin U, c u ≤ T) :
    (Finset.univ.filter (fun u : Fin U => t ≤ c u)).card =
      (Finset.univ.filter (fun u : Fin U => t + 1 ≤ c u)).card +
        (Finset.univ.filter (fun u : Fin U => c u = t)).card := by
  rw [straggler_suffix_sum_card c T t hbound,
    straggler_suffix_sum_card c T (t + 1) hbound]
  have hIcc : Finset.Icc t T = insert t (Finset.Icc (t + 1) T) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t ∉ Finset.Icc (t + 1) T := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

/-- Clamping raw step counts to `T` leaves the survival predicate `t ≤ c_u` exact for all `t ≤ T`. -/
theorem straggler_clamp_exact (raw T t : ℕ) (ht : t ≤ T) :
    t ≤ min raw T ↔ t ≤ raw := by
  simp only [le_min_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩

/-- Sum of surviving counts over `t = 1..=T` equals the sum of clamped completed steps:
`∑_{t=1}^T |{u : t ≤ c_u}| = ∑_u c_u` when `∀ u, c_u ≤ T`. -/
theorem straggler_sum_alive_eq_sum_steps {U : ℕ} (c : Fin U → ℕ) (T : ℕ)
    (hbound : ∀ u : Fin U, c u ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (Finset.univ.filter (fun u : Fin U => t ≤ c u)).card =
      ∑ u : Fin U, c u := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfilt : (Finset.Icc 1 T).filter (fun t => t ≤ c u) = Finset.Icc 1 (c u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hu := hbound u
    omega
  rw [← Finset.card_filter, hfilt, Nat.card_Icc]
  omega

/-! ## 3. Folded-Rank Two-Way Merge Order Identity -/

/-- On the left side of a pivot `m` (`a j ≤ m`), a sorted sequence `a` has non-increasing
folded distance `|a i - m|`: `i ≤ j → |a j - m| ≤ |a i - m|`.
Traversing indices downward from the split point therefore produces `|a i - m|` in
non-decreasing order without re-sorting. -/
theorem folded_left_antitone {n : ℕ} {a : Fin n → ℝ} (hmono : Monotone a) (m : ℝ)
    {i j : Fin n} (hij : i ≤ j) (hj : a j ≤ m) :
    |a j - m| ≤ |a i - m| := by
  have hi : a i ≤ m := (hmono hij).trans hj
  rw [abs_of_nonpos (sub_nonpos.mpr hj), abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith [hmono hij]

/-- On the right side of a pivot `m` (`m ≤ a i`), a sorted sequence `a` has non-decreasing
folded distance `|a i - m|`: `i ≤ j → |a i - m| ≤ |a j - m|`. -/
theorem folded_right_monotone {n : ℕ} {a : Fin n → ℝ} (hmono : Monotone a) (m : ℝ)
    {i j : Fin n} (hij : i ≤ j) (hi : m ≤ a i) :
    |a i - m| ≤ |a j - m| := by
  have hj : m ≤ a j := hi.trans (hmono hij)
  rw [abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg (sub_nonneg.mpr hj)]
  linarith [hmono hij]

/-- Contiguous split-index partition for a sorted sequence: if `split` is the first index with
`m < a i` (equivalently `∀ i < split, a i ≤ m` and `∀ i ≥ split, m ≤ a i`), then the left
prefix reversed and the right suffix are both non-decreasing in `|a i - m|`. -/
theorem folded_split_two_monotone_halves {n : ℕ} {a : Fin n → ℝ} (hmono : Monotone a) (m : ℝ)
    (split : ℕ) (hleft : ∀ i : Fin n, i.val < split → a i ≤ m)
    (hright : ∀ i : Fin n, split ≤ i.val → m ≤ a i) :
    (∀ i j : Fin n, i ≤ j → j.val < split → |a j - m| ≤ |a i - m|) ∧
    (∀ i j : Fin n, i ≤ j → split ≤ i.val → |a i - m| ≤ |a j - m|) :=
  ⟨fun _ _ hij hj => folded_left_antitone hmono m hij (hleft _ hj),
   fun _ _ hij hi => folded_right_monotone hmono m hij (hright _ hi)⟩

/-- Half-scaling before subtraction (`|x * 0.5 - m * 0.5|`) strictly preserves folded-rank
order inequalities. Used in `rhat.rs` to prevent overflow on `±1e308` draws without
distorting rank order. -/
theorem folded_half_scale_le_iff (x y m : ℝ) :
    |x * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| ≤ |y * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| ↔
      |x - m| ≤ |y - m| := by
  have hx : |x * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| = (1 / 2 : ℝ) * |x - m| := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_comm]
  have hy : |y * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| = (1 / 2 : ℝ) * |y - m| := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_comm]
  rw [hx, hy]
  constructor <;> intro h <;> linarith

/-- Half-scaling before subtraction strictly preserves folded-rank tie classes. -/
theorem folded_half_scale_eq_iff (x y m : ℝ) :
    |x * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| = |y * (1 / 2 : ℝ) - m * (1 / 2 : ℝ)| ↔
      |x - m| = |y - m| := by
  constructor
  · intro h
    exact le_antisymm
      ((folded_half_scale_le_iff x y m).mp h.le)
      ((folded_half_scale_le_iff y x m).mp h.symm.le)
  · intro h
    exact le_antisymm
      ((folded_half_scale_le_iff x y m).mpr h.le)
      ((folded_half_scale_le_iff y x m).mpr h.symm.le)

end Cascade.Certificates.DiagnosticsIdentities

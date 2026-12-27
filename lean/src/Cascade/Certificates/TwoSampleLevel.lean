import Cascade.Certificates.UndiscoveredBasins
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deterministic Algebra & Bounded-Differences Invariants for Two-Sample Mann–Whitney Level Screening

Formalizes the **deterministic algebraic, single-entry bounded-differences, and refinement
invariants** behind `same_level_two_sample` in
`numenomics-cascade/src/cascade/engine/basin_evidence.rs`:

1. The empirical two-sample Mann–Whitney statistic
   `p̂(x, y) = (1 / (m n)) ∑_i ∑_j K(x_i, y_j)` lies in `[0, 1]` and satisfies
   `p̂(x, y) + p̂(y, x) = 1`, so `|p̂(x, y) - 1/2|` is symmetric.
2. Modifying a single observation in `x` shifts `p̂(x, y)` by at most `1 / m`;
   modifying a single observation in `y` shifts `p̂(x, y)` by at most `1 / n`.
3. For positive real arguments `m, n > 0`, the harmonic combination
   `n_eff = m n / (m + n)` is symmetric, satisfies `n_eff ≤ min(m, n)`, and obeys the
   rational identities `m (1/m)² + n (1/n)² = n_eff⁻¹` and
   `2 ε² / (m (1/m)² + n (1/n)²) = 2 n_eff ε²`.
4. Any grouping predicate that never merges distinct true basins (e.g., when gated by a
   sound barrier check) preserves label refinement and therefore preserves
   `UndiscoveredBasins.singletonCount_le_of_refines`.

**Scope note:** This module proves only the deterministic range, symmetry, single-coordinate
bounded-differences, rational exponent algebra, and label-refinement properties above. It
does **not** formalize McDiarmid's probabilistic concentration inequality, null-hypothesis
expectation `E[p̂] = 1/2`, or finite-sample calibration when substituting estimated ESS for
autocorrelated MCMC draws.
-/

namespace Cascade.Certificates.TwoSampleLevel

open scoped BigOperators
open Finset

/-- Pairwise Mann–Whitney tie-splitting kernel `K(x, y) ∈ {0, 1/2, 1}`. -/
noncomputable def mwKernel (x y : ℝ) : ℝ :=
  if y < x then 1 else if x = y then (1 / 2 : ℝ) else 0

theorem mwKernel_nonneg (x y : ℝ) : 0 ≤ mwKernel x y := by
  unfold mwKernel
  split_ifs <;> norm_num

theorem mwKernel_le_one (x y : ℝ) : mwKernel x y ≤ 1 := by
  unfold mwKernel
  split_ifs <;> norm_num

theorem mwKernel_antisymm (x y : ℝ) : mwKernel x y + mwKernel y x = 1 := by
  unfold mwKernel
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have h1 : ¬ y < x := not_lt_of_gt hlt
    have h2 : x ≠ y := ne_of_lt hlt
    simp [hlt, h1, h2]
  · simp
    norm_num
  · have h1 : ¬ x < y := not_lt_of_gt hgt
    have h3 : y ≠ x := ne_of_lt hgt
    simp [hgt, h1, h3]

theorem mwKernel_abs_sub_le_one (x₁ x₂ y : ℝ) : |mwKernel x₁ y - mwKernel x₂ y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [mwKernel_nonneg x₁ y, mwKernel_le_one x₁ y,
    mwKernel_nonneg x₂ y, mwKernel_le_one x₂ y]

/-- Empirical two-sample Mann–Whitney U-statistic `p̂(x, y)`. -/
noncomputable def mwStat {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, mwKernel (x i) (y j)) / ((m : ℝ) * (n : ℝ))

theorem mwStat_range {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    0 ≤ mwStat x y ∧ mwStat x y ≤ 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm' hn'
  unfold mwStat
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mwKernel_nonneg _ _) (le_of_lt hmn)
  · rw [div_le_one hmn]
    calc ∑ i : Fin m, ∑ j : Fin n, mwKernel (x i) (y j)
        ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => mwKernel_le_one _ _
      _ = (m : ℝ) * (n : ℝ) := by simp

theorem mwStat_antisymm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    mwStat x y + mwStat y x = 1 := by
  have hmn : ((m : ℝ) * (n : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  unfold mwStat
  rw [mul_comm (n : ℝ) (m : ℝ), ← add_div]
  rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, mwKernel_antisymm]
  simp [hmn]

theorem mwStat_abs_sub_half_symm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    |mwStat x y - 1 / 2| = |mwStat y x - 1 / 2| := by
  have h := mwStat_antisymm hm hn x y
  have heq : mwStat y x - 1 / 2 = -(mwStat x y - 1 / 2) := by linarith
  rw [heq, abs_neg]

/-- Changing a single sample `x i` shifts `mwStat x y` by at most `1 / m`. -/
theorem mwStat_bounded_diff_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (i₀ : Fin m) (v : ℝ) :
    |mwStat (Function.update x i₀ v) y - mwStat x y| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm' hn'
  unfold mwStat
  rw [← sub_div, abs_div, abs_of_pos hmn]
  have hdiff :
      (∑ i : Fin m, ∑ j : Fin n, mwKernel (Function.update x i₀ v i) (y j)) -
      (∑ i : Fin m, ∑ j : Fin n, mwKernel (x i) (y j)) =
      ∑ j : Fin n, (mwKernel v (y j) - mwKernel (x i₀) (y j)) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i₀]
    · simp [Function.update_self, Finset.sum_sub_distrib]
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · intro h; exact absurd (mem_univ i₀) h
  rw [hdiff]
  have hbound : |∑ j : Fin n, (mwKernel v (y j) - mwKernel (x i₀) (y j))| ≤ (n : ℝ) := by
    calc |∑ j : Fin n, (mwKernel v (y j) - mwKernel (x i₀) (y j))|
        ≤ ∑ j : Fin n, |mwKernel v (y j) - mwKernel (x i₀) (y j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => mwKernel_abs_sub_le_one v (x i₀) (y j)
      _ = (n : ℝ) := by simp
  calc |∑ j : Fin n, (mwKernel v (y j) - mwKernel (x i₀) (y j))| / ((m : ℝ) * (n : ℝ))
      ≤ (n : ℝ) / ((m : ℝ) * (n : ℝ)) := div_le_div_of_nonneg_right hbound (le_of_lt hmn)
    _ = 1 / (m : ℝ) := by field_simp [ne_of_gt hm', ne_of_gt hn']

/-- Changing a single sample `y j` shifts `mwStat x y` by at most `1 / n`. -/
theorem mwStat_bounded_diff_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (j₀ : Fin n) (v : ℝ) :
    |mwStat x (Function.update y j₀ v) - mwStat x y| ≤ 1 / (n : ℝ) := by
  have h1 := mwStat_antisymm hm hn x (Function.update y j₀ v)
  have h2 := mwStat_antisymm hm hn x y
  have heq : mwStat x (Function.update y j₀ v) - mwStat x y =
      -(mwStat (Function.update y j₀ v) x - mwStat y x) := by linarith
  rw [heq, abs_neg]
  exact mwStat_bounded_diff_left hn hm y x j₀ v

/-- Harmonic effective two-sample size `n_eff = m n / (m + n)`. -/
noncomputable def effectiveTwoSample (m n : ℝ) : ℝ :=
  (m * n) / (m + n)

theorem effectiveTwoSample_symm (m n : ℝ) :
    effectiveTwoSample m n = effectiveTwoSample n m := by
  unfold effectiveTwoSample
  ring

/-- `effectiveTwoSample m n` is bounded above by `min m n` for `m, n > 0`. -/
theorem effectiveTwoSample_le_min {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    effectiveTwoSample m n ≤ min m n := by
  unfold effectiveTwoSample
  rw [le_min_iff]
  have hsum : 0 < m + n := add_pos hm hn
  constructor
  · rw [div_le_iff₀ hsum]
    nlinarith
  · rw [div_le_iff₀ hsum]
    nlinarith

/-- Rational identity for the sum of squared coordinate bounds:
`m (1/m)^2 + n (1/n)^2 = (effectiveTwoSample m n)⁻¹`. -/
theorem sum_sq_bounded_diffs {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    m * (1 / m) ^ 2 + n * (1 / n) ^ 2 = (effectiveTwoSample m n)⁻¹ := by
  unfold effectiveTwoSample
  have hm' : m ≠ 0 := ne_of_gt hm
  have hn' : n ≠ 0 := ne_of_gt hn
  have hsum : m + n ≠ 0 := ne_of_gt (add_pos hm hn)
  field_simp [hm', hn', hsum]
  ring

/-- Rational exponent simplification:
`2 ε² / (m (1/m)² + n (1/n)²) = 2 * effectiveTwoSample m n * ε²`. -/
theorem mcdiarmid_exponent_eq {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (eps : ℝ) :
    2 * eps ^ 2 / (m * (1 / m) ^ 2 + n * (1 / n) ^ 2) = 2 * effectiveTwoSample m n * eps ^ 2 := by
  rw [sum_sq_bounded_diffs hm hn, div_inv_eq_mul]
  ring

/-- Any grouping rule `groupLabel` that refines `trueBasin` (never merges indices from distinct
true basins) preserves the singleton lower bound of `UndiscoveredBasins`. -/
theorem singletonCount_le_of_barrier_guarded
    {ι β γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
    (trueBasin : ι → β) (groupLabel : ι → γ)
    (hbarrier : ∀ i j, groupLabel i = groupLabel j → trueBasin i = trueBasin j) :
    UndiscoveredBasins.singletonCount trueBasin ≤ UndiscoveredBasins.singletonCount groupLabel :=
  UndiscoveredBasins.singletonCount_le_of_refines trueBasin groupLabel hbarrier

end Cascade.Certificates.TwoSampleLevel

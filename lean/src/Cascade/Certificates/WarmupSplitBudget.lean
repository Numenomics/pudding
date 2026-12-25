import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Warmup split budget between basin search and kernel adaptation

On time-capped or evaluation-capped Cascade v0.6 runs, basin search and kernel warmup share a
limited warmup window `window ≤ left`, where `left` is the remaining budget of the run.

The integer kernels `v06_search_share` and `v06_kernel_warmup_share` (verified at the MIR level
in `numenomics-kernels::warmup_split`) allocate:
- `searchShare window left = min window (left - 2 * (left / 5))` to the basin search, so the
  search stays within the warmup window and always leaves at least `2 * (left / 5)` for the rest
  of the run;
- `kernelWarmupShare window left = min left (max window (2 * (left / 5)))` to the sampling
  kernel's warmup once the search finishes, guaranteeing the kernel at least two fifths of the
  remaining budget (even if the search consumed the entire warmup window), never exceeding `left`,
  and leaving at least three fifths of the post-search budget for production when the floor binds.

This certificate establishes both the exact discrete integer invariants (matching the Rust MIR
implementation) and the continuous real-valued budget bounds, including the exact `≤ 8/5` unit
rounding gap (at most `1.6 µs` when expressed in microseconds).
-/

namespace Cascade.Certificates.WarmupSplitBudget

/-! ## 1. Discrete integer split (`numenomics_kernels::warmup_split`) -/

/-- Minimum kernel warmup reserve out of `left` remaining units: `2 * ⌊left / 5⌋`. -/
def floorOf (left : ℕ) : ℕ :=
  2 * (left / 5)

/-- Exact model of `numenomics_kernels::warmup_split::v06_search_share`. -/
def searchShare (window left : ℕ) : ℕ :=
  if window < left - floorOf left then window else left - floorOf left

/-- Exact model of `numenomics_kernels::warmup_split::v06_kernel_warmup_share`. -/
def kernelWarmupShare (window left : ℕ) : ℕ :=
  if left < window then left else if floorOf left < window then window else floorOf left

theorem floorOf_bounds (left : ℕ) :
    5 * floorOf left ≤ 2 * left ∧ 2 * left ≤ 5 * floorOf left + 8 := by
  unfold floorOf
  omega

theorem floorOf_pos {left : ℕ} (h : 5 ≤ left) : 0 < floorOf left := by
  unfold floorOf
  omega

theorem searchShare_le_window (window left : ℕ) :
    searchShare window left ≤ window := by
  unfold searchShare floorOf
  split_ifs <;> omega

theorem searchShare_preserves_floor (window left : ℕ) :
    searchShare window left + floorOf left ≤ left := by
  unfold searchShare floorOf
  split_ifs <;> omega

theorem kernelWarmupShare_ge_floor (window left : ℕ) :
    floorOf left ≤ kernelWarmupShare window left := by
  unfold kernelWarmupShare floorOf
  split_ifs <;> omega

theorem kernelWarmupShare_le_left (window left : ℕ) :
    kernelWarmupShare window left ≤ left := by
  unfold kernelWarmupShare floorOf
  split_ifs <;> omega

theorem kernelWarmupShare_ge_window {window left : ℕ} (h : window ≤ left) :
    window ≤ kernelWarmupShare window left := by
  unfold kernelWarmupShare floorOf
  split_ifs <;> omega

theorem kernelWarmupShare_eq_min_max (window left : ℕ) :
    kernelWarmupShare window left = min left (max window (floorOf left)) := by
  unfold kernelWarmupShare floorOf
  split_ifs <;> omega

/-- Sequential non-starvation: after the search spends `spent ≤ searchShare window left`,
the kernel receives at least `floorOf (left - spent)`, the total warmup reaches at least
`window`, and total warmup never exceeds `left`. -/
theorem sequential_non_starvation (window left spent : ℕ)
    (hw : window ≤ left) (hs : spent ≤ searchShare window left) :
    floorOf (left - spent) ≤ kernelWarmupShare (window - spent) (left - spent) ∧
      window ≤ spent + kernelWarmupShare (window - spent) (left - spent) ∧
      spent + kernelWarmupShare (window - spent) (left - spent) ≤ left := by
  have hsearch := searchShare_le_window window left
  have hfloor := searchShare_preserves_floor window left
  have hge := kernelWarmupShare_ge_floor (window - spent) (left - spent)
  have hle := kernelWarmupShare_le_left (window - spent) (left - spent)
  have hwin := kernelWarmupShare_ge_window (window := window - spent) (left := left - spent)
    (by omega)
  exact ⟨hge, by omega, by omega⟩

/-- Whenever `left ≥ 15`, any compliant search leaves strictly positive warmup for the kernel. -/
theorem kernel_warmup_pos_after_search (window left spent : ℕ)
    (hl : 15 ≤ left) (hs : spent ≤ searchShare window left) :
    0 < kernelWarmupShare (window - spent) (left - spent) := by
  have hfloor := searchShare_preserves_floor window left
  have hge := kernelWarmupShare_ge_floor (window - spent) (left - spent)
  unfold floorOf at hfloor hge
  omega

/-- Production non-starvation: when the search exhausts the warmup window down to or below the
kernel floor, the sampling phase still retains at least `3 * ((left - spent) / 5)` units. -/
theorem production_non_starvation_when_floor_binds (window left spent : ℕ)
    (hbind : window - spent ≤ floorOf (left - spent)) :
    3 * ((left - spent) / 5) ≤
      (left - spent) - kernelWarmupShare (window - spent) (left - spent) := by
  unfold floorOf at hbind
  unfold kernelWarmupShare floorOf
  split_ifs <;> omega

theorem empty_budgets (window left : ℕ) :
    searchShare 0 left = 0 ∧ searchShare window 0 = 0 ∧ kernelWarmupShare window 0 = 0 := by
  unfold searchShare kernelWarmupShare floorOf
  split_ifs <;> omega

/-! ## 2. Continuous real-valued budget model and discretization gap -/

/-- Continuous search share: `min window (3/5 * left)`. -/
noncomputable def realSearchShare (window left : ℝ) : ℝ :=
  min window ((3 / 5 : ℝ) * left)

/-- Continuous kernel warmup share: `min left (max window (2/5 * left))`. -/
noncomputable def realKernelWarmupShare (window left : ℝ) : ℝ :=
  min left (max window ((2 / 5 : ℝ) * left))

theorem real_kernel_ge_two_fifths {window left : ℝ} (hl : 0 ≤ left) :
    (2 / 5 : ℝ) * left ≤ realKernelWarmupShare window left := by
  unfold realKernelWarmupShare
  exact le_min (by linarith) (le_max_right _ _)

theorem real_kernel_le_left (window left : ℝ) :
    realKernelWarmupShare window left ≤ left :=
  min_le_left _ _

theorem real_sequential_non_starvation {window left spent : ℝ}
    (_hl : 0 ≤ left) (hw : window ≤ left) (hs : spent ≤ realSearchShare window left) :
    (2 / 5 : ℝ) * (left - spent) ≤ realKernelWarmupShare (window - spent) (left - spent) ∧
      window ≤ spent + realKernelWarmupShare (window - spent) (left - spent) ∧
      spent + realKernelWarmupShare (window - spent) (left - spent) ≤ left := by
  have hs_w : spent ≤ window := le_trans hs (min_le_left _ _)
  have hs_l : spent ≤ (3 / 5 : ℝ) * left := le_trans hs (min_le_right _ _)
  have hrem_nonneg : 0 ≤ left - spent := by linarith
  have hge := real_kernel_ge_two_fifths (window := window - spent) hrem_nonneg
  have hle := real_kernel_le_left (window - spent) (left - spent)
  have hwin : window - spent ≤ realKernelWarmupShare (window - spent) (left - spent) := by
    unfold realKernelWarmupShare
    exact le_min (by linarith) (le_max_left _ _)
  exact ⟨hge, by linarith, by linarith⟩

theorem real_production_non_starvation_when_floor_binds {window left spent : ℝ}
    (hs : spent ≤ left) (hbind : window - spent ≤ (2 / 5 : ℝ) * (left - spent)) :
    (3 / 5 : ℝ) * (left - spent) ≤
      (left - spent) - realKernelWarmupShare (window - spent) (left - spent) := by
  have hrem_nonneg : 0 ≤ left - spent := by linarith
  have hk_eq : realKernelWarmupShare (window - spent) (left - spent) =
      (2 / 5 : ℝ) * (left - spent) := by
    unfold realKernelWarmupShare
    rw [max_eq_right hbind, min_eq_right (by linarith)]
  linarith

/-- Integer floor `2 * ⌊left / 5⌋` under-approximates `(2/5) * left` by at most `8/5` units
(i.e. at most `1.6 µs` when budgets are represented in microseconds). -/
theorem discrete_floor_real_gap (left : ℕ) :
    (floorOf left : ℝ) ≤ (2 / 5 : ℝ) * (left : ℝ) ∧
      (2 / 5 : ℝ) * (left : ℝ) - (floorOf left : ℝ) ≤ 8 / 5 := by
  have ⟨hlo, hhi⟩ := floorOf_bounds left
  have hloR : (5 : ℝ) * (floorOf left : ℝ) ≤ 2 * (left : ℝ) := by exact_mod_cast hlo
  have hhiR : (2 : ℝ) * (left : ℝ) ≤ 5 * (floorOf left : ℝ) + 8 := by exact_mod_cast hhi
  constructor <;> linarith

end Cascade.Certificates.WarmupSplitBudget

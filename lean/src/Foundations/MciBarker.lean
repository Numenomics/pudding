import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — MCI Meeting Kernel & Barker Teleport (Spec + Proofs)

Formalization of the two upgrades in `MEMO_ember11_novel_methods_and_proofs.md`
(M1/M3b, Lean targets L1 and L3), consumed by
`numenomics-vnext/src/tce/coupled.rs` (maximally-coupled independence meeting
kernel) and `numenomics-vnext/src/tce/stationary.rs` (locally-balanced Barker
informed basin teleport):

* **L1 `imh_maximal_coupling_meeting_ge`** — for the common-proposal/common-uniform
  maximal coupling of the independence MH kernel w.r.t. `q0`, the meeting
  probability is `∑_y q0 y · min(α_x(y), α_y(y)) ≥ 1 / Mbar` under the domination
  `w = π / q0 ≤ Mbar`, with exact IMH marginals (`imh_detailed_balance`,
  `imh_kernel_invariant`) and the geometric tail `(1 - p)^n ≤ (1 - 1/Mbar)^n`.
  The common uniform `U` marginalises to exactly the IMH acceptance `α` in each
  chain, while meeting is `{U < min(α_x, α_y)}` (`mci_meet_iff`).
* **L3 `barker_g_scaling` / `barker_detailed_balance` / `barker_kernel_invariant`**
  — Barker's `g(r) = r / (1 + r)` satisfies `g(r) = r · g(1/r)`; the Barker
  acceptance rule `α_B(x, y) = π_y q(x|y) / (π_x q(x|y) + π_y q(y|x))` for the
  locally-balanced proposal `q(y|x) ∝ g(π_y/π_x) q0(y)` satisfies detailed
  balance for every frozen base `q0`, hence preserves `π`; for a symmetric
  proposal it collapses to `α_B = r / (1 + r)`, `r = π_y / π_x`.

Finite-state (`Fintype`) formulations, matching the house style of
`Phase3RqmcPolish.lean`: kernels are row-stochastic by construction (diagonal =
remainder), detailed balance gives invariance by one summation.
Axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}; zero `sorry`.
-/

noncomputable section

open scoped BigOperators

namespace CascadeVNext.Phase3MciBarkerSpec

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- IMH acceptance `α(x, y) = min(1, w(y) / w(x))` with `w = π / q0`. -/
def imhAlpha (π q0 : X → ℝ) (x y : X) : ℝ :=
  min 1 ((π y / q0 y) / (π x / q0 x))

/-- Metropolis–Hastings kernel with proposal `q` and acceptance `α`, row-stochastic
by construction (diagonal entry is the rejection remainder). -/
def mhKernel (q α : X → X → ℝ) (x y : X) : ℝ :=
  if y = x then 1 - ∑ z ∈ Finset.univ.erase x, q x z * α x z
  else q x y * α x y

/-- The IMH kernel: proposal `q0(y)` independent of the current state. -/
def imhKernel (π q0 : X → ℝ) : X → X → ℝ :=
  mhKernel (fun _ y => q0 y) (imhAlpha π q0)

/-- Barker's balancing function `g(r) = r / (1 + r)`. -/
def barkerG (r : ℝ) : ℝ :=
  r / (1 + r)

/-- Locally-balanced proposal `q(y|x) ∝ g(π_y/π_x) · q0(y)`. -/
def barkerProp (π q0 : X → ℝ) (x y : X) : ℝ :=
  barkerG (π y / π x) * q0 y / ∑ z : X, barkerG (π z / π x) * q0 z

/-- Barker's acceptance rule (generalised Metropolis–Hastings):
`α_B(x, y) = π_y q(x|y) / (π_x q(y|x) + π_y q(x|y))`. -/
def barkerAccept (π q0 : X → ℝ) (x y : X) : ℝ :=
  (π y * barkerProp π q0 y x) /
    (π x * barkerProp π q0 x y + π y * barkerProp π q0 y x)

/-- L1a. IMH detailed balance: `π_x q0(y) α(x,y) = π_y q0(x) α(y,x)`, both sides
equal to `min (π_x q0(y)) (π_y q0(x))`. Hence every frozen mixture share of the
IMH (MCI) marginal with any other π-invariant kernel is π-invariant. -/
def imh_detailed_balance : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) → ∀ x y : X,
    π x * (q0 y * imhAlpha π q0 x y) = π y * (q0 x * imhAlpha π q0 y x)

/-- L1b. The IMH kernel preserves `π` (exact marginal invariance of the MCI
coupling: the common uniform is marginally uniform for each chain). -/
def imh_kernel_invariant : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) → ∀ y : X,
    ∑ x : X, π x * imhKernel π q0 x y = π y

/-- L1c. Maximal-coupling meeting bound: under domination `π / q0 ≤ Mbar`
pointwise, `Pr[meet | x, y] = ∑_z q0(z) min(α_x(z), α_y(z)) ≥ 1 / Mbar`. -/
def imh_maximal_coupling_meeting_ge : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ) (Mbar : ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) →
    (∑ x : X, π x) = 1 →
    0 < Mbar → (∀ x, π x / q0 x ≤ Mbar) →
    ∀ x y : X, 1 / Mbar ≤
      ∑ z : X, q0 z * min (imhAlpha π q0 x z) (imhAlpha π q0 y z)

/-- L1d. Geometric meeting tail: `Pr(τ > n) ≤ (1 - 1/Mbar)^n`, so
`E[τ] ≤ Mbar` attempts. -/
def imh_meeting_tail_geometric : Prop :=
  ∀ (Mbar p : ℝ) (n : ℕ), 0 < Mbar → 1 / Mbar ≤ p → p ≤ 1 →
    (1 - p) ^ n ≤ (1 - 1 / Mbar) ^ n

/-- L3a. Barker balancing identity `g(r) = r · g(1/r)`. -/
def barker_g_scaling : Prop :=
  ∀ r : ℝ, 0 < r → barkerG r = r * barkerG (1 / r)

/-- L3b. Barker finite-choice detailed balance: with
`q(y|x) ∝ g(π_y/π_x) q0(y)` and Barker acceptance `α_B`,
`π_x q(y|x) α_B(x,y) = π_y q(x|y) α_B(y,x)`
(both sides equal `π_x π_y q(y|x) q(x|y) / (π_x q(y|x) + π_y q(x|y))`). -/
def barker_detailed_balance : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) → ∀ x y : X,
    π x * (barkerProp π q0 x y * barkerAccept π q0 x y) =
      π y * (barkerProp π q0 y x * barkerAccept π q0 y x)

/-- L3c. The locally-balanced Barker kernel preserves `π` for every frozen
base `q0` with full support — the correctness certificate of the informed
teleport choice law (forward/reverse proposal ratio enters the MH ratio). -/
def barker_kernel_invariant : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) → ∀ y : X,
    ∑ x : X, π x * mhKernel (barkerProp π q0) (barkerAccept π q0) x y = π y

/-- L3d. For a symmetric finite-choice proposal (`q(y|x) = q(x|y)`, e.g. uniform
base), Barker acceptance collapses to `α_B(x, y) = r / (1 + r)`, `r = π_y / π_x`. -/
def barker_symmetric_accept_eq_barker : Prop :=
  ∀ {X : Type*} [Fintype X] [DecidableEq X] (π q0 : X → ℝ),
    (∀ x, 0 < π x) → (∀ x, 0 < q0 x) →
    (∀ x y : X, barkerProp π q0 x y = barkerProp π q0 y x) →
    ∀ x y : X, barkerAccept π q0 x y = (π y / π x) / (1 + π y / π x)

end CascadeVNext.Phase3MciBarkerSpec

namespace CascadeVNext

namespace Phase3MciBarker

open CascadeVNext.Phase3MciBarkerSpec

variable {X : Type*} [Fintype X]

/-- Any row-stochastic kernel satisfying detailed balance preserves `π`. -/
theorem invariant_of_detailed_balance {π : X → ℝ} {K : X → X → ℝ}
    (hrow : ∀ x, ∑ y : X, K x y = 1)
    (hdb : ∀ x y : X, π x * K x y = π y * K y x) (y : X) :
    ∑ x : X, π x * K x y = π y := by
  calc
    (∑ x : X, π x * K x y) = ∑ x : X, π y * K y x :=
      Finset.sum_congr rfl fun x _ => hdb x y
    _ = π y * ∑ x : X, K y x := by rw [Finset.mul_sum]
    _ = π y := by rw [hrow y, mul_one]

/-- `mhKernel` is row-stochastic by construction. -/
theorem mhKernel_row_sum [DecidableEq X] (q α : X → X → ℝ) (x : X) :
    ∑ y : X, mhKernel q α x y = 1 := by
  have hxx : mhKernel q α x x
      = 1 - ∑ z ∈ Finset.univ.erase x, q x z * α x z := by
    simp [mhKernel]
  have herase : (∑ y ∈ Finset.univ.erase x, mhKernel q α x y)
      = ∑ z ∈ Finset.univ.erase x, q x z * α x z := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    simp [mhKernel, hyx]
  rw [← Finset.add_sum_erase Finset.univ (fun y => mhKernel q α x y) (Finset.mem_univ x),
    hxx, herase]
  exact sub_add_cancel 1 _

/-- `a * min 1 (b / a) = min a b` for `a, b ≥ 0` (the MH min-identity). -/
private theorem mul_min_one_div_eq_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha'.le, mul_one, mul_div_cancel₀ _ ha'.ne']

theorem imh_detailed_balance_proof :
    CascadeVNext.Phase3MciBarkerSpec.imh_detailed_balance := by
  intro X _ _ π q0 hπ hq x y
  have h1 := mul_min_one_div_eq_min
    (a := π x * q0 y) (b := π y * q0 x)
    (mul_nonneg (hπ x).le (hq y).le) (mul_nonneg (hπ y).le (hq x).le)
  have h2 := mul_min_one_div_eq_min
    (a := π y * q0 x) (b := π x * q0 y)
    (mul_nonneg (hπ y).le (hq x).le) (mul_nonneg (hπ x).le (hq y).le)
  have hdiv1 : (π y * q0 x) / (π x * q0 y) = (π y / q0 y) / (π x / q0 x) := by
    field_simp
  have hdiv2 : (π x * q0 y) / (π y * q0 x) = (π x / q0 x) / (π y / q0 y) := by
    field_simp
  calc
    π x * (q0 y * imhAlpha π q0 x y)
        = (π x * q0 y) * min 1 ((π y * q0 x) / (π x * q0 y)) := by
          simp only [imhAlpha, hdiv1]; ring
    _ = min (π x * q0 y) (π y * q0 x) := h1
    _ = min (π y * q0 x) (π x * q0 y) := min_comm _ _
    _ = (π y * q0 x) * min 1 ((π x * q0 y) / (π y * q0 x)) := h2.symm
    _ = π y * (q0 x * imhAlpha π q0 y x) := by
          simp only [imhAlpha, hdiv2]; ring

/-- Off-diagonal IMH kernel entries satisfy detailed balance (helper). -/
private theorem imhKernel_db [DecidableEq X] (π q0 : X → ℝ) (hπ : ∀ x, 0 < π x) (hq : ∀ x, 0 < q0 x) :
    ∀ x y : X, π x * imhKernel π q0 x y = π y * imhKernel π q0 y x := by
  intro x y
  by_cases hxy : y = x
  · subst hxy; rfl
  · have hyx : x ≠ y := fun h => hxy h.symm
    have e1 : imhKernel π q0 x y = q0 y * imhAlpha π q0 x y := by
      simp [imhKernel, mhKernel, hxy]
    have e2 : imhKernel π q0 y x = q0 x * imhAlpha π q0 y x := by
      simp [imhKernel, mhKernel, hyx]
    rw [e1, e2]
    exact imh_detailed_balance_proof (X := X) π q0 hπ hq x y

theorem imh_kernel_invariant_proof :
    CascadeVNext.Phase3MciBarkerSpec.imh_kernel_invariant := by
  intro X _ _ π q0 hπ hq y
  exact invariant_of_detailed_balance
    (fun x => mhKernel_row_sum _ _ x) (imhKernel_db π q0 hπ hq) y

/-- `min(1, wz / w) ≥ wz / Mbar` when `0 < wz ≤ Mbar` and `0 < w ≤ Mbar`. -/
private theorem imhAlpha_ge {wz w Mbar : ℝ} (hwz : 0 < wz) (hw : 0 < w)
    (hM : 0 < Mbar) (hwzM : wz ≤ Mbar) (hwM : w ≤ Mbar) :
    wz / Mbar ≤ min 1 (wz / w) := by
  rw [le_min_iff]
  refine ⟨by rw [div_le_one hM]; exact hwzM, ?_⟩
  have h1 : (1 : ℝ) / Mbar ≤ 1 / w := one_div_le_one_div_of_le hw hwM
  calc
    wz / Mbar = wz * (1 / Mbar) := by rw [div_eq_mul_one_div]
    _ ≤ wz * (1 / w) := mul_le_mul_of_nonneg_left h1 hwz.le
    _ = wz / w := (div_eq_mul_one_div wz w).symm

theorem imh_maximal_coupling_meeting_ge_proof :
    CascadeVNext.Phase3MciBarkerSpec.imh_maximal_coupling_meeting_ge := by
  intro X _ _ π q0 Mbar hπ hq hsumπ hM hdom x y
  have hw : ∀ z, 0 < π z / q0 z := fun z => div_pos (hπ z) (hq z)
  have hge : ∀ z : X, (π z / q0 z) / Mbar ≤
      min (imhAlpha π q0 x z) (imhAlpha π q0 y z) := by
    intro z
    simp only [imhAlpha]
    exact le_min
      (imhAlpha_ge (hw z) (hw x) hM (hdom z) (hdom x))
      (imhAlpha_ge (hw z) (hw y) hM (hdom z) (hdom y))
  calc
    (1 : ℝ) / Mbar = (∑ z : X, π z) / Mbar := by rw [hsumπ]
    _ = ∑ z : X, π z / Mbar := by rw [Finset.sum_div]
    _ = ∑ z : X, q0 z * ((π z / q0 z) / Mbar) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hqz : q0 z ≠ 0 := ne_of_gt (hq z)
      field_simp
    _ ≤ ∑ z : X, q0 z * min (imhAlpha π q0 x z) (imhAlpha π q0 y z) :=
      Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hge z) (hq z).le

theorem imh_meeting_tail_geometric_proof :
    CascadeVNext.Phase3MciBarkerSpec.imh_meeting_tail_geometric := by
  intro Mbar p n _hM hp hp1
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  have hle : 1 - p ≤ 1 - 1 / Mbar := by linarith
  exact pow_le_pow_left₀ h1p hle n

theorem barker_g_scaling_proof :
    CascadeVNext.Phase3MciBarkerSpec.barker_g_scaling := by
  intro r hr
  simp only [barkerG]
  field_simp
  ring

/-- Positivity of the locally-balanced proposal (helper). -/
private theorem barkerProp_pos (π q0 : X → ℝ) (hπ : ∀ x, 0 < π x) (hq : ∀ x, 0 < q0 x)
    (x y : X) : 0 < barkerProp π q0 x y := by
  have hg : ∀ a b : X, 0 < barkerG (π a / π b) := by
    intro a b
    simp only [barkerG]
    apply div_pos (div_pos (hπ a) (hπ b))
    have hpos : (0 : ℝ) < π a / π b := div_pos (hπ a) (hπ b)
    linarith
  have hsum : 0 < ∑ z : X, barkerG (π z / π x) * q0 z :=
    Finset.sum_pos (fun z _ => mul_pos (hg z x) (hq z)) ⟨x, Finset.mem_univ x⟩
  simp only [barkerProp]
  exact div_pos (mul_pos (hg y x) (hq y)) hsum

theorem barker_detailed_balance_proof :
    CascadeVNext.Phase3MciBarkerSpec.barker_detailed_balance := by
  intro X _ _ π q0 hπ hq x y
  set A : ℝ := π x * barkerProp π q0 x y with hA
  set B : ℝ := π y * barkerProp π q0 y x with hB
  have hApos : 0 < A := mul_pos (hπ x) (barkerProp_pos π q0 hπ hq x y)
  have hBpos : 0 < B := mul_pos (hπ y) (barkerProp_pos π q0 hπ hq y x)
  have hne : A + B ≠ 0 := ne_of_gt (add_pos hApos hBpos)
  have hne' : B + A ≠ 0 := ne_of_gt (add_pos hBpos hApos)
  simp only [barkerAccept, ← hA, ← hB]
  field_simp
  ring

theorem barker_kernel_invariant_proof :
    CascadeVNext.Phase3MciBarkerSpec.barker_kernel_invariant := by
  intro X _ _ π q0 hπ hq y
  apply invariant_of_detailed_balance (fun x => mhKernel_row_sum _ _ x) _ y
  intro x z
  by_cases hxz : z = x
  · subst hxz; rfl
  · have hzx : x ≠ z := fun h => hxz h.symm
    have e1 : mhKernel (barkerProp π q0) (barkerAccept π q0) x z
        = barkerProp π q0 x z * barkerAccept π q0 x z := by
      simp [mhKernel, hxz]
    have e2 : mhKernel (barkerProp π q0) (barkerAccept π q0) z x
        = barkerProp π q0 z x * barkerAccept π q0 z x := by
      simp [mhKernel, hzx]
    rw [e1, e2]
    exact barker_detailed_balance_proof (X := X) π q0 hπ hq x z

theorem barker_symmetric_accept_eq_barker_proof :
    CascadeVNext.Phase3MciBarkerSpec.barker_symmetric_accept_eq_barker := by
  intro X _ _ π q0 hπ hq hsymm x y
  have hP : 0 < barkerProp π q0 x y := barkerProp_pos π q0 hπ hq x y
  have hx : π x ≠ 0 := ne_of_gt (hπ x)
  have hne : π x + π y ≠ 0 := ne_of_gt (add_pos (hπ x) (hπ y))
  simp only [barkerAccept, hsymm y x]
  rw [← add_mul, mul_div_mul_right _ _ (ne_of_gt hP)]
  field_simp [hx]

/-- Common-uniform meeting logic (the coupling behind L1c):
acceptance in both chains is `U < min(α_x, α_y)`; each marginal accepts on
`U < α_x` alone, so marginalising `U ~ Unif(0,1)` returns exactly `α_x`. -/
theorem mci_meet_iff {αx αy u : ℝ} :
    (u < αx ∧ u < αy) ↔ u < min αx αy :=
  lt_min_iff.symm

end Phase3MciBarker

end CascadeVNext

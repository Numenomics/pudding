import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# IR Quadrature, IEEE-754 ULP Enclosure, and Structural Cell-Aggregation Identities

Formalizes the three algebraic and order-theoretic invariants underlying Win #33 in
`numenomics-ir`:

1. **Single-Panel Quadrature Convergence & Constant-Shift Cancellation**
   (`crates/numenomics-ir/src/special.rs`, `crates/numenomics-ir/src/wiener.rs`):
   - When the initial panel already satisfies `err ≤ tol`, adaptive subdivision terminates
     immediately with the singleton panel list `[first]`, whose sorted sum equals
     `first.val` identically (`single_panel_terminates`, `single_panel_sum_eq_val`,
     `single_panel_sorted_sum_eq_val`).
   - Additive constants in a log-integrand cancel in `phi x - phi u`
     (`const_shift_cancel`, `exp_const_shift_cancel`, `quadrature_const_shift_invariant`,
     `wiener_log_drift_hoist_eq`), justifying hoisting constant log-normalizers out of
     `phi` in `eval_wiener_log_drift_cached`.

2. **Monotone `O(1)` IEEE-754 ULP Step Enclosure**
   (`crates/numenomics-ir/src/interval.rs`):
   - On the signed-magnitude non-NaN IEEE-754 bit lattice (including distinct `-0.0` and
     `+0.0` representations and saturation at `±∞`), the `O(1)` signed-rank jump
     `nextUpN` / `nextDownN` is bit-for-bit identical to `k` iterated calls to
     `nextUp1` / `nextDown1` (`nextUpN_eq_iterate`, `nextDownN_eq_iterate`), agrees with
     clamped integer translation on ranks (`toRank_nextUpN`, `toRank_nextDownN`,
     `stepUpN_eq_iterate`, `stepDownN_eq_iterate`), is monotone, and preserves interval
     enclosure `[a, b] ⊆ [down k a, up k b]` under every order-preserving valuation
     (`ulp_interval_enclosure`).

3. **Structural Aggregation Grouping Equivalence**
   (`crates/numenomics-ir/src/planner/cell_agg.rs`):
   - Grouping indexed factors directly by a structural key `key` produces the exact same
     equivalence classes, member lists (in first-seen order), and cell multiplicities as
     grouping by a canonical string representation `render ∘ key` whenever `render` is
     injective on `key`'s image (`groupOf_render_eq_groupOf_key`,
     `groupList_render_eq_groupList_key`, `partition_image_eq`,
     `aggregated_cell_sum_eq`, `total_sum_eq_sum_over_cells`).
-/

open scoped BigOperators

namespace Cascade.Transforms.IrQuadratureAndIntervalIdentities

/-! ## 1. Single-Panel Adaptive Quadrature & Constant-Shift Cancellation -/

/-- One adaptive quadrature panel carrying its interval, estimate, error bound, and L1 norm. -/
structure Panel where
  lo : ℝ
  hi : ℝ
  val : ℝ
  err : ℝ
  l1 : ℝ

/-- Adaptive stopping threshold `max(relTol * |total|, roundoffEps * l1)`. -/
def panelTol (relTol roundoffEps total l1 : ℝ) : ℝ :=
  max (relTol * |total|) (roundoffEps * l1)

/-- Fuel-bounded adaptive subdivision loop matching `special::integrate_adaptive`. -/
noncomputable def adaptivePanels (relTol roundoffEps : ℝ)
    (step : List Panel → List Panel) : ℕ → List Panel → List Panel
  | 0, ps => ps
  | n + 1, ps =>
    let total := (ps.map Panel.val).sum
    let err := (ps.map Panel.err).sum
    let l1 := (ps.map Panel.l1).sum
    if err > panelTol relTol roundoffEps total l1 then
      adaptivePanels relTol roundoffEps step n (step ps)
    else
      ps

/-- If the initial panel already meets the tolerance, adaptive subdivision terminates
immediately with `[first]` without invoking `step`. -/
theorem single_panel_terminates (relTol roundoffEps : ℝ)
    (step : List Panel → List Panel) (n : ℕ) (first : Panel)
    (h : first.err ≤ panelTol relTol roundoffEps first.val first.l1) :
    adaptivePanels relTol roundoffEps step n [first] = [first] := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [adaptivePanels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      not_lt.mpr h, ↓reduceIte]

/-- Under the single-panel stopping condition, the final panel sum equals `first.val`. -/
theorem single_panel_sum_eq_val (relTol roundoffEps : ℝ)
    (step : List Panel → List Panel) (n : ℕ) (first : Panel)
    (h : first.err ≤ panelTol relTol roundoffEps first.val first.l1) :
    ((adaptivePanels relTol roundoffEps step n [first]).map Panel.val).sum = first.val := by
  rw [single_panel_terminates relTol roundoffEps step n first h]
  simp

/-- Sorting the singleton panel list by any comparator leaves `[first]` and its sum
unchanged (`parts.sort_by(...)` in `integrate_adaptive`). -/
theorem single_panel_sorted_sum_eq_val (relTol roundoffEps : ℝ)
    (step : List Panel → List Panel) (le : Panel → Panel → Bool) (n : ℕ) (first : Panel)
    (h : first.err ≤ panelTol relTol roundoffEps first.val first.l1) :
    (((adaptivePanels relTol roundoffEps step n [first]).mergeSort le).map Panel.val).sum =
      first.val := by
  rw [single_panel_terminates relTol roundoffEps step n first h]
  simp

/-- Adding a constant `c` to `f` cancels identically in `phi(x) - phi(u)`. -/
theorem const_shift_cancel (c : ℝ) (f : ℝ → ℝ) (x u : ℝ) :
    (c + f x) - (c + f u) = f x - f u := by
  ring

/-- The exponentiated peak-shifted integrand is invariant under constant log-normalizers. -/
theorem exp_const_shift_cancel (c : ℝ) (f : ℝ → ℝ) (x u : ℝ) :
    Real.exp ((c + f x) - (c + f u)) = Real.exp (f x - f u) := by
  rw [const_shift_cancel]

/-- Any weighted quadrature rule applied to the peak-shifted integrand is invariant under
hoisting an additive constant `c` out of `phi`. -/
theorem quadrature_const_shift_invariant {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    ∑ i ∈ s, w i * Real.exp ((c + f (x i)) - (c + f u)) =
      ∑ i ∈ s, w i * Real.exp (f (x i) - f u) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_const_shift_cancel]

/-- Full peak-plus-log-integral identity justifying hoisting `c` (e.g., `-ln(tau1) - 0.5 ln(2π)`
and optional link normalizer) out of `phi` in `wiener::eval_wiener_log_drift_cached`. -/
theorem wiener_log_drift_hoist_eq {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    (c + f u) + Real.log (∑ i ∈ s, w i * Real.exp ((c + f (x i)) - (c + f u))) =
      c + (f u + Real.log (∑ i ∈ s, w i * Real.exp (f (x i) - f u))) := by
  rw [quadrature_const_shift_invariant, add_assoc]

/-! ## 2. Monotone `O(1)` IEEE-754 ULP Step Enclosure -/

/-- Magnitude bit pattern of IEEE-754 `f64::INFINITY` (`0x7FF0_0000_0000_0000`). -/
def f64InfMag : ℕ := 0x7FF0000000000000

/-- One-ULP upward step on signed integer ranks clamped at `+M`. -/
def stepUp1 (M r : ℤ) : ℤ := min M (r + 1)

/-- One-ULP downward step on signed integer ranks clamped at `-M`. -/
def stepDown1 (M r : ℤ) : ℤ := max (-M) (r - 1)

/-- `O(1)` `k`-ULP upward step on signed integer ranks clamped at `+M`. -/
def stepUpN (M : ℤ) (k : ℕ) (r : ℤ) : ℤ := min M (r + (k : ℤ))

/-- `O(1)` `k`-ULP downward step on signed integer ranks clamped at `-M`. -/
def stepDownN (M : ℤ) (k : ℕ) (r : ℤ) : ℤ := max (-M) (r - (k : ℤ))

/-- `k` iterated applications of `stepUp1 M` equal `stepUpN M k` for all `r ≤ M`. -/
theorem stepUpN_eq_iterate (M : ℤ) (k : ℕ) (r : ℤ) (hr : r ≤ M) :
    (stepUp1 M)^[k] r = stepUpN M k r := by
  induction k generalizing r with
  | zero =>
    simp [stepUpN, hr]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : stepUp1 M r ≤ M := min_le_left _ _
    rw [ih (stepUp1 M r) h1]
    unfold stepUp1 stepUpN
    omega

/-- `k` iterated applications of `stepDown1 M` equal `stepDownN M k` for all `-M ≤ r`. -/
theorem stepDownN_eq_iterate (M : ℤ) (k : ℕ) (r : ℤ) (hr : -M ≤ r) :
    (stepDown1 M)^[k] r = stepDownN M k r := by
  induction k generalizing r with
  | zero =>
    simp [stepDownN, hr]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : -M ≤ stepDown1 M r := le_max_left _ _
    rw [ih (stepDown1 M r) h1]
    unfold stepDown1 stepDownN
    omega

/-- `stepUpN` is monotone in `r`. -/
theorem stepUpN_mono (M : ℤ) (k : ℕ) {a b : ℤ} (hab : a ≤ b) :
    stepUpN M k a ≤ stepUpN M k b := by
  unfold stepUpN
  omega

/-- `stepDownN` is monotone in `r`. -/
theorem stepDownN_mono (M : ℤ) (k : ℕ) {a b : ℤ} (hab : a ≤ b) :
    stepDownN M k a ≤ stepDownN M k b := by
  unfold stepDownN
  omega

/-- Non-NaN IEEE-754 signed-magnitude bit representation `(sign, magnitude)`.
`⟨false, 0⟩` is `+0.0`, `⟨true, 0⟩` is `-0.0`, `⟨false, M⟩` is `+∞`, `⟨true, M⟩` is `-∞`. -/
structure F64NonNaN where
  neg : Bool
  mag : ℕ
  deriving DecidableEq

/-- Literal one-ULP `f64::next_up` transition on non-NaN bit patterns (matches Rust stdlib,
including `-5e-324 ↦ -0.0 ↦ +5e-324` and `+∞ ↦ +∞`). -/
def nextUp1 (M : ℕ) (x : F64NonNaN) : F64NonNaN :=
  if x.neg = false ∧ x.mag = M then x
  else if x.mag = 0 then ⟨false, min M 1⟩
  else if x.neg = false then ⟨false, x.mag + 1⟩
  else ⟨true, x.mag - 1⟩

/-- Literal one-ULP `f64::next_down` transition on non-NaN bit patterns (matches Rust stdlib,
including `+5e-324 ↦ +0.0 ↦ -5e-324` and `-∞ ↦ -∞`). -/
def nextDown1 (M : ℕ) (x : F64NonNaN) : F64NonNaN :=
  if x.neg = true ∧ x.mag = M then x
  else if x.mag = 0 then ⟨true, min M 1⟩
  else if x.neg = true then ⟨true, x.mag + 1⟩
  else ⟨false, x.mag - 1⟩

/-- Signed integer rank of a non-NaN IEEE-754 bit pattern (`±0.0 ↦ 0`). -/
def toRank (x : F64NonNaN) : ℤ :=
  if x.neg then -(x.mag : ℤ) else (x.mag : ℤ)

/-- Decode a signed rank back to a bit pattern after an upward step (`0 ↦ -0.0`). -/
def fromRankUp (r : ℤ) : F64NonNaN :=
  if 0 < r then ⟨false, r.toNat⟩ else ⟨true, (-r).toNat⟩

/-- Decode a signed rank back to a bit pattern after a downward step (`0 ↦ +0.0`). -/
def fromRankDown (r : ℤ) : F64NonNaN :=
  if r < 0 then ⟨true, (-r).toNat⟩ else ⟨false, r.toNat⟩

/-- `O(1)` bit-exact `k`-ULP upward step (`interval.rs::up`). -/
def nextUpN (M k : ℕ) (x : F64NonNaN) : F64NonNaN :=
  if k = 0 then x else fromRankUp (stepUpN (M : ℤ) k (toRank x))

/-- `O(1)` bit-exact `k`-ULP downward step (`interval.rs::down`). -/
def nextDownN (M k : ℕ) (x : F64NonNaN) : F64NonNaN :=
  if k = 0 then x else fromRankDown (stepDownN (M : ℤ) k (toRank x))

theorem toRank_fromRankUp (r : ℤ) : toRank (fromRankUp r) = r := by
  unfold toRank fromRankUp
  by_cases h : 0 < r
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    omega
  · simp only [h, ↓reduceIte]
    omega

theorem toRank_fromRankDown (r : ℤ) : toRank (fromRankDown r) = r := by
  unfold toRank fromRankDown
  by_cases h : r < 0
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    omega

private theorem nextUp1_eq_fromRankUp (M : ℕ) (hM : 1 ≤ M) (x : F64NonNaN) (hx : x.mag ≤ M) :
    nextUp1 M x = fromRankUp (stepUp1 (M : ℤ) (toRank x)) := by
  rcases x with ⟨neg, mag⟩
  simp only at hx
  cases neg <;> unfold nextUp1 fromRankUp stepUp1 toRank <;>
    simp only [true_and, false_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    split_ifs <;>
    simp only [F64NonNaN.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and] <;>
    omega

private theorem nextDown1_eq_fromRankDown (M : ℕ) (hM : 1 ≤ M) (x : F64NonNaN) (hx : x.mag ≤ M) :
    nextDown1 M x = fromRankDown (stepDown1 (M : ℤ) (toRank x)) := by
  rcases x with ⟨neg, mag⟩
  simp only at hx
  cases neg <;> unfold nextDown1 fromRankDown stepDown1 toRank <;>
    simp only [true_and, false_and, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;>
    simp only [F64NonNaN.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and] <;>
    omega

private theorem fromRankUp_mag_le (M : ℕ) (r : ℤ) (hlo : -(M : ℤ) ≤ r) (hhi : r ≤ M) :
    (fromRankUp r).mag ≤ M := by
  unfold fromRankUp
  split_ifs <;> simp only <;> omega

private theorem fromRankDown_mag_le (M : ℕ) (r : ℤ) (hlo : -(M : ℤ) ≤ r) (hhi : r ≤ M) :
    (fromRankDown r).mag ≤ M := by
  unfold fromRankDown
  split_ifs <;> simp only <;> omega

/-- Bit-exact equivalence: `k` repeated calls to `nextUp1` equal `O(1)` `nextUpN` on every
non-NaN IEEE-754 bit pattern (including `-0.0`, `+0.0`, subnormals, and `±∞`). -/
theorem nextUpN_eq_iterate (M : ℕ) (hM : 1 ≤ M) (k : ℕ) (x : F64NonNaN) (hx : x.mag ≤ M) :
    (nextUp1 M)^[k] x = nextUpN M k x := by
  induction k with
  | zero =>
    simp [nextUpN]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    cases k with
    | zero =>
      simp only [nextUpN, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [nextUp1_eq_fromRankUp M hM x hx]
      rfl
    | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hne' : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
      simp only [nextUpN, hne, hne', ↓reduceIte]
      have hbounds : -(M : ℤ) ≤ stepUpN (M : ℤ) (m + 1) (toRank x) ∧
          stepUpN (M : ℤ) (m + 1) (toRank x) ≤ M := by
        unfold stepUpN toRank
        cases x.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [nextUp1_eq_fromRankUp M hM _ (fromRankUp_mag_le M _ hbounds.1 hbounds.2)]
      rw [toRank_fromRankUp]
      congr 1
      unfold stepUp1 stepUpN
      omega

/-- Bit-exact equivalence: `k` repeated calls to `nextDown1` equal `O(1)` `nextDownN` on
every non-NaN IEEE-754 bit pattern (including `-0.0`, `+0.0`, subnormals, and `±∞`). -/
theorem nextDownN_eq_iterate (M : ℕ) (hM : 1 ≤ M) (k : ℕ) (x : F64NonNaN) (hx : x.mag ≤ M) :
    (nextDown1 M)^[k] x = nextDownN M k x := by
  induction k with
  | zero =>
    simp [nextDownN]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    cases k with
    | zero =>
      simp only [nextDownN, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [nextDown1_eq_fromRankDown M hM x hx]
      rfl
    | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hne' : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
      simp only [nextDownN, hne, hne', ↓reduceIte]
      have hbounds : -(M : ℤ) ≤ stepDownN (M : ℤ) (m + 1) (toRank x) ∧
          stepDownN (M : ℤ) (m + 1) (toRank x) ≤ M := by
        unfold stepDownN toRank
        cases x.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [nextDown1_eq_fromRankDown M hM _ (fromRankDown_mag_le M _ hbounds.1 hbounds.2)]
      rw [toRank_fromRankDown]
      congr 1
      unfold stepDown1 stepDownN
      omega

/-- `toRank` intertwines `nextUpN` with `stepUpN`. -/
theorem toRank_nextUpN (M k : ℕ) (x : F64NonNaN) (hx : x.mag ≤ M) :
    toRank (nextUpN M k x) = stepUpN (M : ℤ) k (toRank x) := by
  unfold nextUpN
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, stepUpN, Nat.cast_zero, add_zero]
    unfold toRank
    cases x.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · simp only [hk, ↓reduceIte, toRank_fromRankUp]

/-- `toRank` intertwines `nextDownN` with `stepDownN`. -/
theorem toRank_nextDownN (M k : ℕ) (x : F64NonNaN) (hx : x.mag ≤ M) :
    toRank (nextDownN M k x) = stepDownN (M : ℤ) k (toRank x) := by
  unfold nextDownN
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, stepDownN, Nat.cast_zero, sub_zero]
    unfold toRank
    cases x.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · simp only [hk, ↓reduceIte, toRank_fromRankDown]

/-- Monotone outward ULP enclosure: for any order-preserving valuation `val : ℤ → α`
(e.g. the real/extended-real interpretation of IEEE-754 ranks), stepping the lower bound
down by `k` ULPs and the upper bound up by `k` ULPs preserves interval containment
`[val a, val b] ⊆ [val (down k a), val (up k b)]`. -/
theorem ulp_interval_enclosure {α : Type*} [Preorder α] (val : ℤ → α) (hval : Monotone val)
    (M k : ℕ) (a b : F64NonNaN) (ha : a.mag ≤ M) (hb : b.mag ≤ M)
    {y : α} (hy : val (toRank a) ≤ y ∧ y ≤ val (toRank b)) :
    val (toRank (nextDownN M k a)) ≤ y ∧ y ≤ val (toRank (nextUpN M k b)) := by
  rw [toRank_nextDownN M k a ha, toRank_nextUpN M k b hb]
  have hlo : stepDownN (M : ℤ) k (toRank a) ≤ toRank a := by
    unfold stepDownN toRank
    cases a.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hhi : toRank b ≤ stepUpN (M : ℤ) k (toRank b) := by
    unfold stepUpN toRank
    cases b.neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨le_trans (hval hlo) hy.1, le_trans hy.2 (hval hhi)⟩

/-! ## 3. Structural Aggregation Grouping Equivalence -/

/-- Equivalence class (index fiber) of item `i` under key function `g`. -/
def groupOf {n : ℕ} {α β : Type*} [DecidableEq β] (xs : Fin n → α) (g : α → β)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => g (xs j) = g (xs i))

/-- Ordered member list (preserving input index order) of the cell with key value `b`. -/
def groupList {n : ℕ} {α β : Type*} [DecidableEq β] (xs : Fin n → α) (g : α → β)
    (b : β) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (g (xs j) = b))

/-- When `render` is injective on `key`'s image over `xs`, equality of rendered strings is
equivalent to structural key equality. -/
theorem same_key_iff_same_rendered {n : ℕ} {α κ σ : Type*}
    (xs : Fin n → α) (key : α → κ) (render : κ → σ)
    (hinj : Set.InjOn render (Set.range (key ∘ xs))) (i j : Fin n) :
    render (key (xs i)) = render (key (xs j)) ↔ key (xs i) = key (xs j) := by
  constructor
  · intro h
    exact hinj ⟨i, rfl⟩ ⟨j, rfl⟩ h
  · intro h
    exact congrArg render h

/-- Grouping by a canonical string rendering `render ∘ key` produces the exact same index
equivalence class as grouping directly by the structural key `key`. -/
theorem groupOf_render_eq_groupOf_key {n : ℕ} {α κ σ : Type*} [DecidableEq κ] [DecidableEq σ]
    (xs : Fin n → α) (key : α → κ) (render : κ → σ)
    (hinj : Set.InjOn render (Set.range (key ∘ xs))) (i : Fin n) :
    groupOf xs (render ∘ key) i = groupOf xs key i := by
  ext j
  simp only [groupOf, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact same_key_iff_same_rendered xs key render hinj j i

/-- Grouping by `render ∘ key` produces the exact same ordered member list (hence exact
same template `members[0]` and multiplicity) as grouping directly by `key`. -/
theorem groupList_render_eq_groupList_key {n : ℕ} {α κ σ : Type*} [DecidableEq κ] [DecidableEq σ]
    (xs : Fin n → α) (key : α → κ) (render : κ → σ)
    (hinj : Set.InjOn render (Set.range (key ∘ xs))) (i : Fin n) :
    groupList xs (render ∘ key) (render (key (xs i))) = groupList xs key (key (xs i)) := by
  unfold groupList
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp_apply, decide_eq_decide]
  exact same_key_iff_same_rendered xs key render hinj j i

/-- The set of equivalence classes (partition) induced by `render ∘ key` is identical to
that induced by `key`. -/
theorem partition_image_eq {n : ℕ} {α κ σ : Type*} [DecidableEq κ] [DecidableEq σ]
    (xs : Fin n → α) (key : α → κ) (render : κ → σ)
    (hinj : Set.InjOn render (Set.range (key ∘ xs))) :
    Finset.univ.image (groupOf xs (render ∘ key)) = Finset.univ.image (groupOf xs key) := by
  refine Finset.image_congr fun i _ => ?_
  exact groupOf_render_eq_groupOf_key xs key render hinj i

/-- On any cell of structurally identical items (where `f` depends only on `key`), the sum
over the cell equals `multiplicity * f(template)`. -/
theorem aggregated_cell_sum_eq {n : ℕ} {α κ : Type*} [DecidableEq κ]
    (xs : Fin n → α) (key : α → κ) (f : α → ℝ)
    (hfac : ∀ a b, key a = key b → f a = f b) (i : Fin n) :
    ∑ j ∈ groupOf xs key i, f (xs j) = ((groupOf xs key i).card : ℝ) * f (xs i) := by
  have hcongr : ∑ j ∈ groupOf xs key i, f (xs j) = ∑ _j ∈ groupOf xs key i, f (xs i) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [groupOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hfac (xs j) (xs i) hj
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Total log-density over all factors equals the sum over structural key fibers. -/
theorem total_sum_eq_sum_over_cells {n : ℕ} {α κ : Type*} [DecidableEq κ]
    (xs : Fin n → α) (key : α → κ) (f : α → ℝ) :
    ∑ i : Fin n, f (xs i) =
      ∑ k ∈ Finset.univ.image (key ∘ xs),
        ∑ i ∈ Finset.univ.filter (fun j => key (xs j) = k), f (xs i) := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (g := fun i : Fin n => key (xs i))
    (fun i _ => Finset.mem_image_of_mem (key ∘ xs) (Finset.mem_univ i))
    (fun i => f (xs i))

end Cascade.Transforms.IrQuadratureAndIntervalIdentities

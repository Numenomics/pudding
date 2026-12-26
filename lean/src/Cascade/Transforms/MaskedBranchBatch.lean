import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Masked Partition Equivalence for Plate-Batched `CondBranch`

Formalizes the forward, reverse-adjoint, untaken-branch isolation, fast-path,
three-way (`then` / `else` / `NaN`) masking, and lane-permutation invariants of
plate-batched conditional sub-program evaluation (`numenomics-ir`, Track 1a):

1. **Disjoint masked partition**: `thenSet` and `elseSet` partition `Fin n`.
2. **Forward parity**: masked partition evaluation equals per-lane evaluation.
3. **Untaken-branch isolation**: modifying the inactive branch on inactive lanes
   leaves forward outputs and reverse adjoints unchanged.
4. **Reverse adjoint parity**: partitioned VJP scatter-add into parent slots
   (allowing arbitrary aliasing across lanes, e.g. `Index::Same` or repeated
   `Index::List`) equals per-lane VJP scatter-add.
5. **All-true / all-false fast paths**: uniform masks skip the empty side and
   coincide with zero-gather full-batch execution.
6. **Three-way `Option Bool` (`then` / `else` / `NaN`) partition**: `NaN`
   conditions isolate cleanly without executing either branch.
7. **Lane-permutation invariance**: reordering lanes by any `Equiv.Perm (Fin n)`
   (as in `ProgramBuilder::lay_out`'s `arrange`) preserves every parent slot's
   accumulated adjoint.
-/

noncomputable section

namespace Cascade.Transforms.MaskedBranchBatch

open scoped BigOperators

/-! ## 1. Two-way masked partition (forward & reverse) -/

/-- Active lanes taking the `then` branch. -/
def thenSet {n : ℕ} (mask : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l => mask l = true

/-- Active lanes taking the `else` branch. -/
def elseSet {n : ℕ} (mask : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l => mask l = false

theorem thenSet_disjoint_elseSet {n : ℕ} (mask : Fin n → Bool) :
    Disjoint (thenSet mask) (elseSet mask) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  simp [thenSet, elseSet] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem thenSet_union_elseSet {n : ℕ} (mask : Fin n → Bool) :
    thenSet mask ∪ elseSet mask = Finset.univ := by
  ext l
  simp only [Finset.mem_union, thenSet, elseSet, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  cases mask l <;> simp

/-- Gather the `m` captured inputs of lane `l` from the parent value buffer `vals`. -/
def gatherLane {n m d : ℕ} (slotMap : Fin m → Fin n → Fin d) (vals : Fin d → ℝ)
    (l : Fin n) : Fin m → ℝ :=
  fun j => vals (slotMap j l)

/-- Per-lane forward evaluation of a conditional branch. -/
def perLaneForward {n m r d : ℕ} {α : Type*}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (thenFwd elseFwd : (Fin m → ℝ) → (Fin r → α))
    (l : Fin n) (o : Fin r) : α :=
  if mask l = true then
    thenFwd (gatherLane slotMap vals l) o
  else
    elseFwd (gatherLane slotMap vals l) o

/-- Masked-partition forward evaluation: inspects membership in `thenSet` vs `elseSet`. -/
def partitionedForward {n m r d : ℕ} {α : Type*}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (thenFwd elseFwd : (Fin m → ℝ) → (Fin r → α))
    (l : Fin n) (o : Fin r) : α :=
  if l ∈ thenSet mask then
    thenFwd (gatherLane slotMap vals l) o
  else
    elseFwd (gatherLane slotMap vals l) o

theorem partitionedForward_eq_perLaneForward {n m r d : ℕ} {α : Type*}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (thenFwd elseFwd : (Fin m → ℝ) → (Fin r → α))
    (l : Fin n) (o : Fin r) :
    partitionedForward mask slotMap vals thenFwd elseFwd l o =
      perLaneForward mask slotMap vals thenFwd elseFwd l o := by
  simp [partitionedForward, perLaneForward, thenSet]

/-- Changing `elseFwd` arbitrarily on `thenSet` leaves `partitionedForward` invariant. -/
theorem partitionedForward_untaken_else_irrelevant {n m r d : ℕ} {α : Type*}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (thenFwd elseFwd₁ elseFwd₂ : (Fin m → ℝ) → (Fin r → α))
    (h_agree : ∀ l ∈ elseSet mask,
      elseFwd₁ (gatherLane slotMap vals l) = elseFwd₂ (gatherLane slotMap vals l))
    (l : Fin n) (o : Fin r) :
    partitionedForward mask slotMap vals thenFwd elseFwd₁ l o =
      partitionedForward mask slotMap vals thenFwd elseFwd₂ l o := by
  unfold partitionedForward
  split_ifs with hl
  · rfl
  · have helse : l ∈ elseSet mask := by
      simp only [thenSet, elseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      cases h : mask l
      · rfl
      · exact (hl h).elim
    exact congrFun (h_agree l helse) o

/-- Changing `thenFwd` arbitrarily on `elseSet` leaves `partitionedForward` invariant. -/
theorem partitionedForward_untaken_then_irrelevant {n m r d : ℕ} {α : Type*}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (thenFwd₁ thenFwd₂ elseFwd : (Fin m → ℝ) → (Fin r → α))
    (h_agree : ∀ l ∈ thenSet mask,
      thenFwd₁ (gatherLane slotMap vals l) = thenFwd₂ (gatherLane slotMap vals l))
    (l : Fin n) (o : Fin r) :
    partitionedForward mask slotMap vals thenFwd₁ elseFwd l o =
      partitionedForward mask slotMap vals thenFwd₂ elseFwd l o := by
  unfold partitionedForward
  split_ifs with hl
  · exact congrFun (h_agree l hl) o
  · rfl

/-! ## 2. Reverse-mode VJP scatter-add parity (with arbitrary aliasing) -/

/-- Contribution of lane `l` to parent slot `s` under a given branch VJP `vjp`. -/
def laneSlotContrib {n m r d : ℕ}
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (vjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (l : Fin n) (s : Fin d) : ℝ :=
  ∑ j : Fin m, if slotMap j l = s then vjp (gatherLane slotMap vals l) (gOut l) j else 0

/-- Per-lane reverse-mode adjoint accumulated into parent slot `s`. -/
def perLaneAdjoint {n m r d : ℕ}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) : ℝ :=
  ∑ l : Fin n,
    if mask l = true then
      laneSlotContrib slotMap vals gOut thenVjp l s
    else
      laneSlotContrib slotMap vals gOut elseVjp l s

/-- Partitioned reverse-mode adjoint: scatter-adds `thenSet` VJP plus `elseSet` VJP. -/
def partitionedAdjoint {n m r d : ℕ}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) : ℝ :=
  (∑ l ∈ thenSet mask, laneSlotContrib slotMap vals gOut thenVjp l s) +
  (∑ l ∈ elseSet mask, laneSlotContrib slotMap vals gOut elseVjp l s)

theorem partitionedAdjoint_eq_perLaneAdjoint {n m r d : ℕ}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) :
    partitionedAdjoint mask slotMap vals gOut thenVjp elseVjp s =
      perLaneAdjoint mask slotMap vals gOut thenVjp elseVjp s := by
  unfold partitionedAdjoint perLaneAdjoint
  rw [← thenSet_union_elseSet mask, Finset.sum_union (thenSet_disjoint_elseSet mask)]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    simp only [thenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [hl]
  · refine Finset.sum_congr rfl fun l hl => ?_
    simp only [elseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [hl]

/-- Modifying untaken branch VJPs on inactive lanes leaves `partitionedAdjoint` invariant. -/
theorem partitionedAdjoint_untaken_irrelevant {n m r d : ℕ}
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp₁ thenVjp₂ elseVjp₁ elseVjp₂ : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (h_then : ∀ l ∈ thenSet mask,
      thenVjp₁ (gatherLane slotMap vals l) (gOut l) =
      thenVjp₂ (gatherLane slotMap vals l) (gOut l))
    (h_else : ∀ l ∈ elseSet mask,
      elseVjp₁ (gatherLane slotMap vals l) (gOut l) =
      elseVjp₂ (gatherLane slotMap vals l) (gOut l))
    (s : Fin d) :
    partitionedAdjoint mask slotMap vals gOut thenVjp₁ elseVjp₁ s =
      partitionedAdjoint mask slotMap vals gOut thenVjp₂ elseVjp₂ s := by
  unfold partitionedAdjoint laneSlotContrib
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [h_then l hl]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [h_else l hl]

/-! ## 3. All-true and all-false zero-gather fast paths -/

theorem allTrue_fast_path_adjoint {n m r d : ℕ}
    (mask : Fin n → Bool) (hAll : ∀ l, mask l = true)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) :
    partitionedAdjoint mask slotMap vals gOut thenVjp elseVjp s =
      ∑ l : Fin n, laneSlotContrib slotMap vals gOut thenVjp l s := by
  have hT : thenSet mask = Finset.univ := by
    ext l; simp [thenSet, hAll l]
  have hE : elseSet mask = ∅ := by
    ext l; simp [elseSet, hAll l]
  simp [partitionedAdjoint, hT, hE]

theorem allFalse_fast_path_adjoint {n m r d : ℕ}
    (mask : Fin n → Bool) (hAll : ∀ l, mask l = false)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) :
    partitionedAdjoint mask slotMap vals gOut thenVjp elseVjp s =
      ∑ l : Fin n, laneSlotContrib slotMap vals gOut elseVjp l s := by
  have hT : thenSet mask = ∅ := by
    ext l; simp [thenSet, hAll l]
  have hE : elseSet mask = Finset.univ := by
    ext l; simp [elseSet, hAll l]
  simp [partitionedAdjoint, hT, hE]

/-! ## 4. Three-way (`then` / `else` / `NaN`) partition -/

/-- Lanes taking `then` under a three-way condition mask (`none` models `NaN`). -/
def thenSet3 {n : ℕ} (mask : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l => mask l = some true

/-- Lanes taking `else` under a three-way condition mask. -/
def elseSet3 {n : ℕ} (mask : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l => mask l = some false

/-- Lanes with `NaN` condition under a three-way condition mask. -/
def nanSet3 {n : ℕ} (mask : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l => mask l = none

theorem threeWay_partition_disjoint_union {n : ℕ} (mask : Fin n → Option Bool) :
    Disjoint (thenSet3 mask) (elseSet3 mask) ∧
    Disjoint (thenSet3 mask ∪ elseSet3 mask) (nanSet3 mask) ∧
    (thenSet3 mask ∪ elseSet3 mask) ∪ nanSet3 mask = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp [thenSet3, elseSet3] at h1 h2
    rw [h1] at h2
    simp at h2
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_union, thenSet3, elseSet3, nanSet3, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> simp at h2
  · ext l
    simp only [Finset.mem_union, thenSet3, elseSet3, nanSet3, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases h : mask l with
    | none => exact Or.inr rfl
    | some b => cases b with
      | true => exact Or.inl (Or.inl rfl)
      | false => exact Or.inl (Or.inr rfl)

/-- Three-way per-lane adjoint (where `nanContrib` models the `NaN` lane contribution). -/
def perLaneAdjoint3 {n m r d : ℕ}
    (mask : Fin n → Option Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (nanContrib : Fin n → Fin d → ℝ)
    (s : Fin d) : ℝ :=
  ∑ l : Fin n,
    match mask l with
    | some true => laneSlotContrib slotMap vals gOut thenVjp l s
    | some false => laneSlotContrib slotMap vals gOut elseVjp l s
    | none => nanContrib l s

/-- Three-way partitioned adjoint: sums `thenSet3`, `elseSet3`, and `nanSet3` separately. -/
def partitionedAdjoint3 {n m r d : ℕ}
    (mask : Fin n → Option Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (nanContrib : Fin n → Fin d → ℝ)
    (s : Fin d) : ℝ :=
  ((∑ l ∈ thenSet3 mask, laneSlotContrib slotMap vals gOut thenVjp l s) +
   (∑ l ∈ elseSet3 mask, laneSlotContrib slotMap vals gOut elseVjp l s)) +
  (∑ l ∈ nanSet3 mask, nanContrib l s)

theorem partitionedAdjoint3_eq_perLaneAdjoint3 {n m r d : ℕ}
    (mask : Fin n → Option Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (nanContrib : Fin n → Fin d → ℝ)
    (s : Fin d) :
    partitionedAdjoint3 mask slotMap vals gOut thenVjp elseVjp nanContrib s =
      perLaneAdjoint3 mask slotMap vals gOut thenVjp elseVjp nanContrib s := by
  rcases threeWay_partition_disjoint_union mask with ⟨hTE, hTEN, hU⟩
  unfold partitionedAdjoint3 perLaneAdjoint3
  rw [← hU, Finset.sum_union hTEN, Finset.sum_union hTE]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [thenSet3, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [hl]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [elseSet3, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [hl]
  · refine Finset.sum_congr rfl fun l hl => ?_
    simp only [nanSet3, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [hl]

/-! ## 5. Lane-permutation (`arrange`) invariance -/

/-- Permuting lanes by any `σ : Equiv.Perm (Fin n)` preserves the accumulated parent adjoint. -/
theorem lane_permutation_adjoint_invariant {n m r d : ℕ}
    (σ : Equiv.Perm (Fin n))
    (mask : Fin n → Bool)
    (slotMap : Fin m → Fin n → Fin d)
    (vals : Fin d → ℝ)
    (gOut : Fin n → Fin r → ℝ)
    (thenVjp elseVjp : (Fin m → ℝ) → (Fin r → ℝ) → (Fin m → ℝ))
    (s : Fin d) :
    partitionedAdjoint (mask ∘ σ) (fun j l => slotMap j (σ l)) vals (gOut ∘ σ)
        thenVjp elseVjp s =
      partitionedAdjoint mask slotMap vals gOut thenVjp elseVjp s := by
  rw [partitionedAdjoint_eq_perLaneAdjoint, partitionedAdjoint_eq_perLaneAdjoint]
  unfold perLaneAdjoint laneSlotContrib gatherLane
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

end Cascade.Transforms.MaskedBranchBatch

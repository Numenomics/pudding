import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

/-!
# Parallel Schedule Invariance & Waste-Free Carry-Over for CPU SoA Kernels

Formalizes the exact bit-identity invariants backing the parallelized CPU Structure-of-Arrays
(SoA) kernels in `numenomics-gpu/src/vnext_soa.rs`:

1. **SoA Lane Disjointness (`soaIndex_injective`, `soaIndex_disjoint_chains`,
   `soaIndex_lt_backing`):** For `C ≤ stride`, flat indices `coord * stride + c` with
   `coord < dim` and `c < C` partition the active buffer into pairwise disjoint per-chain
   footprints within `dim * stride`.
2. **Per-Chain Parallel & Chunked Schedule Equivalence (`parallel_perm_schedule_eq_sequential`,
   `chunked_parallel_eq_sequential`, `coord_outer_eq_chain_outer`,
   `multi_step_schedule_invariant`):** When each chain `c ∈ {0, …, C - 1}` draws from its
   own deterministic keyed substream `key(phase, c, step)` and reads/writes only its own lane
   `coord * stride + c`, any parallel execution order, arbitrary chunking over `c`, or swap
   between chain-outer and coordinate-outer loop order produces the exact same post-step
   buffer as sequential `c = 0, …, C - 1` execution.
3. **Lockstep Oracle Accounting (`lockstep_batch_eval_calls`):** Batched `ROW-MHMC` performs
   exactly `1 + n_steps * (L - 1)` batched oracle calls.
4. **Waste-Free Multi-Step Carry-Over Identity (`hmcTransition_preserves_cache`,
   `wasteFree_carryOver_eq_naive`, `wasteFree_carryOver_eval_savings`):** Carrying
   `(q, lp, grad)` across `k = 1, …, chain_len - 1` consecutive HMC mutation steps — reusing
   the cached evaluation on rejection and the already-evaluated endpoint on acceptance —
   produces the exact same particle states and acceptance counts as the naive loop that
   re-evaluates `eval_soa(q)` on every step, while eliminating `K - 1` redundant initial
   evaluations per `K`-step mutation block.
-/

namespace Cascade.Kernels.SoaParallelInvariance

/-! ## 1. SoA Flat Indexing & Disjoint Chain Footprints -/

/-- Flat SoA index `coord * stride + c` matching `SoaParticleBuffer::index`. -/
def soaIndex (stride coord c : ℕ) : ℕ :=
  coord * stride + c

theorem soaIndex_mod (stride coord c : ℕ) (hc : c < stride) :
    soaIndex stride coord c % stride = c := by
  unfold soaIndex
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]

theorem soaIndex_div (stride coord c : ℕ) (hc : c < stride) :
    soaIndex stride coord c / stride = coord := by
  unfold soaIndex
  have hpos : 0 < stride := Nat.zero_lt_of_lt hc
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc, Nat.add_zero]

theorem soaIndex_injective {stride coord₁ coord₂ c₁ c₂ : ℕ}
    (hc₁ : c₁ < stride) (hc₂ : c₂ < stride)
    (h : soaIndex stride coord₁ c₁ = soaIndex stride coord₂ c₂) :
    coord₁ = coord₂ ∧ c₁ = c₂ := by
  constructor
  · have hdiv := congrArg (· / stride) h
    simpa [soaIndex_div stride coord₁ c₁ hc₁, soaIndex_div stride coord₂ c₂ hc₂] using hdiv
  · have hmod := congrArg (· % stride) h
    simpa [soaIndex_mod stride coord₁ c₁ hc₁, soaIndex_mod stride coord₂ c₂ hc₂] using hmod

theorem soaIndex_disjoint_chains {C stride coord₁ coord₂ c₁ c₂ : ℕ}
    (hC : C ≤ stride) (hc₁ : c₁ < C) (hc₂ : c₂ < C) (hne : c₁ ≠ c₂) :
    soaIndex stride coord₁ c₁ ≠ soaIndex stride coord₂ c₂ := by
  intro heq
  exact hne (soaIndex_injective (Nat.lt_of_lt_of_le hc₁ hC) (Nat.lt_of_lt_of_le hc₂ hC) heq).2

theorem soaIndex_lt_backing {dim stride coord c : ℕ}
    (hcoord : coord < dim) (hc : c < stride) :
    soaIndex stride coord c < dim * stride := by
  unfold soaIndex
  calc
    coord * stride + c < coord * stride + stride := Nat.add_lt_add_left hc _
    _ = (coord + 1) * stride := by ring
    _ ≤ dim * stride := Nat.mul_le_mul_right stride hcoord

/-! ## 2. Per-Chain Parallel & Chunked Schedule Equivalence -/

section ScheduleEquivalence

variable {S : Type*} {Phase : Type*} {Key : Type*}

/-- Extract chain `c`'s `dim`-coordinate lane from an SoA buffer `buf : ℕ → S`. -/
def extractLane (stride c : ℕ) (buf : ℕ → S) : ℕ → S :=
  fun coord => buf (soaIndex stride coord c)

/-- Write a single chain `c`'s updated `dim`-coordinate lane into `buf`. -/
def writeLane (dim stride c : ℕ) (lane : ℕ → S) (buf : ℕ → S) : ℕ → S :=
  fun idx =>
    if idx % stride = c ∧ idx / stride < dim then lane (idx / stride) else buf idx

theorem writeLane_self {dim stride c coord : ℕ} (hcoord : coord < dim) (hc : c < stride)
    (lane buf : ℕ → S) :
    writeLane dim stride c lane buf (soaIndex stride coord c) = lane coord := by
  unfold writeLane
  rw [soaIndex_mod stride coord c hc, soaIndex_div stride coord c hc]
  simp [hcoord]

theorem writeLane_other_chain {dim stride c₁ c₂ coord : ℕ}
    (hc₂ : c₂ < stride) (hne : c₂ ≠ c₁) (lane buf : ℕ → S) :
    writeLane dim stride c₁ lane buf (soaIndex stride coord c₂) =
      buf (soaIndex stride coord c₂) := by
  unfold writeLane
  rw [soaIndex_mod stride coord c₂ hc₂]
  simp [hne]

theorem writeLane_comm {dim stride c₁ c₂ : ℕ} (hne : c₁ ≠ c₂)
    (lane₁ lane₂ buf : ℕ → S) :
    writeLane dim stride c₁ lane₁ (writeLane dim stride c₂ lane₂ buf) =
      writeLane dim stride c₂ lane₂ (writeLane dim stride c₁ lane₁ buf) := by
  funext idx
  unfold writeLane
  split_ifs with h₁ h₂ h₃
  · exact absurd (h₁.1.symm.trans h₂.1) hne
  · rfl
  · rfl
  · rfl

/-- Per-chain keyed step: chain `c` depends ONLY on its own lane `extractLane stride c buf`
and its own deterministic keyed substream `keyFn phase c step`. -/
def chainStep (dim stride : ℕ) (keyFn : Phase → ℕ → ℕ → Key)
    (kernel : Key → (ℕ → S) → (ℕ → S)) (phase : Phase) (step : ℕ)
    (c : ℕ) (buf : ℕ → S) : ℕ → S :=
  writeLane dim stride c (kernel (keyFn phase c step) (extractLane stride c buf)) buf

theorem chainStep_comm {dim stride : ℕ}
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (step : ℕ) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < stride) (hc₂ : c₂ < stride) (hne : c₁ ≠ c₂) (buf : ℕ → S) :
    chainStep dim stride keyFn kernel phase step c₁
        (chainStep dim stride keyFn kernel phase step c₂ buf) =
      chainStep dim stride keyFn kernel phase step c₂
        (chainStep dim stride keyFn kernel phase step c₁ buf) := by
  unfold chainStep
  have hlane₁ : extractLane stride c₁
      (writeLane dim stride c₂ (kernel (keyFn phase c₂ step) (extractLane stride c₂ buf)) buf) =
      extractLane stride c₁ buf := by
    funext coord
    exact writeLane_other_chain hc₁ hne _ buf
  have hlane₂ : extractLane stride c₂
      (writeLane dim stride c₁ (kernel (keyFn phase c₁ step) (extractLane stride c₁ buf)) buf) =
      extractLane stride c₂ buf := by
    funext coord
    exact writeLane_other_chain hc₂ hne.symm _ buf
  rw [hlane₁, hlane₂]
  exact writeLane_comm hne _ _ buf

/-- Apply per-chain updates sequentially according to an arbitrary schedule `sched : List ℕ`. -/
def runSchedule (dim stride : ℕ) (keyFn : Phase → ℕ → ℕ → Key)
    (kernel : Key → (ℕ → S) → (ℕ → S)) (phase : Phase) (step : ℕ)
    (sched : List ℕ) (buf : ℕ → S) : ℕ → S :=
  sched.foldl (fun acc c => chainStep dim stride keyFn kernel phase step c acc) buf

/-- Simultaneous parallel update over all `c < C`: every chain reads `buf` independently. -/
def runParallel (dim stride C : ℕ) (keyFn : Phase → ℕ → ℕ → Key)
    (kernel : Key → (ℕ → S) → (ℕ → S)) (phase : Phase) (step : ℕ)
    (buf : ℕ → S) : ℕ → S :=
  fun idx =>
    if idx % stride < C ∧ idx / stride < dim then
      kernel (keyFn phase (idx % stride) step) (extractLane stride (idx % stride) buf)
        (idx / stride)
    else
      buf idx

theorem runSchedule_append (dim stride : ℕ) (keyFn : Phase → ℕ → ℕ → Key)
    (kernel : Key → (ℕ → S) → (ℕ → S)) (phase : Phase) (step : ℕ)
    (l₁ l₂ : List ℕ) (buf : ℕ → S) :
    runSchedule dim stride keyFn kernel phase step (l₁ ++ l₂) buf =
      runSchedule dim stride keyFn kernel phase step l₂
        (runSchedule dim stride keyFn kernel phase step l₁ buf) := by
  unfold runSchedule
  exact List.foldl_append

theorem runSchedule_perm_eq {dim stride : ℕ}
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (step : ℕ) {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂) (hnodup : l₁.Nodup) (hlt : ∀ c ∈ l₁, c < stride) (buf : ℕ → S) :
    runSchedule dim stride keyFn kernel phase step l₁ buf =
      runSchedule dim stride keyFn kernel phase step l₂ buf := by
  induction hperm generalizing buf with
  | nil => rfl
  | cons x hperm ih =>
    simp only [runSchedule, List.foldl_cons]
    have hnd := (List.nodup_cons.1 hnodup).2
    have hlt' : ∀ c ∈ _, c < stride := fun c hc => hlt c (List.mem_cons_of_mem x hc)
    exact ih hnd hlt' _
  | swap x y l =>
    simp only [runSchedule, List.foldl_cons]
    have hxy : y ≠ x := by
      have hnd := (List.nodup_cons.1 hnodup).1
      intro heq
      apply hnd
      simp [heq]
    have hx : x < stride := hlt x (by simp)
    have hy : y < stride := hlt y (by simp)
    rw [chainStep_comm keyFn kernel phase step hx hy hxy.symm buf]
  | trans h₁₂ h₂₃ ih₁ ih₂ =>
    have hnd₂ : _ := h₁₂.nodup_iff.1 hnodup
    have hlt₂ : ∀ c ∈ _, c < stride := fun c hc => hlt c (h₁₂.mem_iff.2 hc)
    exact (ih₁ hnodup hlt buf).trans (ih₂ hnd₂ hlt₂ buf)

/-- Exact characterization of `runSchedule` over any duplicate-free list `l` of chains `< stride`. -/
theorem runSchedule_eq_piecewise {dim stride : ℕ}
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (step : ℕ) (l : List ℕ) (hnodup : l.Nodup)
    (hlt : ∀ c ∈ l, c < stride) (buf : ℕ → S) :
    runSchedule dim stride keyFn kernel phase step l buf =
      fun idx =>
        if idx % stride ∈ l ∧ idx / stride < dim then
          kernel (keyFn phase (idx % stride) step) (extractLane stride (idx % stride) buf)
            (idx / stride)
        else
          buf idx := by
  induction l generalizing buf with
  | nil =>
    funext idx
    simp [runSchedule]
  | cons c cs ih =>
    have ⟨hc_not_mem, hcs_nodup⟩ := List.nodup_cons.1 hnodup
    have hc_lt : c < stride := hlt c (by simp)
    have hcs_lt : ∀ c' ∈ cs, c' < stride := fun c' hc' => hlt c' (List.mem_cons_of_mem c hc')
    have hstep_cons :
        runSchedule dim stride keyFn kernel phase step (c :: cs) buf =
          runSchedule dim stride keyFn kernel phase step cs
            (chainStep dim stride keyFn kernel phase step c buf) := rfl
    rw [hstep_cons, ih hcs_nodup hcs_lt (chainStep dim stride keyFn kernel phase step c buf)]
    funext idx
    by_cases hmem : idx % stride ∈ cs ∧ idx / stride < dim
    · have hne : idx % stride ≠ c := fun heq => hc_not_mem (heq ▸ hmem.1)
      have hmem' : idx % stride ∈ c :: cs ∧ idx / stride < dim :=
        ⟨List.mem_cons_of_mem c hmem.1, hmem.2⟩
      have hlane : extractLane stride (idx % stride)
          (chainStep dim stride keyFn kernel phase step c buf) =
          extractLane stride (idx % stride) buf := by
        funext coord
        exact writeLane_other_chain (hcs_lt _ hmem.1) hne _ buf
      simp [hmem, hmem', hlane]
    · by_cases hc_eq : idx % stride = c ∧ idx / stride < dim
      · unfold chainStep writeLane
        split_ifs with h1
        · rw [hc_eq.1]
        · exact absurd ⟨by simp [hc_eq.1], hc_eq.2⟩ h1
      · unfold chainStep writeLane
        split_ifs with h1
        · exfalso
          rcases List.mem_cons.1 h1.1 with hmod | hcs
          · exact hc_eq ⟨hmod, h1.2⟩
          · exact hmem ⟨hcs, h1.2⟩
        · rfl

/-- Any permutation `π` of `0..C-1` executes identically to sequential `c = 0..C-1` AND to
simultaneous parallel execution `runParallel`. -/
theorem parallel_perm_schedule_eq_sequential {dim stride C : ℕ} (hC : C ≤ stride)
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (step : ℕ) (sched : List ℕ)
    (hperm : sched.Perm (List.range C)) (buf : ℕ → S) :
    runSchedule dim stride keyFn kernel phase step sched buf =
      runSchedule dim stride keyFn kernel phase step (List.range C) buf ∧
    runSchedule dim stride keyFn kernel phase step sched buf =
      runParallel dim stride C keyFn kernel phase step buf := by
  have hnd_range : (List.range C).Nodup := List.nodup_range
  have hlt_range : ∀ c ∈ List.range C, c < stride := fun c hc =>
    Nat.lt_of_lt_of_le (List.mem_range.1 hc) hC
  have hnd_sched : sched.Nodup := hperm.nodup_iff.2 hnd_range
  have hlt_sched : ∀ c ∈ sched, c < stride := fun c hc =>
    hlt_range c (hperm.mem_iff.1 hc)
  have hseq :=
    runSchedule_perm_eq (dim := dim) keyFn kernel phase step hperm hnd_sched hlt_sched buf
  have hpar : runSchedule dim stride keyFn kernel phase step (List.range C) buf =
      runParallel dim stride C keyFn kernel phase step buf := by
    rw [runSchedule_eq_piecewise keyFn kernel phase step (List.range C) hnd_range hlt_range buf]
    funext idx
    unfold runParallel
    simp [List.mem_range]
  exact ⟨hseq, hseq.trans hpar⟩

/-- Executing arbitrary chunks of chains (whose concatenation is a permutation of `0..C-1`)
produces the exact same post-step buffer as sequential `c = 0..C-1` execution. -/
theorem chunked_parallel_eq_sequential {dim stride C : ℕ} (hC : C ≤ stride)
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (step : ℕ) (chunks : List (List ℕ))
    (hperm : chunks.flatten.Perm (List.range C)) (buf : ℕ → S) :
    chunks.foldl (fun acc ch => runSchedule dim stride keyFn kernel phase step ch acc) buf =
      runSchedule dim stride keyFn kernel phase step (List.range C) buf := by
  have hfold : ∀ (cs : List (List ℕ)) (b : ℕ → S),
      cs.foldl (fun acc ch => runSchedule dim stride keyFn kernel phase step ch acc) b =
        runSchedule dim stride keyFn kernel phase step cs.flatten b := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons ch rest ih =>
      intro b
      simp only [List.foldl_cons, List.flatten_cons]
      rw [ih, runSchedule_append]
  rw [hfold]
  exact (parallel_perm_schedule_eq_sequential hC keyFn kernel phase step chunks.flatten hperm buf).1

/-- Write a single `(coord, c)` element into an SoA buffer. -/
def writeElem (stride coord c : ℕ) (val : S) (buf : ℕ → S) : ℕ → S :=
  fun idx => if idx = soaIndex stride coord c then val else buf idx

/-- Coordinate-outer, chain-inner update (`for coord in 0..dim { for c in 0..C { ... } }`)
reading from snapshot `src`. -/
def writeCoordOuter (dim stride C : ℕ) (val : ℕ → ℕ → S) (buf : ℕ → S) : ℕ → S :=
  (List.range dim).foldl
    (fun acc coord =>
      (List.range C).foldl (fun acc' c => writeElem stride coord c (val coord c) acc') acc)
    buf

/-- Chain-outer, coordinate-inner update (`for c in 0..C { for coord in 0..dim { ... } }`)
reading from snapshot `src`. -/
def writeChainOuter (dim stride C : ℕ) (val : ℕ → ℕ → S) (buf : ℕ → S) : ℕ → S :=
  (List.range C).foldl
    (fun acc c =>
      (List.range dim).foldl (fun acc' coord => writeElem stride coord c (val coord c) acc') acc)
    buf

private theorem foldl_writeElem_inner_c {stride coord : ℕ} (C : ℕ) (hC : C ≤ stride)
    (val : ℕ → S) (buf : ℕ → S) (idx : ℕ) :
    ((List.range C).foldl (fun acc c => writeElem stride coord c (val c) acc) buf) idx =
      if idx % stride < C ∧ idx / stride = coord then val (idx % stride) else buf idx := by
  induction C with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hk : k < stride := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hC
    change (if idx = soaIndex stride coord k then val k
      else (List.range k).foldl (fun acc c => writeElem stride coord c (val c) acc) buf idx) = _
    by_cases heq : idx = soaIndex stride coord k
    · subst heq
      rw [soaIndex_mod stride coord k hk, soaIndex_div stride coord k hk]
      simp
    · simp only [heq, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hC)]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; exact h2 ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
      · exfalso
        rcases Nat.lt_succ_iff_lt_or_eq.1 h3.1 with hlt | hmod
        · exact h1 ⟨hlt, h3.2⟩
        · apply heq; unfold soaIndex; rw [← h3.2, ← hmod, Nat.mul_comm, Nat.div_add_mod]
      · rfl

private theorem foldl_writeElem_inner_coord {stride c : ℕ} (dim : ℕ) (hc : c < stride)
    (val : ℕ → S) (buf : ℕ → S) (idx : ℕ) :
    ((List.range dim).foldl (fun acc coord => writeElem stride coord c (val coord) acc) buf) idx =
      if idx % stride = c ∧ idx / stride < dim then val (idx / stride) else buf idx := by
  induction dim with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (if idx = soaIndex stride k c then val k
      else (List.range k).foldl (fun acc coord => writeElem stride coord c (val coord) acc) buf idx) = _
    by_cases heq : idx = soaIndex stride k c
    · subst heq
      rw [soaIndex_mod stride k c hc, soaIndex_div stride k c hc]
      simp
    · simp only [heq, ↓reduceIte]
      rw [ih]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; exact h2 ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
      · exfalso
        rcases Nat.lt_succ_iff_lt_or_eq.1 h3.2 with hlt | hdiv
        · exact h1 ⟨h3.1, hlt⟩
        · apply heq; unfold soaIndex; rw [← hdiv, ← h3.1, Nat.mul_comm, Nat.div_add_mod]
      · rfl

/-- Swapping loop order between coordinate-outer / chain-inner (coalesced SoA) and
chain-outer / coordinate-inner produces the exact same SoA buffer. -/
theorem coord_outer_eq_chain_outer {dim stride C : ℕ} (hC : C ≤ stride)
    (val : ℕ → ℕ → S) (buf : ℕ → S) :
    writeCoordOuter dim stride C val buf = writeChainOuter dim stride C val buf := by
  have hco : ∀ d (idx : ℕ), writeCoordOuter d stride C val buf idx =
      if idx % stride < C ∧ idx / stride < d then val (idx / stride) (idx % stride) else buf idx := by
    intro d
    induction d with
    | zero => intro idx; simp [writeCoordOuter]
    | succ k ih =>
      intro idx
      unfold writeCoordOuter
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_writeElem_inner_c C hC]
      have hih := ih idx
      unfold writeCoordOuter at hih
      rw [hih]
      split_ifs with h1
      · rw [h1.2]
      · omega
      · rfl
      · omega
      · omega
      · rfl
  have hch : ∀ m (hm : m ≤ stride) (idx : ℕ), writeChainOuter dim stride m val buf idx =
      if idx % stride < m ∧ idx / stride < dim then val (idx / stride) (idx % stride) else buf idx := by
    intro m
    induction m with
    | zero => intro _ idx; simp [writeChainOuter]
    | succ k ih =>
      intro hk idx
      unfold writeChainOuter
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_writeElem_inner_coord dim (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)]
      have hih := ih (Nat.le_of_succ_le hk) idx
      unfold writeChainOuter at hih
      rw [hih]
      split_ifs with h1
      · rw [h1.1]
      · omega
      · rfl
      · omega
      · omega
      · rfl
  funext idx
  rw [hco dim idx, hch C hC idx]

/-- Multi-step rollout with a potentially different schedule permutation at every step. -/
def multiStepRollout (dim stride : ℕ) (keyFn : Phase → ℕ → ℕ → Key)
    (kernel : Key → (ℕ → S) → (ℕ → S)) (phase : Phase)
    (schedAt : ℕ → List ℕ) (stepOffset : ℕ) : ℕ → (ℕ → S) → (ℕ → S)
  | 0, buf => buf
  | n + 1, buf =>
    let prev := multiStepRollout dim stride keyFn kernel phase schedAt stepOffset n buf
    runSchedule dim stride keyFn kernel phase (stepOffset + n) (schedAt n) prev

/-- Multi-step equivalence: if every step uses any permutation of `0..C-1` (e.g. arbitrary
Rayon work-stealing schedule), the final state after `nSteps` steps equals sequential
`0..C-1` execution identically. -/
theorem multi_step_schedule_invariant {dim stride C : ℕ} (hC : C ≤ stride)
    (keyFn : Phase → ℕ → ℕ → Key) (kernel : Key → (ℕ → S) → (ℕ → S))
    (phase : Phase) (schedAt : ℕ → List ℕ)
    (hperm : ∀ t, (schedAt t).Perm (List.range C))
    (stepOffset nSteps : ℕ) (buf : ℕ → S) :
    multiStepRollout dim stride keyFn kernel phase schedAt stepOffset nSteps buf =
      multiStepRollout dim stride keyFn kernel phase (fun _ => List.range C) stepOffset nSteps buf := by
  induction nSteps with
  | zero => rfl
  | succ n ih =>
    simp only [multiStepRollout]
    rw [ih]
    exact (parallel_perm_schedule_eq_sequential hC keyFn kernel phase (stepOffset + n)
      (schedAt n) (hperm n) _).1

/-- Lockstep `ROW-MHMC` batched oracle call count: 1 initial evaluation plus `L - 1` lockstep
substeps per transition yields `1 + nSteps * (L - 1)`. -/
def rowMhmcBatchEvalCalls (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => rowMhmcBatchEvalCalls L n + (L - 1)

theorem lockstep_batch_eval_calls (L nSteps : ℕ) :
    rowMhmcBatchEvalCalls L nSteps = 1 + nSteps * (L - 1) := by
  induction nSteps with
  | zero => simp [rowMhmcBatchEvalCalls]
  | succ n ih =>
    simp only [rowMhmcBatchEvalCalls, ih]
    ring

end ScheduleEquivalence

/-! ## 3. Waste-Free Multi-Step Carry-Over Identity -/

section WasteFreeCarryOver

variable {Q P E : Type*}

/-- Abstract single-step HMC transition using a provided current evaluation `curEval` of `q`,
returning `(q_next, p_next, eval_next, accepted)`.

On acceptance, the proposal endpoint `(q', p')` and its already-evaluated `propEval = eval q'`
are returned. On rejection, the prior position `q` and prior evaluation `curEval` are retained
while momentum is negated via `flipMom p_refreshed`. -/
def hmcStep (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepId : ℕ) (q : Q) (p : P) (curEval : E) : Q × P × E × Bool :=
  let (qProp, pProp, pRefreshed) := propose stepId q p curEval
  let propEval := eval qProp
  if acceptPred stepId q pRefreshed curEval qProp pProp propEval then
    (qProp, pProp, propEval, true)
  else
    (q, flipMom pRefreshed, curEval, false)

/-- Cache invariant: if `curEval = eval q`, then the evaluation returned by `hmcStep` is
guaranteed to equal `eval q_next` on both accepted and rejected transitions. -/
theorem hmcTransition_preserves_cache
    (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepId : ℕ) (q : Q) (p : P) (curEval : E)
    (hcache : curEval = eval q) :
    let res := hmcStep eval propose acceptPred flipMom stepId q p curEval
    res.2.2.1 = eval res.1 := by
  unfold hmcStep
  dsimp only
  split_ifs
  · rfl
  · exact hcache

/-- Naive Waste-Free SMC mutation loop: calls `eval q` freshly at the start of every step
`k = 0, …, K - 1` (recomputing `eval q` even when the prior step already evaluated it). -/
def naiveWasteFreeLoop (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepOffset : ℕ) : ℕ → Q → P → List Q × Q × P × ℕ
  | 0, q, p => ([], q, p, 0)
  | k + 1, q, p =>
    let curEval := eval q
    let (q1, p1, _, acc) := hmcStep eval propose acceptPred flipMom stepOffset q p curEval
    let (restQs, qEnd, pEnd, restAcc) :=
      naiveWasteFreeLoop eval propose acceptPred flipMom (stepOffset + 1) k q1 p1
    (q1 :: restQs, qEnd, pEnd, (if acc then 1 else 0) + restAcc)

/-- Optimized Waste-Free SMC mutation loop with carry-over: evaluates `eval q` ONCE before
the loop and carries `(q, p, cachedEval)` across all `K` consecutive HMC steps. -/
def carryOverWasteFreeLoopAux (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepOffset : ℕ) : ℕ → Q → P → E → List Q × Q × P × ℕ
  | 0, q, p, _ => ([], q, p, 0)
  | k + 1, q, p, curEval =>
    let (q1, p1, eval1, acc) := hmcStep eval propose acceptPred flipMom stepOffset q p curEval
    let (restQs, qEnd, pEnd, restAcc) :=
      carryOverWasteFreeLoopAux eval propose acceptPred flipMom (stepOffset + 1) k q1 p1 eval1
    (q1 :: restQs, qEnd, pEnd, (if acc then 1 else 0) + restAcc)

def carryOverWasteFreeLoop (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepOffset K : ℕ) (q : Q) (p : P) : List Q × Q × P × ℕ :=
  carryOverWasteFreeLoopAux eval propose acceptPred flipMom stepOffset K q p (eval q)

private theorem carryOverWasteFreeLoopAux_eq_naive
    (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P) :
    ∀ (K stepOffset : ℕ) (q : Q) (p : P) (curEval : E),
      curEval = eval q →
      carryOverWasteFreeLoopAux eval propose acceptPred flipMom stepOffset K q p curEval =
        naiveWasteFreeLoop eval propose acceptPred flipMom stepOffset K q p
  | 0, _, _, _, _, _ => rfl
  | k + 1, stepOffset, q, p, curEval, hcache => by
    simp only [carryOverWasteFreeLoopAux, naiveWasteFreeLoop]
    have hstep_eq :
        hmcStep eval propose acceptPred flipMom stepOffset q p curEval =
          hmcStep eval propose acceptPred flipMom stepOffset q p (eval q) := by
      rw [hcache]
    have hnext_cache := hmcTransition_preserves_cache eval propose acceptPred flipMom
      stepOffset q p curEval hcache
    rw [hstep_eq] at hnext_cache ⊢
    rw [carryOverWasteFreeLoopAux_eq_naive eval propose acceptPred flipMom
      k (stepOffset + 1) _ _ _ hnext_cache]

/-- Main Waste-Free Carry-Over Identity: carrying `(q, lp, grad)` across `K` consecutive HMC
mutation steps produces the exact same sequence of particle snapshots, final state `(q, p)`,
and total acceptance count as the naive re-evaluating loop. -/
theorem wasteFree_carryOver_eq_naive
    (eval : Q → E)
    (propose : ℕ → Q → P → E → Q × P × P)
    (acceptPred : ℕ → Q → P → E → Q → P → E → Bool)
    (flipMom : P → P)
    (stepOffset K : ℕ) (q : Q) (p : P) :
    carryOverWasteFreeLoop eval propose acceptPred flipMom stepOffset K q p =
      naiveWasteFreeLoop eval propose acceptPred flipMom stepOffset K q p :=
  carryOverWasteFreeLoopAux_eq_naive eval propose acceptPred flipMom K stepOffset q p (eval q) rfl

/-- Exact evaluation-count savings: for `K ≥ 1` consecutive HMC steps with `L` leapfrog
evaluations per step, the naive loop performs `K * (L + 1)` batched `eval_soa` calls whereas
carry-over performs `1 + K * L`, saving exactly `K - 1` full batched evaluations. -/
theorem wasteFree_carryOver_eval_savings (K L : ℕ) (hK : 1 ≤ K) :
    K * (L + 1) = (1 + K * L) + (K - 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

end WasteFreeCarryOver

end Cascade.Kernels.SoaParallelInvariance

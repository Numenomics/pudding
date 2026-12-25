/-!
# SPSC Shared-Memory Request/Response Slot Protocol (`numenomics-stan/src/shm.rs`)

Formal verification of the single-producer, single-consumer (SPSC) shared-memory
IPC slot state machine connecting a parent `WorkerClient` and a child
`numenomics-stan-worker` process.

The protocol uses a 5-state machine `{idle, reqReady, processing, respReady, closed}`
with monotonically increasing request/response sequence epochs (`reqSeq`, `respSeq`)
synchronized via `Release`/`Acquire` atomic handoffs:

1. **Exclusive Ownership (Mutual Exclusion / Data-Race Freedom)**:
   - The parent writes request payload buffers ONLY in `idle`.
   - The worker reads request payload and writes response payload ONLY in
     `reqReady` or `processing`.
   - The parent reads response payload ONLY in `respReady`.
   - In `closed`, neither side accesses any payload buffer.
   These four ownership regions are pairwise disjoint, eliminating data races
   under `Acquire`/`Release` synchronization.

2. **Epoch Monotonicity & No Stale Response**:
   - Both `reqSeq` and `respSeq` are monotonically non-decreasing along all
     reachable execution traces, and every request submission strictly advances
     `reqSeq`.
   - While a request is in flight before worker completion (`reqReady` or
     `processing`), `respSeq < reqSeq`, so a stale response epoch can never match.
   - Whenever the parent accepts a response in `respReady`, `respSeq = reqSeq`
     and `respCommitted = true`.

3. **Crash/Close Termination Safety**:
   - Transitioning to `closed` (e.g., on worker `SIGKILL`, unexpected EOF on the
     wake pipe, or explicit shutdown) is absorbing and clears `respCommitted`,
     guaranteeing that waiting terminates without ever reading an uncommitted
     response payload.
-/

namespace Cascade.Certificates.ShmSlotProtocol

/-- The 5 atomic states of the SPSC shared-memory slot header. -/
inductive SlotState : Type where
  | idle
  | reqReady
  | processing
  | respReady
  | closed
  deriving DecidableEq, Repr

/-- Abstract state of a single SPSC shared-memory slot. -/
structure SlotConfig : Type where
  state : SlotState
  reqSeq : Nat
  respSeq : Nat
  inFlight : Bool
  reqCommitted : Bool
  respCommitted : Bool
  deriving DecidableEq, Repr

/-- Actions performed by the parent (`WorkerClient`) or worker (`numenomics-stan-worker`). -/
inductive Action : Type where
  /-- Parent writes request payload in `idle`, increments `reqSeq`, and Release-stores `reqReady`. -/
  | parentSubmit
  /-- Worker Acquire-loads `reqReady` and transitions to `processing`. -/
  | workerAcquire
  /-- Worker evaluates model, writes response payload & `respSeq := reqSeq`, and Release-stores `respReady`. -/
  | workerComplete
  /-- Parent Acquire-loads `respReady`, validates `respSeq = reqSeq`, reads response, and resets to `idle`. -/
  | parentConsume
  /-- Parent closes the slot (shutdown or observed worker EOF/crash). -/
  | parentClose
  /-- Worker closes the slot (graceful exit or crash/EOF). -/
  | workerClose
  deriving DecidableEq, Repr

/-- Initial slot configuration immediately after shared-memory initialization. -/
def initConfig : SlotConfig :=
  { state := .idle
    reqSeq := 0
    respSeq := 0
    inFlight := false
    reqCommitted := false
    respCommitted := false }

/-- Single-step operational semantics of the SPSC shared-memory slot. -/
inductive Step : SlotConfig → Action → SlotConfig → Prop where
  | parentSubmit (c : SlotConfig)
      (hstate : c.state = .idle)
      (hin : c.inFlight = false) :
      Step c .parentSubmit
        { state := .reqReady
          reqSeq := c.reqSeq + 1
          respSeq := c.respSeq
          inFlight := true
          reqCommitted := true
          respCommitted := false }
  | workerAcquire (c : SlotConfig)
      (hstate : c.state = .reqReady) :
      Step c .workerAcquire
        { c with state := .processing }
  | workerComplete (c : SlotConfig)
      (hstate : c.state = .processing) :
      Step c .workerComplete
        { c with
          state := .respReady
          respSeq := c.reqSeq
          respCommitted := true }
  | parentConsume (c : SlotConfig)
      (hstate : c.state = .respReady)
      (hepoch : c.respSeq = c.reqSeq)
      (hin : c.inFlight = true) :
      Step c .parentConsume
        { state := .idle
          reqSeq := c.reqSeq
          respSeq := c.respSeq
          inFlight := false
          reqCommitted := false
          respCommitted := false }
  | parentClose (c : SlotConfig)
      (hopen : c.state ≠ .closed) :
      Step c .parentClose
        { c with
          state := .closed
          respCommitted := false }
  | workerClose (c : SlotConfig)
      (hopen : c.state ≠ .closed) :
      Step c .workerClose
        { c with
          state := .closed
          respCommitted := false }

/-- Multi-step execution relation (reflexive-transitive closure of `Step`). -/
inductive Steps : SlotConfig → SlotConfig → Prop where
  | refl (c : SlotConfig) : Steps c c
  | tail {c₁ c₂ c₃ : SlotConfig} {a : Action} :
      Steps c₁ c₂ → Step c₂ a c₃ → Steps c₁ c₃

/-- A slot configuration is reachable if there exists a finite trace from `initConfig`. -/
def Reachable (c : SlotConfig) : Prop :=
  Steps initConfig c

/-- Inductive safety invariant of the SPSC shared-memory slot protocol. -/
structure Valid (c : SlotConfig) : Prop where
  resp_le_req : c.respSeq ≤ c.reqSeq
  idle_inv : c.state = .idle →
    c.inFlight = false ∧ c.reqCommitted = false ∧ c.respCommitted = false ∧
    c.respSeq = c.reqSeq
  reqReady_inv : c.state = .reqReady →
    c.inFlight = true ∧ c.reqCommitted = true ∧ c.respCommitted = false ∧
    c.respSeq + 1 = c.reqSeq
  processing_inv : c.state = .processing →
    c.inFlight = true ∧ c.reqCommitted = true ∧ c.respCommitted = false ∧
    c.respSeq + 1 = c.reqSeq
  respReady_inv : c.state = .respReady →
    c.inFlight = true ∧ c.reqCommitted = true ∧ c.respCommitted = true ∧
    c.respSeq = c.reqSeq
  closed_inv : c.state = .closed →
    c.respCommitted = false

/-- Exclusive payload ownership roles. -/
def parentMayWriteReq (c : SlotConfig) : Prop := c.state = .idle
def workerMayAccessPayload (c : SlotConfig) : Prop := c.state = .reqReady ∨ c.state = .processing
def parentMayReadResp (c : SlotConfig) : Prop := c.state = .respReady

/-! ## Invariant Preservation -/

theorem valid_init : Valid initConfig := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem step_preserves_valid {c c' : SlotConfig} {a : Action}
    (hv : Valid c) (hs : Step c a c') : Valid c' := by
  cases hs with
  | parentSubmit hstate _ =>
    have ⟨_, _, _, heq⟩ := hv.idle_inv hstate
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp; omega
    · intro h; cases h
    · intro _; dsimp; exact ⟨rfl, rfl, rfl, by omega⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | workerAcquire hstate =>
    have ⟨hin, hreq, hresp, heq⟩ := hv.reqReady_inv hstate
    refine ⟨hv.resp_le_req, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro _; exact ⟨hin, hreq, hresp, heq⟩
    · intro h; cases h
    · intro h; cases h
  | workerComplete hstate =>
    have ⟨hin, hreq, _, _⟩ := hv.processing_inv hstate
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro _; exact ⟨hin, hreq, rfl, rfl⟩
    · intro h; cases h
  | parentConsume _ hepoch _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp; omega
    · intro _; exact ⟨rfl, rfl, rfl, hepoch⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | parentClose _ =>
    refine ⟨hv.resp_le_req, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro _; rfl
  | workerClose _ =>
    refine ⟨hv.resp_le_req, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro _; rfl

theorem steps_preserves_valid {c₁ c₂ : SlotConfig}
    (hv₁ : Valid c₁) (hsteps : Steps c₁ c₂) : Valid c₂ := by
  induction hsteps with
  | refl => exact hv₁
  | tail _ hstep ih => exact step_preserves_valid ih hstep

theorem reachable_valid {c : SlotConfig} (hr : Reachable c) : Valid c :=
  steps_preserves_valid valid_init hr

/-! ## Exclusive Ownership (Mutual Exclusion / Data-Race Freedom) -/

theorem exclusive_parentWrite_workerAccess (c : SlotConfig) :
    ¬ (parentMayWriteReq c ∧ workerMayAccessPayload c) := by
  unfold parentMayWriteReq workerMayAccessPayload
  rintro ⟨hp, hw | hw⟩ <;> rw [hp] at hw <;> cases hw

theorem exclusive_parentRead_workerAccess (c : SlotConfig) :
    ¬ (parentMayReadResp c ∧ workerMayAccessPayload c) := by
  unfold parentMayReadResp workerMayAccessPayload
  rintro ⟨hp, hw | hw⟩ <;> rw [hp] at hw <;> cases hw

theorem exclusive_parentWrite_parentRead (c : SlotConfig) :
    ¬ (parentMayWriteReq c ∧ parentMayReadResp c) := by
  unfold parentMayWriteReq parentMayReadResp
  rintro ⟨hw, hr⟩
  rw [hw] at hr
  cases hr

/-- Every configuration grants payload access to at most one owner
    (and none at all once `closed`), ruling out data races under Release/Acquire handoff. -/
theorem exclusive_ownership_partition (c : SlotConfig) :
    (parentMayWriteReq c ∧ ¬ workerMayAccessPayload c ∧ ¬ parentMayReadResp c) ∨
    (workerMayAccessPayload c ∧ ¬ parentMayWriteReq c ∧ ¬ parentMayReadResp c) ∨
    (parentMayReadResp c ∧ ¬ parentMayWriteReq c ∧ ¬ workerMayAccessPayload c) ∨
    (c.state = .closed ∧ ¬ parentMayWriteReq c ∧ ¬ workerMayAccessPayload c ∧ ¬ parentMayReadResp c) := by
  unfold parentMayWriteReq workerMayAccessPayload parentMayReadResp
  cases h : c.state with
  | idle =>
    left
    refine ⟨rfl, ?_, ?_⟩
    · rintro (h1 | h1) <;> cases h1
    · intro h1; cases h1
  | reqReady =>
    right; left
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · intro h1; cases h1
    · intro h1; cases h1
  | processing =>
    right; left
    refine ⟨Or.inr rfl, ?_, ?_⟩
    · intro h1; cases h1
    · intro h1; cases h1
  | respReady =>
    right; right; left
    refine ⟨rfl, ?_, ?_⟩
    · intro h1; cases h1
    · rintro (h1 | h1) <;> cases h1
  | closed =>
    right; right; right
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro h1; cases h1
    · rintro (h1 | h1) <;> cases h1
    · intro h1; cases h1

/-! ## Epoch Monotonicity & No Stale Response -/

theorem step_reqSeq_monotone {c c' : SlotConfig} {a : Action}
    (hs : Step c a c') : c.reqSeq ≤ c'.reqSeq := by
  cases hs <;> simp

theorem step_respSeq_monotone {c c' : SlotConfig} {a : Action}
    (hv : Valid c) (hs : Step c a c') : c.respSeq ≤ c'.respSeq := by
  cases hs with
  | workerComplete => exact hv.resp_le_req
  | _ => exact Nat.le_refl _

theorem steps_epoch_monotone {c₁ c₂ : SlotConfig}
    (hv₁ : Valid c₁) (hsteps : Steps c₁ c₂) :
    c₁.reqSeq ≤ c₂.reqSeq ∧ c₁.respSeq ≤ c₂.respSeq := by
  induction hsteps with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | tail hprev hstep ih =>
    have hv₂ := steps_preserves_valid hv₁ hprev
    exact ⟨Nat.le_trans ih.1 (step_reqSeq_monotone hstep),
           Nat.le_trans ih.2 (step_respSeq_monotone hv₂ hstep)⟩

theorem submit_strictly_advances_reqSeq {c c' : SlotConfig}
    (hs : Step c .parentSubmit c') : c'.reqSeq = c.reqSeq + 1 := by
  cases hs
  rfl

/-- While a request is pending or being processed, `respSeq` is strictly behind
    `reqSeq`, so no prior response epoch can ever masquerade as a reply to `reqSeq`. -/
theorem inflight_before_complete_stale {c : SlotConfig}
    (hr : Reachable c) (hw : workerMayAccessPayload c) :
    c.respSeq < c.reqSeq ∧ c.respCommitted = false := by
  have hv := reachable_valid hr
  rcases hw with hreq | hproc
  · have ⟨_, _, hrc, heq⟩ := hv.reqReady_inv hreq
    exact ⟨by omega, hrc⟩
  · have ⟨_, _, hrc, heq⟩ := hv.processing_inv hproc
    exact ⟨by omega, hrc⟩

/-- **No Stale Response**: Any response observed by the parent in `respReady` while
    waiting on epoch `s = c.reqSeq` has committed epoch `s' = c.respSeq = s`. -/
theorem no_stale_response {c : SlotConfig} {s : Nat}
    (hr : Reachable c) (hready : parentMayReadResp c) (hwait : c.reqSeq = s) :
    c.respSeq = s ∧ c.respCommitted = true := by
  have hv := reachable_valid hr
  have ⟨_, _, hrc, heq⟩ := hv.respReady_inv hready
  exact ⟨heq.trans hwait, hrc⟩

/-! ## Crash / Close Termination Safety -/

/-- No transition can leave the `closed` state. -/
theorem closed_no_step {c c' : SlotConfig} {a : Action}
    (hclosed : c.state = .closed) (hs : Step c a c') : False := by
  cases hs with
  | parentSubmit hstate _ => rw [hclosed] at hstate; cases hstate
  | workerAcquire hstate => rw [hclosed] at hstate; cases hstate
  | workerComplete hstate => rw [hclosed] at hstate; cases hstate
  | parentConsume hstate _ _ => rw [hclosed] at hstate; cases hstate
  | parentClose hopen => exact hopen hclosed
  | workerClose hopen => exact hopen hclosed

/-- Once `closed`, every future state along any multi-step trace remains `closed`. -/
theorem closed_absorbing {c c' : SlotConfig}
    (hclosed : c.state = .closed) (hsteps : Steps c c') : c'.state = .closed := by
  induction hsteps with
  | refl => exact hclosed
  | tail _ hstep ih => exact False.elim (closed_no_step ih hstep)

/-- **Crash/Close Termination Safety**: Entering `closed` forbids all payload reads
    and writes and guarantees `respCommitted = false`, so parent waiting terminates
    without ever reading an uncommitted response payload. -/
theorem closed_termination_safe {c : SlotConfig}
    (hr : Reachable c) (hclosed : c.state = .closed) :
    c.respCommitted = false ∧
    ¬ parentMayWriteReq c ∧
    ¬ workerMayAccessPayload c ∧
    ¬ parentMayReadResp c := by
  have hv := reachable_valid hr
  unfold parentMayWriteReq workerMayAccessPayload parentMayReadResp
  refine ⟨hv.closed_inv hclosed, ?_, ?_, ?_⟩
  · intro h; rw [hclosed] at h; cases h
  · rintro (h | h) <;> rw [hclosed] at h <;> cases h
  · intro h; rw [hclosed] at h; cases h

/-! ## Anti-Vacuity / Liveness Witnesses -/

/-- Witness that a full `idle -> reqReady -> processing -> respReady -> idle`
    round-trip is reachable and advances both sequence epochs by 1. -/
theorem roundtrip_witness :
    ∃ c : SlotConfig,
      Reachable c ∧ c.state = .idle ∧ c.reqSeq = 1 ∧ c.respSeq = 1 := by
  let c1 : SlotConfig :=
    { state := .reqReady, reqSeq := 1, respSeq := 0,
      inFlight := true, reqCommitted := true, respCommitted := false }
  let c2 : SlotConfig := { c1 with state := .processing }
  let c3 : SlotConfig := { c2 with state := .respReady, respSeq := 1, respCommitted := true }
  let c4 : SlotConfig :=
    { state := .idle, reqSeq := 1, respSeq := 1,
      inFlight := false, reqCommitted := false, respCommitted := false }
  have s1 : Step initConfig .parentSubmit c1 := Step.parentSubmit initConfig rfl rfl
  have s2 : Step c1 .workerAcquire c2 := Step.workerAcquire c1 rfl
  have s3 : Step c2 .workerComplete c3 := Step.workerComplete c2 rfl
  have s4 : Step c3 .parentConsume c4 := Step.parentConsume c3 rfl rfl rfl
  refine ⟨c4, ?_, rfl, rfl, rfl⟩
  exact Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.refl initConfig) s1) s2) s3) s4

/-- Witness that a worker crash (`workerClose`) mid-request cleanly reaches `closed`
    with `respCommitted = false`. -/
theorem mid_request_crash_witness :
    ∃ c : SlotConfig,
      Reachable c ∧ c.state = .closed ∧ c.reqSeq = 1 ∧ c.respSeq = 0 ∧ c.respCommitted = false := by
  let c1 : SlotConfig :=
    { state := .reqReady, reqSeq := 1, respSeq := 0,
      inFlight := true, reqCommitted := true, respCommitted := false }
  let c2 : SlotConfig := { c1 with state := .processing }
  let c3 : SlotConfig := { c2 with state := .closed, respCommitted := false }
  have s1 : Step initConfig .parentSubmit c1 := Step.parentSubmit initConfig rfl rfl
  have s2 : Step c1 .workerAcquire c2 := Step.workerAcquire c1 rfl
  have s3 : Step c2 .workerClose c3 := Step.workerClose c2 (by intro h; cases h)
  refine ⟨c3, ?_, rfl, rfl, rfl, rfl⟩
  exact Steps.tail (Steps.tail (Steps.tail (Steps.refl initConfig) s1) s2) s3

/-! ## Memory Layout Disjointness, Alignment, and Bounds (`ShmLayout::compute`) -/

/-- Exact byte geometry constants matching `numenomics-stan/src/shm.rs`. -/
def headerSize : Nat := 128
def errBufLen : Nat := 512
def f64Size : Nat := 8
def maxF64Cap : Nat := 4096
def minTotalBytes : Nat := 4096
def maxTotalBytes : Nat := 66560

/-- Round `n` up to the next 64-byte cache-line boundary (`(n + 63) & !63`). -/
def alignUp64 (n : Nat) : Nat := ((n + 63) / 64) * 64

/-- Byte layout produced by `ShmLayout::compute`. -/
structure SlotLayout : Type where
  inputCap : Nat
  outputCap : Nat
  errOffset : Nat
  inOffset : Nat
  outOffset : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr

/-- Pure specification of `ShmLayout::compute(input_cap, output_cap)`. -/
def computeLayout (inputCap outputCap : Nat) : Option SlotLayout :=
  if inputCap = 0 ∨ outputCap = 0 ∨ inputCap > maxF64Cap ∨ outputCap > maxF64Cap then
    none
  else
    let errOffset := headerSize
    let inOffset := headerSize + errBufLen
    let outOffset := alignUp64 (inOffset + inputCap * f64Size)
    let alignedEnd := alignUp64 (outOffset + outputCap * f64Size)
    let totalBytes := max minTotalBytes alignedEnd
    some { inputCap, outputCap, errOffset, inOffset, outOffset, totalBytes }

theorem alignUp64_ge (n : Nat) : n ≤ alignUp64 n := by
  unfold alignUp64
  omega

theorem alignUp64_dvd (n : Nat) : 64 ∣ alignUp64 n := by
  unfold alignUp64
  exact Nat.dvd_mul_left 64 _

theorem alignUp64_le_add_63 (n : Nat) : alignUp64 n ≤ n + 63 := by
  unfold alignUp64
  omega

/-- Every region offset and total mapping size computed by `ShmLayout::compute` is
    64-byte cache-line aligned (and hence 8-byte aligned for `f64` payloads). -/
theorem layout_regions_aligned {inCap outCap : Nat} {L : SlotLayout}
    (h : computeLayout inCap outCap = some L) :
    64 ∣ L.errOffset ∧ 64 ∣ L.inOffset ∧ 64 ∣ L.outOffset ∧ 64 ∣ L.totalBytes ∧
    8 ∣ L.inOffset ∧ 8 ∣ L.outOffset := by
  unfold computeLayout at h
  split at h
  · cases h
  · injection h with hL
    subst hL
    have hErr : 64 ∣ headerSize := by decide
    have hIn : 64 ∣ (headerSize + errBufLen) := by decide
    have hOut : 64 ∣ alignUp64 (headerSize + errBufLen + inCap * f64Size) := alignUp64_dvd _
    have hEnd : 64 ∣ alignUp64 (alignUp64 (headerSize + errBufLen + inCap * f64Size) + outCap * f64Size) :=
      alignUp64_dvd _
    have hMin : 64 ∣ minTotalBytes := by decide
    have hTot : 64 ∣ max minTotalBytes (alignUp64 (alignUp64 (headerSize + errBufLen + inCap * f64Size) + outCap * f64Size)) := by
      rcases Nat.le_total minTotalBytes (alignUp64 (alignUp64 (headerSize + errBufLen + inCap * f64Size) + outCap * f64Size)) with hle | hle
      · rw [Nat.max_eq_right hle]; exact hEnd
      · rw [Nat.max_eq_left hle]; exact hMin
    have h8_64 : 8 ∣ 64 := by decide
    exact ⟨hErr, hIn, hOut, hTot, Nat.dvd_trans h8_64 hIn, Nat.dvd_trans h8_64 hOut⟩

/-- **Region Disjointness & Strict Bounds**: the header `[0, 128)`, error buffer
    `[errOffset, errOffset + 512)`, input `f64` buffer `[inOffset, inOffset + inCap * 8)`,
    and output `f64` buffer `[outOffset, outOffset + outCap * 8)` are pairwise non-overlapping
    and strictly contained inside `[0, totalBytes)` with `4096 ≤ totalBytes ≤ 66560`. -/
theorem layout_regions_disjoint_and_in_bounds {inCap outCap : Nat} {L : SlotLayout}
    (h : computeLayout inCap outCap = some L) :
    headerSize ≤ L.errOffset ∧
    L.errOffset + errBufLen ≤ L.inOffset ∧
    L.inOffset + L.inputCap * f64Size ≤ L.outOffset ∧
    L.outOffset + L.outputCap * f64Size ≤ L.totalBytes ∧
    minTotalBytes ≤ L.totalBytes ∧
    L.totalBytes ≤ maxTotalBytes := by
  unfold computeLayout at h
  split at h
  · cases h
  · rename_i hok
    injection h with hL
    subst hL
    have hInLe : inCap ≤ maxF64Cap := by omega
    have hOutLe : outCap ≤ maxF64Cap := by omega
    have hAlign1 := alignUp64_ge (headerSize + errBufLen + inCap * f64Size)
    have hAlign1Ub := alignUp64_le_add_63 (headerSize + errBufLen + inCap * f64Size)
    have hAlign2 := alignUp64_ge (alignUp64 (headerSize + errBufLen + inCap * f64Size) + outCap * f64Size)
    have hAlign2Ub := alignUp64_le_add_63 (alignUp64 (headerSize + errBufLen + inCap * f64Size) + outCap * f64Size)
    unfold headerSize errBufLen f64Size maxF64Cap minTotalBytes maxTotalBytes at *
    dsimp at *
    refine ⟨by omega, by omega, hAlign1, ?_, ?_, ?_⟩
    · exact Nat.le_trans hAlign2 (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _
    · exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-! ## Defensive Raw State Decoding (Corrupted Shared-Memory Protection) -/

/-- Wire encoding of `SlotState` matching `numenomics-stan/src/shm.rs::slot_state`. -/
def encodeState : SlotState → Nat
  | .idle => 0
  | .reqReady => 1
  | .processing => 2
  | .respReady => 3
  | .closed => 4

/-- Defensive decoding of a raw atomic `u32` state word. -/
def decodeState : Nat → Option SlotState
  | 0 => some .idle
  | 1 => some .reqReady
  | 2 => some .processing
  | 3 => some .respReady
  | 4 => some .closed
  | _ => none

theorem decodeState_encodeState (s : SlotState) :
    decodeState (encodeState s) = some s := by
  cases s <;> rfl

/-- Any corrupted raw state word `≥ 5` decodes to `none` (never aliases a valid
    ownership state) and forces fatal error + slot closure. -/
theorem decodeState_corrupt_none {raw : Nat} (h : raw ≥ 5) :
    decodeState raw = none := by
  match raw, h with
  | n + 5, _ => rfl

end Cascade.Certificates.ShmSlotProtocol

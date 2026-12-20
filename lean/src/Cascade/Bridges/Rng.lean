import Cascade.Specs.PilotSpec
import Mathlib.Data.BitVec

/-!
# Track 2: bit-exact proofs for `numenomics-core::rng` and `stage_chain_id`

Every theorem here proves one `Cascade.Spec` target about the `BitVec 32` mirror
`Cascade.Rng` of the Rust code. No `native_decide` / `bv_decide`: all bit-vector facts
go through `toNat` arithmetic, `omega`, or small kernel `decide` on closed literals.

* `philox_round_bijective`: explicit inverse `roundInv` built from the modular inverses
  `M0⁻¹ = 0x991A7CDB`, `M1⁻¹ = 0x6D7CAE67` of the Philox multipliers mod `2^32`.
* `philox_block_bijective`: `blockLoop` is a composition of bijective rounds whose keys do
  not depend on the counter.
* `stage_*`: `(stageChainId s l).toNat = s·2^20 + l mod 2^20` for `s < 2^12`.
* `counter_collision_free`: `block` is injective, and `ctrOf` is injective in
  `(lane, step, chain_id)`.
* `substream_*`: closed form of the `Substream` state after `n` calls of `next_u32`.
-/

namespace Cascade.RngProofs

open Cascade.Rng

/-! ## One Philox round -/

/-- `M0⁻¹ mod 2^32`. -/
def M0inv : U32 := 0x991A7CDB
/-- `M1⁻¹ mod 2^32`. -/
def M1inv : U32 := 0x6D7CAE67

theorem M0inv_mul : M0inv * PHILOX_M4X32_0 = 1 := by decide
theorem M1inv_mul : M1inv * PHILOX_M4X32_1 = 1 := by decide

/-- The low half of the widened 64-bit product is the wrapping 32-bit product. -/
theorem lo_mul (a b : U32) : (a.setWidth 64 * b.setWidth 64).setWidth 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

/-- The high half of the widened 64-bit product `m · x`. -/
def hiMul (m x : U32) : U32 := ((m.setWidth 64 * x.setWidth 64) >>> 32).setWidth 32

theorem round_eq (c : Ctr4) (k : Key2) :
    round c k =
      ⟨hiMul PHILOX_M4X32_1 c.w2 ^^^ c.w1 ^^^ k.k0, PHILOX_M4X32_1 * c.w2,
        hiMul PHILOX_M4X32_0 c.w0 ^^^ c.w3 ^^^ k.k1, PHILOX_M4X32_0 * c.w0⟩ := by
  simp only [Rng.round, hiMul, lo_mul]

/-- Explicit inverse of one Philox round. -/
def roundInv (o : Ctr4) (k : Key2) : Ctr4 :=
  let c0 := M0inv * o.w3
  let c2 := M1inv * o.w1
  ⟨c0, o.w0 ^^^ hiMul PHILOX_M4X32_1 c2 ^^^ k.k0, c2, o.w2 ^^^ hiMul PHILOX_M4X32_0 c0 ^^^ k.k1⟩

theorem xor_cancel_left (h b k : U32) : (h ^^^ b ^^^ k) ^^^ h ^^^ k = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.getLsbD i <;> cases b.getLsbD i <;> cases k.getLsbD i <;> rfl

theorem xor_cancel_right (h b k : U32) : h ^^^ (b ^^^ h ^^^ k) ^^^ k = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.getLsbD i <;> cases b.getLsbD i <;> cases k.getLsbD i <;> rfl

theorem inv_mul_cancel0 (x : U32) : M0inv * (PHILOX_M4X32_0 * x) = x := by
  rw [← BitVec.mul_assoc, M0inv_mul, one_mul]

theorem inv_mul_cancel1 (x : U32) : M1inv * (PHILOX_M4X32_1 * x) = x := by
  rw [← BitVec.mul_assoc, M1inv_mul, one_mul]

theorem mul_inv_cancel0 (x : U32) : PHILOX_M4X32_0 * (M0inv * x) = x := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm PHILOX_M4X32_0, M0inv_mul, one_mul]

theorem mul_inv_cancel1 (x : U32) : PHILOX_M4X32_1 * (M1inv * x) = x := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm PHILOX_M4X32_1, M1inv_mul, one_mul]

theorem roundInv_round (c : Ctr4) (k : Key2) : roundInv (round c k) k = c := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [round_eq, roundInv, inv_mul_cancel0, inv_mul_cancel1, xor_cancel_left]

theorem round_roundInv (o : Ctr4) (k : Key2) : round (roundInv o k) k = o := by
  obtain ⟨o0, o1, o2, o3⟩ := o
  simp only [round_eq, roundInv, mul_inv_cancel0, mul_inv_cancel1, xor_cancel_right]

theorem philox_round_bijective : Cascade.Spec.philox_round_bijective := fun key =>
  Function.bijective_iff_has_inverse.mpr
    ⟨fun o => roundInv o key, fun c => roundInv_round c key, fun o => round_roundInv o key⟩

/-! ## The 10-round block -/

theorem blockLoop_bijective_aux :
    ∀ n r (key : Key2), 10 - r = n → Function.Bijective (fun c => blockLoop r c key) := by
  intro n
  induction n with
  | zero =>
    intro r key h
    have hr : ¬ r < 10 := by omega
    have : (fun c => blockLoop r c key) = id := by
      funext c
      rw [blockLoop]
      simp [hr]
    rw [this]
    exact Function.bijective_id
  | succ n ih =>
    intro r key h
    have hr : r < 10 := by omega
    have : (fun c => blockLoop r c key) =
        (fun c => blockLoop (r + 1) c (if r < 9 then bumpKey key else key)) ∘
          (fun c => round c key) := by
      funext c
      rw [blockLoop]
      simp [hr]
    rw [this]
    exact (ih (r + 1) _ (by omega)).comp (philox_round_bijective key)

theorem philox_block_bijective : Cascade.Spec.philox_block_bijective := fun key =>
  blockLoop_bijective_aux 10 0 key rfl

theorem block_injective (key : Key2) : Function.Injective (fun c => block c key) :=
  (philox_block_bijective key).injective

/-! ## Stage tags and `stage_chain_id` -/

/-- The 14 tags are the literals `1, …, 14`. (A single `decide` on the whole statement times
out in the elaborator's `whnf`, so the tags are first mapped to `ℕ` by `rfl`.) -/
theorem stages_toNat : allStages.map BitVec.toNat = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] :=
  rfl

theorem stage_tags_distinct : Cascade.Spec.stage_tags_distinct := by
  refine ⟨List.Nodup.of_map BitVec.toNat (by rw [stages_toNat]; decide), fun s hs => ?_⟩
  have h : s.toNat ∈ allStages.map BitVec.toNat := List.mem_map_of_mem hs
  rw [stages_toNat] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- Arithmetic form of `stage_chain_id` for tags `< 2^12`. -/
theorem toNat_stageChainId (s l : U32) (hs : s.toNat < 2 ^ 12) :
    (stageChainId s l).toNat = s.toNat * 2 ^ 20 + l.toNat % 2 ^ 20 := by
  have hmask : (0x000FFFFF : U32).toNat = 2 ^ 20 - 1 := by decide
  have hl : l.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
  simp only [stageChainId, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, hmask,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := s.toNat <<< 20) (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]

theorem stage_chain_id_injective : Cascade.Spec.stage_chain_id_injective := by
  intro s₁ s₂ l₁ l₂ hs₁ hs₂ hl₁ hl₂ h
  have e := congrArg BitVec.toNat h
  rw [toNat_stageChainId _ _ hs₁, toNat_stageChainId _ _ hs₂] at e
  rw [Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at e
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem stage_separation : Cascade.Spec.stage_separation := by
  intro s₁ s₂ l₁ l₂ hs₁ hs₂ h
  have e := congrArg BitVec.toNat h
  rw [toNat_stageChainId _ _ hs₁, toNat_stageChainId _ _ hs₂] at e
  have h₁ : l₁.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
  have h₂ : l₂.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
  exact BitVec.eq_of_toNat_eq (by omega)

theorem stage_chain_id_boundary : Cascade.Spec.stage_chain_id_boundary := by
  refine ⟨fun s l => ?_, by decide, by decide⟩
  have hm : (0x000FFFFF : U32) &&& 0x000FFFFF = 0x000FFFFF := by decide
  simp only [stageChainId, BitVec.and_assoc, hm]

/-! ## Counter collisions -/

theorem step_eq_of_halves {a b : BitVec 64} (h₁ : a.setWidth 32 = b.setWidth 32)
    (h₂ : (a >>> 32).setWidth 32 = (b >>> 32).setWidth 32) : a = b := by
  have e₁ := congrArg BitVec.toNat h₁
  have e₂ := congrArg BitVec.toNat h₂
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e₁ e₂
  have ha := a.isLt
  have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  omega

theorem counter_collision_free : Cascade.Spec.counter_collision_free := by
  intro key s₁ s₂ l₁ l₂ lane₁ lane₂ step₁ step₂ hs₁ hs₂ hl₁ hl₂ h
  have hc := block_injective key h
  simp only [ctrOf, Ctr4.mk.injEq] at hc
  obtain ⟨hlane, hlo, hhi, hid⟩ := hc
  obtain ⟨hs, hl⟩ := stage_chain_id_injective s₁ s₂ l₁ l₂ hs₁ hs₂ hl₁ hl₂ hid
  exact ⟨hs, hl, step_eq_of_halves hlo hhi, hlane⟩

/-! ## Substream word stream -/

/-- The substream state after `n` calls of `next_u32`. -/
def stepN (s : Substream) (n : ℕ) : Substream := (fun t => t.nextU32.2)^[n] s

theorem nthWord_eq (s : Substream) (n : ℕ) : s.nthWord n = (stepN s n).nextU32.1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Substream.nthWord, ih, stepN, stepN, Function.iterate_succ_apply]

theorem ofNat_succ (a : ℕ) : BitVec.ofNat 32 a + 1 = BitVec.ofNat 32 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : U32).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

/-- Closed form of the state after `m + 1` calls from `from_phase_key`. -/
theorem stepN_succ (key : Key2) (cid : U32) (step : BitVec 64) (m : ℕ) :
    stepN (Substream.fromPhaseKey key cid step) (m + 1) =
      ⟨key, cid, step, BitVec.ofNat 32 (m / 4 + 1),
        block (ctrOf (BitVec.ofNat 32 (m / 4)) step cid) key, m % 4 + 1⟩ := by
  induction m with
  | zero =>
    simp [stepN, Substream.fromPhaseKey, Substream.nextU32, Substream.refill]
  | succ m ih =>
    rw [stepN, Function.iterate_succ_apply', ← stepN, ih]
    by_cases h : m % 4 = 3
    · have h4 : 4 ≤ m % 4 + 1 := by omega
      have hd : (m + 1) / 4 = m / 4 + 1 := by omega
      have hr : (m + 1) % 4 = 0 := by omega
      simp only [Substream.nextU32, Substream.refill, h4, ite_true, hd, hr, ofNat_succ]
    · have h4 : ¬ 4 ≤ m % 4 + 1 := by omega
      have hd : (m + 1) / 4 = m / 4 := by omega
      have hr : (m + 1) % 4 = m % 4 + 1 := by omega
      simp only [Substream.nextU32, h4, ite_false, hd, hr]

/-- Word `n` of a fresh substream, for every `n` (the lane index wraps mod `2^32`). -/
theorem nthWord_fromPhaseKey (key : Key2) (cid : U32) (step : BitVec 64) (n : ℕ) :
    (Substream.fromPhaseKey key cid step).nthWord n =
      (block (ctrOf (BitVec.ofNat 32 (n / 4)) step cid) key).get (n % 4) := by
  rw [nthWord_eq]
  cases n with
  | zero =>
    simp [stepN, Substream.fromPhaseKey, Substream.nextU32, Substream.refill]
  | succ m =>
    rw [stepN_succ]
    by_cases h : m % 4 = 3
    · have h4 : 4 ≤ m % 4 + 1 := by omega
      have hd : (m + 1) / 4 = m / 4 + 1 := by omega
      have hr : (m + 1) % 4 = 0 := by omega
      simp only [Substream.nextU32, Substream.refill, h4, ite_true, hd, hr]
    · have h4 : ¬ 4 ≤ m % 4 + 1 := by omega
      have hd : (m + 1) / 4 = m / 4 := by omega
      have hr : (m + 1) % 4 = m % 4 + 1 := by omega
      simp only [Substream.nextU32, h4, ite_false, hd, hr]

theorem substream_word_stream : Cascade.Spec.substream_word_stream :=
  fun key cid step n _ => nthWord_fromPhaseKey key cid step n

theorem substream_period : Cascade.Spec.substream_period := by
  intro key cid step n
  rw [nthWord_fromPhaseKey, nthWord_fromPhaseKey]
  have hd : (n + 4 * 2 ^ 32) / 4 = n / 4 + 2 ^ 32 := by omega
  have hr : (n + 4 * 2 ^ 32) % 4 = n % 4 := by omega
  have hw : BitVec.ofNat 32 (n / 4 + 2 ^ 32) = BitVec.ofNat 32 (n / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hd, hr, hw]


end Cascade.RngProofs

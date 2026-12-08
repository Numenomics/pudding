import cascade_extracted
open Std.Do
open cascade_extracted.rng

namespace CascadeHax

def hiMul (m x : UInt32) : UInt32 := ((m.toUInt64 * x.toUInt64) >>> 32).toUInt32

def roundM (c : RustArray u32 4) (k : RustArray u32 2) : RustArray u32 4 :=
  RustArray.ofVec #v[hiMul PHILOX_M4X32_1 c.toVec[2] ^^^ c.toVec[1] ^^^ k.toVec[0],
    PHILOX_M4X32_1 * c.toVec[2],
    hiMul PHILOX_M4X32_0 c.toVec[0] ^^^ c.toVec[3] ^^^ k.toVec[1],
    PHILOX_M4X32_0 * c.toVec[0]]

theorem round_spec (c : RustArray u32 4) (k : RustArray u32 2) :
    ⦃ ⌜ True ⌝ ⦄ Impl_1.round c k ⦃ ⇓ r => ⌜ r = roundM c k ⌝ ⦄ := by
  mvcgen [Impl_1.round]
  all_goals (subst_vars; simp [roundM, hiMul, UInt64.toUInt32_mul]; exact ⟨rfl, rfl, rfl, rfl⟩)

def M0inv : UInt32 := 0x991A7CDB
def M1inv : UInt32 := 0x6D7CAE67

theorem M0inv_mul : M0inv * PHILOX_M4X32_0 = 1 := by decide
theorem M1inv_mul : M1inv * PHILOX_M4X32_1 = 1 := by decide

/-- Explicit inverse of one round. -/
def roundInvM (o : RustArray u32 4) (k : RustArray u32 2) : RustArray u32 4 :=
  let c0 := M0inv * o.toVec[3]
  let c2 := M1inv * o.toVec[1]
  RustArray.ofVec #v[c0, o.toVec[0] ^^^ hiMul PHILOX_M4X32_1 c2 ^^^ k.toVec[0], c2,
    o.toVec[2] ^^^ hiMul PHILOX_M4X32_0 c0 ^^^ k.toVec[1]]

theorem xor_cancel_left (h b k : UInt32) : (h ^^^ b ^^^ k) ^^^ h ^^^ k = b := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases k.toBitVec.getLsbD i <;> rfl

theorem xor_cancel_right (h b k : UInt32) : h ^^^ (b ^^^ h ^^^ k) ^^^ k = b := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases k.toBitVec.getLsbD i <;> rfl

theorem inv_mul_cancel0 (x : UInt32) : M0inv * (PHILOX_M4X32_0 * x) = x := by
  rw [← UInt32.mul_assoc, M0inv_mul, UInt32.one_mul]
theorem inv_mul_cancel1 (x : UInt32) : M1inv * (PHILOX_M4X32_1 * x) = x := by
  rw [← UInt32.mul_assoc, M1inv_mul, UInt32.one_mul]
theorem mul_inv_cancel0 (x : UInt32) : PHILOX_M4X32_0 * (M0inv * x) = x := by
  rw [← UInt32.mul_assoc, UInt32.mul_comm PHILOX_M4X32_0, M0inv_mul, UInt32.one_mul]
theorem mul_inv_cancel1 (x : UInt32) : PHILOX_M4X32_1 * (M1inv * x) = x := by
  rw [← UInt32.mul_assoc, UInt32.mul_comm PHILOX_M4X32_1, M1inv_mul, UInt32.one_mul]

theorem arr_ext (a : RustArray u32 4) :
    RustArray.ofVec #v[a.toVec[0], a.toVec[1], a.toVec[2], a.toVec[3]] = a := by
  obtain ⟨v⟩ := a
  congr 1
  apply Vector.ext
  intro i hi
  have : i < 4 := hi
  match i, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem roundInvM_roundM (c : RustArray u32 4) (k : RustArray u32 2) :
    roundInvM (roundM c k) k = c := by
  show RustArray.ofVec #v[M0inv * (PHILOX_M4X32_0 * c.toVec[0]),
    (hiMul PHILOX_M4X32_1 c.toVec[2] ^^^ c.toVec[1] ^^^ k.toVec[0]) ^^^
      hiMul PHILOX_M4X32_1 (M1inv * (PHILOX_M4X32_1 * c.toVec[2])) ^^^ k.toVec[0],
    M1inv * (PHILOX_M4X32_1 * c.toVec[2]),
    (hiMul PHILOX_M4X32_0 c.toVec[0] ^^^ c.toVec[3] ^^^ k.toVec[1]) ^^^
      hiMul PHILOX_M4X32_0 (M0inv * (PHILOX_M4X32_0 * c.toVec[0])) ^^^ k.toVec[1]] = c
  rw [inv_mul_cancel0, inv_mul_cancel1, xor_cancel_left, xor_cancel_left]
  exact arr_ext c

theorem roundM_roundInvM (o : RustArray u32 4) (k : RustArray u32 2) :
    roundM (roundInvM o k) k = o := by
  show RustArray.ofVec #v[
    hiMul PHILOX_M4X32_1 (M1inv * o.toVec[1]) ^^^
      (o.toVec[0] ^^^ hiMul PHILOX_M4X32_1 (M1inv * o.toVec[1]) ^^^ k.toVec[0]) ^^^ k.toVec[0],
    PHILOX_M4X32_1 * (M1inv * o.toVec[1]),
    hiMul PHILOX_M4X32_0 (M0inv * o.toVec[3]) ^^^
      (o.toVec[2] ^^^ hiMul PHILOX_M4X32_0 (M0inv * o.toVec[3]) ^^^ k.toVec[1]) ^^^ k.toVec[1],
    PHILOX_M4X32_0 * (M0inv * o.toVec[3])] = o
  rw [mul_inv_cancel0, mul_inv_cancel1, xor_cancel_right, xor_cancel_right]
  exact arr_ext o

/-- **Main theorem.** For every key, the hax-extracted `Philox4x32::round` never panics or
diverges, returns `roundM c k`, and `roundM · k` has the explicit two-sided inverse
`roundInvM · k`; so the extracted `round` is a bijection of `[u32; 4]`. -/
theorem round_bijective (k : RustArray u32 2) :
    (∀ c, ⦃ ⌜ True ⌝ ⦄ Impl_1.round c k ⦃ ⇓ r => ⌜ r = roundM c k ⌝ ⦄) ∧
    Function.LeftInverse (roundInvM · k) (roundM · k) ∧
    Function.RightInverse (roundInvM · k) (roundM · k) :=
  ⟨fun c => round_spec c k, fun c => roundInvM_roundM c k, fun o => roundM_roundInvM o k⟩

end CascadeHax

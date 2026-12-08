/-
Proofs about the Aeneas-extracted `CascadeExtracted.lean` (Charon + Aeneas, from
`rust-verify/extracted/src/{rng,stage}.rs`). Nothing here restates the Rust code by hand:
every theorem is about the extracted `cascade_extracted.rng.Philox4x32.round` and
`cascade_extracted.stage.stage_chain_id`, through Aeneas Hoare triples
`f x ⦃ r => P r ⦄` (total correctness: no panic, no overflow, termination).
-/
import CascadeExtracted
open Aeneas Aeneas.Std Result
open cascade_extracted

namespace CascadeAeneas

/-! ## `[u32; 4]` arrays as 4-tuples of bit-vectors -/

abbrev W := BitVec 32

def ofArr (c : Std.Array U32 4#usize) : W × W × W × W :=
  (c.val[0]!.bv, c.val[1]!.bv, c.val[2]!.bv, c.val[3]!.bv)

def toArr (w : W × W × W × W) : Std.Array U32 4#usize :=
  Array.make 4#usize [⟨w.1⟩, ⟨w.2.1⟩, ⟨w.2.2.1⟩, ⟨w.2.2.2⟩]

theorem ofArr_toArr (w : W × W × W × W) : ofArr (toArr w) = w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [ofArr, toArr, Array.make_val]
  rfl

theorem toArr_ofArr (c : Std.Array U32 4#usize) : toArr (ofArr c) = c := by
  apply Std.Array.ext
  have hl : c.val.length = 4 := c.property
  simp only [toArr, ofArr, Array.make_val]
  generalize c.val = l at hl ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hl
  rfl

def M0 : W := 0xD2511F53
def M1 : W := 0xCD9E8D57
def hiMul (m x : W) : W := ((m.setWidth 64 * x.setWidth 64) >>> 32).setWidth 32
/-- Bit-vector model of one round (read off the extracted code by `round_spec`). -/
def roundBV (k0 k1 : W) (c : W × W × W × W) : W × W × W × W :=
  (hiMul M1 c.2.2.1 ^^^ c.2.1 ^^^ k0, M1 * c.2.2.1, hiMul M0 c.1 ^^^ c.2.2.2 ^^^ k1, M0 * c.1)

theorem lo_mul (a b : W) : (a.setWidth 64 * b.setWidth 64).setWidth 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem lo_mul64 (m : BitVec 64) (b : W) : (m * b.setWidth 64).setWidth 32 = m.setWidth 32 * b := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.mod_mul_mod]

@[step]
theorem round_spec (c : Std.Array U32 4#usize) (k : Std.Array U32 2#usize) :
    rng.Philox4x32.round c k ⦃ o => o = toArr (roundBV k.val[0]!.bv k.val[1]!.bv (ofArr c)) ⦄ := by
  unfold rng.Philox4x32.round
  step*
  apply Std.Array.ext
  simp_all [toArr, ofArr, roundBV, hiMul, M0, M1, rng.PHILOX_M4X32_0, rng.PHILOX_M4X32_1, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq, lo_mul64]

/-! ## Explicit inverse -/

def M0inv : W := 0x991A7CDB
def M1inv : W := 0x6D7CAE67

theorem M0inv_mul : M0inv * M0 = 1 := by decide
theorem M1inv_mul : M1inv * M1 = 1 := by decide

def roundInvBV (k0 k1 : W) (o : W × W × W × W) : W × W × W × W :=
  let c0 := M0inv * o.2.2.2
  let c2 := M1inv * o.2.1
  (c0, o.1 ^^^ hiMul M1 c2 ^^^ k0, c2, o.2.2.1 ^^^ hiMul M0 c0 ^^^ k1)

theorem xor_cancel_left (h b k : W) : (h ^^^ b ^^^ k) ^^^ h ^^^ k = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.getLsbD i <;> cases b.getLsbD i <;> cases k.getLsbD i <;> rfl

theorem xor_cancel_right (h b k : W) : h ^^^ (b ^^^ h ^^^ k) ^^^ k = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases h.getLsbD i <;> cases b.getLsbD i <;> cases k.getLsbD i <;> rfl

theorem inv_mul_cancel0 (x : W) : M0inv * (M0 * x) = x := by
  rw [← BitVec.mul_assoc, M0inv_mul, one_mul]

theorem inv_mul_cancel1 (x : W) : M1inv * (M1 * x) = x := by
  rw [← BitVec.mul_assoc, M1inv_mul, one_mul]

theorem mul_inv_cancel0 (x : W) : M0 * (M0inv * x) = x := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm M0, M0inv_mul, one_mul]

theorem mul_inv_cancel1 (x : W) : M1 * (M1inv * x) = x := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm M1, M1inv_mul, one_mul]

theorem roundInvBV_roundBV (k0 k1 : W) (c : W × W × W × W) :
    roundInvBV k0 k1 (roundBV k0 k1 c) = c := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [roundBV, roundInvBV, inv_mul_cancel0, inv_mul_cancel1, xor_cancel_left]

theorem roundBV_roundInvBV (k0 k1 : W) (o : W × W × W × W) :
    roundBV k0 k1 (roundInvBV k0 k1 o) = o := by
  obtain ⟨o0, o1, o2, o3⟩ := o
  simp only [roundBV, roundInvBV, mul_inv_cancel0, mul_inv_cancel1, xor_cancel_right]

/-! ## Main theorem: the extracted `Philox4x32::round` is a bijection for every key -/

/-- For every key, the extracted `round` never fails and computes a bijection of `[u32; 4]`,
with explicit inverse `toArr ∘ roundInvBV k0 k1 ∘ ofArr`. -/
theorem round_bijective (k : Std.Array U32 2#usize) :
    ∃ f : Std.Array U32 4#usize → Std.Array U32 4#usize,
      Function.Bijective f ∧ ∀ c, rng.Philox4x32.round c k ⦃ o => o = f c ⦄ := by
  let k0 := k.val[0]!.bv
  let k1 := k.val[1]!.bv
  refine ⟨fun c => toArr (roundBV k0 k1 (ofArr c)), ?_, fun c => round_spec c k⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun o => toArr (roundInvBV k0 k1 (ofArr o)), ?_, ?_⟩
  · intro c
    simp only [ofArr_toArr, roundInvBV_roundBV, toArr_ofArr]
  · intro o
    simp only [ofArr_toArr, roundBV_roundInvBV, toArr_ofArr]

/-! ## The 10-round `Philox4x32::block` (a `while` loop, extracted to Aeneas `loop`) -/

def ofArr2 (k : Std.Array U32 2#usize) : W × W := (k.val[0]!.bv, k.val[1]!.bv)

def toArr2 (w : W × W) : Std.Array U32 2#usize := Array.make 2#usize [⟨w.1⟩, ⟨w.2⟩]

theorem ofArr2_toArr2 (w : W × W) : ofArr2 (toArr2 w) = w := by
  obtain ⟨a, b⟩ := w
  simp only [ofArr2, toArr2, Array.make_val]
  rfl

def W0 : W := 0x9E3779B9
def W1 : W := 0xBB67AE85

def bumpBV (k : W × W) : W × W := (k.1 + W0, k.2 + W1)

@[step]
theorem bump_key_spec (k : Std.Array U32 2#usize) :
    rng.Philox4x32.bump_key k ⦃ k' => k' = toArr2 (bumpBV (ofArr2 k)) ⦄ := by
  unfold rng.Philox4x32.bump_key
  step*
  apply Std.Array.ext
  simp_all [toArr2, ofArr2, bumpBV, W0, W1, rng.PHILOX_W32_0, rng.PHILOX_W32_1, UScalar.eq_equiv_bv_eq]

/-- Bit-vector model of rounds `r..9` of the block loop. -/
def blockFromBV (r : ℕ) (c : W × W × W × W) (k : W × W) : W × W × W × W :=
  if r < 10 then blockFromBV (r + 1) (roundBV k.1 k.2 c) (if r < 9 then bumpBV k else k) else c
termination_by 10 - r

theorem blockFromBV_of_ge {r : ℕ} (h : ¬ r < 10) (c : W × W × W × W) (k : W × W) :
    blockFromBV r c k = c := by
  rw [blockFromBV]; simp [h]

theorem blockFromBV_of_lt {r : ℕ} (h : r < 10) (c : W × W × W × W) (k : W × W) :
    blockFromBV r c k = blockFromBV (r + 1) (roundBV k.1 k.2 c) (if r < 9 then bumpBV k else k) := by
  rw [blockFromBV]; simp [h]

theorem blockFromBV_bijective :
    ∀ n r (k : W × W), 10 - r = n → Function.Bijective (fun c => blockFromBV r c k) := by
  intro n
  induction n with
  | zero =>
    intro r k h
    have hr : ¬ r < 10 := by omega
    have : (fun c => blockFromBV r c k) = id := by
      funext c
      rw [blockFromBV]
      simp [hr]
    rw [this]
    exact Function.bijective_id
  | succ n ih =>
    intro r k h
    have hr : r < 10 := by omega
    have : (fun c => blockFromBV r c k) =
        (fun c => blockFromBV (r + 1) c (if r < 9 then bumpBV k else k)) ∘
          (fun c => roundBV k.1 k.2 c) := by
      funext c
      rw [blockFromBV]
      simp [hr]
    rw [this]
    refine (ih (r + 1) _ (by omega)).comp ?_
    exact Function.bijective_iff_has_inverse.mpr
      ⟨roundInvBV k.1 k.2, roundInvBV_roundBV k.1 k.2, roundBV_roundInvBV k.1 k.2⟩

theorem block_loop_spec (c0 : Std.Array U32 4#usize) (k0 : Std.Array U32 2#usize) :
    rng.Philox4x32.block_loop c0 k0 0#i32 ⦃ o => o = toArr (blockFromBV 0 (ofArr c0) (ofArr2 k0)) ⦄ := by
  unfold rng.Philox4x32.block_loop
  apply loop.spec_decr_nat (fun st => (10 - st.2.2.val).toNat)
    (fun st => 0 ≤ st.2.2.val ∧ st.2.2.val ≤ 10 ∧
      blockFromBV st.2.2.val.toNat (ofArr st.1) (ofArr2 st.2.1) = blockFromBV 0 (ofArr c0) (ofArr2 k0))
  · rintro ⟨ctr, key, r⟩ ⟨h0, h10, hinv⟩
    dsimp only at h0 h10 hinv ⊢
    unfold rng.Philox4x32.block_loop.body
    split
    · step*
      split
      · step*
        rename_i hlt h9
        have hr10 : r.val < 10 := by scalar_tac
        have hr9 : r.val < 9 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [blockFromBV_of_lt (by omega), ite_eq_left (by omega)] at hinv
        have e : r1.val.toNat = r.val.toNat + 1 := by omega
        rw [← hinv, ctr1_post, key1_post, ofArr_toArr, ofArr2_toArr2, e]
        rfl
      · step*
        rename_i hlt h9
        have hr10 : r.val < 10 := by scalar_tac
        have hr9 : ¬ r.val < 9 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [blockFromBV_of_lt (by omega), ite_eq_right (by omega)] at hinv
        have e : r1.val.toNat = r.val.toNat + 1 := by omega
        rw [← hinv, ctr1_post, ofArr_toArr, e]
        rfl
    · rename_i hr
      have h10' : r.val = 10 := by scalar_tac
      rw [h10', blockFromBV_of_ge (by decide)] at hinv
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      rw [← hinv, toArr_ofArr]
  · simp

theorem toArr_bijective : Function.Bijective toArr :=
  Function.bijective_iff_has_inverse.mpr ⟨ofArr, ofArr_toArr, toArr_ofArr⟩

theorem ofArr_bijective : Function.Bijective ofArr :=
  Function.bijective_iff_has_inverse.mpr ⟨toArr, toArr_ofArr, ofArr_toArr⟩

/-- For every key, the extracted 10-round `block` never fails and computes a bijection of
`[u32; 4]`. -/
theorem block_bijective (k : Std.Array U32 2#usize) :
    ∃ f : Std.Array U32 4#usize → Std.Array U32 4#usize,
      Function.Bijective f ∧ ∀ c, rng.Philox4x32.block c k ⦃ o => o = f c ⦄ :=
  ⟨fun c => toArr (blockFromBV 0 (ofArr c) (ofArr2 k)),
    toArr_bijective.comp ((blockFromBV_bijective 10 0 (ofArr2 k) rfl).comp ofArr_bijective),
    fun c => block_loop_spec c k⟩

/-! ## `stage_chain_id` -/

theorem stage_chain_id_spec (s l : U32) :
    stage.stage_chain_id s l ⦃ r => r.bv = (s.bv <<< 20) ||| (l.bv &&& (0x000FFFFF : W)) ⦄ := by
  unfold stage.stage_chain_id
  step*

theorem toNat_chain (s l : W) (hs : s.toNat < 2 ^ 12) :
    ((s <<< 20) ||| (l &&& (0x000FFFFF : W))).toNat = s.toNat * 2 ^ 20 + l.toNat % 2 ^ 20 := by
  have hmask : (0x000FFFFF : W).toNat = 2 ^ 20 - 1 := by decide
  have hl : l.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, hmask,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := s.toNat <<< 20) (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]

theorem chain_inj (a₁ a₂ b₁ b₂ : W) (ha₁ : a₁.toNat < 2 ^ 12) (ha₂ : a₂.toNat < 2 ^ 12)
    (hb₁ : b₁.toNat < 2 ^ 20) (hb₂ : b₂.toNat < 2 ^ 20)
    (h : (a₁ <<< 20) ||| (b₁ &&& (0x000FFFFF : W)) = (a₂ <<< 20) ||| (b₂ &&& (0x000FFFFF : W))) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have e := congrArg BitVec.toNat h
  rw [toNat_chain _ _ ha₁, toNat_chain _ _ ha₂, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at e
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- The extracted `stage_chain_id` never fails, and is injective on `stage_tag < 2^12`,
`local_id < 2^20`. -/
theorem stage_chain_id_injective (s₁ s₂ l₁ l₂ r : U32)
    (hs₁ : s₁.val < 2 ^ 12) (hs₂ : s₂.val < 2 ^ 12) (hl₁ : l₁.val < 2 ^ 20) (hl₂ : l₂.val < 2 ^ 20)
    (h₁ : stage.stage_chain_id s₁ l₁ = ok r) (h₂ : stage.stage_chain_id s₂ l₂ = ok r) :
    s₁ = s₂ ∧ l₁ = l₂ := by
  have e₁ := stage_chain_id_spec s₁ l₁
  have e₂ := stage_chain_id_spec s₂ l₂
  rw [h₁, WP.spec_ok] at e₁
  rw [h₂, WP.spec_ok] at e₂
  obtain ⟨hs, hl⟩ := chain_inj s₁.bv s₂.bv l₁.bv l₂.bv hs₁ hs₂ hl₁ hl₂ (e₁.symm.trans e₂)
  exact ⟨(UScalar.eq_equiv_bv_eq _ _).mpr hs, (UScalar.eq_equiv_bv_eq _ _).mpr hl⟩

end CascadeAeneas

//! Verus-annotated copy of `Philox4x32::{round, bump_key, block}` (extracted/src/rng.rs) and
//! `stage_chain_id` (extracted/src/stage.rs), with an explicit inverse round / inverse block.
//!
//! Proved (no `assume`, no `admit`, no `external_body`):
//!   (i)   round_inv(round(c, k), k) == c  and  round(round_inv(c, k), k) == c   (all c, k)
//!   (ii)  block_inv(block(c, k), k) == c  and  block(block_inv(c, k), k) == c   (all c, k)
//!   (iii) stage_chain_id is injective on stage_tag < 2^12, local_id < 2^20
//! Each exec fn is tied to its spec fn by an `ensures`, so the theorems are about the code.
//!
//! Deviations from extracted/src/rng.rs and stage.rs (the exec bodies are otherwise verbatim):
//!   * Return values are named for `ensures` (`-> (out: [u32; 4])`); `ensures` / loop
//!     `invariant` / `decreases` clauses, `let ghost` and `proof { .. }` blocks are added.
//!   * `#[inline]`, `#[must_use]`, `#[allow(clippy::..)]`, `#[derive(..)]` attributes dropped.
//!   * Only the u32 core is copied: `PhaseDomain`, `derive_phase_key`, `Substream` are omitted.
//!   * `round_inv` is the tested version from the rng.rs tests, moved into `impl Philox4x32`
//!     (body unchanged: `wrapping_mul` on u32, `u64::from(..) * u64::from(..)` on u64 with the
//!     no-overflow fact proved). `block_inv` and its helper `unbump_key` are new exec code.
//!   * `check_round_roundtrip` / `check_block_roundtrip` are new exec wrappers that restate the
//!     theorems about the exec functions (they compose the exec calls).
//!   * `fn main` (runtime KAT + round-trip checks) sits outside `verus!`: compiled, not verified.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------------------------
// Constants (verbatim)
// ---------------------------------------------------------------------------------------------

pub const PHILOX_M4X32_0: u32 = 0xD251_1F53;
pub const PHILOX_M4X32_1: u32 = 0xCD9E_8D57;
pub const PHILOX_W32_0: u32 = 0x9E37_79B9;
pub const PHILOX_W32_1: u32 = 0xBB67_AE85;
/// Inverses of the multipliers mod 2^32.
pub const PHILOX_M4X32_0_INV: u32 = 0x991A_7CDB;
pub const PHILOX_M4X32_1_INV: u32 = 0x6D7C_AE67;

// ---------------------------------------------------------------------------------------------
// Specs
// ---------------------------------------------------------------------------------------------

/// High / low 32 bits of the 64-bit product `m * x` (both operands < 2^32, so no overflow).
pub open spec fn mulhi(m: u32, x: u32) -> u32 { ((m as u64 * x as u64) as u64 >> 32u64) as u32 }
pub open spec fn mullo(m: u32, x: u32) -> u32 { (m as u64 * x as u64) as u32 }

/// u32 wrapping multiplication.
pub open spec fn mul32(a: u32, b: u32) -> u32 { ((a * b) % 0x1_0000_0000) as u32 }

pub open spec fn round_spec(c: [u32; 4], k: [u32; 2]) -> [u32; 4] {
    [
        mulhi(PHILOX_M4X32_1, c[2]) ^ c[1] ^ k[0],
        mullo(PHILOX_M4X32_1, c[2]),
        mulhi(PHILOX_M4X32_0, c[0]) ^ c[3] ^ k[1],
        mullo(PHILOX_M4X32_0, c[0]),
    ]
}

pub open spec fn round_inv_spec(o: [u32; 4], k: [u32; 2]) -> [u32; 4] {
    let c0 = mul32(o[3], PHILOX_M4X32_0_INV);
    let c2 = mul32(o[1], PHILOX_M4X32_1_INV);
    [c0, o[0] ^ mulhi(PHILOX_M4X32_1, c2) ^ k[0], c2, o[2] ^ mulhi(PHILOX_M4X32_0, c0) ^ k[1]]
}

pub open spec fn bump_key_spec(k: [u32; 2]) -> [u32; 2] {
    [((k[0] + PHILOX_W32_0) % 0x1_0000_0000) as u32, ((k[1] + PHILOX_W32_1) % 0x1_0000_0000) as u32]
}

/// Round-`r` key: `k_r = k + r * W  (mod 2^32)` per word.
pub open spec fn key_at(k: [u32; 2], r: nat) -> [u32; 2] {
    [((k[0] + r * PHILOX_W32_0) % 0x1_0000_0000) as u32,
     ((k[1] + r * PHILOX_W32_1) % 0x1_0000_0000) as u32]
}

/// First `n` rounds, round `j` keyed by `key_at(k, j)`.
pub open spec fn rounds(c: [u32; 4], k: [u32; 2], n: nat) -> [u32; 4]
    decreases n
{
    if n == 0 { c } else { round_spec(rounds(c, k, (n - 1) as nat), key_at(k, (n - 1) as nat)) }
}

/// Undo rounds `n-1, ..., 0` (inverse rounds in reverse order).
pub open spec fn inv_rounds(c: [u32; 4], k: [u32; 2], n: nat) -> [u32; 4]
    decreases n
{
    if n == 0 { c } else { inv_rounds(round_inv_spec(c, key_at(k, (n - 1) as nat)), k, (n - 1) as nat) }
}

pub open spec fn block_spec(c: [u32; 4], k: [u32; 2]) -> [u32; 4] { rounds(c, k, 10) }
pub open spec fn block_inv_spec(c: [u32; 4], k: [u32; 2]) -> [u32; 4] { inv_rounds(c, k, 10) }

// ---------------------------------------------------------------------------------------------
// Exec code
// ---------------------------------------------------------------------------------------------

/// Stateless Philox-4x32-10 counter-based bijection.
pub struct Philox4x32;

impl Philox4x32 {

/// Execute a single Philox-4x32 round. (Body verbatim.)
pub const fn round(ctr: [u32; 4], key: [u32; 2]) -> (out: [u32; 4])
    ensures out == round_spec(ctr, key)
{
    let prod0 = (PHILOX_M4X32_0 as u64).wrapping_mul(ctr[0] as u64);
    let lo0 = prod0 as u32;
    let hi0 = (prod0 >> 32) as u32;

    let prod1 = (PHILOX_M4X32_1 as u64).wrapping_mul(ctr[2] as u64);
    let lo1 = prod1 as u32;
    let hi1 = (prod1 >> 32) as u32;

    proof { lemma_mul32_no_overflow(PHILOX_M4X32_0, ctr[0]); lemma_mul32_no_overflow(PHILOX_M4X32_1, ctr[2]); }
    [hi1 ^ ctr[1] ^ key[0], lo1, hi0 ^ ctr[3] ^ key[1], lo0]
}

/// Advance the 64-bit key by the two Weyl constants. (Body verbatim.)
pub const fn bump_key(key: [u32; 2]) -> (out: [u32; 2])
    ensures out == bump_key_spec(key)
{
    [
        key[0].wrapping_add(PHILOX_W32_0),
        key[1].wrapping_add(PHILOX_W32_1),
    ]
}

/// Evaluate all 10 rounds of Philox-4x32-10. (Body verbatim; invariant added.)
pub const fn block(mut ctr: [u32; 4], mut key: [u32; 2]) -> (out: [u32; 4])
    ensures out == block_spec(ctr, key)
{
    let ghost c_in = ctr;
    let ghost k_in = key;
    let mut r = 0;
    while r < 10
        invariant
            0 <= r <= 10,
            ctr == rounds(c_in, k_in, r as nat),
            key == key_at(k_in, if r < 10 { r as nat } else { 9 }),
        decreases 10 - r
    {
        ctr = Self::round(ctr, key);
        if r < 9 {
            proof { lemma_bump_key_at(k_in, r as nat); }
            key = Self::bump_key(key);
        }
        r += 1;
    }
    ctr
}

/// Explicit inverse round (the tested Rust version from rng.rs tests).
pub fn round_inv(out: [u32; 4], key: [u32; 2]) -> (c: [u32; 4])
    ensures c == round_inv_spec(out, key)
{
    let c0 = out[3].wrapping_mul(PHILOX_M4X32_0_INV);
    let c2 = out[1].wrapping_mul(PHILOX_M4X32_1_INV);
    proof { lemma_mul32_no_overflow(PHILOX_M4X32_0, c0); lemma_mul32_no_overflow(PHILOX_M4X32_1, c2); }
    let hi0 = ((u64::from(PHILOX_M4X32_0) * u64::from(c0)) >> 32) as u32;
    let hi1 = ((u64::from(PHILOX_M4X32_1) * u64::from(c2)) >> 32) as u32;
    [c0, out[0] ^ hi1 ^ key[0], c2, out[2] ^ hi0 ^ key[1]]
}

/// Inverse of `block`: undo round 9 (key k_9) down to round 0 (key k_0).
pub fn block_inv(out: [u32; 4], key: [u32; 2]) -> (c: [u32; 4])
    ensures c == block_inv_spec(out, key)
{
    let ghost k_in = key;
    // k_9 = key bumped 9 times.
    let mut k = key;
    let mut i = 0;
    while i < 9
        invariant 0 <= i <= 9, k == key_at(k_in, i as nat),
        decreases 9 - i
    {
        proof { lemma_bump_key_at(k_in, i as nat); }
        k = Philox4x32::bump_key(k);
        i += 1;
    }
    let mut c = out;
    let mut r: u32 = 10;
    while r > 0
        invariant
            0 <= r <= 10,
            inv_rounds(c, k_in, r as nat) == block_inv_spec(out, k_in),
            r > 0 ==> k == key_at(k_in, (r - 1) as nat),
        decreases r
    {
        c = Self::round_inv(c, k);
        if r > 1 {
            k = Self::unbump_key(k);
            proof {
                lemma_bump_key_at(k_in, (r - 2) as nat);
                lemma_bump_key_injective(k, key_at(k_in, (r - 2) as nat));
            }
        }
        r -= 1;
    }
    c
}

/// Inverse of `bump_key` (needed only by `block_inv`).
pub fn unbump_key(key: [u32; 2]) -> (out: [u32; 2])
    ensures bump_key_spec(out) == key
{
    let out = [key[0].wrapping_sub(PHILOX_W32_0), key[1].wrapping_sub(PHILOX_W32_1)];
    proof { lemma_ext2(bump_key_spec(out), key); }
    out
}

} // impl Philox4x32

/// Pack `(stage_tag, local_id)` into the chain_id lane. (Body verbatim.)
pub const fn stage_chain_id(stage_tag: u32, local_id: u32) -> (id: u32)
    ensures id == stage_chain_id_spec(stage_tag, local_id)
{
    (stage_tag << 20) | (local_id & 0x000F_FFFF)
}

pub open spec fn stage_chain_id_spec(stage_tag: u32, local_id: u32) -> u32 {
    (stage_tag << 20u32) | (local_id & 0x000F_FFFFu32)
}

// ---------------------------------------------------------------------------------------------
// Proofs
// ---------------------------------------------------------------------------------------------

proof fn lemma_ext4(a: [u32; 4], b: [u32; 4])
    requires a[0] == b[0], a[1] == b[1], a[2] == b[2], a[3] == b[3]
    ensures a == b
{
    assert(a@ =~= b@);
}

proof fn lemma_ext2(a: [u32; 2], b: [u32; 2])
    requires a[0] == b[0], a[1] == b[1]
    ensures a == b
{
    assert(a@ =~= b@);
}

/// `m * x` fits in u64, so the exec `wrapping_mul` is the exact product.
proof fn lemma_mul32_no_overflow(m: u32, x: u32)
    ensures (m as u64 * x as u64) < 0x1_0000_0000_0000_0000
{
    vstd::arithmetic::mul::lemma_mul_upper_bound(m as int, 0xFFFF_FFFF, x as int, 0xFFFF_FFFF);
}

/// `M * Minv == 1 (mod 2^32)`, applied: multiplying by M then by Minv (or vice versa) is the identity.
proof fn lemma_mul_inv(x: u32)
    ensures
        mul32(mullo(PHILOX_M4X32_0, x), PHILOX_M4X32_0_INV) == x,
        mullo(PHILOX_M4X32_0, mul32(x, PHILOX_M4X32_0_INV)) == x,
        mul32(mullo(PHILOX_M4X32_1, x), PHILOX_M4X32_1_INV) == x,
        mullo(PHILOX_M4X32_1, mul32(x, PHILOX_M4X32_1_INV)) == x,
{
    assert((((((0xD251_1F53u64 * (x as u64)) as u32) * 0x991A_7CDBu32) % 0x1_0000_0000) as u32) == x) by (bit_vector);
    assert(((0xD251_1F53u64 * ((((x * 0x991A_7CDBu32) % 0x1_0000_0000) as u32) as u64)) as u32) == x) by (bit_vector);
    assert((((((0xCD9E_8D57u64 * (x as u64)) as u32) * 0x6D7C_AE67u32) % 0x1_0000_0000) as u32) == x) by (bit_vector);
    assert(((0xCD9E_8D57u64 * ((((x * 0x6D7C_AE67u32) % 0x1_0000_0000) as u32) as u64)) as u32) == x) by (bit_vector);
}

proof fn lemma_xor_cancel(a: u32, b: u32, c: u32)
    ensures (b ^ a ^ c) ^ b ^ c == a, b ^ (a ^ b ^ c) ^ c == a,
{
    assert((b ^ a ^ c) ^ b ^ c == a) by (bit_vector);
    assert(b ^ (a ^ b ^ c) ^ c == a) by (bit_vector);
}

/// (i) round_inv is a left inverse of round.
pub proof fn theorem_round_inv_round(c: [u32; 4], k: [u32; 2])
    ensures round_inv_spec(round_spec(c, k), k) == c
{
    let o = round_spec(c, k);
    lemma_mul_inv(c[0]);
    lemma_mul_inv(c[2]);
    lemma_xor_cancel(c[1], mulhi(PHILOX_M4X32_1, c[2]), k[0]);
    lemma_xor_cancel(c[3], mulhi(PHILOX_M4X32_0, c[0]), k[1]);
    lemma_ext4(round_inv_spec(o, k), c);
}

/// (i) round_inv is a right inverse of round.
pub proof fn theorem_round_round_inv(o: [u32; 4], k: [u32; 2])
    ensures round_spec(round_inv_spec(o, k), k) == o
{
    let c = round_inv_spec(o, k);
    lemma_mul_inv(o[3]);
    lemma_mul_inv(o[1]);
    lemma_xor_cancel(o[0], mulhi(PHILOX_M4X32_1, c[2]), k[0]);
    lemma_xor_cancel(o[2], mulhi(PHILOX_M4X32_0, c[0]), k[1]);
    lemma_ext4(round_spec(c, k), o);
}

/// bump_key advances key_at by one round.
proof fn lemma_bump_key_at(k: [u32; 2], r: nat)
    ensures bump_key_spec(key_at(k, r)) == key_at(k, r + 1)
{
    let a = k[0] + r * PHILOX_W32_0;
    let b = k[1] + r * PHILOX_W32_1;
    assert((r + 1) * PHILOX_W32_0 == r * PHILOX_W32_0 + PHILOX_W32_0) by (nonlinear_arith);
    assert((r + 1) * PHILOX_W32_1 == r * PHILOX_W32_1 + PHILOX_W32_1) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, PHILOX_W32_0 as int, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(b, PHILOX_W32_1 as int, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_twice(PHILOX_W32_0 as int, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_twice(PHILOX_W32_1 as int, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod(PHILOX_W32_0 as nat, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_small_mod(PHILOX_W32_1 as nat, 0x1_0000_0000);
    lemma_ext2(bump_key_spec(key_at(k, r)), key_at(k, r + 1));
}

proof fn lemma_bump_key_injective(a: [u32; 2], b: [u32; 2])
    requires bump_key_spec(a) == bump_key_spec(b)
    ensures a == b
{
    let (a0, a1, b0, b1) = (a[0], a[1], b[0], b[1]);
    assert(bump_key_spec(a)[0] == bump_key_spec(b)[0] && bump_key_spec(a)[1] == bump_key_spec(b)[1]);
    assert(((a0 + 0x9E37_79B9u32) as u32 == (b0 + 0x9E37_79B9u32) as u32) ==> a0 == b0) by (bit_vector);
    assert(((a1 + 0xBB67_AE85u32) as u32 == (b1 + 0xBB67_AE85u32) as u32) ==> a1 == b1) by (bit_vector);
    lemma_ext2(a, b);
}

/// Inverse rounds undo rounds (n rounds, any n).
proof fn lemma_inv_rounds_rounds(c: [u32; 4], k: [u32; 2], n: nat)
    ensures inv_rounds(rounds(c, k, n), k, n) == c
    decreases n
{
    if n > 0 {
        theorem_round_inv_round(rounds(c, k, (n - 1) as nat), key_at(k, (n - 1) as nat));
        lemma_inv_rounds_rounds(c, k, (n - 1) as nat);
    }
}

proof fn lemma_rounds_inv_rounds(c: [u32; 4], k: [u32; 2], n: nat)
    ensures rounds(inv_rounds(c, k, n), k, n) == c
    decreases n
{
    if n > 0 {
        let c1 = round_inv_spec(c, key_at(k, (n - 1) as nat));
        lemma_rounds_inv_rounds(c1, k, (n - 1) as nat);
        theorem_round_round_inv(c, key_at(k, (n - 1) as nat));
    }
}

/// (ii) block_inv is a left and right inverse of block.
pub proof fn theorem_block_inv_block(c: [u32; 4], k: [u32; 2])
    ensures block_inv_spec(block_spec(c, k), k) == c, block_spec(block_inv_spec(c, k), k) == c
{
    lemma_inv_rounds_rounds(c, k, 10);
    lemma_rounds_inv_rounds(c, k, 10);
}

/// (iii) stage_chain_id is injective on the documented ranges.
pub proof fn theorem_stage_chain_id_injective(s1: u32, l1: u32, s2: u32, l2: u32)
    requires s1 < 4096, s2 < 4096, l1 < 0x10_0000, l2 < 0x10_0000,
             stage_chain_id_spec(s1, l1) == stage_chain_id_spec(s2, l2)
    ensures s1 == s2, l1 == l2
{
    assert(s1 < 4096 && s2 < 4096 && l1 < 0x10_0000 && l2 < 0x10_0000
           && ((s1 << 20u32) | (l1 & 0x000F_FFFFu32)) == ((s2 << 20u32) | (l2 & 0x000F_FFFFu32))
           ==> s1 == s2 && l1 == l2) by (bit_vector);
}

// ---------------------------------------------------------------------------------------------
// Exec-level corollaries: the theorems hold of the actual exec functions.
// ---------------------------------------------------------------------------------------------

pub fn check_round_roundtrip(c: [u32; 4], k: [u32; 2]) -> (r: ([u32; 4], [u32; 4]))
    ensures r.0 == c, r.1 == c
{
    let a = Philox4x32::round_inv(Philox4x32::round(c, k), k);
    let b = Philox4x32::round(Philox4x32::round_inv(c, k), k);
    proof { theorem_round_inv_round(c, k); theorem_round_round_inv(c, k); }
    (a, b)
}

pub fn check_block_roundtrip(c: [u32; 4], k: [u32; 2]) -> (r: ([u32; 4], [u32; 4]))
    ensures r.0 == c, r.1 == c
{
    let a = Philox4x32::block_inv(Philox4x32::block(c, k), k);
    let b = Philox4x32::block(Philox4x32::block_inv(c, k), k);
    proof { theorem_block_inv_block(c, k); }
    (a, b)
}

} // verus!

// Outside `verus!`: not verified, only compiled (`verus --compile`) and run as a sanity check
// that the verified exec code is the real Philox (Random123 KAT vectors) and that the inverses
// round-trip at runtime too. (`by (compute_only)` cannot evaluate the spec: the interpreter
// leaves out-of-range `as u32` / `as u64` casts as uninterpreted `clip(..)` terms.)
fn main() {
    assert_eq!(Philox4x32::block([0, 0, 0, 0], [0, 0]), [0x6627_e8d5, 0xe169_c58d, 0xbc57_ac4c, 0x9b00_dbd8]);
    assert_eq!(Philox4x32::block([u32::MAX; 4], [u32::MAX; 2]), [0x408f_276d, 0x41c8_3b0e, 0xa20b_c7c6, 0x6d54_51fd]);
    assert_eq!(
        Philox4x32::block([0x243f_6a88, 0x85a3_08d3, 0x1319_8a2e, 0x0370_7344], [0xa409_3822, 0x299f_31d0]),
        [0xd16c_fe09, 0x94fd_cceb, 0x5001_e420, 0x2412_6ea1]
    );
    let mut c = [1u32, 2, 3, 4];
    let mut k = [5u32, 6];
    for _ in 0..10_000 {
        assert_eq!(Philox4x32::block_inv(Philox4x32::block(c, k), k), c);
        assert_eq!(Philox4x32::block(Philox4x32::block_inv(c, k), k), c);
        assert_eq!(Philox4x32::round_inv(Philox4x32::round(c, k), k), c);
        let n = Philox4x32::block(c, k);
        c = n;
        k = [n[0] ^ k[1], n[1]];
    }
    for (s, l) in [(0u32, 0u32), (1, 1), (7, 12345), (4095, (1 << 20) - 1)] {
        let id = stage_chain_id(s, l);
        assert_eq!((id >> 20, id & 0x000F_FFFF), (s, l));
    }
    println!("philox_verus runtime KAT + roundtrip checks: OK");
}


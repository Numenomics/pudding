//! Kani harnesses for the extracted RNG, stage packing, certificates and SOTA plan models.

pub mod cert_kani;
#[cfg(any(test, kani))]
mod sota_kani;

use cascade_extracted::rng::{Philox4x32, PHILOX_M4X32_0, PHILOX_M4X32_1};

/// Inverse round: copy of the tested `round_inv` from extracted/src/rng.rs tests (private there).
pub fn round_inv(out: [u32; 4], key: [u32; 2]) -> [u32; 4] {
    let c0 = out[3].wrapping_mul(0x991A_7CDB);
    let c2 = out[1].wrapping_mul(0x6D7C_AE67);
    let hi0 = ((u64::from(PHILOX_M4X32_0) * u64::from(c0)) >> 32) as u32;
    let hi1 = ((u64::from(PHILOX_M4X32_1) * u64::from(c2)) >> 32) as u32;
    [c0, out[0] ^ hi1 ^ key[0], c2, out[2] ^ hi0 ^ key[1]]
}

/// Inverse of the 10-round block: undo round 9 (key k_9) down to round 0 (key k_0).
pub fn block_inv(mut c: [u32; 4], key: [u32; 2]) -> [u32; 4] {
    let mut keys = [key; 10];
    let mut r = 1;
    while r < 10 {
        keys[r] = Philox4x32::bump_key(keys[r - 1]);
        r += 1;
    }
    let mut r = 10;
    while r > 0 {
        r -= 1;
        c = round_inv(c, keys[r]);
    }
    c
}

#[cfg(kani)]
mod harnesses {
    use super::*;
    use cascade_extracted::rng::{PHILOX_W32_0, PHILOX_W32_1};
    use cascade_extracted::stage::stage_chain_id;

    #[kani::proof]
    fn round_inv_after_round() {
        let c: [u32; 4] = kani::any();
        let k: [u32; 2] = kani::any();
        assert_eq!(round_inv(Philox4x32::round(c, k), k), c);
    }

    #[kani::proof]
    fn round_after_round_inv() {
        let c: [u32; 4] = kani::any();
        let k: [u32; 2] = kani::any();
        assert_eq!(Philox4x32::round(round_inv(c, k), k), c);
    }

    /// Only the multiplier-inverse facts, one 32-bit lane at a time (the arithmetic core of
    /// the round inverse).
    #[kani::proof]
    fn multiplier_inverse_lanes() {
        let x: u32 = kani::any();
        assert_eq!(
            ((u64::from(PHILOX_M4X32_0) * u64::from(x)) as u32).wrapping_mul(0x991A_7CDB),
            x
        );
        assert_eq!(
            ((u64::from(PHILOX_M4X32_1) * u64::from(x)) as u32).wrapping_mul(0x6D7C_AE67),
            x
        );
    }

    /// One lane only, solver switched from the default (CaDiCaL) to Kissat.
    #[kani::proof]
    #[kani::solver(kissat)]
    fn multiplier_inverse_m0_kissat() {
        let x: u32 = kani::any();
        assert_eq!(
            ((u64::from(PHILOX_M4X32_0) * u64::from(x)) as u32).wrapping_mul(0x991A_7CDB),
            x
        );
    }

    #[kani::proof]
    #[kani::unwind(11)]
    fn block_inv_after_block() {
        let c: [u32; 4] = kani::any();
        let k: [u32; 2] = kani::any();
        assert_eq!(block_inv(Philox4x32::block(c, k), k), c);
    }

    #[kani::proof]
    fn bump_key_injective() {
        let a: [u32; 2] = kani::any();
        let b: [u32; 2] = kani::any();
        kani::assume(Philox4x32::bump_key(a) == Philox4x32::bump_key(b));
        assert_eq!(a, b);
        let _ = (PHILOX_W32_0, PHILOX_W32_1);
    }

    #[kani::proof]
    fn stage_chain_id_injective_in_range() {
        let (s1, l1, s2, l2): (u32, u32, u32, u32) = kani::any();
        kani::assume(s1 < 4096 && s2 < 4096 && l1 < (1 << 20) && l2 < (1 << 20));
        if stage_chain_id(s1, l1) == stage_chain_id(s2, l2) {
            assert!(s1 == s2 && l1 == l2);
        }
    }

    /// Outside the range the packing aliases; Kani must find the counterexample, so this harness
    /// is expected to FAIL (kani::should_panic turns that into a pass).
    #[kani::proof]
    #[kani::should_panic]
    fn stage_chain_id_not_injective_unbounded() {
        let (s1, l1, s2, l2): (u32, u32, u32, u32) = kani::any();
        if stage_chain_id(s1, l1) == stage_chain_id(s2, l2) {
            assert!(s1 == s2 && l1 == l2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn block_inv_roundtrip() {
        let mut c = [1u32, 2, 3, 4];
        let mut k = [5u32, 6];
        for _ in 0..1000 {
            assert_eq!(block_inv(Philox4x32::block(c, k), k), c);
            c = Philox4x32::block(c, k);
            k = [c[0], c[3]];
        }
    }
}

//! `Philox4x32::{round, bump_key, block}` copied verbatim from
//! `numenomics/crates/numenomics-core/src/rng.rs` (lines 13-20 constants, 53-100),
//! minus the `#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]` on the unit struct
//! (derive impls are extra bodies that crate scope would have to verify; unused here).

/// Multiplier constant `M0` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_0: u32 = 0xD251_1F53;
/// Multiplier constant `M1` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_1: u32 = 0xCD9E_8D57;
/// Weyl bump constant `W0` for Philox-4x32 (golden ratio).
pub const PHILOX_W32_0: u32 = 0x9E37_79B9;
/// Weyl bump constant `W1` for Philox-4x32 (silver ratio / sqrt(3)-1).
pub const PHILOX_W32_1: u32 = 0xBB67_AE85;

/// Stateless **Philox-4x32-10** counter-based bijection.
pub struct Philox4x32;

impl Philox4x32 {
    /// Execute a single Philox-4x32 round.
    #[inline]
    #[must_use]
    pub const fn round(ctr: [u32; 4], key: [u32; 2]) -> [u32; 4] {
        let prod0 = (PHILOX_M4X32_0 as u64).wrapping_mul(ctr[0] as u64);
        #[allow(clippy::cast_possible_truncation)]
        let lo0 = prod0 as u32;
        let hi0 = (prod0 >> 32) as u32;

        let prod1 = (PHILOX_M4X32_1 as u64).wrapping_mul(ctr[2] as u64);
        #[allow(clippy::cast_possible_truncation)]
        let lo1 = prod1 as u32;
        let hi1 = (prod1 >> 32) as u32;

        [hi1 ^ ctr[1] ^ key[0], lo1, hi0 ^ ctr[3] ^ key[1], lo0]
    }

    /// Advance the 64-bit key by the two Weyl constants.
    #[inline]
    #[must_use]
    pub const fn bump_key(key: [u32; 2]) -> [u32; 2] {
        [
            key[0].wrapping_add(PHILOX_W32_0),
            key[1].wrapping_add(PHILOX_W32_1),
        ]
    }

    /// Evaluate all 10 rounds of Philox-4x32-10 on `(ctr, key)`.
    #[inline]
    #[must_use]
    pub const fn block(mut ctr: [u32; 4], mut key: [u32; 2]) -> [u32; 4] {
        let mut r = 0;
        while r < 10 {
            ctr = Self::round(ctr, key);
            if r < 9 {
                key = Self::bump_key(key);
            }
            r += 1;
        }
        ctr
    }
}

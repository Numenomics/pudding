#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// numenomics-core/src/rng.rs: Philox constants and first three methods.
/// Multiplier constant `M0` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_0: u32 = 0xD251_1F53;
/// Multiplier constant `M1` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_1: u32 = 0xCD9E_8D57;
/// Weyl bump constant `W0` for Philox-4x32 (golden ratio).
pub const PHILOX_W32_0: u32 = 0x9E37_79B9;
/// Weyl bump constant `W1` for Philox-4x32 (silver ratio / sqrt(3)-1).
pub const PHILOX_W32_1: u32 = 0xBB67_AE85;

/// Stateless **Philox-4x32-10** counter-based bijection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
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

fn main() {
    let mut report = report::Report::new();
    // Random123 vectors from numenomics-core/tests/core_tests.rs.
    let cases = [
        ([0; 4], [0; 2], [0x6627_e8d5, 0xe169_c58d, 0xbc57_ac4c, 0x9b00_dbd8]),
        ([u32::MAX; 4], [u32::MAX; 2], [0x408f_276d, 0x41c8_3b0e, 0xa20b_c7c6, 0x6d54_51fd]),
        (
            [0x243f_6a88, 0x85a3_08d3, 0x1319_8a2e, 0x0370_7344],
            [0xa409_3822, 0x299f_31d0],
            [0xd16c_fe09, 0x94fd_cceb, 0x5001_e420, 0x2412_6ea1],
        ),
    ];
    for (ctr, key, expected) in cases {
        let actual = Philox4x32::block(ctr, key);
        for i in 0..4 {
            assert!(actual[i] == expected[i]);
            report.word(u64::from(actual[i]));
        }
    }
    report.flush();
}

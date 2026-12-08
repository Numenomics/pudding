//! Copy of `crates/numenomics-core/src/rng.rs` at `d493d01`.
//!
//! Changes from the original: the `serde` derives are dropped, and the `f64` paths
//! (`uniform_f64*`, `normal_f64`, `fill_normal_f64`) and the `spare_normal` cache they use are
//! removed. Everything on the `u32` path is verbatim.
//!
//! Portable counter-based **`Philox-4x32-10`** PRNG (Salmon et al., SC'11).
//!
//! Produces bit-identical 32-bit words and 53-bit uniform `f64` values across
//! CPU, WASM (`wasm32-unknown-unknown`), GPU, worker counts, and batch sizes.
//!
//! Logical address mapping:
//! `(root_seed: u64, phase_domain: PhaseDomain, chain_id: u32, step_idx: u64, subdraw_lane: u32)`
//! -> `key: [u32; 2]` (derived via keyed Philox mix of `root_seed` and `phase_domain`),
//! -> `counter: [u32; 4]` = `[subdraw_lane, step_idx as u32, (step_idx >> 32) as u32, chain_id]`.

/// Multiplier constant `M0` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_0: u32 = 0xD251_1F53;
/// Multiplier constant `M1` for Philox-4x32 (Salmon et al., 2011).
pub const PHILOX_M4X32_1: u32 = 0xCD9E_8D57;
/// Weyl bump constant `W0` for Philox-4x32 (golden ratio).
pub const PHILOX_W32_0: u32 = 0x9E37_79B9;
/// Weyl bump constant `W1` for Philox-4x32 (silver ratio / sqrt(3)-1).
pub const PHILOX_W32_1: u32 = 0xBB67_AE85;

/// Canonical RNG specification identifier recorded in [`crate::result::RunProvenance`].
pub const RNG_SPEC_ID: &str = "Philox-4x32-10";

/// Isolated logical phase domains ensuring pilot adaptation, production sampling,
/// resampling, coupled pairs, and Stan model/GQ streams never collide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum PhaseDomain {
    /// Warmup, mass-matrix / step-size tuning, pilot control fitting.
    Pilot = 1,
    /// Production sampling / independent execution randomness.
    Production = 2,
    /// SMC/WFR/MIS resampling and antithetic pairing.
    Resampling = 3,
    /// Paper 10 shared reflection-maximal MALA & synchronous HMC coupling.
    CoupledPair = 4,
    /// `BridgeStan` `transformed data` model construction seed (strictly separate from GQ).
    StanModelConstruction = 5,
    /// `BridgeStan` per-draw `generated quantities` `bs_rng*` seed.
    StanGeneratedQuantities = 6,
}

impl PhaseDomain {
    /// Return the stable numeric domain tag.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self as u32
    }
}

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

    /// Derive a 64-bit substream key from `(root_seed, phase)` via a keyed Philox mix.
    #[inline]
    #[must_use]
    pub const fn derive_phase_key(root_seed: u64, phase: PhaseDomain) -> [u32; 2] {
        #[allow(clippy::cast_possible_truncation)]
        let base_key = [root_seed as u32, (root_seed >> 32) as u32];
        let mixed = Self::block([phase.as_u32(), 0x517C_C1B7, 0x2722_0A95, 0], base_key);
        [mixed[0], mixed[1]]
    }
}

/// Deterministic counter-based substream anchored at `(root_seed, phase, chain_id, step_idx)`.
///
/// Advances strictly via `subdraw_lane`, producing bit-identical uniform words
/// regardless of thread count or batching strategy.
#[derive(Clone, Debug, PartialEq)]
pub struct Substream {
    key: [u32; 2],
    chain_id: u32,
    step_idx: u64,
    subdraw_lane: u32,
    buffer: [u32; 4],
    buf_idx: usize,
}

impl Substream {
    /// Construct a new substream at `(root_seed, phase, chain_id, step_idx)` with `subdraw_lane = 0`.
    #[must_use]
    pub const fn new(root_seed: u64, phase: PhaseDomain, chain_id: u32, step_idx: u64) -> Self {
        Self::from_phase_key(
            Philox4x32::derive_phase_key(root_seed, phase),
            chain_id,
            step_idx,
        )
    }

    /// Construct a new substream from a pre-derived phase key (hoisting `derive_phase_key`
    /// out of tight particle/step loops). Bit-identical to [`Self::new`].
    #[inline]
    #[must_use]
    pub const fn from_phase_key(key: [u32; 2], chain_id: u32, step_idx: u64) -> Self {
        Self {
            key,
            chain_id,
            step_idx,
            subdraw_lane: 0,
            buffer: [0; 4],
            buf_idx: 4,
        }
    }

    /// Refill the 4-word output buffer from the current `subdraw_lane` and increment the lane.
    #[inline]
    fn refill(&mut self) {
        #[allow(clippy::cast_possible_truncation)]
        let step_lo = self.step_idx as u32;
        let step_hi = (self.step_idx >> 32) as u32;
        let ctr = [self.subdraw_lane, step_lo, step_hi, self.chain_id];
        self.buffer = Philox4x32::block(ctr, self.key);
        self.subdraw_lane = self.subdraw_lane.wrapping_add(1);
        self.buf_idx = 0;
    }

    /// Draw the next deterministic `u32` word.
    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        if self.buf_idx >= 4 {
            self.refill();
        }
        let w = self.buffer[self.buf_idx];
        self.buf_idx += 1;
        w
    }

    /// Draw the next deterministic `u64` word from two `u32` words (little-endian pair).
    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let lo = u64::from(self.next_u32());
        let hi = u64::from(self.next_u32());
        lo | (hi << 32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Known-answer vectors for Philox-4x32-10 (Random123 `kat_vectors`, also recomputed
    /// independently from the round definition in Python).
    #[test]
    fn philox4x32_10_kat() {
        assert_eq!(
            Philox4x32::block([0, 0, 0, 0], [0, 0]),
            [0x6627_e8d5, 0xe169_c58d, 0xbc57_ac4c, 0x9b00_dbd8]
        );
        assert_eq!(
            Philox4x32::block([u32::MAX; 4], [u32::MAX; 2]),
            [0x408f_276d, 0x41c8_3b0e, 0xa20b_c7c6, 0x6d54_51fd]
        );
        assert_eq!(
            Philox4x32::block(
                [0x243f_6a88, 0x85a3_08d3, 0x1319_8a2e, 0x0370_7344],
                [0xa409_3822, 0x299f_31d0]
            ),
            [0xd16c_fe09, 0x94fd_cceb, 0x5001_e420, 0x2412_6ea1]
        );
    }

    /// Modular inverses of the Philox multipliers mod 2^32 (used by the Lean/Verus inverse).
    #[test]
    fn multiplier_inverses() {
        assert_eq!(PHILOX_M4X32_0.wrapping_mul(0x991A_7CDB), 1);
        assert_eq!(PHILOX_M4X32_1.wrapping_mul(0x6D7C_AE67), 1);
    }

    fn round_inv(out: [u32; 4], key: [u32; 2]) -> [u32; 4] {
        let c0 = out[3].wrapping_mul(0x991A_7CDB);
        let c2 = out[1].wrapping_mul(0x6D7C_AE67);
        let hi0 = ((u64::from(PHILOX_M4X32_0) * u64::from(c0)) >> 32) as u32;
        let hi1 = ((u64::from(PHILOX_M4X32_1) * u64::from(c2)) >> 32) as u32;
        [c0, out[0] ^ hi1 ^ key[0], c2, out[2] ^ hi0 ^ key[1]]
    }

    #[test]
    fn round_inverse_roundtrip() {
        let mut s = Substream::from_phase_key([0xdead_beef, 0x1234_5678], 7, 99);
        for _ in 0..10_000 {
            let c = [s.next_u32(), s.next_u32(), s.next_u32(), s.next_u32()];
            let k = [s.next_u32(), s.next_u32()];
            assert_eq!(round_inv(Philox4x32::round(c, k), k), c);
            assert_eq!(Philox4x32::round(round_inv(c, k), k), c);
        }
    }

    /// Word `n` of a fresh substream is word `n % 4` of the block at lane `n / 4`.
    #[test]
    fn substream_word_layout() {
        let key = Philox4x32::derive_phase_key(42, PhaseDomain::Production);
        let mut s = Substream::new(42, PhaseDomain::Production, 3, 0x1_0000_0002);
        for n in 0..64_u32 {
            let blk = Philox4x32::block([n / 4, 2, 1, 3], key);
            assert_eq!(s.next_u32(), blk[(n % 4) as usize]);
        }
    }

    #[test]
    fn next_u64_is_little_endian_pair() {
        let key = [1, 2];
        let mut a = Substream::from_phase_key(key, 0, 0);
        let mut b = Substream::from_phase_key(key, 0, 0);
        let lo = u64::from(b.next_u32());
        let hi = u64::from(b.next_u32());
        assert_eq!(a.next_u64(), lo | (hi << 32));
    }
}

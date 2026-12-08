//! Verbatim copy of the stage tags and `stage_chain_id` from
//! `crates/numenomics-algo/src/transform.rs` (lines 39–73 at `d493d01`).

// ============================================================================
// Disjoint Philox Counter-Lane Stage Tags (14 stages)
// ============================================================================

/// Stage 1: Bounded typical-set scout.
pub const STAGE_SCOUT: u32 = 1;
/// Stage 2: Black-box funnel scale & location discovery.
pub const STAGE_FUNNEL: u32 = 2;
/// Stage 3: Pulled-back L-BFGS charting.
pub const STAGE_CHART: u32 = 3;
/// Stage 4: Affine whitening / Lanczos DPLR probing.
pub const STAGE_WHITEN: u32 = 4;
/// Stage 5: Post-affine quadratic ridge shear fitting & validation.
pub const STAGE_QTM: u32 = 5;
/// Stage 6: Independent pilot routing gate (`M_gate = 128`).
pub const STAGE_GATE_PILOT: u32 = 6;
/// Stage 7: Route A fresh Tier-0 defensive IS production.
pub const STAGE_TIER0_PROD: u32 = 7;
/// Stage 8: Route B Tier-1 radial jet pilot.
pub const STAGE_TIER1_PILOT: u32 = 8;
/// Stage 9: Route B Tier-1 radial jet production.
pub const STAGE_TIER1_PROD: u32 = 9;
/// Stage 10: Route C tempered SMC pilot tuning.
pub const STAGE_SMC_PILOT: u32 = 10;
/// Stage 11: Route C tempered SMC fresh production.
pub const STAGE_SMC_PROD: u32 = 11;
/// Stage 12: Route D flattened NUTS chains.
pub const STAGE_NUTS: u32 = 12;
/// Stage 13: Optional split-half Warp-III / Meng-Wong evidence bridge.
pub const STAGE_BRIDGE: u32 = 13;
/// Stage 14: Dimension-independent basin audit (`dim <= 32`).
pub const STAGE_BASIN: u32 = 14;

/// Pack `(stage_tag, local_id)` into the disjoint `chain_id` counter lane of `Substream`,
/// keeping `root_seed` intact as the full 64-bit Philox key.
#[inline]
#[must_use]
pub const fn stage_chain_id(stage_tag: u32, local_id: u32) -> u32 {
    (stage_tag << 20) | (local_id & 0x000F_FFFF)
}

/// All 14 stage tags, in declaration order.
pub const ALL_STAGES: [u32; 14] = [
    STAGE_SCOUT,
    STAGE_FUNNEL,
    STAGE_CHART,
    STAGE_WHITEN,
    STAGE_QTM,
    STAGE_GATE_PILOT,
    STAGE_TIER0_PROD,
    STAGE_TIER1_PILOT,
    STAGE_TIER1_PROD,
    STAGE_SMC_PILOT,
    STAGE_SMC_PROD,
    STAGE_NUTS,
    STAGE_BRIDGE,
    STAGE_BASIN,
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage_tags_distinct_and_in_range() {
        for (i, &s) in ALL_STAGES.iter().enumerate() {
            assert_eq!(s, i as u32 + 1);
        }
    }

    #[test]
    fn chain_id_roundtrip_in_range() {
        for &s in &[0_u32, 1, 7, 14, 4095] {
            for &l in &[0_u32, 1, 12345, (1 << 20) - 1] {
                let id = stage_chain_id(s, l);
                assert_eq!(id >> 20, s);
                assert_eq!(id & 0x000F_FFFF, l);
            }
        }
    }

    /// Boundary behaviour (not checked by the Rust code): `local_id >= 2^20` aliases
    /// `local_id mod 2^20` within the same stage, and `stage_tag >= 2^12` loses its high bits.
    #[test]
    fn chain_id_boundary_aliasing() {
        assert_eq!(
            stage_chain_id(STAGE_TIER0_PROD, 1 << 20),
            stage_chain_id(STAGE_TIER0_PROD, 0)
        );
        assert_eq!(stage_chain_id(4096, 0), stage_chain_id(0, 0));
        assert_eq!(stage_chain_id(4096, 0), 0);
    }
}

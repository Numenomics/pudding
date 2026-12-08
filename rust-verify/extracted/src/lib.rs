//! Standalone extraction of the Track 2 Rust code from `Numenomics/numenomics@d493d01`.
//!
//! * [`rng`]: `crates/numenomics-core/src/rng.rs` (serde derives and the `f64` /
//!   Box–Muller paths dropped; the `u32` path kept verbatim).
//! * [`stage`]: `stage_chain_id` and the 14 `STAGE_*` tags from
//!   `crates/numenomics-algo/src/transform.rs` lines 39–73 (verbatim).
//! * [`plan`]: a new plain-data `validate_frozen_plan` that checks the structural
//!   invariants which `FunnelTransform::from_parts` does not check (Spec Finding F-1).

#![forbid(unsafe_code)]

pub mod plan;
pub mod rng;
pub mod stage;

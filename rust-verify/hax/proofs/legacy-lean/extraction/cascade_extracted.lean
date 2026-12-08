
-- Legacy lean backend for Hax
-- The Hax prelude library can be found in hax/proof-libs/legacy-lean
import Hax
import Std.Tactic.Do
import Std.Do.Triple
import Std.Tactic.Do.Syntax
open Std.Do
open Std.Tactic

set_option mvcgen.warning false
set_option linter.unusedVariables false


namespace cascade_extracted.rng

--  Multiplier constant `M0` for Philox-4x32 (Salmon et al., 2011).
def PHILOX_M4X32_0 : u32 := (3528531795 : u32)

--  Multiplier constant `M1` for Philox-4x32 (Salmon et al., 2011).
def PHILOX_M4X32_1 : u32 := (3449720151 : u32)

--  Weyl bump constant `W0` for Philox-4x32 (golden ratio).
def PHILOX_W32_0 : u32 := (2654435769 : u32)

--  Weyl bump constant `W1` for Philox-4x32 (silver ratio / sqrt(3)-1).
def PHILOX_W32_1 : u32 := (3144134277 : u32)

--  Canonical RNG specification identifier recorded in [`crate::result::RunProvenance`].
def RNG_SPEC_ID : String := "Philox-4x32-10"

--  Isolated logical phase domains ensuring pilot adaptation, production sampling,
--  resampling, coupled pairs, and Stan model/GQ streams never collide.
inductive PhaseDomain : Type
| --  Warmup, mass-matrix / step-size tuning, pilot control fitting.
    Pilot : PhaseDomain
| --  Production sampling / independent execution randomness.
    Production : PhaseDomain
| --  SMC/WFR/MIS resampling and antithetic pairing.
    Resampling : PhaseDomain
| --  Paper 10 shared reflection-maximal MALA & synchronous HMC coupling.
    CoupledPair : PhaseDomain
| --  `BridgeStan` `transformed data` model construction seed (strictly separate from GQ).
    StanModelConstruction : PhaseDomain
| --  `BridgeStan` per-draw `generated quantities` `bs_rng*` seed.
    StanGeneratedQuantities : PhaseDomain

def PhaseDomain.Pilot.AnonConst : u32 := (1 : u32)

def PhaseDomain.Production.AnonConst : u32 := (2 : u32)

def PhaseDomain.Resampling.AnonConst : u32 := (3 : u32)

def PhaseDomain.CoupledPair.AnonConst : u32 := (4 : u32)

def PhaseDomain.StanModelConstruction.AnonConst : u32 := (5 : u32)

def PhaseDomain.StanGeneratedQuantities.AnonConst : u32 := (6 : u32)

@[spec]
def PhaseDomain_cast_to_repr (x : PhaseDomain) : RustM u32 := do
  match x with
    | (PhaseDomain.Pilot ) => do (pure PhaseDomain.Pilot.AnonConst)
    | (PhaseDomain.Production ) => do (pure PhaseDomain.Production.AnonConst)
    | (PhaseDomain.Resampling ) => do (pure PhaseDomain.Resampling.AnonConst)
    | (PhaseDomain.CoupledPair ) => do (pure PhaseDomain.CoupledPair.AnonConst)
    | (PhaseDomain.StanModelConstruction ) => do
      (pure PhaseDomain.StanModelConstruction.AnonConst)
    | (PhaseDomain.StanGeneratedQuantities ) => do
      (pure PhaseDomain.StanGeneratedQuantities.AnonConst)

@[instance] opaque Impl_3.AssociatedTypes :
  core_models.clone.Clone.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_3 :
  core_models.clone.Clone PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_4.AssociatedTypes :
  core_models.marker.Copy.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_4 :
  core_models.marker.Copy PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_5.AssociatedTypes :
  core_models.fmt.Debug.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_5 :
  core_models.fmt.Debug PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_6.AssociatedTypes :
  core_models.marker.StructuralPartialEq.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_6 :
  core_models.marker.StructuralPartialEq PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_7.AssociatedTypes :
  core_models.cmp.PartialEq.AssociatedTypes PhaseDomain PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_7 :
  core_models.cmp.PartialEq PhaseDomain PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_8.AssociatedTypes :
  core_models.cmp.Eq.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_8 :
  core_models.cmp.Eq PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_9.AssociatedTypes :
  core_models.hash.Hash.AssociatedTypes PhaseDomain :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_9 :
  core_models.hash.Hash PhaseDomain :=
  by constructor <;> exact Inhabited.default

--  Return the stable numeric domain tag.
@[spec]
def Impl.as_u32 (self : PhaseDomain) : RustM u32 := do
  (PhaseDomain_cast_to_repr self)

--  Stateless **Philox-4x32-10** counter-based bijection.
structure Philox4x32 where
  -- no fields

@[instance] opaque Impl_10.AssociatedTypes :
  core_models.clone.Clone.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_10 :
  core_models.clone.Clone Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_11.AssociatedTypes :
  core_models.marker.Copy.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_11 :
  core_models.marker.Copy Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_12.AssociatedTypes :
  core_models.fmt.Debug.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_12 :
  core_models.fmt.Debug Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_13.AssociatedTypes :
  core_models.default.Default.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_13 :
  core_models.default.Default Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_14.AssociatedTypes :
  core_models.marker.StructuralPartialEq.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_14 :
  core_models.marker.StructuralPartialEq Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_15.AssociatedTypes :
  core_models.cmp.PartialEq.AssociatedTypes Philox4x32 Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_15 :
  core_models.cmp.PartialEq Philox4x32 Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_16.AssociatedTypes :
  core_models.cmp.Eq.AssociatedTypes Philox4x32 :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_16 :
  core_models.cmp.Eq Philox4x32 :=
  by constructor <;> exact Inhabited.default

--  Execute a single Philox-4x32 round.
@[spec]
def Impl_1.round (ctr : (RustArray u32 4)) (key : (RustArray u32 2)) :
    RustM (RustArray u32 4) := do
  let prod0 : u64 ←
    (core_models.num.Impl_9.wrapping_mul
      (← (rust_primitives.hax.cast_op PHILOX_M4X32_0 : RustM u64))
      (← (rust_primitives.hax.cast_op (← ctr[(0 : usize)]_?) : RustM u64)));
  let lo0 : u32 ← (rust_primitives.hax.cast_op prod0 : RustM u32);
  let hi0 : u32 ←
    (rust_primitives.hax.cast_op (← (prod0 >>>? (32 : i32))) : RustM u32);
  let prod1 : u64 ←
    (core_models.num.Impl_9.wrapping_mul
      (← (rust_primitives.hax.cast_op PHILOX_M4X32_1 : RustM u64))
      (← (rust_primitives.hax.cast_op (← ctr[(2 : usize)]_?) : RustM u64)));
  let lo1 : u32 ← (rust_primitives.hax.cast_op prod1 : RustM u32);
  let hi1 : u32 ←
    (rust_primitives.hax.cast_op (← (prod1 >>>? (32 : i32))) : RustM u32);
  (pure (RustArray.ofVec #v[(← ((← (hi1 ^^^? (← ctr[(1 : usize)]_?)))
                                ^^^? (← key[(0 : usize)]_?))),
                              lo1,
                              (← ((← (hi0 ^^^? (← ctr[(3 : usize)]_?)))
                                ^^^? (← key[(1 : usize)]_?))),
                              lo0]))

--  Advance the 64-bit key by the two Weyl constants.
@[spec]
def Impl_1.bump_key (key : (RustArray u32 2)) : RustM (RustArray u32 2) := do
  (pure (RustArray.ofVec #v[(← (core_models.num.Impl_8.wrapping_add
                                (← key[(0 : usize)]_?)
                                PHILOX_W32_0)),
                              (← (core_models.num.Impl_8.wrapping_add
                                (← key[(1 : usize)]_?)
                                PHILOX_W32_1))]))

--  Evaluate all 10 rounds of Philox-4x32-10 on `(ctr, key)`.
@[spec]
def Impl_1.block (ctr : (RustArray u32 4)) (key : (RustArray u32 2)) :
    RustM (RustArray u32 4) := do
  let r : i32 := (0 : i32);
  let ⟨ctr, key, r⟩ ←
    (rust_primitives.hax.while_loop
      (fun ⟨ctr, key, r⟩ => (do (pure true) : RustM Bool))
      (fun ⟨ctr, key, r⟩ => (do (r <? (10 : i32)) : RustM Bool))
      (fun ⟨ctr, key, r⟩ =>
        (do
        (rust_primitives.hax.int.from_machine (0 : u32)) :
        RustM hax_lib.int.Int))
      (rust_primitives.hax.Tuple3.mk ctr key r)
      (fun ⟨ctr, key, r⟩ =>
        (do
        let ctr : (RustArray u32 4) ← (Impl_1.round ctr key);
        let key : (RustArray u32 2) ←
          if (← (r <? (9 : i32))) then do
            let key : (RustArray u32 2) ← (Impl_1.bump_key key);
            (pure key)
          else do
            (pure key);
        let r : i32 ← (r +? (1 : i32));
        (pure (rust_primitives.hax.Tuple3.mk ctr key r)) :
        RustM
        (rust_primitives.hax.Tuple3 (RustArray u32 4) (RustArray u32 2) i32))));
  (pure ctr)

--  Derive a 64-bit substream key from `(root_seed, phase)` via a keyed Philox mix.
@[spec]
def Impl_1.derive_phase_key (root_seed : u64) (phase : PhaseDomain) :
    RustM (RustArray u32 2) := do
  let base_key : (RustArray u32 2) :=
    (RustArray.ofVec #v[(← (rust_primitives.hax.cast_op root_seed : RustM u32)),
                          (← (rust_primitives.hax.cast_op
                            (← (root_seed >>>? (32 : i32))) :
                            RustM u32))]);
  let mixed : (RustArray u32 4) ←
    (Impl_1.block
      (RustArray.ofVec #v[(← (Impl.as_u32 phase)),
                            (1367130551 : u32),
                            (656542357 : u32),
                            (0 : u32)])
      base_key);
  (pure (RustArray.ofVec #v[(← mixed[(0 : usize)]_?),
                              (← mixed[(1 : usize)]_?)]))

--  Deterministic counter-based substream anchored at `(root_seed, phase, chain_id, step_idx)`.
-- 
--  Advances strictly via `subdraw_lane`, producing bit-identical uniform words
--  regardless of thread count or batching strategy.
structure Substream where
  key : (RustArray u32 2)
  chain_id : u32
  step_idx : u64
  subdraw_lane : u32
  buffer : (RustArray u32 4)
  buf_idx : usize

@[instance] opaque Impl_17.AssociatedTypes :
  core_models.clone.Clone.AssociatedTypes Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_17 :
  core_models.clone.Clone Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_18.AssociatedTypes :
  core_models.fmt.Debug.AssociatedTypes Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_18 :
  core_models.fmt.Debug Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_19.AssociatedTypes :
  core_models.marker.StructuralPartialEq.AssociatedTypes Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_19 :
  core_models.marker.StructuralPartialEq Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_20.AssociatedTypes :
  core_models.cmp.PartialEq.AssociatedTypes Substream Substream :=
  by constructor <;> exact Inhabited.default

@[instance] opaque Impl_20 :
  core_models.cmp.PartialEq Substream Substream :=
  by constructor <;> exact Inhabited.default

--  Construct a new substream from a pre-derived phase key (hoisting `derive_phase_key`
--  out of tight particle/step loops). Bit-identical to [`Self::new`].
@[spec]
def Impl_2.from_phase_key
    (key : (RustArray u32 2))
    (chain_id : u32)
    (step_idx : u64) :
    RustM Substream := do
  (pure (Substream.mk
    (key := key)
    (chain_id := chain_id)
    (step_idx := step_idx)
    (subdraw_lane := (0 : u32))
    (buffer := (← (rust_primitives.hax.repeat (0 : u32) (4 : usize))))
    (buf_idx := (4 : usize))))

--  Construct a new substream at `(root_seed, phase, chain_id, step_idx)` with `subdraw_lane = 0`.
@[spec]
def Impl_2.new
    (root_seed : u64)
    (phase : PhaseDomain)
    (chain_id : u32)
    (step_idx : u64) :
    RustM Substream := do
  (Impl_2.from_phase_key
    (← (Impl_1.derive_phase_key root_seed phase))
    chain_id
    step_idx)

--  Refill the 4-word output buffer from the current `subdraw_lane` and increment the lane.
@[spec]
def Impl_2.refill (self : Substream) : RustM Substream := do
  let step_lo : u32 ←
    (rust_primitives.hax.cast_op (Substream.step_idx self) : RustM u32);
  let step_hi : u32 ←
    (rust_primitives.hax.cast_op
      (← ((Substream.step_idx self) >>>? (32 : i32))) :
      RustM u32);
  let ctr : (RustArray u32 4) :=
    (RustArray.ofVec #v[(Substream.subdraw_lane self),
                          step_lo,
                          step_hi,
                          (Substream.chain_id self)]);
  let self : Substream :=
    {self with buffer := (← (Impl_1.block ctr (Substream.key self)))};
  let self : Substream :=
    {self
    with subdraw_lane := (← (core_models.num.Impl_8.wrapping_add
      (Substream.subdraw_lane self)
      (1 : u32)))};
  let self : Substream := {self with buf_idx := (0 : usize)};
  (pure self)

--  Draw the next deterministic `u32` word.
@[spec]
def Impl_2.next_u32 (self : Substream) :
    RustM (rust_primitives.hax.Tuple2 Substream u32) := do
  let self : Substream ←
    if (← ((Substream.buf_idx self) >=? (4 : usize))) then do
      let self : Substream ← (Impl_2.refill self);
      (pure self)
    else do
      (pure self);
  let w : u32 ← (Substream.buffer self)[(Substream.buf_idx self)]_?;
  let self : Substream :=
    {self with buf_idx := (← ((Substream.buf_idx self) +? (1 : usize)))};
  let hax_temp_output : u32 := w;
  (pure (rust_primitives.hax.Tuple2.mk self hax_temp_output))

--  Draw the next deterministic `u64` word from two `u32` words (little-endian pair).
@[spec]
def Impl_2.next_u64 (self : Substream) :
    RustM (rust_primitives.hax.Tuple2 Substream u64) := do
  let ⟨tmp0, out⟩ ← (Impl_2.next_u32 self);
  let self : Substream := tmp0;
  let lo : u64 ← (core_models.convert.From._from u64 u32 out);
  let ⟨tmp0, out⟩ ← (Impl_2.next_u32 self);
  let self : Substream := tmp0;
  let hi : u64 ← (core_models.convert.From._from u64 u32 out);
  let hax_temp_output : u64 ← (lo |||? (← (hi <<<? (32 : i32))));
  (pure (rust_primitives.hax.Tuple2.mk self hax_temp_output))

end cascade_extracted.rng


namespace cascade_extracted.stage

--  Stage 1: Bounded typical-set scout.
def STAGE_SCOUT : u32 := (1 : u32)

--  Stage 2: Black-box funnel scale & location discovery.
def STAGE_FUNNEL : u32 := (2 : u32)

--  Stage 3: Pulled-back L-BFGS charting.
def STAGE_CHART : u32 := (3 : u32)

--  Stage 4: Affine whitening / Lanczos DPLR probing.
def STAGE_WHITEN : u32 := (4 : u32)

--  Stage 5: Post-affine quadratic ridge shear fitting & validation.
def STAGE_QTM : u32 := (5 : u32)

--  Stage 6: Independent pilot routing gate (`M_gate = 128`).
def STAGE_GATE_PILOT : u32 := (6 : u32)

--  Stage 7: Route A fresh Tier-0 defensive IS production.
def STAGE_TIER0_PROD : u32 := (7 : u32)

--  Stage 8: Route B Tier-1 radial jet pilot.
def STAGE_TIER1_PILOT : u32 := (8 : u32)

--  Stage 9: Route B Tier-1 radial jet production.
def STAGE_TIER1_PROD : u32 := (9 : u32)

--  Stage 10: Route C tempered SMC pilot tuning.
def STAGE_SMC_PILOT : u32 := (10 : u32)

--  Stage 11: Route C tempered SMC fresh production.
def STAGE_SMC_PROD : u32 := (11 : u32)

--  Stage 12: Route D flattened NUTS chains.
def STAGE_NUTS : u32 := (12 : u32)

--  Stage 13: Optional split-half Warp-III / Meng-Wong evidence bridge.
def STAGE_BRIDGE : u32 := (13 : u32)

--  Stage 14: Dimension-independent basin audit (`dim <= 32`).
def STAGE_BASIN : u32 := (14 : u32)

--  Pack `(stage_tag, local_id)` into the disjoint `chain_id` counter lane of `Substream`,
--  keeping `root_seed` intact as the full 64-bit Philox key.
@[spec]
def stage_chain_id (stage_tag : u32) (local_id : u32) : RustM u32 := do
  ((← (stage_tag <<<? (20 : i32))) |||? (← (local_id &&&? (1048575 : u32))))

--  All 14 stage tags, in declaration order.
def ALL_STAGES : (RustArray u32 14) :=
  RustM.of_isOk
    (do
    (pure (RustArray.ofVec #v[STAGE_SCOUT,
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
                                STAGE_BASIN])))
    (by rfl)

end cascade_extracted.stage


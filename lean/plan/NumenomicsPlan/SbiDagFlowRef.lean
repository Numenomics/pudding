import NumenomicsPlan.SbiDiffRef
import NumenomicsPlan.SbiGpuArtifactRef

/-!
# `NumenomicsPlan.SbiDagFlowRef` — Layer 2 Zero-Mathlib Executable Graph & Schedule Contracts for Arbitrary-Scale `GraphIr` SBI Topologies

Pure, computable Lean 4 discrete graph-theoretic lemmas and executable structural admission
checkers for arbitrary-scale, zero-bottleneck tokenized / factor-graph / plate-aware SBI
architectures (`ArtifactPayloadV1::GraphIr` and `ConditioningRep::TokenSequence`), with **zero
Mathlib dependencies**:

*Scope note (honest proof boundary):*
- **Part 1** proves exact discrete properties over finite edge lists and Boolean partition vectors:
  - `strictCausalEdges_no_self_loop` and `strictCausalEdges_no_cycle`: any directed walk of length
    ≥ 1 along strictly causal edges (`j < i < paramTokens`) has `last < head`, hence acyclic with
    zero self-edges.
  - `splitCouplingWellFormed_valid_edges`: non-degenerate split coupling requires exact partition
    length `paramDim`, both colors (`true` and `false` present — rejecting empty, all-`false`, and
    all-`true` partitions!), and every edge strictly from `false` to `true`, implying zero
    self-loops and no 2-step chains (`couplingEdges_no_two_step_path`).
  - `twoVisitComplementSchedule_covers_all`: an explicit 2-visit schedule `[part, complementMask part]`
    of length `paramDim` satisfies the executable coverage check `allCoordsCoveredByVisits`,
    proving every coordinate `i < paramDim` is transformed in at least one visit (an expressivity
    property; normalization itself depends on per-visit bijectivity).
- **Part 2** connects Part 1's executable graph, partition, coverage, and inversion-depth checkers
  directly into `checkGraphIrTopologyContract` (binding concrete `causalEdges`, `visitSchedules`,
  and `inversionDepthExecuted ≥ requiredInversionDepth` — NOT bare mask booleans!). Remaining
  runtime/neural properties (invertibility of the flow transform itself — note conditioners need
  not be invertible — absence of hidden parameter-to-context leakage, observation-only halting
  schedules `R(y)`, and example-local causal-only routing free of batch/cross-position competition)
  are explicitly marked as trusted attestations (`*Attested : Bool`) to be checked by runtime unit
  tests outside this zero-Mathlib checker layer.

- **Part 3** provides an executable zero-Mathlib reference implementation of **reverse-order
  variable elimination fill-in** (`reverseEliminateFillIn`) for `.num` conditioned moral graphs,
  proving `reverseEliminateFillIn_strictCausal` (every emitted parent edge is strictly causal and
  acyclic), `fillIn_ABC_order_ACB_adds_AC` (reproducing the exact `A - B - C` fill-in edge `(C, A)`
  under order `(A, C, B)` that an un-triangulated moral mask drops), and
  `fillIn_ABC_order_BAC_preserves_indep` (zero fill-in under perfect elimination order `(B, A, C)`).

Zero unfinished proofs; strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumenomicsPlan.SbiDagFlowRef

open NumenomicsPlan.SbiDiffRef NumenomicsPlan.SbiGpuArtifactRef

/-! ## Part 1: Finite Graph Acyclicity, Non-Degenerate Split Coupling & Schedule Coverage -/

/-- A directed edge `(target, source)` in a parameter-token conditioner mask is strictly causal
within `0..paramTokens-1` iff `source < target` and `target < paramTokens`. -/
def isStrictCausalEdge (paramTokens : Nat) (e : Nat × Nat) : Bool :=
  decide (e.2 < e.1 && e.1 < paramTokens)

/-- Every edge in `edges` is strictly causal within `paramTokens`. -/
def strictCausalEdgesValid (paramTokens : Nat) (edges : List (Nat × Nat)) : Bool :=
  edges.all (isStrictCausalEdge paramTokens)

/-- Predicate stating that `path` is a valid directed walk in `edges`. -/
def IsDirectedWalk (edges : List (Nat × Nat)) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (u, v) ∈ edges ∧ IsDirectedWalk edges (v :: rest)

/-- Strictly causal edge lists have `source < target` and zero self-loops (`target ≠ source`). -/
theorem strictCausalEdges_no_self_loop (paramTokens : Nat) (edges : List (Nat × Nat))
    (hvalid : strictCausalEdgesValid paramTokens edges = true) :
    ∀ e ∈ edges, e.2 < e.1 ∧ e.1 ≠ e.2 := by
  intro e he
  unfold strictCausalEdgesValid at hvalid
  rw [List.all_eq_true] at hvalid
  have h := hvalid e he
  unfold isStrictCausalEdge at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  omega

private theorem walk_head_gt_last_of_strict_lt (edges : List (Nat × Nat))
    (hlt : ∀ e ∈ edges, e.2 < e.1) :
    ∀ (u v : Nat) (mid : List Nat),
      IsDirectedWalk edges (u :: v :: mid) →
      (v :: mid).getLast (List.cons_ne_nil v mid) < u := by
  intro u v mid
  induction mid generalizing u v with
  | nil =>
    intro hwalk
    simp only [IsDirectedWalk] at hwalk
    have h := hlt (u, v) hwalk.1
    simpa using h
  | cons w rest ih =>
    intro hwalk
    simp only [IsDirectedWalk] at hwalk
    have h1 := hlt (u, v) hwalk.1
    have h2 := ih v w hwalk.2
    have hlast : (v :: w :: rest).getLast (List.cons_ne_nil v (w :: rest)) =
        (w :: rest).getLast (List.cons_ne_nil w rest) := rfl
    omega

/-- Any directed walk of length ≥ 1 along strictly causal edges has `last < head`, hence strictly
causal edge lists contain NO directed cycles of any length. -/
theorem strictCausalEdges_no_cycle (paramTokens : Nat) (edges : List (Nat × Nat))
    (hvalid : strictCausalEdgesValid paramTokens edges = true)
    (u v : Nat) (mid : List Nat)
    (hwalk : IsDirectedWalk edges (u :: v :: mid)) :
    (v :: mid).getLast (List.cons_ne_nil v mid) ≠ u := by
  have hlt : ∀ e ∈ edges, e.2 < e.1 := fun e he =>
    (strictCausalEdges_no_self_loop paramTokens edges hvalid e he).1
  have hstrict := walk_head_gt_last_of_strict_lt edges hlt u v mid hwalk
  omega

/-- A split-channel coupling edge `(target, source)` is valid for Boolean partition `part`
(`true` = transformed, `false` = unchanged conditioner) iff `part[target]? = some true` and
`part[source]? = some false`. -/
def isCouplingEdge (part : List Bool) (e : Nat × Nat) : Bool :=
  (part[e.1]? == some true) && (part[e.2]? == some false)

def couplingEdgesValid (part : List Bool) (edges : List (Nat × Nat)) : Bool :=
  edges.all (isCouplingEdge part)

/-- A non-degenerate split-coupling visit over `paramDim` coordinates requires exact length
`paramDim`, at least one `true` (transformed) coordinate, at least one `false` (conditioning)
coordinate, and all conditioner edges bipartite from `false` to `true`. -/
def splitCouplingVisitValid (paramDim : Nat) (visit : List Bool × List (Nat × Nat)) : Bool :=
  (visit.1.length == paramDim) &&
  visit.1.contains true &&
  visit.1.contains false &&
  couplingEdgesValid visit.1 visit.2

/-- Valid split-channel coupling masks forbid self-conditioning (`target ≠ source`). -/
theorem couplingEdges_no_self_loop (part : List Bool) (edges : List (Nat × Nat))
    (hvalid : couplingEdgesValid part edges = true) :
    ∀ e ∈ edges, part[e.1]? = some true ∧ part[e.2]? = some false ∧ e.1 ≠ e.2 := by
  intro e he
  unfold couplingEdgesValid at hvalid
  rw [List.all_eq_true] at hvalid
  have h := hvalid e he
  unfold isCouplingEdge at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  intro heq
  rw [heq] at h
  rw [h.1] at h
  cases h.2

/-- Valid split-channel coupling edge lists have no 2-step chain `(u, v), (v, w)`. -/
theorem couplingEdges_no_two_step_path (part : List Bool) (edges : List (Nat × Nat))
    (hvalid : couplingEdgesValid part edges = true)
    (u v w : Nat)
    (h1 : (u, v) ∈ edges) (h2 : (v, w) ∈ edges) :
    False := by
  have hv_false := (couplingEdges_no_self_loop part edges hvalid (u, v) h1).2.1
  have hv_true := (couplingEdges_no_self_loop part edges hvalid (v, w) h2).1
  rw [hv_false] at hv_true
  cases hv_true

/-- Rejects empty, all-`false`, and all-`true` degenerate coupling partitions. -/
theorem splitCouplingVisitValid_rejects_degenerate :
    splitCouplingVisitValid 0 ([], []) = false ∧
    splitCouplingVisitValid 2 ([false, false], []) = false ∧
    splitCouplingVisitValid 2 ([true, true], []) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Bitwise complement of a Boolean coupling mask. -/
def complementMask (part : List Bool) : List Bool :=
  part.map (!·)

/-- Executable check that every coordinate `i < paramDim` is marked `true` (transformed) in at
least one visit of `partitions`. -/
def allCoordsCoveredByVisits (paramDim : Nat) (partitions : List (List Bool)) : Bool :=
  (List.range paramDim).all (fun i => partitions.any (fun p => p[i]? == some true))

theorem complement_partition_covers_every_coord (part : List Bool) (i : Nat)
    (hi : i < part.length) :
    (part[i]? = some true ∧ (complementMask part)[i]? = some false) ∨
    (part[i]? = some false ∧ (complementMask part)[i]? = some true) := by
  unfold complementMask
  rw [List.getElem?_eq_getElem hi]
  have hi' : i < (part.map (!·)).length := by simpa using hi
  rw [List.getElem?_eq_getElem hi', List.getElem_map]
  cases part[i]
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Exact non-vacuous coverage theorem: for any partition `part` of length `paramDim`, the explicit
2-visit complementary schedule `[part, complementMask part]` passes `allCoordsCoveredByVisits`. -/
theorem twoVisitComplementSchedule_covers_all (paramDim : Nat) (part : List Bool)
    (hlen : part.length = paramDim) :
    allCoordsCoveredByVisits paramDim [part, complementMask part] = true := by
  unfold allCoordsCoveredByVisits
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hi' : i < part.length := by omega
  rcases complement_partition_covers_every_coord part i hi' with ⟨h1, _⟩ | ⟨_, h2⟩
  · simp [h1]
  · simp [h2]

/-! ## Part 2: Executable Arbitrary-Scale `GraphIr` Topology Admission Contract -/

/-- Conditioning representation kind matching `crates/numenomics-sbi-train-gpu`. -/
inductive ConditioningRepKind where
  | denseSummary
  | tokenSequence
  | plateFactorGraph
  deriving DecidableEq, Repr, Inhabited

/-- Arbitrary-scale SBI generator topology families supported by `ArtifactPayloadV1::GraphIr`. -/
inductive GraphIrTopologyKind where
  | couplingRqs
  | mafRqs
  | jetCouplingViT
  | starFlowExact
  | dagAutoregressiveFlow
  | hierarchicalFactorizedFlow
  | loopedCouplingFlow
  | flowMatchingICfm
  | semigroupFlowMapUhfm
  | simformerScoreTransformer
  | pfnSimulationBank
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `GraphIr` topology supports exact normalized log-density (`NormalizedPosterior`). -/
def topologySupportsNormalizedDensity : GraphIrTopologyKind → Bool
  | .couplingRqs                => true
  | .mafRqs                     => true
  | .jetCouplingViT             => true
  | .starFlowExact              => true
  | .dagAutoregressiveFlow      => true
  | .hierarchicalFactorizedFlow => true
  | .loopedCouplingFlow         => true
  | .flowMatchingICfm           => false
  | .semigroupFlowMapUhfm       => false
  | .simformerScoreTransformer  => false
  | .pfnSimulationBank          => false

/-- Whether a topology uses an explicit strict-causal autoregressive parameter-token edge list. -/
def topologyUsesCausalEdges : GraphIrTopologyKind → Bool
  | .mafRqs                => true
  | .starFlowExact         => true
  | .dagAutoregressiveFlow => true
  | _                      => false

/-- Whether a topology uses explicit split-channel coupling visit schedules. -/
def topologyUsesCouplingSchedule : GraphIrTopologyKind → Bool
  | .couplingRqs        => true
  | .jetCouplingViT     => true
  | .loopedCouplingFlow => true
  | _                   => false

/-- Executable contract input for arbitrary-scale `GraphIr` payloads.
Structural graph properties (`causalEdges`, `couplingVisits`, `inversionDepthExecuted` vs
`requiredInversionDepth`) are verified directly by executable checkers; runtime/neural properties
are explicitly suffixed `Attested`. -/
structure GraphIrTopologyInput where
  topology : GraphIrTopologyKind
  conditioning : ConditioningRepKind
  claimedCapability : ArtifactCapability
  paramDim : Nat
  causalEdges : List (Nat × Nat)
  couplingVisits : List (List Bool × List (Nat × Nat))
  requiredInversionDepth : Nat
  inversionDepthExecuted : Nat
  flowTransformInvertibleAttested : Bool
  withinTokenTransformInvertibleAttested : Bool
  rltRestrictedToConditionerHiddenAttested : Bool
  noParamToContextLeakageAttested : Bool
  obsOnlyHaltingScheduleAttested : Bool
  exampleLocalCausalRoutingAttested : Bool
  deriving DecidableEq, Repr, Inhabited

def GraphIrTopologyValid (input : GraphIrTopologyInput) : Prop :=
  1 ≤ input.paramDim ∧
  input.noParamToContextLeakageAttested = true ∧
  input.obsOnlyHaltingScheduleAttested = true ∧
  input.exampleLocalCausalRoutingAttested = true ∧
  (input.claimedCapability = .normalizedPosterior →
    topologySupportsNormalizedDensity input.topology = true ∧
    input.requiredInversionDepth ≤ input.inversionDepthExecuted ∧
    input.flowTransformInvertibleAttested = true ∧
    input.withinTokenTransformInvertibleAttested = true ∧
    (topologyUsesCausalEdges input.topology = true →
      strictCausalEdgesValid input.paramDim input.causalEdges = true) ∧
    (topologyUsesCouplingSchedule input.topology = true →
      2 ≤ input.paramDim ∧
      2 ≤ input.couplingVisits.length ∧
      input.couplingVisits.all (splitCouplingVisitValid input.paramDim) = true ∧
      allCoordsCoveredByVisits input.paramDim (input.couplingVisits.map Prod.fst) = true)) ∧
  (input.topology = .loopedCouplingFlow →
    input.rltRestrictedToConditionerHiddenAttested = true)

/-- Executable structural + attestation admission checker for arbitrary-scale `GraphIr` topologies. -/
def checkGraphIrTopologyContract (input : GraphIrTopologyInput) : Except String Unit :=
  if input.paramDim == 0 then
    .error "GRAPH_IR_ZERO_PARAM_DIM"
  else if !input.noParamToContextLeakageAttested then
    .error "GRAPH_IR_PARAM_TO_CONTEXT_LEAK"
  else if !input.obsOnlyHaltingScheduleAttested then
    .error "GRAPH_IR_NON_OBS_HALTING_SCHEDULE"
  else if !input.exampleLocalCausalRoutingAttested then
    .error "GRAPH_IR_NON_LOCAL_OR_FUTURE_ROUTING"
  else if input.claimedCapability == .normalizedPosterior &&
          !topologySupportsNormalizedDensity input.topology then
    .error "GRAPH_IR_SAMPLER_TOPOLOGY_CLAIMS_NORMALIZED"
  else if input.claimedCapability == .normalizedPosterior &&
          input.inversionDepthExecuted < input.requiredInversionDepth then
    .error "GRAPH_IR_INSUFFICIENT_INVERSION_DEPTH"
  else if input.claimedCapability == .normalizedPosterior &&
          !input.flowTransformInvertibleAttested then
    .error "GRAPH_IR_FLOW_TRANSFORM_NOT_INVERTIBLE"
  else if input.claimedCapability == .normalizedPosterior &&
          !input.withinTokenTransformInvertibleAttested then
    .error "GRAPH_IR_PATCH_NOT_INVERTIBLE"
  else if input.claimedCapability == .normalizedPosterior &&
          topologyUsesCausalEdges input.topology &&
          !strictCausalEdgesValid input.paramDim input.causalEdges then
    .error "GRAPH_IR_INVALID_CAUSAL_EDGES"
  else if input.claimedCapability == .normalizedPosterior &&
          topologyUsesCouplingSchedule input.topology &&
          input.paramDim < 2 then
    .error "GRAPH_IR_COUPLING_DIM_LT_TWO"
  else if input.claimedCapability == .normalizedPosterior &&
          topologyUsesCouplingSchedule input.topology &&
          input.couplingVisits.length < 2 then
    .error "GRAPH_IR_COUPLING_FEWER_THAN_TWO_VISITS"
  else if input.claimedCapability == .normalizedPosterior &&
          topologyUsesCouplingSchedule input.topology &&
          !input.couplingVisits.all (splitCouplingVisitValid input.paramDim) then
    .error "GRAPH_IR_INVALID_COUPLING_VISIT"
  else if input.claimedCapability == .normalizedPosterior &&
          topologyUsesCouplingSchedule input.topology &&
          !allCoordsCoveredByVisits input.paramDim (input.couplingVisits.map Prod.fst) then
    .error "GRAPH_IR_COUPLING_UNCOVERED_COORD"
  else if input.topology == .loopedCouplingFlow &&
          !input.rltRestrictedToConditionerHiddenAttested then
    .error "GRAPH_IR_LOOPED_RLT_ON_FLOW_STATE"
  else
    .ok ()

theorem checkGraphIrTopologyContract_sound (input : GraphIrTopologyInput) :
    checkGraphIrTopologyContract input = .ok () ↔ GraphIrTopologyValid input := by
  unfold checkGraphIrTopologyContract GraphIrTopologyValid
  by_cases hdim : input.paramDim = 0
  · simp [hdim]
  · have hdim1 : 1 ≤ input.paramDim := by omega
    cases hleak : input.noParamToContextLeakageAttested
    · simp [hdim]
    · cases hhalt : input.obsOnlyHaltingScheduleAttested
      · simp [hdim]
      · cases hroute : input.exampleLocalCausalRoutingAttested
        · simp [hdim]
        · by_cases hcap : input.claimedCapability = .normalizedPosterior
          · cases hsup : topologySupportsNormalizedDensity input.topology
            · simp [hdim, hcap]
            · by_cases hdep : input.inversionDepthExecuted < input.requiredInversionDepth
              · simp [hdim, hcap, hdep]; omega
              · have hdep_ok : input.requiredInversionDepth ≤ input.inversionDepthExecuted := by omega
                cases hfi : input.flowTransformInvertibleAttested
                · simp [hdim, hcap, hdep]
                · cases hpi : input.withinTokenTransformInvertibleAttested
                  · simp [hdim, hcap, hdep]
                  · cases hce : topologyUsesCausalEdges input.topology
                    · cases hcs : topologyUsesCouplingSchedule input.topology
                      · by_cases hloop : input.topology = .loopedCouplingFlow
                        · cases hrlt : input.rltRestrictedToConditionerHiddenAttested
                          · simp [hdim, hcap, hdep, hloop]
                          · simp [hdim, hdim1, hcap, hdep, hdep_ok, hloop]
                        · simp [hdim, hdim1, hcap, hdep, hdep_ok, hloop]
                      · by_cases hdim2 : input.paramDim < 2
                        · simp [hdim, hcap, hdep, hdim2]; omega
                        · have hdim2_ok : 2 ≤ input.paramDim := by omega
                          by_cases hvlen : input.couplingVisits.length < 2
                          · simp [hdim, hcap, hdep, hdim2, hvlen]; omega
                          · have hvlen_ok : 2 ≤ input.couplingVisits.length := by omega
                            cases hvok : input.couplingVisits.all (splitCouplingVisitValid input.paramDim)
                            · simp [hdim, hcap, hdep, hdim2, hvlen]
                            · cases hcov : allCoordsCoveredByVisits input.paramDim
                                (input.couplingVisits.map Prod.fst)
                              · simp [hdim, hcap, hdep, hdim2, hvlen]
                              · by_cases hloop : input.topology = .loopedCouplingFlow
                                · cases hrlt : input.rltRestrictedToConditionerHiddenAttested
                                  · simp [hdim, hcap, hdep, hdim2, hvlen, hloop]
                                  · simp [hdim, hdim1, hcap, hdep, hdep_ok, hdim2, hdim2_ok,
                                      hvlen, hvlen_ok, hloop]
                                · simp [hdim, hdim1, hcap, hdep, hdep_ok, hdim2, hdim2_ok,
                                    hvlen, hvlen_ok, hloop]
                    · cases hcev : strictCausalEdgesValid input.paramDim input.causalEdges
                      · simp [hdim, hcap, hdep]
                      · cases hcs : topologyUsesCouplingSchedule input.topology
                        · by_cases hloop : input.topology = .loopedCouplingFlow
                          · cases hrlt : input.rltRestrictedToConditionerHiddenAttested
                            · simp [hdim, hcap, hdep, hloop]
                            · simp [hdim, hdim1, hcap, hdep, hdep_ok, hloop]
                          · simp [hdim, hdim1, hcap, hdep, hdep_ok, hloop]
                        · by_cases hdim2 : input.paramDim < 2
                          · simp [hdim, hcap, hdep, hdim2]; omega
                          · have hdim2_ok : 2 ≤ input.paramDim := by omega
                            by_cases hvlen : input.couplingVisits.length < 2
                            · simp [hdim, hcap, hdep, hdim2, hvlen]; omega
                            · have hvlen_ok : 2 ≤ input.couplingVisits.length := by omega
                              cases hvok : input.couplingVisits.all (splitCouplingVisitValid input.paramDim)
                              · simp [hdim, hcap, hdep, hdim2, hvlen]
                              · cases hcov : allCoordsCoveredByVisits input.paramDim
                                  (input.couplingVisits.map Prod.fst)
                                · simp [hdim, hcap, hdep, hdim2, hvlen]
                                · by_cases hloop : input.topology = .loopedCouplingFlow
                                  · cases hrlt : input.rltRestrictedToConditionerHiddenAttested
                                    · simp [hdim, hcap, hdep, hdim2, hvlen, hloop]
                                    · simp [hdim, hdim1, hcap, hdep, hdep_ok, hdim2, hdim2_ok,
                                        hvlen, hvlen_ok, hloop]
                                  · simp [hdim, hdim1, hcap, hdep, hdep_ok, hdim2, hdim2_ok,
                                      hvlen, hvlen_ok, hloop]
          · by_cases hloop : input.topology = .loopedCouplingFlow
            · cases hrlt : input.rltRestrictedToConditionerHiddenAttested
              · simp [hdim, hcap, hloop]
              · simp [hdim, hdim1, hcap, hloop]
            · simp [hdim, hdim1, hcap, hloop]

theorem checkGraphIrTopologyContract_rejects_sampler_topology_claiming_normalized
    (input : GraphIrTopologyInput)
    (hcap : input.claimedCapability = .normalizedPosterior)
    (hsamp : topologySupportsNormalizedDensity input.topology = false) :
    checkGraphIrTopologyContract input ≠ .ok () := by
  intro hok
  have hv := (checkGraphIrTopologyContract_sound input).mp hok
  have hnorm := hv.2.2.2.2.1 hcap
  rw [hsamp] at hnorm
  cases hnorm.1

theorem checkGraphIrTopologyContract_rejects_insufficient_inversion_depth_on_normalized
    (input : GraphIrTopologyInput)
    (hcap : input.claimedCapability = .normalizedPosterior)
    (hshort : input.inversionDepthExecuted < input.requiredInversionDepth) :
    checkGraphIrTopologyContract input ≠ .ok () := by
  intro hok
  have hv := (checkGraphIrTopologyContract_sound input).mp hok
  have hnorm := hv.2.2.2.2.1 hcap
  have hdep := hnorm.2.1
  omega

theorem checkGraphIrTopologyContract_rejects_uncovered_coupling_schedule
    (input : GraphIrTopologyInput)
    (hcap : input.claimedCapability = .normalizedPosterior)
    (hcs : topologyUsesCouplingSchedule input.topology = true)
    (huncov : allCoordsCoveredByVisits input.paramDim (input.couplingVisits.map Prod.fst) = false) :
    checkGraphIrTopologyContract input ≠ .ok () := by
  intro hok
  have hv := (checkGraphIrTopologyContract_sound input).mp hok
  have hnorm := hv.2.2.2.2.1 hcap
  have hsched := hnorm.2.2.2.2.2 hcs
  rw [huncov] at hsched
  cases hsched.2.2.2

/-- Concrete witness: a 4D `jetCouplingViT` with alternating complementary masks and valid
bipartite edges passes `checkGraphIrTopologyContract`. -/
def jet4dWitness : GraphIrTopologyInput :=
  { topology := .jetCouplingViT
    conditioning := .tokenSequence
    claimedCapability := .normalizedPosterior
    paramDim := 4
    causalEdges := []
    couplingVisits :=
      [ ([false, false, true, true], [(2, 0), (2, 1), (3, 0), (3, 1)])
      , ([true, true, false, false], [(0, 2), (0, 3), (1, 2), (1, 3)]) ]
    requiredInversionDepth := 2
    inversionDepthExecuted := 2
    flowTransformInvertibleAttested := true
    withinTokenTransformInvertibleAttested := true
    rltRestrictedToConditionerHiddenAttested := true
    noParamToContextLeakageAttested := true
    obsOnlyHaltingScheduleAttested := true
    exampleLocalCausalRoutingAttested := true }

theorem jet4dWitness_admissible :
    checkGraphIrTopologyContract jet4dWitness = .ok () := rfl

/-! ## Part 3: Executable Reverse-Order Variable Elimination Fill-In Reference (`.num` Moral Graph) -/

/-- Canonicalize an undirected edge `{u, v}` with `u ≠ v` as `(max u v, min u v)` so `source < target`. -/
def orientUndirected (u v : Nat) : Option (Nat × Nat) :=
  if u == v then none
  else if v < u then some (u, v)
  else some (v, u)

/-- Deduplicate a list of edges, retaining the last occurrence of each edge. -/
def dedupEdges : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: es =>
    let rest := dedupEdges es
    if rest.contains e then rest else e :: rest

/-- All ordered distinct pairs `(a, b)` with `b < a` from a list of surviving lower-indexed
neighbors (forming the elimination clique). -/
def cliqueFillEdges : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    let fromX := xs.filterMap (fun y => orientUndirected x y)
    fromX ++ cliqueFillEdges xs

/-- Filter edges to strictly valid pairs `(target, source)` with `source < target < paramDim`. -/
def initMoralEdges (paramDim : Nat) (undirected : List (Nat × Nat)) : List (Nat × Nat) :=
  dedupEdges (undirected.filterMap (fun e =>
    match orientUndirected e.1 e.2 with
    | some p => if p.1 < paramDim then some p else none
    | none => none))

/-- Single elimination step for vertex `k` (eliminating in reverse autoregressive order `D-1..0`):
collect all surviving lower-indexed neighbors `{j < k}` of `k`, connect them pairwise into a
clique, and append those fill-in edges. -/
def eliminateVertexStep (edges : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) :=
  let lowerNbrs := edges.filterMap (fun e => if e.1 == k then some e.2 else none)
  dedupEdges (edges ++ cliqueFillEdges lowerNbrs)

/-- Eliminate vertices `k - 1, k - 2, ..., 0` in reverse autoregressive order. -/
def eliminateDown : List (Nat × Nat) → Nat → List (Nat × Nat)
  | edges, 0 => edges
  | edges, k + 1 => eliminateDown (eliminateVertexStep edges k) k

/-- Executable reverse-elimination fill-in over a conditioned moral graph on `0..paramDim-1`:
returns the exact filled strict-causal parent edge list `(target, source)` (`source < target`). -/
def reverseEliminateFillIn (paramDim : Nat) (undirected : List (Nat × Nat)) : List (Nat × Nat) :=
  eliminateDown (initMoralEdges paramDim undirected) paramDim

private theorem dedupEdges_mem {e : Nat × Nat} :
    ∀ {xs : List (Nat × Nat)}, e ∈ dedupEdges xs → e ∈ xs
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [dedupEdges] at h
    split at h
    · exact List.mem_cons_of_mem x (dedupEdges_mem h)
    · simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (dedupEdges_mem htail)

private theorem orientUndirected_some_lt {u v : Nat} {p : Nat × Nat}
    (h : orientUndirected u v = some p) :
    p.2 < p.1 ∧ (p.1 = u ∨ p.1 = v) ∧ (p.2 = u ∨ p.2 = v) := by
  unfold orientUndirected at h
  by_cases heq : u = v
  · simp [heq] at h
  · by_cases hlt : v < u
    · simp [heq, hlt] at h
      subst h
      exact ⟨hlt, Or.inl rfl, Or.inr rfl⟩
    · simp [heq, hlt] at h
      subst h
      exact ⟨by omega, Or.inr rfl, Or.inl rfl⟩

private theorem cliqueFillEdges_valid (paramDim : Nat) :
    ∀ (nbrs : List Nat),
      (∀ x ∈ nbrs, x < paramDim) →
      ∀ e ∈ cliqueFillEdges nbrs, isStrictCausalEdge paramDim e = true
  | [], _, _, h => nomatch h
  | x :: xs, hlt, e, he => by
    simp only [cliqueFillEdges, List.mem_append] at he
    rcases he with hfrom | htail
    · rw [List.mem_filterMap] at hfrom
      rcases hfrom with ⟨y, hy, hor⟩
      have ⟨h1, h2, _⟩ := orientUndirected_some_lt hor
      have hx : x < paramDim := hlt x (by simp)
      have hy' : y < paramDim := hlt y (by simp [hy])
      unfold isStrictCausalEdge
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      rcases h2 with rfl | rfl <;> omega
    · exact cliqueFillEdges_valid paramDim xs (fun z hz => hlt z (by simp [hz])) e htail

private theorem initMoralEdges_valid (paramDim : Nat) (undirected : List (Nat × Nat)) :
    strictCausalEdgesValid paramDim (initMoralEdges paramDim undirected) = true := by
  unfold strictCausalEdgesValid initMoralEdges
  rw [List.all_eq_true]
  intro e he
  have hmem := dedupEdges_mem he
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨raw, _, hmatch⟩
  cases hor : orientUndirected raw.1 raw.2 with
  | none => simp [hor] at hmatch
  | some p =>
    simp only [hor] at hmatch
    split at hmatch
    · rename_i hlt
      injection hmatch with hpe
      subst hpe
      have ⟨hsrc, _, _⟩ := orientUndirected_some_lt hor
      unfold isStrictCausalEdge
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨hsrc, hlt⟩
    · cases hmatch

private theorem eliminateVertexStep_preserves_valid (paramDim : Nat)
    (edges : List (Nat × Nat)) (k : Nat)
    (hvalid : strictCausalEdgesValid paramDim edges = true) :
    strictCausalEdgesValid paramDim (eliminateVertexStep edges k) = true := by
  unfold strictCausalEdgesValid at hvalid ⊢
  rw [List.all_eq_true] at hvalid ⊢
  intro e he
  unfold eliminateVertexStep at he
  have hmem := dedupEdges_mem he
  rw [List.mem_append] at hmem
  rcases hmem with hold | hfill
  · exact hvalid e hold
  · apply cliqueFillEdges_valid paramDim _ _ e hfill
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨edge, hedge, hcond⟩
    split at hcond
    · injection hcond with hxeq
      subst hxeq
      have hsc := hvalid edge hedge
      unfold isStrictCausalEdge at hsc
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hsc
      omega
    · cases hcond

private theorem eliminateDown_preserves_valid (paramDim : Nat) :
    ∀ (k : Nat) (edges : List (Nat × Nat)),
      strictCausalEdgesValid paramDim edges = true →
      strictCausalEdgesValid paramDim (eliminateDown edges k) = true
  | 0, _, hvalid => hvalid
  | k + 1, edges, hvalid =>
    eliminateDown_preserves_valid paramDim k (eliminateVertexStep edges k)
      (eliminateVertexStep_preserves_valid paramDim edges k hvalid)

/-- Structural soundness: for ANY input moral graph on `0..paramDim-1`, reverse-order elimination
fill-in produces a strictly causal, acyclic, self-loop-free edge list. -/
theorem reverseEliminateFillIn_strictCausal (paramDim : Nat) (undirected : List (Nat × Nat)) :
    strictCausalEdgesValid paramDim (reverseEliminateFillIn paramDim undirected) = true :=
  eliminateDown_preserves_valid paramDim paramDim (initMoralEdges paramDim undirected)
    (initMoralEdges_valid paramDim undirected)

/-- Exact regression witness for the `A - B - C` fill-in counterexample:
under autoregressive order `(0=A, 1=C, 2=B)` with moral edges `{(0, 2), (2, 1)}`,
eliminating `B=2` adds the required fill-in edge `(1, 0)` (`C` conditioned on `A`),
which the un-triangulated moral filter `initMoralEdges` misses. -/
theorem fillIn_ABC_order_ACB_adds_AC :
    (1, 0) ∈ reverseEliminateFillIn 3 [(0, 2), (2, 1)] ∧
    (1, 0) ∉ initMoralEdges 3 [(0, 2), (2, 1)] := by
  decide

/-- Perfect-elimination witness on the same `A - B - C` graph under order `(0=B, 1=A, 2=C)`
with moral edges `{(0, 1), (0, 2)}`: zero fill-in edge `(2, 1)` is added, preserving exact
conditional independence `A ⊥ C | B, Y`. -/
theorem fillIn_ABC_order_BAC_preserves_indep :
    (2, 1) ∉ reverseEliminateFillIn 3 [(0, 1), (0, 2)] ∧
    (1, 0) ∈ reverseEliminateFillIn 3 [(0, 1), (0, 2)] ∧
    (2, 0) ∈ reverseEliminateFillIn 3 [(0, 1), (0, 2)] := by
  decide

end NumenomicsPlan.SbiDagFlowRef

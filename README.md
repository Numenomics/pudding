# Pudding

When can [Cascade](https://github.com/Numenomics/numenomics) use a proposal fitted on pilot draws to estimate the normalizing constant? The [pilot example](CASCADE.md) follows the argument from Lean to Rust and a numerical test. It explains how reusing draws or dropping incomplete runs can bias the answer.

The [Gaussian shell study](SHELLS.md) asks what a proposal misses when it learns only the radius. The [conditional analysis](CONDITIONAL_SHELLS.md) derives how width errors scale with dimension and gives a moment-preserving correction for weak funnels. Both are theoretical studies.

The [foundations inventory](SOTA_FOUNDATIONS.md) relates 127 theorems to `numenomics` and the `apin` referee. The [SOTA plan](VNEXT_REPORT.md#sota-plan-after-46702a0) adds composite prewhitening, exact DEO counts, randomized WALNUTS path ratios, planar fold hysteresis and a thinning counterexample. Five [Comparator specs](lean/ComparatorChallenges/README.md) list 96 theorem names. Three further challenges remain open.

## Where to start

| Track | Scope | Start here |
| --- | --- | --- |
| Current Cascade | Statements used by the sampler, counterexamples and their implementation links | [Findings and open obligations](VNEXT_REPORT.md), [evidence](lean/CascadeVNext/TceEvidence.lean), [specification map](VNEXT_SPEC_MAPPING.md), [Rust experiments](rust-verify-vnext/NOTES.md) |
| Epistemic PFN | Predictive laws, chronological covariance, discovery kernels and integer certificates | [26 Lean theorems and eight captured Rust kernels](VNEXT_SPEC_MAPPING.md#epistemic-pfn) |
| Supporting theory | Reusable results in probability, decision theory and asymptotics. A theorem here contributes to a sampler claim only once its assumptions are matched to that route. | [Phase 3 imports and audit](lean/CascadeVNext/Phase3Audit.lean) |
| Earlier Cascade | Historical pilot, frozen statements and extracted Rust kernels | [Milestones below](#historical-pilot), [specification map](SPEC_MAPPING.md) |

## Build and audit

With Elan installed, run the following from the repository root.

```bash
cd lean
lake exe cache get
lake build Cascade CascadeVNext Prism
lake env lean Cascade/Audit.lean
lake env lean CascadeVNext/Phase1Audit.lean
lake env lean CascadeVNext/Phase2Audit.lean
lake env lean CascadeVNext/Phase3Audit.lean
lake env lean Prism/Audit.lean
```

The [verification workflow](.github/workflows/verify.yml) checks 866 declarations with `#print axioms` across five audit files. The four Cascade and CascadeVNext audits cover 769 in total, with 284 in [Cascade](lean/Cascade/Audit.lean), 92 in [Phase 1](lean/CascadeVNext/Phase1Audit.lean), 112 in [Phase 2](lean/CascadeVNext/Phase2Audit.lean) and 281 in [Phase 3](lean/CascadeVNext/Phase3Audit.lean). [Prism](lean/Prism/Audit.lean) adds 97. The standalone shell research modules have separate checks outside that total.

CI runs Verus on 87 obligations and `cargo test --locked` in the extracted and Kani crates. Model checking with `cargo kani` is separate. Of 21 harnesses, 16 established a property or confirmed an expected counterexample, including eight SOTA checks. Five historical RNG inverse checks timed out. The [Rust notes](rust-verify/NOTES.md) explain what each result covers.

The [Anneal job](rust-verify/anneal/README.md) uses `cargo-anneal 0.2.0-alpha.18` to capture Rust MIR for 21 functions in eight verification units. It checks stage packing, one Philox round, SoA indexing, two slot masks, DEO counts, the downstream reserve, the Stage 0 fallback allowance, the stop latch, WALNUTS dyadic halving caps and step counts, and planar fold hysteresis transitions. The eight [PFN discrete scalar kernels](rust-verify/anneal/pfn/lib.rs) cover context visibility, dyadic tickets, conformal rank and integer total variation. CI also requires six deliberately broken proofs to fail.

## Historical pilot

The original Cascade v5.4 pilot used engine revision `d493d01`. Its two tracks covered the frozen pullback and defensive importance sampling in Lean, and selected RNG and indexing code in Rust. The counts in this inventory describe those milestones.

| File | Content |
|---|---|
| [`lean/Cascade/Spec.lean`](lean/Cascade/Spec.lean) | Frozen Pilot definitions and target statements (43 `Prop`s) |
| [`lean/Cascade/Milestone2Spec.lean`](lean/Cascade/Milestone2Spec.lean) | Frozen Milestone 2 definitions and target statements (26 `Prop`s) |
| [`lean/Cascade/Milestone3Spec.lean`](lean/Cascade/Milestone3Spec.lean) | Frozen Milestone 3 definitions and target statements (27 `Prop`s) |
| [`lean/Cascade/Milestone4Spec.lean`](lean/Cascade/Milestone4Spec.lean) | Frozen Milestone 4 definitions and target statements (23 `Prop`s) |
| [`lean/Cascade/Milestone5Spec.lean`](lean/Cascade/Milestone5Spec.lean) | Frozen Milestone 5 bridge definitions and target statements (9 `Prop`s) |
| [`SPEC_MAPPING.md`](SPEC_MAPPING.md) | Each Lean definition mapped to its Rust line and design-doc formula |
| [`lean/Cascade/Transform.lean`](lean/Cascade/Transform.lean) | Transform theorems (bijection, Jacobians, VJP, pullback measure) |
| [`lean/Cascade/DefensiveIS.lean`](lean/Cascade/DefensiveIS.lean) | Route A theorems (unbiased `Ẑ`, 0.50 ESS floor, `χ²` finiteness) |
| [`lean/Cascade/Rng.lean`](lean/Cascade/Rng.lean) | Philox bijectivity, `stage_chain_id` injectivity, substream stream identity |
| [`lean/Cascade/Leapfrog.lean`](lean/Cascade/Leapfrog.lean) | `∇ log q_0`, leapfrog volume/reversibility, single- & multi-chart auxiliary HMC invariance |
| [`lean/Cascade/TemperedSmc.lean`](lean/Cascade/TemperedSmc.lean) | Systematic & chart-sorted resampling, waste-free `P`-step, Feynman–Kac `Ẑ` unbiasedness |
| [`lean/Cascade/SuwaTodo.lean`](lean/Cascade/SuwaTodo.lean) | Suwa–Todo geometric balance, zero-rejection optimality, Route F Pool-MCMC `π`-invariance |
| [`lean/Cascade/DelayedAcceptance.lean`](lean/Cascade/DelayedAcceptance.lean) | Harmonic-oscillator pCN invariance, random-angle DA, speculative parallel DA bit-identity |
| [`lean/Cascade/MamsGeometry.lean`](lean/Cascade/MamsGeometry.lean) | MAMS spherical kick norm/rapidity/reversibility, `S^{d-1}` Jacobian, partial spherical refresh invariance |
| [`lean/Cascade/MamsInvariance.lean`](lean/Cascade/MamsInvariance.lean) | MAMS Omelyan MN2 trajectory Jacobian/reversibility, skew-detailed balance, whitening pullback |
| [`lean/Cascade/Walnuts.lean`](lean/Cascade/Walnuts.lean) | `LowRankDiagMetric` SPD & log-det, Omelyan MN2, WALNUTS backward-level involution & Boltzmann invariance |
| [`lean/Cascade/NutsOrbit.lean`](lean/Cascade/NutsOrbit.lean) | U-turn/diameter reversal symmetry, `build_tree` multinomial law, biased progressive NUTS invariance |
| [`lean/Cascade/StickyZigZag.lean`](lean/Cascade/StickyZigZag.lean) | Sticky Zig-Zag PDMP generator invariance, `r = s κ` uniqueness, `LinearRateBound`, lazy/eager bisimulation |
| [`lean/Cascade/CrownCert.lean`](lean/Cascade/CrownCert.lean) | CROWN-OS* interval arithmetic, Mills ratio / Gaussian tail, BSP coverage, evidence enclosure soundness |
| [`lean/Cascade/SteinSosCert.lean`](lean/Cascade/SteinSosCert.lean) | Stein-SOS Gram positivity, polynomial Stein identity `∫ (A g) p = 0`, exact `Dyadic` & expectation soundness |
| [`lean/Cascade/WalnutsNutsBridge.lean`](lean/Cascade/WalnutsNutsBridge.lean) | WALNUTS-inside-NUTS partial reversible orbit composition & combined `π`-invariance |
| [`lean/Cascade/StickyZigZagCoupled.lean`](lean/Cascade/StickyZigZagCoupled.lean) | Coupled `d`-D Sticky Zig-Zag generator invariance on `exp(-U) ∏ (dx_i + κ_i⁻¹ δ_0)` via Fubini disintegration |
| [`lean/Cascade/CertFloatingPoint.lean`](lean/Cascade/CertFloatingPoint.lean) | Outward-rounded intervals, wide-mantissa `Dyadic` truncation, executable greedy BSP refinement, `RefDistTracker` error envelope |
| [Pilot and Milestones 2–5](REPORT.md) | Revision pins, spec amendments, counterexamples and verification scope |

## Rules

* No `sorry`, `admit`, `axiom`, `native_decide` or `bv_decide`. The audit allows only
  `propext`, `Classical.choice` and `Quot.sound`.
* `Spec.lean` is frozen. A proof must have exactly the type of its `Spec` statement.
  Any change to a statement is logged as a Spec Finding in `REPORT.md`.

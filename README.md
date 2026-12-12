# Pudding

Pudding records what we can establish about [Cascade](https://github.com/Numenomics/numenomics) and what still depends on the implementation. Start with one question. If the sampler fits a proposal from a pilot, when can it use that proposal to estimate the normalizing constant?

The [pilot proposal example](CASCADE.md) follows that question from the Lean statement through Rust and a numerical test. It also lists the assumptions that remain to be checked.

The [Gaussian shell study](SHELLS.md) asks when a proposal should change its radius, its direction or both. It includes a one-call construction, proofs of finite algebraic claims and counterexamples. This is theory ahead of implementation.
The [conditional shell analysis](CONDITIONAL_SHELLS.md) derives how width errors scale with dimension and gives a moment-preserving correction for weak funnels.

The [SOTA foundations](SOTA_FOUNDATIONS.md) inventory records 88 new Lean 4.36.0 theorems across four modules (`MultiDriverCgtt`, `SplitHarmonicWindow`, `MultiChartTailBridge`, `RefereeRisk`), axiom-audited alongside the 157 prior theorems for **245 total audited declarations**. The [`lean/ComparatorChallenges/`](lean/ComparatorChallenges/README.md) specs pin 96 `leanprover/comparator`-compatible challenge declarations across five JSON specs, plus three open `statements_only` community challenges.

## What belongs here

| Track | Scope | Start here |
| --- | --- | --- |
| Current Cascade | Statements used by the sampler, counterexamples and their implementation links | [Evidence](lean/CascadeVNext/TceEvidence.lean), [specification map](VNEXT_SPEC_MAPPING.md), [Rust experiments](rust-verify-vnext/NOTES.md) |
| Supporting theory | Reusable results in probability, decision theory and asymptotics. A theorem here contributes to a sampler claim only once its assumptions are matched to that route. | [Phase 3 imports and audit](lean/CascadeVNext/Phase3Audit.lean) |
| Earlier Cascade | Historical pilot, frozen statements and extracted Rust kernels | [Milestones below](#historical-pilot), [specification map](SPEC_MAPPING.md) |

Keep the general mathematics available to import. Prioritize a new theorem when it changes an algorithm choice, explains a failure, or establishes a condition used in production. Record which of those questions it answers.

## Build and audit

With Elan installed, run the following from the repository root.

```bash
cd lean
lake exe cache get
lake build Cascade CascadeVNext
lake env lean CascadeVNext/Phase3Audit.lean
```

The [verification workflow](.github/workflows/verify.yml) checks the Lean build and audits axiom dependencies. Verus and the Rust checks cover selected implementations. Passing the Lean audit alone says nothing about a particular binary or its error rate.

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
| [`lean/Cascade/Audit.lean`](lean/Cascade/Audit.lean) | `#print axioms` for every exported theorem and anti-vacuity witness (245 total: 157 prior + 88 SOTA; see [`SOTA_FOUNDATIONS.md`](SOTA_FOUNDATIONS.md)) |
| [`rust-verify/`](rust-verify/) | Extracted Rust, Verus (`philox`, `plan`, `indexed_event_heap`: 87 verified, 0 errors), Kani (8 verified including IEEE-754 `cert_kani`), Aeneas/Hax, `NOTES.md` |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Continuous CI enforcement: Verus (3 files + escape-hatch audit), Lean build + forbidden-token + standard-axiom audit, Rust unit tests |
| [`REPORT.md`](REPORT.md) | Pilot theorem inventory, axiom audit, spec findings, effort calibration |
| [`MILESTONE2_REPORT.md`](MILESTONE2_REPORT.md) | Milestone 2 theorem inventory, spec findings, Colab reproduction, updated calibration |
| [`MILESTONE3_REPORT.md`](MILESTONE3_REPORT.md) | Milestone 3 theorem inventory (MAMS + NUTS/WALNUTS), Colab reproduction, updated calibration |
| [`MILESTONE4_REPORT.md`](MILESTONE4_REPORT.md) | Milestone 4 theorem inventory (StickyZigZag + `cert.rs` + Verus heap), Colab reproduction, final calibration |
| [`MILESTONE5_REPORT.md`](MILESTONE5_REPORT.md) | Milestone 5 composition/rounding bridges, bit-level IEEE-754 Kani proofs, CI workflow, Colab reproduction |

## Rules

* No `sorry`, `admit`, `axiom`, `native_decide` or `bv_decide`. The audit allows only
  `propext`, `Classical.choice` and `Quot.sound`.
* `Spec.lean` is frozen. A proof must have exactly the type of its `Spec` statement.
  Any change to a statement is logged as a Spec Finding in `REPORT.md`.

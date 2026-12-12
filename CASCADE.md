# From a pilot decision to an evidence estimate

A pilot can select a proposal and a batch size. Reusing the same favorable draws to estimate the normalizing constant can bias the answer. Even an estimator with the right expectation can become biased if we report only runs that happened to finish.

## What the proof says

[Phase2Spec](lean/CascadeVNext/Phase2Spec.lean) states `depth0_fresh_unbiased` for a fixed proposal and weights, with pilot-dependent sample size. [TceEvidence](lean/CascadeVNext/TceEvidence.lean) proves it and gives counterexamples for pilot reuse and conditioning on completion.

[`pilot_proposal_evidence`](lean/CascadeVNext/PilotProposal.lean) lets the proposal itself vary with a finite pilot. Read the weights as finite probability masses. Conditional on pilot outcome *p*, each production draw must have law *qₚ*. Every state with positive target mass must have proposal support. The pilot chooses a positive batch size before observing production weights.

For any pilot event A, the expected weight mean multiplied by the indicator of A is the target mass times the probability of A. The result uses only the marginal law of each draw. Dependence among draws still matters for variance. This is a first-moment statement about the unlogged estimate. It gives no guarantee for its logarithm, self-normalized posterior expectations, or a batch selected by its realized weights.

## Where the assumptions meet Rust

The source links use the engine measured at [9ed045a](https://github.com/Numenomics/numenomics/tree/9ed045a). The companion test lives in `crates/numenomics-vnext/tests/pilot_proposal.rs`.

| Assumption | Implementation | Remaining work |
| --- | --- | --- |
| The pilot fixes the proposal and size | [run_tce](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/tce.rs#L1572-L1599) caps production by the remaining budget. Fewer than two draws leave the request incomplete. | Check every early return and the event used to decide whether to report. |
| Each production draw follows the fitted proposal | [depth1_is_in](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/tce/smc.rs#L1395-L1426) keys draws by phase and lane. | Separate streams alone cannot prove the conditional law. Match each sampler to its density, including support boundaries. |
| The estimator averages unlogged weights | Rust computes log-sum-exp minus log batch size. | Bound floating-point error and specify zero mass, underflow and non-finite evaluations. |
| The result can support an evidence claim | [tce_result](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/dispatcher.rs#L640-L676) checks normalization provenance and completion. | Extend the finite model to continuous proposals and distinguish an unresolved claim from a zero estimate. |

The Rust test uses two intervals of unit length with target masses 2 and 1. Pilot draws select the left-bin probability and the batch size. For each realized batch, the test compares the returned estimate with the arithmetic mean computed directly from the bin counts. A separate [budget test](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/tests/routes.rs#L354-L392) exercises an exhausted pilot.

Run the following in the engine repository.

```bash
cargo test --locked -p numenomics-vnext --test pilot_proposal
cargo test --locked -p numenomics-vnext --test routes s29_depth_zero
```

## Next proof obligations

For each change, state the claim and counterexample first. Write down what the optimized code must preserve, then compare its output with an independent reference before timing it. Keep a failed hypothesis alongside the test that exposed it.

The [symmetry theorem](lean/CascadeVNext/Phase3SymmetryNrpt.lean) is a useful next case. It assumes a finite state space with a unique chamber representative. The [Rust implementation](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/symmetry.rs) acts on real vectors and probes generators at finitely many points. A continuous argument has to account for chamber walls, ties, and almost-everywhere uniqueness. The probes can falsify a proposed symmetry but cannot establish it globally.

## vNext experiment 002

[Refresh.lean](lean/CascadeVNext/Refresh.lean) studies a frozen affine chart with standard normal independence proposals. The log ratio equals the difference between two residuals. A global bound on residual error gives a lower bound on log acceptance. A pilot that sees only part of the domain gives no such guarantee. The counterexample gives every pilot location residual zero and one missed location residual ten.

The statements use rational log scores. They leave the Gaussian change of variables, floating-point implementation and mixing time outside their scope. The [Rust experiment](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/lib.rs) keeps the acceptance test even after a favorable pilot. Its analytic Gaussian test compares the actual mapped draws to an independent formula, and its curved example checks fallback.

Run `lean CascadeVNext/Refresh.lean` inside the Lean project. This file needs only the standard library.

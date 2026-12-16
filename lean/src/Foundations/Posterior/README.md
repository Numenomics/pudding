# Finite posterior calculations

[Import all modules](../Posterior.lean) · [Axiom audit](../Audit.lean) · [Separate hypergraph proof](../../../../overlap/README.md)

From `lean/`, run `lake build Foundations` and `lake env lean src/Foundations/Audit.lean`. For just these modules use `lake build Foundations.Posterior`. The 16 files are part of the ordinary Lean 4.37 build. The audit names all 274 theorem declarations from this collection, including supporting lemmas. Each name starts with `Posterior.`.

## Selecting a batch

For a finite alphabet, a pool of $m+1$ fresh iid draws from $Q$ and positive weights proportional to $dP/dQ$, give index $i$ probability $(t-\log w_i)_+$ of deletion, with $t$ chosen to make the probabilities sum to one. The total variation distance of the ordered output law from $P^{\otimes m}$ is at most $(m+1)(m+2)D/2$, where $D$ is the actual reverse KL, $D(Q\Vert P)$. The guarantee averages over new pools and selection. Reusing the realized pool or estimating $D$ from it requires a different argument.

* [Deletion](Deletion.lean) develops the finite laws, the no-clipping case, and the binary priority experiment. [Projection](Projection.lean) proves `LogProject.anyBatch`, `LogProject.projectionBound`, existence of the threshold, and the error charge for a perturbed log score. The comparison with a particular priority witness takes any finite index type of cardinality 256. The audit specializes the three comparisons to `Fin 256`. The continuous priority experiment still needs a mathematical reduction to the finite one. See [papers #34](https://github.com/Numenomics/papers/issues/34).
* [Two](Two.lean) treats the two-candidate rule under supplied weight endpoints. [Poisson](Poisson.lean) proves the scalar optimization and a finite weighted comparison. The limiting experiments for [#13](https://github.com/Numenomics/papers/issues/13) and [#35](https://github.com/Numenomics/papers/issues/35) require additional analysis.

## Marked paths and paired runs

For the statistical assumptions, counterexamples and open questions, see [papers #48](https://github.com/Numenomics/papers/issues/48). In particular, `stationaryAverages` in [Chain](Chain.lean) separates two claims. At a fixed horizon the one-third correction leaves the expected report unchanged for each initial position. Under the stationary marked law it also reduces squared error by at least the Dirichlet energy of the query divided by $9n$.

* [WindowControl](WindowControl.lean) and [Chain](Chain.lean) prove the mean identity from arbitrary starts and the variance comparisons at stationarity for a fixed horizon. The finite marked-law identities are hypotheses. Fitting a kernel does not prove stationarity.
* [Bridge](Bridge.lean) and [Contrast](Contrast.lean) give conditional mean and loss comparisons on finite paths with the stated partitions and hidden choices. An application must verify what is recorded and what is hidden.
* [Windows](Windows.lean) treats a directional three-index flow. [Pairing](Pairing.lean) proves finite two-run comparisons and orientation identities. Invariance or a coupling alone does not ensure a gain for a chosen statistic.

## Integration, rejection and reporting

| Source | Checked conclusion | Separate obligation |
|---|---|---|
| [Grid](Grid.lean) | TV and acceptance from uniform likelihood-ratio bounds, with the finite endpoints of `grid6808` | Verify the actual quadrature moments for [#27](https://github.com/Numenomics/papers/issues/27). |
| [Envelope](Envelope.lean), [Sums](Sums.lean) | Exponential envelopes, conditional mass, quartic and three-square comparisons | Establish the input moments, continuous normalizers, rejection probability and cost for [#38](https://github.com/Numenomics/papers/issues/38) and [#41](https://github.com/Numenomics/papers/issues/41). |
| [Sweep](Sweep.lean) | Ordered contraction and forest arithmetic | Prove the scalar conditional comparison and implementation accuracy for [#40](https://github.com/Numenomics/papers/issues/40). |
| [Resolution](Resolution.lean), [Reserve](Reserve.lean) | Finite integer allocation, dual bounds and decoder charges | Verify continuous slices and the numerical error budget for [#43](https://github.com/Numenomics/papers/issues/43). |

The [shared-measurement application](https://github.com/Numenomics/papers/issues/47) uses the selection argument. Its continuous conditioning proof, numerical tables and executable sampler are outside these declarations.

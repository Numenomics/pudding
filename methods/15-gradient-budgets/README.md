# #15 · Gradient budgets for a joint draw from many small blocks

[papers#15](https://github.com/Numenomics/papers/issues/15) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

In a hierarchical model, fixing a shared parameter can leave thousands of small independent posteriors. One full-vector gradient call probes every block at its own point. How many calls does one joint draw need, with controlled total variation (TV)?

## Method

The setting is $D$ known independent blocks of fixed dimension $b$. The potential is $V=\sum_i V_i$ with $V_i(0)=0$, $\nabla V_i(0)=0$ and $I\preceq\nabla^2V_i\preceq2I$.

- Lower bound: hide signs on disjoint smooth bumps so that each query reveals at most one sign per block. A bounded test then correlates with the parity of the hidden signs. Amplify the correlation over $D$ blocks and take a union bound over guessed transcripts.
- Upper bound: build dyadic tables of gradient integrals from a few pilot evaluations. Pick one segment per block in proportion to its error bound and query a random point on it, which gives an unbiased remaining potential. Use Poisson thinning, with a bounded-density fallback at the hard cap.

## Main claims and their scope

- At any fixed TV error in $(0,1)$ the call cap is $Q(D,b)=(1/(2\alpha)+o(1))\log D/\log\log D$. Here $\alpha=\min(1,2/b)$ for gradients, with or without one total value, and $\alpha=2/b$ when every factor value is returned.
- In units of $\log D/\log\log D$, an exact draw costs $1/\alpha$ calls in expectation. TV $\exp(-D^\beta)$ costs $(1+\beta)/(2\alpha)$ for $0<\beta\le1$.
- A related claim for $C^s$ log-densities on $[0,1]^b$: the minimax one-draw TV error from $n$ value queries satisfies $\log e_n=-(s/b+o(1))n\log n$.

All claims assume a known block partition, exact real arithmetic, the stated Hessian bounds and free work outside the oracle. Only queries count.

## Proof status

Written arguments. Two AI reviews checked the expected-cost bound, the second with a different proof based on likelihood densities. The extension to $D^{o(1)}$ adaptive linear measurements per call (`bundle/proofs/expected/`, sections 4 and 5) has not had its own review. The checkers verify small exact cases. They do not verify the asymptotic constants.

## Failure cases and why it was dropped

- An exact finite test gave an adaptive algorithm success 11/12 against 7/8 for a fixed choice. A purely nonadaptive parity argument is therefore not enough, and the adaptive small-ball step is the fragile part.
- The oracle model is unusual: known blocks, exact reals, and no charge for processing. Unknown rotations or a concentrated coupling fall outside it.
- The numerical check (about 14 times smaller Hellinger error at eight calls on 128 factors) is motivation only. The pilot lost at four calls.
- Both screens scored it low on significance and leverage. No Numenomics code uses this oracle model, so there is nothing to salvage for the engine or for Harlequin.

## Files

- `bundle/review/15/`: the agent review, `check.py`, the correction script and results.
- `bundle/proofs/expected/`: the expected-cost argument and its checker.
- `bundle/tracking/`: the original brief and update.

Both `check.py` scripts ran without error on 18 December 2026.

## Related

A different question, many draws from one scalar posterior, is [#20](../20-scalar-oracle-cost/README.md).

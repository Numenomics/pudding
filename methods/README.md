# Archived research methods

This directory keeps 15 research candidates from [Numenomics/papers](https://github.com/Numenomics/papers) that we decided not to write up as journal papers. Each folder records the problem, the method, what was claimed and how far the proofs got. It also keeps the checker scripts and proof notes. The original research bundle was not under version control, so this is now the only maintained copy.

Nothing here is a verified theorem unless a Lean file under `lean/src/` says so. AI agents wrote the proofs, and other AI agents reviewed them. No human referee has read any of them.

## Why these were dropped

On 18 December 2026 two independent screens (Claude and Gemini Neon) scored the 36 open candidates for novelty, significance, tractability and leverage. The joint report put these 15 on its drop list. The usual reasons were:

- Prior work already has the main result (#26, #37).
- The constants are too large to use (#38).
- A simple baseline wins in practice (#17, #19, #21, #22, #29).
- The model or oracle is a narrow toy (#15, #16, #20, #28, #32, #41, #43).

## Index

| Issue | Method | Proof status | Salvaged in | Why dropped |
|---|---|---|---|---|
| [#15](15-gradient-budgets/README.md) | Gradient-call budgets for a joint draw from many small independent blocks | Written argument; checker passes | No | Exotic oracle model; the adaptive lower bound is fragile |
| [#16](16-parity-tempering/README.md) | Independent sampler for a sparse parity posterior where tempering is slow | Written argument; checker passes | No | Hand-built ensemble; at calibrated noise the posterior collapses to one state |
| [#17](17-spanning-tree-draws/README.md) | Exact draws of graph edge precisions through random spanning trees | Written argument; checker passes | No | A product approximation already has vanishing error |
| [#19](19-coupled-loo/README.md) | One coupled exact simulation for all leave-one-out posteriors | Written argument; checker needs missing code | No | Influence approximations and quadrature are more accurate |
| [#20](20-scalar-oracle-cost/README.md) | Query cost of many independent draws from a scalar posterior | Written argument; checker passes | No | The squared-log rate belongs to one contrived function class |
| [#21](21-exchange-forests/README.md) | Posterior covariance from exchange forests on pairs of draws | Written argument; checker passes | No | Fitting the field from the same draws was 11 times better |
| [#22](22-gibbs-moment-control/README.md) | A conditional-moment control variate for bipartite Gibbs samplers | Written argument; checker passes | No | Gain disappears under a broad prior; silent bias off the bipartite class |
| [#26](26-gaussian-tv-budgets/README.md) | Two-noise Chebyshev Gaussian sampler with an exact TV bound | Written argument; checker passes | [harlequin#60](https://github.com/Numenomics/harlequin/issues/60) | The sampler is already in Dogariu (arXiv:2611.15849) |
| [#28](28-likelihood-communication/README.md) | Bits needed to send a likelihood that works under any later prior | Written argument; checker passes | No | Close to classical metric-entropy results; contrived communication model |
| [#29](29-cubic-tilt-spheres/README.md) | Rejection sampler for logistic posteriors using the cubic tilt on spheres | Written argument; checker needs missing code | No | A logit-beta proposal and independence Metropolis do better |
| [#32](32-shared-randomness/README.md) | How many shared labels a correctable Gaussian approximation needs | Written argument; most checkers pass | No | One continuous latent variable removes the problem; prior work on common information |
| [#37](37-crossed-transport/README.md) | One fitted transport map for crossed logistic effects | Written argument; checkers pass | No | Katsevich and Katsevich (arXiv:2602.23151) already give the transports |
| [#38](38-crossed-exact-draws/README.md) | Exact iid draws for crossed binary arrays with linear expected work | Written argument; checkers pass; finite inequalities in Lean | No | General constants give acceptance below $\exp(-4\cdot10^{15})$ |
| [#41](41-dependence-for-rejection/README.md) | How much dependence exact rejection needs after whitening | Written argument; checkers pass; finite inequalities in Lean | No | Narrow proposal class; a hidden label escapes the bound |
| [#43](43-fair-bits-tree-solver/README.md) | Fair-bit limit for posterior reports, and a direct solver on logistic trees | Written argument; checkers pass; finite allocation lemmas in Lean | [numenomics#75](https://github.com/Numenomics/numenomics/issues/75) | The bit count is a curiosity; the tree class is narrow |

## Layout of each folder

- `README.md`: the summary.
- `issue.md`: the text of the papers issue when it was closed.
- `bundle/`: files copied from the research bundle. Paths inside `bundle/` match the original bundle, so most relative links between notes still work. Links to files outside the copied set are broken.

## Running the checkers

The checkers need Python 3 with NumPy and SciPy. Most use only the standard library and exact rational arithmetic. Run them from their own directory:

```bash
cd methods/43-fair-bits-tree-solver/bundle/proofs/revisit-compile
python3 -B check.py
```

Some checkers write their outputs next to themselves, so run them in a scratch copy if you want to keep the saved transcripts (`checks.txt`) unchanged. On 18 December 2026, 40 of the 43 `check.py` scripts ran without error. The other three, for #19, #29 and part of #32, import modules from an older collection (`tensor-cuts`) that no longer exists. Their saved transcripts are kept.

The checkers verify finite instances, identities and arithmetic. They do not verify the asymptotic theorems.

# #17 · Exact draws of graph edge precisions through spanning trees

[papers#17](https://github.com/Numenomics/papers/issues/17) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

Fully observed Gaussian fields on a graph with unknown edge precisions give a posterior proportional to $\tau(x)^k\prod_e\mathrm{Ga}(x_e;\alpha_e,\beta_e)$, where $\tau$ is the grounded Laplacian determinant. Can we draw exactly from it at cost proportional to the output?

## Method

- By the matrix-tree theorem, $\tau^k$ is a sum over ordered $k$-tuples of spanning trees. Given the edge multiplicities, the weights are independent Gamma variables.
- Backward pass: compute tilts $d_\ell$ from tree leverages $h_{\ell e}$.
- Forward pass: before tree $\ell$, continue with probability $\tau(\widehat w)/\tau(w_\ell)\cdot\exp(-\sum_e h_{\ell e}j_e/\alpha_e)$, otherwise restart. Then draw a weighted tree with Wilson's algorithm and add its edges to the counts.
- The linear terms cancel earlier tilts along each path, so the success probability equals $Z_k/\prod_\ell\tau(w_\ell)$. The same recursion gives a deterministic interval for the evidence.

## Main claims and their scope

- On a complete graph with bounded tilted means, shapes bounded below and fixed $k$, the total work is $O(n^3+Sn^2)$ for $S$ draws in unit-cost real arithmetic.
- A later version covers any fixed power $\tau^s$ at $O(n^2)$ expected work, using a tangent envelope and random row comparisons.
- A field interpretation needs $2s$ fully observed fields. Missing observations change the determinant.

## Proof status

Written arguments with one AI review. Exhaustive enumeration of 60,714 ordered paths on three to five vertices matched the identity to $7\times10^{-15}$, and a later audit checked 12,288 paths. The cost bounds are argued, not checked.

## Failure cases and why it was dropped

- In the dense regime where the method is fast, an independent Gamma (product) approximation already has joint TV $O(n^{-1/2})$. Exactness needs an application where that error matters, and none was found.
- On sparse graphs acceptance collapses: about $4\times10^{-11}$ for four trees on a 64-vertex ring of degree four.
- Timings were mixed. On a 1,364-site example it took 1.01 CPU s against 1.39 s for Cholesky, and smaller cases favored Cholesky.
- The model (learning Laplacian precisions from fully observed fields) is a niche. Numenomics has no such model family.

## Files

`bundle/review/17/`: the review, `check.py`, `sampler.py`, `study.py`, `binary.py` and their CSV outputs. The checker ran without error on 18 December 2026.

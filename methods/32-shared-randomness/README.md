# #32 · How much shared randomness a correctable Gaussian approximation needs

[papers#32](https://github.com/Numenomics/papers/issues/32) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

Take $P=N(0,I+(v-1)ww^\top)$ with $w=n^{-1/2}\mathbf 1$ and fixed $v>1$. Pairwise correlations vanish like $1/n$, yet every fixed mixture of independent local proposals has importance ESS tending to zero. How many shared labels does a mixture need for a given ESS or rejection acceptance?

## Method

- Mixture components are products over blocks of size at most $b$, with arbitrary local laws. Put $L=n/b$, Rényi order $a>1$ and $\ell=a/(a-1)$.
- Upper bounds use clipped block statistics, a covering on two logarithmic rays, a discrete center and a broad defensive component.
- Graph extension: components are directed acyclic graphs with at most $b-1$ earlier parents, with nonlinear kernels allowed. The lower bound picks one configuration of the highly reused parents that works for every tail radius.

## Main claims and their scope

- With free label weights, the count for $D_a(P\|Q)\le\epsilon$ is bounded if $v\le\ell$. Otherwise it is $(\log L)/g+O(1)$ with $c=\sqrt{\ell/v}$ and $g=\log((1+c)/(1-c))$.
- For graph mixtures with at most $K$ labels, $1+\inf D_a\asymp1+Le^{-gK}$.
- With uniform labels the count becomes $(\log L-\log\log\log L)/[(1-e^{-\epsilon})g]+O(1)$. An outdegree threshold $d\log\log L/n$ against $\log(v/\ell)$ decides when one fixed graph beats independent blocks.
- At $n=2^{20}$, $b=1$, $v=4$, an 18-component design guarantees ESS above 85.19%, and a 34-component design guarantees acceptance above 99.97%. A 160-bit interval computation checked 24 designs.

## Proof status

Written arguments. The graph converse and the outdegree threshold, including the equality case, each passed a separate AI proof check. The optimal constant above the threshold is open. The reverse water-filling extension to unequal loadings has not been checked.

## Failure cases and why it was dropped

- One shared fair sign, with coordinates shifted by $\pm1/\sqrt n$, already gives about 96.79% population ESS at $v=2$ in every dimension. A single continuous latent normal samples the target exactly. The whole resource question exists only for the restricted finite-label class.
- There is heavy overlap with work on common information (Xu, Liu and Chen; Yu on Rényi common information).
- Removing a broad component of probability below $1.04\times10^{-9}$ makes the weight second moment infinite. Machine-probability tables can silently break the argument.
- The practical lesson, keep shared directions instead of using a product approximation, is already how the Numenomics planner eliminates common Gaussian factors. A useful side result: at the critical spike a 4,096-weight pilot overstated the true ESS (2.894%) by a factor of 16.46.

## Files

- `bundle/experiments/memory/`: the original study and proofs (`proof.md`, `finite.md`, `mixture.md`, `moving.md`).
- `bundle/challenge/memory/` and `bundle/challenge/mixture/`: the two challenges.
- `bundle/proofs/shared/` and `bundle/proofs/outdegree/`: the threshold proofs and checkers.
- `bundle/tracking/`: brief, update and analysis.

Four of the five `check.py` scripts ran without error on 18 December 2026. `experiments/memory/check.py` imports `model` from an older collection (`tensor-cuts/explorations/methods/02`) that no longer exists. In that folder `gaussian.py` and `labels.py` still run. `pilot.csv` (227 KB) and `challenge/mixture/cells.csv` (117 KB) are kept because scripts read them.

## Related

[#41](../41-dependence-for-rejection/README.md) asks the same kind of question for exact rejection on crossed logistic arrays.

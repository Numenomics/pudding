# #41 · How much dependence exact rejection needs after whitening

[papers#41](https://github.com/Numenomics/papers/issues/41) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

A posterior can be close to a product Gaussian in TV while every independent proposal rejects a large fraction of trials. How much dependence must a proposal have for acceptance to approach one? The test case is a complete $g\times g$ binary logistic array with normal effects, weak signals and a specific whitening.

## Method

- Converse: compare optimal acceptance for products over blocks of size $b$, before and after orthogonal rotations, and for one-pass directed graphs with $m$ edges.
- Construction: draw from a product on almost all attempts. Rare components use the square or fourth power of one additive statistic. A few suffix moments give exact conditional draws.

## Main claims and their scope

- At balance, the best product over scalar coordinates has acceptance tending to $1/e$.
- For blocks of size $b\to\infty$, $b=o(g)$, the sharp rejection coefficient is $\sqrt{7/3}/b$ in the original coordinates and $\sqrt{5/3}/b$ after the best orthogonal rotation. One plane rotation attains the second.
- A single directed graph with $m$ edges has $-\log a\ge(1+2m/g)^{-1}-O(1/g)$, so rejection $O(1/g)$ needs $\Omega(g^2)$ edges. For $g\ll m\ll g^2$ the coefficient lies between 1/2 and $\sqrt{5/3}$. That gap is open.
- The construction has rejection $O(1/g)$ at linear expected work from the margins.
- At $g=4096$ with asymmetric margins, the revised proposal accepts above 99.3126%, while every independent-block proposal of size at most 64 accepts below 98.7673%.

The bounds concern an unchanged proposed vector kept by an exact accept step. A hidden mixture label or extra state is outside the class.

## Proof status

Written arguments. The block converse and the twelve finite ceilings were reproduced by an AI review, and the sparse-graph obstruction passed a second check. The rotation theorem has not had its own check. Pointwise identities and the two eigenvalues are proved in Lean in [`Sums.lean`](../../lean/src/Foundations/Posterior/Sums.lean) (namespace `Posterior.RareCorrection`), with tail inequalities in [`Envelope.lean`](../../lean/src/Foundations/Posterior/Envelope.lean). The full comparisons, sampling costs and asymptotic constants are not formalized.

## Failure cases and why it was dropped

- The first asymmetric calculation used the wrong coefficient on the common shift, and its inequality was false. The revised proof uses $2g/(2g+4)$ and passes an exact check.
- The lower bounds cover a narrow proposal class. One continuous latent variable or a hidden label escapes them.
- Acceptance of an unchanged output does not measure runtime. No reliable finite-precision implementation exists.
- The arrays are complete and weak-signal, as in [#38](../38-crossed-exact-draws/README.md).

## Files

- `bundle/proofs/sums/`: the construction, `cost.md` and the block converse `blocks.md`.
- `bundle/proofs/sums-review`, `blocks-review`, `asymmetric-review`, `rotation-review`: reviews and checkers.
- `bundle/proofs/envelope/`: a dependency of `sums/check.py`.
- `bundle/tracking/`: the brief and update.

All six checkers ran without error on 18 December 2026.

## Related

[#32](../32-shared-randomness/README.md) asks the same kind of question for importance sampling with shared labels.

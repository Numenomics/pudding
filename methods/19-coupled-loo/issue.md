# Snapshot of papers#19

Copied from https://github.com/Numenomics/papers/issues/19 on 18 December 2026, before the issue was closed.

## Research candidate — one exact simulation for every leave-one-out posterior with rare exceptions

## Why pursue it

When one observation is dropped, an entire bank of logistic posteriors can share a latent sample after moving that sample a little differently for each deletion. The research question is whether all folds can be sampled exactly in ideal arithmetic, including the rare times that the shared draw would be misleading, in expected linear time for a compressed answer.

## Candidate statements

For fixed-dimensional logistic regression, a quadratic prior and a regular center, whiten to identity Hessian and assume transformed row norms and the residual gradient are $O(n^{-1/2})$. Seek $S$ independent frames each containing a sample for the full posterior and every one-row omission, with correct marginal law for each fit. Folds within a frame are coupled.

- Expected work and storage $O(n+S)$ for the compressed draws and every fold's Monte Carlo coefficient mean. Writing the entire matrix explicitly takes $O(nS)$. A linear-time center requires stronger bounded-design, well-conditioned Gram and bounded-mode hypotheses.
- A translation gives $O(n^{-1})$ probability of any disagreement of latent inputs. An affine correction gives $O(n^{-3/2})$, with a proposed matching worst-case lower bound for deterministic affine maps.
- New extension to check. A cutoff quadratic adjustment could reduce disagreement to $O(n^{-2})$. For every fixed $K\ge4$, a recursive polynomial transport and exact shared correction should give $O(n^{-K/2})$ under the same regularity, with constants depending heavily on order and dimension. Only the scalar coefficients and uncorrected distances of this extension have been tested computationally.

## Construction

Let $s_i,H_i$ be the individual loss gradient and Hessian in whitened coordinates and $T$ the full cubic derivative. Pull the deletion back through $z+s_i+(H_i-T[s_i])z/2$. The full cubic term is needed to cancel the leading change. Factor a common rejection test, using Taylor bounds and Poisson marks for row residuals. Use a second shared exponential or marked residual lists for possible exceptions, retaining each fit's first success. Convex secants of the original losses give global radial envelopes. Exactness assumes correct real comparisons.

For higher order put $h=n^{-1/2}$. At order $h^j$ expand the residual potential including the negative log Jacobian in Gaussian Hermite polynomials, $P=\sum a_\gamma H_\gamma$. Add $h^j v$ to the map with $v=-\sum_{|\gamma|>0} a_\gamma\nabla H_\gamma/|\gamma|$. Then $z^\top v-\mathrm{div}(v)$ cancels the nonconstant terms. Cut off the map beyond a ball of radius proportional to $\log n$. On the ball aim to bound every centered residual by one $H(r)=Ch^K(1+r)^p$. A shared exponential above $2H$ avoids all fold visits after the common acceptance. Otherwise compute every transformed potential. Even $O(n^2)$ work on that branch has bounded expectation for $K\ge4$.

## Tests and adverse results

- Bangladesh wells, intercept and distance, 3,020 rows, 2,048 draws, 16 repetitions. Mean distinct-input frames fell from 335.4 unadjusted to 18.3 shifted and 4.7 affine. RMS deletion-effect errors were 0.004555, 0.000763 and 0.000204 against quadrature. A deterministic influence approximation did better at 0.000071. It produces no deletion draws.
- Synthetic 100,000 by 3. Including setup, median shift run took 95.6 ms, affine 145 ms, common unadjusted rejection 1,146 ms and quadratic importance approximation 130 ms. At ten parameters ordinary importance sampling won for means. High leverage can invalidate the simple envelope. Rare corrections can defeat empirical error estimates.
- Balanced intercept, unit Gaussian prior, one failure omitted. With $h=(1+n/4)^{-1/2}$ the first displacements are $h/2,h^2z/8,h^3(z^2+5)/24,h^4(z^3/192+9z/128)$. At 256 rows numerical TV over a wide truncated interval fell from 0.000158 after affine adjustment to 0.00000862 after the quadratic term. Independently check the cubic obstruction and cutoff argument.

## Nearest work and tests before writing

Compare [perturbative LOO importance sampling](https://arxiv.org/abs/2402.08151), [multi-marginal coupling](https://arxiv.org/abs/2605.12807), [Poisson subsampling](https://arxiv.org/abs/2407.19602) and [Davie's polynomial perturbations](https://webhomes.maths.ed.ac.uk/~adavie/polg.pdf). The case depends on exact simultaneous folds, rare-event complexity and the affine obstruction. Check all cost assumptions, audit the tail branch with interval arithmetic, and compare complete predictive scores against strong PSIS, influence and refit baselines. A deterministic affine coupling achieving $o(n^{-3/2})$ on the balanced example would refute a central lower bound.

## Review of sharing, estimands and a prototype error · 16 December 2026

**Correction to the archived simulator.** In full mode the original routine patched its mean but returned the terminal reference sequence as the second output. Reconstruct the sequence by restoring the earliest accepted proposal for each frame, including an earlier tail win, before any importance calculation. With eight identical intercept rows, one success and precision 0.01, 645 of 8,192 frames needed this repair. The mean changed from −0.2202 to −0.4383, with direct integration giving −0.4483. This deliberately high-leverage fixture is outside the favorable regime. Treat the unpatched second output as unreliable.

The proposed extension uses a degree-$m$ polynomial displacement with a tail cutoff. At every fixed $m\ge1$ the chance that the full fit or any deletion must use a different input is $O(n^{-(m+2)/2})$ per frame, with a matching obstruction in a scalar class. Two Taylor tests replace simulation of candidate lists in the construction. The general higher-order simulator remains a mathematical specification.

The practical case is for reusable unweighted deleted draws with correct marginal laws. On Wells the RMS deletion-effect errors were $1.89\cdot10^{-4}$ for affine sampling, $2.40\cdot10^{-6}$ for a fourth-order unbiased control based on the full fit and $3.12\cdot10^{-12}$ for nine-node-per-axis quadrature. Even optimal coupling can lose in variance order for unweighted threshold differences. Compare against direct integration and targeted estimators before making a speed claim. See also #25 for assisted deletion scores.

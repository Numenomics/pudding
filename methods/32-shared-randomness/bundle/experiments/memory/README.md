# The price of removing one shared Gaussian draw

[Tracking issue #32](https://github.com/Numenomics/papers/issues/32) · [Growing mixtures](mixture.md) · [Finite construction](finite.md) · [Graph optimizer and pilot proof](proof.md) · [Moving averages](moving.md) · [Independent reviews of sparse proposals](../../challenge/memory/README.md) and [growing mixtures](../../challenge/mixture/README.md)

**Pursue the mixture result as a probability or information theory paper.** A common latent variable can cost almost nothing to sample, while representing its effect by discrete labels has a sharp price. If a model compiler already knows about this shared factor, I would retain it throughout inference. If a deployment constraint requires discrete labels, it matters whether those labels can have unequal probabilities.

## What we learned by trying to break the first result

Take a target $P=N(0,I+(v-1)ww^\top)$ with $w=\mathbf1/\sqrt n$. The correlation of any two coordinates vanishes like $1/n$ even when the shared direction has variance $v>2$. Require a proposal $Q$ useful for importance correction, measured by population ESS fraction $e^{-D_2(P\Vert Q)}$, or for exact rejection, measured by $e^{-D_\infty(P\Vert Q)}$. Both concern the **forward** weight. A good approximation under another metric can fail these tests.

1. With one fixed sparse directed graph, even arbitrary nonlinear conditionals have a Gaussian optimum for forward Rényi orders $a>1$. The [tilted conditional proof](proof.md) gives a convex solver and lower certificates. At $v=2$ and at most $b=o(n)$ previous parents per coordinate, the best population ESS fraction is asymptotic to $2e^{-1/4}((b+1/2)/n)^{1/4}$. It vanishes. Increasing $v$ above two makes the optimal ESS exponentially small in $n/(b+1)$.
2. **One shared sign changes the answer.** The [first challenge](../../challenge/memory/README.md) proposed means $\pm w$ and unit independent noise at $v=2$. This gives $\sqrt{8/(\pi e)}=96.7883\%$ population ESS at every dimension. The proposed converse in that study gives asymptotic optimality among two mixtures of products with sublinear blocks. The construction has infinite fourth moment and no rejection guarantee. At $v>2$ every fixed count of such mixture components has vanishing ESS.
3. **Let the label count grow.** The [new argument](mixture.md) uses clipped sums and empirical second moments to show why the intermediate tails need one location after another. At fixed $v>2$ and fixed ESS goal in $(0,1)$, the required number of freely weighted products over blocks of size at most $b$ is asymptotic to
$$
\frac{\log(n/b)}{\log((1+\sqrt{2/v})/(1-\sqrt{2/v}))}.
$$
For rejection replace $2$ with $1$. For unrestricted simulation, $X=Z+w\sqrt{v-1}\,G$ with iid standard Gaussian components of $Z$ and independent scalar $G$ is exact.
4. **How labels are generated matters.** The [second challenge](../../challenge/mixture/README.md) gives a bounded additive remainder and proposes the same leading count for arbitrary component-dependent directed graphs with at most $b-1$ parents. The difference of one in the convention allows a whole block to be generated sequentially. With *uniform* labels the claimed block count for a fixed 90% acceptance target has ten times the leading constant. Permitting an observed coordinate as a reusable parent recovers the free-weight leading constant. The graph converse and second-order term deserve independent proof review.

## A finite example that makes the distinction visible

At $v=4$ and $n=1,048,576$ one explicit design with 18 components guarantees population ESS above 85.19%. Another with 34 components guarantees rejection acceptance above 99.97%. The latter needs a broad component whose probability is about one in a billion. Drop it and the second moment diverges. [The construction and independent sign checks](finite.md) use interval bounds on a real-arithmetic sampler. Some weights are too small to store naively in binary64. These are sufficient counts, with no claim of finite optimality. The comparison controls a correction law and says nothing about a particular runtime.

This is why I prefer the mixture paper to a narrow solver paper. A general theorem on restricted conditionals has a clean counterexample once one label is allowed, and a second theorem quantifies how many labels are enough. The hardest additional check is the [common choice of hubs in the directed-graph argument](../../challenge/mixture/README.md#4-one-hub-configuration-must-work-at-all-radii). Independent experiments cannot replace that proof.

## What the smaller tests show

* **Sparse optimization.** I fitted 240 finite objectives across different spectra and parent patterns. The largest absolute difference between the computed primal and variational lower certificate was below $2.5\times10^{-13}$. At $n=48,v=3$ with three recent parents, optimizing every row's variance with the KL slopes fixed gave ESS .1491. Refitting slopes and variances gave .3892. Dense Newton computations make this an optimization reference. [Saved fits](comparison.csv) · [Order-infinity brackets](infinite.csv) · [Transition data](transition.csv).
* **Importance diagnostics.** At $n=2^{22},v=2$ even the optimal single product has true ESS 2.894%. With 4,096 weights the median empirical value was 16.46 times too large. With 262,144 it was still 14.17 times too large. The calculation simulates the exact law of a common normal square and an orthogonal chi-square statistic, with 128 and 32 independent repetitions respectively. The [pilot limit](proof.md#why-a-very-long-pilot-can-still-report-too-much-ess) predicts consistency only at $\log M/\sqrt{n/(b+1/2)}\to\infty$ in the stated near-optimal regime. [All 2,080 pilots](pilot.csv).
* **Moving average.** At $n=131,072$ and MA coefficient $1/2$, the shortest observed history allowing half ESS is 8. Half rejection acceptance needs 17. These integer thresholds follow from rational inequalities. A single latent white-noise state suffices for exact sampling. [Proof](moving.md) · [Finite calculations](moving.csv).
* **Existing posterior.** On the [radon designs](../../../tensor-cuts/explorations/methods/02/README.md#the-targets) I fixed the noise, intercept and slope SDs at $(.72,.324,.255)$ and $(.902,.517,.377)$. After integrating out the two population means and whitening each local pair, the conditional covariance is $I+UU^\top$. Every product across counties, with arbitrary densities within county, has ESS at most $1.06\times10^{-13}$ in Minnesota and .00132 in the full file by a numerical variational lower certificate. Even optimally grouping four counties caps these fractions at .000374 and .0866. Keeping the largest shared direction gives .50038 and .95135. Both shared directions give exact conditional draws. These ceilings are floating evaluations at representative fixed scales. The [separate joint study](../funnel/README.md) shows that the one-direction rule in fact has infinite **unconditional** weight variance when applied at all scales. [Data](radon.csv) · [Summary](radon.txt).

The last test uses a Gaussian trial law $N(0,I+a vv^\top)$ aligned with the largest unit spike $v$ in the dual formula. Its conditional variance determinants for independent blocks are $1+a\sum_{j\in B}v_j^2$. The smallest sum of their logarithms over groupings is attained by placing the largest county contributions together, by concavity and majorization. [The implementation](radon.py) optimizes the nonnegative scalar $a$ and compares small-rank formulas with full dense tests in [the checker](check.py).

## Prior work and reproduction

[Barthe and Wolff](https://arxiv.org/abs/1805.02455) already cover Gaussian minimizers for the product case. See also [Lapidoth and Pfister](https://arxiv.org/abs/1607.02330) on Rényi dependence, [Schäfer, Katzfuss and Owhadi](https://arxiv.org/abs/2004.14455) on sparse inverse Cholesky approximation and [Chatterjee and Diaconis](https://arxiv.org/abs/1511.01437) on importance-sampling sample size. [Xu, Liu and Chen](https://arxiv.org/abs/1301.2237) study common information in the same covariance model. [Yu](https://arxiv.org/abs/2407.06132) studies the relevant divergence direction for simulation, and [Ma, Wu and Yang](https://arxiv.org/abs/2404.08913) analyze finite Gaussian location mixtures. The prospective contribution concerns the fixed finite number of labels for one growing vector with weak pairwise dependence, arbitrary partitions and forward correction cost. A search cannot establish priority.

Run from this directory. The ordinary experiments require NumPy and SciPy, plus the neighboring model inputs for radon. The final command performs the high-precision label check.

~~~bash
python3 -B -W error check.py
python3 -B -W error study.py > results.txt
python3 -B -W error radon.py > radon.txt
python3 -B labels.py
uv run --no-project --with python-flint==0.9.0 python -B labels.py --arb
~~~

[Recorded output](results.txt) · [Independent regression, derivative and lower-bound tests](checks.txt). A decisive refutation would be a sequence of admissible mixtures with bounded forward divergence and a fixed fractional deficit in the predicted leading count. Claims about the two-direction real example depend on the exact model and grouping, and do not transfer to a general black-box density.

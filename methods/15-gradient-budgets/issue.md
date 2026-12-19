# Snapshot of papers#15

Copied from https://github.com/Numenomics/papers/issues/15 on 18 December 2026, before the issue was closed.

## Research candidate — sharp gradient budgets for a joint draw from many small posterior blocks

## Candidate contribution

In a hierarchical model, fixing a shared parameter can leave thousands of small independent posteriors. A single full-vector gradient call probes every block at a separately chosen point. What is the smallest hard call cap that buys one joint draw, with controlled total variation?

For $D$ known independent blocks of fixed dimension $b$, assume $V=\sum_i V_i$, $V_i(0)=0,\nabla V_i(0)=0$ and $I\preceq\nabla^2V_i\preceq2I$. The proposed threshold at any fixed error strictly between zero and one is
$$
Q(D,b)=\left(\frac{1}{2\alpha}+o(1)\right)\frac{\log D}{\log\log D}.
$$
For gradients or gradients plus one total potential, $\alpha=\min(1,2/b)$. With every factor value returned, $\alpha=2/b$. In particular, exposing factor values halves the scalar leading constant from 1/2 to 1/4. The proposed lower bound covers adaptive randomized algorithms with dependent outputs. The upper algorithm uses one nonadaptive batch. Only queries count, each of dimension $Db$. These are approximate draws and the asymptotic constants can be impractical.

A related stand-alone claim for a positive-radius $C^s$ log-density ball on $[0,1]^b$ is $\log e_n=-(s/b+o(1))n\log n$ for minimax one-draw TV error from $n$ value queries. Check this part independently even if the scalar oracle separation fails.

## Argument to audit

- Hide $m=n+1$ signs on disjoint smooth bumps. A query reveals at most one sign per block. A bounded test supported elsewhere has a constant numerator and denominator $z+\sum u_j\sigma_j$. Its correlation with parity has magnitude at least $A m!\prod u_j/z^{m+1}$ from the reciprocal Laplace integral and $\sinh(tu)\ge tu$. Bumps with $u_j\gtrsim m^{-1-2/b}$ give the factor-value exponent.
- In one dimension use equal-height smooth steps of size $m^{-2}$ with disjoint transitions. The gradient misses every plateau. Vary an additional bump away from the test and steps to vary the baseline normalizer $z$. In the order-$m$ coefficient in the common step amplitude, multiply by $z^{m+1}$ and bound the constant term of the resulting polynomial. It comes only from the product of $m$ linear terms. Interpolation and a complex-disk Taylor remainder move this to some real amplitude. Audit this cancellation argument especially carefully.
- Given the tape and exposed signs, every unread parity is fair. Amplify a correlation $\delta$ using a sum of $D$ bounded parity tests and a tail bound of order $\exp(-cD\delta^2)$. After exposing partially traversed steps, scalar replies reveal only integer multiples of one height. Union-bound over $(2Dm+1)^n$ guessed transcripts. Conditioning directly on the scalar replies would be invalid.
- For the upper bound, build dyadic tables of gradient integrals with $o(n)$ pilot evaluations. Split each long edge into many segments shared by the descendants. Select one segment proportional to its deterministic error bound and query a random point on it for an unbiased remaining potential, bounded by $n^{-\alpha+o(1)}(1+\|x\|^2)$. Use Poisson thinning and a bounded-density fallback at the hard cap. Conditional on the untruncated success location, control the generating function of all charges to obtain an $L^2$ density error $\exp[-(\alpha+o(1))n\log n]$. Tensorize chi-squared errors. A union bound over cap failures loses a factor of two.

## Closest work and tests

[Holzmüller and Bach](https://www.jmlr.org/papers/v26/24-1494.html) give interpolation plus rejection and discuss unresolved rates in the fixed smoothness-ball regime. [Chen et al.](https://arxiv.org/abs/2602.01338) supply first-order rejection tools. Compare with [Ou and Wang](https://arxiv.org/abs/2609.12590) and the [general query lower bounds](https://arxiv.org/abs/2611.05813). Known blocks are essential.

The numerical check found roughly fourteenfold smaller joint Hellinger error at eight calls on 128 heterogeneous factors with a four-point pilot. The pilot lost at four calls. Repeated conditionals on LSAT favored pooling. These are motivation, not evidence for the asymptotic constants.

- Independently verify the scalar coefficient bound, leakage argument and cap conditioning. Look for an algorithm encoding additional queries through the scalar reply.
- A uniform 0.1-TV algorithm with constant 0.49 for gradients plus the single total value on the stated scalar class refutes the separation.
- Compare practical variants at equal wall cost, including pilot construction and processing all coordinates. Keep the claim conditional on a supplied block partition. Unknown rotations and a sharply concentrated coupling lie outside the theorem.

## Research follow-up · 16 December 2026

The deadline lower bounds survived an adaptive parity attack in the internal review. An exact finite test gave adaptive success 11/12 against 7/8 for a fixed choice, so a nonadaptive parity argument alone would be insufficient.

A proposed extension separates a fixed accuracy deadline from the expected cost of an exact joint draw. At $D$ known scalar blocks, divide the number of simultaneous queries by $\log D/\log\log D$. The fixed nontrivial TV deadline coefficients are 1/2 with gradients, 1/2 with gradients plus the exact total and 1/4 with gradients plus separate values. For exact sampling in expected cost the draft gives 1, 1 and 1/2. With fixed nonzero tolerated error $\epsilon$, the expected coefficients instead equal the deadline coefficients times $1-\epsilon$. These query counts use exact reals, bounded Hessians, known centers and the original fixed partition. They are not elapsed-time improvements. The adaptive conditioning and continuous perturbation in the expected-cost lower bound most need independent review. See **review/15** in the December 16 research bundle.

## Independent theorem check · 16 December 2026

The exact expected-cost bound survived a second proof using likelihood densities that still applies when revealing coordinates destroys the rank of earlier measurements. In the scalar case, after division by $\log D/\log\log D$, the leading cost of an exact joint sample is 1 with any one total value plus gradients and 1/2 with separate values. Fixed-error deadlines and expected running costs are distinct. All claims use known scalar blocks, the specified Hessian bounds and exact real arithmetic.

A stronger proposed extension permits $D^{o(1)}$ adaptive, arbitrarily precise real linear combinations of the values per call without changing the first constant. Its small-ball comparison needs a separate audit. See **proofs/expected**, particularly §§4–5. A sampler with the specified scalar total-value oracle and uniform exact expected cost below $(0.99+o(1))\log D/\log\log D$ would refute the original endpoint.

## Accuracy and stopping-time tradeoff · 16 December 2026

The expected-cost review also covers the interval between a fixed error and exact sampling. For $D$ known blocks of fixed dimension $b$ with $V_i(0)=0,\ \nabla V_i(0)=0,\ I\preceq\nabla^2 V_i\preceq2I$, put $\alpha=\min(1,2/b)$ for gradients with or without one total and $\alpha=2/b$ with separate factor values. In units of $\log D/\log\log D$ the proposed expected coefficient at TV $\exp(-D^\beta)$ is $(1+\beta)/(2\alpha)$ for $0<\beta\le1$. Exactness costs $1/\alpha$. A fixed nonzero error $\epsilon$ has expected coefficient $(1-\epsilon)/(2\alpha)$ but deadline coefficient $1/(2\alpha)$. No finite deadline gives uniform exactness even for one block.

The lower argument controls early completion on some inputs even for dependent algorithms. Error is measured after averaging over the random tape, with expected work taken in the worst input. The small-ball argument for several adaptive linear measurements remains the part to check most carefully. A different question, many outputs from one scalar posterior, is tracked in #20.

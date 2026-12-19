# Snapshot of papers#17

Copied from https://github.com/Numenomics/papers/issues/17 on 18 December 2026, before the issue was closed.

## Research candidate — independent posterior draws and evidence bounds from weighted spanning trees

## Why this could be a methods paper

For a fixed even number of fully observed Gaussian fields on a dense graph, the candidate result is independent draws of every unknown edge weight at expected cost proportional to the output size after one cubic setup. A backward calculation of tree inclusion probabilities cancels the effect of early choices on future normalizers. This also supplies a deterministic interval for the evidence. A related two-tree calculation can integrate certain posteriors without sampling at all.

This is a research lead. Check the algebra, cost model and prior art independently before claiming a theorem or speed advantage.

## Model and proposed algorithm

Ground a connected graph on $n$ vertices. With reduced incidence vectors $b_e$, let $Q(x)=\sum x_e b_e b_e^\top$ and $\tau(x)=\det Q(x)$. Independent Gamma priors and $2k$ conditionally independent centered Gaussian fields with precision $Q(x)$ leave a posterior proportional to $\tau(x)^k\prod_e\mathrm{Ga}(x_e;\alpha_e,\beta_e)$, with the squared field differences absorbed in the rates.

1. By the matrix-tree theorem the power is a sum over ordered $k$-tuples of trees. Conditional on the edge multiplicities $j_e$, the weights are independent Gamma variables with shape $\alpha_e+j_e$.
2. Starting at $d_k=0$, work backwards. Set $w_{\ell e}=(\alpha_e/\beta_e)e^{d_{\ell e}}$, compute leverages $h_{\ell e}=w_{\ell e}b_e^\top Q(w_\ell)^{-1}b_e$ and set $d_{\ell-1,e}=d_{\ell e}+h_{\ell e}/\alpha_e$.
3. Proceed forwards from zero counts. Before tree $\ell$, put $\widehat w_e=w_{\ell e}(1+j_e/\alpha_e)$. Continue with probability
$$
\frac{\tau(\widehat w)}{\tau(w_\ell)}
\exp\left(-\sum_e h_{\ell e} j_e/\alpha_e\right).
$$
Restart on failure. Otherwise draw a weighted tree using $\widehat w$ and add its edges to the counts. After all $k$ trees draw the conditional Gammas.

The log acceptance at one step is $\log\det(I+B)-\mathrm{tr}B$ for a positive semidefinite whitened increment $B$. The linear terms cancel the earlier log tilts pathwise. Hence the success probability is $Z_k/\prod_\ell\tau(w_\ell)$ where $Z_k=E_{\alpha,\beta}\tau(X)^k$.

## Proposed guarantees

For a simple complete graph with uniformly positive bounded tilted means, shapes bounded below, fixed $k$ and unit-cost real arithmetic, each leverage is $O(1/n)$. Conditional on prior trees the inclusion probability is at most $h_e(1+j_e/\alpha_e)$. The two-edge inclusion determinant gives negative correlation. Thus $E j_e^2=O(1/n)$ and $E j_e j_f=O(1/n^2)$ for distinct edges under the unrejected path proposal.

For an explicit log evidence gap, start $m=s=0$, then at each step add $\tfrac12\sum_e[h_e(1-h_e)m_e^2+h_e^2s_e]/\alpha_e^2$ to the gap. Simultaneously update $m'_e=(1+h_e/\alpha_e)m_e+h_e$ and $s'_e=(1+2h_e/\alpha_e)s_e+(2h_e+h_e/\alpha_e)m_e+h_e$. The gap bounds minus log acceptance by the second moment calculation and Jensen. It is $O(1/n)$ in the dense regime.

Avoid refactoring on every trial. Put $z_e=w_{\ell e}j_e/\alpha_e$ and $a_i=\sum_{e\ni i}z_e$. The log continuation probability is at least $-(\sum_i a_i^2+2\sum_e z_e^2)/(2n^2\min_e(w_{\ell e})^2)$. Accept immediately below this threshold, otherwise evaluate the full comparison using the same uniform. The numerator has expectation $O(n)$, so cubic fallback costs $O(n^2)$ in expectation. With weighted Wilson walks, proposed total work is $O(n^3+Sn^2)$ for $S$ independent draws.

## Evidence and falsifiers

- Exhaustive enumeration of 60,714 ordered paths on three to five vertices gave maximum log identity discrepancy $7.11\times10^{-15}$. A 12,000-draw irregular control had acceptance 0.4063 versus exact 0.4074. Three triangle quadrature controls also support splitting off a fractional power by a separate log-determinant tangent for odd field counts. The fast complexity claim excludes that case.
- Simulated 128-vertex network, 8,128 unknowns, eight fields, Gamma shape 1. Median single-thread CPU for 48 draws including setup across three seeds was 0.186 s versus 1.946 s for a single optimized log-determinant tangent. At 64 vertices and shape 2 the gap nearly disappeared. Ordinary floating point, no interval rounding.
- Four trees on a degree-four ring with 64 vertices gave estimated acceptance around $4\times10^{-11}$. On an actual tree the posterior factorizes, so remove bridges analytically. Test heterogeneous sparse networks and compare strong alternative samplers with real field data.
- Extend the mass proof via Cauchy–Binet to general rank-one precision components and projection determinantal processes. Audit constants as the number of fields grows. A family satisfying the dense assumptions with acceptance bounded away from one would kill the main scaling result.

Relevant precedents include [transfer impedances](https://arxiv.org/abs/math/0404048), [weighted Wilson walks](https://rdlyons.pages.iu.edu/prbtree/book.pdf#page=115), [tree overlap laws](https://arxiv.org/abs/2501.18570), [product DPP complexity](https://arxiv.org/abs/2111.14148), [determinant-preserving graph algorithms](https://arxiv.org/abs/1705.00985) and [Laplacian precision estimation](https://proceedings.mlr.press/v151/pavez22a.html). Check especially any prior sequential proposal with this backward tilt, rejection guarantee and deterministic evidence bound.

## Review of determinant powers, cost and competing approximations · 16 December 2026

**The sharper paper concerns arbitrary fixed positive powers.** For a complete graph on $n$ vertices let $\tau$ be the grounded Laplacian determinant and tilt independent Gamma conductances by $\tau^s$. After one common rescaling the edge means must lie in a fixed positive bounded interval, shapes must have a positive lower bound and $s>0$ must be fixed. The proposed independent rejection sampler costs $O(n^2)$ expected real operations including setup. It uses a tangent envelope for the degree contribution and random row comparisons for the matrix-function remainder. A field interpretation requires $2s$ fully observed fields to be integral. Missing observations generally change the determinant.

The main challenge to relevance is a product approximation with joint TV $O(n^{-1/2})$ in that same regime. Exactness needs an application where that discrepancy matters. In the two-type four-field recurrence, expand around the edge means. Only matched forest subsets survive the square. Distributing the constant over contracted components gives nonnegative component weights and avoids the cancellation in the first version.

The audit checked 12,288 small ordered paths. A 1,364-site elevation calculation took 1.01 CPU seconds for twelve draws versus 1.39 for Cholesky, with smaller cases favoring Cholesky. Treat timings as separate evidence. A row comparison disagreeing with diagonalization outside numerical tolerance, or an invalid leverage upper bound, would defeat exactness. Retain the specialist theory case pending independent review.

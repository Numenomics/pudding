# [Research candidate — how much shared randomness does a correctable Gaussian approximation need?](https://github.com/Numenomics/papers/issues/32)

## Research follow-up · 16 December 2026

**The graph converse passed a separate proof review.** Specifying versions of the conditional kernels and choosing a common high-degree-coordinate reference measure across all tail radii resolves the pointwise conditioning concern. The lower argument extends from a per-row indegree cap $b-1$ to at most $n(b-1)$ edges in each fixed graph. The original upper constructions already respect the per-row constraint.

**New proposed transition for uniformly weighted mixtures.** Write $L=n/b\to\infty$ with $b\ge2$, $\ell=a/(a-1)$ for Rényi order $a>1$ and $\ell=1$ for rejection. Assume fixed $v>\ell$ and a fixed positive divergence tolerance. Limit each output coordinate to at most $d\ge b-1$ children per label. If $\limsup d\log\log L/n\le\log(v/\ell)$, graph mixtures need the same leading count as the best independent blocks with uniform labels. If the liminf is strictly above that number, a common fixed graph can use strictly fewer labels to first order. This threshold concerns outdegree, even though each row can have only one parent.

For exact rejection targeting 90% acceptance with $v=2$, $b=2$ and $d\log\log L/n\to\log4$, the proposed forest of stars needs at most $g/(g+3\log3)<7/20$ of the optimal leading label count for uniform independent blocks, where $g=\log(3+2\sqrt2)$. This is an asymptotic representation result. One unrestricted Gaussian latent variable would sample the model exactly. The new transition and equality case need a further proof check. Determining the optimal constant above the transition is open.

See **proofs/shared** and **challenge/mixture** in the research bundle for the reconstruction, construction and exact algebraic check.

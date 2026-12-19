# [Research candidate — a sharp fair-bit limit for posterior reports and a direct solver on trees](https://github.com/Numenomics/papers/issues/43)

## Independent theorem check · 16 December 2026

**The twelve-bit gap has a proposed constructive closure.** The new sequential decoder fits the same **2,821,772,544-bit** hard cap as the unrestricted lower bound. On a Gaussian grid the lower certificate with one bit fewer exceeds $1.00040653\times10^{-6}$ joint TV. The independently checked upper certificate for the forest is below $9.998725\times10^{-7}$. This concerns the full, equally rounded batch in the original problem.

The construction uses conditional normal quantile intervals. Each retained fine leaf gets its target probability plus a reserve of one address before the finite tape is used. Gaussian and uniform-ball slices pay for this reserve without enumerating the leaves. An independent mathematical review checked allocation under the scalar probability guarantees. A separate arithmetic review checked those guarantees, including a variant reducing the working precision from 1,536 to 512 fractional bits. The earlier finite duality and clipping comparisons have a partial Lean development. The analytic and implementation proofs remain written arguments with integer checks.

The accompanying deterministic calculation now obtains all continuous one-coordinate marginals by two passes and exact polynomial integration. The proposed marginal TV bound is below $2^{-87}$. It also computes log evidence. CDF error on each coordinate alone could never imply the joint output guarantee.

Independent reviews of the cap and sequential allocation also propose asymptotic extensions at coarser grids. Check those extensions and priority before submission. The bit bound can coexist with very large computational costs, especially at high-degree vertices. No maximum-size forest run or wall-time advantage is claimed.

The December bundle contains proofs/cap-review, proofs/tree-review, proofs/marginal-review, proofs/radial, proofs/reserve-review and proofs/radial-review, together with the original proofs/tree and integer code.

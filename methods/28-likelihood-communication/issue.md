# Snapshot of papers#28

Copied from https://github.com/Numenomics/papers/issues/28 on 18 December 2026, before the issue was closed.

## Research candidate — sharp communication cost of a likelihood reusable under any prior

## Why pursue it

After eliminating Gaussian latent effects, how many bits must a sender retain so a receiver can choose the prior later and recover the resulting posterior to TV tolerance $\epsilon$? The candidate result gives a sharp leading constant and an extension to correlated random effects whose covariance components need not commute. It is an information result. Priority and both proofs need independent review.

## Proposed experiment and result

In a public whitened basis take
$$
z\mid(t,\theta,C)\sim N(\sqrt E\,W\theta,\ I+t\operatorname{diag}(1/a_i)+WCW^\top).
$$
Allow $\|z\|^2\le E$, $1\le a_i\le e^L$, $t\ge0$, $W^\top W\preceq I_r$, $\|\theta\|\le1$, $0\preceq C\preceq I$. The design and energy bound are public. The decoder sees only a bit string before being supplied an arbitrary proper prior on these parameters. Take the worst case over finite public designs, deterministic one-way communication and uniform TV over responses and priors.

Let $p=\log(E/(L\epsilon))$. As $L,p\to\infty$ at unrelated speeds, $0<\epsilon\le1/8$ and $\log(1+r)=o(p)$, the proposed optimum is
$$
(1+o(1))\frac{(r+1)Lp^2}{2\pi^2\log2}\text{ bits}.
$$
The same lower bound holds with the mean fixed at zero. Unbounded means can make even one-dimensional uniform communication impossible, since any two distinct responses yield unbounded log-likelihood-ratio oscillation over the means.

## Scalar case

With $r=0$ the private energy curve is $F(t)=\sum q_i a_i/(a_i+t)$, $q_i=z_i^2$. The exact worst posterior TV between curves is $\tanh(\operatorname{osc}(F-G)/8)$ by two-point priors and [Hilbert distance](https://arxiv.org/abs/2309.02413). On a geometric grid with $k=\lfloor Lp/\pi^2\rfloor$ points the value vector is $Kq$, $K_{ji}=a_i/(a_i+a_j)$. Use [the Cauchy determinant](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Determinant/Cauchy.lean#L245-L255) and integrate $-\log\tanh(x/2)$ to obtain $\log\det K\ge-k\log2-\pi^2k(k-1)/(2L)$. Covering the image of the response-energy cube by message boxes gives the lower constant.

For the upper bound split into log-scale blocks of width $w\sim\min(\sqrt L,\sqrt p)$. Round cumulative energies so the block-mass errors telescope against the monotone kernel. Subtracting each block's left endpoint makes residuals decay outside that block. Use [Zolotarev sweeps](https://arxiv.org/abs/1909.06911) of $m=\lceil w\sqrt p\rceil$ rational eliminations. Each sweep contracts both the coefficient range and decoder sensitivity by $\exp(-d/2)$ with $d=\pi^2m/(w+\log16)-\log4$. Allocate precision by the product of those two contractions. Summing the decreasing bit lengths gives the necessary factor of one half. Jensen over block energies pays for headers without a $\log L$ precision penalty when $L$ is very large.

## Noncommuting extension

Write $b=z/\sqrt E$, $H=\operatorname{diag}(a_i/(a_i+t))$, $f=b^\top Hb$, $v=W^\top Hb$, $G=W^\top HW$. Transmit $r+1$ scalar curves for the squared coordinates of $z$ and of $z-\sqrt E\,W e_j$. They determine $Ef,Ev$ by polarization. The response energy divided by $E$ is
$$
f-2\theta^\top v+\theta^\top G\theta-(v-G\theta)^\top C(I+GC)^{-1}(v-G\theta).
$$
If the curve errors are each at most $\eta$, the energy error is bounded by $(1+6\sqrt r)\eta+r\eta^2/E$. Choose $\eta$ to make this at most $4\operatorname{atanh}\epsilon$.

For the lower bound repeat each geometric eigenvalue on $r+1$ rows. At the top add $r$ anchor rows. Put $1/\sqrt{2k}$ in design column $j$ on its own row in each block and $1/\sqrt2$ at its anchor. Use independent block energies $q_i\in[1/(4k),1/(2k)]$ and cross coordinates $u_{ij}\in[0,1/(8rk)]$. Put $b_{ij}=\sqrt{2k}u_{ij}$, make the extra row absorb unused energy and set each anchor response to $1/(2\sqrt r)$. Then $f=Kq$ and $v_j=Ku_j$ up to fixed contributions, with $v_j\ge1/\sqrt{32r}$ on all tests. Querying the posterior with two-point priors at $C=0$ and $C=e_je_j^\top$ controls $f$ and $v_j^2/(1+G_{jj})$. Positivity thus controls $v_j$. The image volume carries $(\det K)^{r+1}$, giving the matching multiplier even for covariance-only decoding.

## What was checked

At $10^{-4}$, a rank-three Boston GP numerical example used 2,469 bits including headers, versus 4,554 bits for the exact response values in tenths. The maximum over priors supported on 1,001 test triples gave TV about $1.01\cdot10^{-5}$. On a rank-two Eight Schools variant the message used 377 bits, losing to a simple exact 48-bit transmission. Across 120 synthetic box tests all independent coordinates were recovered via covariance settings alone. The fixed public setup is excluded and can be expensive. The finite code uses ordinary doubles. A changed design invalidates the reuse guarantee. No privacy or time savings are claimed.

Check [entropy of Laplace transforms](https://pmc.ncbi.nlm.nih.gov/articles/PMC3093923/), [Bayesian coresets](https://arxiv.org/abs/2405.11780), approximate sufficient statistics and the metric entropy of positive Stieltjes transforms. The implementation borrows the ideas of [output-driven precision](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Num/App/Basic.lean#L87-L98) and a [bounded-memory experiment](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/140.md#L12-L24). Challenge the upper constant for $\log L\gg p$, and the square-recovery step when rank grows. Compare actual total communication against existing compressed data formats and investigate deterministic, independently checkable decoding.

## Research follow-up · 16 December 2026

**Correction to rounding.** The ascending-prefix argument can incur almost one rounding step, not the claimed half-step. For masses 0.49 and 0.02 in step units, rates 1 and 10,000 and evaluation point 100, the discrepancy is 0.9654455 steps. Rounding suffixes restores the half-step at the same bit cost. The original theoretical allocation still works with a one-step charge. For the archived default-width implementation the sharper sum of both tails at the worst block boundary also absorbs the slack.

The entropy constant survives this repair. The follow-up treats arbitrary rank, finite support and shrinking log ranges. A vector code took 1,394 versus 2,469 bits on Boston at $10^{-4}$ TV tolerance. This depends on the specified public design. Priority against classical entropy results and rigorous rounding of the floating decoder remain open. See **review/28**.

## Extension to finite spectral support · 16 December 2026

Count distinct public scales rather than observations. Let $N$ be the cap on distinct scales, $L$ the log range, $T=\max(1,\min(N,L))$ and $p=\log(E/(\epsilon T))$. In the reviewed experiment with rank $r$ the proposed leading packet length in nats is $(r+1)\sum_{j=0}^{N-1}(p-j\lambda(L))_+$ as $p\to\infty$. Here $R=(e^{L/2}+\sqrt{e^L-1})^2$ and $\lambda(L)=2\pi K(1/R)/K(\sqrt{1-1/R^2})$ with the complete elliptic integral in modulus convention. At $L=0$ use just $(r+1)p$.

This is a worst case over admissible **public** designs with agreed codebooks. A specific fixed design can need substantially fewer bits. With unlimited support and growing log range the leading bit count becomes $(r+1)Lp^2/(2\pi^2\log 2)$. Check classical metric-entropy priority and directed decoding independently. The suffix rounding correction above is needed when reconstructing the finite budget.

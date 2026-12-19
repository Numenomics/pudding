# Snapshot of papers#26

Copied from https://github.com/Numenomics/papers/issues/26 on 18 December 2026, before the issue was closed.

## Research candidate — exact Gaussian TV budgets, two-noise sampling and conditioning on rare projections

## Why this may warrant a theory paper

Three connected candidate results concern full-law sampling from a centered Gaussian through precision-vector products. A spectral comparison lemma gives a closed formula for the worst TV at a fixed degree. A separate argument gives a leading constant against adaptive algorithms. The same comparison controls non-Gaussian posteriors supported on rare measured regions. These arguments and their novelty need independent review.

## 1. Sharp comparison and fixed-filter minimax risk

Let $F_D$ be the chi-square CDF with $D$ degrees of freedom. For two equal-mean Gaussians satisfying $e^{-t}\Sigma_1\preceq\Sigma_2\preceq e^t\Sigma_1$, propose the exact worst TV
$$
W_D(t)=F_D(Dt/(1-e^{-t}))-F_D(Dt/(e^t-1)).
$$
The extremizer scales *every* coordinate in the same direction. Whitening and adding independent normal noise reduce the problem to relative variances $e^{\pm 2h}$, $h=t/2$. The remaining sign comparison is the subtle step.

Put $a=\tanh h$ and let $k$ be the absolute sum of signs. Integrating the smaller density under the normalized geometric mean and Fourier transforming the absolute exponential gives the overlap as $(\cosh h)^{-D/2}$ times
$$
\frac2\pi\int_0^\infty \cos(k[hu-\arctan(au)]/2)\frac{(1+a^2u^2)^{-D/4}}{1+u^2}\,du.
$$
Write $v=au$, $c=h/a>1$, $y=cv-\arctan v$, $U=v^2$, $x=y^2$. Then $U'(x)=1/(F(U)G(U))$ with $F=c-\int_0^1(1+s^2U)^{-1}ds$, $G=c-1/(1+U)$. Both reciprocals are completely monotone by geometric expansion. Induction on the derivative order in this ODE shows $U'$ is completely monotone. Hence $(1+U)^{-D/4}/[a G(U)(1+U/a^2)]$ is completely monotone as a function of $x$. By the [Bernstein–Widder theorem](https://www.math.iit.edu/~fass/603_book.pdf#page=16) the transformed weight is a positive mixture of Gaussians in $y$. Its cosine integral decreases with $k$. The all-equal case gives the formula.

At spectral bounds $[a_0,b_0]$, set $\rho=(\sqrt\kappa-1)/(\sqrt\kappa+1)$ and $\tau=-\log\rho$. Put $n=2m+1$ and $R_n(x)=T_n((a_0+b_0-2x)/(b_0-a_0))/\cosh(n\tau)$. The polynomial $(1-R_n(x))/(x\tanh(n\tau))$ is positive on the whole real line, so it equals $P^2+Q^2$ for degree-$m$ real polynomials. Apply $P(A)z+Q(A)w$ to two white noises in **one backward Clenshaw recurrence** costing $m$ products. Chebyshev alternation and the comparison lemma imply the exact minimax TV for $S$ iid draws with one fixed degree-$m$ white-noise polynomial filter is
$$
W_{dS}(2\operatorname{atanh}(\rho^{2m+1})).
$$
A scalar precision at a worst eigenvalue gives the converse even with any finite number of white noises. The limit at $n\tau-\tfrac12\log(dS)\to c$ is $\operatorname{erf}(e^{-c}/2)$.

## 2. Adaptive single-output lower bound

For fixed $\kappa>1$, $L=\log(\sqrt d/\epsilon)=o(d)$ and $\epsilon\le\epsilon_0<1$, the proposed worst-case single-output complexity is $L/(2\tau)+O_{\kappa,\epsilon_0}(\log L)$. Adapt [Zhou and Suzuki](https://arxiv.org/abs/2610.20492) using $k=\lfloor d/n\rfloor$ independent Haar blocks $A_j=(I-\rho O_j)(I-\rho O_j^\top)/(1-\rho)^2$. After $m$ products the transcript is independent of every orientation sign. Under a true draw, test that sign against a bounded complex radial exponential. With $\alpha=1-\rho^2$, $r=\rho(1-1/n)e^{i\sqrt{\alpha/n}/2}$, $2z(1-\rho)^2=\rho(r+r^{-1})-(1+\rho^2)$, the signed transform equals
$$
(-\rho)^{n-1}(r/\rho)^{n/2}(r-\rho)/(1-r^2).
$$
Randomize its phase-aligned real part to a sign. A majority test retains advantage of order $\min(1,\sqrt k\,\rho^n/\sqrt{1+n\alpha})$. This adaptive argument is separate from the exact fixed-filter result.

## 3. Application and counterexample

For likelihoods depending on $T=DX$ of rank $r$, draw $T$ from its measured posterior then use $X_0+B(T-DX_0)$ with $B=A^{-1}D^\top(DA^{-1}D^\top)^{-1}$. The residual covariance enclosure holds on dimension $d-r$, so its batch TV is at most $W_{(d-r)S}(t_m)$ plus any error on the measured batch. This [Gaussian conditioning rule](https://www.jmlr.org/papers/v22/20-1260.html) has no evidence penalty. The measured posterior and map must be tractable.

On a synthetic 16,384D graph with 32 ambiguous measurements and prior event probability below $10^{-82}$, 13 products per draw gave a proposed .00719 bound for 32 independent draws. A neighboring event of true probability .5 occurred 504/1,024 times. The Euclidean projection satisfied every observation just as accurately but gave 1,009/1,024, with single-draw TV provably above .2368 even for an exact prior draw. Separately, on a periodic grid at eight products, numerical TV was .0513 versus .3724 for inverse-root interpolation. Additional colored-noise access achieved .0348. Lanczos won conclusively on a two-eigenvalue control. Wrong spectral endpoints can cause explosive error.

## Review goals

Challenge the corner comparison, adaptive sign independence and analytic continuation. Check priority against [Devroye et al.](https://arxiv.org/abs/1810.08693), [Barabesi and Pratelli](https://doi.org/10.1016/j.spl.2024.110148) including full text, [Bhattacharyya et al.](https://proceedings.mlr.press/v258/bhattacharyya25a.html), [Fox and Parker](https://math.montana.edu/parker/projects/documents/FoxParker_BEJ863_2017.pdf), [OpenAI's lower bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/lower.tex) and [DeepMind's real polynomial factorization](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Algebra/Polynomial/RealNonnegative.lean#L780-L809). The mathematical model assumes exact arithmetic. The numerical tests do not provide certified rounding. Compare total solve and sampling costs on genuine sparse inverse problems before considering an engine route.

## Research follow-up · 16 December 2026

**Priority correction.** [Evan Dogariu, Sharp Lower Bounds for Parallel Log-Concave Sampling, Lemma 5.4 and Proposition 5.5](https://arxiv.org/pdf/2611.15849#page=20) already gives the same odd Chebyshev inverse polynomial up to a scalar, a two-white-noise construction and the leading fixed-accuracy depth constant. Exclude these from any novelty claim.

The remaining case is a sharp total-variation theorem. A proposed extension supplies one spectrum on which even randomized, spectrum-informed polynomial filters, with independent centered Gaussian draws conditional on the filters, have asymptotically the same minimax TV to relative error as the fixed rule when $2m+1=o(d)$. Small finite dimensions do admit improvements. Keep this claim separate from the arbitrary adaptive-query theorem. The improved determinant-sign test still misses a logarithmic term for the adaptive case. Priority against Barabesi–Pratelli remains unresolved. See **review/26**. The current assessment is a specialist contribution if the sharper results survive independent review.

## Scope of the surviving converse · 16 December 2026

The proposed polynomial lower bound even gives the competitor the spectrum and eigenvectors. Allow jointly randomized filters, different filters across draws and covariance polynomials positive only on that spectrum. Require independent centered Gaussian outputs conditional on the filters. The argument constructs one adverse spectrum and a bounded test of exactly zero expectation under the competing family. At $2m+1=o(d)$ the resulting minimax TV is proposed to agree with the fixed two-noise rule to relative error, including vanishing TV. Randomization can improve the answer at finite dimension.

Keep this separate from unrestricted adaptive algorithms. The determinant-sign refinement changes the witness correlation from about $1.118\cdot10^{-7}$ to $3.314\cdot10^{-7}$ in the audit but leaves an adaptive gap. The next check is the missing logarithmic term and direct comparison with the prior constructions already identified above. Do not rely on an unverified spectral interval in implementation.

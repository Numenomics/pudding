# Snapshot of papers#29

Copied from https://github.com/Numenomics/papers/issues/29 on 18 December 2026, before the issue was closed.

## Research candidate — independent logistic draws by sampling the cubic tilt on spheres

## Why investigate

A cubic perturbation of a Gaussian can contain a linear term times the squared radius. Conditional on the radius this is easy to sample directly. The candidate contribution is an independent rejection sampler for the actual posterior, with finite delivery probabilities, plus a sharp lower bound for any centrally symmetric proposal whose accepted point is returned unchanged. The distinction from existing skew corrections needs independent scrutiny.

## Construction

Let the whitened logistic negative log density $V$ vanish at the chart center with gradient $g$ and Hessian within $2q$ of identity in operator norm. Write $z=ru$ with $u$ on the unit sphere. Split $T=\nabla^3V(0)$ into
$$
T[z,z,z]=(\ell^\top z)r^2+T_0[z,z,z],\qquad \ell=3\operatorname{tr}_{2,3}T/(d+2).
$$
The second tensor is traceless. Bound $|T_0[u,u,u]|$ by $6A=\sqrt{1-1/d}\|\mathrm{flat}(T_0)\|$ using the traceless projection of $uu^\top$. With $v_i$ the whitened design rows, take $192B\ge\sup_{\|u\|=1}\sum_i(v_i^\top u)^4$ via a Gram matrix of $v_iv_i^\top-\|v_i\|^2 I/d$. The logistic fourth derivative lies in $[-1/8,1/24]$, so
$$
-V(ru)\le-r^2/2+a(r)^\top u+qr^2+Ar^3+Br^4,\quad a(r)=-rg-\ell r^3/6.
$$
The opposite bound permits accepting proposals without a likelihood pass. At a positive-slope outer radius $R$, convexity continues the boundary envelope with exponential radial decay and frozen boundary tilt. Sharper weights integrate row-specific fourth derivative bounds along segments inside a fixed ball. A large row can be replaced by a tangent in the envelope alone.

Set $\kappa=\|a\|$, $\lambda=\kappa^2/(2d)$. Draw $J\sim\mathrm{Poisson}(\lambda)$, draw the squared axial coordinate $x^2\sim\mathrm{Beta}(J+1/2,(d-1)/2)$ and choose the positive sign with probability $\sigma(2\kappa|x|)$. Complete uniformly in the perpendicular space. Including the acceptance factor $c_J=(d/2)^J/(d/2)^{\overline J}$ gives the identity
$$
E[c_J h(U')]=\int h(u)e^{a^\top u-\lambda}\,dU(u)
$$
by summing the cosh series. Pay $\lambda$ and the scalar remainder in each radial shell, then use one joint rejection comparison. Jensen under the reference Gaussian gives a normalizer lower bound and hence a binomial lower count at fixed attempts. This construction needs rigorous rounding for any implemented certificate.

## Candidate separation

Let $d=2^m$. Use $d^2$ rows of $d-1$ four-wise independent signs, for example binary characters labeled $(j,j^3)$ over the order-$d$ field. For each sign row, append a first covariate equal to one on four observations (three successes), zero on six more (three successes). Repeat $M$ times. At the flat-prior logit mode $(\log 3,0,\ldots,0)$ the Hessian is $\operatorname{diag}(h,3h,\ldots)$ with $n=10 M d^2$ and $h=3n/40$. After whitening, the exponent relative to a standard Gaussian is between $\gamma z_1r^2-Br^4/3$ and $\gamma z_1r^2+Br^4$, $\gamma=1/(12\sqrt h)$, $B=10/(27n)$.

* A single inner bin up to $1.5\sqrt d$ costs $O(d^2/n)$ in log envelope overhead. The exterior has exponentially small mass. Acceptance stays positive at fixed $M$, whereas any rejection envelope depending only on the mode-centered radius must cover $z_1=r$ and has acceptance $\exp[-\Omega(\sqrt d)]$ or less.
* Let $S_m$ reflect about an arbitrary center $m$. If $d^3/n\to0$ and $\log n=o(d)$, the proposed optimum is $\inf_m\mathrm{TV}(P,S_m P)\sim 2\sqrt{2d}\gamma/\pi$. Expand the density as $\phi(z)(1+\gamma z_1\|z\|^2)$ with integrated error $O(d^2/n+e^{-\Omega(d)})$. Only centers of norm $O(\gamma d)$ matter by Gaussian translation. Minimize $E|\gamma Z_1\|Z\|^2-m^\top Z|$. Symmetry removes the other components, and size bias by $|Z_1|$ makes the squared radius chi-square with $d+1$ degrees of freedom. Its median and absolute deviation give the constant.
* Any centrally symmetric dominating density also dominates the reflected target, so envelope mass is at least one plus reflection TV. The angular sampler rejects $o(\sqrt{d/n})$ in the second regime. Sign selection, asymmetric approximations and MCMC can circumvent that lower bound.

## Evidence and adverse cases

At $d=128,n=163{,}840$ on the designed family a multibin run accepted 4,012 of 4,096 attempts and evaluated 199 full likelihoods. Twelve fresh 32D synthetic designs with two seeds each gave median 1,354 independent outputs per 2,035 attempts versus 923 for a shifted Gaussian with an inflated direction and an exponential tail, and 169 without angular tilt. On MNIST with 32 cosine/intercept features and odd/even labels the refined bounds raised outputs from 7 to 956 in 4,096 attempts at the same center, but needed 3,737 full evaluations. A zero-digit classifier still declined. Dense setup can cost $O(nd^4+d^6)$, and plain independence Metropolis was much cheaper to fit. No general wall-clock or production claim is justified.

The source motivation includes [Gaussian interpolation in the OpenAI sampling manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/jets.tex#L1-L78). Compare [skew-modal approximations](https://arxiv.org/abs/2301.03038), [Katsevich](https://arxiv.org/abs/2306.07262), [skew-symmetric posteriors](https://arxiv.org/abs/2409.14167), [the recent skew-cosh approach](https://arxiv.org/abs/2612.12017), [spherical mixtures](https://arxiv.org/abs/2301.03870) and [codes for moment matching](https://arxiv.org/abs/math/0402047). Audit the reflection expansion, the envelope and the random-direction identity. Compare at equal time with strong sign-corrected and shifted methods. The favorable design has exceptional symmetry. Extending the acceptance result to ordinary designs, or reducing the setup cost materially, is central to the publication case.

## Research follow-up · 16 December 2026

**Narrow the separation claim.** The original separation survives for the stated comparison class, but a Gaussian proposal with a sign correction already matches its asymptotic rejection order. The follow-up proposes a stronger separation against corrections seeing only a fixed fraction of linear projections. Compare [Pozza, Durante and Szabó](https://arxiv.org/abs/2409.14167) and check which angular information the competitor uses.

On eight synthetic 32-dimensional designs the row mixture raised observed acceptance from 69.7% to 75.6% and lowered median setup from 538 to 91 ms. At 64 dimensions every one of 1,024 attempts used the exterior branch. A specialized beta proposal won on the constructed family. Test the first 1,000 iid outputs at matched time on held-out unpaired designs, charging selection and restarts. See **review/29**.

## Which logistic competitors the result excludes · 16 December 2026

For a flat-prior family with $n\asymp d^2$ and the same pure trace cubic structure, the reviewed lower construction applies to fixed densities depending on radius and at most $(1-\epsilon)d$ arbitrary linear projections. Their rejection acceptance is at most $\exp(-c_\epsilon d)$. An arbitrary sign choice at most doubles that ceiling. The row-indexed construction has acceptance bounded away from zero in this family.

The strongest rebuttal is a structured logit-beta proposal. At $d=257$ it returned 2,042 of 2,048 versus 1,958 for the row mixture. A second beta construction applies to the theorem's unit-norm tight frames. Charging setup favored the row approximation over the earlier angular method on the 32-dimensional examples, and reusing a fit reversed that timing conclusion. These are floating-point experiments. The separation is about a specified proposal class and cannot rule out other exact samplers.

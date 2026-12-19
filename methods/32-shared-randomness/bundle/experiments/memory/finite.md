# Finite Gaussian proposals with explicit guarantees

[Asymptotic lower and upper bounds](mixture.md) · [Calculation](labels.py) · [160-bit interval results](labels-arb.txt) · [Numerical table](labels.csv)

For $P=N(0,I+3ww^\top)$ in dimension $2^{20}=1,048,576$ with $w=\mathbf1/\sqrt n$, I get the following lower bounds in real arithmetic. Each component is independent over **individual coordinates**. The first pair optimizes a sufficient bound on population ESS fraction. The second pair bounds worst-case rejection acceptance, which also bounds ESS from below.

| Components | Design | Rigorous target conditional on the derivation |
|---:|---|---:|
| 18 | Compact importance | ESS >85.19% |
| 30 | Tighter importance | ESS >99.94% |
| 24 | Compact rejection | Acceptance >91.30% |
| 34 | Tighter rejection | Acceptance >99.97% |

All four comparisons use $\phi_v$ to mean a centered Gaussian of **variance** $v$. The conditional label is shared by all coordinates. Sampling an independent product after a single shared label is permitted. With one continuous shared normal we could sample exactly and avoid all four proposals. The experiment measures representation, with no speed or unrestricted efficiency claim.

## Why little weights matter

In the 34-component construction the last component has probability below $1.04\times10^{-9}$. Dropping it makes the second moment infinite and the rejection guarantee zero. In fact any finite collection of unit-variance shifts has a linear improvement in log tail density at best, while the target requires a quadratic improvement. Individual intermediate probabilities can be far smaller than the last one's. A table saved as ordinary machine probabilities can therefore destroy the proof. [The interval replay](labels-arb.txt) checks the real-arithmetic coefficients independently of the floating-point table. It does not implement a certified discrete random number generator. Sampling from the full proposal would require e.g. adaptive precision and an unbiased integer bitstream.

## Derivation

Let $v=4$, $z=w^\top x$. For the construction with $D$ blocks, each component is a product over a fixed partition into $D$ blocks. Unit-variance shifts use independent coordinates, while the broad last component inflates all $D$ standardized block averages to variance $T=8$ and leaves centered contrasts alone. Here $D=n$. Write $p$ for the target density, $g$ for a sum of unnormalized components, $M=\int g$ and $q=g/M$. All shifted components differ from $p$ only in the scalar $z$ distribution.

**Core.** For $j=-m,\ldots,m$ use mean $j h w$, identity covariance and initial mass $h\phi_{v-1}(jh)$. For the infinite lattice, divide its mixture by $p$. Completing the square gives the periodic function
$$
h\sum_{j\in\mathbb Z}\phi_\tau(jh-\tau z),\qquad \tau=1-1/v .
$$
As a function of $y=\tau z$ its Fourier coefficients are $e^{-2\pi^2\tau k^2/h^2}$ by tiling the integral and taking the Gaussian Fourier transform. Absolute convergence gives a lower bound $1-2q_0/(1-q_0)$, $q_0=e^{-2\pi^2\tau/h^2}$. On $|z|\le B$ the distance to the first omitted node is at least $d=(m+1)h-\tau B>0$. The two omitted tails are bounded by $2h\phi_\tau(d)/(1-e^{-hd/\tau})$. Divide the retained masses by the resulting positive lower bound. Then $g\ge p$ throughout this central region. Use $(h,m,B)=(2,3,6)$ or $(5/4,9,10)$.

**Remote region.** Give the broad component mass $v^{-1/2}e^{-20}$. The bound in [the construction](mixture.md#construction) gives $g\ge p$ when $|z|\ge H=\sqrt{4v(D\log T/2+20)}$.

**Intermediate region.** Cover $[B,H]$ and its reflection by successive intervals. In iteration $j\ge0$, let $r=c(1-2/(j+2)^2)$ with $c=1/\sqrt v$ for rejection or $c=\sqrt{2/v}$ for importance. From the current left endpoint $a$ take shift $u=(1+r)a$ and right endpoint $b=u/(1-r)$. Thus $|z-u|\le r|z|$ on $[a,b]$. Add this shifted product and its reflection. Stop once $b\ge H$. The relative radii tend to $c$ with summable gaps, so this construction uses the leading count in (1) with bounded additive overhead as $D\to\infty$.

For rejection use mass $v^{-1/2}\exp(-(c^2-r^2)a^2/2)$ per shift. The scalar Gaussian density ratio gives $g\ge p$ on the interval. Global acceptance is at least $1/M$.

For importance define
$$
m_j=\sqrt{\frac{b-a}{v\sqrt{2\pi}}}\exp[-(c^2-r^2)a^2/4].
$$
Then $\int_a^b \phi_v(z)^2/\phi_1(z-u)\,dz\le m_j^2$. Give each shift mass $m_j$. If the intermediate masses sum to $S$, the interval contributions to $\int p^2/g$ total at most $S$. On the core and the remote region the integral is at most the target mass there, so the ESS fraction is at least $1/[M(1+S)]$. The last interval may extend past $H$, which is harmless in the upper bound.

## How to disprove this example

An input with $g(x)<p(x)$ refutes a rejection envelope. For importance, exceeding the integral bound refutes the calculation. The Gaussian factorization, definition of variance and the sign of the exponent in the intermediate mass are especially important. A hardware implementation silently discarding small labels would instantiate a different law. The arithmetic checker uses the same design formulas as the numerical script. It does not independently verify the analytic argument.

~~~bash
python3 -B labels.py
uv run --no-project --with python-flint==0.9.0 python -B labels.py --arb
~~~

# Exact rejection needs twice the history in a moving-average example

[Overview](README.md) · [Gaussian reduction](proof.md) · [Finite calculations](study.py)

Let $S$ be the lower shift on $\mathbb R^n$. Generate $x=Bz$ with $B=I+\theta S$, $0<\theta<1$ and iid standard Gaussian $z$. Restrict proposals to arbitrary densities of the form $\prod_{i=1}^n q_i(x_i\mid x_{\max(1,i-b):i-1})$. Set $m=b+1<n$. This is a restriction on the available **previous outputs**. If an algorithm carries the previous white noise instead, one state suffices for exact sampling. That distinction is a reason to consider a change in representation.

Write $D_a^*$ for the optimum forward Rényi divergence with that history. In the limit $m\to\infty$ at fixed $\theta$,
$$
D_a^*\sim \frac a2(n-m)(1-\theta^2)\theta^{2m},\qquad 1<a<\infty.
$$
For $m=o(n)$ the proposed rejection result is
$$
D_\infty^*\sim n(1-\theta^2)\theta^m .
$$
Thus the leading history needed to maintain fixed nonzero importance ESS and acceptance is respectively $\log n/(2|\log\theta|)$ and $\log n/|\log\theta|$. Gaussianity of the optimum against **all** the stated densities follows from the [conditional score argument](proof.md#gaussian-reduction-for-a-fixed-dependency-graph).

## Polynomial constraint

For a Gaussian let $A$ be lower triangular with bandwidth $b$, and put $R=AB$. It is lower banded with width $m$. Let $c=-1/\theta$. For $i>m$ the polynomial with coefficients $R_{i,i-j}$ is divisible by $1+\theta z$, i.e.
$$
\sum_{j=0}^m R_{i,i-j} c^j=0.
$$
These are exactly the extra linear constraints. Polynomial division gives the converse row by row. For $i\le m$ the initial segment of the triangular convolution is freely invertible.

## Finite order

For $R=I+E$, the objective $F_a$ from the Gaussian reduction has quadratic term $a\|E+E^\top\|_F^2/4$. The minimizer of just this term subject to the constraints has zero rows of $E$ through index $m$, and then
$$
E_{ii}=-\frac{1/2}{D+1/2},\qquad E_{i,i-j}=-\frac{c^j}{D+1/2},\quad
D=\sum_{j=1}^m\theta^{-2j}=\frac{\theta^{-2m}-1}{1-\theta^2}.
$$
The minimum quadratic cost is $a(n-m)/(2(D+1/2))$. This $E$ has operator norm $O(\theta^m)$ by absolute row and column sums and squared Frobenius norm $O((n-m)\theta^{2m})$. The Taylor remainder is $O_a(\|E\|_{\rm op}\|E\|_F^2)$ by expanding the two log determinants. For the gradient, the exact expression on lower triangular variables is the projection of
$$
-\mathrm{diag}(1/R_{ii})+R[aI-(a-1)R^\top R]^{-1}.
$$
Its difference from the gradient of the quadratic approximation has Frobenius norm $O_a(\|E\|_{\rm op}\|E\|_F)$ by the convergent geometric series for the inverse. The quadratic gradient is normal to the feasible affine space at the proposed $R$. Strong convexity with modulus $1/a$ bounds suboptimality by $a/2$ times the squared projected gradient. This proves the claimed equivalent uniformly in $n>m$.

## Infinite order

Let $\lambda$ be the largest eigenvalue of $K_{ij}=\theta^{-|i-j|}$ on indices $0,\ldots,m$. Feasibility at infinity means $\|R\|_{\rm op}\le1$. The matrix $H=I-(R+R^\top)/2$ is positive semidefinite and banded. Define $W_{ij}=\mathbf1_{\max(i,j)>m}\,c^{|i-j|}$ on the original indices $1,\ldots,n$. The polynomial constraints give $\langle W,H\rangle=n-m$. The masked first rows matter.

By banded Cholesky, $H$ decomposes into positive semidefinite summands each supported in a consecutive block of length at most $m+1$. For a singular $H$ apply the inequality first to $H+\epsilon I$ and take a limit. On each block, the absolute values of entries of $W$ are dominated by the corresponding principal block of $K$, so the largest eigenvalue on the block is at most $\lambda$ by taking absolute values in a Rayleigh quotient. Hence
$$
D_\infty^*\ge (n-m)/\lambda,
\qquad n-m\le\lambda\,\mathrm{tr}(H)\le\lambda(-\log\det R).
$$
With $u_j=\theta^j$ and $v_j=\theta^{-j}$,
$K=uv^\top+vu^\top-[\theta^{|i-j|}]$. The last matrix is positive semidefinite with norm at most $(1+\theta)/(1-\theta)$. The largest eigenvalue of the rank-two term is $\theta^{-m}(1-\theta^{2m+2})/(1-\theta^2)+m+1$. Consequently $\lambda\sim\theta^{-m}/(1-\theta^2)$. This spectral family is classical, see [Fikioris](https://arxiv.org/abs/1804.08140).

To match the constant, take a unit nonnegative top eigenvector $h$ of $K$, set $z_j=(-1)^j h_j$, $w_j=\sum_{i=0}^{m-j} z_i z_{i+j}$ and form
$$
p(t)=1-\lambda^{-1}\left(1+2\sum_{j=1}^m w_j t^j\right).
$$
The eigenvalue identity gives $p(c)=0$. On $|t|=1$, the real part of the parenthesis is $|\sum_i z_i t^i|^2$, hence nonnegative. Its absolute value is at most $\|h\|_1^2\le m+1$. Therefore $|p(t)|^2\le 1+\|h\|_1^4/\lambda^2$. The same norm bound holds for $p(S)$ by zero extension, Parseval and truncation. Use $p(S)/\sqrt{1+\|h\|_1^4/\lambda^2}$ as $R$. It satisfies every row constraint with diagonal $(1-1/\lambda)/\sqrt{1+\|h\|_1^4/\lambda^2}$. The cost is at most $n(\lambda^{-1}+O(m^2/\lambda^2))$, as needed.

## A finite 131,072-dimensional decision

Use $n=2^{17},\theta=1/2$. Simple bounds already separate the integers at the 50% targets. The [exact rational test](study.py) bounds log two via the positive series for $2\operatorname{atanh}(1/3)$ and a geometric remainder.

1. For $m=8$, even the KL optimum costs $(n-m)\log(1+1/D)/2>0.7499$. This follows by minimizing the off-diagonal row norm at fixed diagonal subject to the polynomial constraint, then minimizing $-\log x + x^2(1+1/D)/2-1/2$ in $x>0$. Thus $D_2^*>\log2$.
2. For $m=9$, choose $R=I-(-\theta)^mS^m$ and $\beta=\theta^m$. For $J=I-R^\top R$ we have $\|J\|\le s=2\beta+\beta^2<1$, $\mathrm{tr}(J)=-(n-m)\beta^2$, $\mathrm{tr}(J^2)=(n-m)(2\beta^2+\beta^4)$. Applying the scalar log series to each eigenvalue,
$$
D_2\le\frac{n-m}2\left(\beta^2+\frac{2\beta^2+\beta^4}{2(1-s)}\right)<0.501 .
$$
3. For $m=17$, the bound via $\lambda\le 4\cdot 2^m/3+m+1$ gives $D_\infty^*>0.7498$. For $m=18$, dividing the truncation factor of step 2 by $1+\theta^m$ gives cost $n\log(1+\theta^m)<0.5$.

The allowed families are nested, so the exact minimum history lengths $b=m-1$ are **8 for half ESS and 17 for half rejection acceptance**. The targets concern population quantities. This is a lower bound on observed-history proposals, not on all simulation algorithms.

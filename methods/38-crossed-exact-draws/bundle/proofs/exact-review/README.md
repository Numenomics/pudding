# Exact independent posterior draws for crossed logistic effects

[Claim under review](../moment-design/README.md) · [Deterministic checker](check.py) · [Saved output](checks.txt)

## Verdict

The exact sampler in §§2–4 of the source survives review, including the fourth-power inequality. Its cost is **conditional on the data**, in ideal real arithmetic. Starting with an unprocessed square array, the expected cost for $m$ outputs on the stated good sets is $O(g^2+mg)$. A fallback suggested there gives an unconditional mean of at least $2^{g^2-2g}$ attempts even under fair data. This distinction belongs in the abstract. I did not referee the separate Gaussian selection or transport results.

Four additions change the assessment.

* A minor change to the original proposal gives **outer acceptance above $1/3$**, fewer than $3.4$ scalar trials per coordinate per successful vector on average, and fewer than $1/250$ full likelihood evaluations per vector on the balanced $4096$ example.
* Sections 3–8 give a different exact proposal with **rejection probability $O(g^{-1/2})$** for bounded, potentially nonvanishing logits clustered around a fixed number of levels. The observation pattern can omit entire rectangles and also an arbitrary bounded number of additional cells per row and column. The setup and expected output costs are still $O(g^2+mg)$. In the zero-anchor case without individual deletions, rejection is $O(g^{-1})$. All rates concern outer vector attempts.
* **For every fixed integer $r\ge 1$, §7.1 lowers both outer rejection and full likelihood checks per attempt to $O_r(g^{-r})$** under the same extended assumptions. A conditional integration lemma for polynomials of sparse local sums gives the linear cost. Constants depend strongly on $r$.
* The proposal uses the original posterior with a continuous independent prior on every effect. Clustering affects the proposal only. The proof does not cover continuously dispersed fixed effects of order one with a growing number of levels. The constants in the new envelope can be very large. There is no claim of a finite-time speedup.

**Publication judgment.** Pursue the extended theorem for a leading journal after independent scrutiny of the new proof. I would target a specialist venue for the complete-array weak-signal sampler alone. The most useful next proof would remove the fixed number of levels while retaining a certified envelope and linear work per draw. See §9 for the priority assessment.

## 1. Independent audit of the original sampler

### 1.1 Model, axes and likelihood

Each of the $g^2$ independent conditional observations is Bernoulli with logit $\theta_i+\theta_{g+j}$. The $2g$ effects have independent $N(0,1)$ priors. Write $X_{ij}=e_i^\top+e_{g+j}^\top$ for a design row, $s=X^\top(y-1/2)$, $D=(I+X^\top X/4)^{-1/2}$, $R=XD/2$, $\eta=Ds$. The Bernoulli log likelihood up to a constant is $s^\top\theta-\sum\log\cosh(X_{ij}\theta/2)$. With $\theta=Dx$, $Q=N(\eta,I)$ and $D^2+R^\top R=I$, the posterior in $x$ has density $e^F/Z$ against $Q$, where
$$
 f(t)=t^2/2-\log\cosh t,\quad F=\sum f((Rx)_{ij}),\quad Z=E_Q e^F.
$$
The determinant is constant. The opposite shift has zero score and leaves the likelihood unchanged. Its standard normal prior coordinate must still be drawn for a whole-vector output.

The eigenvalues of $X^\top X$ are $g$ on the $2g-2$ contrasts, $2g$ on the common shift, and zero on the opposite shift. With $\rho=\sqrt{(g+4)/(2g+4)}$,
$$
 (Rx)_{ij}=\frac{x_i+x_{g+j}-(1-\rho)(\bar x_A+\bar x_B)}{\sqrt{g+4}},\qquad
 h=\|R_{ij}\|^2=\frac{2(1-1/g)}{g+4}+\frac2{g(2g+4)}.
$$
The row sum of absolute coefficients is at most $3/\sqrt g$. Row and column success counts determine $s$, and no other data are needed even for exact evaluation. Two integrations of $t^2-2t^4/3\le \tanh^2 t=f''(t)\le t^2$ give
$$
 t^4/12-t^6/45\le f(t)\le t^4/12,\qquad f(t)\ge0. \tag{1}
$$
For the lower derivative bound use $\tanh t\ge t-t^3/3$ where $0\le t\le\sqrt{3/2}$, then symmetry and nonnegativity elsewhere. The ratio to this particular Gaussian $Q$ is unbounded. For $g>4$, even $E_Q e^{2F}$ diverges by following a contrast with bounded transverse coordinates. The positive coefficient of the squared distance in the integrand's log is $g/(g+4)-1/2$ and $\log\cosh$ costs at most linearly.

### 1.2 The sharp inequality and global domination

Take independent real $A,B$ with finite fourth moments, means $a,b$, variances $p,q$, central third and fourth moments $h_i,j_i$. Set $\ell=(a+b)/\sqrt2$ and $u=(a-b)/\sqrt2$. Expand
$$
 4(EA^4+EB^4)-E\left[\big((A-a)+(B-b)+\ell\big)^4\right]
$$
and collect terms. The terms in $j_A,h_A$ are $3j_A+(16a-4\ell)h_A$. Project the centered square onto the constant and centered linear terms to get $j_A\ge p^2+h_A^2/p$. Completing the square gives a lower bound $3p^2-p(16a-4\ell)^2/12$. The zero-variance case has $h_A=j_A=0$. Do the same for $B$. The resulting lower bound is
$$
 3(p-q)^2+12\ell^2u^2+\tfrac{8+16\sqrt2}{3}\ell u(p-q)
 +\left(\tfrac{16\sqrt2-18}{3}\ell^2+\tfrac43u^2\right)(p+q)
 +\ell^4+2u^4 .
$$
The first two terms together dominate $12|\ell u(p-q)|$. The cross coefficient is smaller than 12. Independent fair signs attain equality in the original inequality. Apply it to independent uniform row and column indices for fixed $x$. Minkowski adds at most $2^{3/4}(\rho-1/\sqrt2)(EA^4+EB^4)^{1/4}$ to the fourth norm. Since $\rho-1/\sqrt2\le 1/(\sqrt2(g+2))$, multiplication by the cell count and the scaling in $R$ yield
$$
 \sum (Rx)_{ij}^4\le 4(1+1/g)^4 g^{-1}\sum_i x_i^4. \tag{2}
$$
This independence step uses the complete rectangle. A mask cannot simply be substituted in the expectation.

Let $b_i$ clip $x_i$ at $\pm L$, with $L=g^{1/4}$ and $g>81$. Put $z=9L^2/g<1$ and $\lambda=(1+1/g)^4/[3(1-z)]$. For the conjugate $J$ of $\log\cosh$, $J(0)=J'(0)=0$ and $J''(v)=1/(1-v^2)$. On $|v|\le\sqrt z$, $J(v)-v^2/2\le v^4/[12(1-z)]$. Testing the conjugates at $Db$ for the prior quadratic and at $Rb$ for the likelihood gives
$$
 \tfrac12\|Dx\|^2+\sum\log\cosh((Rx)_{ij})
 \ge x^\top b-\tfrac12\|b\|^2-\sum (J((Rb)_{ij})-(Rb)_{ij}^2/2).
$$
Thus $F\le E=\|x-b\|^2/2+\lambda\sum b_i^4/g$ by (2). The scalar factors of $e^E Q$ inside the box are $\phi(x_i-\eta_i)e^{\lambda x_i^4/g}$, where $\phi$ is the standard normal density. Outside, on side $\sigma=\pm1$, they are
$$
 e^{w_L}\phi(\sigma L-\eta_i)e^{-(L-\sigma\eta_i)(|x_i|-L)},
 \qquad w_L=\lambda L^4/g.
$$
Their integrals are finite exactly when $\max|\eta_i|<L$. Use a Gaussian component of mass $e^{w_L}$ and two exponential components of the displayed tail masses. Keep tail draws. For a Gaussian draw keep only inside the box with probability $e^{\lambda x_i^4/g-w_L}$ there. Repeat at that coordinate until success. Fresh scalar draws give the product law, and accepting with $e^{F-E}$ gives exactly the target. Restart the entire vector after a vector rejection. Independent randomness across outputs yields iid draws conditional on the observations.

### 1.3 Normalizers and costs

Suppose both families of $\eta$ have empirical first four moments converging to $(0,v,0,w)$, bounded average sixth absolute moment, and $\max|\eta_i|=O(\sqrt{\log g})$. Put $d=R\eta$. Then $\sum d^2/g\to2v$, $\sum d^4\to2w+6v^2$, $\sum |d|^6=O(1/g)$. Gaussian moments and (1) give
$$
 E_Q F=\tfrac1{12}\sum (d_{ij}^4+6h d_{ij}^2+3h^2)+O(1/g)\to 1+2v+w/6+v^2/2.
$$
With $Z_E=E_Q e^E$, expansion inside the box and the exponential tails give
$$
 \log Z_E=\lambda g^{-1}\sum E_Q x_i^4+o(1)\to 2+4v+2w/3.
$$
Indeed the summed second-order errors are $O((1+\log^4g)/g)$ and the tails are $O(g e^{-c\sqrt g})$. Every scalar normalizer is at least one, so the scalar rejection cost is bounded.

For completeness, write $V=F-E_QF$. The rotation of two independent standard normals through $\pi/2$ gives $\|V\|_4\le(\pi/2)\|N(0,1)\|_4\|\|\nabla F\|\|_4$ by Jensen and integration, since at each angle the velocity is an independent normal. Use $|f'(t)|\le |t|^3/3$, contraction by $R^\top$ and Minkowski to get $\|V\|_4=O(g^{-1/2})$. On the box, $E_Q[e^{2E}1_{\rm box}]=O(1)$ by the same scalar expansion with $2\lambda$. Off the box, the normalized envelope gives exponentially small probability and polynomial fourth moments of $V$ since $F\le\|x\|^2/2$. Cauchy–Schwarz on the two regions gives $E_Q[e^F V^2]=O(1/g)$. Now $e^t-1-t\le t^2(1+e^t)/2$ proves $0\le\log Z-E_Q F=O(1/g)$. Using the squared envelope over the whole space would be invalid.

Consequently $Z/Z_E\to \exp[-1-2v-(w-v^2)/2]$. Balanced margins give $e^{-1}$. Fair data give $e^{-4}$ since the standardized signed margins have second and fourth moments $1,3-2/g$, bounded twelfth moments and Gaussian tail bounds. Apply Chebyshev within each family, then take a union bound. The common mean correction tends to zero in probability. There is no need to assume independent row and column margins. The balanced $\pm 2a/\sqrt g$ local alternative has limiting moments $1+a^2,3+6a^2+a^4$ in orders two and four, by adding the mean shifts $\pm a+O_a(g^{-1})$ to centered standardized sums. This gives $e^{-4-4a^2}$.

The fourth- and sixth-power sums of $Rx$ cost $O(g)$ each by the binomial theorem applied to a row term plus a column term. Compare $\log U+E$ to (1) summed over cells. The probability of ambiguity conditional on the proposal is at most $\sum |(Rx)_{ij}|^6/45$, because $\log U$ has density bounded by one. The scalar proposal has sixth moment $O(1+|\eta_i|^6)$ by direct integration. Convexity now gives $O(1/g)$ expected ambiguity. The full check costs $O(g^2)$ even when computed from the margins. Thus an attempt costs $O(g)$ in expectation. Independent restarts give mean cost $E[\text{one attempt}]/\Pr(\text{success})$ by a renewal identity, allowing dependence within an attempt. Transforming the result costs $O(g)$. Reading raw cells once costs $O(g^2)$, with $O(g)$ working storage. This uses unit-cost real arithmetic, elementary functions and ideal scalar random draws. No precision, worst-case latency or fixed-budget guarantee follows.

### 1.4 A counterexample to an unconditional reading

Take fair independent data. Let $\mathcal B$ contain all arrays whose first row consists of successes. Even allowing every possible configuration of the other rows,
$$
 \eta_1=\frac{2}{\sqrt{g+4}}[s_1-(1-\rho)\bar s_A]\ge \frac g{\sqrt{2g+4}}>g^{1/4}\quad(g>81).
$$
The original envelope fails the integrability test. If the fallback accepts independent prior draws with probability equal to the observed likelihood, the conditional mean attempt count is $1/m(y)$, where $m(y)$ is the prior predictive probability of the **individual binary array**. Since $\sum_y m(y)=1$, Cauchy–Schwarz gives
$$
 2^{-g^2}\sum_{y\in\mathcal B}1/m(y)\ge 2^{-g^2}|\mathcal B|^2=2^{g^2-2g}.
$$
This lower bound concerns that specific fallback. It leaves the good-set theorem intact and imposes no lower bound on other exact algorithms.

## 2. Finite certificate and a tighter choice

For balanced margins, any admissible $L,\lambda$ in §1.2 give
$$
 -\log(Z/Z_E)\le
 2g\left(3\lambda/g+\frac{105\lambda^2e^{w_L}}{2g^2}
                   +2e^{w_L}\phi(L)/L\right)
 -g^2(h^2/4-h^3/3). \tag{3}
$$
Use Jensen for $Z$, (1), and the fourth, sixth and eighth standard normal moments $3,15,105$. Expand $e^{\lambda x^4/g}$ through the linear term inside the box with remainder bounded by $e^{w_L}\lambda^2 x^8/(2g^2)$, and add both tail masses. At $g=4096,L=8$, $e^{w_L}\le1/(1-w_L)$ and $\phi(L)<2^{-L^2/2}$ give a rational upper bound below $1339/1000<\log4$. The checkerboard realizes the assumed margins.

For a stronger certificate the positive series obtained by integrating $J''$ twice gives
$$
 J(v)-v^2/2=\sum_{k\ge2}\frac{v^{2k}}{(2k)(2k-1)}
 \le \frac{v^4}{12}\left(1+\frac{2z}{5(1-z)}\right),\quad v^2\le z.
$$
Use $L=6$, $z=9L^2/g$ and $\lambda=(1+1/g)^4(1+2z/[5(1-z)])/3$, keeping **$w_L=\lambda L^4/g$** in the mixture. The same rational bounds in (3) give $1089/1000<\log3$ as a strict upper bound. The logarithm comparisons use the first positive terms of $2\operatorname{arctanh}(1/2)$ and $4\operatorname{arctanh}(1/3)$.

The expected scalar trials per coordinate per successful vector are at most $3 e^{w_L}(1+2\phi(L)/L)<17/5$. For $r=2,4,6$, the normalized scalar moment is at most
$$
 e^{w_L}\left(E|N(0,1)|^r+2\phi(L)\sum_{j=0}^r {r\choose j}L^{r-j}j!/L^{j+1}\right)
 <\tfrac65 E|N(0,1)|^r .
$$
The independent symmetric scalar factors kill odd powers. Each nonzero monomial in a sixth moment involves at most three coordinates with nonnegative coefficients after taking expectations. Thus the mean full checks per success are bounded by $3(6/5)^3\,15g^2h^3/45<1/250$. These are upper bounds for the modified sampler. They do not use the subsequent asymptotic construction.

## 3. Extension to nonzero anchors and incomplete rectangles

**Theorem.** Partition rows and columns into a fixed total of $K$ groups. Each group $k$ has $n_k\asymp g$ members. A base design $\mathcal E$ consists of complete rectangles between selected row and column groups, with every group incident to at least one rectangle. Delete any set $\mathcal M$ of cells of maximum degree at most a fixed $d$ on both sides. Each remaining cell has one binary response. The posterior model is still additive logistic with independent $N(0,1)$ priors on all $n=\sum n_k$ effects. Allow any bounded, group-constant anchor $c$, possibly selected from the observed data. Define $\eta$ below. Suppose
$$
 \max_i|\eta_i|=O(\sqrt{\log g}),\qquad \frac1g\sum_i|\eta_i|^6=O(1). \tag{4}
$$
After forming margins, the group structure, deletion list and anchor, an exact rejection sampler takes $O(g)$ additional setup, $O(g)$ space and $O(g)$ expected work per independent output. Its outer rejection probability is $O(\varepsilon)$, where
$$
 \varepsilon=g^{-1/2}\quad\text{in general},\qquad
 \varepsilon=g^{-1}\quad\text{if }Xc=0,\ \mathcal M=\varnothing .
$$
Here $X$ contains the **base** cells. The theorem is asymptotic, with pointwise tests for finite validity below. Constants may depend on the bounds, group proportions, $K$ and $d$. For example, two groups on each side can have three of four rectangles observed with additional arbitrary matching deletions. The diagonal-deletion mask alone can have rank growing with $g$.

**Why change the proposal?** At nonzero logits the cubic Taylor term can be of order $\sqrt g$ when bounded absolutely. A product envelope paying that absolute cost would give no useful constant. We keep the signed cubic. First linearize the aggregate polynomial in empirical moments for a product proposal. To cover its error, widen just the $K$ group means in a second coordinate system. The resulting negative quadratic absorbs the mixed cubic terms. The remaining domination error can be paid by sampling a product law weighted by a square of a sum. This preserves linear work and makes the extra envelope mass vanish.

### 3.1 Exact coordinates

Switch to full logits. For a base cell $a$ let $t_a=(Xc)_a$, $A(t)=\log(1+e^t)$, $p_a=A'(t_a)$, $w_a=p_a(1-p_a)$ and
$$
 B_a(u)=A(t_a+u)-A(t_a)-p_a u,\quad
 H=I+X^\top\operatorname{diag}(w)X,\qquad
 D^\top H D=I.
$$
Write $X_o$ for the observed rows of $X$. Set $\eta=D^\top[X_o^\top(y-p_o)-c]$, $\theta=c+Dx$, $u=XDx$, and $Q=N(\eta,I)$ with density $q=\prod_i q_i$. Completing the square gives an unnormalized posterior density $q(x)e^{F(x)}$ with
$$
 F(x)=\sum_{a\in\mathcal E}\{w_a u_a^2/2-B_a(u_a)\}
                +\sum_{a\in\mathcal M} B_a(u_a). \tag{5}
$$
The positive correction for a missing cell is essential. The linear score uses only observed cells. Grouping and centering introduce no restrictions on posterior coefficients.

Here is an explicit choice of $D$. On the contrasts within group $k$, use the scalar $(1+\sum_{l\sim k} n_l w_{kl})^{-1/2}$. On the orthonormal group indicators use the inverse transpose of the lower Cholesky factor of
$$
 H_m=I+\sum_{k\sim l}n_kn_lw_{kl}v_{kl}v_{kl}^\top,\qquad
 v_{kl}=e_k/\sqrt{n_k}+e_l/\sqrt{n_l}
$$
with each rectangle counted once. These subspaces are invariant under $H$. This factorization has fixed size, including if some shifts are unidentifiable from the likelihood. Write $\Pi$ for the orthogonal projection onto group means. On each rectangle
$$
 \sqrt g\,u_{ij}(x)=a_k x_i+a_l x_j+\sum_h b_{klh}\bar x_h . \tag{6}
$$
The coefficients are computable and bounded. Indeed $a_k$ is $\sqrt g$ times the contrast scale. The mean block $D_m$ satisfies $\|v_{kl}^\top D_m\|\le (n_kn_l w_{kl})^{-1/2}$ by the positive summands of $D_m^\top H_mD_m$. Multiply each entry by $\sqrt{g n_h}$ and subtract the two mean contributions of the contrasts. This proves (6) even though $\|D_m\|$ can equal one. Both $D$ and its transpose apply in linear time.

### 3.2 Constant-size polynomials and explicit bounds

Let $m_{kr}(x)=n_k^{-1}\sum_{i\in k}x_i^r$ for $r=1,\ldots,4$. Color the deletions greedily into matchings, using at most $2d-1$ colors when $d>0$ since at most $2d-2$ adjacent edges have already been colored. Split each matching by rectangle. For each resulting list take the sums of $x_i,x_j,x_i^2,x_j^2,x_i x_j$ over its pairs divided by $g$. Collect these as $l(x)$, and set $s(x)=(m(x),l(x))$, $\mu=E_Q s$. List sizes divided by $g$ are known constants. Use $z(x)$ for $s(x)$ with group fourth moments omitted and $\mu_z=E_Q z$. These statistics have fixed dimension. Normal moments give their expectations exactly in $O(g)$.

Expand (6) to define the following polynomials, with derivatives evaluated at $t_a$.
$$
 \sqrt g\,C(m)=-\sum_{\mathcal E} A'''(t_a)u_a^3/6,\qquad
 V(m)=-\sum_{\mathcal E} A^{(4)}(t_a)u_a^4/24,\qquad
 J(s)=\sum_{\mathcal M} w_a u_a^2/2 .
$$
Use products of empirical moments on rectangles and the listed pair statistics on deletions. All coefficients are bounded since there are $O(g^2)$ base cells and $O(g)$ holes. In particular $C$ has only terms of types $m_3,m_2m_1,m_1^3$, with arbitrary group indices, and $m_4$ enters $V$ only linearly with constant coefficients. Set
$$
 \Phi(s)=\sqrt g\, C(m)+V(m)+J(s),\qquad f_0=\Phi(\mu).
$$
There is a computable $K_b=O(1)$ such that in the general case
$$
 |F(x)-\Phi(s(x))|\le b(x)=K_b g^{-3/2}\sum_i(1+x_i^6). \tag{7}
$$
Use Taylor remainders of orders five on base cells and three on holes. When $Xc=0$ and there are no holes, use $b=0$ for the upper bound. Then $0\le \Phi-F\le C' g^{-2}\sum_i |x_i|^6$ by (1).

For explicit constants let $B$ be the maximum sum of absolute coefficients in (6), $n_*=\min_k n_k$. For a collection $\mathcal I$ of base cells define
$$
 D_{\mathcal I}=\sum_{\text{rectangles }e}
 \max\{\text{largest vertex degree in }\mathcal I\cap e,\ |\mathcal I\cap e|/n_*\}.
$$
Weighted Jensen gives $\sum_{\mathcal I}|u_a(x)|^r\le B^r g^{-r/2} D_{\mathcal I}\sum_i |x_i|^r$ for $r\ge1$. Here $D_{\mathcal E}=O(g)$ and $D_{\mathcal M}=O(1)$. Write $L_r$ for the absolute coefficient sum of $P_r(p)$ with $P_1=p$ and $P_{r+1}=p(1-p)P'_r$, bounding $|A^{(r)}|$. One may use
$$
 K_b=L_5 B^5 D_{\mathcal E}/(120g)+L_3 B^3 D_{\mathcal M}/6.
$$
This prescription and the bounds below only require sums, products and elementary functions of the input. No unknown asymptotic constant is needed in the algorithm.

## 4. A global bound using only the group means

Set $\delta=1/8$, $\alpha=\sqrt{1+\delta}-1$, $S=I+\alpha\Pi$, $T=g^{1/16}$. Use a second variable $y$ for a proposal coordinate, unrelated to the observations in (5), and define
$$
 x=x(y)=\eta+S(y-\eta),\quad b_i^*=\operatorname{clip}(y_i,-T,T),\quad
 t=y-b^*,\quad x_b=x(b^*).
$$
The Jacobian is $J_S=(1+\delta)^{K/2}$, $S^2=I+\delta\Pi$. Both transforms take $O(g)$ work. Require $\max|\eta_i|\le T/4$ and $B(1+2\alpha)T/\sqrt g\le1/2$. In particular $\|x_b\|_\infty\le 2T$.

For $B_a$ from (5), the conjugate at $w_a v$ is the Bernoulli relative entropy at $p_a+w_a v$ relative to $p_a$, by direct optimization. For $|v|\le1/2$,
$$
 B_a^*(w_a v)\le w_a v^2/2-A'''(t_a)v^3/6+K_*v^4.
$$
Indeed the second derivative of the entropy as a function of its first probability $r$ is $1/r+1/(1-r)$, the fourth is $2/r^3+2/(1-r)^3$, and the third at $p_a$ times $w_a^3$ is $-A'''(t_a)$. Use the maximum over rectangles of $w_a^4[2/(p_a/2)^3+2/((1-p_a)/2)^3]/24$ for $K_*$. Fenchel's inequality tested at $w_a u_a(x_b)$ now bounds the base sum in (5) by
$$
 \tfrac12\|x-x_b\|^2+\sqrt g\, C(m(x_b))+K_*\sum_{\mathcal E}u_a(x_b)^4.
$$
Here $\sum w_a u_a(x-x_b)^2\le\|x-x_b\|^2$ by whitening. For the holes use $|B_a'|\le1$ and $B_a(v)\le v^2/8$, giving an additional
$$
 \tfrac18\sum_{\mathcal M}u_a(x_b)^2+\sum_{\mathcal M}|u_a(St)|.
$$
The last sum is at most $D_0\|t\|_1/\sqrt g$ with $D_0=BD_{\mathcal M}(1+\alpha)$. Subtracting $\delta\|\Pi(y-\eta)\|^2/2$ from the quadratic, to account for $q(x)/q(y)$, gives exactly
$$
 \tfrac12\|t\|^2-\tfrac\delta2\|\Pi(b^*-\eta)\|^2
       -\delta\langle \Pi(b^*-\eta),t\rangle . \tag{8}
$$
The last term is bounded above by $2\delta T\|t\|_1$.

In $C(m(b^*))$ freeze just the first moments at $\mu_1$, calling the result $C_{\rm fr}$. Let $d_k'=\bar b^*_k-\bar\eta_k$, $U=1+\sum (b_i^*)^2/g$, $W=1+\sum (b_i^*)^4/g$. Then
$$
 |C(m(x_b))-C_{\rm fr}|\le K_c\|d'\|_2 U .
$$
To verify and compute $K_c$, substitute $x_{b,i}=b_i^*+\alpha d'_k$ into the three types of cubic terms, writing $\bar b_k^*=\mu_{k1}+d'_k$. In the difference every monomial contains a $d'_k$. After removing one such factor, only constants, up to two first-moment deviations or a single second moment remain. With $\nu=n_*/g$, $H_1=\nu^{-1/2}+\max|\mu_{k1}|$, we have $|d_k'|\le H_1\sqrt U$, $m_{k2}(b^*)\le U/\nu$. Take the absolute coefficient sum of the expanded difference times $\max(1,H_1,H_1^2,1/\nu)$. Hence
$$
 \sqrt g\,K_c\|d'\|_2 U
 \le \tfrac\delta2\sum_k n_k(d'_k)^2+\frac{K_c^2(1+n/g)}{2\delta\nu}W .
$$
The first term cancels the negative square in (8). This avoids a cost proportional to $\sqrt g$ from replacing every signed cube by its absolute value.

The fourth- and second-power remainders at $x_b$ are at most a computable constant times $W$. For example for $r=2,4$,
$$
 g^{-1}\sum |x_{b,i}|^r\le
 3^{r-1}[(1+\alpha^r)(1+n/g)+\alpha^r g^{-1}\sum |\eta_i|^r]W=:M_r W,
$$
by Jensen for $\Pi$. Take
$$
 C_1=\frac{K_c^2(1+n/g)}{2\delta\nu}
 +K_* B^4 (D_{\mathcal E}/g)M_4+B^2 D_{\mathcal M}M_2/8,\quad
 C_0=C_1+|V(\mu)|+|J(\mu)|,\quad \gamma=2\delta T+D_0/\sqrt g .
$$
Since freezing leaves an affine polynomial in second and third moments, define for $i$ in group $k$
$$
 r_i(v)=\frac{\sqrt g}{n_k}\sum_{j=2,3}\partial_{kj}C(\mu)(v^j-E_Q x_i^j)
                  +C_1 v^4/g .
$$
We have proved the pointwise density bound
$$
 q(x(y))e^{F(x(y))}J_S
 \le J_S e^{f_0+C_0}\prod_i q_i(y_i)\exp\{r_i(b_i^*)+t_i^2/2+\gamma |t_i|\}. \tag{9}
$$
Require $D_0/\sqrt g\le T/8$. The scalar tails on side $\sigma=\pm1$ in (9) then have rates $T-\sigma\eta_i-\gamma\ge3T/8$. All tests so far hold eventually under (4).

## 5. Turn the bound into a proposal of nearly the right mass

Use the positive polynomial
$$
 P(t)=1+t+t^2/2+t^3/6+t^4=(1+t/2)^2+t^2(1/4+t/6+t^2).
$$
It is bounded below by a strictly positive constant, $P(t)\ge e^t$ for $t\le1$ by Taylor's theorem, and $\log P(t)\le t+C t^4$ on the whole line by expansion at zero and continuity away from zero.

**Main component in $x$.** Define $h_i$ by linearizing only the base polynomial. For $i$ in group $k$ put
$$
 h_i(v)=\frac1{n_k}\sum_{j=1}^4
 \partial_{kj}(\sqrt g\,C+V)(\mu)(v^j-E_Q x_i^j)+b_i(v),
 \qquad b_i(v)=K_b g^{-3/2}(1+v^6)
$$
in the general case and $b_i=0$ in the improved zero-anchor case. Set
$$
 H_0(x)=f_0+\sum_i h_i(x_i),\qquad M(x)=e^{f_0}\prod_i q_i(x_i)P(h_i(x_i)).
$$
Require $h_i(v)\le1$ for $|v|\le2T$ and $r_i(v)\le1$ for $|v|\le T$. Certify by summing absolute coefficients times the corresponding radius powers. These finite tests eventually succeed, because the order $g^{-1/2}$ terms have degree at most three, the quartic terms have order $g^{-1}$ and $T=g^{1/16}$. On $\max |y_i|\le T$, $M(x(y))\ge q(x(y))e^{H_0(x(y))}$.

**Additional mass on the central box.** Form the polynomial
$$
 R=\Phi(s(x(y)))-f_0-
       \nabla(\sqrt g\,C+V)(\mu)^\top(m(x(y))-\mu_m).
$$
It is a polynomial in $\Delta=z(y)-\mu_z$. To see this, every transformed coordinate is $y_i+\alpha(\bar y_k-\bar\eta_k)$, so group powers transform by binomial expansion and the pair statistics by the same shifts of the endpoints. All fourth moments cancel exactly. At $\Delta=0$ all shifts vanish and $R=0$. Linear terms arise only from $J$. Their absolute coefficient sum $a_1$ is $O(1)$ and is zero without holes. The sum $a_2$ for degrees at least two is $O(\sqrt g)$, or $O(1)$ in the improved case. These two sums are computable by fixed-size polynomial arithmetic.

By (7), $F-H_0\le R$. Put $K_2=1+a_1/(2\sqrt g\,\varepsilon)+a_2/(g\varepsilon)=O(1)$. Then
$$
 (1-e^{H_0-F})_+\le \min(1,R_+)
 \le K_2\varepsilon(1+g\|\Delta\|_2^2). \tag{10}
$$
Indeed when $\|\Delta\|_2\le1$, use $a_1\|\Delta\|_2+a_2\|\Delta\|_2^2$ and $2\sqrt g\|\Delta\|_2\le 1+g\|\Delta\|_2^2$. Outside this range the right side is at least one. Define $G_i(v)=q_i(v)P(r_i(v))$ and
$$
 N(y)=J_S e^{f_0+C_0} K_2\varepsilon
        (1+g\|z(y)-\mu_z\|_2^2)\prod_i G_i(y_i).
$$
On the central box, (9) and (10) imply $q(x)e^{F(x)}J_S\le M(x)J_S+N(y)$. The use of $N$ on the entire space avoids conditional simulation on this box.

**Outside the box.** Define $T_i(v)$ to be zero for $|v|\le T$ and on $\sigma v>T$ set
$$
 T_i(v)=q_i(\sigma T)e^{r_i(\sigma T)}
     \exp[-(T-\sigma\eta_i-\gamma)(|v|-T)] .
$$
Let
$$
 L(y)=J_S e^{f_0+C_0}\sum_i T_i(y_i)\prod_{j\ne i}(G_j(y_j)+T_j(y_j)).
$$
If any coordinate is outside, take its summand. It dominates (9), since each other coordinate factor bounds the corresponding factor there. In particular no Gaussian truncation probability is needed.

**Algorithm.** The unnormalized proposal in $x$ is
$$
 W_*(x)=M(x)+[N(y)+L(y)]/J_S,\qquad y=\eta+S^{-1}(x-\eta).
$$
Draw a component in proportion to its integral in its **own** coordinates. If it is $N$ or $L$, change variables to $x(y)$. Accept with probability $q(x)e^{F(x)}/W_*(x)$. Use the full mixture in the denominator even if the sampled label is known. The inequality above is global, so this is ordinary exact rejection with no clipping of likelihood ratios. Restart independently on failure. If a finite test fails, prior rejection remains valid without the theorem's efficiency guarantee. All finite tests are sufficient, and their failure need not indicate an inaccurate approximation.

## 6. Exact simulation of the components

All integrals and sampling steps below use real arithmetic, independent standard normal, uniform and exponential draws, and the usual elementary functions. This is the same idealization as for the original sampler.

1. For a nonnegative polynomial of fixed degree in one or two independent Gaussian coordinates times their density, shift to standard normals and integrate termwise. To sample, replace each monomial coefficient by its absolute value and each monomial by the product of its absolute powers. Select the resulting term by its known mass. For a factor $|v|^j\phi(v)$ take an independent fair sign times the Euclidean norm of $j+1$ standard normals. Its integral is obtained from the absolute Gaussian moments $b_0=1$, $b_1=\sqrt{2/\pi}$, $b_{j+2}=(j+1)b_j$. Accept by the polynomial divided by the absolute sum. The cost is uniformly bounded in the coefficients. Indeed the integral of the absolute polynomial and the weighted sum of absolute coefficients are norms on the same fixed-dimensional polynomial space. On the compact unit sphere of the second, the first is continuous and never zero. For nonnegative polynomials the first is the desired integral. Omit zero-mass choices.
2. This gives independent coordinates for $M$ and $\prod G_i$. For $L$, compute all scalar masses and their product, and weight the forced index by $\int T_i/\int(G_i+T_i)$. Draw that coordinate from its two exponential tails and the rest independently from their scalar mixtures. One product and a sum of ratios also evaluate $L(y)$ in $O(g)$.
3. For $N$, normalize $\prod G_i$ temporarily to a product probability $\mathcal G$. Split the weight into $1$ and one summand per statistic $g(z_j-\mu_{z,j})^2$. Each statistic is a sum of functions of **disjoint blocks** of one or two coordinates. For a pair statistic this is precisely where matching colors are used. For one block list write $z_j-\mu_{z,j}=\sum_b f_b$ after including the constant in one term. Under $\mathcal G$, the integral of this square is $(\sum E f_b)^2+\sum\operatorname{Var}(f_b)$. This determines the mixture weights. In a selected square component draw blocks in sequence. Conditional on the past, weight the next block's product law by
$$
 \left(\sum_{\rm past} f_b+f_{\rm next}+\sum_{\rm future}E f_b\right)^2
                  +\sum_{\rm future}\operatorname{Var}(f_b).
$$
This is the conditional integral over all later blocks. It is a nonnegative polynomial and step 1 applies. Update the two remaining totals in constant time. Unused coordinates retain their independent law. A zero conditioning mass occurs only on a null history. This proves exact sampling, including normalization, in $O(g)$ expected work and $O(g)$ space. No integration oracle is being assumed.

## 7. Acceptance, likelihood evaluations and total work

Write $\mathcal P$ for either normalized product, $M/\int M$ or $\mathcal G$, and $a_i=h_i$ or $r_i$ respectively. All estimates below are uniform along sequences satisfying (4).

* Each $a_i$ is a centered polynomial through degree three with coefficients $O(g^{-1/2})$, plus terms through degree four of order $g^{-1}$ and possibly degree six of order $g^{-3/2}$, allowing the explicit centering constants. Thus $\sum E_Q a_i=O(1)$ and $\sum E_Q a_i^2=O(1)$ by the average sixth moment and the maximum bound for higher powers. For any fixed $p$, $\max_i\|a_i\|_{p,Q}=O(g^{-1/2}(1+\log^3 g))$. Hence $\sum E_Q(P(a_i)-1)^2=O(1)$ and $\prod E_Q P(a_i)=e^{O(1)}$ by expanding $\log(1+t)$ at zero with summed squares bounded. The one-coordinate density ratios against $Q_i$ have bounded fixed moments and their squared $L^2(Q_i)$ distances from one sum to $O(1)$. It follows that $E_{\mathcal P}|x_i|^r=O_r(1+|\eta_i|^r)$ for each fixed $r$. The same notation applies to $y$ under $\mathcal G$.
* For every statistic in $z$, $E_{\mathcal P}|z_j-\mu_{z,j}|^2=O(1/g)$. Its variance is a sum over independent blocks with coefficients $O(1/g)$, using the bounded average sixth moment. For the bias, the sum of squared $L^2$ distances of block density ratios from one is $O(1)$ by independence and block size at most two. Cauchy–Schwarz against the centered block polynomials bounds the absolute bias by $O(1/\sqrt g)$. For any fixed even $p\ge4$, the $p$th absolute moment of $z_j-\mu_{z,j}$ is $O_p(g^{-p/2}(1+\log^{c_p}g))$ for some fixed $c_p$. Expand the centered independent block sum. Every surviving index occurs at least twice, leaving $O_p(g^{p/2})$ terms before division by $g^p$. Add the bias bound. This proves $\int N=O(\varepsilon e^{f_0})$. The tails have masses $O(e^{-cT^2})$ and the scalar $G_i$ masses are bounded below. Thus $\int L=e^{f_0}O(g e^{-cT^2})$.
* Let $\mathcal P=M/\int M$ for this paragraph. With **untransformed** $x$, the remainder $\Phi(s(x))-f_0-\nabla(\sqrt g\,C+V)(\mu)^\top(m(x)-\mu_m)$ has the same degree bounds as $R$ in §5, now in $z(x)-\mu_z$. Its expected absolute value is $O(\varepsilon)$ by the preceding estimates. Degree two uses the second moment without a logarithmic loss. For degree three use Cauchy–Schwarz with moments two and four. The mean error bound in (7) and the mean of $\sum b_i$ are $O(\varepsilon)$ as well. Finally $\sum E_{\mathcal P}|h_i|^4=O((1+\log^{12}g)/g)=O(g^{-1/2})$, and in the improved case the cubic is absent and the bound is $O((1+\log^{12}g)/g^3)=O(1/g)$. Therefore, with $Z=\int q e^F$,
$$
 \frac Z{\int M}
 =E_{\mathcal P}\exp\left(F-f_0-\sum_i\log P(h_i)\right)
 \ge \exp(-O(\varepsilon)).
$$
Use Jensen and $\log P(t)\le t+C t^4$. Since $\int M=e^{f_0+O(1)}$, the ratio $Z/\int W_*$ is between $1-O(\varepsilon)$ and one. The argument does not require $f_0$ itself to be bounded.

**Exact decision at linear expected cost.** For the base part of (5), expand $A$ through degree five and bound the absolute error by $L_6\sum_{\mathcal E}u_a^6/720$ on the entire line. Compute the third through sixth powers rectangle by rectangle by binomial sums in $O(g)$, including the sign of the fifth-power term. Add the holes in (5) exactly in $O(g)$. For a fresh uniform $U$, compare $\log U+\log W_*(x)-\log q(x)$ to this interval. Use all cells only if unresolved, or always for a proposal generated by $L$.

Under $M/\int M$ the mean of $g^{-1}\sum |x_i|^6$ is bounded. For the unnormalized $N$ term divided by $\int W_*$ use Cauchy–Schwarz under $\mathcal G$. The $L^2$ norm of $1+g\|\Delta\|^2$ grows at most as a fixed power of $\log g$ by the fourth moments just proved. The $L^2$ norm of $g^{-1}\sum |x_i(y)|^6$ does too, by (4), the scalar moment bounds and Jensen for group means. The factor $\varepsilon$ absorbs both powers. Hence the total contribution of these two components to expected interval width is $O(1/g)$ by (6) and the bound using $D_{\mathcal E}$. The $L$ label has probability smaller than any inverse power of $g$. As in §1.3, the bounded density of $\log U$ and independent restarts prove $O(g)$ expected cost per successful vector, including scalar failures, $O(g^2)$ exact evaluations when needed and the final transformation. A high outer acceptance does not imply a small wall-clock constant.

## 7.1 Any fixed polynomial rate for rejection

**Stronger theorem.** Under exactly the assumptions of §3, for **each fixed integer $r\ge1$** there is an exact sampler with outer rejection probability $O_r(g^{-r})$ and probability of a full likelihood evaluation $O_r(g^{-r})$ per vector attempt. Its setup after the margins, space and expected work per draw are still $O_r(g)$. This result allows the bounded-degree holes and nonzero anchors simultaneously. It is a family of fixed-order results. No uniformity as $r$ grows is asserted. The construction in §§5–7 has much lower algebraic complexity.

The idea is to keep a positive polynomial of the entire residual in the main proposal. Only the region where this residual exceeds one needs an additional central envelope. A fixed power of the residual pays for that region. The main obstacle is integrating and sampling such polynomials without revisiting all coordinates after every scalar draw.

### A conditional integration lemma

Take a product of scalar Gaussian densities times fixed-degree nonnegative univariate polynomials, with known normalizations. Form a fixed-dimensional vector $A_0$ of sums of local polynomials of bounded degree. Each summand uses one or two coordinates, with each coordinate in only a bounded number of summands. Let $U_0$ be a polynomial of fixed degree $b$ in these sums whose value is everywhere nonnegative. Then the mass and an exact draw from this product weighted by $U_0(A_0)$ cost $O(g)$ for $O(g)$ coordinates, in expectation for the draw. Skip a component of zero mass.

Here is a proof including the updates needed for linear time. Compute moments through degree $b$ as coefficients of the **formal** series $E\exp(t^\top A_0)$ truncated at that degree. No moment generating function need exist away from zero. Keep the coefficients of its formal logarithm. The order-$j$ derivatives of this log at zero are joint cumulants. By expanding the sum in the exponent using distinct variables for local summands and then substituting the corresponding components of $t$, each derivative is a sum over ordered $j$-tuples of local summands with repetitions allowed. A tuple contributes zero if the graph joining overlapping supports on it is disconnected. In fact restricting to those summands makes the series factor across independent components and the log splits additively. Each remaining contribution uses moments of at most $2b$ scalar variables, evaluated by polynomial multiplication and Gaussian moments in bounded work. This is the usual connected-cumulant argument. See [Féray, §2](https://arxiv.org/pdf/1605.03836#page=7) for background.

There are only $O_b(g)$ connected tuples. Starting at the first summand all others lie within distance $b$ in a graph of bounded degree. Enumerate ordered choices in that neighborhood and test connectivity, retaining multiplicities. Only $O_b(1)$ tuples touch any specified coordinate. When setting the next coordinate to a symbolic value, subtract the old contributions of just those tuples and recompute them with that coordinate fixed. Retain the original graph even when a support shrinks. All other contributions are unchanged under the remaining **base product measure**. Exponentiate the updated truncated log to recover the needed moments, now polynomials of bounded degree in the symbolic value. This gives the conditional integral of $U_0$ over future coordinates, also a nonnegative polynomial. Multiply by the current scalar factor and use §6 step 1. Substitute the sampled value in the updates and continue. The dimension, truncation degree, local degrees and graph degree are fixed, so the updates and scalar simulation have bounded expected work per step. This argument integrates against the base product with past values fixed, exactly the conditional factor required for a draw from the weighted law.

### Construction and proof

Take $D_*=2r+6$, $k=r+2$ and let
$$
 P_k(t)=\sum_{j=0}^{2k-1}t^j/j!+3t^{2k}/(2k)! .
$$
For $t\le1$ it dominates $e^t$ by Taylor's theorem. For positive $t$ all coefficients are positive. Thus $P_k$ has a strictly positive minimum, and $\log P_k(t)\le t+C_k |t|^{2k}$ on the line. Let $\widehat F$ be the polynomial in (5) with every $B_a$ expanded through degree $D_*-1$, **plus** $L_{D_*}\sum_{\mathcal E}u_a^{D_*}/(D_*)!$. Since the hole terms cancel the corresponding $B_a$ terms, Taylor's theorem yields
$$
 0\le \widehat F-F\le 2L_{D_*}\sum_{\mathcal E}u_a^{D_*}/(D_*)! =: w_*(x). \tag{11}
$$
Keep the same $f_0$ and use only the linearized cubic for the independent tilts. For $i$ in group $h$ define
$$
 a_i(v)=\frac{\sqrt g}{n_h}\sum_{j=1}^3 \partial_{hj} C(\mu)(v^j-E_Q x_i^j),
 \qquad R_*(x)=\widehat F(x)-f_0-\sum_i a_i(x_i).
$$
Replace $M,N$ in §5 by
$$
 M_r(x)=e^{f_0}P_k(R_*(x))\prod_i q_i(x_i)P_k(a_i(x_i)),
 \qquad N_r(y)=J_S e^{f_0+C_0}R_*(x(y))^{2k}\prod_i G_i(y_i).
$$
Keep $L(y)$, $G_i$ and §4 unchanged. Replace the test on $h_i$ by $a_i(v)\le1$ on $|v|\le2T$, certified in the same way. On the central box in $y$, if $R_*\le1$ then $M_r$ dominates the target by (11). If $R_*>1$ then $N_r$ suffices by (9) with its Jacobian. Outside, $L$ suffices. Use the same mixture procedure and test against the interval $[\widehat F-w_*,\widehat F]$.

To apply the lemma, include singleton group powers through $D_*$ and all pair powers $y_i^a y_j^b$ with $a+b\le D_*$ summed over each rectangle's deletions. The bounded-degree condition applies to these **local summands**. Base rectangle powers are products of sums by (6). The transformation $x(y)$ just shifts each group by a first-moment polynomial, so the expanded expressions still use only this fixed list. The term $\sum_i a_i(x_i)$ uses group sums and constants. Consequently both residual weights are fixed-degree polynomials in the listed aggregates, nonnegative on every input, and admit the claimed conditional integration. This step avoids an $O(g^2)$ sequence of repeated integrations.

For the rates use either normalized base product $\prod q_i P_k(a_i)$ or $\mathcal G$. The former has mass $e^{O_r(1)}$ before normalization by the same argument as §7, since $\sum E_Q a_i=0$, $\sum E_Q a_i^2=O(1)$ and higher terms are controlled by the maximum bound. In the following estimates $(\log g)^{O(1)}$ permits constants depending on the fixed orders. For every fixed $p\ge1$,
$$
 \|R_*(x)\|_p,\ \|R_*(x(y))\|_p
       \le g^{-1/2}(\log g)^{O(1)},\qquad
 \|w_*\|_p\le g^{-r-1}(\log g)^{O(1)}
$$
under their respective base products, with the last bound valid in both coordinates. Indeed fixed-order empirical group moments and matching statistics differ from their $Q$ expectations by $O(g^{-1/2}(\log g)^{O(1)})$ in each fixed norm by the independent-block and bias arguments of §7. This includes fourth moments, where logarithmic losses are now harmless. Group shifts preserve these bounds by binomial expansion and Hölder. The residual of the cubic after linearization has at least two such deviations times $\sqrt g$. The quartic and hole quadratic have had their constants removed. Higher base powers of order $j\ge5$ cost $g^{2-j/2}(\log g)^{O(1)}$ in norm by the bound in §3.2 and Minkowski. Higher hole powers $j\ge3$ cost $g^{1-j/2}(\log g)^{O(1)}$. This also proves the last estimate by the choice of $D_*$.

It follows that $\int N_r/e^{f_0}=O_r(g^{-r})$, the same is true of $L$, and $\int M_r=e^{f_0+O_r(1)}$. The normalized extra factor $P_k(R_*)/E P_k(R_*)$ has bounded second moment under the first base product. Under normalized $M_r$, Cauchy–Schwarz thus bounds the mean of
$$
 w_*+C_k |R_*|^{2k}+C_k\sum_i |a_i|^{2k}
$$
by $O_r((g^{-r-1}+g^{-k}+g^{1-k})(\log g)^{O(1)})=O_r(g^{-r})$. This expression bounds $\log(M_r/(q e^F))$ above. Jensen as in §7 proves the rejection rate. The expected width test on $M_r$ has the same bound, and the other labels already have probability $O_r(g^{-r})$. Even evaluating all cells on those labels gives $O_r(g)$ expected work.

One implication is that $m$ independent outer attempts with arbitrary fallback if any fails have joint TV at most $O_r(mg^{-r})$ from $m$ exact posterior draws by coupling to independent restarts. These attempts use non-Gaussian candidates, scalar rejection and random work. They say nothing about selecting unchanged iid Gaussian vectors from a fixed pool. The constants for even modest $r$ can be enormous, especially in the cumulant enumeration. The arbitrary-order result is a complexity theorem. Its practical value is untested.

## 8. When the hypotheses hold and what setup costs

Here is a frequentist good-set result for the **conditional** cost theorem. Fix a base mask consisting of a fixed number of known row and column strata with complete or empty rectangles and the bounded-degree holes as above. Within each stratum let the true effects be within $C/\sqrt g$ of finitely many bounded levels, separated within the stratum by a positive constant. Each resulting group has size at least a constant times $g$. True effects need not be equal within a group. The observations are conditionally independent at these logits. No group labels or numerical levels beyond the exposure strata are required by the following construction.

1. Stream the data to obtain individual success counts $Y_i$ and the deletion list. Within each stratum sort counts and split at adjacent gaps larger than $g^{3/4}$. Counting sort takes $O(g)$ on the margins since they are integers in $[0,n]$. Members of one true group have expected counts differing by $O(\sqrt g+d)$, from bounded logistic derivative and the deleted cells. Between distinct levels in one stratum the expected gap is $\Omega(g)$ since the same base neighbors are present and the logistic derivative is bounded below on the true compact interval. A union bound using bounded independent summands gives maximum noise $O(\sqrt{g\log g})$ with probability tending to one. Thus the groups are recovered on that event. A complete stratum on each side and two fixed separated levels of either sign already give nonvanishing heterogeneous logits.
2. Use only the margins to find an anchor. Write $v_{kl}'=e_k+e_l$ in group coordinates and $Y_k^+=\sum_{i\in k}Y_i$. From zero take $g$ gradient steps of length $1/L$ on
$$
 \mathcal L(a)=g^{-2}\left[\sum_{k\sim l}n_kn_l A(a_k+a_l)-\sum_k Y_k^+ a_k\right],
 \qquad L=1+\sum_{k\sim l} n_kn_l/(2g^2).
$$
Use the final group values as $c$. This auxiliary fit counts holes as zeros. Formula (5) corrects the actual target exactly. The objective gradient lies in the span of the $v_{kl}'$ since the response totals are sums over observed edges. Project the vector of true levels onto that span to get $a_*$, preserving all base sums. Its gradient has norm $O(g^{-1/2})$ with probability tending to one. The deterministic bias comes from $O(g^{-1/2})$ local shifts and $O(g)$ holes. For each group the random total has variance $O(g^2)$, so Chebyshev at scale $g^{3/2}$ suffices. These arguments can be made for the fixed true groups and intersected with successful recovery.

   The Hessian is bounded above by $LI$. On the ball of radius $\|a_*\|+1$ about $a_*$, restricted to the span, it is bounded below by $\kappa I$ for a fixed $\kappa>0$. Indeed the weights there are bounded below and the fixed vectors span this subspace with positive group proportions. The integrated Hessian on a segment gives
$$
 \|a_{\rm next}-a_*\|\le(1-\kappa/L)\|a-a_*\|+\|\nabla\mathcal L(a_*)\|/L .
$$
For large $g$ this stays inside the ball by induction. After $g$ steps the error is $O(g^{-1/2})$. Fixed dimension gives $O(g)$ work without any convergence oracle or unknown stopping threshold. In particular every fitted base logit differs from its true value by $O(g^{-1/2})$.
3. To verify (4), write the observed score at this center as the sum of centered individual counts and biases of size $O(\sqrt g)$ per coordinate. After dividing the noise by $\sqrt g$ its tails are uniformly subgaussian by the bounded-summand moment generating function bound. Specifically each centered Bernoulli has log moment generating function bounded by $t^2/8$, by bounding its tilted variance by $1/4$ and integrating twice. Use independence within each side and bounded twelfth moments for a bounded empirical sixth moment with high probability. The maximum is $O(\sqrt{\log g})$. The contrast scales of $D^\top$ are $O(g^{-1/2})$. For the group-constant part the direct bound is
$$
 \|D^\top X_o^\top(y-p_o)\|
 \le (\min w_a)^{-1/2}\|y-p_o\|.
$$
For a sharper estimate, separate the group projection of the centered noise before applying $D^\top$. Each group total of noise is $O(g^{3/2})$ on the event in step 2, which alone is too weak when $\|D_m\|=1$. Instead write the totals as sums over rectangles. Each centered rectangle total $R_{kl}$ is $O(g^{3/2})$ with high probability by the same variance bound. In orthonormal mean coordinates its contribution after whitening is $R_{kl}D_m^\top v_{kl}$, of norm $O(\sqrt g)$ by §3.1. The deterministic biases admit the same rectangle bound. Also $\|D^\top c\|\le\|c\|=O(\sqrt g)$. Spreading these mean coordinates over their groups gives $O(1)$ per entry. This proves (4) without conditioning independent noise on a successful fit.

All bounds hold on a single sequence of good sets of probability tending to one. The raw read costs $O(g^2)$ and can stream into $O(g)$ working memory for a row-major array with its mask. A supplied compact mask and margins suffice for the rest. The bound assumes the coarse exposure strata and the bounded deletion list are supplied or readable directly from the mask. It does not charge a search over arbitrary partitions of an unknown design. Unexpectedly many fitted groups can be handled by switching to prior rejection, or by retaining the calculation with its full group-dependent cost. Nothing here bounds a mean over bad datasets. The improved $O(1/g)$ rate uses a deliberate zero anchor when (4) holds, including the original fair or local examples. The group fit need not return exactly zero.

## 9. Priority, competitors and publication risk

The literature comparison is scoped to primary accounts of iid GLM simulation, exact rejection in structured models, crossed-effects inference, Taylor-based likelihood savings and sampling from factored positive densities. It cannot certify priority.

* [Nygren and Nygren, JASA 2006, *Likelihood Subgradient Densities*](https://www.jstor.org/stable/27590791) is direct prior art for rejection envelopes for Bayesian logit models. [Nygren's implementation account, §§5–7](https://cran.r-project.org/web/packages/glmbayes/vignettes/Chapter-A05.html) describes Gaussian standardization and grids with up to three points per coordinate. The opportunity here is a high-dimensional cost theorem for a specific coupled design. The narrower claim concerns the simultaneous exactness, rejection rate and arithmetic complexity for crossed effects.
* The source's affine-envelope comparison in §7.4 is sound for the class it defines. On $\|Rx\|_\infty\le1$ each affine gap after restoring a common prior quadratic has curvature at least $c>0$ on $2g-2$ contrasts, since the likelihood curvature dominates $\operatorname{sech}^2(1)R^\top R$ there and any moved prior curvature is positive semidefinite. Two points of gap at most $a$ are within projected distance $\sqrt{8a/c}$ by the midpoint inequality. The Gaussian probability of such a projected set is at most $(8ea/(c(2g-2)))^{(2g-2)/2}$ by ball volume and the maximum Gaussian density. For at most $\exp(Cg)$ global planes take $a=c_C g$ sufficiently small. A union bound and §1.3, which gives $\mathrm{KL}(Q\Vert P)=O(1/g)$, leave posterior probability tending to one with every gap at least $a$. Integrating the envelope gives acceptance at most $(1+o(1))e^{-a}$. This covers globally valid planes with the specified common prior quadratic. It does not rule out region-specific curvature bounds or nonlinear envelopes.
* [Braun and Damien, §§2–3](https://arxiv.org/pdf/1401.8236#page=6) explicitly discuss an empirical auxiliary distribution for scalable direct draws. [Bhattacharya, §2](https://arxiv.org/pdf/2107.05956#page=4) discusses Monte Carlo estimation of shell masses. The construction here requires neither estimated mixing masses nor a parallel preprocessing limit. [Chan, 2026 preprint, Theorems 1–2](https://arxiv.org/pdf/2608.21619) gives exact independent rejection draws and nonvanishing acceptance under grid refinement in scalar state-space smoothing. Dimension-stable rejection in a structured posterior already has serious precedents.
* [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) address the same logistic crossing with backfitting and penalized iteratively reweighted least squares. [Papaspiliopoulos, Stumpf-Fétizon and Zanella, §2](https://arxiv.org/pdf/2103.10875#page=5) develop scalable Gibbs and local-centering updates for crossed models. [Polson, Scott and Windle, Theorem 1](https://arxiv.org/pdf/1205.0310#page=7) give the Pólya–Gamma representation and a Gaussian full conditional. These approaches cover settings much broader than the one proved here. The usual cellwise augmentation entails $\Theta(g^2)$ latent variables for one sweep on this dense family. That count is not a lower bound for all implementations or a comparison of actual running times.
* [Gilks and Wild](https://academic.oup.com/jrsssc/article/41/2/337/6990256) give an early rejection/squeeze construction. [Cornish et al.](https://proceedings.mlr.press/v97/cornish19a.html) use control variates and factorized decisions for scalable Metropolis–Hastings with an exact invariant distribution. [Katsevich](https://arxiv.org/abs/2306.07262) analyzes high-dimensional Laplace error and skew correction. [Cui and Dolgov](https://arxiv.org/abs/2007.06968) study squared factorizations and sequential transport. These are precedents for individual ideas. In §6 the squared weight is explicitly available and its conditional integrals reduce to means and variances, with global rejection correcting the final density.

* [Dabbene, Henrion and Lagoa, §8.1](https://optimization-online.org/wp-content/uploads/2015/09/5101.pdf#page=22) already use recursive conditional densities for sampling a multivariate polynomial density. [Patel and Regts, §3](https://arxiv.org/pdf/1607.01167#page=9) exploit bounded degree and connected subgraphs to compute coefficients of graph polynomials. These are methodological precedents. The argument in §7.1 maintains a finite collection of moments under successive coordinate substitutions in a continuous product measure. Its use inside a globally dominating rejection mixture is the point deserving a closer priority review.

**Usefulness and scope.** The strongest potential contribution is the combination of signed cubic control, cheap correction of the linearization error, and exact independent sampling in expected work proportional to the number of effects after reading the cells. For $m\ll g$, the data pass dominates. For moderate $g$ the exponential of $C_0$ can make the new asymptotic result unusable even when the tests pass. The original sampler has a better finite certificate here. Neither construction is an exact floating-point implementation. Fixed known variances, dense observed blocks, bounded-degree extra omissions and bounded local dispersion within finitely many levels are substantial assumptions. Ordinary iid draws of the true effects from their continuous Gaussian prior are outside that good-set argument. No distribution-free mean, worst-case complexity or claim against all exact samplers is justified.

**Decisive tests.** A violation of (9) or (10) passing the stated finite checks would refute the new sampler. An incorrect conditional integral after updating only the connected tuples in §7.1 would refute the higher-order cost argument. A sequence satisfying (4) and the mask hypotheses with unbounded $g^{1/2}$ times the rejection probability would refute the rate, even if exactness survived. For arbitrary heterogeneous continuous effects, replacing the cubic by absolute values loses the cancellation in §4 and subdividing into ever smaller groups loses the fixed-dimensional cost argument. A proof controlling both simultaneously would materially strengthen the leading-journal case.

## 10. Reproduction

Run `python3 -B -W error check.py` in this directory and compare stdout to [checks.txt](checks.txt). The standard-library checker uses integer and rational arithmetic only. It checks the original fourth-power coefficients, normalizer constants, finite bounds and fallback event count, as well as deterministic identities for the extension, including the signs of the cubic terms, mean rescaling, moment compression, square-weighted conditionals and connected cumulant updates. It does not simulate or tune a sampler, check priority or formally verify the limiting proof.

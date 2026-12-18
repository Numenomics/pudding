# Optimal orthogonal coordinates for independent blocks in the crossed logistic posterior

[Study under review, §§3–7](../blocks-review/README.md) · [Sampler](../sums/README.md) · [Baseline converse](../sums/blocks.md) · [Independent arithmetic checks](check.py) · [Output](checks.txt)

## Verdict

I find the five sections sound under the stated assumptions. The sharp coefficient $\sqrt{7/3}$ is **specific to the given coordinates**. The first new result here resolves the question at the end of the study.

**Theorem 1.** At balance, let $a_{\rm rot}$ be the supremum of exact one-attempt acceptance over every orthogonal change of the whitened coordinates, every partition into independent blocks of dimension at most $b$, and all block laws. As $b\to\infty$ and $b/g\to0$,
$$
 \boxed{\quad b(-\log a_{\rm rot})\ \longrightarrow\ \sqrt{5/3}.\quad} \tag{R}
$$
The same limit holds for $b(1-a_{\rm rot})$. A rotation through $\pi/4$ in just one plane suffices. One axis is the common mean. The other is a contrast supported on a vanishing fraction of the rows. The rotation removes the cost of the common mean interacting with the third empirical moment. The difference of the two means still costs $\sqrt{5/3}-1$ on this scale. The proof of necessity has to handle rotations that move many block means even when most individual coordinates barely move.

**Theorem 2.** For arbitrary orthogonal coordinates and one directed acyclic graph (DAG) on the output coordinates, with $m$ edges and bounded averaged sixth powers of the shifts,
$$
 -\log a\ \ge\ {1\over 1+2m/g}-O(1/g) . \tag{G}
$$
This strengthens the $g/(2\mathrm e m)$ asymptotic coefficient in the review to $g/(2m)$ when $g\ll m\ll g^2$. The new coefficient is a lower bound. At balance the chain rule applied to (R) gives an upper bound $(\sqrt{5/3}+o(1))g/m$ on the optimal cost in that regime. The two results settle the order. The exact DAG coefficient remains open.

The comparison allows arbitrary singular proposal laws. Every successful attempt must return its proposed vector unchanged. No claim concerns the computational cost of sampling an optimal block, adaptive mixtures, arbitrary linear preconditioning, or a method with additional state. The [rare-label construction](../sums/README.md#5-two-actual-proposals) is outside the graph restriction.

## 1. Reference measure and certificates

Use $g$ rows and $g$ columns of independent Bernoulli observations given independent standard normal effects. Their logits are the sums of the corresponding effects. Write $X_{ij}=e_i+e_{g+j}$ for the transposed design rows, $B=(I+X^\top X/4)^{-1/2}$ and $\theta=Bx$. Put
$$
 \eta=BX^\top(Y-1/2),\quad Q=N(\eta,I),\quad R=XB/2,\quad
 F=\sum_{ij} f((Rx)_{ij}),\qquad f(u)=u^2/2-\log\cosh u .
$$
Completing the square gives posterior $P=e^F Q/Z$, $Z=E_Q e^F<\infty$. Balance means $\eta=0$. Define
$$
 \rho^2={g+4\over 2g+4},\quad D=1-\rho,\quad r={g^2\over(g+4)^2},
 \quad \alpha=1-{1\over 2g+4},\quad t=2\alpha .
$$
Write $x=Oy$ with $O$ orthogonal. With $\mathbf1_A,\mathbf1_B$ the family indicators, let $c_\pm=(\mathbf1_A\pm\mathbf1_B)/\sqrt{2g}$, $v_\pm=O^\top c_\pm$, $e_{ij}=e_i+e_{g+j}$ and
$$
 z=z_{ij}=O^\top(e_{ij}-D(\mathbf1_A+\mathbf1_B)/g),\qquad
 (ROy)_{ij}={z^\top y\over\sqrt{g+4}}.
$$
Angle brackets average uniformly over the $g^2$ cells. Diagonalizing on the two contrast spaces and $c_\pm$ gives
$$
 \|z\|^2=t,\qquad S=g\langle zz^\top\rangle
 =I-v_-v_-^\top+(2\rho^2-1)v_+v_+^\top,\qquad 2\rho^2-1={2\over g+2}. \tag{1}
$$
In particular $\langle\|Az\|^2\rangle\le 2\|A\|_F^2/g$ for every matrix $A$, where $\|\cdot\|_F$ is Frobenius norm. Set $C_j=\sum (Rx)_{ij}^j$, $U=C_4/12=(r/12)\langle(z^\top y)^4\rangle$. Integration twice from zero of $u^2-2u^4/3\le f''(u)=\tanh^2 u\le u^2$ yields
$$
 F\ge0,\qquad U-C_6/45\le F\le U. \tag{2}
$$
For the lower derivative bound integrate $1-\tanh^2 u\ge 1-u^2$ first, and use nonnegativity when the asserted lower bound is negative.

### A one-sided test

For proposal $q$, exact acceptance at rate $a$ implies $aP\le q$. Conversely the density of $aP$ against $q$ is a valid acceptance probability. Choose $Q'=N(\xi,vI)$, $v>0$, in the $x$ coordinates. Let $W$ have the rotated $Q'$ marginals on every block. Then
$$
 -\log a\ \ge\ E_W F-K-\log Z,\qquad
 K=\|\xi-\eta\|^2/2+g(v-1-\log v). \tag{3}
$$
For $a>0$ first take $W\ll Q'$. The absolutely continuous part of the proposal has density against $Q'$ equal to the product of those of the blocks. Other terms are supported on null cylinders. Integrate the log domination inequality under $W$. The log Gaussian ratio has expectation $K$ by additivity in any orthogonal coordinates, and each log block density has expectation at most zero by Jensen. Positive parts integrate by $\log_+ u\le u$ and negative parts by the lower bound on their signed sum from domination and $F\ge0$. For singular $W$ add independent Gaussian noise by replacing $x$ with $\xi+\sqrt{1-\epsilon^2}(x-\xi)+\epsilon\sqrt v\,G$. The block marginals persist. Polynomial moments converge as $\epsilon\downarrow0$, so one can use (2) in (3). All mixed moments exist by Hölder. The same proof for DAGs is given in §6.

### Controlling the normalizer

Under $\sum|\eta_i|^6=O(g)$,
$$
 \log Z=E_Q U+O(1/g),\qquad E_Q U=rt^2/4=1+O(1/g)\quad\text{at balance}. \tag{4}
$$
Here are details since this precision matters when $b$ approaches $g$ slowly. For any vector $w$ with $\|Rw\|_\infty\le1/2$, the convex conjugate of $\log\cosh$ and the tangent inequality at $Bw$ for the quadratic give
$$
 F(x)\le \|x-w\|^2/2+U(w)+C C_6(w). \tag{5}
$$
Indeed $R^\top R+B^2=I$, and the conjugate has second derivative $1/(1-u^2)$ so its remainder after $u^2/2+u^4/12$ is $O(u^6)$ there. Constants $C$ may increase between inequalities. For $w$ obtained by clipping $x$ at $L=g^{1/4}$, $C_j(w)\le Cg^{1-j/2}\sum |w_i|^j$ for $j=4,6$ by Jensen on the two means. Thus (5) costs at most the clipping residual plus $C\sum w_i^4/g$. On the central box the second moment of this exponential is bounded by the product of $1+C E_Q x_i^4/g$ using the chord on $[0,1]$ for $w_i^4/g$. Off the box the first moment is exponentially small in $\sqrt g$. Each clipped tail has Gaussian height at $\pm L$ and exponential decay of rate $L\mp\eta_i$ after including the residual. Use $\max|\eta_i|=O(g^{1/6})$, then multiply the scalar bounds and take a union bound.

For $V=U-E_QU$, $\|V\|_4=O(g^{-1/2})$. Rotate the Gaussian noise into an independent copy through a quarter turn, integrate the directional derivative and use Jensen at the independent endpoint. The velocity is independent standard normal at each angle, so Minkowski bounds $\|V\|_4$ by $C\|\|\nabla U\|\|_4$. This suffices since $\|\nabla U\|^2\le C_6/9$ and $\|C_6\|_2=O(1/g)$ by summing Gaussian cell norms, using the averaged sixth powers of the shifts. On the box use $e^V\le1+V+V^2(1+e^V)$ and Cauchy–Schwarz. The omitted integral of $1+V$ is exponentially small. Jensen and (2) give the lower bound. This proves (4) without using a second exponential moment on the tails.

## 2. Audit of the original sharp coefficient

Use $H=(H_1,H_3/\sqrt6,H_2/\sqrt2)$ with $H_j$ the probabilists' Hermite polynomials. Write the two family averages as $A=(a,h,j)$, $B'=(d,k,l)$, and $s_\pm=(A\pm B')/\sqrt2$. Let $c=1/\sqrt6$, $\ell(u)=(u^4-3+6(u^2-1))/12$. For the original basis the expansion is
$$
 U/r=1+g^{-1}\sum_i\ell(x_i)+
 s_+^\top M_+s_++s_-^\top M_-s_-+
 O\left(\sum_{W=A,B'}(\|W\|^2/g+\|W\|^3+\|W\|^4)\right),
$$
$$
 M_+=\begin{pmatrix}0&c(\sqrt2-1)\\c(\sqrt2-1)&0\end{pmatrix}\oplus[1/2],
 \qquad
 M_-=\begin{pmatrix}-1&-c\\-c&0\end{pmatrix}\oplus[-1/2]. \tag{6}
$$
A useful derivation applies also to §3. Write $H_j(u;s)$ for the polynomial with generating function $\exp(zu-s z^2/2)$ and coefficients $H_j/j!$. Thus $u^4/12=u^2-1+H_4(u;2)/12$. The averaged square is given by (1). For $u=x_i+x_{g+j}+w$ expand the last term by multiplying the two variance-one generating functions and $\exp(zw)$. In degree at most two in the empirical statistics, for a common linear shift $w$ this contributes the two linear fourth Hermites, $jl$, and
$$
 2c\{hd+ka+w(h+k)\}.
$$
With $w=-D(a+d)$ this gives (6) including the $O(1/g)$ discrepancy in the quadratic. This calculation separates the energy of the rotated vector from the common shift in the cubic interaction.

Set $N=M_+-M_-$, $J=\operatorname{sign}N$ and $Y=(M_++M_-+|N|)/2$. The odd block of $N$ has trace one and determinant $-1/3$. Its sign is $(2N_{\rm odd}-I)/\sqrt{7/3}$, with even sign $+1$. Then $Y-M_\pm\succeq0$ and $2\operatorname{tr}Y=\sqrt{7/3}$. For Jensen one must also check $Y\succeq0$. The odd diagonal entries exceed $.045,.218$ and its off-diagonal has absolute value below $.070$, which suffices. For $G$ standard normal in dimension three the pair $(G,JG)$ attains equality in the quadratic bound by $A^\top YA+B'^\top YB'$, since $G\pm JG$ lie in the appropriate sign spaces.

For completeness the matching coupling and envelope work as follows.

* Repeatedly merge two blocks if their union fits. At most one remaining block has size at most $b/2$, so at most $4g/b+1$ remain. For each family portion of size $n$ in a block use a Gaussian driver with common part $\sqrt{n/b}\,G$ for rows and $\sqrt{n/b}\,JG$ for columns. Stack the two loadings into $T_I$ and add independent block noises of covariance $I-T_I T_I^\top$, positive since $T_I^\top T_I=(|I|/b)I$. Within the block the drivers are independent standard normals. Couple each to $n^{-1/2}\sum H(X_i)$ for iid standard normals, with root mean square error $O(n^{-1/2})$ by [Bonis, Theorem 1, (8)](https://arxiv.org/pdf/1905.13615#page=5). Its covariance is identity and fourth moment finite. Conditional sampling of the tuple given the driver preserves the exact block marginal. Each portion costs $O(1/g)$ in the full average. Consequently $(A,B')=b^{-1/2}(G,JG)$ plus a conditionally centered term of norm $O(g^{-1/2})$ in $L^2$ and an error of norm $O(1/b)$. The centered cross term vanishes. The $L^p$ norms of the averages are $O_p(b^{-1/2})$ for each fixed $p\ge2$ by summing $C_p\sqrt n/g$ over portions. These scalar moment estimates follow by expanding centered even powers. Equations (2)–(4) and (6) now give the required lower bound on the cost, with error $O(b^{-3/2}+g^{-1})$.
* For the upper bound use pure family blocks of size $b$ with one possible remainder each. Clip at $g^{1/16}$ in (5), use the two $Y$ forms, and apply Jensen to each form and each norm power over the blocks of the family. For a block of size $n$ the expected form after weighting by $n/g$ is $\operatorname{tr}Y/g$ up to exponentially small clipping errors. The three error terms sum to $O(g^{-1}+b^{-3/2})$, including the two remainders. Bound $C_6$ by $C g^{-2}\sum |x_i|^6$ on clipped variables. The nonconstant clipped log term per block has fourth norm $O(\sqrt n/g)$ and absolute value bounded by $C g^{-1}\sum_{i\in I}(1+|x_i|^{12})$ on those variables. Each scalar exponent is bounded. The chord and independence give a bounded second exponential moment. Taylor and Cauchy–Schwarz cost $O(n/g^2)$ per block in the log mass. Including the residual only in the first moment on the tails costs $O(g e^{-c_0 g^{1/8}})$ as in (5), for some $c_0>0$. Normalizing the exponential of this block-additive majorant gives the upper bound.

Thus the original statement $-\log a_b^*=\sqrt{7/3}/b+O(b^{-3/2}+1/g)$ holds with unrestricted partitions in those coordinates. The remainders do not imply that coefficient for fixed $b$.

## 3. Attainment after rotating two directions

Throughout §§3–5 assume balance, $b\to\infty$ and $b=o(g)$. Set
$$
 s=\sqrt{1+4c^2}=\sqrt{5/3},\quad \lambda=(s-1)/2,\qquad
 A_-=\begin{pmatrix}-1&-c\\-c&0\end{pmatrix}.
$$
The positive part $A_-^+$ has trace $\lambda$. We will replace the odd part of $M_+$ in (6) by zero and pay $Y_*=A_-^+\oplus[1/2]$ in each family.

### The rotation

Choose even $k_0$ with $\delta=k_0/g$ asymptotic to $\max(b^{-1/32},\sqrt{b/g})$. Split $k_0$ rows into equal sets $T_+,T_-$ and take the contrast $v$ equal to $\pm k_0^{-1/2}$ there, zero elsewhere. Use the orthogonal map
$$
 Oc_+=(c_++v)/\sqrt2,\qquad Ov=(v-c_+)/\sqrt2
$$
and identity on the complement. Work in the independent variables $y$ with $x=Oy$. Write $T$ for any of the four groups of labels, namely the positive and negative exceptional rows, ordinary rows, and all columns. Let $W_T$ be the average of $H(y_i)$ over $T$, $L_0=\sum_T\|W_T\|$. Use $A,B'$ and their components from §2 for the averages of $y$.

The shift $w_i$ added to $y_i+y_{g+j}$ in the cell numerator depends only on the group of the row. Put $\nu=v^\top y/\sqrt g$ and $u=(a+d)/\sqrt2$. Directly rotating the common and contrast coefficients gives
$$
 w_i=-a-d+\rho (u-\nu)
       +\sqrt g\,v_i\{u/\sqrt2+(1/\sqrt2-1)\nu\}. \tag{7}
$$
In particular $|\nu|\le C\sqrt\delta L_0$. Thus $w_i=-(a+d)/2+O(\sqrt\delta L_0)$ on ordinary rows and $|w_i|\le C\delta^{-1/2}L_0$ everywhere. The apparent large shift on exceptional rows requires care. Its contribution to the **square** must be retained exactly.

In fact by (1) the averaged square equals $g^{-1}\sum y_i^2-(a-d)^2/2+O(L_0^2/g)$. For the fourth Hermite in §2, condition first on the group of the row. The contribution $2c w_i(h_T+k)$ uses $h_T$ from that group and $k$ the column third Hermite average. Its difference from using $-(a+d)/2$ on all rows is bounded by $C\sqrt\delta L_0^2$, since the exceptional groups have weight $\delta$. All remaining terms beyond degree two contain at most four factors of $w_i$ or group statistics. Use $hd+ka-(a+d)(h+k)/2=-(a-d)(h-k)/2$. Writing $s_{-,o}$ for the first two components of $s_-$ gives
$$
 {U(Oy)\over r}\le 1+g^{-1}\sum\ell(y_i)+jl+
 s_{-,o}^\top A_-s_{-,o}
 +C\{\sqrt\delta L_0^2+\delta^{-2}(L_0^3+L_0^4)\}. \tag{8}
$$
Using only the ordinary-row value of $w_i$ in the square would give an incorrect extra negative quadratic. By (7) we also have
$$
 C_6(Oy)\le {C\over g}\left\{g^{-1}\sum |y_i|^6+\delta^{-3}L_0^6\right\}. \tag{9}
$$

### A global product envelope with the right cost

Each group size $N_T$ satisfies $N_T/b\to\infty$. Partition that group into $\lceil N_T/b\rceil$ blocks of sizes differing by at most one. Every size is then between $b/2$ and $b$ eventually. Clip $y$ coordinatewise at $g^{1/64}$, writing $\tilde y$ for the result. In (5) take $w=O\tilde y$. The norm of the residual is unchanged, and the clipped cell maximum is bounded by $C g^{-1/2}\delta^{-1/2}g^{1/64}=o(1)$ by (7) using only the first moments there. Thus (5) applies globally.

Bound $jl\le (j^2+l^2)/2$, and the minus form by the sum of the $A_-^+$ forms in the two families. Apply Jensen first with family weights $n/g$ to the resulting $Y_*$ forms, then with group weights $n/N_T$ to the error powers, using $L_0^p\le 4^{p-1}\sum_T\|W_T\|^p$. In detail, for a block $I$ in group $T$, size $n$, put $w_I=n^{-1}\sum_{i\in I}H(\tilde y_i)$. A log majorant is $r+\|y-\tilde y\|^2/2+\sum_I D_I$, where for sufficiently large absolute $C$,
$$
\begin{aligned}
 D_I={}&{r\over g}\sum_{i\in I}\ell(\tilde y_i)
       +{rn\over g} w_I^\top Y_* w_I
       +{C\over g^2}\sum_{i\in I}|\tilde y_i|^6\\
 &+{Cn\over N_T}\left[
 \sqrt\delta\|w_I\|^2+\delta^{-2}(\|w_I\|^3+\|w_I\|^4)
          +{\delta^{-3}\over g}\|w_I\|^6\right].
\end{aligned} \tag{10}
$$
The exponential of this majorant times $Q$ is integrable and factors on the chosen blocks. To check its mass, Gaussian clipping changes each fixed polynomial moment by $O(\exp(-c_0 g^{1/32}))$ up to harmless polynomial factors. Before clipping $Ew_Iw_I^\top=I_3/n$ and $\|w_I\|_{L^p}\le C_p/\sqrt n$ for fixed $p\ge2$. The total expectation of the second line of (10) is bounded by
$$
 C\left[{\sqrt\delta\over b}+
  \delta^{-2} b^{-3/2}+
  {\delta^{-3}\over g} b^{-3}\right]=o(1/b). \tag{11}
$$
Balancing the block sizes avoids a small leftover block with an inflated coefficient in an exceptional group. The expected first line sums to $2\operatorname{tr}Y_*/b+O(1/g)$ up to negligible tails.

For clarity, the possible amplification by $1/\delta$ in a small group also has to be controlled in the exponential moment. With the balanced sizes the fourth norm of $D_I$ is at most
$$
 C\left({\sqrt n\over g}
 +{1\over N_T}\{\sqrt\delta+\delta^{-2}n^{-1/2}+\delta^{-3}/(g n^2)\}\right)
 =O(\sqrt n/g).
$$
To deal with the residual, normalize its exponential against the product Gaussian first. The resulting product has mass before normalization $1+O(g e^{-c_0 g^{1/32}})$ by the one-dimensional exponential tails. Under the normalized law the preceding clipped moment estimates persist by the same tail calculation.

Write $L=g^{1/64}$. On clipped variables,
$$
 |D_I|\le {C\over g}\sum_{i\in I}(1+|\tilde y_i|^6)
       + C\delta^{-4}g^{-1} L^{12} n\|w_I\|^2 .
$$
For the first part use the scalar chord and independence as in §1. For the second, each component of the clipped $H$ has range at most $CL^3$. Under the normalized residual law the mean is exponentially small. The centered average has tail at most $2\exp(-c_0 n u^2/L^6)$ at distance $u$, by applying the exponential Markov bound to the independent summands. Indeed the second derivative of each log moment generating function is a tilted variance bounded by the squared range. Integrating twice and optimizing gives this tail. Since $\delta^{-4}g^{-1} L^{18}=o(1)$, integrating the three tails and applying Cauchy–Schwarz bounds $E\exp(2|D_I|)$ uniformly. This avoids an exponential loss in the small groups.

Taylor and Cauchy–Schwarz now give $\log E e^{D_I}\le ED_I+O(n/g^2)$. The log mass of the full majorant is at most $1+(1+2\lambda)/b+o(1/b)$. Equations (3)–(4) and the acceptance rule given by dividing the target by the majorant show
$$
 \limsup b(-\log a_{\rm rot})\le 1+2\lambda=s .
$$

## 4. Necessity under arbitrary rotations, first steps

Here a law in the rotated coordinates $y$ is a test in (3) if it is exactly standard Gaussian on every proposed block. All estimates below hold along arbitrary sequences of rotations and partitions. It suffices to treat a subsequence on which $-\log a=O(1/b)$, since any counterexample to the lower bound would give one. Merge blocks as in §2. Let $P_I$ project onto the merged block $I$.

### Why most original coordinates have to be local

Put $u_l=O^\top e_l$. For a matrix $A$ write $\mathcal D A=A-\sum_I P_I A P_I$. With independent fair signs $\epsilon_l$ take the centered Gaussian test of covariance
$$
 I+\tfrac12\mathcal D\left(\sum_l\epsilon_l u_lu_l^\top\right).
$$
It is positive semidefinite because the matrix inside $\mathcal D$ and its block diagonal have norm at most one. Every block has the right law. The cell variance has sign average $t$, is at most $2t$, and its squared fluctuation has sign average $\frac14\sum_l(z^\top\mathcal D(u_lu_l^\top) z)^2$. Equations (2)–(4) give
$$
 \left\langle\sum_l(z^\top\mathcal D(u_lu_l^\top) z)^2\right\rangle=O(1/b). \tag{12}
$$
This uses the Gaussian fourth moment and a uniformly bounded sixth moment of the numerators.

For $l=i$ a row, average its summand before squaring over the columns. With $p_{Il}=\|P_Iu_l\|^2$, the result is $1-\sum_I p_{Il}^2+O(g^{-1/2})$. Indeed $z=u_l+u_{g+j}+O(g^{-1/2})$ in norm and $E_j\sum_I(u_l^\top P_Iu_{g+j})^2\le 1/g$ by orthonormality. Cauchy bounds the cross term. The same holds for columns averaging over rows. Consequently
$$
 g^{-1}\sum_l(1-\max_I p_{Il})^2=O(1/b).
$$
Initially assign each original coordinate to a maximizing block. The number in excess of block capacities is at most $\sum_l(1-\max_I p_{Il})=o(g)$ since $\sum_l p_{Il}=|I|$. Reassign that many to fill the deficits. Renumber proposal coordinates accordingly. Within each block rotate the coordinates by the polar factor of the square matrix of projected assigned vectors. Its singular values $\sigma$ are at most one, and the total squared distance of these vectors to the chosen orthonormal bases, including their parts outside their blocks, is $2\sum(1-\sigma)\le2\sum(1-\sigma^2)=o(g)$. Hence, without changing the proposal class,
$$
 \|O-I\|_F^2=o(g),\qquad \langle\|z-e_{ij}\|^2\rangle=o(1). \tag{13}
$$
The second assertion follows from the first using $g\langle e_{ij}e_{ij}^\top\rangle\preceq2I$. The error in (13) is far too large to substitute directly into the unscaled quartic. It also permits a rotation of every block mean. The next construction uses (13) only on terms already of order $1/b$.

### Gaussian variables driving the test

Fix $0<\epsilon<1/4$. Split each block into its row and column portions. Keep portions $S$ of size $n_S\ge\epsilon b$ active. All others together have at most $C\epsilon g$ coordinates. Let $p$ be the number of active portions, $p=O(g/b)$. In §§4–5 the letter $S$ as a subscript denotes a portion, and the matrix in (1) is written $S_{\rm cell}$. Write $E_0$ for the $2g$ by $p$ matrix with columns $\mathbf1_S/\sqrt{n_S}$ in the **original** coordinates. Define
$$
 T=O^\top E_0,\qquad T_0=\text{the part of }T\text{ within matching blocks},\qquad
 q_S=\sigma_S\sqrt{n_S/b},\quad p_S=|q_S|,
$$
where $\sigma_S=1$ for rows and $-1$ for columns. Thus $(T_0)_{lS}=T_{lS}$ if $l,S$ belong to the same block, zero otherwise. Use $q_I$ for the vector of the $q_S$ in block $I$, and similarly for $p_I$. In particular $\|q_I\|\le1$. Introduce
$$
 D_q=\bigoplus_I q_Iq_I^\top,\quad
 d_0=\|T_0q\|^2,\quad d_1=\|T-T_0\|_F^2,\qquad
 d_0+d_1\ge\|q\|^2\ge(2-C\epsilon)g/b . \tag{14}
$$
For the first inequality use $T^\top T=I$ and $0\preceq D_q\preceq I$. Indeed $T_0$ is a direct sum of compressions of an isometry, so $T_0^\top T_0\preceq I$. We have $d_0=\operatorname{tr}(D_q T_0^\top T_0)$ and $d_1=\operatorname{tr}(I-T_0^\top T_0)$, hence $d_0+d_1-\|q\|^2=\operatorname{tr}[(I-D_q)(I-T_0^\top T_0)]\ge0$.

Choose positive $\mu,\gamma$ with
$$
 \mu^2=(1-1/s)/2,\quad \gamma^2=1-\mu^2,\qquad
 2c\mu\gamma-\mu^2=\lambda,\quad 2c\mu\ge\lambda. \tag{15}
$$
The vector $(-\mu,\gamma)$ is the unit positive-eigenvalue direction of the odd minus matrix in (6). Let $G,J$ be independent standard normal scalars, and $G'$ an independent vector of $p$ standard normals. Set
$$
 L=T-T_0+\gamma T_0 D_q,\qquad
 M=-\mu T_0 q\,G+L G',\qquad
 H_I^*=\gamma q_I G+\mu G'_I+\gamma \zeta_I,\qquad
 J_I^*=p_I J+\chi_I . \tag{16}
$$
The fresh noises $\zeta_I,\chi_I$ are centered Gaussians of covariances $I-q_Iq_I^\top,I-p_Ip_I^\top$ respectively, mutually independent over noises and blocks, independent of $G,J,G'$. In each block $H_I^*,J_I^*$ are independent standard Gaussian vectors and jointly independent of $M_I$. In particular the covariance $-\mu\gamma (T_0)_{II}q_Iq_I^\top$ cancels exactly against the part from $G'_I$. This cancellation is essential.

Write $\Sigma_I=\operatorname{Cov} M_I$, $\Sigma=\bigoplus_I\Sigma_I$ and $B_*=(I-\Sigma)^{1/2}$. Denote the two pieces of the block row of $T$ by $T_{II}$ and $T_{I,-I}$. Then
$$
 \Sigma_I=T_{I,-I}T_{I,-I}^\top+
  (\mu^2+\gamma^2\|q_I\|^2)T_{II}q_Iq_I^\top T_{II}^\top
 \preceq (TT^\top)_{II}\preceq I.
$$
Thus $\operatorname{tr}\Sigma\le p$, $\|B_*-I\|_F^2\le p$, and $\|L\|\le2$ since $L=T-T_0(I-\gamma D_q)$. In particular the Gaussian part of $M$ driven by $G'$ has bounded covariance operator even if individual block means have moved completely away from their home blocks.

### Exact Gaussian block marginals with prescribed empirical moments

In each active portion construct an exchangeable tuple $W$ of $n=n_S$ iid standard normals **in its unconditional law**, using only $(H_S^*,J_S^*)$ and fresh independent randomness. The tuple mean will be an independent $N(0,1/n)$, independent also of the drivers and all centered entries. We require
$$
 {1\over\sqrt{6n}}\sum_i H_3(W_i)=H_S^*+o_{L^2}(1),\qquad
 {1\over\sqrt{2n}}\sum_i H_2(W_i)=J_S^*+o_{L^2}(1). \tag{17}
$$
Start with the joint normal approximation for the two standardized sums as in §2, and disintegrate to obtain the tuple given the Gaussian pair. A random permutation makes the conditional law exchangeable. Subtract the tuple mean and insert a fresh independent normal mean. This preserves the iid law by Gaussian independence of mean and contrasts. The change to either standardized sum is $O(n^{-1/2})$ in $L^2$. For the cubic, expanding about the centered tuple gives terms proportional to $\sqrt n\,\bar W\,(\overline{(W-\bar W)^2}-1)$ and $\sqrt n\,\bar W^3$. The square changes by the difference of two squared means times $\sqrt n$. The ordinary multivariate central limit theorem plus uniform fourth moments would suffice for (17), by matching mass on a fine finite partition of a large cube and bounding the tails in $L^2$.

Use independent standard normals on inactive coordinates, independently of everything else. Given all Gaussian drivers in (16), use independent randomizations for every portion. The test in the rotated coordinates is
$$
                         y=M+B_* W. \tag{18}
$$
Within a block $W_I$ has the standard product law independent of $M_I$ by (16), so (18) is exactly standard Gaussian there. Conditional on the drivers its residual has independent centered portions before applying $B_*$. This proves admissibility even if the final test is singular. The distinction between independence within a block and conditional independence across portions will be used in the fourth-moment calculation.

## 5. Evaluating the test and proving the sharp lower bound

All little-oh terms in this section are for fixed $\epsilon$ followed by $\epsilon\downarrow0$. Write $\mathcal G$ for the drivers in (16), $P$ here for the direct sum of within-portion contrast projections on active portions and zero on inactive coordinates, and $P_a$ for the active coordinate projection. For a fixed cell put
$$
 m_z=z^\top M,\quad d_z=z^\top\Sigma z,\quad D_z=E m_z^2,\quad
 w=P B_* z,\qquad r_S=(B_*z)_S^\top W_S.
$$
We can include inactive portions in the $r_S$ with no contrast projection and zero conditional moment corrections. Here $r_S$ contracts the portion of the coefficient vector after applying $B_*$, so the possible mixing inside a block creates no dependence among the $r_S$ given $\mathcal G$. Then $z^\top y=m_z+\sum_S r_S$. Useful bounds are
$$
\begin{gathered}
 0\le d_z\le t,\quad \langle d_z\rangle+\langle D_z\rangle=O(1/b),
 \quad \max D_z=O(g/b),\\
 \langle\|w-P_a e_{ij}\|^2\rangle=o(1),\qquad \|w\|\le\sqrt t. \tag{19}
\end{gathered}
$$
The mean bounds use (1), $\operatorname{tr}\operatorname{Cov} M=\operatorname{tr}\Sigma\le p$ and the operator norm bound by the trace. For the last line use (13), $\|B_*-I\|_F^2\le p$ and $\|P-P_a\|_F^2=p$ with (1). Keeping $P_a$ on the sparse pair avoids any error from a large coefficient on a small inactive portion.

### Conditional moments

Let $v_S=\|(B_*z)_S\|^2$, $\Delta_S=E(r_S^2\mid\mathcal G)-v_S$, and $C_S=E(r_S^3\mid\mathcal G)$. For active portions of size $n$ we claim
$$
 \Delta_S=\sqrt{2/n}\,(J_S^*+o_{L^2}(1))\|w_S\|^2,\qquad
 C_S=\sqrt{6/n}\,(H_S^*+o_{L^2}(1))\sum_{l\in S}w_l^3 . \tag{20}
$$
These errors are uniform in the portions, since $n\ge\epsilon b$. Indeed the independent fresh mean decouples. The centered tuple has conditional second moment matrix proportional to the contrast projection, with factor $E[\sum(W_i-\bar W)^2\mid\mathcal G]/(n-1)$. For a contrast coefficient vector, its third contraction is the sum of cubed coefficients times
$$
 {n^2\over(n-1)(n-2)}
 E\left[n^{-1}\sum_i(W_i-\bar W)^3\mid\mathcal G\right].
$$
To see this, if the one-index third moment is $a_3$, the two- and three-distinct moments are $-a_3/(n-1)$ and $2a_3/[(n-1)(n-2)]$ by the zero sum. Expand the cube using the zero sum of its coefficients. Finally (17), the centering estimates there and conditional Jensen prove (20). Inactive portions have $\Delta_S=C_S=0$.

Since the $r_S$ are conditionally independent and centered, with unconditional fourth moments $3v_S^2$, expansion yields the exact identity
$$
 \begin{aligned}
 E(z^\top y)^4={}&3(t+D_z-d_z)^2+
   6\sum_{S<S'} E\Delta_S\Delta_{S'}
    +4 E\left[m_z\sum_S C_S\right] +6 E\left[m_z^2\sum_S\Delta_S\right] .
 \end{aligned} \tag{21}
$$
Here $m_z$ is Gaussian and $\sum v_S=t-d_z$. By (20), $\|\sum\Delta_S\|_2=O_\epsilon(b^{-1/2})$. The last term averaged over cells costs $O_\epsilon(b^{-3/2})$ by (19).

The sixth moment is important since $D_z$ need not be bounded pointwise. We have $E(\sum r_S)^6\le C$ uniformly. Expand conditionally, dropping singleton indices. Each remaining term of multiplicities $k_S$ is bounded after averaging by $C\prod v_S^{k_S/2}$ by Hölder and the unconditional Gaussian moments. The sum is bounded by $C(\sum v_S)^3$. Therefore
$$
 {1\over g}\left\langle E(z^\top y)^6\right\rangle
 \le {C\over g}+{C\over b}\langle D_z^2\rangle
 \le {C\over g}+{C\over b}\langle(D_z-d_z)^2\rangle+O(b^{-2}). \tag{22}
$$
Use $D_z^3\le(\max D_z)D_z^2$ and $d_z^2\le t d_z$. The positive square in (21) absorbs the square in (22) for large $b$ after applying (2), whose sixth coefficient is $r/[45(g+4)]$. Discard the remaining nonnegative square only after this step.

### Three contributions of order $1/b$

**Energy.** Since $\operatorname{Cov}M=\mu^2 T_0q q^\top T_0^\top+LL^\top$ and its trace agrees with $\operatorname{tr}\Sigma$, (1) gives
$$
 \langle D_z-d_z\rangle =
 {1\over g}\operatorname{tr}\big[(S_{\rm cell}-I)(\operatorname{Cov}M-\Sigma)\big]
 \ \ge -{\mu^2 d_0+4+2/(g+2)\over g}. \tag{23}
$$
In the negative direction charge at most $\mu^2d_0+\|L\|^2$, in the positive direction at most $(2\rho^2-1)\|\Sigma\|$. Multiplication by $rt/2$ gives the contribution from the linear term in the first square of (21).

**Second empirical moment.** Distinct $J_S^*$ in the same block are independent, and across blocks have covariance $\sqrt{n_S n_{S'}}/b$. By (20) and $\sum\|w_S\|^2\le t$,
$$
 \sum_{S<S'} E\Delta_S\Delta_{S'}
 = {2\over b}\sum_{\substack{S<S'\\ I(S)\ne I(S')}}\|w_S\|^2\|w_{S'}\|^2+o(1/b).
$$
The sum on the right, before multiplication by $2/b$, has average at least $1-C\epsilon-o(1)$. For $w=P_a e_{ij}$ it counts pairs of active row and column in distinct blocks. At most $C\epsilon$ of pairs meet an inactive coordinate, and the same-block fraction is at most $b/g$. Replacing that sparse vector by $w$ costs $o(1)$ by (19) and $\sum_S|\|u_S\|^2-\|v_S\|^2|\le\|u-v\|(\|u\|+\|v\|)$. The contribution to $E U$ is at least $(1-C\epsilon-o(1))/b$.

**Third empirical moment.** In $\langle E[m_z\sum C_S]\rangle$ substitute (20) and then replace $w$ by $P_a e_{ij}$. The first error is $o(1/b)$ since $\sum|\sum_{l\in S}w_l^3|\le t^{3/2}$, $n_S\ge\epsilon b$ and $\langle D_z\rangle=O(1/b)$. For the second error use
$\sum_l |w_l^3-u_l^3|\le C\|w-u\|$ on this bounded ball and Cauchy over cells against $\sqrt{D_z}$, followed by (19). Both errors vanish on the required scale. At the sparse vector the cubic sums count endpoints of the cell in each active portion. Consequently
$$
 \left\langle E\left[m_z\sum_S C_S\right]\right\rangle
   ={\sqrt6\over g}\langle K_*,\,\operatorname{Cov}(M,H^*)\rangle_F+o(1/b),
 \qquad K_*=g\langle z e_{ij}^\top\rangle E_0 , \tag{24}
$$
where $\langle\cdot,\cdot\rangle_F$ is the matrix inner product. From (16),
$$
 \operatorname{Cov}(M,H^*)=-\mu\gamma T_0 q q^\top+\mu L.
$$
For the common term $E_0 q$ is the signed active indicator divided by $\sqrt b$. The full signed indicator is annihilated by every $e_{ij}^\top$, and $\|g\langle z e_{ij}^\top\rangle\|\le2$ by Cauchy and (1). Thus $\|K_*q\|\le C\sqrt{\epsilon g/b}$ and the common term costs at most $C\sqrt\epsilon\, g/b$ inside the inner product. For the other term, $K_*-T$ has rank at most two and bounded norm, since $g\langle z e_{ij}^\top\rangle$ agrees with $O^\top$ on contrasts. Its inner product with $L$ costs $O(1)$ by $\|L\|\le2$. Now
$$
 \langle T,L\rangle_F=d_1+\gamma d_0 .
$$
This is where using the private variables in (16) recovers a penalty for moving the block means. By (21) and (24) the third-moment contribution to $E U$ is at least $2c\mu(d_1+\gamma d_0)/g-C\sqrt\epsilon/b-o(1/b)$.

### Conclusion

Combining (2)–(4) and (19)–(24), with $rt/2=1+O(1/g)$, gives
$$
 -\log a\ \ge\
 {1-C\sqrt\epsilon\over b}+
 { (2c\mu\gamma-\mu^2)d_0+2c\mu d_1\over g}-o_\epsilon(1/b)
 \ \ge\ {1+2\lambda-C'\sqrt\epsilon\over b}-o_\epsilon(1/b).
$$
The last inequality uses (14)–(15). Take the lower limit for fixed $\epsilon$ and then let $\epsilon$ tend to zero. Applying this to any sequence approaching the supremum to within $o(1/b)$ in log cost proves (R) with §3. Only the matching upper bound uses a special choice of basis.

## 6. Graphs, nonzero shifts and a stronger collision bound

Use the notation of §1. A DAG proposal visits the $2g$ **output coordinates** once in topological order, with independent fresh randomness and an arbitrary Borel probability kernel for each vertex given its parents. The graph and order may depend on the input. This permits dependencies on the entire selected parent tuple. A hidden common random variable would change the class.

### Conditional laws and signs

For (3) it suffices that under $W$ each child given its parents has its scalar $Q'$ law. Such a test need not have product marginals on the parents. The Gaussian smoothing in §1 preserves this property, since a child independent of the whole parent tuple stays independent after adding independent coordinate noise. For each proposal kernel decompose the joint law of reference parents followed by that kernel against the reference product on parents and child. By taking sections and a countable generating class one gets the conditional density of the absolutely continuous part for reference-almost every parent tuple. The first singular draw in a prefix gives a null cylinder for the whole reference. Inductively the full absolutely continuous density is the product of those conditional densities. Under the smoothed test each parent tuple is absolutely continuous, so conditional Jensen for each log density gives expectation at most zero. Integrability follows as in §1. This verifies the kernel step in the review, including the use of tilted $Q'$.

For any proper coloring of the undirected graph, give coordinate $l$ noise $\sqrt v\,\varepsilon_l G_{\mathrm{color}(l)}$ with independent fair signs and independent standard normals by color. Add the rotated mean $O^\top\xi$. This is an admissible test, also after mixing colorings independently. Write $\mu_{ij}=z^\top O^\top\xi$ and
$$
 T_z=\sum_a\left(\sum_{l:\,\mathrm{color}(l)=a}\varepsilon_l z_l\right)^2,\quad
 C_z=\sum_{l\ne d:\,\mathrm{color}(l)=\mathrm{color}(d)}z_l^2z_d^2 .
$$
Pairs are ordered. Conditional on the signs, a cell numerator has variance $v T_z$. Averaging over signs gives $E T_z=t$, $E T_z^2=t^2+2C_z$ and $E T_z^3\le t^3+14t C_z$. In the centered square only repeated edges survive. In the centered cube only triangles survive, giving eight times the ordered distinct same-color triple sum, at most $8t C_z$. This verifies the coefficient 14 including the $6t C_z$ from recentering.

For $N\sim N(u,s_0)$ let
$$
 L(u,s_0)=r\{ E N^4/12-E N^6/[45(g+4)]\},\qquad B_0=\langle L(\mu_{ij},vt)\rangle-K .
$$
Gaussian moments and (2) give the certificate
$$
 E_W F-K\ge B_0+
 rv^2\left\langle\left({1\over2}-{2\mu_{ij}^2+(14/3)vt\over g+4}\right) E C_z\right\rangle . \tag{25}
$$
With $Q'=Q$ the negative correction is $O(1/g)$ since $C_z\le t^2$, $\langle\mu_{ij}^2\rangle=O(1)$ and (4) gives $B_0=\log Z+O(1/g)$.

### Projection onto the interaction of row and column

Here is a way to control the weights without paying for cancellations between means and contrasts. Let $A,B'$ now denote the two orthogonal projectors onto the rotated row and column contrast spaces. Define
$$
 w_{ld}=\langle z_l^2 z_d^2\rangle,\qquad
 u_{ld}={A_{ll}B'_{dd}+B'_{ll}A_{dd}+2A_{ld}B'_{ld}\over g^2}.
$$
Then
$$
\begin{gathered}
 w_{ld}\ge u_{ld}\ge0,\quad
 \sum_{ld} u_{ld}=2(1-1/g)^2,\qquad
 \sum_d u_{ld}\le(g-1)/g^2,\\
 u_{ll}\le 1/(2g^2),\qquad u_{ld}\le1/g^2\quad(l\ne d). \tag{26}
\end{gathered}
$$
To prove the first inequality project $z_l z_d$ in the space of functions of the two uniform independent indices onto functions centered in each index separately. If $H_i=O^\top(e_i-\mathbf1_A/g)$ and $K_j=O^\top(e_{g+j}-\mathbf1_B/g)$ the projection is $H_{il}K_{jd}+H_{id}K_{jl}$. Its squared norm is $u_{ld}$. Summing uses $AB'=0$, $\operatorname{tr}A=\operatorname{tr}B'=g-1$ and $A+B'\preceq I$. For the diagonal use $4A_{ll}B'_{ll}\le1$. For $l\ne d$, $g^2u_{ld}$ is the squared norm of the projection of $(e_l\otimes e_d+e_d\otimes e_l)/\sqrt2$ by $A\otimes B'+B'\otimes A$, hence at most one.

For blocks, use independent uniform injections into $b$ colors within each block. Across blocks collision probability is $1/b$. In (26) the weight lost within a block of size $n$ times $g^2$ is
$$
 2\operatorname{tr}(A_I)\operatorname{tr}(B'_I)+2\operatorname{tr}(A_I B'_I)\le n^2/2+n/2,
$$
where the subscripts denote compressions. Use $B'_I\preceq I-A_I$ and $\operatorname{tr}A_I(I-A_I)\le n/4$. Thus
$$
 \langle E C_z\rangle\ge {2(1-1/g)^2-(b+1)/g\over b}. \tag{27}
$$
This independently proves the review's $1/b-O(1/g)$ lower bound on log cost. Its original bound (11) also follows by expanding the within-block fourth powers using the uncentered family vectors of squared norm $\alpha$. The two pure squares cost at most $2\alpha^2$, the product of the squared norms at most $b/g$, and the squared inner products at most $2/g$ by the same trace compression. Each of the two terms linear in the inner product before its factor four costs at most $\alpha\rho/g$ by Cauchy over blocks and indices, since the opposite mean vector has norm $\rho/\sqrt g$ and the family second moment operator is at most $I/g$. This gives exactly the constants in that bound.

### Repeated random orderings

Write $d_l$ for the degree in the undirected graph. At each round take a fresh uniform permutation of **all** vertices. Mark each vertex preceding every neighbor. Give it the round number as color the first time it is marked. Continue including previously colored vertices in the comparisons. Each vertex is eventually marked with probability one and the coloring is proper.

For two distinct nonneighbors let $N[l]$ and $N[d]$ be their closed neighborhoods and $h=|N[l]\cup N[d]|$. Each vertex has one-round marking probability $p_l=1/(1+d_l)$. The probability of simultaneous marking is $(p_l+p_d)/h$. Indeed the first vertex in the union has to be one of the two, after which the other's closed neighborhood is still uniformly ordered. Conditioning on the first round that marks either vertex proves the exact identity
$$
 \Pr(\text{same color})={1\over h-1}\ge {1\over 1+d_l+d_d}. \tag{28}
$$
This equality also covers two isolated vertices and common neighbors. The construction serves solely to integrate a test law.

Let $W$ here denote the mass of $u$ on ordered nonedges excluding the diagonal, and set
$$
 W_*=\left[2(1-1/g)^2-{g+2m\over g^2}\right]_+ .
$$
By (26), $W\ge W_*$ and $\sum_{ld}u_{ld}(d_l+d_d)\le4m(g-1)/g^2$. Weighted Cauchy–Schwarz in (28) yields the finite bound
$$
 \boxed{\quad\langle E C_z\rangle\ge
 { W_*^2\over W_*+4m(g-1)/g^2}.\quad} \tag{29}
$$
Interpret a zero denominator as giving zero. This uses monotonicity of $w^2/(w+d)$ on $w\ge0$. Half the right side is at least $1/(1+2m/g)-O(1/g)$ uniformly. For example, put $x=m/g$, replace the denominator's second term by $4x$, and bound the loss from decreasing $2$ to $W_*$ using the derivative of $w^2/(w+4x)$ on $[0,2]$, at most $C/(1+x)$, and $2-W_*\le(5+2x)/g$. Equations (3), (25) and (29) prove (G). In particular $1-a=O(g^{-1})$ forces $m=\Omega(g^2)$. Conversely use blocks of size $\lfloor m/g\rfloor+1$ in the regime of Theorem 2, costing at most $g(b-1)$ edges.

The original graph proof also survives review. On the diagonal and directed copies of edges, the pure part $h_l h_d+k_l k_d$ of $z_lz_d$ has restricted squared norm at most $2\alpha^2+2/g$ by Frobenius Cauchy on the two family second moments. The mixed part costs at most $4(2g+2m)/g^2$. Minkowski gives the submitted (14). Its provisional-color scheme has simultaneous survival probability $(1-1/K_c)^{|\mathrm{pa}(l)\cup\mathrm{pa}(d)|}$ conditional on a common color at nonneighbors. A parent later recolored still counts in this union because survival uses provisional colors. The row sum of $w$ is at most $2t\rho^2/g$ by (1). Thus the weighted mean union size is bounded by the submitted $D_0$, and convexity gives its (15). The resulting $1/(2\mathrm e)$ is valid. Equation (29) improves it by changing the proof of the collision probability.

## 7. Tilted Jensen and finite checks

Take $g=4096$. Both families have equally frequent symmetric displacements from $g/2$ successes as in the table. The corresponding signed shifts are $\eta_i=2d_i/\sqrt{g+4}$. Set $m_2=(2g)^{-1}\sum\eta_i^2$ and use
$$
 \xi_i=\eta_i+{r\over3g}\eta_i(\eta_i^2+3m_2+6\alpha),\qquad
 v=1+{2r\over g}(m_2+\alpha).
$$
The mean correction is exactly the partial derivative of $E_{Q'}U$ at the original reference. Differentiating the centering term gives zero by sign symmetry. The variance derivative is $rt(2m_2+t)/2$. The variance step drops a multiplier $t/2$ when dividing that derivative by the KL curvature $g$, as the study explicitly says. The step only chooses a test. The entire $K$ in (3) must still be paid.

Jensen under $Q'$ gives $\log Z\ge B_0$. With $M=2\max|\xi_i|$ use $w=rv^2[1/2-(2M^2+(14/3)vt)/(g+4)]>0$ in (25). For any certified collision lower bound $C_*$ we have
$$
 a_{\rm sparse}\ge e^{B_0}/Z_2,\qquad
 a\le Z_2 e^{-B_0-w C_*},\qquad
 {a_{\rm sparse}\over a}\ge e^{B_0+w C_*}/Z_2\quad(a>0). \tag{30}
$$
In the last comparison $Z$ cancels before any inequalities on it are applied. A ceiling greater than the sparse floor does not preclude a strict comparison.

| Absolute displacements, signs paired | Sparse floor above | Rotated $b\le64$ factor above | Rotated $m\le8g$ factor above | Rotated $m\le8g$ ceiling below |
|---|---:|---:|---:|---:|
| 0 | 0.99867054 | 1.0141769 | 1.0585400 | 0.94469735 |
| 1 through 32 | 0.99738160 | 1.0128120 | 1.0569533 | 0.94611559 |
| 2 through 64 by twos | 0.98936517 | 1.0045047 | 1.0478000 | 0.95438056 |

The factors use (27) and (29), respectively. The [full intervals](checks.txt) include the original factors and the original-basis scalar and block ceilings. To reconstruct the latter, let $U_0,V_0$ be independent uniformly selected magnitudes from $\xi$ and put
$$
 J_v(a)=\tfrac12 E[L(U_0+V_0,2v(1+a))+L(U_0-V_0,2v(1-a))].
$$
Then $B_0=J_{v\alpha}(0)-K$ and the signed bound uses $(1-1/b)J_v(0)+J_v(1)/b-K$. For $b=1,64$ all classes can be cut into packets of size $b$. Color coordinates by edge-coloring the incidence multigraph of packets and blocks. Pad to regular degree $b$ with dummy vertices and edges, then use Hall's condition and remove a perfect matching repeatedly. Assign noise equal to the class sign times a shared normal of its color with variance $v$. Each block has independent coordinates and the means within families cancel identically. Equal colors have frequency $1/b$ for every class pair. This proves the formula including zero displacement with two formal signs.

### Independent denominator calculation

Here are the definitions and domination checks needed for $Z_2$. With $p=1+m_2$, let $A_i=r(x_i^4+6p x_i^2)/(12g)$,
$$
 G=e^{-rp^2/2}\prod_i(1+A_i+A_i^2/2),\qquad c_0={r\over12g^2}.
$$
The terms $R_l$ are all $A_i^3/6$ and the following four squares, with $\tau_i$ the family sign,
$$
 {c_0(2\rho-1)\over2}\Big(\sum (2x_i+x_i^3/2)\Big)^2,\quad
 {c_0\over2}\Big(\sum\tau_i(2x_i-x_i^3/2)\Big)^2,\quad
 3c_0\Big(\sum_{i\in I}(x_i^2-p)\Big)^2\quad(I=A,B).
$$
For $R_*=\sum R_l$, $F-\log G\le R_*$. To verify, let $a,d$ be the family means, $J,K'$ the second moments, $T,V$ the third moments, $s_0=a+d$, $u=J-p$, $v'=K'-p$. Subtract the linear approximation $-rp^2/2+\sum A_i$ from $U$ on scale $12/r$. Expanding the cells gives
$$
 \begin{aligned}
 &4[T(d-Ds_0)+V(a-Ds_0)]+6uv' -6D(1-D)s_0^2(J+K')\\
 &\quad +6Ds_0(a-d)(u-v')+12D^2s_0^2ad-D^3(4-D)s_0^4.
 \end{aligned}
$$
The first two squares on that scale dominate the bracket times four by subtracting the same squares with reversed cubic signs. Use $2ad\le J+K'$ and $(a-d)^2\le2(J+K')$ and maximize the resulting quadratic in $s_0$. This leaves at most $6uv'+3D(u-v')^2/(1-2D)\le3(u^2+v'^2)$, because $D<1/3$. Finally $\log(1+A+A^2/2)\ge A-A^3/6$ for $A\ge0$ by differentiation.

For $L=7$, put $\zeta=9L^2/g$ and
$$
 k={(1+1/g)^4\over3g}\left(1+{2\zeta\over5(1-\zeta)}\right),\quad
 \omega=kL^4,\quad k_8=(e^\omega-1-\omega)/L^8,
$$
$$
 H=\prod_i\left(1+kx_i^4+k_8x_i^8+
       \mathbf1_{\{|x_i|>L\}}e^{\omega+(|x_i|-L)^2/2}\right).
$$
This dominates $e^F$. For the fourth-norm step draw independent uniform empirical values $X,Y$ from the two families. Denote their means by $a,d$, central moments of orders two through four by $p_i,t_i,w_i$, and let $l=(a+d)/\sqrt2$, $u_0=(a-d)/\sqrt2$. At $\rho=1/\sqrt2$ subtract $E(X-a+Y-d+l)^4$ from $4E(X^4+Y^4)$. The deterministic part is $l^4+12l^2u_0^2+2u_0^4$. The cross term is $-6p_1p_2$. Each remaining part, for example the first, satisfies
$$
 3w_1+(16a-4l)t_1+(24a^2-6l^2)p_1
 \ge 3p_1^2+(8a^2+32al-22l^2)p_1/3
$$
by $w_1\ge p_1^2+t_1^2/p_1$ and completing a square, with zero variance immediate. In the sum the mixed term $(8+16\sqrt2)lu_0(p_1-p_2)/3$ is absorbed by $12l^2u_0^2+3(p_1-p_2)^2$. The remaining coefficients are nonnegative. By Minkowski the change to exact $\rho$ costs a norm factor at most $1+1/g$, using $\rho-1/\sqrt2\le1/(\sqrt2(g+2))$ and $|a+d|\le2^{3/4}(EX^4+EY^4)^{1/4}$. Apply (5) with clipping at $L$ and the exact conjugate series $\sum_{j\ge2}u^{2j}/[2j(2j-1)]$ beyond its quadratic. Since clipped cell squares are at most $\zeta$, the series is bounded by $u^4[1+2\zeta/(5(1-\zeta))]/12$. The definition of $k$ follows. On the box factor out $x_i^8$ after the linear term in the exponential series, and off the box use the exponential tail term.

Write $Z_G,Z_H$ for the masses under $Q$ and $E_G,E_H$ for expectations after normalizing. Set $\beta_l=(E_H R_l^2)^{1/2}$, $\beta=\sum\beta_l$, dropping any identically zero terms. Then
$$
 M_2=G(1+R_*)+\tfrac12 H\beta\sum_l R_l^2/\beta_l,\qquad
 Z_2=Z_G(1+E_G R_*)+Z_H\beta^2/2 .
$$
For $z=F-\log G>0$, $1-e^{-z}(1+z)=\int_0^z t e^{-t}\,dt\le z^2/2$. Apply $z\le R_*$ and weighted Cauchy. For $z\le0$, $G$ suffices. Hence $M_2\ge e^F$ everywhere, as needed in (30).

The checker uses $m_j=\eta_i m_{j-1}+(j-1)m_{j-2}$ for Gaussian raw moments. On either extra tail put $x=\sigma(L+s)$, $s>0$. After the Gaussian factor the integrand is an exponential of rate $L-\sigma\eta_i$ times its initial height and a polynomial in $L+s$. Integrate each $s^j$ by $j!/(L-\sigma\eta_i)^{j+1}$. The first four cumulants of each sum add across independent coordinates. The two signed families cancel odd cumulants for the odd functions, and the two even squares have identical expectation. These calculations are performed from scratch in [check.py](check.py).

## 8. Falsifiers, priority and assessment

**Falsifiers.** An orthogonally rotated block density majorizing $e^F dQ$ at balance with $\limsup b\log(Z_{\rm env}/Z)<\sqrt{5/3}$, $1\ll b\ll g$, would refute §§4–5. A universal lower bound larger than $\sqrt{5/3}$ would contradict the explicit rotation and envelope (7)–(10). The latter already falsify extending the original $\sqrt{7/3}$ to all orthogonal bases. A DAG in the stated class with $g\ll m\ll g^2$ and $\limsup(m/g)(-\log a)<1/2$ would contradict (29). For a concrete finite test, a rotated $m\le 32768$ DAG on the third example with unchanged-output exact acceptance $0.955$ would contradict (30).

A hidden common draw can encode a full posterior vector by measurable transport, and a single unrestricted block can draw the posterior itself. Neither tests these statements. The scalar result $e^{-1}$ at balance also lies outside the growing-block limit. The envelope (10) is an existence result. Its high-dimensional block integrals are not a practical implementation.

**Priority check.** Product-law Rényi optimization is explicit in [Lapidoth and Pfister](https://arxiv.org/pdf/1607.02330) for two finite alphabets. [Kumar and Koller, equations (5)–(6)](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3) optimize a worst probability ratio using tree mixtures. [Independent subspace analysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC7877797/) already optimizes transforms against a KL product criterion. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) give scalable penalized quasi-likelihood for crossed logistic effects. [Chan](https://arxiv.org/abs/2608.21619) derives sharp domination for a specific twisted state-space envelope. These are relevant precedents for the objective, the choice of basis, the model and sharp envelope analysis, respectively.

The independent-set marking step in (28) is the standard random ordering behind the Caro–Wei bound, also described in [Computing large independent sets in a single round](https://link.springer.com/article/10.1007/s00446-017-0298-y). Choosing a first successful trial for each event gives the intersection-to-union collision rule underlying [Broder's resemblance construction](https://www.cs.princeton.edu/courses/archive/spring13/cos598C/broder97resemblance.pdf). The projection in (26) is ordinary two-way centering. The proposed advances here are the **matched optimal coefficient over orthogonal block decompositions** and the **weighted use of (26)–(28) for this output-DAG converse**. I did not locate either result in the primary sources checked. This search does not certify priority.

**Journal assessment.** I would pursue a leading computational statistics journal with the combined [exact sampler](../sums/README.md), the original and rotated sharp coefficients, and the graph obstruction on the same nonlinear posterior. The rotation theorem identifies precisely how much a change of basis buys. The proof explains why concentrating only on coordinatewise closeness misses the obstruction from block means. The finite tilt or an improved graph coefficient alone would be specialist material. For a broad statistics journal the present limitations are substantial. The sharp limit is balanced, the graph constant remains open, and an acceptance separation says little about elapsed time without generation and arithmetic costs. I would prioritize independent mathematical review of (16)–(24) and an extension of (R) to nonzero triangular arrays before making a broader claim.

**Reproduction.** Run `python3 -B check.py` in this directory. The standard-library program reads no files and uses no random numbers. It finished in under one second here with a 128 MiB virtual-memory limit. The [saved output](checks.txt) includes exact rational identities, ordered sign counts and all 64 labeled graphs on four vertices. For the finite integrals it uses integer endpoints in units of $10^{-62}$, integer square roots, Machin's identity with alternating arctangent bounds, range-reduced exponential Taylor bounds, and an alternating series for $\log(1+x)$. The finite interval assertions use the published outward decimals only after calculation. Algebraic examples exercise the new construction. The general identities, asymptotics and optimality rely on the proofs above.

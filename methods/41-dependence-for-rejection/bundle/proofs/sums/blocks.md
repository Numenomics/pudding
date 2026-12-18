# An upper bound for every proposal with independent blocks

[Sampling theorem](README.md) · [Certificate](check.py) · [Exact intervals](checks.txt)

## 1. Statement

Use the Gaussian coordinates and density $e^F/Z$ against $Q$ of [Section 2](README.md#2-model-and-gaussian-coordinates). A proposal $q$ is a product over a partition of the $2g$ **transformed scalar** coordinates into blocks of size at most $b$. Inside each block allow any joint law. A single trial accepts with any measurable rule and outputs the proposed vector on success. Its conditional output law must be the posterior. Consequently its probability of acceptance $a$ satisfies $aP\le q$ as measures. This covers data-dependent fitted product laws for which the conditional assertion holds. A mixture allowed to coordinate labels across blocks and compensate across proposals need not satisfy the restriction.

Suppose the shifts $\eta_i$ on **each** side consist of the same $2L$ classes $\pm u_l$ of equal size $g/(2L)$, with $u_l\ge0$. At zero keep two formally distinct classes. Suppose $b\mid g/(2L)$. Take $U,V$ independent uniform over the positive list $(u_l)$, with zero allowed. Let $G_1$ be an independent standard normal. For $r=4,6$ put
$$
 \begin{aligned}
 P_r&=\tfrac12 E[(U+V+\sqrt2G_1)^r+(U-V+\sqrt2G_1)^r],\\
 T_r&=\tfrac12 E[(U+V+2G_1)^r+(U-V)^r],\\
 N_r&=(1-1/b)P_r+T_r/b,\\
 B_b&=\frac{g^2}{(g+4)^2}
       \left(\frac{N_4}{12}-\frac{N_6}{45(g+4)}\right).
 \end{aligned}
$$
With $Z_2$ as in [equation (5)](README.md#5-two-actual-proposals), every such proposal satisfies
$$
 \boxed{a\le Ze^{-B_b}\le Z_2 e^{-B_b},\qquad
 \frac{Z/Z_2}{a}\ge e^{B_b}/Z_2.}                                    \tag{6}
$$
In the second comparison the unknown posterior mass cancels. No lower bound on $a$ is needed. The inequality for the ratio means $Z/Z_2\ge a e^{B_b}/Z_2$ if $a=0$.

## 2. Couplings that preserve every block law

For an absolutely continuous law $W\ll Q$ with all its block marginals equal to those of $Q$, almost everywhere domination implies
$$
 \log a\le\log Z-E_W F+
 \sum_I E_{Q_I}\log\frac{dq_{I,\mathrm{ac}}}{dQ_I}
 \le\log Z-E_W F .                                                      \tag{7}
$$
Here $I$ indexes blocks and we use the absolutely continuous part of each marginal proposal. Singular products live on a union of $Q$-null cylinders. The last inequality follows by Jensen since each density integrates to at most one. For $a>0$, all needed logs are finite in expectation. Indeed the positive parts are integrable since $\log_+ r\le r$, and the sum of logs is bounded below by the constant $\log a-\log Z$ since $F\ge0$. This is an elementary certificate for a maximum-divergence problem over products. Related definitions occur in [Lapidoth and Pfister](https://arxiv.org/abs/1607.02330).

Split each signed class on each side into arbitrary packets of size $b$. Build a bipartite multigraph with the algorithm's blocks on the left and the packets on the right. Every coordinate is one edge. Left degrees are at most $b$ and packet degrees are $b$. The edges have a proper coloring with $b$ colors. For a direct proof pad the two sides to equal sizes, add parallel edges to fill every degree to $b$, and repeatedly remove a perfect matching. A regular bipartite graph has such a matching because every set of vertices on one side has at least as many neighbors by counting its incident edges. Restrict back to the original graph. Thus every packet uses each color exactly once and every block has distinct colors. The coloring is a proof device, with no computational charge to the proposed sampler.

Take independent standard normals $Z_c$ per color. In class $(\sigma,l)$ let
$$
 x_i=\sigma u_l+\sigma Z_{\operatorname{color}(i)},\quad \sigma\in\{-1,1\}.
$$
Every block has its correct product Gaussian marginal. To apply (7), first replace the noise by $\sqrt{1-\epsilon^2}\,\sigma Z_{\operatorname{color}(i)}+\epsilon G_i$ for iid additional standard normals $G_i$. This is nonsingular and preserves the same block marginals. Let $\epsilon\downarrow0$. The finite fourth and sixth moments converge by polynomial expansion, so one may use the lower polynomial $C_4/12-C_6/45$ for $F$ directly. No evaluation of a density on a null set is used.

In the limiting coupling the family averages vanish identically, since both signs of every magnitude contain all colors equally. A uniform random cross pair has matching colors with probability $1/b$, independently of classes. If the colors differ, the summed noise has variance two. If the colors agree it has variance four or zero according as the signs agree or differ. Substitution in (1) gives exactly $N_r$ for the numerator moments. This proves (6).

## 3. Sharp product constant and block order

The identity
$$
 T_4/12-P_4/12=1+2(EU)^2
$$
follows by expansion. For uniformly bounded shift lists, the main proof gives
$\log Z=\log Z_2+O(1/g)=P_4/12+O(1/g)$. This uses the zero family means and $r=1+O(1/g)$. Thus
$$
 \log a\le-\frac{1+2(EU)^2}{b}+O(1/g).                              \tag{8}
$$
In particular at balance a proposal with rejection $O(1/g)$ must couple a linear number of coordinates in at least one block. The conclusion holds even when divisibility fails. To see it for $b=o(g)$, color packets of size $b$ and one residual packet on each side, assigning signs after coloring. Every color occurs $g/b+O(1)$ times within each family, and sign counts can be balanced within one for each color. The Gaussian average on each side has variance at most $b/g^2$. Its covariance with each individual coordinate has magnitude at most $1/g$. The subtraction in (1) therefore changes each cell's variance and both required moments by $O(1/g)$, uniformly in $b\le g$. Matching colors have probability $1/b+O(1/g)$, and the difference between signed agreement and disagreement among the pairs **as a share of all pairs** is at most $b/g^2$. Formula (8) at zero follows. A subsequence with $b/g\to0$ contradicts $O(1/g)$ rejection. This is a restriction on the independence structure of the proposal. Drawing a rare label is enough to escape it.

For $b=1$ the constant is sharp at balance and for two equally frequent shifts $\pm u$ with $u$ bounded. To prove attainability use the product with log envelope $E$ in [Section 4](README.md#4-global-tail-protection), or the polynomial product $H$, at $L=g^{1/4}$. The one-coordinate tail masses are exponentially small in $\sqrt g$ and $b_8=O(g^{-2})$. Consequently
$$
 \log Z_H=\tfrac23(u^4+6u^2+3)+o(1),\qquad
 \log Z=P_4/12+o(1)=2u^4/3+2u^2+1+o(1).
$$
Hence $Z/Z_H=\exp\{-1-2u^2+o(1)\}$. This matches (8) including the leading constant. The same holds for $e^E$ by sandwiching the mass between the Jensen lower bound with exponentially small tail losses and $Z_H$. The [independent review](../blocks-review/README.md) gives a proposed sharp constant for growing $b=o(g)$ at balance. The general optimization for fixed block sizes remains open.

## 4. Feasibility of the finite inputs

All required margins, on both sides, have average $g/2$ and lie in $[g/4,3g/4]$. They can be realized by a binary matrix. For any $k$ rows, the sum of their requested degrees is at most
$$
 \min\{3gk/4,\ g^2/4+gk/4\}.
$$
The sum of $\min(k,c_i)$ over the column degrees is $gk$ for $k\le g/4$ and $g^2/2$ for $k\ge3g/4$. In between it is at least $g(g/4+k)/2$ by the chord inequality for the concave function of $c_i$. This dominates the preceding bound, switching at $k=g/2$. These inequalities certify every cut in the source–rows–columns–sink network with the requested end capacities and unit interior capacities. Integer augmentations give an integral flow of the full size. The margins determine the same posterior for every such array.

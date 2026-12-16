# From a hypergraph degree theorem to posterior bounds

[Statements](AppliedOverlap.lean) · [Full transfer audit](audit/verified.txt) · [External replay record](audit/receipt.json) · [Finite batch selection](../lean/src/Foundations/Posterior/README.md)

This project uses **Lean 4.24.0**, the version for [Nikita Lebedev's 15 December 2026 preprint](https://arxiv.org/abs/2612.24469v1). The main Pudding libraries use Lean 4.37. The two builds have separate dependency graphs. No foreign object files are imported into the main build.

## The statistical statements

Let $X_1,\ldots,X_k$ be iid from a probability mass function $q$ on any finite alphabet. Symbols of zero probability and repeated observations are allowed. For a symmetric event of probability $p$, set $b=\max(p,1-p)$ and $g(a)=\Pr(A\mid X_i=a)$, using zero at null atoms. The first two comparisons are

$$
 \mathrm{Var}_q(g)\le b^2(b^{-1/k}-1),\qquad
 k\mathrm{Var}_q(g)\le \tfrac12(1-1/(2k))^{2k-1}.
$$

The second constant is attained by requiring every input to land in the same particular cell, of mass $1-1/(2k)$. The hypergraph result applies at every fixed rank and all sufficiently large **numbers of vertices**. It does not impose a minimum posterior batch size. The proof takes a limit in the number of vertices for each $k$ separately.

For $\ell$ satisfying $\sum q e^\ell=1$, put $D=-\sum q\ell$, $H=(\ell-v)_+$, $v\ge0$. There is an $\eta\in[0,1]$ for which

$$
 E\left(k E H-\sum_{i=1}^k H(X_i)\right)_+
 \ \le\ \frac{\sqrt{2kD\eta}-v\eta}{(1+\eta/k)^k}.
$$

This estimates a residual used in the [batch proof](https://github.com/Numenomics/papers/issues/34). Selection error also requires comparing the law of the actual deletion procedure with this residual. The general comparison, limit theory and the [sharp iid product inequality](https://github.com/Numenomics/papers/issues/35) are separate written proofs.

Finally, for a mean-zero $h$ with $k E h^2\le1$, put $S=\sum h(X_i)$. At any fixed $t\ge0$ a two-symbol law and score meeting the same moment constraints have expected excess $E(S-t)_+$ at least as large. The supremum over finite alphabets equals the supremum over $0<r\le1$ of

$$
 \sqrt{k r^{2k-1}(1-r)} - t(1-r^k).
$$

At $t=0$ the largest possible $E|S|$ is $2\sqrt{(1-1/(2k))^{2k-1}/2}$. The finite proof includes the binary witness. [Li and Prokhorov](https://arxiv.org/pdf/2404.02400v3#page=18) already state a two-point reduction in their iid expected-loss problem and give this centered constant after scaling. This is an independent proof of a supporting fact. We do not infer sharp probability bounds for exceedances from a bound on **expected** excess.

## A separate rounding inequality

The [small-budget selection proof](https://github.com/Numenomics/papers/issues/36) needs a quantitative estimate. It is stronger than just knowing the degree bound. Under the finite `Overlap.Scalar.Input` constraints of [Lebedev's Appendix J](https://arxiv.org/pdf/2612.24469v1#page=25), put $a=1-2^{-1/k}$, $k\ge6$. Either

$$
 E\left|\sum Y_i-\tfrac12\right|
   +\frac{k}{4000}E\min\{Y^2,(Y-1)^2\}\le ka
$$

or some center in $[0,1]$ has absolute loss at most $ka-10^{-5}$. In particular, if every such center costs at least $ka-\delta$ with $\delta<10^{-5}$, then the expected squared distance to the binary labels is at most $4000\delta/k$. The factor $k$ multiplying the error matters for the asymptotics. This conclusion uses component lemmas of the external proof, including its numerical grid. The transfer to general real-valued laws is a written argument.

## How to inspect the proof

| Files | Role |
|---|---|
| [EventDefinitions](EventDefinitions.lean), [ProductLaw](ProductLaw.lean) | Define the normalized degree score, conditional mean and the exact law on labeled samples. |
| [EventGraph](EventGraph.lean) | Independently label each vertex. An edge belongs to the family if its labels pass the event. Relate the first projection to average squared degrees by conditioning on each vertex label. |
| [EventConcentration](EventConcentration.lean) | Control the mean-square error of edge density by $k^2/n$ using disjointness and overlap counts. |
| [DegreeLimit](DegreeLimit.lean) | At fixed rank derive the continuous upper profile from the exact discrete recursion, with error $3k/n$ once the recursion applies. |
| [EventProfile](EventProfile.lean) | Prove continuity, compare the clique and complement branches and optimize the scaled variance. |
| [SymmetricEvent](SymmetricEvent.lean), [EventWitness](EventWitness.lean) | Combine the estimates and prove sharpness with the binary construction. |
| [EventResidual](EventResidual.lean) | Test the centered log excess with its sign event and bound the conditional score by Cauchy–Schwarz. |
| [TailRisk](TailRisk.lean) | Build an attaining comparison score from the projection of the binary event. Prove the call bound, two-symbol domination and the sharp absolute moment. |
| [Rounding](Rounding.lean) | Prove the two alternatives and a direct large-rank consequence for ranks at least 32 using the external tail grid. |
| [AppliedOverlap](AppliedOverlap.lean) | Use `Overlap.exact_all` to remove the hypergraph hypothesis from the first five statements and the arithmetic grid to prove the rounding result from rank six onward. |

## Reproduce the checks

Use a Linux environment with elan, Git, Bash, Python 3.12 or later and standard GNU command-line tools. Run from this directory. The offline check uses only Python and the committed files.

```bash
python3 -B audit_receipt.py
```

This checks the exact source digests and declaration counts of the 12 files above against [the recorded Lean run](audit/verified.txt). It also checks the [pinned source identifiers](audit/input-sha256.txt), [reported upstream axioms](audit/theorem.txt) and the coverage totals of the upstream replay. It cannot replace elaboration of a new proof.

For a new Lean run, obtain the specified [v1 source archive](https://arxiv.org/src/2612.24469v1). The script checks its digest before extraction, then checks the 788 upstream source digests and the author's verification tools. Those tools execute locally. Inspect them before running them. The third-party source and compiled dependencies are not vendored here.

```bash
curl -fLsS https://arxiv.org/src/2612.24469v1 -o /tmp/overlap-v1.tar
bash reproduce.sh --core /tmp/overlap-v1.tar /tmp/overlap-core
```

The short run builds the four modules required to import `Overlap.Construction` and checks 104 local declarations. The central hypothesis in [SymmetricEvent](SymmetricEvent.lean) remains explicit. This run omits [Rounding](Rounding.lean) and [AppliedOverlap](AppliedOverlap.lean).

To discharge the hypothesis, start with a different empty output directory. The full command builds all 788 upstream modules, replays the author's verification partition, then checks the entire 12-file statistical reduction.

```bash
PROOF_WORKERS=2 bash reproduce.sh /tmp/overlap-v1.tar /tmp/overlap-full
```

The full run may take hours. The output directory holds the external build, replay and transfer logs and the actual objects. The saved v1 record covers 32,206 external declarations in 371 stages with 1,404 endpoints and zero skips. The 115 local declarations include private supporting lemmas. Each local module is elaborated from a fresh temporary copy with warnings treated as errors and an axiom check for every theorem or lemma. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

After a proof change, rerun the full transfer and compare `transfer.log` to [the recorded output](audit/verified.txt) before updating the recorded hashes. For a changed upstream release, review the statement, drivers, inventory, dependency pins and proof boundary again. The main Lake build covers the [finite selector](../lean/src/Foundations/Posterior/Projection.lean). Neither build certifies the entire limiting experiment or a numerical sampler.

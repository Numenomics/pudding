# Reusing a calculation with several boundary variables

[Structural prototype](separators.py) · [Single-edge method and numerical bounds](README.md) · [Verification transcript](checks.txt)

This supplement resolves the boundary-identity check at the end of the original report **given an explicit tree of bags**. It leaves discovery from a succinct model program open. A bag is the set of latent variables that a local step may read. The separator on an edge is the intersection of its two bags.

## Safe composition

Use the full observed graph for the shift in §1 of the original note. Keep the signs on edge factors when a common difference orientation is unavailable. Use globally unique names for actual random variables. Input an explicit rooted bag tree and its complete shifted factor list, with one interval mark per variable. A legal decomposition has two properties.

1. Every variable appears in a nonempty connected subtree of bags, and the set of represented variables agrees with the slot map.
2. Every original factor is owned once by a bag containing its entire scope.

In a parent-before-child pass give a variable to each occurrence whose parent omits it, including a root occurrence. Require exactly one such owner. The bags mentioning any given variable form a forest, and each component has exactly one top occurrence. Hence the ownership test is equivalent to connectedness. Assign the Gaussian and its interval mark to this owner. For each binary factor use the first bag containing its pair. The intersection of two connected subtrees of a tree is empty or connected, so that first bag is its unique top occurrence. Reject missing pairs, repeated pairs and malformed scopes in the stated simple-graph class. A production extractor also has to establish a one-to-one mapping to the complete set of observed factors before this pass.

Now let $B$ be the bag at a node, $S$ its ordered separator to its parent, and $F$ the locally owned factors. With $M_c$ the child messages and $S_c$ their ordered separators, the recurrence is

$$
 M(x_S)=\int\prod_{f\in F} f(x_{\rm scope(f)})\,
                   \prod_c M_c(x_{S_c})\,dx_{B\setminus S}.
$$

Every occurrence of a variable below a child that also occurs outside that child subtree lies in $S_c$ by connectedness. Thus the variables already integrated by different children are disjoint, and the remaining cross-child dependencies are explicit arguments. Tonelli and induction give the original integral. The same proof applies to the positive polynomial surrogate. Reusing an identical child calculation saves arithmetic. Its **multiplicity** stays in the product and in the approximation error count.

The [prototype](separators.py) preserves ordered boundary slots, tries all orderings of the other bag variables, and normalizes each even edge factor by making its earlier sign positive. It interns the least tuple of separator size, local marks, normalized edges, and a multiset of pairs of child argument positions and child identifiers. The child argument positions are essential. Equal identifiers with different argument maps can represent different functions at a given parent point. By induction equality of the whole tuple implies agreement as functions of the ordered boundary. This is a sufficient criterion. It can miss accidental equality of messages. With bag size at most $w+1$, there are at most $(w+1)!$ boundary orderings per occurrence and at most $(w+1)!$ private orderings per call. This gives a finite bound on the enumeration for fixed width, before local sorting and polynomial contraction. The implementation uses recursion and exact small instances.

## Reproduction and obstruction

Take a root with boundary variables $x,y$ and two child bags $\{x,y,u\}$ and $\{x,y,v\}$. The pair graph is a four-cycle. With both child functions equal, one stored integral is used twice. In a finite audit sum over signs and use the even toy function $h(x,y,u)=(1+(x-u)^2)(1+(y-u)^2)$. The two experiments give

$$
 \sum_{x,y}\left(\sum_u h(x,y,u)\right)^2=1552,\qquad
 \sum_{x,y,u} h(x,y,u)^2=1352.
$$

The second expression reuses the same latent in both copies. Hiding that latent behind the two-variable interface fails the ownership test. The [checker](check.py) also compares 512 signed and marked contractions with flat enumeration and rejects a missing-scope decomposition. This tests syntax and composition. It measures no logistic numerical accuracy.

## Where the proof stops

A program may allocate fresh variables at every plate index or reuse a variable outside a plate. An explicit expansion names those variables. A compressed representation needs a proof of which variables two instances may share. A next restricted target is an acyclic collection of templates with a typed boundary, fresh local declarations, and injective child-to-bag argument mappings. Qualify every local variable by its occurrence path. Require references outside an occurrence to pass through the typed boundary. This would give the connectedness property by construction. A compiler still needs to verify that the source program has these semantics, including indexing and all observed factors. A single shared scalar represented as two private allocations is a decisive regression case.

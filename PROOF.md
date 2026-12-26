# Guide to the proofs

Start with [Challenge.lean](Challenge.lean). Its two predicates are the mathematical interface. The declarations in [Solution.lean](Solution.lean) transfer the bounds from the internal representation via `Labelling.admits_iff`. The implementation is split into small modules under [Treewidth](Treewidth).

## Tree decompositions

[Bridge.lean](Treewidth/Bridge.lean) proves `Labelling.width_iff`. In one direction, root a finite tree and use the list of vertices on the unique root path as the address of a node. Adjacent nodes differ by appending one letter. In a connected support, an occurrence of minimum depth is above every occurrence, and the whole intervening path belongs to the support.

In the reverse direction, keep all prefixes of the highest occurrences of the vertices, together with the empty word. This is a finite tree. To see why edge witnesses survive, suppose a bag contains both $x$ and $y$. Their highest occurrences are both prefixes of this bag's address. They are comparable, and the longer one is still a bag containing both vertices. This proves that the internal predicate `TW.Width` in [Basic.lean](Treewidth/Basic.lean) is equivalent to the usual one even for disconnected graphs.

## Section 2 · The lower bound

1. **The witness.** [Witness.lean](Treewidth/Witness.lean) defines the internal nodes of a complete $q$-ary tree as strict prefixes of length-$h$ words. A node at depth $i$ owns $(h-i)d$ vertices. For each of its children it selects a $d$-subset of its block. A leaf is adjacent to the selections made along its path. Each internal bag contains its own block and $id$ inherited positions. A leaf bag contains the inherited vertices and the leaf. The lemma `TW.Witness.width` proves width at most $hd$.
2. **Claim 3.** [Selection.lean](Treewidth/Selection.lean) counts tuples of choices. Write $m_i=\binom{(h-i)d}{d}$. For a given assignment of labels on a path, $S$ is the pool of candidate leaf labels matching all earlier neighbourhoods. The sets $S(B)$ consist of candidates with exactly the indicated neighbourhood in the current block. They are pairwise disjoint. A pattern is bad if $m_i|S(B)|>2|S|$. At most half are bad, including when $S$ is empty. Fewer than $2^q$ states therefore leave a tuple of $q$ patterns with a good choice for every state. A state also includes the earlier patterns, so the tuple can be shared by all nodes of one depth.
3. **Descent.** [Descent.lean](Treewidth/Descent.lean) changes one letter of a tentative leaf at a time. This does not change any earlier test. After $j$ steps the remaining pool, multiplied by $\prod_{i<j}m_i$, has size at most $2^j$ times the size of the original label universe. The actual leaf label survives. `TW.Witness.factorial_identity` checks the telescoping calculation

   $$\left(\prod_{i=0}^{h-1}\binom{(h-i)d}{d}\right)(d!)^h=(hd)!.$$

4. **Parameters.** [Lower.lean](Treewidth/Lower.lean) counts every binary string of length at most $L$, including the empty one. For $k\ge 2^{38}$ take $r$ maximal with $2r2^r\le k$, and put $t=2^r$, $h=2t$, $d=r$, $q=2^{7r}$. The graph has at most $2^{15rt}$ vertices. Assuming $2c<r^2t$ makes the state count small enough for Claim 3. Already the first $t$ factors $m_i$ are each at least $t^d$. Thus $r^2t<15rt+c+1+2t$, contradicting the assumption for $r\ge32$. Finally $k\le8rt$ and $\lceil\log k\rceil\le3r$, giving the factor 48.

The argument is valid when different vertices have identical labels. The calculation uses $(d!)^h$ in the reciprocal product. With the parameters in the manuscript the term $h\log(d!)$ need not be $O(k)$. The proof above establishes the claimed order without this estimate.

## Sections 3–5 · The upper bound

### Separating regions and identifying boundary vertices

[Separator.lean](Treewidth/Separator.lean) balances a specified set of vertices. Place one unit at each of their highest occurrences, find a deepest node above more than half the units, and group the components off its bag into two sides. Each contains at most three quarters of the original weight.

[Split.lean](Treewidth/Split.lean) and [Cut.lean](Treewidth/Cut.lean) replace the subcubic decomposition and the marking rule of Observation 4 by a binary recursion. A region has internal vertices and an active external boundary. Write $a=k+1$. When the boundary exceeds $8a$, balance it. Otherwise balance the internal vertices. The boundary stays at most $9a$ and the weighted size drops by a factor at most $7/8$. The weight per internal vertex is 8 in the first case and 7 in the second.

For at most $BN$ internal vertices, stopping below $B$ gives at most $32N$ children and $32Na$ vertices in the combined separator $X$. See `History.budget` in [Frontier.lean](Treewidth/Frontier.lean). [Layout.lean](Treewidth/Layout.lean) constructs nested or disjoint intervals and treats two vertices on the same child boundary as touching. This gives a small list of earlier vertices relevant to each vertex. [Names.lean](Treewidth/Names.lean) describes such a vertex locally using the scale of its interval, a grid cell, a level and an index.

### Lemmas 5 and 6

[Slots.lean](Treewidth/Slots.lean) proves the existence of short fixed lists of slots by bounding the number of tables violating a Hall inequality. Mathlib's finite Hall theorem supplies distinct representatives. [Grid.lean](Treewidth/Grid.lean) uses integer rounding on dyadic scales. [Packing.lean](Treewidth/Packing.lean) proves that the packed length $R$ for total weight $W$ satisfies $r^4R\le(r+1)^4W$. The possible descriptions for a key are fixed before the set of occupied keys and their weights are chosen.

[Bags.lean](Treewidth/Bags.lean) writes the boundary as a word. New separator vertices are letters and other positions are blanks. [Words.lean](Treewidth/Words.lean) and [Numbering.lean](Treewidth/Numbering.lean) implement both methods of Section 4.3. One retains the prefix and spends few slots. The other retains the level and the last letter and uses shorter records. In the prefix case the proof allows a coarser bound of $b^{b+2}$ potential transitions per type. The later choice of scale absorbs this cost. [Read.lean](Treewidth/Read.lean) proves that a restricted transition table recovers the right occurrences. [Top.lean](Treewidth/Top.lean) combines the adjacency test and the boundary-position test.

### Recursive labels and their length

[Universal.lean](Treewidth/Universal.lean) asks for one decoder at a given scale that works on every eligible graph. [Single.lean](Treewidth/Single.lean), [Estimates.lean](Treewidth/Estimates.lean) and [Terminal.lean](Treewidth/Terminal.lean) prove the base range of Lemma 7, with at most two cuts using short records. The degree of freedom in the numerical constants lets the proof use integer inequalities throughout.

At larger scales [Machine.lean](Treewidth/Machine.lean) separates two queries. One tests adjacency, the other asks whether a vertex is adjacent to a given boundary position. [Directory.lean](Treewidth/Directory.lean) recovers a child from an address, and [Decoder.lean](Treewidth/Decoder.lean) passes a boundary query down that path. A partial map carries each surviving position to its new position. A missing image ends the query, so reuse of a position cannot create a false edge. Each child type combines this map and the child's directory index.

[Assembly.lean](Treewidth/Assembly.lean) places all children after their descriptions are known. [Correct.lean](Treewidth/Correct.lean) verifies both queries, injectivity, and rejection of spurious pairs across separated intervals. Aligned addresses and divisibility by powers of two distinguish levels. [Space.lean](Treewidth/Space.lean) proves the analogue of Claim 8. For $n$ internal vertices at scale $M$ with parameter $u$, the allocated span $R$ satisfies

$$u^2 R + un \le u^2 n + M.$$

This bounds the accumulated loss over all levels. [Join.lean](Treewidth/Join.lean) combines the decoder and space arguments. [Scales.lean](Treewidth/Scales.lean) and [Capacity.lean](Treewidth/Capacity.lean) verify a choice of all parameters. For $M=2^e$ bracket $e$ between $2^{2^{j-1}}$ and $2^{2^j}$. With $u=2^j$, a nonterminal step uses child scale $2^{u^{32}}$, grid block $2^{e-8j}$ and packing accuracy $u^2$. The next index is strictly smaller than $j$.

Finally [Upper.lean](Treewidth/Upper.lean) uses $b=65536(k+1)$ and $p=16+\lceil\log(k+2)\rceil$. For each $e$, the decoder has at most $2^{e+C}$ available labels for the explicit overhead $C$ in Theorem 1. Set $e=\lceil\log n\rceil$ and use binary strings of exactly $e+C$ bits. Their length reveals $e$, giving a single decoder for every size. [Treewidth.lean](Treewidth.lean) obtains the least admissible overhead by well-ordering the natural numbers.

# Optimal adjacency labelling for graphs of bounded treewidth

In an *adjacency labelling scheme* for a graph class $\mathcal{C}$, 
the *encoder* assigns a binary string $\ell_G(v)$ to each vertex $v$ of each $G\in\mathcal{C}$.
A single *decoder* $A\colon(\{0,1\}^*)^2\to\{0,1\}$ must satisfy

$$A(\ell_G(v),\ell_G(w))=1 \quad\Longleftrightarrow\quad vw\in E(G) \qquad\text{for all $G\in\mathcal{C}$ and $v,w\in V(G)$.}$$

We want to bound the maximum label length on $n$-vertex graphs in $\mathcal{C}$ and place no limit on decoding time.


We prove two theorems. Together they say: that for every nonnegative integer $k$, the class of graphs of treewidth at most $k$ admits an adjacency labelling scheme with labels of at most $\lceil\log n\rceil + \mathcal{O}(k\log k)$ bits and this dependence on $k$ in the additive term is asymptotically best possible.

This closes a line of research that started with a paper by Gavoille and Labourel *Shorter Implicit Representation for Planar Graphs and Bounded Treewidth Graphs* (ESA 2007; https://doi.org/10.1007/978-3-540-75520-3_52); see a discussion at the end of the paper. 

What we make available here is, for the time being, only a Lean certificate demonstrating the existence of a formal proof of the conjecture. We are committed to digesting the proof, preparing our own human-written exposition and making it public, as well as to giving talks on the proof in the coming months.


--- Sara Bartman, Krzysztof Kosiorowski, Piotr Micek and Maciej Mikołajczak.

## Read the claims first

[Challenge.lean](Challenge.lean) contains the entire mathematical specification in 48 lines. It imports two Mathlib modules. [Solution.lean](Solution.lean) supplies the proofs under the same declaration names. All logarithms below are binary.

* **Theorem 1** (`Labelling.theorem1`). For every nonnegative integer $k$, the class of graphs of treewidth at most $k$ admits an adjacency labelling scheme with labels of at most $\lceil\log n\rceil + 2^{37}(k+1)\lceil\log(k+2)\rceil$ bits.


* **Theorem 2** (`Labelling.theorem2`). For each $k$ there exists a least nonnegative integer $C_k$ for which $\lceil\log n\rceil+C_k$ bits suffice. For $k\ge 2^{38}$ it satisfies

  $$48 C_k \ge k\lceil\log k\rceil.$$


### What the quantifiers mean

* A graph is a finite simple undirected graph. A decomposition consists of a finite tree and bags of size at most $k+1$. The bags containing each vertex induce a connected, nonempty subgraph. Every edge has both ends together in some bag. Isolated vertices are included.
* In `Labelling.Admits` the decoder is chosen **before** the vertex set and graph. It accepts two lists of Boolean values. It gets neither $n$ nor the graph nor its decomposition as a separate input. Every graph has a labelling, and the decoder must answer correctly on every ordered pair, including a vertex paired with itself.
* Repeated labels and variable lengths are allowed. `Labelling.fixed_length` proves the upper bound with **distinct labels of a common length**. `Labelling.lower_bound` applies to every admissible overhead under the more permissive definition.
* The quantification over finite vertex types in Lean's first universe includes every finite graph up to isomorphism. The empty graph adds no length or adjacency obligations. At $n=1$ the ceiling term is zero.
* This is an existence theorem. Choices of finite tables and decoders can be noncomputable. There is no assumption or conclusion concerning running time.

## Verify the certificate

Install [Elan](https://lean-lang.org/install/) and run the following from the repository root. Lean and Mathlib are pinned to 4.37.1. The first run downloads dependencies and the relevant part of the Mathlib cache.

```bash
bash scripts/check.sh
```

The script compiles both targets, prints their axioms and replays the solution with Lean and con-ron. The two intentional holes in the **separate** specification file generate two warnings. The solution never imports that file. Its two theorems use only `propext`, `Classical.choice` and `Quot.sound`. The two statement definitions are repeated in [Treewidth/Statement.lean](Treewidth/Statement.lean) so the challenge has no project-specific imports.

For statement comparison and replay on Linux with Bubblewrap and unprivileged user namespaces available, run

```bash
lake comparator --paranoid
```

Use a fresh checkout for an independent check. [comparator.json](comparator.json) selects exactly the two theorems above. The optional corollaries and the tree-decomposition equivalence are included in [Audit.lean](Audit.lean). The [GitHub workflow](.github/workflows/verify.yml) runs the script and runs Comparator when the runner can start its sandbox.

## Proof correspondence and provenance

The [proof guide](PROOF.md) maps the manuscript to Lean and explains the adaptations. The upper proof keeps the cut, slot, directory and space arguments, using balanced binary separations, dyadic rounding, partial maps of boundary positions and different explicit scales. The lower proof uses the shrinking blocks of Section 2. Its finite counting proof uses strict inequalities for bad choices and gives the factorial numerator $(d!)^h$. It derives the stated order of growth from the first half of the levels. The certificate makes no claim about the sharper intermediate estimate in the supplied draft.

The source is the draft supplied by Piotr Micek, identified by its PDF digest in [formalization.yaml](formalization.yaml). The manuscript is not redistributed here. No earlier formalization was used, and priority has not been investigated.

Piotr Micek is the formalization author and responsible maintainer. At his request, OpenAI Codex generated the Lean sources, adapted the arguments, ran the checks and prepared the documentation. Separately, the manuscript credits OpenAI’s GPT-6.3 Astra for finding the informal proofs. No separate human review of this version has been reported.

Local verification included compilation, axiom inspection, statement comparison and all six kernel checks bundled with the pinned Lean release. The local execution environment could not launch Bubblewrap. Comparator was run locally without its sandbox. The [Palomar submission service](https://submit.palomar-registry.org/) performs its own verification of a pinned public commit. This project makes no claim of registry acceptance.

Released under the [Apache License 2.0](LICENSE).

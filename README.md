# The maximum number of four-edge-colorings of a four-regular bipartite graph

**Version 2.1 · January 3, 2027 · Jong Geon Moon**

[Manuscript (PDF)](paper/latin_square_four_rows.pdf) · [LaTeX source](paper/latin_square_four_rows.tex) · [Verification archive](https://zenodo.org/records/25901659/files/latin_square_verification.zip?download=1) · [Lean verification guide](lean/README.md) · [Citation](CITATION.cff)

The paper determines the exact maximum and the maximizing graph in every residue class. [Version 1.2](https://doi.org/10.5281/zenodo.25863492) gives the bound $576^{n/4}$ and characterizes equality.

In version 2.1, Section 2 counts the 576 colorings of $K_{4,4}$ using perfect matchings. The correspondence with Latin rectangle completions now appears in Section 6. The mathematical results and verification code are unchanged.

Please cite version 2.1 using [10.5281/zenodo.25901659](https://doi.org/10.5281/zenodo.25901659). The [DOI for all versions](https://doi.org/10.5281/zenodo.25862053) resolves to the latest version.

## Main results

Write $F_4(G)$ for the number of proper edge colorings with four labeled colors. Let $M(n)$ be its maximum over simple four-regular bipartite graphs with $n$ vertices in each part. For $n=4q+r$ with $q\ge1$ and $0\le r<4$,

$$
M(n)=T(n)=576^{q-1}c_r,\qquad M(n+4)=576M(n).
$$

The maximizing graph consists of $q-1$ copies of $K_{4,4}$ and one copy of $H_{4+r}$. It is unique up to graph isomorphism. Take complements inside the corresponding complete bipartite graph and let $I_j$ be a perfect matching on two parts of size $j$.

| $r$ | $H_{4+r}$ | $c_r$ |
|---:|---|---:|
| 0 | $K_{4,4}$ | 576 |
| 1 | $K_{5,5}-I_5$ | 1,344 |
| 2 | $\overline{3K_{2,2}}$ | 5,376 |
| 3 | $\overline{K_{3,3}\sqcup (K_{4,4}-I_4)}$ | 13,824 |

For connected graphs of width $n\ge12$, the paper proves $F_4(G)\le(449/100)^n$. A separate estimate at width fifteen gives strict inequality against $T(15)$ even there. The proof chooses a first perfect matching that maximizes the number of colorings left on the cubic graph. It combines two bounds for this same partition and improves a rate at all widths simultaneously. The supplement also proves the recurrence by weighting first matchings.

The maximum number of completions of an $(n-4)\times n$ Latin rectangle is $T(n)$. Equality depends only on the graph of missing column-symbol incidences. Many prefixes can have the same graph. For example, Figure 3 attains **191,102,976** completions at width twelve.

## What the Lean theorems assume

[Main.lean](lean/LatinSquareBound/Main.lean) gives the final statements with three explicit literature inputs.

1. [Brégman's permanent bound](https://www.mathnet.ru/eng/dan37755) for square zero-one matrices with positive row sums. The degree-four equality criterion is derived in Lean.
2. [Ivanov, Theorem 3.1(4)](https://www.mathnet.ru/eng/znsl7026) for connected simple cubic bipartite graphs of width $m\ge4$. Lean handles $K_{3,3}$ directly.
3. [McKay and Wanless, §6](https://arxiv.org/pdf/0909.2101#page=7) and [Table 4](https://arxiv.org/pdf/0909.2101#page=9) for the degree-four unordered maxima at widths six through eleven and uniqueness up to isomorphism. Lean derives the conversion by $4!$ and strictness for connected graphs at widths eight through eleven.

The graph cuts, doubled graphs, finite estimates, extremal constructions and completion counts are proved in the project. Some finite decisions use `native_decide` and rely on Lean's compiler. The [verification guide](lean/README.md) explains how to inspect both the hypotheses and the axiom reports.

## Reproduce the checks

The archive `paper/latin_square_verification.zip` contains the source tree required for these commands, including the paper and its sources. Run from the repository root or the extracted directory. The two scripts need only Python 3.10 or newer and its standard library. Keep assertions enabled.

```sh
python3 -B scripts/verify_recurrence.py
python3 -B scripts/verify_four_rows.py
```

The [v2 checker](scripts/verify_recurrence.py) uses exact rational comparisons and an independent count by pairs of 2-factors. It checks the two sequences of rates, all 26 partitions at widths twelve and fifteen, the small graphs, the 862 local patterns, and the finite estimates in the weighted proof. It also enumerates the extremizers at widths six and seven. The full enumeration at widths eight through eleven is taken from the cited paper. The [earlier checker](scripts/verify_four_rows.py) retains the cubic enumeration and the width-twelve witness.

Install [Elan](https://lean-lang.org/install/manual/) and run the following commands from the root. The project pins Lean and Mathlib to `v4.36.0`. On first use Lake needs access to the dependencies recorded in [the manifest](lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckRecurrence.lean
```

The last command prints theorem signatures, definitions of the inputs and axiom dependencies. Start with `Main.maximum_step` for the recurrence, `Main.weighted_step` for its alternative proof and `Main.inputs` for the hypotheses of the weighted reduction.

## Build the manuscript

The [source](paper/latin_square_four_rows.tex) contains the figures and bibliography. With a TeX installation including `amsart`, TikZ, `placeins` and `latexmk`, run from the root.

```sh
mkdir -p build/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build/paper paper/latin_square_four_rows.tex
```

The result is `build/paper/latin_square_four_rows.pdf`.

## Licenses

The Lean and Python source code is licensed under the [MIT License](LICENSE).
The manuscript and accompanying documentation are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

## Appendix

### Finite enumeration of cubic components

Let $H$ be a connected simple cubic bipartite graph with $m$ vertices in each part. Write $F_3(H)$ for the number of proper edge colorings of $H$ with three labeled colors. The manuscript uses [Ivanov's Theorem 3.1(4)](https://doi.org/10.1007/s10958-023-06667-9) directly. As an independent check, the [verification script](scripts/verify_four_rows.py) enumerates the cases $4\le m\le7$.

**Generating the graphs.** By Hall's theorem, $H$ has a perfect matching. Removing it leaves a disjoint union of even cycles whose half-lengths form a partition of $m$ into parts of size at least two. For each such partition, the script constructs one representative of the cycle union. On a cycle of length $2\ell$, it joins left vertex $i$ to right vertices $i$ and $i+1$, with indices taken modulo $\ell$.

The script adds each perfect matching of the bipartite complement in turn and retains the connected graphs. The cycle lengths determine the cycle union up to relabeling within each part. Under the same relabeling, the removed matching appears among those added back, so the enumeration covers every isomorphism class. The script discards duplicate biadjacency matrices, but several distinct matrices can represent the same graph up to isomorphism.

**Counting the colorings.** For each retained matrix, the script computes $F_3(H)$ in two ways.

1. Fix the first color class to be a perfect matching $M$. Each cycle of $H-M$ admits two alternating colorings with the remaining colors. Summing over all perfect matchings gives $F_3(H)=\sum_M 2^{c(H-M)}$, where $c(H-M)$ counts the cycles.
2. At each successive left vertex, try all six assignments of the three colors to its incident edges. Reject an assignment whenever it repeats a color at a right vertex.

The two counts agree on all **2,573 distinct matrices**. For each of the four part sizes, at least one graph attains Ivanov's upper bound of $2^m+8$ for even $m$ and $2^m+4$ for odd $m$.

| Part size $m$ | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|
| Distinct generated matrices | 5 | 24 | 304 | 2,240 |
| Maximum $F_3(H)$ | 24 | 36 | 72 | 132 |
| Ivanov's upper bound | 24 | 36 | 72 | 132 |

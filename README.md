# A sharp bound on four-edge-colorings of four-regular bipartite graphs

How many proper four-edge-colorings can a simple four-regular bipartite graph have? This repository contains the manuscript, its verification code, and the application to completing the last four rows of a Latin square.

[Read the manuscript (PDF)](paper/latin_square_four_rows.pdf) · [LaTeX source](paper/latin_square_four_rows.tex) · [Citation](CITATION.cff)

## Main results

- A simple four-regular bipartite graph with $n\ge4$ vertices in each part has at most $576^{n/4}$ proper edge colorings with four labeled colors. Equality holds precisely for disjoint unions of copies of $K_{4,4}$. The inequality is strict when $4\nmid n$.
- Over all $8\times12$ Latin rectangles, the largest number of completions is **191,102,976**. Using the same reduced seven-row count, the bound for $R_{12}$ goes from approximately $5.03067\times10^{47}$ under row-by-row Brégman to less than $8.343\times10^{46}$ in the manuscript. [OEIS A401310](https://oeis.org/A401310)

## Reproduce the finite checks

Run from the repository root with Python 3. The script uses the standard library and generates its graph inputs locally.

```sh
python3 scripts/verify_four_rows.py
```

The program compares [two ways to count edge colorings](#finite-enumeration-of-cubic-components) of small cubic bipartite graphs, checks the eight-row example and the two-column calculations, and evaluates the order-12 bound with exact arithmetic. A successful run ends with `All finite checks passed.` The general argument is in the manuscript.

## Build the Lean proofs

Install [Elan](https://lean-lang.org/install/manual/) to manage the Lean toolchain. The project pins Lean and Mathlib to `v4.36.0`. On a fresh checkout, run these commands from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

The cache command downloads precompiled Mathlib files. For subsequent builds, run `lake build` from `lean/`. The [Lean verification guide](lean/README.md) lists the results checked by Lean and the hypotheses each proof uses.

## Build the manuscript

Run from the repository root with `latexmk` and a TeX distribution that provides `pdflatex` and the packages imported in the source.

```sh
mkdir -p build/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build/paper paper/latin_square_four_rows.tex
```

The build writes `build/paper/latin_square_four_rows.pdf`.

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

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

The program compares two counts of ordered decompositions for small cubic bipartite graphs, checks the eight-row example and the two-column calculations, and evaluates the order-12 bound with exact arithmetic. A successful run ends with `All finite checks passed.` The general argument is in the manuscript.

The Lean 4 sources cover the exact finite checks and document the graph estimates and remaining formalization work. [Lean verification guide](lean/README.md)

## Build the manuscript

Run from the repository root with `latexmk` and a TeX distribution that provides `pdflatex` and the packages imported in the source.

```sh
mkdir -p build/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build/paper paper/latin_square_four_rows.tex
```

The build writes `build/paper/latin_square_four_rows.pdf`.

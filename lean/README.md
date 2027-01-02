# Lean verification of the exact maximum

The default target [LatinSquareBound](LatinSquareBound.lean) imports the new results and the earlier four-row argument. Lean and Mathlib are pinned to `v4.36.0`. In this directory run

```sh
lake exe cache get
lake build
lake env lean CheckRecurrence.lean
```

On a fresh checkout the first command obtains the precompiled Mathlib files. [CheckRecurrence.lean](CheckRecurrence.lean) imports the built library, prints definitions and signatures and reports the axioms used by 45 declarations. To inspect a particular result, open `LatinSquareBound` and `LatinSquareBound.Recurrence`.

## Which theorems to inspect

[Main.lean](LatinSquareBound/Main.lean) instantiates the reductions. The definition `maximum n` is the supremum of counts attained by four-regular relations on two copies of `Fin n`. A relation has at most one edge per pair. [Certified.greatest](LatinSquareBound/Certified.lean) proves attainment and the upper bound. This distinguishes the recurrence for the actual maximum from `target_step`, which only manipulates the formula.

| Statement | Declaration |
|---|---|
| Exact maximum and recurrence for $n\ge4$ | `Main.exact_maximum`, `Main.maximum_step` |
| Uniqueness of the maximizing graph up to graph isomorphism | `Main.extremal_unique` |
| $F_4(G)\le(449/100)^n$ for connected graphs of width $n\ge12$ | `Main.connected_rate` |
| Maximum number of ordered completions of an $(n-4)\times n$ rectangle | `Main.rectangle_maximum` |
| Bound on completions with $k+4\le n$ and on labeled Latin squares | `Main.prefix_bound`, `Main.square_bound` |
| Inputs of the earlier reduction, and its second proof of both formulas | `Main.inputs`, `Main.weighted_maximum`, `Main.weighted_step` |

The [extremal witnesses](LatinSquareBound/Extremal.lean) are explicit zero-one matrices. [Exact.lean](LatinSquareBound/Exact.lean) proves `target_attained` without upper-bound hypotheses. [Unique.lean](LatinSquareBound/Unique.lean) assembles the component isomorphisms, allowing the two shores to be interchanged. Uniqueness concerns the graph of missing incidences. Two Latin prefixes realizing that graph need not be identical.

## Inputs from the literature

The three propositions are explicit parameters. Their definitions and the complete citations are available in the source files and [manuscript](../paper/latin_square_four_rows.tex).

| Proposition | Exact scope | Derived inside the project |
|---|---|---|
| [Bregman](LatinSquareBound/Literature.lean) | Row-degree bound on the permanent of a square zero-one matrix with positive row sums | `rows` handles empty matching sets. `four` recovers the degree-four equality implication. `Main.earlier` gives the one-row estimates at higher degrees. |
| [Ivanov](LatinSquareBound/Main.lean) | At most $2^m+6+2(-1)^m$ labeled proper three-edge-colorings for connected simple cubic bipartite graphs of width $m\ge4$ | `cubic` converts the count and handles width three. |
| [McKayWanless](LatinSquareBound/Seeds.lean) | Upper bounds of 224, 576, 13,824, 32,256, 129,024 and 331,776 unordered decompositions for widths 6 to 11, and uniqueness at equality | `ordered_count` accounts for the factor of 24 exactly once. `seeds` proves `InitialCases`, including strictness at connected widths 8 to 11. |

Inputs to intermediate results can be seen in `#check` and `#print`. In particular, `Recurrence.maximum_step` in [Exact.lean](LatinSquareBound/Exact.lean) still states the reusable implication with `InitialCases` and `GraphInputs`. Its application in `Main.weighted_step` supplies both. No user-defined global axiom supplies any of the three literature statements.

## Proof map

1. [Components](LatinSquareBound/Components.lean) and [Reduction](LatinSquareBound/Reduction.lean) express the counts by actual connected components. The widths are the sorted list for the residual graph of the chosen first matching.
2. [Star](LatinSquareBound/Star.lean) derives the $0.81$ bound on the normalized number of perfect matchings. [StarTable](LatinSquareBound/StarTable.lean) checks the finite incidence patterns. [Glue](LatinSquareBound/Glue.lean) applies [Cut.contraction_sq](LatinSquareBound/CutInequality.lean) to actual labelings. `Glue.factor_cut` and `Glue.matching_cut` cover colors and membership bits. [PiecesSmall](LatinSquareBound/PiecesSmall.lean) and [PiecesFive](LatinSquareBound/PiecesFive.lean) handle small doubles.
3. [RateGraph](LatinSquareBound/RateGraph.lean) chooses a matching maximizing the residual coloring count. [RateCuts](LatinSquareBound/RateCuts.lean) supplies the caps for its very same partition. [Rates](LatinSquareBound/Rates.lean) proves both sequences of rational estimates and checks widths twelve and fifteen. The induction runs over successive estimates valid at all widths, so a double may be larger than its source.
4. The alternative proof uses [RealCuts](LatinSquareBound/RealCuts.lean) to construct `Doubles` and `CutData`. Its `connected_strict` first applies [Bootstrap](LatinSquareBound/Bootstrap.lean) using a rough estimate for large doubles. [Weighted](LatinSquareBound/Weighted.lean) proves `matching_estimates` and `graph_inputs` from the event counts, forced matchings and two-piece cuts. [Recurrence](LatinSquareBound/Recurrence.lean) verifies the finite weighted bounds. The two proofs share lemmas, computations and literature inputs.
5. [Exact](LatinSquareBound/Exact.lean) realizes every four-regular residual graph by a Latin rectangle via Hall's theorem. [Certified](LatinSquareBound/Certified.lean) identifies `AppendedRows` with ordered factorizations by a bijection. [Total](LatinSquareBound/Total.lean) allows a nonnegative bound for the last four rows. `Main.prefix_bound` and `Main.square_bound` instantiate it with the exact value $T(n)$.

## Trust and reproduction

The printed theorem types describe mathematical assumptions. The `#print axioms` output describes the dependencies of their proofs. The inspected results use only Lean's standard `propext`, `Classical.choice` and `Quot.sound` and, where finite decisions are compiled, the implementation-generated `native_decide` entries. The latter require trust in the compiler and evaluator. The package contains no project axiom or unfinished proof.

The [Python checks](../scripts/verify_recurrence.py) use independent finite enumerations and exact arithmetic. They do not establish the literature theorems.

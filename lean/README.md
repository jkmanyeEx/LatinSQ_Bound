# Lean verification for the four-row bound

The project pins Lean 4 and Mathlib to `v4.36.0`. Build from `lean/` with `lake build`. On a fresh checkout, `lake exe cache get` obtains the matching Mathlib cache. The aggregate module `LatinSquareBound` imports the proof sources.

The table lists the main statements checked by the build and the hypotheses they use.

| Manuscript result | Lean declaration | Input or remaining proof |
| --- | --- | --- |
| Small graph counts, cubic table, and component partitions at width 12 | `Finite.small_factorizations`, `Finite.cubic_table`, `Finite.partitions_complete`, `Finite.component_product_twelve` | For part sizes 4 through 7, `Finite.cubic_table` checks the number of distinct generated matrices and the maximum ordered count. The [README appendix](../README.md#finite-enumeration-of-cubic-components) explains why the enumeration covers every isomorphism class. |
| Candidate blocks and the exceptional matching at width 12 | `candidate_eq_of_overlap`, `candidate_card_bound`, `surviving_four_unique` | The graph is 4-regular. |
| Sharp bound at width 12 and the eight-row construction | `four_row_twelve`, `rectangle12_completion_count` | The upper bound takes `BregmanFourEstimate` and `ConnectedCubicEstimate`. The construction gives exactly `191102976` by multiplying the three `K₄,₄` counts. |
| General four-row bound, equality and strictness | `four_row_general`, `four_row_strict_of_not_dvd`, `rectangle_attains_of_multiple` | The upper bound and its strict version use the row-degree form of Brégman's inequality in addition to the Brégman equality criterion and Ivanov bound. The construction supplies equality at every positive width divisible by four. |
| Completions with at least four rows left and the bound for labeled Latin squares | `residual_regular`, `repeated_row_bound`, `labeled_square_bound` | The repeated bound applies to the residual graph. It uses the four-row bound and one-row Brégman estimates at degrees at least five. |
| Four-row improvement at width 12 and the width-eight comparison | `Finite.four_row_improvement_twelve`, `Finite.width_eight_conversion` | The last four row-by-row factors at width 12 multiply to six times the sharp bound. At width eight the calculation orders the factors in McKay and Wanless's reported maximum. |

`separated_block_estimate` restricts matchings to the graph remaining after their forced edges are fixed. It applies `BlockPacking.pack` to find separated blocks and `LocalMatching.LabeledBlock.count` to bound the number of extensions from the residual degree deficits. The proof checks the local pattern counts with `decide` and uses `BregmanEstimate` for Brégman's row-degree inequality. [Forcing.lean](LatinSquareBound/Forcing.lean) · [BlockPacking.lean](LatinSquareBound/BlockPacking.lean) · [LocalMatching.lean](LatinSquareBound/LocalMatching.lean)

The published inputs are Brégman's inequality with its equality criterion and Ivanov's Theorem 3.1(4) for connected simple cubic bipartite graphs. Each appears as a hypothesis in the applicable statement. For a connected component on $2m$ vertices with $m\ge3$, Ivanov's bound is $2^m+8$ for even $m$ and $2^m+4$ for odd $m$. The reduction to the cubic weight is formalized in `cubic_numeric_bound` and the width-12 partition products in `Finite.component_table`. [Brégman](https://www.mathnet.ru/eng/dan37755) · [Equality criterion, Alon–Friedland](https://arxiv.org/abs/0803.2578) · [Ivanov](https://www.mathnet.ru/eng/znsl7026)

Some finite enumerations use `native_decide`. Those declarations rely on Lean’s compiled evaluation. Use `#print axioms` on an imported declaration to inspect its dependencies. [Lean proof validation](https://lean-lang.org/doc/reference/latest/find/?domain=Verso.Genre.Manual.section&name=validating-proofs)

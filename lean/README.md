# Lean verification for the four-row bound

The project pins Lean 4 and Mathlib to `v4.36.0`. Build from `lean/` with `lake build`. On a fresh checkout, `lake exe cache get` obtains the matching Mathlib cache. The aggregate module `LatinSquareBound` imports the proof sources.

The aggregate module passes `lake build` and the Lean server's `lake setup-file` command with the pinned toolchain. The table describes the statements checked by the build and their hypotheses.

| Manuscript result | Lean declaration | Input or remaining proof |
| --- | --- | --- |
| Small graph counts, cubic table, and component partitions at width 12 | `Finite.small_factorizations`, `Finite.cubic_table`, `Finite.partitions_complete`, `Finite.component_product_twelve` | The cubic table computes over the generated cycle-plus-matching representatives. The coverage argument for every cubic graph is in Appendix B of the manuscript. |
| Candidate blocks and the exceptional matching at width 12 | `candidate_eq_of_overlap`, `candidate_card_bound`, `surviving_four_unique` | The graph is 4-regular. |
| Sharp bound at width 12 and the eight-row construction | `four_row_twelve`, `rectangle12_completion_count` | The upper bound takes `BregmanFourEstimate` and `ConnectedCubicEstimate`. The construction gives exactly `191102976` by multiplying the three `K₄,₄` counts. |
| General four-row bound, equality and strictness | `four_row_general`, `four_row_strict_of_not_dvd`, `rectangle_attains_of_multiple` | The upper bound and its strict version additionally take `SeparatedBlockEstimate`. The construction supplies equality at every positive width divisible by four. |
| Bounds for all labeled and reduced Latin squares | `labeled_reduced_count`, `latin_square_bounds` | The upper bounds take one-row Brégman estimates at degrees at least five and the four-row estimate. |
| Degree-five bound and reduced count at width 12 | `Finite.two_column_profiles`, `Finite.two_column_floors`, `Finite.two_column_totals`, `reduced_twelve_of_estimates` | The pair profiles, floors, and totals are finite checks. The uniform `97240` graph bound still enters `reduced_twelve_of_estimates` as a hypothesis. The published seven-row count is a separate input. |
| Exact arithmetic for the width-12 bounds and the width-eight comparison | `Finite.reduced_twelve_arithmetic`, `Finite.rowwise_baseline_twelve`, `Finite.improvement_arithmetic`, `Finite.width_eight_conversion` | The five-row baseline and revised upper bound use the same seven-row count and division by 5!. The width-eight calculation orders the factors in McKay and Wanless's reported maximum. |

`SeparatedBlockEstimate` in [Forcing.lean](LatinSquareBound/Forcing.lean) states the forced-matching estimate with `t` separated blocks. The proof that graph deletion and packing supply this input remains to be formalized. The seven-color partition and weighted-sum argument consume that input. The degree-five proof also needs the link from the two-column profiles and the remaining overlap cases to the count of perfect matchings of an arbitrary 5-regular graph.

The published inputs are Brégman’s inequality and equality criterion, Ivanov’s Theorem 3.1(4) for connected simple cubic graphs, and James Staff’s seven-row count. Each appears as a hypothesis in the applicable statement. For a connected component on $2m$ vertices with $m\ge3$, Ivanov's bound is $2^m+8$ for even $m$ and $2^m+4$ for odd $m$. The reduction to the cubic weight is formalized in `cubic_numeric_bound` and the width-12 partition products in `Finite.component_table`. [Brégman](https://www.mathnet.ru/eng/dan37755) · [Equality criterion, Alon–Friedland](https://arxiv.org/abs/0803.2578) · [Ivanov](https://www.mathnet.ru/eng/znsl7026) · [OEIS A401310](https://oeis.org/A401310) · [Staff's computation transcript](https://oeis.org/A401310/a401310.txt)

Some finite enumerations use `native_decide`. Those declarations rely on Lean’s compiled evaluation. Use `#print axioms` on an imported declaration to inspect its dependencies. [Lean proof validation](https://lean-lang.org/doc/reference/latest/find/?domain=Verso.Genre.Manual.section&name=validating-proofs)

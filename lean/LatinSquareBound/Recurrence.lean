module

public import LatinSquareBound.Bounds
public meta import LatinSquareBound.Finite

/-!
# Finite reductions for the weighted proof of the exact maximum

This module verifies finite calculations and numerical reductions. The comments
record the original weighted argument. RealCuts and Weighted supply the graph
inputs, sometimes by weaker local estimates with the same final constants.
Main.weighted_step uses Brégman, Ivanov (Theorem 3.1(4)) and McKay–Wanless
(2005, §6, Table 4). The earlier four-row theorem is proved in Forcing.
The finite certificates using `native_decide` depend on the Lean compiler.

Let G be simple, four-regular and bipartite. Write n for the size of either part,
b = 24^(1/4) and F for the number of proper edge colourings with four labelled colours.
The proposed maximum at 4q+r (q ≥ 1, 0 ≤ r < 4) is 576^(q-1) times base r.
McKay–Wanless count unordered factorizations, so multiply by 24 once per graph.
At n=4 use K₄,₄ and at n=5 use K₅,₅ minus a matching. Both counts also appear in
Finite.small_factorizations. Unions attain the proposed value by adding copies of K₄,₄.

Every component is balanced by regularity, and has width at least four by simplicity.
Since colourings multiply over components, target_mul_le reduces the upper bound to
connected graphs. Widths through eleven follow from the initial counts and Table 4.
Multiples of four follow from four_row_general. For connected graphs of every remaining
width the argument below gives a strict bound. It uses the first-colour identity

    F(G) = ∑_{M perfect matching} F₃(G−M).

The last theorem combines the estimates, with the graph inputs explicitly listed.
-/

public section

namespace LatinSquareBound.Recurrence

open LatinSquareBound.Finite

/-- Ordered maxima at widths 4 through 7. -/
@[expose] def base : ℕ → ℕ
  | 0 => 576
  | 1 => 1344
  | 2 => 5376
  | _ => 13824

/-- Target for n ≥ 4. -/
@[expose] def target (n : ℕ) : ℕ := 576 ^ (n / 4 - 1) * base (n % 4)

/-- Conversion of the k = 4 entries of McKay–Wanless Table 4 for n = 6 through 11. -/
theorem table_conversion :
    [6, 7, 8, 9, 10, 11].map target =
      [224, 576, 13824, 32256, 129024, 331776].map (24 * ·) := by decide

/-- Explicit width-six and width-seven witnesses. Their bipartite complements are
three K₂,₂ components and K₃,₃ together with K₄,₄ minus a perfect matching, respectively. -/
theorem residual_witnesses :
    factorizations 4 [60, 60, 51, 51, 15, 15] = 5376 ∧
    factorizations 4 [120, 120, 120, 15, 23, 39, 71] = 13824 := by native_decide

/-- The target has the required recurrence at every width in the question. -/
theorem target_step {n : ℕ} (hn : 4 ≤ n) : target (n + 4) = 576 * target n := by
  unfold target
  rw [show (n + 4) % 4 = n % 4 by omega, show (n + 4) / 4 - 1 = n / 4 - 1 + 1 by omega,
    pow_succ', mul_assoc]

/-- A disconnected graph cannot give the first counterexample. -/
theorem target_mul_le {a c : ℕ} (ha : 4 ≤ a) (hc : 4 ≤ c) :
    target a * target c ≤ target (a + c) := by
  have carry : ∀ i j : Fin 4, base i * base j ≤
      576 ^ (1 + (i.val + j.val) / 4) * base ((i.val + j.val) % 4) := by decide
  have h := carry ⟨a % 4, by omega⟩ ⟨c % 4, by omega⟩
  dsimp at h
  have he : (a + c) / 4 - 1 =
      (a / 4 - 1 + (c / 4 - 1)) + (1 + (a % 4 + c % 4) / 4) := by omega
  unfold target
  rw [he, show (a + c) % 4 = (a % 4 + c % 4) % 4 by omega, mul_mul_mul_comm, ← pow_add,
    pow_add _ (a / 4 - 1 + (c / 4 - 1)), mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-!
## A cut consisting of matching edges

Fix a perfect matching M and partition the vertices by the components of G−M.
All edges between parts belong to M. For a part S use the induced graph G[S], including
any internal edges of M. Double it with a reflected copy (bipartition reversed), joining
each vertex of internal degree three to its copy. The double D(S) is simple, bipartite
and four-regular. For either the number of perfect matchings or the number of colourings,

    count(G) ≤ ∏_S sqrt(count(D(S))).

Indeed, prescribe a colour on each crossing edge, or a selection bit for a matching.
For each part count compatible internal assignments as a function of its incident labels.
Sum the product over labels. Each variable occurs in just two distinct factors. Apply
Cauchy–Schwarz in that variable, replacing the two factors by their partial ℓ² norms,
and continue. The squared norm of each original factor counts exactly its double.
There is no multiplicity for the gluing edges.

Call a component small if its part size is 3 or 4. The induced piece on 3+3 vertices
must be K₃,₃. On 4+4 it is K₄,₄ minus k independent edges, 1 ≤ k ≤ 4 for a proper piece.
The doubled counts below are at most 24^m / 3 for m = 3,4. A double of a width-m piece
has width 2m, hence its general bound is 576^(2m/4) = 24^m. Thus three small pieces give
F(G)/b^(2n) ≤ 1/√27 < 0.204, using connected_strict on the remaining doubles.
-/

/-- The reflected copy has the transposed biadjacency matrix. -/
def doubleRows (rows : List ℕ) : List ℕ :=
  let n := rows.length
  let indices := List.range n
  let transpose := indices.map fun j ↦ (indices.filter fun i ↦ rows[i]!.testBit j).foldl
    (fun s i ↦ s ||| (1 <<< i)) 0
  let bridge (row i : ℕ) := if (indices.filter row.testBit).length = 3 then 1 <<< i else 0
  (rows.zipIdx.map fun (r, i) ↦ r ||| (bridge r i <<< n)) ++
    (transpose.zipIdx.map fun (r, i) ↦ (r <<< n) ||| bridge r i)

/-- A small induced piece, with the k deficient vertices first on both shores. -/
def piece (m k : ℕ) : List ℕ :=
  (List.range m).map fun i ↦ ((1 <<< m) - 1) ^^^
    (if m = 4 ∧ i < k then 1 <<< i else 0)

/-- Cases K₃,₃ and K₄,₄ with respectively 1, 2, 3, 4 independent edges deleted. -/
theorem double_counts :
    ([piece 3 3] ++ [1, 2, 3, 4].map (piece 4)).map
      (fun rows ↦ factorizations 4 (doubleRows rows)) = [4608, 82944, 49152, 36096, 44160] := by
  native_decide

/-!
At n = 15 the partition 5+5+5 is handled by the matching version of the cut inequality.
The complement of a cubic graph on 5+5 vertices is a 2-factor. Up to relabelling it is
the diagonal plus a derangement of type (5) or (3,2). Internal edges of M restore a
partial matching in this complement. A partial matching need not extend to a perfect
matching of the complement, so enumerate all partial matchings. At least one vertex on
each shore must remain deficient. The bound on each doubled matching count gives
sqrt(pm(D(S)))/b^5 < 0.70 for each of the three pieces.
-/

/-- Enumerate all ways of restoring disjoint edges to a cubic spanning subgraph. -/
private def restore : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | row :: rows, used =>
    let bits := (List.range 5).filter fun i ↦ !((row ||| used).testBit i)
    (0 :: bits.map (1 <<< ·)).flatMap fun bit ↦
      (restore rows (used ||| bit)).map ((row ||| bit) :: ·)

/-- The two possible complements of a cubic graph and all proper restorations. -/
def fivePieces : List (List ℕ) :=
  ([[1, 2, 3, 4, 0], [1, 2, 0, 4, 3]] : List (List ℕ)).flatMap fun p ↦
    let rows := p.zipIdx.map fun (j, i) ↦ 31 ^^^ (1 <<< i) ^^^ (1 <<< j)
    (restore rows 0).filter fun rs ↦ rs.any fun r ↦ ((List.range 5).filter r.testBit).length = 3

/-- Exact computation for the special partition of 15. The list counts
restorations with multiplicity and may repeat the same matrix. -/
theorem five_doubles :
    fivePieces.length = 243 ∧
    fivePieces.foldl (fun best rows ↦ max best (matchings (doubleRows rows)).length) 0 = 1352 ∧
      (1352 : ℕ)^2 * 10^4 < 7^4 * 24^5 := by native_decide

/-!
## A uniform saving for the first perfect matching

Let P = pm(G)/b^n. In a connected graph with n ≥ 13, P ≤ 0.81.
Choose x on either shore. Expose the four matching edges meeting its neighbours.
Encode every other vertex on the shore of x meeting these neighbours by a nonempty
4-bit mask. Each bit occurs three times among the other masks. There are at most
12 such masks. Order the masks nonincreasingly, with repetitions, to enumerate them.

For any assignment to distinct rows, delete the four columns and the four assigned rows.
An unassigned row of mask weight t has remaining degree 4−t, hence its Brégman factor
divided by b is at most (821,639,452,0)/1000 for t=1,2,3,4. An assigned row contributes
no further factor. Sum the products and divide by b⁴ = 24. In starNumerator each row
including x contributes a denominator 1000 regardless of the branch taken.

There are six exceptions to 0.81. Three other full rows force a K₄,₄ component.
In four exceptions three columns are identical. Centring at one such column puts
another full mask on the list, so the only possible exception there is K₄,₄.
The remaining list [14,13,11,7] is the incidence pattern of four triples on four
columns. If all centres have this pattern, the four rows other than x already share
two columns pairwise. They must share three, so their fourth neighbours coincide.
These five rows and five columns are a component, impossible here.
-/

/-- All nonincreasing sequences of masks with the prescribed column sums. -/
def stars : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, rem => if rem.all (· == 0) then [[]] else []
  | fuel + 1, cap, rem =>
    if rem.all (· == 0) then [[]] else
    (List.range cap).flatMap fun j ↦
      let mask := j + 1
      if rem.zipIdx.all (fun (d, i) ↦ d > 0 || !mask.testBit i) then
        let next := rem.zipIdx.map fun (d, i) ↦ if mask.testBit i then d - 1 else d
        (stars fuel mask next).map (mask :: ·)
      else []

/-- Sum of the scaled Brégman extension bounds, assigning the four columns once each. -/
def starNumerator : List ℕ → ℕ → ℕ
  | [], used => if used = 15 then 1 else 0
  | r :: rows, used =>
    let drop := [1000, 821, 639, 452, 0][((List.range 4).filter r.testBit).length]!
    let choices := (List.range 4).filter fun i ↦ r.testBit i && !used.testBit i
    drop * starNumerator rows used +
      1000 * (choices.map fun i ↦ starNumerator rows (used ||| (1 <<< i))).sum

/-- Powers clear the roots in the three upper roundings and in the degree-two deficit. -/
theorem bregman_roundings :
    (6 : ℕ)^4 * 1000^12 ≤ 24^3 * 821^12 ∧
    (2 : ℕ)^2 * 1000^4 ≤ 24 * 639^4 ∧ (1000 : ℕ)^4 ≤ 24 * 452^4 ∧
    (639 : ℕ) * 1000 ≤ 821^2 ∧ (452 : ℕ) * 1000^2 ≤ 821^3 := by decide

/-- Complete list of neighbourhood patterns for which this one-centre estimate exceeds 0.81. -/
theorem star_exceptions :
    let all := stars 12 15 [3, 3, 3, 3]
    all.length = 862 ∧
    (all.filter fun p ↦ 81 * 24 * 1000^(p.length + 1) < 100 * starNumerator (15 :: p) 0) =
      [[8, 8, 8, 7, 7, 7], [11, 11, 11, 4, 4, 4], [13, 13, 13, 2, 2, 2],
       [14, 13, 11, 7], [14, 14, 14, 1, 1, 1], [15, 15, 15]] := by native_decide

/-!
## Matching bounds at a small piece

A candidate is a vertex set occurring as a small component of G−M for at least one
matching. Its entire boundary is a matching. Write m for its width and k for the number
of boundary edges in each direction. For an arbitrary first matching let t be the
number used in each direction. Select the two sets of t endpoints, then a perfect
matching of the remaining internal submatrix. This gives the counts below.

Deleting all the fixed endpoints removes m+t vertices on each shore. The remaining
left degree deficit is at least k−t + t max(3−t,0). Unused boundary edges
at deleted right vertices contribute k−t, and each of the t deleted right exterior
vertices has three neighbours outside the piece, at most t of them deleted.
Use b⁻¹ ≤ 0.452 and a loss factor 0.821 per deficit unit by bregman_roundings.
Their sum bounds P, and just the final term bounds the mass of matchings making the
candidate a component. Here mass always means the number divided by b^n.
-/

/-- Remove the selected rows and columns, compressing column indices for Finite.matchings. -/
private def minorCount (rows : List ℕ) (left right : List ℕ) : ℕ :=
  let keep := (List.range rows.length).filter fun i ↦ !right.contains i
  let minor := (rows.zipIdx.filter fun (_, i) ↦ !left.contains i).map fun (r, _) ↦
    keep.zipIdx.foldl (fun s (j, i) ↦ if r.testBit j then s ||| (1 <<< i) else s) 0
  (matchings minor).length

/-- Counts indexed by the equal number of selected exterior edges in either direction. -/
def localCounts (m k : ℕ) : List ℕ :=
  (List.range (k + 1)).map fun t ↦
    let sets := (List.range k).sublists.filter fun s ↦ s.length = t
    (sets.map fun l ↦ (sets.map fun r ↦ minorCount (piece m k) l r).sum).sum

/-- Normalized contribution of one local choice count, with rational upper roundings. -/
def localTerms (m k : ℕ) : List ℚ :=
  (localCounts m k).zipIdx.map fun (count, t) ↦
    count * (452/1000 : ℚ)^(m+t) * (821/1000 : ℚ)^(k-t + t*(3-t))

/-- Total mass and mass of forced matchings, in thousandths. -/
theorem local_bounds :
    [(3,3), (4,1), (4,2), (4,3), (4,4)].map (fun (m,k) ↦ localCounts m k) =
      [[6,18,9,1], [18,6], [14,20,2], [11,33,15,1], [9,44,42,12,1]] ∧
    [(3,3,760,9), (4,1,700,77), (4,2,690,12), (4,3,690,12), (4,4,690,2)].all
      (fun (m,k,p,e) ↦ let w := localTerms m k
                       decide (1000 * w.sum ≤ p ∧ 1000 * w.getLast! ≤ e)) = true := by
  native_decide

/-!
Distinct candidates on 3+3 vertices are disjoint. More generally, consider a cut with
matching boundary splitting any small piece. The two sides within the piece both have
minimum degree two, so each has at least four vertices. For a 4+4 split they must
both induce K₂,₂, and the piece must be cubic (all vertices have at most one other
edge inside it). Thus k < 4 precludes splitting a width-four piece. If two candidates
intersect with one contained strictly in the other, applying the same argument to the
larger one would force a 3+3 set to have four vertices. Consequently the unsplittable
pieces are disjoint from every other candidate. Two distinct width-four pieces with
k = 4 containing a given left vertex must use different triples of its four neighbours
since their intersection has only two vertices on the right. There are at most n such pieces
by counting incidences on the left.

If k = 1 occurs in width four, both crossing edges have the same colour in every
colouring, by balance on the two shores. Permuting colours gives F(G) as four times
the contribution of first matchings containing those edges. Use the 0.077 bound.
Otherwise the union bound for the mass E of matchings with a small residual component
is (9 floor(n/3) + 12 floor(n/4) + 2n)/1000. At n=15 this is at most 0.12, and
at most 0.045 if there is no width-four candidate. Without candidates E = 0.
-/

/-- Uniform union bounds, excluding the two-edge cut which is treated separately. -/
theorem rare_mass {n : ℕ} (hn : n ≤ 31) :
    9 * (n / 3) + 12 * (n / 4) + 2*n ≤ 240 ∧
    (n = 15 → 9 * (n / 3) + 12 * (n / 4) + 2*n ≤ 120 ∧ 9 * (n / 3) ≤ 45) := by omega

/-- A separate check using disjointness across both unsplittable widths. -/
theorem joint_rare_mass {a b c n : ℕ} (hu : 3*a + 4*b ≤ n) (hs : c ≤ n) :
    9*a + 12*b + 2*c ≤ 5*n := by omega

/-!
## Cubic products

Apply Ivanov to each component of the graph remaining after a first matching. For a
sorted partition p of n into widths at least three the product of the numbers I(m) =
2^m + (8 for m even, 4 for m odd) bounds the number of residual colourings. We may
assume that every p contains at most two small parts, by the doubled-colouring bound.
At n ≥ 32 the product divided by b^n is bounded by 1.4² · 0.93^n. For smaller n the
two columns ordinary and exceptional use fourth powers to avoid any numerical error.
-/

/-- Number of parts of width three or four in a cubic component partition. -/
@[expose] def small (p : List ℕ) : ℕ := (p.filter (· ≤ 4)).length

/-- Bound in thousandths for F₃/bⁿ with no small components, excluding 5+5+5. -/
def ordinary (n : ℕ) : ℕ := if n = 15 then 248 else if n < 19 then 312 else 191

/-- Bound in thousandths for F₃/bⁿ with at most two small components. -/
def exceptional (n : ℕ) : ℕ := if n = 15 then 508 else if n < 19 then 679 else 416

/-- Exact integer comparison after raising to the fourth power. -/
def checkPart (n : ℕ) (p : List ℕ) : Bool :=
  let v := (1000 * (p.map cubicBound).prod)^4
  (small p > 2 || v ≤ exceptional n ^ 4 * 24^n) &&
    (small p > 0 || p == [5, 5, 5] || v ≤ ordinary n ^ 4 * 24^n)

/-- The entire finite range required before the exponential tail applies. -/
theorem partition_check : (List.range 32).all (fun n ↦
    n < 13 || n % 4 == 0 || (partitions n 3).all (checkPart n)) = true := by native_decide

/-- Apply the finite check to an arbitrary sorted partition, using partitions_complete. -/
theorem partition_bound {n : ℕ} (hn : 13 ≤ n) (hn' : n < 32) (hr : n % 4 ≠ 0)
    {p : List ℕ} (hs : p.sum = n) (hm : ∀ m ∈ p, 3 ≤ m) (ho : p.Pairwise (· ≤ ·))
    (ht : small p ≤ 2) :
    let v := 1000 * ((p.map cubicBound).prod : ℝ)
    v ≤ exceptional n * b^n ∧
      (small p = 0 → p ≠ [5, 5, 5] → v ≤ ordinary n * b^n) := by
  have all := List.all_eq_true.mp partition_check n (List.mem_range.mpr hn')
  simp [Nat.not_lt.mpr hn, hr] at all
  have hp := partitions_complete p 3 (fun m h ↦ ⟨by have := hm m h; omega, hm m h⟩) ho
  rw [hs] at hp
  have h := all p hp
  simp [checkPart, Nat.not_lt.mpr ht] at h
  have convertBound (c : ℕ) (hc : (1000 * (p.map cubicBound).prod)^4 ≤ c^4 * 24^n) :
      1000 * ((p.map cubicBound).prod : ℝ) ≤ c * b^n := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
      (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg b_pos.le n))
    rw [mul_pow (c : ℝ), ← pow_mul, Nat.mul_comm n, pow_mul, b_fourth]
    exact_mod_cast hc
  refine ⟨convertBound _ h.1, fun h0 h5 ↦ convertBound _ ?_⟩
  simpa [h0, h5] using h.2

private theorem cubic_growth {m : ℕ} (hm : 3 ≤ m) :
    (cubicBound m : ℝ) ≤ (b * (93/100))^m * (7/5 : ℝ)^(if m ≤ 4 then 1 else 0) := by
  have hbase : (205/100 : ℝ) ≤ b * (93/100) := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg b_pos.le (by norm_num))
    rw [mul_pow, b_fourth]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase m)
    (by positivity))
  by_cases h : m ≤ 4
  · interval_cases m <;> norm_num [cubicBound]
  rw [ite_eq_right h, pow_zero, mul_one]
  have aux (j : ℕ) : (cubicBound (5+j) : ℝ) ≤ (205/100 : ℝ)^(5+j) := by
    induction j using Nat.twoStepInduction with
    | zero => norm_num [cubicBound]
    | one => norm_num [cubicBound]
    | more j ih _ =>
      have step : cubicBound (5+(j+2)) ≤ 4 * cubicBound (5+j) := by
        unfold cubicBound
        rw [show 5+(j+2) = 5+j+2 by omega, pow_add, show (5+j+2)%2 = (5+j)%2 by omega]
        split <;> omega
      rw [show 5+(j+2) = 5+j+2 by omega, pow_add]
      calc
        _ ≤ 4 * (cubicBound (5+j) : ℝ) := by exact_mod_cast step
        _ ≤ 4 * (205/100 : ℝ)^(5+j) := by gcongr
        _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (205/100 : ℝ)^(5+j) by positivity]
  simpa [show 5 + (m-5) = m by omega] using aux (m-5)

/-- Product estimate before restricting the number of small components. -/
theorem cubic_envelope (q : List ℕ) (hq : ∀ m ∈ q, 3 ≤ m) :
    ((q.map cubicBound).prod : ℝ) ≤ (b * (93/100))^q.sum * (7/5 : ℝ)^(small q) := by
  induction q with
  | nil => simp [small]
  | cons m q ih =>
    obtain ⟨h, hq⟩ := List.forall_mem_cons.mp hq
    have step : small (m :: q) = (if m ≤ 4 then 1 else 0) + small q := by
      by_cases e : m ≤ 4 <;> simp [small, e, Nat.add_comm]
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, List.sum_cons, step, pow_add, pow_add,
      mul_mul_mul_comm]
    exact mul_le_mul (cubic_growth h) (ih hq) (by positivity)
      (mul_nonneg (pow_nonneg (mul_nonneg b_pos.le (by norm_num)) _) (by positivity))

/-- With at most two small components, all widths from 32 onward pass at once. -/
theorem partition_tail (p : List ℕ) (hm : ∀ m ∈ p, 3 ≤ m) (hs : small p ≤ 2)
    (hn : 32 ≤ p.sum) : ((p.map cubicBound).prod : ℝ) < (204/1000 : ℝ) * b^p.sum := by
  refine (cubic_envelope p hm).trans_lt ?_
  rw [mul_pow, mul_assoc, mul_comm (204/1000 : ℝ)]
  apply mul_lt_mul_of_pos_left _ (pow_pos b_pos _)
  have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 93/100) (by norm_num) hn
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7/5) hs
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_lt (by norm_num)

/-!
## Finishing the upper bound

It suffices to bound a connected G with n ≥ 13 and 4 ∤ n. If any M gives at least
three small components, use the doubled-colouring estimate. Otherwise every residual
partition has at most two small parts. For n ≥ 32 apply partition_tail and Brégman.

For 13 ≤ n ≤ 31, write U = ordinary n / 1000 and V = exceptional n / 1000.
Sum the residual counts with weights w(M) = 1 in the usual case. Write P for total
weight divided by b^n and E for the analogous mass of the exceptional matchings.
The following are all the cases, in order.

* If some residual partition is 5+5+5, take E = P. The matching cut estimate gives
  P ≤ 0.70³ = 0.343. The bound V still holds for every matching.
* If a width-four candidate with k = 1 exists, restrict to matchings containing its
  boundary and give them weight 4. Take E = P ≤ 4 · 0.077 < 0.343.
* Otherwise exceptional matchings are precisely those with a small residual component.
  With no candidates, P ≤ 0.810 and E = 0. With only width-three candidates, P ≤ 0.760.
  If a width-four candidate exists, P ≤ 0.690. Use rare_mass for E in these last cases.

Now F(G)/b^(2n) ≤ U P + (V−U) E. With the indicated roundings the worst bounds are

    widths           U       V       upper bound      lower bound for target/b^(2n)
    13,14,17,18      .312    .679    .325200          .388
    15               .248    .508    .202320          .204
    19 to 31, 4 ∤ n  .191    .416    .199160          .204

The case with at least three small pieces was treated separately and gives at most 1/√27.
The comparison below is strict for all cases.
Together with the component product inequality and the initial values, this proves
the proposed formula in the informal argument. The proof of finite_sum below takes
the combinatorial estimates and the specified representation of the sum as hypotheses.
-/

/-- Strict lower bound for 1000 times the normalized target. -/
def threshold (n : ℕ) : ℕ := if n % 4 = 3 then 204 else 388

private theorem target_square {n : ℕ} (hn : 4 ≤ n) :
    threshold n ^ 2 * 24^n < (1000 * target n)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 8
    · interval_cases n <;> decide
    have hc := ih (n-4) (by omega) (by omega)
    have he : threshold n = threshold (n-4) := by
      unfold threshold
      rw [show n % 4 = (n-4) % 4 by omega]
    have ht : target n = 576 * target (n-4) := by
      simpa [show n-4+4 = n by omega] using target_step (n := n-4) (by omega)
    have hp : (24 : ℕ)^n = 24^(n-4) * 24^4 := by
      rw [← pow_add, show n-4+4 = n by omega]
    rw [he, ht, hp, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hc (by decide : 0 < 24^4)).trans_eq ?_
    ring

/-- In particular, the hardest normalized target, at residue three, exceeds 0.204. -/
theorem threshold_lt_target {n : ℕ} (hn : 4 ≤ n) :
    (threshold n : ℝ) * (b^n)^2 < 1000 * (target n : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, ← pow_mul, show 2*2 = 4 by decide, ← pow_mul, Nat.mul_comm n, pow_mul, b_fourth]
  exact_mod_cast target_square hn

/-- Allowed upper bounds (P,E), both in thousandths, including the two special reductions. -/
@[expose] def limits (n : ℕ) : List (ℕ × ℕ) :=
  [(343,343), (810,0), (760, if n = 15 then 45 else 240), (690, if n = 15 then 120 else 240)]

/-- Check the comparison for every pair of bounds and every remaining width. -/
theorem final_table : (List.range 32).all (fun n ↦ n < 13 || n % 4 == 0 ||
    (limits n).all fun (p,e) ↦ decide (ordinary n ≤ exceptional n ∧
      ordinary n * p + (exceptional n - ordinary n) * e < 1000 * threshold n)) = true := by
  native_decide

/-- Compare the normalized contributions from the two classes of first matchings. -/
theorem finite_sum {n p e : ℕ} (hn : 13 ≤ n) (hu : n < 32) (hr : n % 4 ≠ 0)
    (hp : (p,e) ∈ limits n) {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G]
    (w z : PerfectMatching G → ℝ)
    (hs : (factorCount 4 G : ℝ) =
      ∑ m : PerfectMatching G, w m * (factorCount 3 (eraseMatching G m) : ℝ))
    (hP : 1000 * ∑ m, w m ≤ p * b^n) (hE : 1000 * ∑ m, z m ≤ e * b^n)
    (hc : ∀ m, 1000 * (w m * (factorCount 3 (eraseMatching G m) : ℝ)) ≤
      (ordinary n * w m + (exceptional n - (ordinary n : ℝ)) * z m) * b^n) :
    factorCount 4 G < target n := by
  have all := List.all_eq_true.mp final_table n (List.mem_range.mpr hu)
  simp [Nat.not_lt.mpr hn, hr] at all
  obtain ⟨hord, hnum⟩ := all p e hp
  have hgap : (0 : ℝ) ≤ exceptional n - (ordinary n : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hord)
  have hn' : ordinary n * (p : ℝ) + (exceptional n - (ordinary n : ℝ)) * e <
      1000 * (threshold n : ℝ) := by
    rw [← Nat.cast_sub hord]
    exact_mod_cast hnum
  have pos := pow_pos b_pos n
  have s := Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦ hc m)
  rw [← Finset.mul_sum, ← hs, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at s
  have t := add_le_add (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (ordinary n)))
    (mul_le_mul_of_nonneg_left hE hgap)
  have res : 1000000 * (factorCount 4 G : ℝ) < 1000000 * (target n : ℝ) := by
    calc
      _ ≤ 1000 * ((ordinary n * (∑ m, w m) +
          (exceptional n - (ordinary n : ℝ)) * (∑ m, z m)) * b^n) := by linarith only [s]
      _ = (ordinary n * (1000 * ∑ m, w m) +
          (exceptional n - (ordinary n : ℝ)) * (1000 * ∑ m, z m)) * b^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right t pos.le
      _ = (ordinary n * (p : ℝ) + (exceptional n - (ordinary n : ℝ)) * e) * (b^n)^2 := by ring
      _ < (1000 * (threshold n : ℝ)) * (b^n)^2 :=
        mul_lt_mul_of_pos_right hn' (pow_pos pos _)
      _ < _ := by linarith only [threshold_lt_target (n := n) (by omega)]
  exact_mod_cast (show (factorCount 4 G : ℝ) < (target n : ℝ) by linarith only [res])

/-- For the remaining small widths, the graph argument chooses a weighting and a set
of exceptional matchings. A weight of four implements the two-edge cut symmetry. -/
@[expose] def MatchingEstimates {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (n : ℕ) (parts : PerfectMatching G → List ℕ) : Prop :=
  ∃ (p e : ℕ) (w : PerfectMatching G → ℝ) (bad : Finset (PerfectMatching G)),
    (p,e) ∈ limits n ∧ (∀ m, 0 ≤ w m) ∧
    (factorCount 4 G : ℝ) = (∑ m, w m * (factorCount 3 (eraseMatching G m) : ℝ)) ∧
    1000 * (∑ m, w m) ≤ p * b^n ∧ 1000 * (∑ m ∈ bad, w m) ≤ e * b^n ∧
    ∀ m, m ∉ bad → small (parts m) = 0 ∧ parts m ≠ [5,5,5]

/-- The graph inputs are the sorted widths and Ivanov product for each residual,
the squared cut inequality after inserting the bounds on the doubles, and the local
matching estimates above. Connectedness is used when establishing those inputs. -/
theorem below_target_of_estimates {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 ≠ 0)
    {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (width : Fintype.card L = n)
    (reg : Regular G 4) (bregman : BregmanFourEstimate)
    (parts : PerfectMatching G → List ℕ)
    (profile : ∀ m, (parts m).sum = n ∧ (∀ i ∈ parts m, 3 ≤ i) ∧
      (parts m).Pairwise (· ≤ ·) ∧
      factorCount 3 (eraseMatching G m) ≤ ((parts m).map cubicBound).prod)
    (cut : ∀ m, 3 ≤ small (parts m) → 27 * factorCount 4 G ^ 2 ≤ 24^n)
    (counts : n < 32 → (∀ m, small (parts m) ≤ 2) → MatchingEstimates G n parts) :
    factorCount 4 G < target n := by
  classical
  have ht : 204 ≤ threshold n := by unfold threshold; split <;> decide
  by_cases many : ∃ m, 3 ≤ small (parts m)
  · obtain ⟨m, hm⟩ := many
    have h : (1000 * factorCount 4 G)^2 < (1000 * target n)^2 := by
      calc
        _ ≤ 204^2 * (27 * factorCount 4 G^2) := by
          rw [mul_pow, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) (cut m hm)
        _ < _ := target_square (by omega)
    by_contra! hle
    exact h.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) 2)
  have few (m) : small (parts m) ≤ 2 := Nat.le_of_not_gt (fun h ↦ many ⟨m, h⟩)
  by_cases hu : n < 32
  · obtain ⟨p, e, w, bad, hp, hw, hsum, hP, hE, good⟩ := counts hu few
    refine finite_sum hn hu hr hp G w (fun m ↦ if m ∈ bad then w m else 0) hsum hP ?_ ?_
    · simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hE
    intro m
    obtain ⟨hs, hm, ho, hi⟩ := profile m
    have h := partition_bound hn hu hr hs hm ho (few m)
    have hv : (factorCount 3 (eraseMatching G m) : ℝ) ≤
        (((parts m).map cubicBound).prod : ℝ) := Nat.cast_le.mpr hi
    rw [← mul_assoc, mul_comm 1000 (w m), mul_assoc]
    have lower := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 1000)
    by_cases hb : m ∈ bad
    · rw [ite_eq_left hb]
      convert mul_le_mul_of_nonneg_left (lower.trans h.1) (hw m) using 1
      ring
    · rw [ite_eq_right hb, mul_zero, add_zero, mul_comm _ (w m), mul_assoc]
      exact mul_le_mul_of_nonneg_left (lower.trans (h.2 (good m hb).1 (good m hb).2)) (hw m)
  have pm := (bregman G reg).1
  rw [width, ← Nat.card_eq_fintype_card] at pm
  have pos := pow_pos b_pos n
  have bound := factorCount_succ_le 3 G ((204/1000 : ℝ) * b^n) fun m ↦ by
    obtain ⟨hs, hm, _, hi⟩ := profile m
    have h := partition_tail _ hm (few m) (by omega)
    rw [hs] at h
    exact (Nat.cast_le.mpr hi).trans h.le
  have h : (factorCount 4 G : ℝ) < target n := by
    calc
      _ ≤ _ := bound
      _ ≤ _ := mul_le_mul_of_nonneg_right pm (mul_nonneg (by norm_num) pos.le)
      _ = 204 * (b^n)^2 / 1000 := by ring
      _ ≤ threshold n * (b^n)^2 / 1000 := by
        gcongr
        exact_mod_cast ht
      _ < _ := by linarith only [threshold_lt_target (n := n) (by omega)]
  exact_mod_cast h

end LatinSquareBound.Recurrence

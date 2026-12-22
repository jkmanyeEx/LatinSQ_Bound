module

public import Lean

public section

namespace LatinSquareBound.Finite

/-! Exact checks for the tables and examples in `paper/latin_square_four_rows.tex`.
Rows are bit masks. All vertices and symbols are zero-indexed. -/

private def matchingBits (width : Nat) : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | row :: rows, used => (List.range width).flatMap fun column =>
      let bit := 1 <<< column
      if row &&& bit != 0 && used &&& bit == 0 then
        (matchingBits width rows (used ||| bit)).map (bit :: ·)
      else []

def matchings (rows : List Nat) : List (List Nat) :=
  matchingBits rows.length rows 0

/-- Choose the first perfect matching, delete it, and recurse on the ordered factors. -/
def factorizations : Nat → List Nat → Nat
  | 0, rows => if rows.all (· == 0) then 1 else 0
  | degree + 1, rows => (matchings rows).foldl (fun total matching =>
      total + factorizations degree (List.zipWith (· ^^^ ·) rows matching)) 0

@[expose] def partitions (total minimum : Nat) : List (List Nat) :=
  if _total_is_zero : total = 0 then [[]]
  else (List.range (total + 1)).flatMap fun part =>
    if _valid : 0 < part ∧ minimum ≤ part then
      (partitions (total - part) part).map (part :: ·)
    else []
termination_by total
decreasing_by omega

theorem partitions_complete (parts : List Nat) (minimum : Nat)
    (lower : ∀ p ∈ parts, 0 < p ∧ minimum ≤ p) (sorted : parts.Pairwise (· ≤ ·)) :
    parts ∈ partitions parts.sum minimum := by
  induction parts generalizing minimum with
  | nil => simp [partitions]
  | cons p rest ih =>
    have hp := lower p List.mem_cons_self
    have hsum : p + rest.sum ≠ 0 := by omega
    simp only [List.sum_cons]
    rw [partitions]
    simp only [hsum, ↓reduceDIte]
    refine List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩
    simp only [hp, Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨rest,
      ih p (fun q hq => ⟨(lower q (List.mem_cons_of_mem _ hq)).1, (List.pairwise_cons.mp sorted).1 q hq⟩)
        (List.pairwise_cons.mp sorted).2, rfl⟩

private def cycleUnion (lengths : List Nat) : List Nat :=
  (lengths.foldl (fun (start, rows) length =>
    (start + length, rows ++ (List.range length).map fun i =>
      (1 <<< (start + i)) ||| (1 <<< (start + (i + 1) % length)))) (0, [])).2

private def connected (rows : List Nat) : Bool :=
  let reached := (List.range rows.length).foldl (fun seen _ =>
    rows.foldl (fun seen row => if seen &&& row != 0 then seen ||| row else seen) seen) 1
  reached == (1 <<< rows.length) - 1

private def connectedCubic (size : Nat) : List (List Nat) :=
  let full := (1 <<< size) - 1
  ((partitions size 2).flatMap fun lengths =>
    let cycles := cycleUnion lengths
    let complement := cycles.map (full ^^^ ·)
    ((matchings complement).map (List.zipWith (· ||| ·) cycles)).filter connected).eraseDups

def cubicTable (size : Nat) : Nat × Nat :=
  let graphs := connectedCubic size
  (graphs.length, graphs.foldl (fun best graph => max best (factorizations 3 graph)) 0)

theorem cubic_table : [4, 5, 6, 7].map cubicTable =
    [(5, 24), (24, 36), (304, 72), (2240, 132)] := by native_decide

theorem small_factorizations :
    factorizations 2 [12, 9, 3, 6] = 2 ∧
    factorizations 2 [12, 12, 3, 3] = 4 ∧
    factorizations 3 [7, 7, 7] = 12 ∧
    factorizations 4 [15, 15, 15, 15] = 576 ∧
    factorizations 3 [14, 13, 11, 7] = 24 ∧
    factorizations 4 [30, 29, 27, 23, 15] = 1344 := by native_decide

theorem two_K44_factorizations :
    factorizations 4 [15, 15, 15, 15, 240, 240, 240, 240] = 331776 := by native_decide

/-- The numerical bound in Ivanov, Theorem 3.1(4), used for connected simple cubic
graphs on 2m vertices when m ≥ 3. The graph theorem is an external hypothesis. -/
@[expose] def cubicBound (m : Nat) : Nat :=
  2^m + (if m % 2 = 0 then 8 else 4)

theorem component_table :
    (partitions 12 3).map (fun parts => (parts, (parts.map cubicBound).prod)) =
    [([3, 3, 3, 3], 20736), ([3, 3, 6], 10368), ([3, 4, 5], 10368),
     ([3, 9], 6192), ([4, 4, 4], 13824), ([4, 8], 6336), ([5, 7], 4752),
     ([6, 6], 5184), ([12], 4104)] := by native_decide

theorem component_product_twelve (parts : List Nat) (total : parts.sum = 12)
    (lower : ∀ p ∈ parts, 3 ≤ p) (sorted : parts.Pairwise (· ≤ ·)) :
    (parts.map cubicBound).prod ≤ 20736 ∧
      (parts ≠ [3, 3, 3, 3] → (parts.map cubicBound).prod ≤ 13824) := by
  have all : (partitions 12 3).all (fun p => decide
      ((p.map cubicBound).prod ≤ 20736 ∧ (p ≠ [3, 3, 3, 3] → (p.map cubicBound).prod ≤ 13824))) = true :=
    by native_decide
  have mem := partitions_complete parts 3 (fun p hp => ⟨by have := lower p hp; omega, lower p hp⟩) sorted
  rw [total] at mem
  exact of_decide_eq_true (List.all_eq_true.mp all parts mem)

theorem order_twelve_arithmetic :
    576^3 = (24^3 : Nat)^2 ∧ (576 : Nat)^3 = 191102976 ∧
    (24^3 - 2) * 24^3 + 20736 = (24^3 : Nat)^2 - 6912 := by decide

/-- The eight rows on `ℤ₃ × ℤ₄` in the order-twelve example. -/
def witness (row : Fin 8) (column : Fin 12) : Fin 12 :=
  ⟨4 * ((column.val / 4 + row.val / 4 + 1) % 3) +
    ((column.val + row.val) % 4), by omega⟩

theorem witness_rows : ∀ (r : Fin 8) (x y : Fin 12),
    witness r x = witness r y → x = y := by native_decide

theorem witness_columns : ∀ (c : Fin 12) (x y : Fin 8),
    witness x c = witness y c → x = y := by native_decide

theorem witness_missing : ∀ (c s : Fin 12),
    (¬ ∃ r : Fin 8, witness r c = s) ↔ c.val / 4 = s.val / 4 := by native_decide

/-- The exponent 60 clears the denominators of the three Brégman row factors. -/
@[expose] def poweredBound (s j : Nat) : Nat :=
  6^(20 * (s - j)) * 24^(15 * (8 + j - 2*s)) * 120^(12 * (2+s))

@[expose] def floorCertificate (s j h : Nat) : Prop :=
  h^60 ≤ poweredBound s j ∧ poweredBound s j < (h+1)^60

instance (s j h : Nat) : Decidable (floorCertificate s j h) := by
  unfold floorCertificate
  infer_instance

theorem two_column_floors :
    floorCertificate 1 0 3777 ∧ floorCertificate 1 1 4601 ∧
    floorCertificate 2 0 3650 ∧ floorCertificate 2 1 4446 ∧ floorCertificate 2 2 5415 ∧
    floorCertificate 3 0 3527 ∧ floorCertificate 3 1 4296 ∧ floorCertificate 3 2 5233 :=
  by decide +kernel

def pairWeights (overlap : Nat) : List Nat :=
  let outside := 5 - overlap
  [outside^2, 2 * overlap * outside, overlap * (overlap-1)]

def twoColumnTotal (s : Nat) (floors : List Nat) : Nat :=
  (List.zipWith (· * ·) (pairWeights s) floors).sum

def columnProfilesValid (overlap : Nat) : Bool :=
  let first := List.range 5
  let second := List.range overlap ++ (List.range (5-overlap)).map (5 + ·)
  let profiles := first.flatMap fun a => (second.filter (· != a)).map fun b =>
    let common := (if a < overlap then 1 else 0) + (if b < overlap then 1 else 0)
    let remaining := (List.range 12).filter fun s => s != a && s != b
    let degrees := remaining.map fun s =>
      5 - (if first.contains s then 1 else 0) - (if second.contains s then 1 else 0)
    (common, degrees)
  ((List.range 3).map (fun j => (profiles.filter (fun p => p.1 == j)).length) == pairWeights overlap) &&
    profiles.all fun (j, degrees) =>
      (List.range 3).map (fun d => (degrees.filter (· == d+3)).length) == [overlap-j, 8+j-2*overlap, 2+overlap]

theorem two_column_profiles : [1, 2, 3].all columnProfilesValid = true := by native_decide

theorem two_column_totals :
    twoColumnTotal 1 [3777, 4601, 0] = 97240 ∧
    twoColumnTotal 2 [3650, 4446, 5415] = 97032 ∧
    twoColumnTotal 3 [3527, 4296, 5233] = 97058 := by decide

theorem two_derangement_components :
    (matchings ((List.range 6).map fun i => 63 ^^^ (1 <<< i))).length = 265 ∧
    (265 : Nat)^2 = 70225 ∧ 70225 < (97240 : Nat) := by native_decide

/-- The sixth term of James Staff's published count of reduced seven-row rectangles. -/
def reducedSevenAtTwelve : Nat := 538711617897018863809985500686581760

theorem coarse_bregman_floor : (97731 : Nat)^5 ≤ 120^12 ∧ 120^12 < (97732 : Nat)^5 :=
  by decide

theorem reduced_twelve_arithmetic :
    reducedSevenAtTwelve * 97240 * 576^3 = 120 * 83423325107037049841271220411324564197888491520 ∧
    83423325107037049841271220411324564197888491520 < 8343 * (10 : Nat)^43 ∧
    reducedSevenAtTwelve * 97731 * 576^3 = 120 * 83844559708307670897133665590489109251582066688 ∧
    83844559708307670897133665590489109251582066688 < 839 * (10 : Nat)^44 := by decide

theorem improvement_arithmetic :
    (24 : Nat)^3 * 6^4 * 2^6 = 6 * 576^3 ∧ (97731 : Nat) - 97240 = 491 := by decide

/-- Integer row-by-row Brégman baseline with the same seven-row input and 5! divisor.
The second equality cross-multiplies the ratio of this bound to the revised bound. -/
theorem rowwise_baseline_twelve :
    reducedSevenAtTwelve * 97731 * 24^3 * 6^4 * 2^6 =
      120 * 503067358249846025382801993542934655509492400128 ∧
    (503067358249846025382801993542934655509492400128 : Nat) * 97240 =
      83423325107037049841271220411324564197888491520 * 6 * 97731 := by decide

/-- The ordered version of the unordered width-eight maximum reported by
McKay and Wanless, §6, Table 4. -/
theorem width_eight_conversion : 24 * 13824 = (576 : Nat)^2 := by decide

theorem round_two_rational_checks :
    (2 : Nat)^6 * 24^3 ≤ 6^8 ∧ 115^2 < (24 : Nat)^3 ∧ (24 : Nat)^3 < 120^2 ∧
    (6 : Nat)^4 < 11^3 ∧ 5*(37*16 + 7*115) < (4 : Nat)*115*16 ∧
    (32 : Nat)^2 < 115*9 ∧ 300*(2*736+120) < (736 : Nat)^2 ∧ 395 < (600 : Nat) := by decide

end LatinSquareBound.Finite

module

public import LatinSquareBound.Pieces
public import LatinSquareBound.Extremal
public import LatinSquareBound.PiecesCodes
public import Mathlib.Data.Fintype.Powerset
public meta import LatinSquareBound.Pieces
public meta import LatinSquareBound.Extremal
public meta import LatinSquareBound.PiecesCodes

/-! Classifying the induced pieces of widths three and four and bounding the number
of ordered factorizations of each reflected double. The finite certificates use
`native_decide` for the classification on four labels and the small counts. -/
public section
namespace LatinSquareBound.Pieces

open Finset Recurrence

section Relabel

variable {L R X Y : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  {G : Bipartite L R} [DecidableRel G] {H : Bipartite X Y} [DecidableRel H]

omit [Fintype L] [Fintype X] in
theorem degree_left (e : X ≃ L) (f : Y ≃ R) (iso : ∀ x y, G (e x) (f y) ↔ H x y) (x : X) :
    (leftNeighbors H x).card = (leftNeighbors G (e x)).card := by
  have h : (leftNeighbors H x).map f.toEmbedding = leftNeighbors G (e x) := by
    ext y
    obtain ⟨v, rfl⟩ := f.surjective y
    simp [iso]
  rw [← h, card_map]

omit [Fintype R] [Fintype Y] in
theorem degree_right (e : X ≃ L) (f : Y ≃ R) (iso : ∀ x y, G (e x) (f y) ↔ H x y) (y : Y) :
    (rightNeighbors H y).card = (rightNeighbors G (f y)).card := by
  have h : (rightNeighbors H y).map e.toEmbedding = rightNeighbors G (f y) := by
    ext x
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [iso]
  rw [← h, card_map]

/-- Relabelling the shores transports the deficient vertices and hence the bridges. -/
theorem double_relabel (e : X ≃ L) (f : Y ≃ R) (iso : ∀ x y, G (e x) (f y) ↔ H x y) :
    relabel (double G) (Equiv.sumCongr e f) (Equiv.sumCongr f e) = double H := by
  funext a b
  apply propext
  cases a <;> cases b <;> simp [relabel, double, iso, degree_left e f iso, degree_right e f iso]

variable [DecidableEq L] [DecidableEq R] [DecidableEq X] [DecidableEq Y]

theorem double_count (e : X ≃ L) (f : Y ≃ R) (iso : ∀ x y, G (e x) (f y) ↔ H x y) :
    factorCount 4 (double G) = factorCount 4 (double H) := by
  rw [factorCount_card, factorCount_card,
    Nat.card_congr (relabelFactors 4 (double G) (Equiv.sumCongr e f) (Equiv.sumCongr f e)),
    double_relabel e f iso]

end Relabel

/-- A complete bipartite piece with its first k diagonal edges missing. -/
@[expose] def pattern (n k : ℕ) : Bipartite (Fin n) (Fin n) :=
  fun x y ↦ ¬(x = y ∧ x.val < k)

instance (n k : ℕ) : DecidableRel (pattern n k) :=
  fun x y ↦ inferInstanceAs (Decidable (¬(x = y ∧ x.val < k)))

private theorem three_count : 3 * factorCount 4 (double (pattern 3 0)) ≤ 24^3 := by
  have h : Regular (double (pattern 3 0)) 4 := by unfold Regular; native_decide
  rw [count_eq h]
  native_decide

private theorem four_count (k : Fin 4) :
    4 * factorCount 4 (double (pattern 4 (k.val + 1))) ≤ 24^4 := by
  have h : ∀ j : Fin 4, Regular (double (pattern 4 (j.val + 1))) 4 := by
    unfold Regular
    native_decide
  rw [count_eq (h k), packed_eq]
  have cert : ∀ j : Fin 4,
      4 * packedChoices 4 (perms (double (pattern 4 (j.val + 1)))) ≤ 24^4 := by
    native_decide
  exact cert k

set_option synthInstance.maxSize 1024 in
private theorem classify_four :
    ∀ a : Fin 4 → Finset (Fin 4), (∀ x, 3 ≤ (a x).card) →
      (∀ y, 3 ≤ (univ.filter (fun x ↦ y ∈ a x)).card) → (∃ x y, y ∉ a x) →
      ∃ (k : Fin 4) (e f : Equiv.Perm (Fin 4)),
        ∀ x y, f y ∈ a (e x) ↔ pattern 4 (k.val + 1) x y := by
  native_decide

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

omit [DecidableEq L] [DecidableEq R] in
/-- An induced width-three piece is necessarily complete. -/
theorem three_iso (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hL : Fintype.card L = 3) (hR : Fintype.card R = 3) :
    ∃ (e : Fin 3 ≃ L) (f : Fin 3 ≃ R), ∀ x y, G (e x) (f y) ↔ pattern 3 0 x y := by
  let e := (Fintype.equivFinOfCardEq hL).symm
  let f := (Fintype.equivFinOfCardEq hR).symm
  have iso (x y) : G (e x) (f y) ↔ pattern 3 0 x y := by
    have h : leftNeighbors G (e x) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hR]; exact (hl _).1)
    have edge : G (e x) (f y) := mem_leftNeighbors.mp (by rw [h]; exact mem_univ _)
    simp [pattern, edge]
  exact ⟨e, f, iso⟩

omit [DecidableEq L] [DecidableEq R] in
theorem four_iso (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 4) (hR : Fintype.card R = 4) (proper : ∃ x y, ¬G x y) :
    ∃ (k : Fin 4) (u : Fin 4 ≃ L) (v : Fin 4 ≃ R),
      ∀ x y, G (u x) (v y) ↔ pattern 4 (k.val + 1) x y := by
  let e := (Fintype.equivFinOfCardEq hL).symm
  let f := (Fintype.equivFinOfCardEq hR).symm
  let H := relabel G e f
  let : DecidableRel H := by unfold H relabel; intro x y; infer_instance
  have iso (x y) : G (e x) (f y) ↔ H x y := Iff.rfl
  have l (x) : 3 ≤ (leftNeighbors H x).card := by rw [degree_left e f iso]; exact (hl _).1
  have r (y) : 3 ≤ (univ.filter (fun x ↦ y ∈ leftNeighbors H x)).card := by
    have h : 3 ≤ (rightNeighbors H y).card := by rw [degree_right e f iso]; exact (hr _).1
    simpa [rightNeighbors] using h
  have absent : ∃ x y, y ∉ leftNeighbors H x := by
    obtain ⟨a, b, hab⟩ := proper
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := f.surjective b
    exact ⟨x, y, fun h ↦ hab ((iso x y).mpr (mem_leftNeighbors.mp h))⟩
  obtain ⟨k, u, v, h⟩ := classify_four (leftNeighbors H) l r absent
  have iso' (x y) : H (u x) (v y) ↔ pattern 4 (k.val + 1) x y :=
    mem_leftNeighbors.symm.trans (h x y)
  exact ⟨k, u.trans e, v.trans f, iso'⟩

theorem double_three (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (_hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 3) (hR : Fintype.card R = 3) :
    3 * factorCount 4 (double G) ≤ 24^3 := by
  obtain ⟨e, f, iso⟩ := three_iso G hl hL hR
  rw [double_count e f iso]
  exact three_count

/-- No complete piece of width four can have an edge to another part. All other
possibilities lose at least a factor of four in the squared bound. -/
theorem double_four (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 4) (hR : Fintype.card R = 4) (proper : ∃ x y, ¬G x y) :
    4 * factorCount 4 (double G) ≤ 24^4 := by
  obtain ⟨k, e, f, iso⟩ := four_iso G hl hr hL hR proper
  rw [double_count e f iso]
  exact four_count k

theorem double_small (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (bal : Fintype.card L = Fintype.card R) (h3 : 3 ≤ Fintype.card L)
    (h4 : Fintype.card L ≤ 4) (proper : Fintype.card L = 4 → ∃ x y, ¬G x y) :
    3 * factorCount 4 (double G) ≤ 24 ^ Fintype.card L := by
  rcases (show Fintype.card L = 3 ∨ Fintype.card L = 4 by omega) with e | e
  · rw [e]
    exact double_three G hl hr e (bal.symm.trans e)
  · rw [e]
    have h := double_four G hl hr e (bal.symm.trans e) (proper e)
    omega

end LatinSquareBound.Pieces

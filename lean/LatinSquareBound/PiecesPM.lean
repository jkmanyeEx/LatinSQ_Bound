module

public import LatinSquareBound.PiecesFive
public meta import LatinSquareBound.PiecesSmall
public meta import LatinSquareBound.PiecesMatching

/-! Permanent bounds for doubles of small pieces, using the same graph
classification and row recursion as the larger finite checks. -/
public section
namespace LatinSquareBound.Pieces

open Finset

private def order (n : ℕ) : List (Fin n ⊕ Fin n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

private theorem table_four : ∀ k : Fin 4,
    2 ≤ (univ.filter fun x ↦ (leftNeighbors (pattern 4 (k.val+1)) x).card = 3).card →
    extensions ((order 4).map (leftNeighbors (double (pattern 4 (k.val+1))))) univ ≤ 304 := by
  native_decide

variable {L R : Type} [Fintype L] [Fintype R]

theorem pm_three (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (_hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 3) (hR : Fintype.card R = 3) :
    Nat.card (PerfectMatching (double G)) ≤ 82 := by
  obtain ⟨e, f, iso⟩ := three_iso G hl hL hR
  rw [matching_congr _ _ (double_relabel e f iso)]
  refine (pm_bound _ (order 3) (by decide) (by decide)).trans ?_
  native_decide

theorem pm_four (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 4) (hR : Fintype.card R = 4)
    (two : 2 ≤ (univ.filter fun x ↦ (leftNeighbors G x).card = 3).card) :
    Nat.card (PerfectMatching (double G)) ≤ 304 := by
  have proper : ∃ x y, ¬G x y := by
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) two)
    have hx' := (mem_filter.mp hx).2
    by_contra! all
    have eq : leftNeighbors G x = univ := by ext y; simp [all]
    rw [eq, card_univ, hR] at hx'
    contradiction
  obtain ⟨k, e, f, iso⟩ := four_iso G hl hr hL hR proper
  rw [matching_congr _ _ (double_relabel e f iso)]
  refine (pm_bound _ (order 4) (by decide) (by decide)).trans (table_four k ?_)
  have eq : (univ.filter fun x ↦ (leftNeighbors (pattern 4 (k.val+1)) x).card = 3).map
      e.toEmbedding = univ.filter fun x ↦ (leftNeighbors G x).card = 3 := by
    ext a
    obtain ⟨x, rfl⟩ := e.surjective a
    simp [degree_left e f iso]
  rwa [← eq, card_map] at two

end LatinSquareBound.Pieces

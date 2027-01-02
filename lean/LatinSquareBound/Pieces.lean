module

public import LatinSquareBound.Graph
public import Mathlib.Data.Finset.Sum

/-! Reflection of a part of a matching cut. The bridge at a vertex restores the
unique edge lost in passing to the induced graph. -/
public section
namespace LatinSquareBound.Pieces

open Finset

variable {L R : Type} [Fintype L] [Fintype R]

/-- A piece and its transpose, with corresponding deficient vertices joined. -/
@[expose] def double (G : Bipartite L R) [DecidableRel G] : Bipartite (L ⊕ R) (R ⊕ L)
  | .inl x, .inl y => G x y
  | .inl x, .inr z => x = z ∧ (leftNeighbors G x).card = 3
  | .inr y, .inl w => y = w ∧ (rightNeighbors G y).card = 3
  | .inr y, .inr x => G x y

instance [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] :
    DecidableRel (double G) := by
  rintro (x | y) (w | z) <;> unfold double <;> infer_instance

theorem double_size (bal : Fintype.card L = Fintype.card R) :
    Fintype.card (L ⊕ R) = 2 * Fintype.card L ∧
    Fintype.card (R ⊕ L) = 2 * Fintype.card L := by
  simp [Fintype.card_sum, bal, two_mul]

variable [DecidableEq L] [DecidableEq R]

/-- Vertices of degree four require no bridge. -/
theorem double_regular (G : Bipartite L R) [DecidableRel G]
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4) :
    Regular (double G) 4 := by
  constructor
  · rintro (x | y)
    · have h : leftNeighbors (double G) (.inl x) =
          (leftNeighbors G x).disjSum (if (leftNeighbors G x).card = 3 then {x} else ∅) := by
        ext (a | b) <;> by_cases h : (leftNeighbors G x).card = 3 <;>
          simp [double, h, eq_comm]
      rw [h, card_disjSum]
      specialize hl x
      split <;> simp <;> omega
    · have h : leftNeighbors (double G) (.inr y) =
          (if (rightNeighbors G y).card = 3 then {y} else (∅ : Finset R)).disjSum
            (rightNeighbors G y) := by
        ext (a | b) <;> by_cases h : (rightNeighbors G y).card = 3 <;>
          simp [double, h, eq_comm]
      rw [h, card_disjSum]
      specialize hr y
      split <;> simp <;> omega
  · rintro (y | x)
    · have h : rightNeighbors (double G) (.inl y) =
          (rightNeighbors G y).disjSum (if (rightNeighbors G y).card = 3 then {y} else ∅) := by
        ext (a | b)
        · simp [double]
        · by_cases e : b = y
          · subst b
            by_cases h : (rightNeighbors G y).card = 3 <;> simp [double, h]
          · by_cases h : (rightNeighbors G y).card = 3 <;> simp [double, h, e]
      rw [h, card_disjSum]
      specialize hr y
      split <;> simp <;> omega
    · have h : rightNeighbors (double G) (.inr x) =
          (if (leftNeighbors G x).card = 3 then {x} else (∅ : Finset L)).disjSum
            (leftNeighbors G x) := by
        ext (a | b)
        · by_cases e : a = x
          · subst a
            by_cases h : (leftNeighbors G x).card = 3 <;> simp [double, h]
          · by_cases h : (leftNeighbors G x).card = 3 <;> simp [double, h, e]
        · simp [double]
      rw [h, card_disjSum]
      specialize hl x
      split <;> simp <;> omega

end LatinSquareBound.Pieces

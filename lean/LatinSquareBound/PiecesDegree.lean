module

public import LatinSquareBound.GlueBase
public import LatinSquareBound.Pieces

/-! Every missing incidence at a vertex of a part is accounted for by the cut matching. -/
public section
namespace LatinSquareBound.Glue

open Finset

variable {L R I : Type} [DecidableEq I]

private theorem degree_filter {X : Type} (s : Finset X) (r : X → I) (i : I) (p : X)
    (hs : s.card = 4) (outside : ∀ y ∈ s, r y ≠ i → p = y) :
    3 ≤ (s.filter fun y ↦ r y = i).card ∧ (s.filter fun y ↦ r y = i).card ≤ 4 ∧
    ((s.filter fun y ↦ r y = i).card = 3 ↔ ∃ y ∈ s, r y ≠ i) := by
  have e := card_filter_add_card_filter_not (s := s) (fun y ↦ r y = i)
  have h : (s.filter fun y ↦ r y ≠ i).card ≤ 1 := by
    refine card_le_one.mpr fun y hy z hz ↦ ?_
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hy
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hz
    exact (outside y h₁ h₂).symm.trans (outside z h₃ h₄)
  have ex : (∃ y ∈ s, r y ≠ i) ↔ 0 < (s.filter fun y ↦ r y ≠ i).card := by
    rw [card_pos]
    simp [Finset.Nonempty]
  rw [ex]
  change (s.filter fun y ↦ r y = i).card + (s.filter fun y ↦ r y ≠ i).card = s.card at e
  omega

variable [Fintype L] [Fintype R]

/-- The internal degree is three precisely at the endpoints of crossing edges. -/
theorem induced_degrees (G : Bipartite L R) [DecidableRel G]
    (l : L → I) (r : R → I) (i : I) (reg : Regular G 4) (m : PerfectMatching G)
    (closed : ∀ x y, eraseMatching G m x y → l x = r y) :
    (∀ x : Fiber l i, 3 ≤ (leftNeighbors (induced G l r i) x).card ∧
      (leftNeighbors (induced G l r i) x).card ≤ 4 ∧
      ((leftNeighbors (induced G l r i) x).card = 3 ↔ ∃ y, G x.val y ∧ r y ≠ i)) ∧
    (∀ y : Fiber r i, 3 ≤ (rightNeighbors (induced G l r i) y).card ∧
      (rightNeighbors (induced G l r i) y).card ≤ 4 ∧
      ((rightNeighbors (induced G l r i) y).card = 3 ↔ ∃ x, G x y.val ∧ l x ≠ i)) := by
  constructor
  · intro x
    have e : (leftNeighbors (induced G l r i) x).map (Function.Embedding.subtype _) =
        (leftNeighbors G x.val).filter fun y ↦ r y = i := by
      ext y
      simp only [mem_map, mem_leftNeighbors, Function.Embedding.subtype_apply, mem_filter]
      exact ⟨fun ⟨z, hz, he⟩ ↦ he ▸ ⟨hz, z.property⟩, fun ⟨hy, hi⟩ ↦ ⟨⟨y, hi⟩, hy, rfl⟩⟩
    have b := degree_filter (leftNeighbors G x.val) r i (m.val x.val) (reg.1 x.val)
      (fun y hy h ↦ by
        by_contra hn
        exact h ((closed x.val y ⟨mem_leftNeighbors.mp hy, hn⟩).symm.trans x.property))
    simpa only [← e, card_map, mem_leftNeighbors] using b
  · intro y
    have e : (rightNeighbors (induced G l r i) y).map (Function.Embedding.subtype _) =
        (rightNeighbors G y.val).filter fun x ↦ l x = i := by
      ext x
      simp only [mem_map, mem_rightNeighbors, Function.Embedding.subtype_apply, mem_filter]
      exact ⟨fun ⟨z, hz, he⟩ ↦ he ▸ ⟨hz, z.property⟩, fun ⟨hx, hi⟩ ↦ ⟨⟨x, hi⟩, hx, rfl⟩⟩
    have b := degree_filter (rightNeighbors G y.val) l i (m.val.symm y.val) (reg.2 y.val)
      (fun x hx h ↦ by
        by_contra hn
        have hn' : m.val x ≠ y.val := fun e ↦ hn (by rw [← e, Equiv.symm_apply_apply])
        exact h ((closed x y.val ⟨mem_rightNeighbors.mp hx, hn'⟩).trans y.property))
    simpa only [← e, card_map, mem_rightNeighbors] using b

end LatinSquareBound.Glue

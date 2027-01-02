module

public import LatinSquareBound.Pieces

/-! A small permanent bound by recursively choosing a column in each remaining row.
Only the coverage of the given row list is used to bound a full matching count. -/
public section
namespace LatinSquareBound.Pieces

open Finset

variable {X Y : Type} [DecidableEq Y]

@[expose] def extensions : List (Finset Y) → Finset Y → ℕ
  | [], _ => 1
  | a :: rows, available =>
    ∑ y ∈ a ∩ available, extensions rows (available.erase y)

variable [Fintype Y] (G : Bipartite X Y) [DecidableRel G]

private theorem extensions_bound (xs : List X) (a : Finset Y) (s : Finset (PerfectMatching G))
    (avail : ∀ m ∈ s, ∀ x ∈ xs, m.val x ∈ a)
    (fixed : ∀ m ∈ s, ∀ n ∈ s, ∀ x ∉ xs, m.val x = n.val x) (nd : xs.Nodup) :
    s.card ≤ extensions (xs.map (leftNeighbors G)) a := by
  induction xs generalizing s a with
  | nil =>
    rw [List.map_nil, extensions]
    exact card_le_one.mpr fun m hm n hn ↦
      Subtype.ext (Equiv.ext fun x ↦ fixed m hm n hn x (by simp))
  | cons x xs ih =>
    have hit : (s : Set (PerfectMatching G)).MapsTo (fun m ↦ m.val x)
        (↑(leftNeighbors G x ∩ a : Finset Y) : Set Y) :=
      fun m hm ↦ mem_inter.mpr ⟨mem_leftNeighbors.mpr (m.property x), avail m hm x (by simp)⟩
    rw [card_eq_sum_card_fiberwise hit, List.map_cons, extensions]
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
    refine sum_le_sum fun y _ ↦ ih _ _ ?_ ?_ ht
    · intro m hm z hz
      obtain ⟨hs, he⟩ := mem_filter.mp hm
      refine mem_erase.mpr ⟨?_, avail m hs z (List.mem_cons_of_mem _ hz)⟩
      intro h
      exact hx (m.val.injective (he.trans h.symm) ▸ hz)
    · intro m hm n hn z hz
      obtain ⟨hm', em⟩ := mem_filter.mp hm
      obtain ⟨hn', en⟩ := mem_filter.mp hn
      by_cases h : z = x
      · subst z
        exact em.trans en.symm
      · exact fixed m hm' n hn' z (by simp [h, hz])

variable [Fintype X] [DecidableEq X]

theorem pm_bound (xs : List X) (all : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    Nat.card (PerfectMatching G) ≤ extensions (xs.map (leftNeighbors G)) univ := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact extensions_bound G xs _ _ (fun _ _ _ _ ↦ mem_univ _)
    (fun _ _ _ _ x h ↦ (h (all x)).elim) nd

end LatinSquareBound.Pieces

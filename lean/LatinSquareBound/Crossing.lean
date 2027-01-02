module

public import LatinSquareBound.Components
public import LatinSquareBound.PiecesDegree

/-! A connected graph has a bridge to the reflected copy of every proper piece. -/

public section
namespace LatinSquareBound.Recurrence
open Finset

variable {L R : Type} [Fintype L] [Fintype R]

/-- The original and the reflection each contain a copy of the connected cubic graph. -/
theorem reflected_connected {H G : Bipartite L R} [DecidableRel G]
    (conn : (asSimpleGraph H).Connected) (sub : ∀ x y, H x y → G x y)
    (exit : ∃ x, (leftNeighbors G x).card = 3) :
    (asSimpleGraph (Pieces.double G)).Connected := by
  obtain ⟨z, hz⟩ := exit
  let D := asSimpleGraph (Pieces.double G)
  let front : asSimpleGraph H →g D :=
    ⟨Sum.map Sum.inl Sum.inl, by
      rintro (x | x) (y | y) he
      · cases he
      · exact sub x y he
      · exact sub y x he
      · cases he⟩
  let back : asSimpleGraph H →g D :=
    ⟨fun v ↦ Sum.map Sum.inr Sum.inr v.swap, by
      rintro (x | x) (y | y) he
      · cases he
      · exact sub x y he
      · exact sub y x he
      · cases he⟩
  have edge : D.Adj (front (.inl z)) (back (.inl z)) := ⟨rfl, hz⟩
  have reach (v) : D.Reachable (front (.inl z)) v := by
    rcases v with (x | y) | (y | x)
    · exact (conn (.inl z) (.inl x)).map front
    · exact edge.reachable.trans ((conn (.inl z) (.inr y)).map back)
    · exact (conn (.inl z) (.inr y)).map front
    · exact edge.reachable.trans ((conn (.inl z) (.inl x)).map back)
  have : Nonempty ((L ⊕ R) ⊕ (R ⊕ L)) := ⟨front (.inl z)⟩
  exact ⟨fun a b ↦ (reach a).symm.trans (reach b)⟩

/-- In a balanced cut the first matching must exit on the left if it exits at all. -/
theorem part_exit {G : Bipartite L R} [DecidableRel G]
    (reg : Regular G 4) (conn : (asSimpleGraph G).Connected) (m : PerfectMatching G)
    [DecidableEq R] (i : (asSimpleGraph (eraseMatching G m)).ConnectedComponent)
    [Nontrivial (asSimpleGraph (eraseMatching G m)).ConnectedComponent]
    [DecidableEq (asSimpleGraph (eraseMatching G m)).ConnectedComponent] :
    let l := leftComponent (eraseMatching G m)
    let r := rightComponent (eraseMatching G m)
    ∃ x, (leftNeighbors (Glue.induced G l r i) x).card = 3 := by
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let l := leftComponent H
  let r := rightComponent H
  have closed : ∀ x y, H x y → l x = r y := in_same_component
  let _ : DecidableRel (inFiber H l r i) := inferInstanceAs (DecidableRel (Glue.induced H l r i))
  have hh : Regular (Glue.induced H l r i) 3 :=
    regular_fiber closed (regular_erase reg m) i
  have bal := regular_balanced (by decide : 0 < 3) hh
  have deg := (Glue.induced_degrees G l r i reg m closed).1
  change ∃ x, (leftNeighbors (Glue.induced G l r i) x).card = 3
  by_contra h
  have keep (x : L) (hx : l x = i) : r (m.val x) = i := by
    by_contra ne
    exact h ⟨⟨x, hx⟩, (deg ⟨x,hx⟩).2.2.mpr ⟨_, m.property x, ne⟩⟩
  let f : Fiber l i → Fiber r i := fun x ↦ ⟨m.val x.val, keep _ x.property⟩
  have onto : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ he ↦ Subtype.ext (m.val.injective (congrArg Subtype.val he)), bal⟩).2
  have inside (x : L) (y : R) (e : G x y) : l x = i ↔ r y = i := by
    by_cases hy : m.val x = y
    · subst y
      refine ⟨keep x, fun he ↦ ?_⟩
      obtain ⟨w, hw⟩ := onto ⟨m.val x, he⟩
      have he' : w.val = x := m.val.injective (congrArg Subtype.val hw)
      exact he' ▸ w.property
    · rw [closed x y ⟨e, hy⟩]
  let mark (v : L ⊕ R) : Prop := (asSimpleGraph H).connectedComponentMk v = i
  have edge : ∀ u v, (asSimpleGraph G).Adj u v → (mark u ↔ mark v) := by
    rintro (x | x) (y | y) e
    · cases e
    · exact inside x y e
    · exact (inside y x e).symm
    · cases e
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨u, hu⟩ := i.nonempty_supp
  obtain ⟨v, hv⟩ := j.nonempty_supp
  have inv (a b) (path : (asSimpleGraph G).Reachable a b) : mark a ↔ mark b := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (edge _ _ e)
  have hi : (asSimpleGraph H).connectedComponentMk v = i := (inv _ _ (conn u v)).mp hu
  exact hj (Eq.trans (Eq.symm hv) hi)

end LatinSquareBound.Recurrence

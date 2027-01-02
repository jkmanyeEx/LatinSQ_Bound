module

public import LatinSquareBound.Events
public import LatinSquareBound.Crossing

/-! The family of small vertex sets that occur for at least one first matching. -/

@[expose] public section
namespace LatinSquareBound.Recurrence
open Finset

variable {L R : Type} [Fintype L] [Fintype R]

noncomputable def blockOf (H : Bipartite L R) (i : (asSimpleGraph H).ConnectedComponent) :
    Block L R := by
  classical
  exact (univ.filter fun x ↦ leftComponent H x = i, univ.filter fun y ↦ rightComponent H y = i)

@[simp] theorem block_left (H : Bipartite L R) (i : (asSimpleGraph H).ConnectedComponent)
    (x : L) : x ∈ (blockOf H i).1 ↔ leftComponent H x = i := by
  classical
  simp [blockOf]

@[simp] theorem block_right (H : Bipartite L R) (i : (asSimpleGraph H).ConnectedComponent)
    (y : R) : y ∈ (blockOf H i).2 ↔ rightComponent H y = i := by
  classical
  simp [blockOf]

theorem block_size (H : Bipartite L R) (i : (asSimpleGraph H).ConnectedComponent)
    [DecidableEq (asSimpleGraph H).ConnectedComponent] :
    (blockOf H i).1.card = Fintype.card (Fiber (leftComponent H) i) := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

variable [DecidableEq L] [DecidableEq R] {G : Bipartite L R} [DecidableRel G]

def Occurs (G : Bipartite L R) (B : Block L R) : Prop :=
  3 ≤ B.1.card ∧ B.1.card ≤ 4 ∧
    ∃ (m : PerfectMatching G) (i : (asSimpleGraph (eraseMatching G m)).ConnectedComponent),
      B = blockOf (eraseMatching G m) i

omit [DecidableEq L] [DecidableRel G] in
theorem block_survives (m : PerfectMatching G)
    (i : (asSimpleGraph (eraseMatching G m)).ConnectedComponent) :
    Survives m (blockOf (eraseMatching G m) i) := by
  constructor
  · intro x hx y hy e
    by_contra ne
    have k := in_same_component (G := eraseMatching G m) x y ⟨e,ne⟩
    exact hy ((block_right _ _ _).mpr (k.symm.trans ((block_left _ _ _).mp hx)))
  · intro y hy x hx e
    by_contra ne
    have k := in_same_component (G := eraseMatching G m) x y ⟨e,ne⟩
    exact hx ((block_left _ _ _).mpr (k.trans ((block_right _ _ _).mp hy)))

omit [DecidableEq L] in
theorem occurs_eligible (reg : Regular G 4) {B : Block L R} (occ : Occurs G B) :
    Eligible G B := by
  classical
  obtain ⟨lo, hi, m, i, rfl⟩ := occ
  refine ⟨?_, lo, hi, m, block_survives m i⟩
  let H := eraseMatching G m
  let l := leftComponent H
  let r := rightComponent H
  let _ : DecidableRel (inFiber H l r i) :=
    inferInstanceAs (DecidableRel (Glue.induced H l r i))
  have part := regular_fiber (G := H) in_same_component (regular_erase reg m) i
  rw [block_size, regular_balanced (by decide : 0 < 3) part]
  exact Fintype.card_subtype _

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
theorem other_component (m : PerfectMatching G)
    (i : (asSimpleGraph (eraseMatching G m)).ConnectedComponent)
    (short : (blockOf (eraseMatching G m) i).1.card < Fintype.card L) :
    Nontrivial (asSimpleGraph (eraseMatching G m)).ConnectedComponent := by
  let H := eraseMatching G m
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (blockOf H i).1.card < (univ : Finset L).card by rw [card_univ]; exact short)
  exact ⟨leftComponent H x, i, fun e ↦ hx ((block_left _ _ _).mpr e)⟩

omit [DecidableEq L] in
theorem exits_card (reg : Regular G 4) (m : PerfectMatching G)
    (i : (asSimpleGraph (eraseMatching G m)).ConnectedComponent)
    [DecidableEq (asSimpleGraph (eraseMatching G m)).ConnectedComponent] :
    let H := eraseMatching G m
    let A := Glue.induced G (leftComponent H) (rightComponent H) i
    (exits G (blockOf H i)).card =
      (univ.filter fun x ↦ (leftNeighbors A x).card = 3).card := by
  let H := eraseMatching G m
  let A := Glue.induced G (leftComponent H) (rightComponent H) i
  have deg := (Glue.induced_degrees G (leftComponent H) (rightComponent H) i reg m
    in_same_component).1
  change (exits G (blockOf H i)).card =
    (univ.filter fun x ↦ (leftNeighbors A x).card = 3).card
  rw [← card_map (Function.Embedding.subtype (fun x ↦ leftComponent H x = i))]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
    exits, block_left, block_right]
  constructor
  · rintro ⟨hx, y, hy, e⟩
    exact ⟨⟨x,hx⟩, (deg ⟨x,hx⟩).2.2.mpr ⟨y,e,hy⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y,e,hy⟩ := (deg a).2.2.mp ha
    exact ⟨a.property, y, hy, e⟩

omit [DecidableEq L] in
theorem positive_exits (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) {B : Block L R} (occ : Occurs G B) :
    0 < (exits G B).card := by
  classical
  obtain ⟨lo, hi, m, i, rfl⟩ := occ
  have := other_component m i (by omega)
  rw [exits_card reg m i]
  obtain ⟨x,h⟩ := part_exit reg conn m i
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩

end LatinSquareBound.Recurrence

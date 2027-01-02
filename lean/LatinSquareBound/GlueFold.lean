module

public import LatinSquareBound.GlueSplit
public import LatinSquareBound.PiecesDegree

/-! The projection of a doubled piece onto the incident edges of the original graph.
At each vertex the projection gives a bijection of stars. Bridges are fixed by
reflection and internal edges have two preimages, one in each copy. -/

public section
namespace LatinSquareBound.Glue

variable {L R I : Type} [Fintype L] [Fintype R] [DecidableEq I]
    {G : Bipartite L R} [DecidableRel G] {l : L → I} {r : R → I} {i : I}

abbrev DEdge (G : Bipartite L R) [DecidableRel G] (l : L → I) (r : R → I) (i : I) :=
  Edge (Pieces.double (induced G l r i))

/-- True on the first copy and on bridges. -/
@[expose] def front (e : DEdge G l r i) : Prop :=
  match e.val with
  | (.inr _, .inr _) => False
  | _ => True

@[expose] def reflectEdge : DEdge G l r i → DEdge G l r i
  | ⟨(.inl x, .inl y), h⟩ => ⟨(.inr y, .inr x), h⟩
  | ⟨(.inl x, .inr z), h⟩ => ⟨(.inl z, .inr x), h.1 ▸ h⟩
  | ⟨(.inr y, .inl w), h⟩ => ⟨(.inr w, .inl y), h.1 ▸ h⟩
  | ⟨(.inr y, .inr x), h⟩ => ⟨(.inl x, .inl y), h⟩

theorem reflect_twice (e : DEdge G l r i) : reflectEdge (reflectEdge e) = e := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> rfl

theorem front_or (e : DEdge G l r i) : front e ∨ front (reflectEdge e) := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> simp [front, reflectEdge]

theorem front_src (e : DEdge G l r i) (x : Fiber l i) (h : src e = .inl x) : front e := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> simp [src, front] at *

theorem front_dst (e : DEdge G l r i) (y : Fiber r i) (h : dst e = .inl y) : front e := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> simp [dst, front] at *

theorem reflection_src (e : DEdge G l r i) : src (reflectEdge e) = (dst e).swap := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> rfl

theorem reflection_dst (e : DEdge G l r i) : dst (reflectEdge e) = (src e).swap := by
  rcases e with ⟨⟨x | y, u | v⟩, _⟩ <;> rfl

variable (m : PerfectMatching G)

@[expose] def project : DEdge G l r i → Edge G
  | ⟨(.inl x, .inl y), h⟩ => ⟨(x.val, y.val), h⟩
  | ⟨(.inl x, .inr _), _⟩ => ⟨(x.val, m.val x.val), m.property _⟩
  | ⟨(.inr y, .inl _), _⟩ =>
    ⟨(m.val.symm y.val, y.val), by simpa using m.property (m.val.symm y.val)⟩
  | ⟨(.inr y, .inr x), h⟩ => ⟨(x.val, y.val), h⟩

theorem project_reflect (e : DEdge G l r i) : project m (reflectEdge e) = project m e := by
  rcases e with ⟨⟨x | y, u | v⟩, h⟩
  · rfl
  · obtain rfl := h.1
    rfl
  · obtain rfl := h.1
    rfl
  · rfl

theorem project_touch (e : DEdge G l r i) : Touch l r i (project m e) := by
  rcases e with ⟨⟨x | y, u | v⟩, h⟩
  · exact Or.inl x.property.symm
  · exact Or.inl x.property.symm
  · exact Or.inr y.property.symm
  · exact Or.inr y.property.symm

theorem project_src {e : DEdge G l r i} {x : Fiber l i} (h : src e = .inl x) :
    src (project m e) = x.val := by
  rcases e with ⟨⟨v | y, u | z⟩, h'⟩ <;> simp [src, project] at h ⊢ <;> exact h ▸ rfl

theorem project_dst {e : DEdge G l r i} {y : Fiber r i} (h : dst e = .inl y) :
    dst (project m e) = y.val := by
  rcases e with ⟨⟨v | w, u | z⟩, h'⟩ <;> simp [dst, project] at h ⊢
  · exact h ▸ rfl
  · exact congrArg Subtype.val (h'.1.trans h)

variable (reg : Regular G 4) (closed : ∀ x y, eraseMatching G m x y → l x = r y)

omit [Fintype L] [Fintype R] [DecidableEq I] [DecidableRel G] in
include closed in
theorem cross_match (e : Edge G) (he : l (src e) ≠ r (dst e)) : m.val (src e) = dst e := by
  by_contra hn
  exact he (closed _ _ ⟨e.property, hn⟩)

include reg closed in
theorem left_out (x : Fiber l i) (h : (leftNeighbors (induced G l r i) x).card = 3) :
    r (m.val x.val) ≠ i := by
  obtain ⟨y, hy, hs⟩ := ((induced_degrees G l r i reg m closed).1 x).2.2.mp h
  have he : m.val x.val = y := cross_match m closed ⟨(x.val, y), hy⟩
    (fun eq ↦ hs (eq.symm.trans x.property))
  rwa [he]

include reg closed in
theorem right_out (y : Fiber r i) (h : (rightNeighbors (induced G l r i) y).card = 3) :
    l (m.val.symm y.val) ≠ i := by
  obtain ⟨x, hx, hs⟩ := ((induced_degrees G l r i reg m closed).2 y).2.2.mp h
  have he : m.val x = y.val := cross_match m closed ⟨(x, y.val), hx⟩
    (fun eq ↦ hs (eq.trans y.property))
  rwa [← he, Equiv.symm_apply_apply]

include reg closed in
theorem bridge_cross {e : DEdge G l r i} (a : front e) (b : front (reflectEdge e)) :
    l (src (project m e)) ≠ r (dst (project m e)) := by
  rcases e with ⟨⟨x | y, u | v⟩, h⟩
  · exact False.elim b
  · exact fun eq ↦ left_out m reg closed x h.2 (eq.symm.trans x.property)
  · exact fun eq ↦ right_out m reg closed y h.2 (eq.trans y.property)
  · exact False.elim a

/-- Each original incident edge has a unique representative in the front copy. -/
@[expose] def liftEdge (reg : Regular G 4)
    (closed : ∀ x y, eraseMatching G m x y → l x = r y)
    (e : Edge G) (hi : Touch l r i e) : DEdge G l r i := by
  have d := induced_degrees G l r i reg m closed
  by_cases hx : l (src e) = i
  · let x : Fiber l i := ⟨src e, hx⟩
    by_cases hy : r (dst e) = i
    · exact ⟨(.inl x, .inl ⟨dst e, hy⟩), e.property⟩
    · exact ⟨(.inl x, .inr x), ⟨rfl, (d.1 x).2.2.mpr ⟨_, e.property, hy⟩⟩⟩
  · let y : Fiber r i := ⟨dst e, (hi.resolve_left (Ne.symm hx)).symm⟩
    exact ⟨(.inr y, .inl y), ⟨rfl, (d.2 y).2.2.mpr ⟨_, e.property, hx⟩⟩⟩

theorem lift_front (e : Edge G) (hi : Touch l r i e) :
    front (liftEdge m reg closed e hi) := by
  simp only [liftEdge]
  split_ifs <;> trivial

theorem project_lift (e : Edge G) (hi : Touch l r i e) :
    project m (liftEdge m reg closed e hi) = e := by
  apply Subtype.ext
  simp only [liftEdge]
  split_ifs with hx hy
  · rfl
  · exact Prod.ext rfl (cross_match m closed e (fun h ↦ hy (h.symm.trans hx)))
  · have q : r (dst e) = i := (hi.resolve_left (Ne.symm hx)).symm
    have h := cross_match m closed e (fun h ↦ hx (h.trans q))
    exact Prod.ext (m.val.symm_apply_eq.mpr h.symm) rfl

theorem lift_project (e : DEdge G l r i) (he : front e) :
    liftEdge m reg closed (project m e) (project_touch m e) = e := by
  rcases e with ⟨⟨x | y, u | v⟩, h⟩
  · simp [liftEdge, project, src, dst, x.property, u.property]
  · have h' := left_out m reg closed x h.2
    obtain rfl := h.1
    simp [liftEdge, project, src, dst, x.property, h']
  · have h' := right_out m reg closed y h.2
    obtain rfl := h.1
    simp [liftEdge, project, src, dst, h']
  · exact False.elim he

theorem lift_src (e : Edge G) {x : Fiber l i} (h : src e = x.val) :
    src (liftEdge m reg closed e (show Touch l r i e from
      Or.inl (x.property.symm.trans (congrArg l h.symm)))) = .inl x := by
  have hx := (congrArg l h).trans x.property
  simp [liftEdge, src, hx]
  split <;> exact congrArg Sum.inl (Subtype.ext h)

theorem lift_dst (e : Edge G) {y : Fiber r i} (h : dst e = y.val) :
    dst (liftEdge m reg closed e (show Touch l r i e from
      Or.inr (y.property.symm.trans (congrArg r h.symm)))) = .inl y := by
  have hy := (congrArg r h).trans y.property
  simp [liftEdge, dst, hy]
  split <;> exact congrArg Sum.inl (Subtype.ext h)

end LatinSquareBound.Glue

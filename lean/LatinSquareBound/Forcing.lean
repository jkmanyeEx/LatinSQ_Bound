module

public import LatinSquareBound.BlockPacking
public import LatinSquareBound.LocalMatching

public section

namespace LatinSquareBound

open Finset

private theorem seven_colors {B : Type*} [DecidableEq B] (Q : Finset B)
    (adj : B → B → Prop) [DecidableRel adj] (symmetric : Std.Symm adj)
    (degree : ∀ a ∈ Q, (Q.filter (adj a)).card ≤ 6) :
    ∃ color : B → Fin 7, (↑Q : Set B).Pairwise fun a b => adj a b → color a ≠ color b := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a Q ha ih =>
    have smaller : Q ⊆ insert a Q := subset_insert _ _
    obtain ⟨color, valid⟩ := ih (fun x hx =>
      (card_le_card (filter_subset_filter _ smaller)).trans (degree x (smaller hx)))
    let used := (Q.filter (adj a)).image color
    have hused : used.card ≤ 6 := card_image_le.trans <|
      (card_le_card (filter_subset_filter _ smaller)).trans (degree a (mem_insert_self _ _))
    have available : ∃ c : Fin 7, c ∉ used := by
      by_contra! all
      have h := card_le_card (show (univ : Finset (Fin 7)) ⊆ used from fun c _ => all c)
      rw [card_univ, Fintype.card_fin] at h
      omega
    obtain ⟨c, hc⟩ := available
    refine ⟨Function.update color a c, ?_⟩
    intro x hx y hy ne edge
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (ne rfl).elim
    · rw [Function.update_self, Function.update_of_ne ne.symm]
      exact fun eq => hc (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, edge⟩, eq.symm⟩)
    · rw [Function.update_self, Function.update_of_ne ne]
      exact fun eq => hc (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, symmetric.symm _ _ edge⟩, eq⟩)
    · have hxa : x ≠ a := fun eq => ha (eq ▸ hx)
      have hya : y ≠ a := fun eq => ha (eq ▸ hy)
      simpa [Function.update, hxa, hya] using valid hx hy ne edge

@[expose] def BlockAdjacent {L R : Type} (G : Bipartite L R) (B C : Block L R) : Prop :=
  B ≠ C ∧ ((∃ x ∈ B.1, ∃ y ∈ C.2, G x y) ∨ (∃ x ∈ C.1, ∃ y ∈ B.2, G x y))

private theorem adjacent_symm {L R : Type} (G : Bipartite L R) : Std.Symm (BlockAdjacent G) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

private def inBlock {L R : Type} (B : Block L R) : L ⊕ R → Prop
  | .inl x => x ∈ B.1
  | .inr y => y ∈ B.2

private theorem adjacent_degree {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] [DecidableRel (BlockAdjacent G)] (hreg : Regular G 4)
    {B : Block L R} (hB : B ∈ candidates G) : ((candidates G).filter (BlockAdjacent G B)).card ≤ 6 := by
  classical
  obtain ⟨⟨hl, hr, internal⟩, _, _⟩ := mem_candidates.mp hB
  let exteriorR := B.1.biUnion (fun x => leftNeighbors G x \ B.2)
  let exteriorL := B.2.biUnion (fun y => rightNeighbors G y \ B.1)
  let exterior := (exteriorL.map Function.Embedding.inl) ∪ (exteriorR.map Function.Embedding.inr)
  have smallR : exteriorR.card ≤ 3 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _ ∈ B.1, 1 := sum_congr rfl fun x hx => by
        rw [card_sdiff_of_subset (fun y hy => mem_leftNeighbors.mpr (internal x hx y hy)), hreg.1, hr]
      _ ≤ 3 := by simp [hl]
  have smallL : exteriorL.card ≤ 3 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _ ∈ B.2, 1 := sum_congr rfl fun y hy => by
        rw [card_sdiff_of_subset (fun x hx => mem_rightNeighbors.mpr (internal x hx y hy)), hreg.2, hl]
      _ ≤ 3 := by simp [hr]
  have extCard : exterior.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    simpa only [card_map] using Nat.add_le_add smallL smallR
  let neighbors := (candidates G).filter (BlockAdjacent G B)
  have touches (C : ↥neighbors) : ∃ w ∈ exterior, inBlock C.val w := by
    obtain ⟨inQ, ne, edge⟩ := mem_filter.mp C.property
    rcases edge with ⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩
    · have outside : y ∉ B.2 := fun hyB => ne (candidate_eq_of_overlap hreg (mem_candidates.mp hB)
        (mem_candidates.mp inQ) (Or.inr ⟨y, mem_inter.mpr ⟨hyB, hy⟩⟩))
      exact ⟨Sum.inr y, mem_union_right _ (mem_map.mpr
        ⟨y, mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨mem_leftNeighbors.mpr h, outside⟩⟩, rfl⟩), hy⟩
    · have outside : x ∉ B.1 := fun hxB => ne (candidate_eq_of_overlap hreg (mem_candidates.mp hB)
        (mem_candidates.mp inQ) (Or.inl ⟨x, mem_inter.mpr ⟨hxB, hx⟩⟩))
      exact ⟨Sum.inl x, mem_union_left _ (mem_map.mpr
        ⟨x, mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr ⟨mem_rightNeighbors.mpr h, outside⟩⟩, rfl⟩), hx⟩
  let place (C : ↥neighbors) : ↥exterior := ⟨(touches C).choose, (touches C).choose_spec.1⟩
  have inj : Function.Injective place := by
    intro C D eq
    have c := (touches C).choose_spec.2
    have d : inBlock D.val (place C).val := (congrArg Subtype.val eq).symm ▸ (touches D).choose_spec.2
    apply Subtype.ext
    apply candidate_eq_of_overlap hreg (mem_candidates.mp (mem_filter.mp C.property).1)
      (mem_candidates.mp (mem_filter.mp D.property).1)
    change inBlock C.val (place C).val at c
    cases point : (place C).val with
    | inl x =>
      exact Or.inl ⟨x, mem_inter.mpr ⟨by simpa [point, inBlock] using c, by simpa [point, inBlock] using d⟩⟩
    | inr y =>
      exact Or.inr ⟨y, mem_inter.mpr ⟨by simpa [point, inBlock] using c, by simpa [point, inBlock] using d⟩⟩
  exact (card_le_card_of_injective inj).trans extCard

open LocalMatching BlockPacking

section Boundary

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

omit [DecidableEq L] in
private theorem boundary_right (regular : Regular G 4) {B : Block L R} (shape : IsK33 G B)
    {m : PerfectMatching G} (survives : Survives m B) {x : L} (hx : x ∈ B.1) :
    m.val x ∉ B.2 := by
  have c : (leftNeighbors G x \ B.2).card = 1 := by
    rw [card_sdiff_of_subset (fun y hy => mem_leftNeighbors.mpr (shape.2.2 x hx y hy)),
      regular.1, shape.2.1]
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [c]; decide : 0 < (leftNeighbors G x \ B.2).card)
  have edge := (mem_sdiff.mp hy).1
  have outside := (mem_sdiff.mp hy).2
  simpa only [survives.1 x hx y outside (mem_leftNeighbors.mp edge)] using outside

omit [DecidableEq L] in
private theorem boundary_left (regular : Regular G 4) {B : Block L R} (shape : IsK33 G B)
    {m : PerfectMatching G} (survives : Survives m B) {y : R} (hy : y ∈ B.2) :
    m.val.symm y ∉ B.1 := by
  intro x
  have right := boundary_right regular shape survives x
  exact right (by simpa using hy)

private noncomputable def labelBlock (regular : Regular G 4) {B : Block L R}
    (valid : IsCandidate G B) :
    {C : LabeledBlock G // C.coreLeft = B.1 ∧ C.coreRight = B.2} := by
  classical
  let l' : Fin 3 ≃ B.1 := (Fintype.equivFinOfCardEq (by simpa using valid.1.1)).symm
  let r' : Fin 3 ≃ B.2 := (Fintype.equivFinOfCardEq (by simpa using valid.1.2.1)).symm
  let l : Fin 3 ↪ L := l'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let r : Fin 3 ↪ R := r'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hl : univ.map l = B.1 := by
    ext x
    exact ⟨fun h => by obtain ⟨i, _, rfl⟩ := mem_map.mp h; exact (l' i).property,
      fun hx => mem_map.mpr ⟨l'.symm ⟨x, hx⟩, mem_univ _, by simp [l]⟩⟩
  have hr : univ.map r = B.2 := by
    ext y
    exact ⟨fun h => by obtain ⟨j, _, rfl⟩ := mem_map.mp h; exact (r' j).property,
      fun hy => mem_map.mpr ⟨r'.symm ⟨y, hy⟩, mem_univ _, by simp [r]⟩⟩
  let m := valid.2.choose
  let exteriorLeft := r.trans m.val.symm.toEmbedding
  let exteriorRight := l.trans m.val.toEmbedding
  have survives := valid.2.choose_spec
  refine ⟨⟨l, r, exteriorLeft, exteriorRight, ?_, ?_, ?_, ?_⟩, hl, hr⟩
  · rw [hl]
    refine disjoint_left.mpr fun x hx he => ?_
    obtain ⟨j, _, rfl⟩ := mem_map.mp he
    exact boundary_left regular valid.1 survives (r' j).property hx
  · rw [hr]
    refine disjoint_left.mpr fun y hy he => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.mp he
    exact boundary_right regular valid.1 survives (l' i).property hy
  · intro i y
    rw [hr]
    constructor
    · intro edge
      by_cases hy : y ∈ B.2
      · exact Or.inl hy
      · exact Or.inr (survives.1 _ (l' i).property y hy edge).symm
    · rintro (hy | rfl)
      · exact valid.1.2.2 _ (l' i).property y hy
      · exact m.property (l i)
  · intro x j
    rw [hl]
    constructor
    · intro edge
      by_cases hx : x ∈ B.1
      · exact Or.inl hx
      · apply Or.inr
        exact (m.val.eq_symm_apply).mpr (survives.2 _ (r' j).property x hx edge)
    · rintro (hx | rfl)
      · exact valid.1.2.2 x hx _ (r' j).property
      · simpa only [exteriorLeft, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.apply_symm_apply] using m.property (m.val.symm (r j))

private theorem zone_left {B : Block L R} {C : LabeledBlock G}
    (cores : C.coreLeft = B.1 ∧ C.coreRight = B.2) {x : L} :
    x ∈ C.zoneLeft ↔ Sum.inl x ∈ close G (vertices B) := by
  rw [LabeledBlock.zoneLeft, mem_union, mem_close, left_mem, ← cores.1]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hx
      exact Or.inr ⟨.inr (C.right j), right_mem.mpr (cores.2 ▸ mem_map_of_mem _ (mem_univ j)),
        (C.right_star _ _).mpr (Or.inr rfl)⟩
  · rintro (hx | ⟨v, hv, edge⟩)
    · exact Or.inl hx
    · cases v with
      | inl y => exact False.elim edge
      | inr y =>
        obtain ⟨j, _, rfl⟩ := mem_map.mp (cores.2.symm ▸ right_mem.mp hv)
        exact ((C.right_star _ _).mp edge).imp id (fun eq => by
          rw [eq]
          exact mem_map_of_mem _ (mem_univ j))

private theorem zone_right {B : Block L R} {C : LabeledBlock G}
    (cores : C.coreLeft = B.1 ∧ C.coreRight = B.2) {y : R} :
    y ∈ C.zoneRight ↔ Sum.inr y ∈ close G (vertices B) := by
  rw [LabeledBlock.zoneRight, mem_union, mem_close, right_mem, ← cores.2]
  constructor
  · rintro (hy | hy)
    · exact Or.inl hy
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact Or.inr ⟨.inl (C.left i), left_mem.mpr (cores.1 ▸ mem_map_of_mem _ (mem_univ i)),
        (C.left_star _ _).mpr (Or.inr rfl)⟩
  · rintro (hy | ⟨v, hv, edge⟩)
    · exact Or.inl hy
    · cases v with
      | inr x => exact False.elim edge
      | inl x =>
        obtain ⟨i, _, rfl⟩ := mem_map.mp (cores.1.symm ▸ left_mem.mp hv)
        exact ((C.left_star _ _).mp edge).imp id (fun eq => by
          rw [eq]
          exact mem_map_of_mem _ (mem_univ i))

private theorem labels_separated {B D : Block L R} {C E : LabeledBlock G}
    (hC : C.coreLeft = B.1 ∧ C.coreRight = B.2) (hE : E.coreLeft = D.1 ∧ E.coreRight = D.2)
    (far : ¬ Near (G := G) B D) : C.Separated E := by
  have disj := disjoint_left.mp (near_disjoint far)
  exact ⟨
    disjoint_left.mpr fun _ hx hy => disj (subset_close _ ((zone_left hC).mp hx)) ((zone_left hE).mp hy),
    disjoint_left.mpr fun _ hx hy => disj (subset_close _ ((zone_right hC).mp hx)) ((zone_right hE).mp hy),
    fun _ hx y hy edge =>
      disj (edge_mem_close (v := Sum.inr y) ((zone_left hC).mp hx) edge) ((zone_right hE).mp hy),
    fun x hx _ hy edge =>
      disj (edge_mem_close (v := Sum.inl x) ((zone_right hC).mp hy) edge) ((zone_left hE).mp hx)⟩

end Boundary

/-- The paper's forcing estimate before rescaling. The exponent `t` is a number of separated
blocks in the residual graph, with `79 * (t + |S|) ≥ q`. -/
@[expose] def SeparatedBlockEstimate {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] : Prop :=
  ∀ S ⊆ candidates G, (↑S : Set (Block L R)).Pairwise (fun B C => ¬ BlockAdjacent G B C) →
    let P := incidenceCount univ (surviving (G := G)) S
    P = 0 ∨ ∃ t : ℕ, 6*S.card ≤ Fintype.card L ∧ (candidates G).card ≤ 79*(t+S.card) ∧
      (P : ℝ) ≤ b^(Fintype.card L - 6*S.card)*(4/5)^t

section Forced

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

private def asUniv (V : Type) [Fintype V] : V ≃ (univ : Finset V) :=
  ⟨fun v => ⟨v, mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩

private def liftMatching : PerfectMatching G ↪ Matching G (univ : Finset L) (univ : Finset R) :=
  ⟨fun m => ⟨((asUniv L).symm.trans m.val).trans (asUniv R), fun x => m.property x.val⟩,
    fun _ _ eq => Subtype.ext (Equiv.ext fun x =>
      congrArg (fun k : Matching G (univ : Finset L) (univ : Finset R) =>
        (k.val (asUniv L x)).val) eq)⟩

/-- Forcing the boundary edges leaves a residual graph with a pack of intact separated blocks. -/
theorem separated_block_estimate (regular : Regular G 4) (bregman : BregmanEstimate) :
    SeparatedBlockEstimate G := by
  classical
  intro S sub independent
  let E := (univ : Finset (PerfectMatching G)).filter fun m => S ⊆ surviving m
  change E.card = 0 ∨ _
  by_cases empty : E = ∅
  · exact Or.inl (card_eq_zero.mpr empty)
  obtain ⟨m₀, hm₀⟩ := nonempty_iff_ne_empty.mpr empty
  have survival {m : PerfectMatching G} (hm : m ∈ E) {B : Block L R} (hB : B ∈ S) :
      Survives m B := (mem_surviving.mp ((mem_filter.mp hm).2 hB)).2
  let U := S.biUnion Prod.fst
  let V := S.biUnion Prod.snd
  let A := U ∪ V.map m₀.val.symm.toEmbedding
  let B := A.map m₀.val.toEmbedding
  have right_cut : B = V ∪ U.map m₀.val.toEmbedding := by
    have eq : (V.map m₀.val.symm.toEmbedding).map m₀.val.toEmbedding = V := by
      ext y
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [show B = (U ∪ V.map m₀.val.symm.toEmbedding).map m₀.val.toEmbedding from rfl,
      map_union, eq, union_comm]
  have left_disjoint : (↑S : Set (Block L R)).PairwiseDisjoint Prod.fst := by
    intro P hP Q hQ ne
    exact disjoint_left.mpr fun x hx hy => ne (candidate_eq_of_overlap regular
      (mem_candidates.mp (sub hP)) (mem_candidates.mp (sub hQ)) (Or.inl ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩))
  have right_disjoint : (↑S : Set (Block L R)).PairwiseDisjoint Prod.snd := by
    intro P hP Q hQ ne
    exact disjoint_left.mpr fun y hx hy => ne (candidate_eq_of_overlap regular
      (mem_candidates.mp (sub hP)) (mem_candidates.mp (sub hQ)) (Or.inr ⟨y, mem_inter.mpr ⟨hx, hy⟩⟩))
  have uc : U.card = 3 * S.card := by
    rw [show U = S.biUnion Prod.fst from rfl, card_biUnion left_disjoint]
    calc
      _ = ∑ _P ∈ S, 3 := sum_congr rfl fun P hP => (mem_candidates.mp (sub hP)).1.1
      _ = _ := by simp [Nat.mul_comm]
  have vc : V.card = 3 * S.card := by
    rw [show V = S.biUnion Prod.snd from rfl, card_biUnion right_disjoint]
    calc
      _ = ∑ _P ∈ S, 3 := sum_congr rfl fun P hP => (mem_candidates.mp (sub hP)).1.2.1
      _ = _ := by simp [Nat.mul_comm]
  have disjoint : Disjoint U (V.map m₀.val.symm.toEmbedding) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, eq⟩ := mem_map.mp hx'
    obtain ⟨Q, hQ, hyQ⟩ := mem_biUnion.mp hy
    have image : m₀.val x = y := by simpa using congrArg m₀.val eq.symm
    by_cases same : P = Q
    · exact boundary_right regular (mem_candidates.mp (sub hP)).1 (survival hm₀ hP) hxP
        (image.symm ▸ same.symm ▸ hyQ)
    · exact independent hP hQ same
        ⟨same, Or.inl ⟨x, hxP, y, hyQ, image ▸ m₀.property x⟩⟩
  have ac : A.card = 6 * S.card := by
    rw [show A = U ∪ V.map m₀.val.symm.toEmbedding from rfl, card_union_of_disjoint disjoint,
      card_map, uc, vc]
    omega
  have agrees (m : PerfectMatching G) (hm : m ∈ E) (x : L) (hx : x ∈ A) : m.val x = m₀.val x := by
    rcases mem_union.mp hx with core | exterior
    · obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp core
      exact (survival hm hP).1 x hxP (m₀.val x)
        (boundary_right regular (mem_candidates.mp (sub hP)).1 (survival hm₀ hP) hxP) (m₀.property x)
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp exterior
      obtain ⟨P, hP, hyP⟩ := mem_biUnion.mp hy
      have edge : G (m₀.val.symm y) y := by simpa using m₀.property (m₀.val.symm y)
      simpa using (survival hm hP).2 y hyP (m₀.val.symm y)
        (boundary_left regular (mem_candidates.mp (sub hP)).1 (survival hm₀ hP) hyP) edge
  let X := (univ : Finset L) \ A
  let Y := (univ : Finset R) \ B
  have restricted : E.card ≤ Fintype.card (Matching G X Y) := by
    rw [← card_map (f := liftMatching) (s := E)]
    apply card_le_restrict
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_map.mp hm
      apply cross_of_image _ (subset_univ _) (card_map _).symm
      intro x hx
      exact mem_map.mpr ⟨x.val, hx, (agrees n hn _ hx).symm⟩
    · intro m hm n hn x hx
      obtain ⟨m', hm', rfl⟩ := mem_map.mp hm
      obtain ⟨n', hn', rfl⟩ := mem_map.mp hn
      exact Subtype.ext ((agrees m' hm' _ hx).trans (agrees n' hn' _ hx).symm)
  have near_left {x : L} (hx : x ∈ A) : ∃ P ∈ S, Sum.inl x ∈ close G (vertices P) := by
    rcases mem_union.mp hx with core | exterior
    · obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp core
      exact ⟨P, hP, subset_close _ (left_mem.mpr hxP)⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp exterior
      obtain ⟨P, hP, hyP⟩ := mem_biUnion.mp hy
      exact ⟨P, hP, edge_mem_close (right_mem.mpr hyP) (by
        change G (m₀.val.symm y) y
        simpa using m₀.property (m₀.val.symm y))⟩
  have near_right {y : R} (hy : y ∈ B) : ∃ P ∈ S, Sum.inr y ∈ close G (vertices P) := by
    rw [right_cut] at hy
    rcases mem_union.mp hy with core | exterior
    · obtain ⟨P, hP, hyP⟩ := mem_biUnion.mp core
      exact ⟨P, hP, subset_close _ (right_mem.mpr hyP)⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp exterior
      obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hx
      exact ⟨P, hP, edge_mem_close (left_mem.mpr hxP) (m₀.property x)⟩
  obtain ⟨T, subT, distant, clear, packing⟩ := BlockPacking.pack regular sub
  let label (i : T) := (labelBlock regular (mem_candidates.mp (subT i.property))).val
  have cores (i : T) : (label i).coreLeft = i.val.1 ∧ (label i).coreRight = i.val.2 :=
    (labelBlock regular (mem_candidates.mp (subT i.property))).property
  have separated : (↑(univ : Finset T) : Set T).Pairwise
      fun i j => (label i).Separated (label j) := by
    intro i _ j _ ne
    exact labels_separated (cores i) (cores j)
      (distant i.property j.property (fun h => ne (Subtype.ext h)))
  have intact (i : T) (_ : i ∈ (univ : Finset T)) : (label i).Intact X Y := by
    have safeL {x : L} (hx : Sum.inl x ∈ close G (close G (vertices i.val))) : x ∈ X :=
      mem_sdiff.mpr ⟨mem_univ _, fun deleted => by
        obtain ⟨P, hP, nearP⟩ := near_left deleted
        exact disjoint_left.mp (near_disjoint (clear i.val i.property P hP)) hx nearP⟩
    have safeR {y : R} (hy : Sum.inr y ∈ close G (close G (vertices i.val))) : y ∈ Y :=
      mem_sdiff.mpr ⟨mem_univ _, fun deleted => by
        obtain ⟨P, hP, nearP⟩ := near_right deleted
        exact disjoint_left.mp (near_disjoint (clear i.val i.property P hP)) hy nearP⟩
    exact ⟨
      fun _ hx => safeL (subset_close _ ((zone_left (cores i)).mp hx)),
      fun _ hy => safeR (subset_close _ ((zone_right (cores i)).mp hy)),
      fun x hx y edge => safeR (edge_mem_close (v := Sum.inr y) ((zone_left (cores i)).mp hx)
        ((mem_leftNeighbors (G := G) (x := x)).mp edge)),
      fun y hy x edge => safeL (edge_mem_close (v := Sum.inl x) ((zone_right (cores i)).mp hy)
        ((mem_rightNeighbors (G := G) (y := y)).mp edge))⟩
  have fits : 6 * S.card ≤ Fintype.card L := ac ▸ card_le_univ A
  have live_card : X.card = Fintype.card L - 6 * S.card := by
    rw [show X = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), card_univ, ac]
  refine Or.inr ⟨T.card, fits, packing, ?_⟩
  calc
    _ ≤ (Fintype.card (Matching G X Y) : ℝ) := by exact_mod_cast restricted
    _ ≤ b^X.card * (5/6 : ℝ)^(deficit G X Y) * (4/5 : ℝ)^T.card := by
      simpa only [card_univ, Fintype.card_coe] using LabeledBlock.count label bregman regular separated intact
    _ ≤ _ := by
      rw [← live_card]
      have h : (5/6 : ℝ)^(deficit G X Y) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left h (pow_nonneg b_pos.le X.card)) (by positivity)

end Forced

private theorem rescale_forced {n q s t : ℕ} (fits : 6*s ≤ n) (located : q ≤ 79*(t+s)) :
    b^(n-6*s)*(4/5 : ℝ)^t ≤ (b^n*g^q)*(1/((4/5)*b^6))^s := by
  have g_lt : g < 1 := lt_of_pow_lt_pow_left₀ 79 zero_le_one (by rw [g_pow, one_pow]; norm_num)
  have hγ : (4/5 : ℝ)^(t+s) ≤ g^q := by
    rw [← g_pow, ← pow_mul]
    exact pow_le_pow_of_le_one g_pos.le g_lt.le located
  have ratio : (4/5 : ℝ)^t ≤ g^q/(4/5 : ℝ)^s := by
    apply (le_div_iff₀ (pow_pos (by norm_num) _)).mpr
    rwa [← pow_add]
  calc
    _ ≤ b^(n-6*s)*(g^q/(4/5 : ℝ)^s) := mul_le_mul_of_nonneg_left ratio (pow_nonneg b_pos.le _)
    _ = _ := by
      have split : b^n = b^(n-6*s)*(b^6)^s := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel fits]
      have recip : (1 / ((4/5 : ℝ)*b^6))^s = 1 / ((4/5 : ℝ)^s*(b^6)^s) := by
        rw [one_div_pow, mul_pow]
      rw [split, recip]
      field_simp [b_pos.ne', show (4/5 : ℝ) ≠ 0 by norm_num]

theorem forced_bound_of_separated_estimate {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : Bipartite L R} [DecidableRel G]
    (hreg : Regular G 4) (h : SeparatedBlockEstimate G) : ForcedSetBound G := by
  classical
  obtain ⟨color, valid⟩ := seven_colors (candidates G) (BlockAdjacent G) (adjacent_symm G)
    (fun _ ha => adjacent_degree hreg ha)
  refine ⟨color, fun j S sub => ?_⟩
  have subQ := sub.trans (filter_subset _ _)
  have independent : (↑S : Set (Block L R)).Pairwise (fun B C => ¬ BlockAdjacent G B C) := by
    intro B hB C hC ne edge
    have h1 := mem_filter.mp (sub hB)
    have h2 := mem_filter.mp (sub hC)
    exact valid h1.1 h2.1 ne edge (h1.2.trans h2.2.symm)
  rcases h S subQ independent with zero | ⟨t, fits, located, bound⟩
  · have hb := b_pos
    have hg := g_pos
    rw [zero, Nat.cast_zero]
    positivity
  · exact bound.trans (rescale_forced fits located)

theorem four_row_general {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) (bregmanRows : BregmanEstimate) :
    (factorCount 4 G : ℝ) ≤ b^(2 * Fintype.card L) ∧
      ((factorCount 4 G : ℝ) = b^(2 * Fintype.card L) ↔ IsK44Union G) :=
  four_row_bound_of_component_estimates G hreg bregman cubic
    (forced_bound_of_separated_estimate hreg (separated_block_estimate hreg bregmanRows))

/-- Strictness in the manuscript at every part size not divisible by four,
with the same hypotheses as the general extremal theorem. -/
theorem four_row_strict_of_not_dvd {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) (bregmanRows : BregmanEstimate)
    (width : ¬ 4 ∣ Fintype.card L) : (factorCount 4 G : ℝ) < b^(2 * Fintype.card L) := by
  obtain ⟨bound, equality⟩ := four_row_general G hreg bregman cubic bregmanRows
  apply lt_of_le_of_ne bound
  intro h
  obtain ⟨k, left, _, _⟩ := equality.mp h
  exact width ⟨k, by simpa [mul_comm] using Fintype.card_congr left⟩

end LatinSquareBound

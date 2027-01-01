module

public import LatinSquareBound.Components

public section

namespace LatinSquareBound.BlockPacking

open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

@[expose] def vertices (B : Block L R) : Finset (L ⊕ R) :=
  B.1.map Function.Embedding.inl ∪ B.2.map Function.Embedding.inr

omit [Fintype L] [Fintype R] in
@[simp] theorem left_mem {B : Block L R} {x : L} : Sum.inl x ∈ vertices B ↔ x ∈ B.1 := by
  simp [vertices, mem_map]

omit [Fintype L] [Fintype R] in
@[simp] theorem right_mem {B : Block L R} {y : R} : Sum.inr y ∈ vertices B ↔ y ∈ B.2 := by
  simp [vertices, mem_map]

private def neighbors (G : Bipartite L R) [DecidableRel G] : L ⊕ R → Finset (L ⊕ R)
  | .inl x => (leftNeighbors G x).map Function.Embedding.inr
  | .inr y => (rightNeighbors G y).map Function.Embedding.inl

omit [DecidableEq L] [DecidableEq R] in
private theorem mem_neighbors {v w : L ⊕ R} :
    w ∈ neighbors G v ↔ (asSimpleGraph G).Adj v w := by
  cases v <;> cases w <;> simp [neighbors, asSimpleGraph, mem_map]

omit [DecidableEq L] [DecidableEq R] in
private theorem neighbor_card (regular : Regular G 4) (v : L ⊕ R) :
    (neighbors G v).card = 4 := by
  cases v with
  | inl x => exact (card_map _).trans (regular.1 x)
  | inr y => exact (card_map _).trans (regular.2 y)

def close (G : Bipartite L R) [DecidableRel G] (A : Finset (L ⊕ R)) :=
  A ∪ A.biUnion (neighbors G)

theorem mem_close {A : Finset (L ⊕ R)} {v : L ⊕ R} :
    v ∈ close G A ↔ v ∈ A ∨ ∃ u ∈ A, (asSimpleGraph G).Adj u v := by
  simp [close, mem_neighbors]

theorem subset_close (A : Finset (L ⊕ R)) : A ⊆ close G A :=
  fun _ h => mem_close.mpr (Or.inl h)

theorem edge_mem_close {A : Finset (L ⊕ R)} {u v : L ⊕ R}
    (hu : u ∈ A) (edge : (asSimpleGraph G).Adj u v) : v ∈ close G A :=
  mem_close.mpr (Or.inr ⟨u, hu, edge⟩)

private theorem close_inter (A B : Finset (L ⊕ R)) :
    (close G A ∩ B).Nonempty ↔ (A ∩ close G B).Nonempty := by
  have swap (A B : Finset (L ⊕ R)) : (close G A ∩ B).Nonempty → (A ∩ close G B).Nonempty := by
    rintro ⟨v, hv⟩
    obtain ⟨ha, hb⟩ := mem_inter.mp hv
    rcases mem_close.mp ha with old | ⟨u, hu, edge⟩
    · exact ⟨v, mem_inter.mpr ⟨old, subset_close _ hb⟩⟩
    · exact ⟨u, mem_inter.mpr ⟨hu, edge_mem_close hb edge.symm⟩⟩
  exact ⟨swap A B, fun h => by simpa only [inter_comm] using swap B A (by simpa only [inter_comm] using h)⟩

@[expose] def Near (B C : Block L R) : Prop :=
  (close G (close G (close G (vertices B))) ∩ vertices C).Nonempty

theorem near_disjoint {B C : Block L R} (far : ¬ Near (G := G) B C) :
    Disjoint (close G (close G (vertices B))) (close G (vertices C)) := by
  refine disjoint_left.mpr fun v hv hw => far ?_
  exact (close_inter _ _).mpr ⟨v, mem_inter.mpr ⟨hv, hw⟩⟩

private theorem near_symm : Std.Symm (Near (G := G)) := by
  refine ⟨fun B C h => ?_⟩
  unfold Near at *
  rw [close_inter, close_inter, close_inter, inter_comm] at h
  exact h

private theorem near_refl {B : Block L R} (valid : IsCandidate G B) : Near (G := G) B B := by
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [valid.1.1]; decide : 0 < B.1.card)
  have h := left_mem.mpr hx
  exact ⟨Sum.inl x, mem_inter.mpr ⟨subset_close _ (subset_close _ (subset_close _ h)), h⟩⟩

private theorem first_shell (regular : Regular G 4) {B : Block L R} (valid : IsK33 G B) :
    (close G (vertices B) \ vertices B).card ≤ 6 := by
  classical
  let A := vertices B
  have shell : close G A \ A ⊆ A.biUnion (fun v => neighbors G v \ A) := by
    intro w hw
    have ⟨inside, outside⟩ := mem_sdiff.mp hw
    obtain ⟨v, hv, edge⟩ := (mem_close.mp inside).resolve_left outside
    exact mem_biUnion.mpr ⟨v, hv, mem_sdiff.mpr ⟨mem_neighbors.mpr edge, outside⟩⟩
  have right_shell (x : L) (hx : x ∈ B.1) :
      (neighbors G (.inl x) \ A).card = 1 := by
    have eq : neighbors G (.inl x) \ A =
        ((leftNeighbors G x) \ B.2).map Function.Embedding.inr := by
      ext w
      cases w <;> simp [neighbors, A, mem_map, and_comm]
    rw [eq, card_map, card_sdiff_of_subset (fun y hy => mem_leftNeighbors.mpr (valid.2.2 x hx y hy)),
      regular.1, valid.2.1]
  have left_shell (y : R) (hy : y ∈ B.2) :
      (neighbors G (.inr y) \ A).card = 1 := by
    have eq : neighbors G (.inr y) \ A =
        ((rightNeighbors G y) \ B.1).map Function.Embedding.inl := by
      ext w
      cases w <;> simp [neighbors, A, mem_map, and_comm]
    rw [eq, card_map, card_sdiff_of_subset (fun x hx => mem_rightNeighbors.mpr (valid.2.2 x hx y hy)),
      regular.2, valid.1]
  calc
    _ ≤ (A.biUnion fun v => neighbors G v \ A).card := card_le_card shell
    _ ≤ ∑ v ∈ A, (neighbors G v \ A).card := card_biUnion_le
    _ = ∑ _v ∈ A, 1 := sum_congr rfl fun v hv => by
      cases v with
      | inl x => exact right_shell x (left_mem.mp hv)
      | inr y => exact left_shell y (right_mem.mp hv)
    _ ≤ 6 := by
      simpa [A, vertices, valid.1, valid.2.1] using
        (card_union_le (B.1.map Function.Embedding.inl) (B.2.map Function.Embedding.inr))

private theorem next_shell (regular : Regular G 4) (A : Finset (L ⊕ R)) :
    (close G (close G A) \ close G A).card ≤ 3 * (close G A \ A).card := by
  classical
  let X := close G A
  let front := X \ A
  have cover : close G X \ X ⊆ front.biUnion (fun v => neighbors G v \ X) := by
    intro w hw
    obtain ⟨inside, outside⟩ := mem_sdiff.mp hw
    obtain ⟨v, hv, edge⟩ := (mem_close.mp inside).resolve_left outside
    have missing : v ∉ A := fun ha => outside (edge_mem_close ha edge)
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hv, missing⟩, mem_sdiff.mpr ⟨mem_neighbors.mpr edge, outside⟩⟩
  have at_most (v : L ⊕ R) (hv : v ∈ front) : (neighbors G v \ X).card ≤ 3 := by
    obtain ⟨inside, missing⟩ := mem_sdiff.mp hv
    obtain ⟨u, hu, edge⟩ := (mem_close.mp inside).resolve_left missing
    have hit : (neighbors G v ∩ X).Nonempty :=
      ⟨u, mem_inter.mpr ⟨mem_neighbors.mpr edge.symm, subset_close _ hu⟩⟩
    have sum := card_sdiff_add_card_inter (neighbors G v) X
    have positive := card_pos.mpr hit
    rw [neighbor_card regular] at sum
    omega
  calc
    _ ≤ (front.biUnion fun v => neighbors G v \ X).card := card_le_card cover
    _ ≤ ∑ v ∈ front, (neighbors G v \ X).card := card_biUnion_le
    _ ≤ ∑ _v ∈ front, 3 := sum_le_sum at_most
    _ = _ := by simp [Nat.mul_comm, front, X]

private theorem distance_three_card (regular : Regular G 4) {B : Block L R} (valid : IsK33 G B) :
    (close G (close G (close G (vertices B))) \ vertices B).card ≤ 78 := by
  let A := vertices B
  let A₁ := close G A
  let A₂ := close G A₁
  let A₃ := close G A₂
  have first : (A₁ \ A).card ≤ 6 := first_shell regular valid
  have second : (A₂ \ A₁).card ≤ 3 * (A₁ \ A).card := next_shell regular A
  have third : (A₃ \ A₂).card ≤ 3 * (A₂ \ A₁).card := next_shell regular A₁
  have sub₀ : A ⊆ A₁ := subset_close A
  have sub₁ : A₁ ⊆ A₂ := subset_close A₁
  have sub₂ : A₂ ⊆ A₃ := subset_close A₂
  have c₀ := card_sdiff_add_card_eq_card sub₀
  have c₁ := card_sdiff_add_card_eq_card sub₁
  have c₂ := card_sdiff_add_card_eq_card sub₂
  have total := card_sdiff_add_card_eq_card (sub₀.trans (sub₁.trans sub₂))
  change (A₃ \ A).card ≤ 78
  omega

private theorem same_block (regular : Regular G 4) {B C : Block L R}
    (hB : B ∈ candidates G) (hC : C ∈ candidates G) {w : L ⊕ R}
    (b : w ∈ vertices B) (c : w ∈ vertices C) : B = C := by
  apply candidate_eq_of_overlap regular (mem_candidates.mp hB) (mem_candidates.mp hC)
  cases w with
  | inl x => exact Or.inl ⟨x, mem_inter.mpr ⟨left_mem.mp b, left_mem.mp c⟩⟩
  | inr y => exact Or.inr ⟨y, mem_inter.mpr ⟨right_mem.mp b, right_mem.mp c⟩⟩

private theorem near_card [DecidableRel (Near (G := G))] (regular : Regular G 4)
    {B : Block L R} (hB : B ∈ candidates G) :
    ((candidates G).filter (Near (G := G) B)).card ≤ 79 := by
  classical
  let others := ((candidates G).filter (Near (G := G) B)).erase B
  let shell := close G (close G (close G (vertices B))) \ vertices B
  have touches (C : others) : ∃ w ∈ shell, w ∈ vertices C.val := by
    obtain ⟨ne, nearly⟩ := mem_erase.mp C.property
    obtain ⟨valid, w, hw⟩ := mem_filter.mp nearly
    obtain ⟨inside, block⟩ := mem_inter.mp hw
    exact ⟨w, mem_sdiff.mpr ⟨inside, fun shared => ne (same_block regular valid hB block shared)⟩, block⟩
  let map (C : others) : shell := ⟨(touches C).choose, (touches C).choose_spec.1⟩
  have inj : Function.Injective map := by
    intro C D eq
    apply Subtype.ext
    apply same_block regular (mem_filter.mp (mem_erase.mp C.property).2).1
      (mem_filter.mp (mem_erase.mp D.property).2).1 (touches C).choose_spec.2
    have same : (touches C).choose = (touches D).choose := congrArg Subtype.val eq
    rw [same]
    exact (touches D).choose_spec.2
  have n := Fintype.card_le_of_injective map inj
  simp only [Fintype.card_coe] at n
  have bound : shell.card ≤ 78 := distance_three_card regular (mem_candidates.mp hB).1
  have total := card_erase_add_one (mem_filter.mpr ⟨hB, near_refl (mem_candidates.mp hB)⟩)
  change others.card + 1 = _ at total
  omega

theorem pack (regular : Regular G 4) {S : Finset (Block L R)} (hS : S ⊆ candidates G) :
    ∃ T ⊆ candidates G, (↑T : Set (Block L R)).Pairwise (fun B C => ¬ Near (G := G) B C) ∧
      (∀ B ∈ T, ∀ C ∈ S, ¬ Near (G := G) B C) ∧ (candidates G).card ≤ 79 * (T.card + S.card) := by
  classical
  let Q := candidates G
  let available := Q.filter fun B => ∀ C ∈ S, ¬ Near (G := G) B C
  let independent := available.powerset.filter fun U : Finset (Block L R) =>
    (U : Set (Block L R)).Pairwise fun B C => ¬ Near (G := G) B C
  have nonempty : independent.Nonempty := ⟨∅, by simp [independent]⟩
  obtain ⟨T, hT, maximal⟩ := exists_max_image independent Finset.card nonempty
  have ht := mem_filter.mp hT
  have subT : T ⊆ available := mem_powerset.mp ht.1
  have fromS : ∀ B ∈ T, ∀ C ∈ S, ¬ Near (G := G) B C :=
    fun B hB => (mem_filter.mp (subT hB)).2
  have covers (C : Block L R) (hC : C ∈ Q) : ∃ B ∈ S ∪ T, Near (G := G) B C := by
    by_contra! uncovered
    have live : C ∈ available :=
      mem_filter.mpr ⟨hC, fun B hB h => uncovered B (mem_union_left _ hB) (near_symm.symm _ _ h)⟩
    have fresh : C ∉ T := fun h => uncovered C (mem_union_right _ h) (near_refl (mem_candidates.mp hC))
    have larger : insert C T ∈ independent := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset live subT), ?_⟩
      intro B hB D hD ne edge
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hB hD
      rcases hB with rfl | hB <;> rcases hD with rfl | hD
      · exact ne rfl
      · exact uncovered D (mem_union_right _ hD) (near_symm.symm _ _ edge)
      · exact uncovered B (mem_union_right _ hB) edge
      · exact ht.2 hB hD ne edge
    have impossible := maximal (insert C T) larger
    rw [card_insert_of_notMem fresh] at impossible
    omega
  refine ⟨T, subT.trans (filter_subset _ _), ht.2, fromS, ?_⟩
  calc
    Q.card ≤ ((S ∪ T).biUnion fun B => Q.filter (Near (G := G) B)).card :=
      card_le_card fun C hC => by
        obtain ⟨B, hB, edge⟩ := covers C hC
        exact mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hC, edge⟩⟩
    _ ≤ ∑ B ∈ S ∪ T, (Q.filter (Near (G := G) B)).card := card_biUnion_le
    _ ≤ ∑ _B ∈ S ∪ T, 79 := sum_le_sum fun B hB => near_card regular
      ((mem_union.mp hB).elim (fun h => hS h) (fun h => (subT.trans (filter_subset _ _)) h))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      change (S ∪ T).card * 79 ≤ _
      rw [Nat.mul_comm ((S ∪ T).card) 79]
      exact Nat.mul_le_mul_left _ ((card_union_le S T).trans_eq (Nat.add_comm _ _))

end LatinSquareBound.BlockPacking

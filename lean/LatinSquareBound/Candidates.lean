module

public import LatinSquareBound.Graph
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace LatinSquareBound

open Finset

abbrev Block (L R : Type*) := Finset L × Finset R

def IsK33 {L R : Type*} (G : Bipartite L R) (B : Block L R) : Prop :=
  B.1.card = 3 ∧ B.2.card = 3 ∧ ∀ x ∈ B.1, ∀ y ∈ B.2, G x y

def Survives {L R : Type*} {G : Bipartite L R} (m : PerfectMatching G) (B : Block L R) : Prop :=
  (∀ x ∈ B.1, ∀ y ∉ B.2, G x y → m.val x = y) ∧
  (∀ y ∈ B.2, ∀ x ∉ B.1, G x y → m.val x = y)

def IsCandidate {L R : Type*} (G : Bipartite L R) (B : Block L R) : Prop :=
  IsK33 G B ∧ ∃ m : PerfectMatching G, Survives m B

section Graph

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

noncomputable def candidates (G : Bipartite L R) : Finset (Block L R) := by
  classical exact univ.filter (IsCandidate G)

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
@[simp] theorem mem_candidates {B : Block L R} : B ∈ candidates G ↔ IsCandidate G B := by
  classical simp [candidates]

noncomputable def surviving (m : PerfectMatching G) : Finset (Block L R) := by
  classical exact (candidates G).filter (Survives m)

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
@[simp] theorem mem_surviving {m : PerfectMatching G} {B : Block L R} :
    B ∈ surviving m ↔ IsCandidate G B ∧ Survives m B := by
  classical simp [surviving]

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
theorem surviving_subset (m : PerfectMatching G) : surviving m ⊆ candidates G := by
  classical exact Finset.filter_subset _ _

private theorem overlap_of_three_subsets {α : Type*} [DecidableEq α]
    {A B N : Finset α} (ha : A ⊆ N) (hb : B ⊆ N)
    (hA : A.card = 3) (hB : B.card = 3) (hN : N.card = 4) :
    1 < (A ∩ B).card := by
  have hunion := card_le_card (union_subset ha hb)
  have hsum := card_union_add_card_inter A B
  omega

theorem candidate_eq_of_overlap {B C : Block L R} (hreg : Regular G 4)
    (hB : IsCandidate G B) (hC : IsCandidate G C)
    (overlap : (B.1 ∩ C.1).Nonempty ∨ (B.2 ∩ C.2).Nonempty) : B = C := by
  obtain ⟨⟨bl, br, bEdge⟩, m, mCross⟩ := hB
  obtain ⟨⟨cl, cr, cEdge⟩, _, _⟩ := hC
  have rightPair (x : L) (xb : x ∈ B.1) (xc : x ∈ C.1) : 1 < (B.2 ∩ C.2).card :=
    overlap_of_three_subsets (fun _ hy => mem_leftNeighbors.mpr (bEdge x xb _ hy))
      (fun _ hy => mem_leftNeighbors.mpr (cEdge x xc _ hy)) br cr (hreg.1 x)
  have leftPair (y : R) (yb : y ∈ B.2) (yc : y ∈ C.2) : 1 < (B.1 ∩ C.1).card :=
    overlap_of_three_subsets (fun _ hx => mem_rightNeighbors.mpr (bEdge _ hx y yb))
      (fun _ hx => mem_rightNeighbors.mpr (cEdge _ hx y yc)) bl cl (hreg.2 y)
  have leftTwo : 1 < (B.1 ∩ C.1).card := by
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := overlap
    · obtain ⟨y, hy, _, _, _⟩ := one_lt_card.mp (rightPair x (mem_inter.mp hx).1 (mem_inter.mp hx).2)
      exact leftPair y (mem_inter.mp hy).1 (mem_inter.mp hy).2
    · exact leftPair y (mem_inter.mp hy).1 (mem_inter.mp hy).2
  obtain ⟨x, hx, x', hx', hxx⟩ := one_lt_card.mp leftTwo
  obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.mp (rightPair x (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  apply Prod.ext
  · apply (eq_of_subset_of_card_le (s := C.1) (t := B.1) ?_ (by omega)).symm
    intro z hz
    by_contra hzb
    exact hyy ((mCross.2 y (mem_inter.mp hy).1 z hzb (cEdge z hz y (mem_inter.mp hy).2)).symm.trans
      (mCross.2 y' (mem_inter.mp hy').1 z hzb (cEdge z hz y' (mem_inter.mp hy').2)))
  · apply (eq_of_subset_of_card_le (s := C.2) (t := B.2) ?_ (by omega)).symm
    intro z hz
    by_contra hzb
    exact hxx (m.val.injective
      ((mCross.1 x (mem_inter.mp hx).1 z hzb (cEdge x (mem_inter.mp hx).2 z hz)).trans
        (mCross.1 x' (mem_inter.mp hx').1 z hzb (cEdge x' (mem_inter.mp hx').2 z hz)).symm))

private theorem candidate_left_disjoint (hreg : Regular G 4) :
    (↑(candidates G) : Set (Block L R)).PairwiseDisjoint Prod.fst := by
  classical
  intro B hB C hC hne
  apply Finset.disjoint_left.mpr
  intro x hx hxc
  exact hne (candidate_eq_of_overlap hreg (mem_candidates.mp hB) (mem_candidates.mp hC)
    (Or.inl ⟨x, mem_inter.mpr ⟨hx, hxc⟩⟩))

private theorem candidate_union_count (hreg : Regular G 4) {Q : Finset (Block L R)}
    (hq : Q ⊆ candidates G) : (Q.biUnion Prod.fst).card = 3 * Q.card := by
  classical
  have disjoint : (↑Q : Set (Block L R)).PairwiseDisjoint Prod.fst := by
    intro B hB C hC hne
    exact candidate_left_disjoint hreg (hq hB) (hq hC) hne
  rw [Finset.card_biUnion disjoint]
  calc
    _ = ∑ B ∈ Q, 3 := sum_congr rfl fun B hB => (mem_candidates.mp (hq hB)).1.1
    _ = _ := by simp [Nat.mul_comm]

theorem candidate_card_bound (hreg : Regular G 4) : 3 * (candidates G).card ≤ Fintype.card L := by
  classical
  have hunion : ((candidates G).biUnion Prod.fst).card ≤ Fintype.card L :=
    Finset.card_le_univ _
  rwa [candidate_union_count hreg Subset.rfl] at hunion

omit [DecidableEq L] in
/-- If all the active blocks cover the left side, the exterior edges determine the matching. -/
theorem matching_eq_of_cover (hreg : Regular G 4) {m m' : PerfectMatching G}
    (hsame : surviving m = surviving m')
    (hcover : ∀ x : L, ∃ B ∈ surviving m, x ∈ B.1) : m = m' := by
  apply Subtype.ext
  ext x
  obtain ⟨B, hB, hx⟩ := hcover x
  have hBm' : B ∈ surviving m' := hsame ▸ hB
  obtain ⟨⟨⟨_, hcard, _⟩, _⟩, hcross⟩ := mem_surviving.mp hB
  have hext : ∃ y, G x y ∧ y ∉ B.2 := by
    by_contra! h
    have hsub : leftNeighbors G x ⊆ B.2 := fun y hy => h y (mem_leftNeighbors.mp hy)
    have hle := card_le_card hsub
    rw [hreg.1 x, hcard] at hle
    omega
  obtain ⟨y, hy, hyB⟩ := hext
  exact (hcross.1 x hx y hyB hy).trans ((mem_surviving.mp hBm').2.1 x hx y hyB hy).symm

theorem surviving_four_unique (hreg : Regular G 4) (hn : Fintype.card L = 12)
    {m m' : PerfectMatching G} (hm : (surviving m).card = 4) (hm' : (surviving m').card = 4) : m = m' := by
  classical
  have cap : (candidates G).card ≤ 4 := by have := candidate_card_bound hreg; omega
  have all (p : PerfectMatching G) (hp : (surviving p).card = 4) : surviving p = candidates G :=
    eq_of_subset_of_card_le (surviving_subset p) (by omega)
  apply matching_eq_of_cover hreg ((all m hm).trans (all m' hm').symm)
  have union : ((surviving m).biUnion Prod.fst) = (univ : Finset L) :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [candidate_union_count hreg (surviving_subset m), hm, card_univ, hn])
  intro x
  apply mem_biUnion.mp
  rw [union]
  exact mem_univ _

end Graph

end LatinSquareBound

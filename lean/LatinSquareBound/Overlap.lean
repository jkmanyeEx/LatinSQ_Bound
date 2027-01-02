module

public import LatinSquareBound.Events

/-! Packing actual candidate vertex sets. A boundary is a matching, so away
from the two chosen matching edges all neighbours of a vertex agree with it
on membership in both blocks. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G] {B C : Block L R}

omit [DecidableEq L] in
theorem eligible_three_exits (reg : Regular G 4) (h : Eligible G B)
    (e : B.1.card = 3) : (exits G B).card = 3 := by
  have full : exits G B = B.1 := by
    apply filter_eq_self.mpr
    intro x _
    by_contra! none
    have sub : leftNeighbors G x ⊆ B.2 := by
      intro y hy
      by_contra out
      exact none y out (mem_leftNeighbors.mp hy)
    have := card_le_card sub
    rw [reg.1, ← h.1, e] at this
    omega
  rw [full, e]

namespace Overlap

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableRel G] in
private theorem agrees {m : PerfectMatching G} (h : Survives m B)
    {x : L} {y : R} (adj : G x y) (ne : m.val x ≠ y) :
    x ∈ B.1 ↔ y ∈ B.2 :=
  ⟨fun hx ↦ Classical.byContradiction fun hy ↦ ne (h.1 x hx y hy adj),
    fun hy ↦ Classical.byContradiction fun hx ↦ ne (h.2 y hy x hx adj)⟩

private theorem common {V : Type} [DecidableEq V] {s t : Finset V}
    {a b : V} (card : s.card = 4)
    (h : ∀ y ∈ s, a ≠ y → b ≠ y → y ∈ t) :
    2 ≤ t.card := by
  have sub : s \ {a,b} ⊆ t := by
    intro y hy
    obtain ⟨hs, ne⟩ := mem_sdiff.mp hy
    simp only [mem_insert, mem_singleton, not_or] at ne
    exact h y hs (Ne.symm ne.1) (Ne.symm ne.2)
  have bound := (card_le_card_sdiff_add_card (s := s) (t := {a,b})).trans
    (Nat.add_le_add (card_le_card sub) card_le_two)
  omega

omit [DecidableEq L] in
private theorem row (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    {x : L} (hx : x ∈ B.1) {t : Finset R}
    (inc : ∀ y ∈ B.2, (x ∈ C.1 ↔ y ∈ C.2) → y ∈ t) :
    2 ≤ t.card := by
  obtain ⟨m, hm⟩ := b.2.2.2
  obtain ⟨n, hn⟩ := c.2.2.2
  refine common (a := m.val x) (b := n.val x) (reg.1 x) ?_
  intro y hy um un
  have h := mem_leftNeighbors.mp hy
  exact inc y ((agrees hm h um).mp hx) (agrees hn h un)

omit [DecidableEq R] in
private theorem col (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    {y : R} (hy : y ∈ B.2) (out : y ∉ C.2) :
    2 ≤ (B.1 \ C.1).card := by
  obtain ⟨m, hm⟩ := b.2.2.2
  obtain ⟨n, hn⟩ := c.2.2.2
  refine common (a := m.val.symm y) (b := n.val.symm y) (reg.2 y) ?_
  intro x hx um un
  have h := mem_rightNeighbors.mp hx
  have em : m.val x ≠ y := fun e ↦ um (m.val.symm_apply_eq.mpr e.symm)
  have en : n.val x ≠ y := fun e ↦ un (n.val.symm_apply_eq.mpr e.symm)
  exact mem_sdiff.mpr ⟨(agrees hm h em).mpr hy, fun hi ↦ out ((agrees hn h en).mp hi)⟩

omit [DecidableEq L] in
private theorem row_diff (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    {x : L} (hx : x ∈ B.1) (out : x ∉ C.1) :
    2 ≤ (B.2 \ C.2).card :=
  row reg b c hx (fun _ hy eq ↦ mem_sdiff.mpr ⟨hy, fun hi ↦ out (eq.mpr hi)⟩)

omit [DecidableEq R] in
private theorem contain (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    (sub : B.1 ⊆ C.1) : B.2 ⊆ C.2 := by
  intro y hy
  by_contra out
  have h := col reg b c hy out
  rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at h
  omega

/-- Distinct blocks must both use at least two columns outside the other. -/
theorem diff (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C) (ne : B ≠ C) :
    2 ≤ (B.2 \ C.2).card := by
  by_cases sub : B.1 ⊆ C.1
  · have right := contain reg b c sub
    have back : C.1 ⊆ B.1 := by
      intro x hx
      by_contra out
      have big := row_diff reg c b hx out
      rw [card_sdiff_of_subset right] at big
      have lo : 3 ≤ B.2.card := b.1 ▸ b.2.1
      have hi : C.2.card ≤ 4 := c.1 ▸ c.2.2.1
      omega
    exact (ne (Prod.ext (Subset.antisymm sub back)
      (Subset.antisymm right (contain reg c b back)))).elim
  obtain ⟨x,hx,out⟩ := not_subset.mp sub
  exact row_diff reg b c hx out

theorem pair (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    (ne : B ≠ C) (overlap : (B.1 ∩ C.1).Nonempty) :
    B.1.card = 4 ∧ (B.2 ∩ C.2).card = 2 := by
  obtain ⟨x,hx⟩ := overlap
  obtain ⟨hb,hc⟩ := mem_inter.mp hx
  have lo : 2 ≤ (B.2 ∩ C.2).card :=
    row reg b c hb (fun _ hy eq ↦ mem_inter.mpr ⟨hy, eq.mp hc⟩)
  have hi := diff reg b c ne
  have total := card_sdiff_add_card_inter B.2 C.2
  have s := b.1
  have w := b.2.2.1
  omega

end Overlap

/-- Two different eligible sets sharing a left vertex have two common
columns. Every one of their four rows has a neighbour outside the set. -/
theorem eligible_overlap (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    (ne : B ≠ C) (overlap : (B.1 ∩ C.1).Nonempty) :
    B.1.card = 4 ∧ (exits G B).card = 4 ∧ (B.2 ∩ C.2).card = 2 := by
  obtain ⟨size, pair⟩ := Overlap.pair reg b c ne overlap
  obtain ⟨n,hn⟩ := c.2.2.2
  refine ⟨size, ?_, pair⟩
  suffices h : exits G B = B.1 by rw [h,size]
  apply filter_eq_self.mpr
  intro x _
  by_contra! none
  have sub : leftNeighbors G x ⊆ B.2 := by
    intro y hy
    by_contra out
    exact none y out (mem_leftNeighbors.mp hy)
  have sz : ((leftNeighbors G x).erase (n.val x)).card = 3 := by
    rw [card_erase_of_mem (mem_leftNeighbors.mpr (n.property x)), reg.1]
  by_cases h : x ∈ C.1
  · have incl : (leftNeighbors G x).erase (n.val x) ⊆ B.2 ∩ C.2 := by
      intro y hy
      obtain ⟨ny,hy⟩ := mem_erase.mp hy
      exact mem_inter.mpr ⟨sub hy, (Overlap.agrees hn (mem_leftNeighbors.mp hy) ny.symm).mp h⟩
    have := card_le_card incl
    omega
  · have incl : (leftNeighbors G x).erase (n.val x) ⊆ B.2 \ C.2 := by
      intro y hy
      obtain ⟨ny,hy⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨sub hy, fun mem ↦
        h ((Overlap.agrees hn (mem_leftNeighbors.mp hy) ny.symm).mpr mem)⟩
    have := card_le_card incl
    have count := card_sdiff_add_card_inter B.2 C.2
    have balance := b.1
    omega

/-- Distinct members using a given row cannot use the same exterior edge. -/
private theorem exit_unique (reg : Regular G 4) (b : Eligible G B) (c : Eligible G C)
    {x : L} {y : R} (xb : x ∈ B.1) (xc : x ∈ C.1) (yb : y ∉ B.2) (yc : y ∉ C.2)
    (adj : G x y) : B = C := by
  by_contra ne
  have pair := (Overlap.pair reg b c ne ⟨x,mem_inter.mpr ⟨xb,xc⟩⟩).2
  obtain ⟨m,hm⟩ := b.2.2.2
  obtain ⟨n,hn⟩ := c.2.2.2
  have sub : (leftNeighbors G x).erase y ⊆ B.2 ∩ C.2 := by
    intro z hz
    obtain ⟨nz,hz⟩ := mem_erase.mp hz
    have g := mem_leftNeighbors.mp hz
    exact mem_inter.mpr
      ⟨Classical.byContradiction (fun ho ↦ nz ((hm.1 _ xb _ ho g).symm.trans (hm.1 _ xb _ yb adj))),
       Classical.byContradiction (fun ho ↦ nz ((hn.1 _ xc _ ho g).symm.trans (hn.1 _ xc _ yc adj)))⟩
  have := card_le_card sub
  rw [pair, card_erase_of_mem (mem_leftNeighbors.mpr adj), reg.1] at this
  omega

private theorem row_cap (reg : Regular G 4) (T : Finset (Block L R))
    (valid : ∀ B ∈ T, Eligible G B) (all : ∀ B ∈ T, (exits G B).card = 4) (x : L) :
    (T.filter fun B ↦ x ∈ B.1).card ≤ 4 := by
  classical
  let U := T.filter fun B ↦ x ∈ B.1
  have good (B : U) : B.val ∈ T ∧ x ∈ B.val.1 := mem_filter.mp B.property
  have ext (B : U) : ∃ y, y ∉ B.val.2 ∧ G x y := by
    have eq : exits G B.val = B.val.1 := eq_of_subset_of_card_le (filter_subset _ _)
      ((valid _ (good B).1).2.2.1.trans_eq (all _ (good B).1).symm)
    exact (mem_filter.mp (show x ∈ exits G B.val by rw [eq]; exact (good B).2)).2
  choose f hf using ext
  let g (B : U) : ↥(leftNeighbors G x) := ⟨f B, mem_leftNeighbors.mpr (hf B).2⟩
  have inj : Function.Injective g := by
    intro B C eq
    have e : f B = f C := congrArg Subtype.val eq
    apply Subtype.ext
    exact exit_unique reg (valid _ (good B).1) (valid _ (good C).1)
      (good B).2 (good C).2 (hf B).1 (by rw [e]; exact (hf C).1) (hf B).2
  exact (card_le_card_of_injective inj).trans_eq (reg.1 x)

/-- A simultaneous bound on the two types of eligible sets. Sets with fewer
than four exits have disjoint rows. The remaining sets have at most four
incidences at each row and exactly four rows each. -/
theorem packing (reg : Regular G 4) (S : Finset (Block L R))
    (valid : ∀ B ∈ S, Eligible G B) :
    (∑ B ∈ S.filter (fun B ↦ (exits G B).card < 4), B.1.card) ≤ Fintype.card L ∧
    (S.filter (fun B ↦ (exits G B).card = 4)).card ≤ Fintype.card L := by
  classical
  constructor
  · let U := S.filter fun B ↦ (exits G B).card < 4
    have disjoint : (↑U : Set (Block L R)).PairwiseDisjoint Prod.fst := by
      intro B hB C hC ne
      obtain ⟨hb,small⟩ := mem_filter.mp (show B ∈ U from hB)
      obtain ⟨hc,_⟩ := mem_filter.mp (show C ∈ U from hC)
      apply disjoint_left.mpr
      intro x hx hy
      exact small.ne (eligible_overlap reg (valid B hb) (valid C hc) ne
        ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩).2.1
    rw [← card_biUnion disjoint]
    exact card_le_univ _
  · let T := S.filter fun B ↦ (exits G B).card = 4
    have v : ∀ B ∈ T, Eligible G B := fun B hb ↦ valid B (mem_filter.mp hb).1
    have h : ∀ B ∈ T, (exits G B).card = 4 := fun _ hb ↦ (mem_filter.mp hb).2
    have size (B) (hb : B ∈ T) : B.1.card = 4 := by
      have sub : exits G B ⊆ B.1 := filter_subset _ _
      exact (v B hb).2.2.1.antisymm ((h B hb).symm.le.trans (card_le_card sub))
    have bound : T.card * 4 ≤ Fintype.card L * 4 := by
      calc
        _ = ∑ _ ∈ T, (4 : ℕ) := by simp
        _ = ∑ B ∈ T, ∑ x : L, if x ∈ B.1 then 1 else 0 := by
          apply sum_congr rfl
          intro B hb
          rw [← card_filter, filter_mem_eq_inter, univ_inter, size B hb]
        _ = ∑ x : L, (T.filter fun B ↦ x ∈ B.1).card := by
          rw [sum_comm]
          simp only [card_filter]
        _ ≤ ∑ _ : L, (4 : ℕ) := sum_le_sum fun x _ ↦ row_cap reg T v h x
        _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right bound (by decide)

end LatinSquareBound.Recurrence

module

public import LatinSquareBound.Overlap
public import LatinSquareBound.Occurs

/-! The union bound over *vertex sets*. Each set is charged once, irrespective
of how many first matchings produce it. -/

public section
namespace LatinSquareBound.Recurrence

open Finset
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

@[expose] noncomputable def events (G : Bipartite L R) : Finset (Block L R) := by
  classical
  exact univ.filter (Occurs G)

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
@[simp] theorem mem_events {B : Block L R} : B ∈ events G ↔ Occurs G B := by
  classical
  simp [events]

@[expose] noncomputable def badSet (G : Bipartite L R) [DecidableRel G] :
    Finset (PerfectMatching G) := (events G).biUnion (forced G)

theorem outside (reg : Regular G 4) (iv : ConnectedCubicEstimate)
    (m : PerfectMatching G) (h : m ∉ badSet G) :
    small (componentWidths (eraseMatching G m)) = 0 := by
  classical
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite _
  let size (i : C) := Nat.card (Fiber (leftComponent H) i)
  have sorted : (↑(componentWidths H) : Multiset ℕ) = (univ : Finset C).val.map size :=
    Multiset.sort_eq _ _
  have large (a : ℕ) (ha : a ∈ componentWidths H) : ¬a ≤ 4 := by
    intro low
    have lo := (residual_profile reg m iv).2.1 a ha
    have mem : a ∈ (↑(componentWidths H) : Multiset ℕ) := Multiset.mem_coe.mpr ha
    rw [sorted, Multiset.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    have w : (blockOf H i).1.card = size i :=
      (block_size H i).trans Nat.card_eq_fintype_card.symm
    have occ : Occurs G (blockOf H i) :=
      ⟨w.symm ▸ lo, w.symm ▸ low, m, i, rfl⟩
    exact h (mem_biUnion.mpr ⟨_, mem_events.mpr occ, mem_forced.mpr (block_survives m i)⟩)
  simp [small, List.filter_eq_nil_iff, H] at large ⊢
  exact large

@[expose] def charge (G : Bipartite L R) [DecidableRel G] (B : Block L R) : ℕ :=
  if B.1.card = 3 then 9 else if (exits G B).card = 4 then 2 else 18

/-- At most 3n thousandths if only triples occur, at most 7n in general. -/
theorem total_charge (reg : Regular G 4) (S : Finset (Block L R))
    (valid : ∀ B ∈ S, Eligible G B) :
    (∑ B ∈ S, charge G B) ≤ 7 * Fintype.card L ∧
    ((∀ B ∈ S, B.1.card = 3) → (∑ B ∈ S, charge G B) ≤ 3 * Fintype.card L) := by
  obtain ⟨ha, hb⟩ := packing reg S valid
  have split : (∑ B ∈ S, charge G B) ≤
      ∑ B ∈ S, ((if (exits G B).card < 4 then 5 * B.1.card else 0) +
        (if (exits G B).card = 4 then 2 else 0)) := by
    refine sum_le_sum fun B hm ↦ ?_
    have hi := (valid B hm).2.2.1
    have lo := (valid B hm).2.1
    have le : (exits G B).card ≤ B.1.card := card_le_card (filter_subset _ _)
    have ex := eligible_three_exits reg (valid B hm)
    unfold charge
    split_ifs <;> omega
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, sum_const, smul_eq_mul] at split
  refine ⟨by omega, fun all ↦ ?_⟩
  have k : (∑ B ∈ S, charge G B) =
      ∑ B ∈ S, if (exits G B).card < 4 then 3 * B.1.card else 0 := by
    refine sum_congr rfl fun B hm ↦ ?_
    simp [charge, all B hm, eligible_three_exits reg (valid B hm) (all B hm)]
  rw [k, ← sum_filter, ← mul_sum]
  omega

end LatinSquareBound.Recurrence

module

public import LatinSquareBound.PiecesMatching
public import LatinSquareBound.PiecesSmall
public import LatinSquareBound.Exact
public import Mathlib.Data.Fintype.Powerset
public meta import LatinSquareBound.PiecesMatching

/-! At width five the complement of the cubic subgraph is two disjoint matchings.
After a relabelling these are the diagonal and a derangement with cycle type (5)
or (3,2). Restoring any subset of either matching is allowed, subject only to the
degree bounds and the existence of a boundary. The two finite certificates use
`native_decide`. -/
public section
namespace LatinSquareBound.Pieces

open Finset Recurrence

private abbrev V := Fin 5

private def cycle : Bool → V → V
  | false => ![1, 2, 3, 4, 0]
  | true => ![1, 2, 0, 4, 3]

set_option synthInstance.maxSize 1024 in
private theorem conjugate : ∀ p : Equiv.Perm V, (∀ x, p x ≠ x) →
    ∃ (c : Bool) (u : Equiv.Perm V), ∀ x, p (u x) = u (cycle c x) := by
  native_decide

private def restore (c : Bool) (a b : Finset V) : Bipartite V V :=
  fun x y ↦ (x ≠ y ∨ x ∈ a) ∧ (cycle c x ≠ y ∨ x ∈ b)

private instance (c : Bool) (a b : Finset V) : DecidableRel (restore c a b) := by
  unfold restore
  intro x y
  infer_instance

private def rows : List (V ⊕ V) :=
  (List.finRange 5).map Sum.inl ++ (List.finRange 5).map Sum.inr

set_option synthInstance.maxSize 1024 in
private theorem five_table :
    ∀ (c : Bool) (a b : Finset V),
      (∀ x, (leftNeighbors (restore c a b) x).card ≤ 4) →
      (∀ y, (rightNeighbors (restore c a b) y).card ≤ 4) →
      (∃ x, (leftNeighbors (restore c a b) x).card = 3) →
      extensions (rows.map (leftNeighbors (double (restore c a b)))) univ ≤ 1352 := by
  native_decide

private theorem cycle_ne : ∀ (c : Bool) (x : V), cycle c x ≠ x := by decide

variable {L R : Type} [Fintype L] [Fintype R]

private theorem cubic_form (H : Bipartite L R) [DecidableRel H]
    (reg : Regular H 3) (hL : Fintype.card L = 5) (hR : Fintype.card R = 5) :
    ∃ (c : Bool) (e : V ≃ L) (f : V ≃ R),
      ∀ x y : V, H (e x) (f y) ↔ x ≠ y ∧ cycle c x ≠ y := by
  let l := (Fintype.equivFinOfCardEq hL).symm
  let r := (Fintype.equivFinOfCardEq hR).symm
  let D := relabel H l r
  let : DecidableRel D := by unfold D relabel; intro x y; infer_instance
  have iso (x y) : H (l x) (r y) ↔ D x y := Iff.rfl
  let C : Bipartite V V := fun x y ↦ ¬D x y
  let : DecidableRel C := by unfold C; intro x y; infer_instance
  have deg : Regular C 2 := by
    constructor
    · intro x
      have sum : (leftNeighbors D x).card + (leftNeighbors C x).card = 5 :=
        (card_filter_add_card_filter_not (s := univ) (D x)).trans (by simp)
      rw [degree_left l r iso, reg.1] at sum
      omega
    · intro y
      have sum : (rightNeighbors D y).card + (rightNeighbors C y).card = 5 :=
        (card_filter_add_card_filter_not (s := univ) (fun x ↦ D x y)).trans (by simp)
      rw [degree_right l r iso, reg.2] at sum
      omega
  obtain ⟨m⟩ := match_regular deg
  obtain ⟨n⟩ := match_regular (regular_erase deg m)
  have miss (x : V) : m.val x ≠ n.val x := (n.property x).2
  have both (x y : V) : C x y ↔ m.val x = y ∨ n.val x = y := by
    have eq : ({m.val x, n.val x} : Finset V) = leftNeighbors C x := by
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_leftNeighbors.mpr (m.property _)
        · exact mem_leftNeighbors.mpr (n.property _).1
      · simp [deg.1, miss x]
    rw [← mem_leftNeighbors (G := C) (x := x) (y := y), ← eq]
    simp [eq_comm]
  let p := n.val.trans m.val.symm
  have der (x) : p x ≠ x := by
    intro e
    have hh := congrArg m.val e
    simp [p] at hh
    exact miss x hh.symm
  obtain ⟨c, u, hu⟩ := conjugate p der
  refine ⟨c, u.trans l, (u.trans m.val).trans r, fun x y ↦ ?_⟩
  have eq : n.val (u x) = m.val (u (cycle c x)) := by
    simpa [p] using congrArg m.val (hu x)
  have h := both (u x) (m.val (u y))
  rw [eq, m.val.injective.eq_iff, m.val.injective.eq_iff, u.injective.eq_iff,
    u.injective.eq_iff] at h
  change (¬ H (l (u x)) (r (m.val (u y)))) ↔ x = y ∨ cycle c x = y at h
  simpa using not_congr h

omit [Fintype L] [Fintype R] in
theorem matching_congr {X Y : Type} {G : Bipartite L R} {H : Bipartite X Y}
    (l : X ≃ L) (r : Y ≃ R) (he : relabel G l r = H) :
    Nat.card (PerfectMatching G) = Nat.card (PerfectMatching H) := by
  subst H
  apply Nat.card_congr
  refine (Equiv.equivCongr l.symm r.symm).subtypeEquiv fun m ↦ ?_
  constructor
  · intro h x
    simpa [relabel] using h (l x)
  · intro h x
    simpa [relabel] using h (l.symm x)

/-- For a proper width-five piece, arbitrary restorations of the cubic subgraph
give a doubled permanent of at most 1,352. -/
theorem double_five (G : Bipartite L R) [DecidableRel G] (H : Bipartite L R)
    [DecidableRel H] (reg : Regular H 3) (sub : ∀ x y, H x y → G x y)
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (hL : Fintype.card L = 5) (hR : Fintype.card R = 5)
    (proper : ∃ x, (leftNeighbors G x).card = 3) :
    Nat.card (PerfectMatching (double G)) ≤ 1352 := by
  obtain ⟨c, l, r, h⟩ := cubic_form H reg hL hR
  let a := univ.filter fun x ↦ G (l x) (r x)
  let b := univ.filter fun x ↦ G (l x) (r (cycle c x))
  have iso (x y) : G (l x) (r y) ↔ restore c a b x y := by
    by_cases e : x = y
    · subst y
      simp [restore, a, cycle_ne c x]
    by_cases e' : cycle c x = y
    · subst y
      simp [restore, b, e]
    have edge := sub _ _ ((h x y).mpr ⟨e, e'⟩)
    simp [edge, restore, e, e']
  have le (x) : (leftNeighbors (restore c a b) x).card ≤ 4 := by
    rw [degree_left l r iso]
    exact (hl _).2
  have ri (y) : (rightNeighbors (restore c a b) y).card ≤ 4 := by
    rw [degree_right l r iso]
    exact (hr _).2
  have small : ∃ x, (leftNeighbors (restore c a b) x).card = 3 := by
    obtain ⟨z, hz⟩ := proper
    obtain ⟨x, rfl⟩ := l.surjective z
    exact ⟨x, (degree_left l r iso x).trans hz⟩
  rw [matching_congr _ _ (double_relabel l r iso)]
  exact (pm_bound _ rows (by decide) (by decide)).trans (five_table c a b le ri small)

end LatinSquareBound.Pieces

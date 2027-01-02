module

public import LatinSquareBound.Reduction

/-! Four-column neighbourhoods. The table is indexed by subsets of Fin 4 so
that the same product weights apply directly to a set of chosen columns. -/
public section
namespace LatinSquareBound.Recurrence.Star

open Finset

abbrev Mask := Finset (Fin 4)

@[expose] def coeff (m : ℕ) : ℕ :=
  match m with
  | 0 => 1000
  | 1 => 821
  | 2 => 639
  | 3 => 452
  | _ => 0

/-- The row either stays in the minor, or matches one of its unused columns. -/
@[expose] def score : List Mask → Mask → ℕ
  | [], u => if u = univ then 1 else 0
  | r :: p, u =>
    coeff r.card * score p u + ∑ i ∈ r \ u, 1000 * score p (insert i u)

@[expose] def rank (s : Mask) : ℕ := ∑ i ∈ s, 2^i.val

def masks := (List.range 16).map fun j ↦ univ.filter fun i : Fin 4 ↦ j.testBit i.val

private theorem masks_full : ∀ s : Mask, s ∈ masks ∧ rank s ≤ 15 := by native_decide

private def next (t : Fin 4 → ℕ) (s : Mask) (i : Fin 4) := t i - if i ∈ s then 1 else 0

private def patterns : ℕ → ℕ → (Fin 4 → ℕ) → List (List Mask)
  | 0, _, _ => [[]]
  | k+1, a, t =>
    if ∀ i, t i = 0 then [[]] else
    masks.flatMap fun s ↦
      if s.Nonempty ∧ rank s ≤ a ∧ ∀ i ∈ s, 0 < t i then
        (patterns k (rank s) (next t s)).map (s :: ·)
      else []

private def tally (p : List Mask) (i : Fin 4) :=
  (p.map fun s ↦ if i ∈ s then (1 : ℕ) else 0).sum

private theorem patterns_full (p : List Mask) (a k : ℕ)
    (ne : ∀ s ∈ p, s.Nonempty) (cap : ∀ s ∈ p, rank s ≤ a)
    (sorted : p.Pairwise (fun x y ↦ rank y ≤ rank x))
    (fuel : ∑ i, tally p i ≤ k) :
    p ∈ patterns k a (tally p) := by
  induction p generalizing a k with
  | nil =>
    cases k <;> simp [patterns, tally]
  | cons s p ih =>
    obtain ⟨hn, np⟩ := List.forall_mem_cons.mp ne
    obtain ⟨hs, hp⟩ := List.pairwise_cons.mp sorted
    have pos : ∀ i ∈ s, 0 < tally (s :: p) i := by
      intro i hi
      simp [tally, hi]
    obtain ⟨j,hj⟩ := hn
    have nz : ¬ ∀ i, tally (s :: p) i = 0 := fun h ↦ (pos j hj).ne' (h j)
    have add : ∑ i, tally (s :: p) i = s.card + ∑ i, tally p i := by
      simp only [tally, List.map_cons, List.sum_cons, sum_add_distrib]
      simp
    rw [add] at fuel
    have c := Finset.card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
    cases k with
    | zero => omega
    | succ k =>
      rw [patterns, ite_eq_right nz]
      apply List.mem_flatMap.mpr
      refine ⟨s, (masks_full s).1, ?_⟩
      rw [ite_eq_left ⟨⟨j, hj⟩, cap s (List.mem_cons_self ..), pos⟩]
      have nn : next (tally (s :: p)) s = tally p := by
        funext i
        simp [next, tally]
      rw [nn]
      exact List.mem_map.mpr ⟨p, ih (rank s) k np hs hp (by omega), rfl⟩

private theorem table :
    ∀ p ∈ patterns 12 15 (fun _ ↦ 3),
      100 * score (univ :: p) ∅ ≤ 81 * 24 * 1000^(p.length+1) ∨
      ((univ ∈ p → ∀ s ∈ p, s = univ) ∧
        ((∀ s ∈ p, 3 ≤ s.card) ∨
          (∃ i j : Fin 4, i ≠ j ∧ ∀ s ∈ p, i ∈ s ↔ j ∈ s))) := by
  native_decide

theorem certified (p : List Mask) (ne : ∀ s ∈ p, s.Nonempty)
    (sorted : p.Pairwise (fun x y ↦ rank y ≤ rank x))
    (counts : ∀ i : Fin 4, (p.map fun s ↦ if i ∈ s then (1 : ℕ) else 0).sum = 3) :
    100 * score (univ :: p) ∅ ≤ 81 * 24 * 1000^(p.length+1) ∨
      ((univ ∈ p → ∀ s ∈ p, s = univ) ∧
        ((∀ s ∈ p, 3 ≤ s.card) ∨
          (∃ i j : Fin 4, i ≠ j ∧ ∀ s ∈ p, i ∈ s ↔ j ∈ s))) := by
  have eq : tally p = fun _ ↦ 3 := funext counts
  apply table
  rw [← eq]
  exact patterns_full p 15 12 ne (fun s _ ↦ (masks_full s).2) sorted (by simp [eq])

end LatinSquareBound.Recurrence.Star

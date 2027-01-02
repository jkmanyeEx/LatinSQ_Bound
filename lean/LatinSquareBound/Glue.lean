module

public import LatinSquareBound.GlueNorm

/-! The cut inequality for actual ordered factorizations and perfect matchings.
The partition may be indexed by any finite type. Only the crossing edges, all
in the selected matching, contribute variables. -/

public section
namespace LatinSquareBound.Glue

open Finset

variable {L R I : Type} [Fintype L] [Fintype R] [Fintype I]
    [DecidableEq L] [DecidableEq R] [DecidableEq I]
    {G : Bipartite L R} [DecidableRel G]
    (reg : Regular G 4) (m : PerfectMatching G) {l : L → I} {r : R → I}
    (closed : ∀ x y, eraseMatching G m x y → l x = r y)

include m reg closed

omit [DecidableEq L] [DecidableEq R] in
private theorem label_data {A K : Type} [Fintype A] [DecidableEq A]
    (a : A) (mark : A → K → Prop) :
    ∃ (t : ℕ) (e : Fin t → I × I) (f : I → (Fin t → A) → ℝ),
      (∀ j, (e j).1 ≠ (e j).2) ∧ Cut.Local e f ∧ (∀ i x, 0 ≤ f i x) ∧
      (Nat.card (Lab G mark) : ℝ) = (∑ x, ∏ i, f i x) ∧
      ∀ i, Cut.normSq a e i (f i) =
        (Nat.card (Lab (Pieces.double (induced G l r i)) mark) : ℝ) := by
  classical
  let u := (Fintype.equivFin (Cross G l r)).symm
  exact ⟨_, links u, extensions u a mark, fun j ↦ (u j).property,
    extensions_local u a mark, extensions_nonneg u a mark, extensions_sum u a mark,
    fun i ↦ extensions_norm i m reg closed u a mark⟩

/-- Realize the extension tables, with exact equalities on the graph and every double. -/
theorem factor_data :
    ∃ (t : ℕ) (e : Fin t → I × I) (f : I → (Fin t → Fin 4) → ℝ),
      (∀ j, (e j).1 ≠ (e j).2) ∧ Cut.Local e f ∧ (∀ i x, 0 ≤ f i x) ∧
      (factorCount 4 G : ℝ) = (∑ x, ∏ i, f i x) ∧
      ∀ i, Cut.normSq 0 e i (f i) = (factorCount 4 (Pieces.double (induced G l r i)) : ℝ) := by
  simpa only [factor_count] using label_data reg m closed 0 (@Eq (Fin 4))

/-- Squared proper four-edge-colouring count bound for the partition. -/
theorem factor_cut :
    (factorCount 4 G)^2 ≤ ∏ i, factorCount 4 (Pieces.double (induced G l r i)) := by
  obtain ⟨t, e, f, ne, loc, nn, count, norm⟩ := factor_data reg m closed
  have h := Cut.contraction_sq 0 e f ne loc nn
  rw [← count] at h
  simp only [norm] at h
  exact_mod_cast h

omit [DecidableEq L] [DecidableEq R] in
/-- Squared perfect-matching count bound for the same partition. -/
theorem matching_cut :
    (Nat.card (PerfectMatching G))^2 ≤
      ∏ i, Nat.card (PerfectMatching (Pieces.double (induced G l r i))) := by
  obtain ⟨t, e, f, ne, loc, nn, count, norm⟩ := label_data reg m closed false selection
  have h := Cut.contraction_sq false e f ne loc nn
  rw [← count] at h
  simp only [norm, selection_count] at h
  exact_mod_cast h

end LatinSquareBound.Glue

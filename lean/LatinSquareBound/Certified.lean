module

public import LatinSquareBound.RateCuts
public import LatinSquareBound.Unique

/-! Actual maxima. The three parameters of each upper bound correspond to
Brégman's row estimate, Ivanov's cubic bound, and McKay–Wanless Table 4 with uniqueness. -/

public section
namespace LatinSquareBound.Recurrence.Certified

open Finset

/-- Ordered rows extending a fixed prefix. Entries in a column must be new
and pairwise distinct. Taking d = n - k completes the square. -/
abbrev AppendedRows {k n : ℕ} (P : LatinRectangle k n) (d : ℕ) :=
  { rows : Fin d → Equiv.Perm (Fin n) //
    (∀ x, Function.Injective (fun i ↦ rows i x)) ∧
    ∀ i x j, P.val j x ≠ rows i x }

theorem appended_count {k n d : ℕ} (P : LatinRectangle k n) (hd : n-k = d) :
    Nat.card (AppendedRows P d) = factorCount d (residualRectangle P) := by
  have r := residual_regular P
  rw [hd] at r
  have full (a : AppendedRows P d) (x y) :
      residualRectangle P x y ↔ ∃ i, a.val i x = y := by
    have eq : univ.image (fun i ↦ a.val i x) = leftNeighbors (residualRectangle P) x := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        exact mem_leftNeighbors.mpr (a.property.2 i x)
      · rw [r.1, card_image_of_injective _ (a.property.1 x), card_univ, Fintype.card_fin]
    rw [← mem_leftNeighbors (G := residualRectangle P), ← eq]
    simp
  rw [factorCount_card]
  apply Nat.card_congr
  refine ⟨fun a ↦ factorsOfRows a.val a.property.1 (full a), fun f ↦
    ⟨factorRows f, (Glue.rows_spec f).1, fun i x ↦
      ((Glue.rows_spec f).2 x _).mpr ⟨i, rfl⟩⟩, ?_, ?_⟩
  · exact fun a ↦ Subtype.ext (factorRows_ofRows _ _ _)
  · exact fun f ↦ Glue.rows_inj (factorRows_ofRows _ _ _)

abbrev Completion {n : ℕ} (P : LatinRectangle (n-4) n) := AppendedRows P 4

theorem completion_count {n : ℕ} (hn : 4 ≤ n) (P : LatinRectangle (n-4) n) :
    Nat.card (Completion P) = factorCount 4 (residualRectangle P) :=
  appended_count P (by omega)

variable (br : BregmanEstimate) (iv : ConnectedCubicEstimate) (mw : McKayWanless)
include br iv mw

theorem connected_cap : ConnectedCap 4 target (fun n ↦ n ≤ 7) := by
  intro L R _ _ _ _ G _ reg conn
  have hn : 4 ≤ Fintype.card L := by
    rcases conn.nonempty with ⟨x | y⟩
    · simpa only [reg.1, ← regular_balanced (by decide) reg] using card_le_univ (leftNeighbors G x)
    · simpa only [reg.2] using card_le_univ (rightNeighbors G y)
  by_cases low : Fintype.card L < 12
  · exact seeds mw G reg conn hn low
  have strict := Rates.strict iv br (seeds mw) reg conn (by omega)
  exact ⟨strict.le, fun e ↦ (strict.ne e).elim⟩

theorem global_bound {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (reg : Regular G 4) (hn : 4 ≤ Fintype.card L) :
    factorCount 4 G ≤ target (Fintype.card L) ∧
      (factorCount 4 G = target (Fintype.card L) →
        (∀ m ∈ componentWidths G, 4 ≤ m ∧ m ≤ 7) ∧ nonFour (componentWidths G) ≤ 1) :=
  bound_from_components (connected_cap br iv mw) G reg hn

theorem unique {L R X Y : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : Bipartite L R) (H : Bipartite X Y) [DecidableRel G] [DecidableRel H]
    (reg : Regular G 4) (reg' : Regular H 4) (size : Fintype.card L = Fintype.card X)
    (hn : 4 ≤ Fintype.card L) (eq : factorCount 4 G = target (Fintype.card L))
    (eq' : factorCount 4 H = target (Fintype.card X)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph H) :=
  extremal_unique mw (connected_cap br iv mw) G H reg reg' size hn eq eq'

theorem greatest {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {a | Attainable n a} (target n) := by
  refine ⟨target_attained _ hn, ?_⟩
  rintro a ⟨G, _, reg, rfl⟩
  simpa using (global_bound br iv mw G reg (by simpa)).1

theorem exact_maximum {n : ℕ} (hn : 4 ≤ n) : maximum n = target n :=
  (greatest br iv mw hn).csSup_eq

theorem maximum_step {n : ℕ} (hn : 4 ≤ n) : maximum (n+4) = 576 * maximum n := by
  rw [exact_maximum br iv mw (show 4 ≤ n+4 by omega), exact_maximum br iv mw hn, target_step hn]

theorem rectangle_maximum {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {a | ∃ P : LatinRectangle (n-4) n, Nat.card (Completion P) = a} (target n) := by
  simp_rw [completion_count hn, ← rectangle_values hn]
  exact greatest br iv mw hn

end LatinSquareBound.Recurrence.Certified

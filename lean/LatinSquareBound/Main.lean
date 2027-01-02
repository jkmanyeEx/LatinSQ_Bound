module

public import LatinSquareBound.Certified
public import LatinSquareBound.Weighted
public import LatinSquareBound.Literature
public import LatinSquareBound.Total

/-! The two routes to the maximum share the same three literature inputs. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

/-- Ivanov, Theorem 3.1(4), restricted to simple connected bipartite cubic graphs
of width at least four. Lab asks for each of the three colours once at each vertex. -/
@[expose] def Ivanov : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] (G : Bipartite L R) [DecidableRel G],
    Regular G 3 → (asSimpleGraph G).Connected → 4 ≤ Fintype.card L →
    Nat.card (Glue.Lab G (@Eq (Fin 3))) ≤ Finite.cubicBound (Fintype.card L)

/-- The remaining cubic graph is K₃,₃. -/
theorem cubic (iv : Ivanov) : ConnectedCubicEstimate := by
  intro L R _ _ _ _ G _ reg conn
  by_cases h : 4 ≤ Fintype.card L
  · rw [← Glue.factor_count]
    exact iv G reg conn h
  have bal := regular_balanced (by decide : 0 < 3) reg
  have lo : 3 ≤ Fintype.card L := by
    rcases conn.nonempty with ⟨x | y⟩
    · simpa only [reg.1, ← bal] using card_le_univ (leftNeighbors G x)
    · simpa only [reg.2] using card_le_univ (rightNeighbors G y)
  have w : Fintype.card L = 3 := by omega
  let K := completeBipartite (Fin 3) (Fin 3)
  let e := Fintype.equivFinOfCardEq w
  let f := Fintype.equivFinOfCardEq (bal.symm.trans w)
  have eq : relabel K e f = G := by
    funext x y
    have full : leftNeighbors G x = univ := eq_univ_of_card _ (by rw [reg.1, ← bal, w])
    exact propext (iff_of_true trivial (mem_leftNeighbors.mp (full.symm ▸ mem_univ y)))
  have count := Nat.card_congr (relabelFactors 3 K e f)
  rw [eq] at count
  rw [w, factorCount_card, ← count, ← factorCount_card]
  exact complete_three_count.le

namespace Main

private theorem regular_matchings (br : Bregman) {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {H : Bipartite L R} [DecidableRel H] {d : ℕ}
    (reg : Regular H d) :
    (Nat.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((Fintype.card L : ℝ)/d) := by
  have h := rows br H
  simp only [reg.1, prod_const, card_univ] at h
  rw [Nat.card_eq_fintype_card]
  rwa [← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div, inv_mul_eq_div] at h

/-- The estimates for all rows preceding the final four follow from the same
permanent inequality as the star bound. -/
theorem earlier (br : Bregman) {n : ℕ} (H : Bipartite (Fin n) (Fin n))
    [DecidableRel H] (d : ℕ) (_hd : 5 ≤ d) (reg : Regular H d) :
    (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d) := by
  rw [← Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using regular_matchings br reg

variable (br : Bregman) (iv : Ivanov) (mw : McKayWanless)
include br iv mw

/-- All former graph hypotheses of the weighted argument, including the
weight-four case, follow from these inputs. -/
theorem inputs : InitialCases ∧ GraphInputs :=
  ⟨seeds mw, graph_inputs (rows br) (cubic iv) mw⟩

theorem weighted_maximum {n : ℕ} (hn : 4 ≤ n) : maximum n = target n :=
  exact_maximum (four br) (cubic iv) (rows br) (seeds mw)
    (graph_inputs (rows br) (cubic iv) mw) hn

theorem weighted_step {n : ℕ} (hn : 4 ≤ n) : maximum (n+4) = 576 * maximum n :=
  maximum_step (four br) (cubic iv) (rows br) (seeds mw)
    (graph_inputs (rows br) (cubic iv) mw) hn

/-- Absolute exponential bound for large connected graphs. -/
theorem connected_rate : Rates.Bound (449/100) :=
  Rates.final_rate (cubic iv) (rows br) (seeds mw)

/-- A maximum is attained for every width. This proof uses the rate iteration. -/
theorem exact_maximum {n : ℕ} (hn : 4 ≤ n) : maximum n = target n :=
  Certified.exact_maximum (rows br) (cubic iv) mw hn

theorem maximum_step {n : ℕ} (hn : 4 ≤ n) : maximum (n+4) = 576 * maximum n :=
  Certified.maximum_step (rows br) (cubic iv) mw hn

theorem extremal_unique {L R X Y : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : Bipartite L R) (H : Bipartite X Y) [DecidableRel G] [DecidableRel H]
    (reg : Regular G 4) (reg' : Regular H 4) (size : Fintype.card L = Fintype.card X)
    (hn : 4 ≤ Fintype.card L) (eq : factorCount 4 G = maximum (Fintype.card L))
    (eq' : factorCount 4 H = maximum (Fintype.card X)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  rw [exact_maximum br iv mw hn] at eq
  rw [exact_maximum br iv mw (hn.trans size.le)] at eq'
  exact Certified.unique (rows br) (cubic iv) mw G H reg reg' size hn eq eq'

theorem rectangle_maximum {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {a | ∃ P : LatinRectangle (n-4) n, Nat.card (Certified.Completion P) = a}
      (target n) :=
  Certified.rectangle_maximum (rows br) (cubic iv) mw hn

private theorem last_four {n : ℕ} (hn : 4 ≤ n)
    (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (reg : Regular H 4) :
    (factorCount 4 H : ℝ) ≤ target n := by
  exact_mod_cast (Certified.greatest (rows br) (cubic iv) mw hn).2
    (show Attainable n (factorCount 4 H) from ⟨H, inferInstance, reg, rfl⟩)

/-- An arbitrary Latin prefix with at least four rows missing, including the
empty prefix. The count is of actual ordered rows extending the prefix. -/
theorem prefix_bound {k n : ℕ} (P : LatinRectangle k n) (hk : k+4 ≤ n) :
    (Nat.card (Certified.AppendedRows P (n-k)) : ℝ) ≤
      (target n : ℝ) * ∏ d ∈ Icc 5 (n-k), (d.factorial : ℝ)^((n : ℝ)/d) := by
  rw [Certified.appended_count P rfl]
  have hd : 4+(n-k-4) = n-k := by omega
  have h := repeated_row_bound_with (target n : ℝ) (Nat.cast_nonneg _) (n-k-4)
    (residualRectangle P) (hd.symm ▸ residual_regular P)
    (last_four br iv mw (by omega)) (earlier br)
  rwa [hd] at h

/-- The corresponding bound on labeled Latin squares of order n. -/
theorem square_bound {n : ℕ} (hn : 4 ≤ n) :
    (Nat.card (LatinRectangle n n) : ℝ) ≤
      (target n : ℝ) * ∏ d ∈ Icc 5 n, (d.factorial : ℝ)^((n : ℝ)/d) :=
  labeled_square_bound_with _ (Nat.cast_nonneg _) hn (last_four br iv mw hn) (earlier br)

end Main
end LatinSquareBound.Recurrence

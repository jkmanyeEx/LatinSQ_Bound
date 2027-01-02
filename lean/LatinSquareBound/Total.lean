module

public import LatinSquareBound.Rectangles

public section

namespace LatinSquareBound

open Finset

/-- Any nonnegative cap on the last four rows suffices for the induction. -/
theorem repeated_row_bound_with {n : ℕ} (cap : ℝ) (hc : 0 ≤ cap) (j : ℕ) (G : Bipartite (Fin n) (Fin n)) [DecidableRel G]
    (hreg : Regular G (4+j))
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ cap)
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    (factorCount (4+j) G : ℝ) ≤ cap * ∏ d ∈ Icc 5 (4+j), (d.factorial : ℝ)^((n : ℝ)/d) := by
  classical
  induction j generalizing G with
  | zero =>
    simpa only [Nat.add_zero, Icc_eq_empty_of_lt (by decide : 4 < 5), prod_empty, mul_one] using
      lastFour G hreg
  | succ j ih =>
    let f (d : ℕ) : ℝ := (d.factorial : ℝ)^((n : ℝ)/d)
    let rest := cap * ∏ d ∈ Icc 5 (4+j), f d
    have step : Icc 5 (4+(j+1)) = insert (4+j+1) (Icc 5 (4+j)) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    change (factorCount (4+j+1) G : ℝ) ≤ cap * ∏ d ∈ Icc 5 (4+(j+1)), f d
    rw [step, prod_insert (by simp)]
    have prior : (Nat.card (PerfectMatching G) : ℝ) ≤ f (4+j+1) := by
      rw [Nat.card_eq_fintype_card]
      exact earlier G _ (by omega) hreg
    have rest_nonneg : 0 ≤ rest :=
      mul_nonneg hc (prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ (Nat.card (PerfectMatching G) : ℝ) * rest :=
        factorCount_succ_le (4+j) G rest fun m => ih _ (regular_erase hreg m)
      _ ≤ f (4+j+1) * rest := mul_le_mul_of_nonneg_right prior rest_nonneg
      _ = _ := by dsimp only [rest]; ac_rfl

theorem repeated_row_bound {n : ℕ} (j : ℕ) (G : Bipartite (Fin n) (Fin n)) [DecidableRel G]
    (hreg : Regular G (4+j))
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ b^(2*n))
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    (factorCount (4+j) G : ℝ) ≤ b^(2*n) * ∏ d ∈ Icc 5 (4+j), (d.factorial : ℝ)^((n : ℝ)/d) :=
  repeated_row_bound_with _ (pow_nonneg b_pos.le _) j G hreg lastFour earlier

private def completeFactors (n : ℕ) (P : LatinRectangle n n) :
    OrderedFactors n (completeBipartite (Fin n) (Fin n)) :=
  factorsOfRows P.val P.property (fun c s => ⟨fun _ =>
    Finite.surjective_of_injective (P.property c) s, fun _ => trivial⟩)

theorem labeled_square_bound_with {n : ℕ} (cap : ℝ) (hc : 0 ≤ cap) (width : 4 ≤ n)
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ cap)
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    (Nat.card (LatinRectangle n n) : ℝ) ≤
      cap * ∏ d ∈ Icc 5 n, (d.factorial : ℝ)^((n : ℝ)/d) := by
  let G := completeBipartite (Fin n) (Fin n)
  have reg : Regular G n := by constructor <;> intro v <;> simp [G, leftNeighbors, rightNeighbors]
  have rows : 4+(n-4) = n := by omega
  have hCount := repeated_row_bound_with cap hc (n-4) G (rows.symm ▸ reg) lastFour earlier
  rw [rows] at hCount
  have hInv : Function.Injective (completeFactors n) := by
    intro P Q eq
    apply Subtype.ext
    simpa [completeFactors, factorRows_ofRows] using congrArg factorRows eq
  have hCards := Nat.card_le_card_of_injective (completeFactors n) hInv
  rw [← factorCount_card] at hCards
  exact (Nat.cast_le.mpr hCards : (Nat.card (LatinRectangle n n) : ℝ) ≤ _).trans hCount

theorem labeled_square_bound {n : ℕ} (width : 4 ≤ n)
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ b^(2*n))
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    (Nat.card (LatinRectangle n n) : ℝ) ≤
      b^(2*n) * ∏ d ∈ Icc 5 n, (d.factorial : ℝ)^((n : ℝ)/d) :=
  labeled_square_bound_with _ (pow_nonneg b_pos.le _) width lastFour earlier

end LatinSquareBound

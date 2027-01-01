module

public import LatinSquareBound.Components

public section

namespace LatinSquareBound

open Finset

private theorem four_row_width_twelve {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4) (width : Fintype.card L = 12)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) :
    factorCount 4 G ≤ 576^3 ∧ (factorCount 4 G = 576^3 ↔ IsK44Union G) := by
  classical
  have hbase : b^(Fintype.card L) = 13824 := by
    rw [width]
    change b^(4*3) = _
    rw [pow_mul, b_fourth]
    norm_num
  have hM := bregman G hreg
  rw [hbase] at hM
  have count_le : Fintype.card (PerfectMatching G) ≤ 13824 := by exact_mod_cast hM.1
  have qcap (m : PerfectMatching G) : (surviving m).card ≤ 4 := by
    have h := candidate_card_bound hreg
    have h' := card_le_card (surviving_subset m)
    omega
  have tight (m : PerfectMatching G) (small : (surviving m).card < 4) :
      factorCount 3 (eraseMatching G m) ≤ 13824 := (cubic_residual_twelve hreg m cubic width).2 small
  have attain : IsK44Union G → factorCount 4 G = 576^3 := by
    intro h
    have hcount := k44_union_count h
    rw [Nat.mul_comm 2, pow_mul, hbase] at hcount
    have hcount' : factorCount 4 G = (13824 : ℕ)^2 := by exact_mod_cast hcount
    exact hcount'.trans (by decide)
  by_cases ex : ∃ m : PerfectMatching G, (surviving m).card = 4
  · obtain ⟨m, hm⟩ := ex
    have count_lt : Fintype.card (PerfectMatching G) < 13824 := by
      refine lt_of_le_of_ne count_le ?_
      intro h
      have hblocks := hM.2 (by exact_mod_cast h)
      have hzero : (surviving m).card ≤ 0 := by
        simpa only [no_candidates_in_k44_union hblocks, card_empty] using card_le_card (surviving_subset m)
      omega
    let rest := (univ : Finset (PerfectMatching G)).erase m
    have rest_card : rest.card ≤ 13822 := by
      change (univ.erase m).card ≤ _
      rw [card_erase_of_mem (mem_univ m), card_univ]
      omega
    have strict : factorCount 4 G < 576^3 := calc
      _ = (∑ p ∈ rest, factorCount 3 (eraseMatching G p)) + factorCount 3 (eraseMatching G m) := by
        rw [factorCount_succ, sum_erase_add _ _ (mem_univ m)]
      _ ≤ rest.card * 13824 + 20736 := by
        apply Nat.add_le_add _ (cubic_residual_twelve hreg m cubic width).1
        calc
          _ ≤ ∑ _ ∈ rest, 13824 := sum_le_sum fun p hp => tight p (by
            by_contra! h
            have eq := surviving_four_unique hreg width hm (le_antisymm (qcap p) h)
            exact (mem_erase.mp hp).1 eq.symm)
          _ = _ := by simp
      _ ≤ 13822 * 13824 + 20736 := Nat.add_le_add_right (Nat.mul_le_mul_right _ rest_card) _
      _ < _ := by decide
    exact ⟨strict.le, ⟨fun h => (strict.ne h).elim, attain⟩⟩
  · have hbound : factorCount 4 G ≤ Fintype.card (PerfectMatching G) * 13824 := by
      rw [factorCount_succ]
      calc
        _ ≤ ∑ _ : PerfectMatching G, 13824 := sum_le_sum fun p _ => tight p (by
          by_contra! h
          exact ex ⟨p, le_antisymm (qcap p) h⟩)
        _ = _ := by simp
    refine ⟨hbound.trans ((Nat.mul_le_mul_right _ count_le).trans (by decide)), ⟨?_, attain⟩⟩
    intro eq
    rw [eq] at hbound
    have hm : Fintype.card (PerfectMatching G) = 13824 := by norm_num at hbound; omega
    exact hM.2 (by exact_mod_cast hm)

/-- The direct order-twelve proof needs only the two published matching/coloring estimates.
It uses the uniqueness of a matching leaving four `K₃,₃` components. -/
theorem four_row_twelve (G : Bipartite (Fin 12) (Fin 12)) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) :
    factorCount 4 G ≤ 576^3 ∧ (factorCount 4 G = 576^3 ↔ IsK44Union G) :=
  four_row_width_twelve G hreg (Fintype.card_fin 12) bregman cubic

end LatinSquareBound

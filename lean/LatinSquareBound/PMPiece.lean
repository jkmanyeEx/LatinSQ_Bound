module

public import LatinSquareBound.PiecesPM
public import LatinSquareBound.Occurs
public import LatinSquareBound.Glue
public import LatinSquareBound.Star

/-! Bounding the permanent of the full graph using a single small piece.
The selected double has an explicit finite bound. At least one remaining
double is present, so the connected permanent estimate saves a factor 0.81. -/
public section
namespace LatinSquareBound.Recurrence

open Finset

private theorem pm_scalar {w : ℕ} {v : ℝ} (low : 3 ≤ w) (high : w ≤ 4)
    (h : v ≤ if w = 3 then 82 else 304) :
    1000^2 * v * (810/1000) ≤ (if w = 3 then (760:ℝ) else 690)^2 * b^(2*w) := by
  rcases (show w = 3 ∨ w = 4 by omega) with rfl | rfl
  · norm_num at h ⊢
    linarith [b_pow_six.1]
  · norm_num at h ⊢
    rw [show 8 = 4*2 by decide, pow_mul, b_fourth]
    linarith

private theorem pm_product {I : Type} [Fintype I] [Nontrivial I]
    (w : I → ℕ) (v : I → ℝ) (i : I) (u : ℝ) (nn : ∀ j, 0 ≤ v j)
    (cut : u^2 ≤ ∏ j, v j) (star : ∀ j, v j ≤ (810/1000) * b^(2*w j))
    (low : 3 ≤ w i) (high : w i ≤ 4)
    (localBound : v i ≤ if w i = 3 then 82 else 304) :
    1000 * u ≤ (if w i = 3 then (760:ℝ) else 690) * b^(∑ j, w j) := by
  classical
  have hb := b_pos
  let rest := univ.erase i
  have pos : 1 ≤ rest.card := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact card_pos.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
  have other : (∏ j ∈ rest, v j) ≤ (810/1000) * b^(2 * ∑ j ∈ rest, w j) := by
    have bound := prod_le_prod₀ (s := rest) (fun j _ ↦ nn j) (fun j _ ↦ star j)
    rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← mul_sum] at bound
    refine bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 810/1000) (by norm_num) pos
  have c := pm_scalar low high localBound
  rw [← mul_prod_erase _ v (mem_univ i)] at cut
  apply le_of_sq_le_sq _ (by split <;> positivity)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (∑ j, w j), ← add_sum_erase _ w (mem_univ i),
    mul_add, pow_add]
  calc
    _ ≤ (1000:ℝ)^2 * (v i * (810/1000 * b^(2 * ∑ j ∈ rest, w j))) :=
      mul_le_mul_of_nonneg_left (cut.trans (mul_le_mul_of_nonneg_left other (nn i))) (by norm_num)
    _ = 1000^2 * v i * (810/1000) * b^(2 * ∑ j ∈ rest, w j) := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c (by positivity)

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

theorem pm_piece (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (br : BregmanEstimate) {B : Block L R}
    (occ : Occurs G B) (k : 2 ≤ (exits G B).card) :
    1000 * (Fintype.card (PerfectMatching G) : ℝ) ≤
      (if B.1.card = 3 then 760 else 690) * b^Fintype.card L := by
  classical
  obtain ⟨lo, hi, m, i, rfl⟩ := occ
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let l := leftComponent H
  let r := rightComponent H
  let _ : Fintype C := Fintype.ofFinite _
  let _ : Nontrivial C := other_component m i (by omega)
  let w (j : C) := Fintype.card (Fiber l j)
  let A (j : C) := Glue.induced G l r j
  let D (j : C) := Pieces.double (A j)
  let v (j : C) := (Nat.card (PerfectMatching (D j)) : ℝ)
  have closed : ∀ a b, H a b → l a = r b := in_same_component
  have pr (j : C) : Regular (Glue.induced H l r j) 3 := by
    let _ : DecidableRel (inFiber H l r j) :=
      inferInstanceAs (DecidableRel (Glue.induced H l r j))
    exact regular_fiber closed (regular_erase reg m) j
  have bal (j : C) : w j = Fintype.card (Fiber r j) :=
    regular_balanced (by decide : 0 < 3) (pr j)
  have ldeg (j : C) (a) : 3 ≤ (leftNeighbors (A j) a).card ∧
      (leftNeighbors (A j) a).card ≤ 4 := by
    have h := (Glue.induced_degrees G l r j reg m closed).1 a
    exact ⟨h.1, h.2.1⟩
  have rdeg (j : C) (a) : 3 ≤ (rightNeighbors (A j) a).card ∧
      (rightNeighbors (A j) a).card ≤ 4 := by
    have h := (Glue.induced_degrees G l r j reg m closed).2 a
    exact ⟨h.1, h.2.1⟩
  have star (j : C) : v j ≤ 810/1000 * b^(2*w j) := by
    have exit := part_exit reg conn m j
    have dc : (asSimpleGraph (D j)).Connected :=
      reflected_connected (component_connected H j) (fun _ _ he ↦ he.1) exit
    have low : 3 ≤ w j := by
      obtain ⟨x, hx⟩ := exit
      rw [bal]
      exact hx.symm.le.trans (card_le_univ _)
    have dr := Pieces.double_regular (A j) (ldeg j) (rdeg j)
    have size : Fintype.card (Fiber l j ⊕ Fiber r j) = 2*w j := (Pieces.double_size (bal j)).1
    unfold v
    rw [Nat.card_eq_fintype_card, ← size]
    exact star_bound dr dc ((show 6 ≤ 2*w j by omega).trans size.ge) br
  have size : (blockOf H i).1.card = w i := block_size H i
  rw [size] at lo hi ⊢
  have entry : v i ≤ if w i = 3 then 82 else 304 := by
    unfold v
    split
    · rename_i h
      exact_mod_cast Pieces.pm_three (A i) (ldeg i) (rdeg i) h ((bal i).symm.trans h)
    · have h : w i = 4 := by omega
      rw [exits_card reg m i] at k
      exact_mod_cast Pieces.pm_four (A i) (ldeg i) (rdeg i) h ((bal i).symm.trans h) k
  have total : (∑ j, w j) = Fintype.card L := by
    unfold w
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv l)
  have cut : (Nat.card (PerfectMatching G) : ℝ)^2 ≤ ∏ j, v j := by
    unfold v
    exact_mod_cast Glue.matching_cut reg m closed
  rw [← Nat.card_eq_fintype_card, ← total]
  exact pm_product w v i _ (fun _ ↦ Nat.cast_nonneg _) cut star lo hi entry

end LatinSquareBound.Recurrence

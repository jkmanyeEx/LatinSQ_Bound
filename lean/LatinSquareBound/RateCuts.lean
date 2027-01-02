module

public import LatinSquareBound.RateGraph
public import LatinSquareBound.PiecesSmall
public import LatinSquareBound.PiecesFive
public import LatinSquareBound.Glue

/-! Applying the numeric iteration to the actual connected components. -/

public section
namespace LatinSquareBound.Recurrence.Rates
open Finset

variable {x : ℚ} {t : Bool} {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : Bipartite L R} [DecidableRel G]

private theorem per_piece (hx : Bound x) (ht : t = true → AtTwelve)
    (initial : InitialCases) (H : Bipartite L R) [DecidableRel H] (reg : Regular H 3)
    (conn : (asSimpleGraph H).Connected) (sub : ∀ a b, H a b → G a b)
    (hl : ∀ a, 3 ≤ (leftNeighbors G a).card ∧ (leftNeighbors G a).card ≤ 4)
    (hr : ∀ b, 3 ≤ (rightNeighbors G b).card ∧ (rightNeighbors G b).card ≤ 4)
    (exit : ∃ a, (leftNeighbors G a).card = 3) :
    (factorCount 4 (Pieces.double G) : ℚ) ≤ cap x t (Fintype.card L) ∧
      (Fintype.card L = 5 → Nat.card (PerfectMatching (Pieces.double G)) ≤ 1352) := by
  have bal := regular_balanced (by decide : 0 < 3) reg
  have dc := reflected_connected conn sub exit
  have dr := Pieces.double_regular G hl hr
  have size := (Pieces.double_size bal).1
  refine ⟨?_, fun h ↦ Pieces.double_five G H reg sub hl hr h (bal.symm.trans h) exit⟩
  obtain ⟨a, ha⟩ := exit
  have lo := card_le_univ (leftNeighbors G a)
  by_cases h : Fintype.card L = 3
  · have small := Pieces.double_three G hl hr h (bal.symm.trans h)
    simp only [cap, h, ↓reduceIte]
    exact_mod_cast (show factorCount 4 (Pieces.double G) ≤ 4608 by omega)
  by_cases f : Fintype.card L = 4
  · have missing : ∃ a b, ¬G a b := by
      by_contra! full
      have eq : leftNeighbors G a = univ := by ext b; simp [full]
      rw [eq, card_univ] at ha
      omega
    have small := Pieces.double_four G hl hr f (bal.symm.trans f) missing
    simp [cap, f]
    exact_mod_cast (show factorCount 4 (Pieces.double G) ≤ 82944 by omega)
  by_cases e : Fintype.card L = 5
  · have small := (initial (Pieces.double G) dr dc (by omega) (by omega)).1
    rw [size, e] at small
    simp [cap, e]
    exact_mod_cast (show factorCount 4 (Pieces.double G) ≤ 3096576 from small)
  unfold cap
  rw [ite_eq_right h, ite_eq_right f, ite_eq_right e]
  split
  · rename_i z
    exact ht z.2 (Pieces.double G) dr dc (by omega)
  · rw [← size]
    exact hx (Pieces.double G) dr dc (by omega)

theorem cut_for (hx : Bound x) (ht : t = true → AtTwelve)
    (iv : ConnectedCubicEstimate) (initial : InitialCases)
    (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 12 ≤ Fintype.card L) (m : PerfectMatching G) :
    CutBounds x t (factorCount 4 G) (Nat.card (PerfectMatching G))
      (componentWidths (eraseMatching G m)) := by
  classical
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let l := leftComponent H
  let r := rightComponent H
  let _ : Fintype C := Fintype.ofFinite _
  rcases subsingleton_or_nontrivial C with h | h
  · exact single hx t reg conn n m (residual_profile reg m iv).1
  let w (i : C) := Nat.card (Fiber l i)
  let D (i : C) := Pieces.double (Glue.induced G l r i)
  have closed : ∀ a b, H a b → l a = r b := in_same_component
  have each (i : C) :
      (factorCount 4 (D i) : ℚ) ≤ cap x t (w i) ∧
      (w i = 5 → Nat.card (PerfectMatching (D i)) ≤ 1352) := by
    have hw : w i = Fintype.card (Fiber l i) := Nat.card_eq_fintype_card
    rw [hw]
    let _ : DecidableRel (inFiber H l r i) :=
      inferInstanceAs (DecidableRel (Glue.induced H l r i))
    have regH : Regular (Glue.induced H l r i) 3 :=
      regular_fiber closed (regular_erase reg m) i
    have hh := Glue.induced_degrees G l r i reg m closed
    exact per_piece hx ht initial (Glue.induced H l r i) regH (component_connected H i)
      (fun _ _ he ↦ he.1) (fun a ↦ ⟨(hh.1 a).1, (hh.1 a).2.1⟩)
      (fun b ↦ ⟨(hh.2 b).1, (hh.2 b).2.1⟩) (part_exit reg conn m i)
  have sorted : (↑(componentWidths H) : Multiset ℕ) = (univ : Finset C).val.map w :=
    Multiset.sort_eq _ _
  constructor
  · have eq : ((componentWidths H).map (cap x t)).prod = ∏ i : C, cap x t (w i) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, sorted, Multiset.map_map]
      rfl
    rw [eq]
    have bound : (factorCount 4 G : ℚ)^2 ≤ ∏ i : C, (factorCount 4 (D i) : ℚ) := by
      exact_mod_cast Glue.factor_cut reg m closed
    exact bound.trans (Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ (each i).1))
  · intro five
    have sz (i : C) : w i = 5 := by
      have mem : w i ∈ (↑(componentWidths H) : Multiset ℕ) := by
        rw [sorted]
        exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
      rw [show componentWidths H = [5,5,5] from five] at mem
      simpa using mem
    have len : Fintype.card C = 3 := by
      have eq := congrArg Multiset.card sorted
      rw [show componentWidths H = [5,5,5] from five] at eq
      simpa using eq.symm
    refine (Glue.matching_cut reg m closed).trans ?_
    have prod : (∏ i : C, Nat.card (PerfectMatching (D i))) ≤ ∏ _i : C, (1352:ℕ) :=
      Finset.prod_le_prod (fun i _ ↦ (each i).2 (sz i))
    simpa [prod_const, len] using prod

theorem connection (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (initial : InitialCases) (hx : Bound x) (ht : t = true → AtTwelve)
    (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 12 ≤ Fintype.card L) (pos : 0 < factorCount 4 G) :
    ∃ p, Witness (Fintype.card L) (factorCount 4 G) x t p :=
  choose reg conn n iv br pos (cut_for hx ht iv initial reg conn n)

theorem at_twelve (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (initial : InitialCases) (first : Bound (458/100)) : AtTwelve := by
  intro L R _ _ _ _ G _ reg conn n
  by_cases z : factorCount 4 G = 0
  · simp [z]
  obtain ⟨p, w⟩ := connection (t := false) iv br initial first (by simp)
    reg conn (by omega) (Nat.pos_of_ne_zero z)
  rw [n] at w
  exact twelve w

theorem final_rate (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (initial : InitialCases) : Bound (449/100) := by
  refine iterate Bound (start iv br) ?_
  intro t x y step previous hx L R _ _ _ _ G _ reg conn n
  by_cases z : factorCount 4 G = 0
  · rw [z, Nat.cast_zero]
    exact pow_nonneg (by linarith [step.hy]) _
  obtain ⟨p, w⟩ := connection iv br initial hx
    (fun h ↦ at_twelve iv br initial (previous h)) reg conn n (Nat.pos_of_ne_zero z)
  exact improve step w

theorem strict (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (initial : InitialCases) (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 12 ≤ Fintype.card L) : factorCount 4 G < target (Fintype.card L) := by
  have hx : Bound (449/100) := final_rate iv br initial
  by_cases h : Fintype.card L = 15
  · by_cases z : factorCount 4 G = 0
    · rw [z]; exact target_pos _
    obtain ⟨p, w⟩ := connection (t := false) iv br initial hx (by simp)
      reg conn n (Nat.pos_of_ne_zero z)
    rw [h] at w ⊢
    exact fifteen w
  exact_mod_cast (hx G reg conn n).trans_lt (beats n h)

end LatinSquareBound.Recurrence.Rates

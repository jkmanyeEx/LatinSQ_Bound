module

public import LatinSquareBound.LocalMatching
public import LatinSquareBound.Star

/-! The only permanent inequality required from the literature concerns
square matrices with positive row sums. At degree four we can derive the
equality case from the stricter estimate for connected graphs. -/
public section
namespace LatinSquareBound.Recurrence

open Finset

/-- Brégman's permanent inequality for square 0-1 matrices with positive row sums. -/
@[expose] def Bregman : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (H : Bipartite L R) [DecidableRel H], Fintype.card L = Fintype.card R →
    (∀ x, 0 < (leftNeighbors H x).card) →
    (Fintype.card (PerfectMatching H) : ℝ) ≤
      ∏ x, (((leftNeighbors H x).card.factorial : ℝ) ^
        (1 / (leftNeighbors H x).card : ℝ))

/-- A perfect matching itself witnesses squareness and positivity. In
its absence the left side vanishes and all factors are nonnegative. -/
theorem rows (br : Bregman) : BregmanEstimate := by
  intro L R _ _ _ _ H _
  by_cases ex : Nonempty (PerfectMatching H)
  · obtain ⟨m⟩ := ex
    exact br H (Fintype.card_congr m.val)
      (fun x ↦ card_pos.mpr ⟨m.val x,mem_leftNeighbors.mpr (m.property x)⟩)
  · have : IsEmpty (PerfectMatching H) := not_nonempty_iff.mp ex
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

namespace Bregman

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

theorem uniform (br : Bregman) (reg : Regular G 4) :
    (Fintype.card (PerfectMatching G) : ℝ) ≤ b^(Fintype.card L) := by
  simpa [reg.1, Nat.factorial, b] using rows br G

private theorem at_five (v : ℕ) : (v : ℝ) ≠ b^5 := by
  intro he
  have h : (v : ℝ)^4 = 24^5 := by
    rw [he, ← pow_mul, show 5*4 = 4*5 by decide, pow_mul, b_fourth]
  have h' : v^4 = 24^5 := by exact_mod_cast h
  rcases le_or_gt v 53 with lo|hi
  · exact (show (53:ℕ)^4 < 24^5 by decide).not_ge (h' ▸ Nat.pow_le_pow_left lo 4)
  · exact (show (24:ℕ)^5 < 54^4 by decide).not_ge
      ((Nat.pow_le_pow_left (show 54 ≤ v by omega) 4).trans_eq h')

theorem connected (br : Bregman) (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (sat : (Fintype.card (PerfectMatching G) : ℝ) = b^(Fintype.card L)) :
    Fintype.card L = 4 := by
  have lo : 4 ≤ Fintype.card L := by
    rcases conn.nonempty with ⟨x|y⟩
    · rw [regular_balanced (by decide : 0 < 4) reg]
      exact (reg.1 x).symm.le.trans (card_le_univ _)
    · exact (reg.2 y).symm.le.trans (card_le_univ _)
  by_cases five : Fintype.card L = 5
  · rw [five] at sat
    exact (at_five _ sat).elim
  by_contra ne
  have h := star_bound reg conn (by omega) (rows br)
  rw [sat] at h
  exact (mul_lt_of_lt_one_left (pow_pos b_pos (Fintype.card L))
    (show (810:ℝ)/1000 < 1 by norm_num)).not_ge h

omit [DecidableEq L] [DecidableEq R] [DecidableRel G] in
/-- Restrict a matching to its connected components. -/
private theorem factors [Fintype (asSimpleGraph G).ConnectedComponent] :
    Nat.card (PerfectMatching G) ≤
      ∏ i : (asSimpleGraph G).ConnectedComponent,
        Nat.card (PerfectMatching (inFiber G (leftComponent G) (rightComponent G) i)) := by
  classical
  let C := (asSimpleGraph G).ConnectedComponent
  let l := leftComponent G
  let r := rightComponent G
  let split (m : PerfectMatching G) (i : C) : PerfectMatching (inFiber G l r i) :=
    ⟨m.val.subtypeEquiv (fun x ↦ by
        rw [show l x = r (m.val x) from in_same_component x _ (m.property x)]),
      fun x ↦ m.property x.val⟩
  have inj : Function.Injective split := by
    intro m n eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrArg (fun k : PerfectMatching (inFiber G l r (l x)) ↦
      (k.val ⟨x,rfl⟩).val) (congrFun eq (l x))
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective _ inj

/-- Equal size four on all fibres supplies the required two coordinates. -/
private theorem chart {X C : Type} [Fintype C] (l : X → C) [∀ i, Fintype (Fiber l i)]
    (size : ∀ i, Fintype.card (Fiber l i) = 4) :
    ∃ e : X ≃ Fin (Fintype.card C) × Fin 4,
      ∀ x, (e x).1 = Fintype.equivFin C (l x) := by
  let f (i : C) := Fintype.equivFinOfCardEq (size i)
  let e := (Equiv.sigmaFiberEquiv l).symm.trans ((Equiv.sigmaCongrRight f).trans
    ((Equiv.sigmaEquivProd C (Fin 4)).trans
      (Equiv.prodCongr (Fintype.equivFin C) (Equiv.refl (Fin 4)))))
  exact ⟨e, fun _ ↦ rfl⟩

private theorem component (br : Bregman) (reg : Regular G 4)
    (conn : (asSimpleGraph G).Connected) :
    (Nat.card (PerfectMatching G) : ℝ) ≤ b^(Fintype.card L) ∧
      ((Nat.card (PerfectMatching G) : ℝ) = b^(Fintype.card L) → Fintype.card L = 4) := by
  rw [Nat.card_eq_fintype_card]
  exact ⟨uniform br reg, connected br reg conn⟩

theorem equality (br : Bregman) (reg : Regular G 4)
    (sat : (Fintype.card (PerfectMatching G) : ℝ) = b^(Fintype.card L)) :
    IsK44Union G := by
  classical
  let C := (asSimpleGraph G).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite _
  let l := leftComponent G
  let r := rightComponent G
  let H := inFiber G l r
  let v (i : C) : ℝ := Nat.card (PerfectMatching (H i))
  let w (i : C) := Fintype.card (Fiber l i)
  let u (i : C) : ℝ := b^(w i)
  have regular (i : C) : Regular (H i) 4 := regular_fiber in_same_component reg i
  have sum : ∑ i : C, w i = Fintype.card L := by
    unfold w
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv l)]
  have each (i : C) : v i ≤ u i ∧ (v i = u i → w i = 4) :=
    component br (regular i) (component_connected G i)
  have le (i : C) : v i ≤ u i := (each i).1
  have hp (i : C) : 0 < u i := pow_pos b_pos _
  have nn (i : C) : 0 ≤ v i := Nat.cast_nonneg _
  have bound : (∏ i : C, u i) ≤ ∏ i : C, v i := by
    have h : (Nat.card (PerfectMatching G) : ℝ) ≤
        (∏ i : C, Nat.card (PerfectMatching (H i)) : ℕ) := by
      exact_mod_cast factors (G := G)
    rw [Nat.card_eq_fintype_card, sat, Nat.cast_prod] at h
    unfold u
    rwa [prod_pow_eq_pow_sum, sum]
  have widths (i : C) : Fintype.card (Fiber l i) = 4 := by
    apply (each i).2
    refine (le i).eq_or_lt.resolve_right fun lt ↦ ?_
    have rest : (∏ j ∈ univ.erase i, v j) ≤ ∏ j ∈ univ.erase i, u j :=
      prod_le_prod₀ (fun j _ ↦ nn j) (fun j _ ↦ le j)
    have pos : 0 < ∏ j ∈ univ.erase i, u j := prod_pos fun j _ ↦ hp j
    rw [← mul_prod_erase _ u (mem_univ i), ← mul_prod_erase _ v (mem_univ i)] at bound
    exact bound.not_gt ((mul_le_mul_of_nonneg_left rest (nn i)).trans_lt
      (mul_lt_mul_of_pos_right lt pos))
  have rights (i : C) : Fintype.card (Fiber r i) = 4 :=
    (regular_balanced (by decide : 0 < 4) (regular i)).symm.trans (widths i)
  obtain ⟨e,he⟩ := chart l widths
  obtain ⟨f,hf⟩ := chart r rights
  refine ⟨Fintype.card C,e,f,fun x y ↦ ?_⟩
  rw [he, hf, (Fintype.equivFin C).injective.eq_iff]
  refine ⟨in_same_component x y, fun same ↦ ?_⟩
  let a : Fiber l (l x) := ⟨x,rfl⟩
  let z : Fiber r (l x) := ⟨y,same.symm⟩
  have all : leftNeighbors (H (l x)) a = univ :=
    eq_univ_of_card _ (((regular _).1 a).trans (rights _).symm)
  exact (mem_leftNeighbors (G := H (l x)) (x := a) (y := z)).mp (by rw [all]; exact mem_univ _)

end Bregman

/-- Degree-four Brégman with its equality characterization, derived using
only the row bound from the literature. -/
theorem four (br : Bregman) : BregmanFourEstimate := by
  intro L R _ _ _ _ G _ reg
  exact ⟨Bregman.uniform br reg, Bregman.equality br reg⟩

end LatinSquareBound.Recurrence

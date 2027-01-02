module

public import LatinSquareBound.Glue
public import LatinSquareBound.PiecesSmall
public import LatinSquareBound.Crossing
public import LatinSquareBound.Bootstrap
public import LatinSquareBound.Exact

/-! Realization of the bootstrap and sharp cut data without assuming a bound on
the large doubles. They are connected regular graphs on twice the piece width. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

private def Cell (w : ℕ) (v : ℝ) : Prop :=
  if w ≤ 4 then 3 * v ≤ 24^w
  else ∃ (H : Bipartite (Fin (2*w)) (Fin (2*w))) (_ : DecidableRel H),
    Regular H 4 ∧ (asSimpleGraph H).Connected ∧ v = (factorCount 4 H : ℝ)

private def Realized (n v s : ℕ) : Prop :=
  ∃ (t k : ℕ) (e : Fin t → Fin k × Fin k) (f : Fin k → (Fin t → Fin 4) → ℝ)
    (w : Fin k → ℕ),
    (∀ j, (e j).1 ≠ (e j).2) ∧ Cut.Local e f ∧ (∀ i x, 0 ≤ f i x) ∧
    (v : ℝ) = (∑ x, ∏ i, f i x) ∧ (∑ i, w i) = n ∧
    (univ.filter (fun i ↦ w i ≤ 4)).card = s ∧
    (∀ i, 3 ≤ w i) ∧ ∀ i, Cell (w i) (Cut.normSq 0 e i (f i))

private theorem enumerate {I : Type} [Fintype I] [DecidableEq I] {n v s t : ℕ}
    (e : Fin t → I × I) (f : I → (Fin t → Fin 4) → ℝ) (w : I → ℕ)
    (hne : ∀ j, (e j).1 ≠ (e j).2) (loc : Cut.Local e f) (nn : ∀ i x, 0 ≤ f i x)
    (eq : (v : ℝ) = (∑ x, ∏ i, f i x)) (total : (∑ i, w i) = n)
    (num : (univ.filter (fun i ↦ w i ≤ 4)).card = s) (lo : ∀ i, 3 ≤ w i)
    (cells : ∀ i, Cell (w i) (Cut.normSq 0 e i (f i))) : Realized n v s := by
  let q := Fintype.equivFin I
  let e' (j) := (q (e j).1, q (e j).2)
  let f' (i) := f (q.symm i)
  have inc (i j) : Cut.incident (e j) (q.symm i) ↔ Cut.incident (e' j) i := by
    simp only [Cut.incident, e', Equiv.symm_apply_eq]
  refine ⟨t, _, e', f', w ∘ q.symm, fun j h ↦ hne j (q.injective h),
    fun i x y h ↦ loc _ x y (fun j hj ↦ h j ((inc i j).mp hj)),
    fun i ↦ nn (q.symm i), ?_, ?_, ?_, fun i ↦ lo (q.symm i), ?_⟩
  · rw [eq]
    refine sum_congr rfl fun x _ ↦ Fintype.prod_equiv q _ _ ?_
    intro i
    simp [f']
  · exact (Fintype.sum_equiv q.symm _ _ (fun _ ↦ rfl)).trans total
  · rw [← num, card_filter, card_filter]
    exact Fintype.sum_equiv q.symm _ _ (fun _ ↦ rfl)
  · intro i
    have h := cells (q.symm i)
    simp only [Cut.normSq, inc] at h
    exact h

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

private theorem double_cell
    (hl : ∀ x, 3 ≤ (leftNeighbors G x).card ∧ (leftNeighbors G x).card ≤ 4)
    (hr : ∀ y, 3 ≤ (rightNeighbors G y).card ∧ (rightNeighbors G y).card ≤ 4)
    (bal : Fintype.card L = Fintype.card R) (h3 : 3 ≤ Fintype.card L)
    (exit : ∃ x, (leftNeighbors G x).card = 3)
    (conn : (asSimpleGraph (Pieces.double G)).Connected) :
    Cell (Fintype.card L) (factorCount 4 (Pieces.double G)) := by
  classical
  unfold Cell
  split
  · rename_i h4
    have proper : Fintype.card L = 4 → ∃ x y, ¬ G x y := by
      intro h
      obtain ⟨x, hx⟩ := exit
      by_contra! all
      have e : leftNeighbors G x = univ := by ext y; simp [all]
      rw [e, card_univ, ← bal, h] at hx
      contradiction
    exact_mod_cast Pieces.double_small G hl hr bal h3 h4 proper
  · let D := Pieces.double G
    let u := (Fintype.equivFinOfCardEq (Pieces.double_size bal).1).symm
    let v := (Fintype.equivFinOfCardEq (Pieces.double_size bal).2).symm
    let H := relabel D u v
    let _ : DecidableRel H := fun _ _ ↦ Classical.propDecidable _
    have iso (x y) : D (u x) (v y) ↔ H x y := Iff.rfl
    have reg := Pieces.double_regular G hl hr
    let e : asSimpleGraph H ≃g asSimpleGraph D :=
      ⟨Equiv.sumCongr u v, by rintro (x | x) (y | y) <;> rfl⟩
    refine ⟨H, _, ⟨fun x ↦ (Pieces.degree_left u v iso x).trans (reg.1 _),
      fun y ↦ (Pieces.degree_right u v iso y).trans (reg.2 _)⟩, e.connected_iff.mpr conn, ?_⟩
    rw [factorCount_card, factorCount_card, Nat.card_congr (relabelFactors 4 D u v)]

private theorem realize (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 4 < Fintype.card L) (m : PerfectMatching G)
    (s : 0 < small (componentWidths (eraseMatching G m))) :
    Realized (Fintype.card L) (factorCount 4 G) (small (componentWidths (eraseMatching G m))) := by
  classical
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let l := leftComponent H
  let r := rightComponent H
  let _ : Fintype C := Fintype.ofFinite _
  let size (i : C) := Nat.card (Fiber l i)
  have sorted : (↑(componentWidths H) : Multiset ℕ) = (univ : Finset C).val.map size :=
    Multiset.sort_eq _ _
  have total : (∑ i, size i) = Fintype.card L := by
    simp only [size, Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv l)
  have num : (univ.filter (fun i ↦ size i ≤ 4)).card = small (componentWidths H) := by
    have h := congrArg (fun a : Multiset ℕ ↦ (a.filter (· ≤ 4)).card) sorted
    simp only [Multiset.filter_coe, Multiset.coe_card, Multiset.filter_map, Multiset.card_map] at h
    exact h.symm
  have ne : Nontrivial C := by
    rcases subsingleton_or_nontrivial C with hs | hn
    · have pos : 0 < (univ.filter (fun i ↦ size i ≤ 4)).card := num.symm ▸ s
      obtain ⟨i, hi⟩ := card_pos.mp pos
      have one : (univ : Finset C) = {i} := by ext j; simp [Subsingleton.elim j i]
      rw [one, sum_singleton] at total
      exact False.elim (n.not_ge (total ▸ (mem_filter.mp hi).2))
    · exact hn
  have closed : ∀ x y, H x y → l x = r y := in_same_component
  obtain ⟨t, e, f, diff, loc, nn, eq, norm⟩ := Glue.factor_data reg m closed
  have data (i : C) : 3 ≤ size i ∧ Cell (size i) (Cut.normSq 0 e i (f i)) := by
    let P := Glue.induced G l r i
    let _ : DecidableRel (inFiber H l r i) :=
      inferInstanceAs (DecidableRel (Glue.induced H l r i))
    have hreg : Regular (Glue.induced H l r i) 3 :=
      regular_fiber closed (regular_erase reg m) i
    have bal := regular_balanced (by decide : 0 < 3) hreg
    have exit : ∃ x, (leftNeighbors P x).card = 3 := part_exit reg conn m i
    have lo : 3 ≤ Fintype.card (Fiber l i) := by
      obtain ⟨x, hx⟩ := exit
      simpa only [hx, ← bal] using card_le_univ (leftNeighbors P x)
    have dc : (asSimpleGraph (Pieces.double P)).Connected :=
      reflected_connected (component_connected H i) (fun _ _ he ↦ he.1) exit
    obtain ⟨hl, hr⟩ := Glue.induced_degrees G l r i reg m closed
    rw [show size i = Fintype.card (Fiber l i) from Nat.card_eq_fintype_card, norm]
    exact ⟨lo, double_cell (G := P) (fun x ↦ ⟨(hl x).1, (hl x).2.1⟩)
      (fun y ↦ ⟨(hr y).1, (hr y).2.1⟩) bal lo exit dc⟩
  exact enumerate e f size diff loc nn eq total num (fun i ↦ (data i).1) (fun i ↦ (data i).2)

/-- Actual small-piece and double data for each cut containing a small component.
The proof uses no analytic bounds on large pieces. -/
theorem doubles_of_matching (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 4 < Fintype.card L) (m : PerfectMatching G)
    (s : 0 < small (componentWidths (eraseMatching G m))) :
    Doubles (Fintype.card L) (factorCount 4 G) (small (componentWidths (eraseMatching G m))) := by
  obtain ⟨t, k, e, f, w, ne, loc, nn, eq, total, num, lo, cells⟩ := realize reg conn n m s
  refine ⟨t, k, e, f, w, ne, loc, nn, eq, total, num, lo, fun i ↦ ?_⟩
  specialize cells i
  unfold Cell at cells
  split <;> rename_i small
  · rw [ite_eq_left small] at cells
    exact cells
  · rw [ite_eq_right small] at cells
    obtain ⟨H, inst, regular, _, h⟩ := cells
    exact ⟨H, inst, regular, h⟩

/-- Strictness without a sharp bound on any auxiliary graph, even a larger double. -/
theorem connected_strict (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 4 < Fintype.card L) (iv : ConnectedCubicEstimate) (br : BregmanEstimate) :
    (factorCount 4 G : ℝ) < b^(2*Fintype.card L) := by
  apply bootstrap_strict reg iv br (by omega)
  intro m
  dsimp only
  intro h
  exact doubles_of_matching reg conn n m (by omega)

/-- The sharp estimate is now available on each large connected double. -/
theorem cut_data_of_matching (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 4 < Fintype.card L) (m : PerfectMatching G)
    (iv : ConnectedCubicEstimate) (br : BregmanEstimate) :
    CutData (Fintype.card L) (factorCount 4 G) (small (componentWidths (eraseMatching G m))) := by
  by_cases hs : 0 < small (componentWidths (eraseMatching G m))
  · obtain ⟨t, k, e, f, w, ne, loc, nn, eq, total, num, lo, cells⟩ := realize reg conn n m hs
    refine ⟨t, k, e, f, w, ne, loc, nn, eq, total, num, fun i ↦ ?_⟩
    specialize cells i
    unfold Cell at cells
    split <;> rename_i small
    · rw [ite_eq_left small] at cells
      exact cells
    · rw [ite_eq_right small] at cells
      obtain ⟨H, inst, regular, hc, he⟩ := cells
      have hu := connected_strict regular hc (by rw [Fintype.card_fin]; omega) iv br
      rw [Fintype.card_fin, ← mul_assoc, show 2*2 = 4 by decide, pow_mul, b_fourth] at hu
      rw [one_mul, he]
      exact hu.le
  · -- With no requested saving the trivial, one-part cut has no edge variables.
    let v := (factorCount 4 G : ℝ)
    let f : Fin 1 → (Fin 0 → Fin 4) → ℝ := fun _ _ ↦ v
    refine ⟨0, 1, Fin.elim0, f, fun _ ↦ Fintype.card L, fun j ↦ Fin.elim0 j,
      fun _ _ _ _ ↦ rfl, fun _ _ ↦ Nat.cast_nonneg _, by simp [f, v], by simp,
      by simp [n.not_ge, show small (componentWidths (eraseMatching G m)) = 0 by omega], ?_⟩
    intro i
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) (connected_strict reg conn n iv br).le 2
    rw [← pow_mul, Nat.mul_comm (2 * _), ← mul_assoc, show 2*2 = 4 by decide, pow_mul,
      b_fourth] at hu
    simpa [n.not_ge, Cut.normSq, f, v] using hu

end LatinSquareBound.Recurrence

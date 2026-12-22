module

public import LatinSquareBound.Components

public section

namespace LatinSquareBound

open Finset

private theorem seven_colors {B : Type*} [DecidableEq B] (Q : Finset B)
    (adj : B → B → Prop) [DecidableRel adj] (symmetric : Std.Symm adj)
    (degree : ∀ a ∈ Q, (Q.filter (adj a)).card ≤ 6) :
    ∃ color : B → Fin 7, (↑Q : Set B).Pairwise fun a b => adj a b → color a ≠ color b := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a Q ha ih =>
    have smaller : Q ⊆ insert a Q := subset_insert _ _
    obtain ⟨color, valid⟩ := ih (fun x hx =>
      (card_le_card (filter_subset_filter _ smaller)).trans (degree x (smaller hx)))
    let used := (Q.filter (adj a)).image color
    have hused : used.card ≤ 6 := card_image_le.trans <|
      (card_le_card (filter_subset_filter _ smaller)).trans (degree a (mem_insert_self _ _))
    have available : ∃ c : Fin 7, c ∉ used := by
      by_contra! all
      have h := card_le_card (show (univ : Finset (Fin 7)) ⊆ used from fun c _ => all c)
      rw [card_univ, Fintype.card_fin] at h
      omega
    obtain ⟨c, hc⟩ := available
    refine ⟨Function.update color a c, ?_⟩
    intro x hx y hy ne edge
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (ne rfl).elim
    · rw [Function.update_self, Function.update_of_ne ne.symm]
      exact fun eq => hc (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, edge⟩, eq.symm⟩)
    · rw [Function.update_self, Function.update_of_ne ne]
      exact fun eq => hc (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, symmetric.symm _ _ edge⟩, eq⟩)
    · have hxa : x ≠ a := fun eq => ha (eq ▸ hx)
      have hya : y ≠ a := fun eq => ha (eq ▸ hy)
      simpa [Function.update, hxa, hya] using valid hx hy ne edge

@[expose] def BlockAdjacent {L R : Type} (G : Bipartite L R) (B C : Block L R) : Prop :=
  B ≠ C ∧ ((∃ x ∈ B.1, ∃ y ∈ C.2, G x y) ∨ (∃ x ∈ C.1, ∃ y ∈ B.2, G x y))

private theorem adjacent_symm {L R : Type} (G : Bipartite L R) : Std.Symm (BlockAdjacent G) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

private def inBlock {L R : Type} (B : Block L R) : L ⊕ R → Prop
  | .inl x => x ∈ B.1
  | .inr y => y ∈ B.2

private theorem adjacent_degree {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] [DecidableRel (BlockAdjacent G)] (hreg : Regular G 4)
    {B : Block L R} (hB : B ∈ candidates G) : ((candidates G).filter (BlockAdjacent G B)).card ≤ 6 := by
  classical
  obtain ⟨⟨hl, hr, internal⟩, _, _⟩ := mem_candidates.mp hB
  let exteriorR := B.1.biUnion (fun x => leftNeighbors G x \ B.2)
  let exteriorL := B.2.biUnion (fun y => rightNeighbors G y \ B.1)
  let exterior := (exteriorL.map Function.Embedding.inl) ∪ (exteriorR.map Function.Embedding.inr)
  have smallR : exteriorR.card ≤ 3 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _ ∈ B.1, 1 := sum_congr rfl fun x hx => by
        rw [card_sdiff_of_subset (fun y hy => mem_leftNeighbors.mpr (internal x hx y hy)), hreg.1, hr]
      _ ≤ 3 := by simp [hl]
  have smallL : exteriorL.card ≤ 3 := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _ ∈ B.2, 1 := sum_congr rfl fun y hy => by
        rw [card_sdiff_of_subset (fun x hx => mem_rightNeighbors.mpr (internal x hx y hy)), hreg.2, hl]
      _ ≤ 3 := by simp [hr]
  have extCard : exterior.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    simpa only [card_map] using Nat.add_le_add smallL smallR
  let neighbors := (candidates G).filter (BlockAdjacent G B)
  have touches (C : ↥neighbors) : ∃ w ∈ exterior, inBlock C.val w := by
    obtain ⟨inQ, ne, edge⟩ := mem_filter.mp C.property
    rcases edge with ⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩
    · have outside : y ∉ B.2 := fun hyB => ne (candidate_eq_of_overlap hreg (mem_candidates.mp hB)
        (mem_candidates.mp inQ) (Or.inr ⟨y, mem_inter.mpr ⟨hyB, hy⟩⟩))
      exact ⟨Sum.inr y, mem_union_right _ (mem_map.mpr
        ⟨y, mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨mem_leftNeighbors.mpr h, outside⟩⟩, rfl⟩), hy⟩
    · have outside : x ∉ B.1 := fun hxB => ne (candidate_eq_of_overlap hreg (mem_candidates.mp hB)
        (mem_candidates.mp inQ) (Or.inl ⟨x, mem_inter.mpr ⟨hxB, hx⟩⟩))
      exact ⟨Sum.inl x, mem_union_left _ (mem_map.mpr
        ⟨x, mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr ⟨mem_rightNeighbors.mpr h, outside⟩⟩, rfl⟩), hx⟩
  let place (C : ↥neighbors) : ↥exterior := ⟨(touches C).choose, (touches C).choose_spec.1⟩
  have inj : Function.Injective place := by
    intro C D eq
    have c := (touches C).choose_spec.2
    have d : inBlock D.val (place C).val := (congrArg Subtype.val eq).symm ▸ (touches D).choose_spec.2
    apply Subtype.ext
    apply candidate_eq_of_overlap hreg (mem_candidates.mp (mem_filter.mp C.property).1)
      (mem_candidates.mp (mem_filter.mp D.property).1)
    change inBlock C.val (place C).val at c
    cases point : (place C).val with
    | inl x =>
      exact Or.inl ⟨x, mem_inter.mpr ⟨by simpa [point, inBlock] using c, by simpa [point, inBlock] using d⟩⟩
    | inr y =>
      exact Or.inr ⟨y, mem_inter.mpr ⟨by simpa [point, inBlock] using c, by simpa [point, inBlock] using d⟩⟩
  exact (card_le_card_of_injective inj).trans extCard

/-- The paper's forcing estimate before rescaling. The exponent `t` is a number of separated
blocks in the residual graph, with `79 * (t + |S|) ≥ q`. -/
@[expose] def SeparatedBlockEstimate {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] : Prop :=
  ∀ S ⊆ candidates G, (↑S : Set (Block L R)).Pairwise (fun B C => ¬ BlockAdjacent G B C) →
    let P := incidenceCount univ (surviving (G := G)) S
    P = 0 ∨ ∃ t : ℕ, 6*S.card ≤ Fintype.card L ∧ (candidates G).card ≤ 79*(t+S.card) ∧
      (P : ℝ) ≤ b^(Fintype.card L - 6*S.card)*(4/5)^t

private theorem rescale_forced {n q s t : ℕ} (fits : 6*s ≤ n) (located : q ≤ 79*(t+s)) :
    b^(n-6*s)*(4/5 : ℝ)^t ≤ (b^n*g^q)*(1/((4/5)*b^6))^s := by
  have g_lt : g < 1 := lt_of_pow_lt_pow_left₀ 79 zero_le_one (by rw [g_pow, one_pow]; norm_num)
  have hγ : (4/5 : ℝ)^(t+s) ≤ g^q := by
    rw [← g_pow, ← pow_mul]
    exact pow_le_pow_of_le_one g_pos.le g_lt.le located
  have ratio : (4/5 : ℝ)^t ≤ g^q/(4/5 : ℝ)^s := by
    apply (le_div_iff₀ (pow_pos (by norm_num) _)).mpr
    rwa [← pow_add]
  calc
    _ ≤ b^(n-6*s)*(g^q/(4/5 : ℝ)^s) := mul_le_mul_of_nonneg_left ratio (pow_nonneg b_pos.le _)
    _ = _ := by
      have split : b^n = b^(n-6*s)*(b^6)^s := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel fits]
      have recip : (1 / ((4/5 : ℝ)*b^6))^s = 1 / ((4/5 : ℝ)^s*(b^6)^s) := by
        rw [one_div_pow, mul_pow]
      rw [split, recip]
      field_simp [b_pos.ne', show (4/5 : ℝ) ≠ 0 by norm_num]

theorem forced_bound_of_separated_estimate {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : Bipartite L R} [DecidableRel G]
    (hreg : Regular G 4) (h : SeparatedBlockEstimate G) : ForcedSetBound G := by
  classical
  obtain ⟨color, valid⟩ := seven_colors (candidates G) (BlockAdjacent G) (adjacent_symm G)
    (fun _ ha => adjacent_degree hreg ha)
  refine ⟨color, fun j S sub => ?_⟩
  have subQ := sub.trans (filter_subset _ _)
  have independent : (↑S : Set (Block L R)).Pairwise (fun B C => ¬ BlockAdjacent G B C) := by
    intro B hB C hC ne edge
    have h1 := mem_filter.mp (sub hB)
    have h2 := mem_filter.mp (sub hC)
    exact valid h1.1 h2.1 ne edge (h1.2.trans h2.2.symm)
  rcases h S subQ independent with zero | ⟨t, fits, located, bound⟩
  · have hb := b_pos
    have hg := g_pos
    rw [zero, Nat.cast_zero]
    positivity
  · exact bound.trans (rescale_forced fits located)

theorem four_row_general {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) (separated : SeparatedBlockEstimate G) :
    (factorCount 4 G : ℝ) ≤ b^(2 * Fintype.card L) ∧
      ((factorCount 4 G : ℝ) = b^(2 * Fintype.card L) ↔ IsK44Union G) :=
  four_row_bound_of_component_estimates G hreg bregman cubic (forced_bound_of_separated_estimate hreg separated)

/-- Strictness in the manuscript at every part size not divisible by four,
with the same hypotheses as the general extremal theorem. -/
theorem four_row_strict_of_not_dvd {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) (separated : SeparatedBlockEstimate G)
    (width : ¬ 4 ∣ Fintype.card L) : (factorCount 4 G : ℝ) < b^(2 * Fintype.card L) := by
  obtain ⟨bound, equality⟩ := four_row_general G hreg bregman cubic separated
  apply lt_of_le_of_ne bound
  intro h
  obtain ⟨k, left, _, _⟩ := equality.mp h
  exact width ⟨k, by simpa [mul_comm] using Fintype.card_congr left⟩

end LatinSquareBound

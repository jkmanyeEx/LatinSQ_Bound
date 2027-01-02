module

public import LatinSquareBound.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Multiset.Sort

public section

namespace LatinSquareBound

open Finset

@[expose] def asSimpleGraph {L R : Type} (G : Bipartite L R) : SimpleGraph (L ⊕ R) where
  Adj a b := match a, b with
    | .inl x, .inr y | .inr y, .inl x => G x y
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

abbrev Fiber {X I : Type} (f : X → I) (i : I) := {x : X // f x = i}

@[expose] def inFiber {L R I : Type} (G : Bipartite L R) (l : L → I) (r : R → I) (i : I) :
    Bipartite (Fiber l i) (Fiber r i) := fun x y => G x.val y.val

private def fiberMatching {L R I : Type} {G : Bipartite L R} {l : L → I} {r : R → I}
    (closed : ∀ x y, G x y → l x = r y) (m : PerfectMatching G) (i : I) :
    PerfectMatching (inFiber G l r i) :=
  ⟨m.val.subtypeEquiv (fun x => by rw [← closed x _ (m.property x)]), fun x => m.property x.val⟩

private def fiberMatchings {L R I : Type} {G : Bipartite L R} {l : L → I} {r : R → I}
    (closed : ∀ x y, G x y → l x = r y) :
    PerfectMatching G ≃ (∀ i, PerfectMatching (inFiber G l r i)) where
  toFun m := fiberMatching closed m
  invFun fs := ⟨(Equiv.sigmaFiberEquiv l).symm.trans <|
    (Equiv.sigmaCongrRight (fun i => (fs i).val)).trans (Equiv.sigmaFiberEquiv r),
    fun x => (fs (l x)).property ⟨x, rfl⟩⟩
  left_inv m := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv fs := by
    funext i
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨x, rfl⟩
    rfl

private theorem fiber_erase {L R I : Type} {G : Bipartite L R} {l : L → I} {r : R → I}
    (closed : ∀ x y, G x y → l x = r y) (m : PerfectMatching G) (i : I) :
    inFiber (eraseMatching G m) l r i = eraseMatching (inFiber G l r i) (fiberMatching closed m i) := by
  funext x y
  apply propext
  change (G x.val y.val ∧ m.val x.val ≠ y.val) ↔
    (G x.val y.val ∧ (fiberMatching closed m i).val x ≠ y)
  simp only [ne_eq, Subtype.ext_iff, fiberMatching, Equiv.subtypeEquiv_apply]

def fiberFactors {L R I : Type} (d : ℕ) (G : Bipartite L R) (l : L → I) (r : R → I)
    (closed : ∀ x y, G x y → l x = r y) :
    OrderedFactors d G ≃ (∀ i, OrderedFactors d (inFiber G l r i)) := by
  induction d generalizing G with
  | zero =>
    change PLift (∀ x y, ¬ G x y) ≃ (∀ i, PLift (∀ x y, ¬ inFiber G l r i x y))
    exact ⟨fun h i => ⟨fun x y => h.down x.val y.val⟩,
      fun h => ⟨fun x y e => (h (l x)).down ⟨x, rfl⟩ ⟨y, (closed x y e).symm⟩ e⟩,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | succ d ih =>
    change (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m)) ≃
      (∀ i, Σ m : PerfectMatching (inFiber G l r i), OrderedFactors d (eraseMatching (inFiber G l r i) m))
    let split : (Σ fs : ∀ i, PerfectMatching (inFiber G l r i),
        ∀ i, OrderedFactors d (eraseMatching (inFiber G l r i) (fs i))) ≃
        (∀ i, Σ m : PerfectMatching (inFiber G l r i), OrderedFactors d (eraseMatching (inFiber G l r i) m)) :=
      ⟨fun fs i => ⟨fs.1 i, fs.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
       fun fs => by cases fs; rfl, fun f => funext fun i => by
         change Sigma.mk (f i).1 (f i).2 = f i
         cases f i
         rfl⟩
    refine (Equiv.sigmaCongr (fiberMatchings closed) (fun m => ?_)).trans split
    exact (ih (eraseMatching G m) (fun x y h => closed x y h.1)).trans
      (Equiv.piCongrRight fun i => Equiv.cast (congrArg (OrderedFactors d) (fiber_erase closed m i)))

theorem regular_fiber {L R I : Type} [Fintype L] [Fintype R]
    {G : Bipartite L R} [DecidableRel G] {l : L → I} {r : R → I}
    (closed : ∀ x y, G x y → l x = r y) {d : ℕ} (hreg : Regular G d)
    (i : I) [Fintype (Fiber l i)] [Fintype (Fiber r i)] [DecidableRel (inFiber G l r i)] :
    Regular (inFiber G l r i) d := by
  constructor
  · intro x
    have h : (leftNeighbors (inFiber G l r i) x).map (Function.Embedding.subtype _) = leftNeighbors G x.val := by
      ext y
      simp only [mem_map, mem_leftNeighbors, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro e
        exact ⟨⟨y, (closed _ _ e).symm.trans x.property⟩, e, rfl⟩
    rw [← card_map, h, hreg.1]
  · intro y
    have h : (rightNeighbors (inFiber G l r i) y).map (Function.Embedding.subtype _) = rightNeighbors G y.val := by
      ext x
      simp only [mem_map, mem_rightNeighbors, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro e
        exact ⟨⟨x, (closed _ _ e).trans y.property⟩, e, rfl⟩
    rw [← card_map, h, hreg.2]

theorem regular_balanced {L R : Type} [Fintype L] [Fintype R] {G : Bipartite L R} [DecidableRel G]
    {d : ℕ} (hd : 0 < d) (h : Regular G d) : Fintype.card L = Fintype.card R := by
  have edgeCount : (∑ x, (leftNeighbors G x).card) = ∑ y, (rightNeighbors G y).card := by
    simp only [leftNeighbors, rightNeighbors, card_filter]
    exact sum_comm
  have hmul : Fintype.card L * d = Fintype.card R * d := by
    simpa [h.1, h.2] using edgeCount
  exact (Nat.mul_right_cancel_iff hd).mp hmul

abbrev leftComponent {L R : Type} (G : Bipartite L R) (x : L) :=
  (asSimpleGraph G).connectedComponentMk (Sum.inl x)

abbrev rightComponent {L R : Type} (G : Bipartite L R) (y : R) :=
  (asSimpleGraph G).connectedComponentMk (Sum.inr y)

theorem in_same_component {L R : Type} {G : Bipartite L R} (x : L) (y : R) (e : G x y) :
    leftComponent G x = rightComponent G y := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e

theorem component_connected {L R : Type} (G : Bipartite L R)
    (i : (asSimpleGraph G).ConnectedComponent) :
    (asSimpleGraph (inFiber G (leftComponent G) (rightComponent G) i)).Connected := by
  let label : (Fiber (leftComponent G) i ⊕ Fiber (rightComponent G) i) ≃ i :=
    ⟨fun x => match x with
      | .inl x => ⟨.inl x.val, x.property⟩
      | .inr x => ⟨.inr x.val, x.property⟩,
     fun x => match x with
      | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
      | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩,
     by rintro (x | y) <;> rfl,
     by rintro ⟨(x | y), hx⟩ <;> rfl⟩
  let iso : (asSimpleGraph (inFiber G (leftComponent G) (rightComponent G) i)) ≃g i.toSimpleGraph :=
    ⟨label, by rintro (x | x) (y | y) <;> rfl⟩
  exact iso.connected_iff.mpr i.connected_toSimpleGraph

/-- Ivanov's Theorem 3.1(4) for connected simple cubic graphs, restricted to
bipartite inputs. Regularity and simplicity force at least three vertices per part. -/
@[expose] def ConnectedCubicEstimate : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G],
    Regular G 3 → (asSimpleGraph G).Connected → factorCount 3 G ≤ Finite.cubicBound (Fintype.card L)

private theorem cubic_residual_estimates {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (hreg : Regular G 4) (m : PerfectMatching G)
    (inputs : ConnectedCubicEstimate) :
    ((factorCount 3 (eraseMatching G m) : ℝ) ≤ b^(Fintype.card L) * ρ^(surviving m).card) ∧
      (Fintype.card L = 12 → factorCount 3 (eraseMatching G m) ≤ 20736 ∧
        ((surviving m).card < 4 → factorCount 3 (eraseMatching G m) ≤ 13824)) := by
  classical
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  let l := leftComponent H
  let r := rightComponent H
  let part := inFiber H l r
  let _ : Fintype C := Fintype.ofFinite _
  let fL (i : C) : Fintype (Fiber l i) := Subtype.fintype _
  let fR (i : C) : Fintype (Fiber r i) := Subtype.fintype _
  let size (i : C) := @Fintype.card (Fiber l i) (fL i)
  let value (i : C) := Nat.card (OrderedFactors 3 (part i))
  have regPart (i : C) : Regular (part i) 3 := regular_fiber in_same_component (regular_erase hreg m) i
  have balance (i : C) : size i = Fintype.card (Fiber r i) := regular_balanced (by decide) (regPart i)
  have nonemptyLeft (i : C) : Nonempty (Fiber l i) := by
    rcases (component_connected H i).nonempty with ⟨x | y⟩
    · exact ⟨x⟩
    · have pos : 0 < Fintype.card (Fiber r i) := Fintype.card_pos_iff.mpr ⟨y⟩
      exact Fintype.card_pos_iff.mp (show 0 < size i by rw [balance]; exact pos)
  have size_lb (i : C) : 3 ≤ size i := by
    obtain ⟨x⟩ := nonemptyLeft i
    have h := card_le_univ (leftNeighbors (part i) x)
    simpa only [(regPart i).1, ← balance] using h
  have size_sum : (∑ i : C, size i) = Fintype.card L := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv l)
  have count_prod : factorCount 3 H = ∏ i : C, value i := by
    rw [factorCount_card, Nat.card_congr (fiberFactors 3 H l r in_same_component), Nat.card_pi]
  have parts_bound (i : C) : value i ≤ Finite.cubicBound (size i) := by
    rw [show value i = factorCount 3 (part i) from (factorCount_card 3 (part i)).symm]
    exact inputs (part i) (regPart i) (component_connected H i)
  let block (i : C) : Block L R := (univ.filter fun x => l x = i, univ.filter fun y => r y = i)
  have block_left (i : C) : (block i).1.card = size i := (Fintype.card_subtype _).symm
  have block_right (i : C) : (block i).2.card = Fintype.card (Fiber r i) := (Fintype.card_subtype _).symm
  have block_live (i : C) (hi : size i = 3) : block i ∈ surviving m := by
    have hright : Fintype.card (Fiber r i) = 3 := (balance i).symm.trans hi
    have edge (x : Fiber l i) (y : Fiber r i) : part i x y := by
      have hall : leftNeighbors (part i) x = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hright, (regPart i).1])
      exact mem_leftNeighbors.mp (hall ▸ mem_univ y)
    have hK : IsK33 G (block i) := ⟨(block_left i).trans hi, (block_right i).trans hright,
      fun x hx y hy => (edge ⟨x, (mem_filter.mp hx).2⟩ ⟨y, (mem_filter.mp hy).2⟩).1⟩
    have hcross : Survives m (block i) := by
      constructor
      · intro x hx y hy e
        by_contra ne
        have h := (in_same_component x y ⟨e, ne⟩).symm.trans (mem_filter.mp hx).2
        exact hy (mem_filter.mpr ⟨mem_univ _, h⟩)
      · intro y hy x hx e
        by_contra ne
        have h := (in_same_component x y ⟨e, ne⟩).trans (mem_filter.mp hy).2
        exact hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact mem_surviving.mpr ⟨⟨hK, m, hcross⟩, hcross⟩
  have block_inj : Function.Injective block := by
    intro i j heq
    obtain ⟨x, hx⟩ := nonemptyLeft i
    have h : x ∈ (block i).1 := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hxj : x ∈ (block j).1 := heq ▸ h
    exact hx.symm.trans (mem_filter.mp hxj).2
  have cap : (univ.filter (fun i => size i = 3)).card ≤ (surviving m).card :=
    Finset.card_le_card_of_injOn block (fun i hi => block_live i (mem_filter.mp hi).2) block_inj.injOn
  constructor
  · have hprod := cubic_product_bound univ size value (fun i _ => size_lb i) (fun i _ => parts_bound i)
    rw [size_sum, ← Nat.cast_prod, ← count_prod] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ρ_gt_one.le cap) (pow_nonneg b_pos.le _))
  · intro hn
    let sizes := ((univ : Finset C).val.map size).sort (· ≤ ·)
    have hsorted : (↑sizes : Multiset ℕ) = (univ : Finset C).val.map size := Multiset.sort_eq _ _
    have htotal : sizes.sum = 12 := by
      rw [← Multiset.sum_coe, hsorted]
      exact size_sum.trans hn
    have hmin : ∀ s ∈ sizes, 3 ≤ s := by
      intro s hs
      have h : s ∈ (↑sizes : Multiset ℕ) := Multiset.mem_coe.mpr hs
      rw [hsorted, Multiset.mem_map] at h
      obtain ⟨i, _, rfl⟩ := h
      exact size_lb i
    have htable := Finite.component_product_twelve sizes htotal hmin (Multiset.pairwise_sort _ _)
    have bound : factorCount 3 H ≤ (sizes.map Finite.cubicBound).prod := by
      rw [count_prod, ← Multiset.prod_coe, ← Multiset.map_coe, hsorted, Multiset.map_map]
      exact prod_le_prod fun i _ => parts_bound i
    refine ⟨bound.trans htable.1, fun small => bound.trans (htable.2 ?_)⟩
    intro hex
    have count_threes : ((↑sizes : Multiset ℕ).filter (· = 3)).card =
        (univ.filter (fun i : C => size i = 3)).card := by
      rw [hsorted, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hex] at count_threes
    have four : ((↑([3, 3, 3, 3] : List ℕ) : Multiset ℕ).filter (· = 3)).card = 4 := by decide
    omega

/-- The cubic residual estimate, obtained by multiplying the connected-component bounds. -/
theorem cubic_residual_bound {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (hreg : Regular G 4) (m : PerfectMatching G)
    (inputs : ConnectedCubicEstimate) :
    (factorCount 3 (eraseMatching G m) : ℝ) ≤ b^(Fintype.card L) * ρ^(surviving m).card :=
  (cubic_residual_estimates hreg m inputs).1

theorem cubic_residual_twelve {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (hreg : Regular G 4) (m : PerfectMatching G)
    (inputs : ConnectedCubicEstimate) (hn : Fintype.card L = 12) :
    factorCount 3 (eraseMatching G m) ≤ 20736 ∧
      ((surviving m).card < 4 → factorCount 3 (eraseMatching G m) ≤ 13824) :=
  (cubic_residual_estimates hreg m inputs).2 hn

theorem four_row_bound_of_component_estimates {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) (forced : ForcedSetBound G) :
    (factorCount 4 G : ℝ) ≤ b^(2 * Fintype.card L) ∧
      ((factorCount 4 G : ℝ) = b^(2 * Fintype.card L) ↔ IsK44Union G) :=
  four_row_bound G (bregman G hreg).1 (bregman G hreg).2
    (fun m => cubic_residual_bound hreg m cubic) forced

/-! V2. Use the actual sorted list of connected component widths, including
multiplicities. This also gives a single reduction for the equality cases. -/

@[expose] noncomputable def componentWidths {L R : Type} [Fintype L] [Fintype R]
    (G : Bipartite L R) : List ℕ := by
  classical
  let C := (asSimpleGraph G).ConnectedComponent
  letI : Fintype C := Fintype.ofFinite _
  exact ((univ : Finset C).val.map fun i ↦ Nat.card (Fiber (leftComponent G) i)).sort (· ≤ ·)

/-- A bound on connected inputs, with a necessary width condition for equality. -/
@[expose] def ConnectedCap (d : ℕ) (cap : ℕ → ℕ) (ok : ℕ → Prop) : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (H : Bipartite L R) [DecidableRel H], Regular H d → (asSimpleGraph H).Connected →
      factorCount d H ≤ cap (Fintype.card L) ∧
        (factorCount d H = cap (Fintype.card L) → ok (Fintype.card L))

/-- Multiply component bounds. An equality forces equality in every component. -/
theorem component_profile {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : Bipartite L R) [DecidableRel G]
    {d : ℕ} (hd : 0 < d) (reg : Regular G d) {cap : ℕ → ℕ} {ok : ℕ → Prop}
    (pos : ∀ m, d ≤ m → 0 < cap m) (bound : ConnectedCap d cap ok) :
    let p := componentWidths G
    p.sum = Fintype.card L ∧ (∀ m ∈ p, d ≤ m) ∧ p.Pairwise (· ≤ ·) ∧
      factorCount d G ≤ (p.map cap).prod ∧
      (factorCount d G = (p.map cap).prod → ∀ m ∈ p, ok m) := by
  classical
  let C := (asSimpleGraph G).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite _
  let l := leftComponent G
  let r := rightComponent G
  let size (i : C) := Nat.card (Fiber l i)
  let part := inFiber G l r
  let value (i : C) := Nat.card (OrderedFactors d (part i))
  have partreg (i : C) : Regular (part i) d := regular_fiber in_same_component reg i
  have sizes (i : C) : size i = Fintype.card (Fiber l i) := Nat.card_eq_fintype_card
  have lower (i : C) : d ≤ size i := by
    rw [sizes]
    have bal := regular_balanced hd (partreg i)
    rcases (component_connected G i).nonempty with ⟨x | y⟩
    · simpa only [(partreg i).1, ← bal] using card_le_univ (leftNeighbors (part i) x)
    · simpa only [(partreg i).2] using card_le_univ (rightNeighbors (part i) y)
  have each (i : C) : value i ≤ cap (size i) ∧ (value i = cap (size i) → ok (size i)) := by
    rw [sizes, show value i = factorCount d (part i) from (factorCount_card d (part i)).symm]
    exact bound (part i) (partreg i) (component_connected G i)
  have sorted : (↑(componentWidths G) : Multiset ℕ) = (univ : Finset C).val.map size :=
    Multiset.sort_eq _ _
  have find (m) (h : m ∈ componentWidths G) : ∃ i : C, size i = m := by
    have h' := Multiset.mem_coe.mpr h
    rw [sorted, Multiset.mem_map] at h'
    obtain ⟨i, _, hi⟩ := h'
    exact ⟨i, hi⟩
  have count : factorCount d G = ∏ i : C, value i := by
    rw [factorCount_card, Nat.card_congr (fiberFactors d G l r in_same_component), Nat.card_pi]
  have product : ((componentWidths G).map cap).prod = ∏ i : C, cap (size i) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, sorted, Multiset.map_map]
    rfl
  refine ⟨?_, ?_, Multiset.pairwise_sort _ _, ?_, ?_⟩
  · rw [← Multiset.sum_coe, sorted]
    change (∑ i : C, size i) = _
    simp_rw [sizes]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv l)
  · intro m hm
    obtain ⟨i, rfl⟩ := find m hm
    exact lower i
  · rw [count, product]
    exact prod_le_prod fun i _ ↦ (each i).1
  · intro he m hm
    obtain ⟨i, rfl⟩ := find m hm
    apply (each i).2
    refine (each i).1.eq_or_lt.resolve_right fun lt ↦ ?_
    rw [count, product, ← mul_prod_erase _ value (mem_univ i),
      ← mul_prod_erase _ (fun j ↦ cap (size j)) (mem_univ i)] at he
    have rest : (∏ j ∈ univ.erase i, value j) ≤ ∏ j ∈ univ.erase i, cap (size j) :=
      prod_le_prod fun j _ ↦ (each j).1
    have hp : 0 < ∏ j ∈ univ.erase i, cap (size j) :=
      prod_pos fun j _ ↦ pos _ (lower j)
    exact he.not_lt ((Nat.mul_le_mul_left _ rest).trans_lt (Nat.mul_lt_mul_of_pos_right lt hp))

/-! Unequal block sizes occur at every width not divisible by four. -/

private def side {X Y : Type} : X ⊕ Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

private def leftSide (X Y : Type) : X ≃ Fiber (side (X := X) (Y := Y)) false where
  toFun x := ⟨.inl x, rfl⟩
  invFun z := by
    rcases z with ⟨x | y, h⟩
    · exact x
    · cases h
  left_inv _ := rfl
  right_inv := by rintro ⟨x | y, h⟩; · rfl
                  cases h

private def rightSide (X Y : Type) : Y ≃ Fiber (side (X := X) (Y := Y)) true where
  toFun y := ⟨.inr y, rfl⟩
  invFun z := by
    rcases z with ⟨x | y, h⟩
    · cases h
    · exact y
  left_inv _ := rfl
  right_inv := by rintro ⟨x | y, h⟩; · cases h
                  rfl

/-- Disjoint union on two shores, with no assumption that the summands have equal width. -/
@[expose] def disjointSum {X Y : Type} (G : Bipartite X X) (H : Bipartite Y Y) :
    Bipartite (X ⊕ Y) (X ⊕ Y)
  | .inl x, .inl y => G x y
  | .inr x, .inr y => H x y
  | _, _ => False

theorem sum_count {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (d : ℕ) (G : Bipartite X X) (H : Bipartite Y Y) [DecidableRel G] [DecidableRel H]
    [DecidableRel (disjointSum G H)] :
    factorCount d (disjointSum G H) = factorCount d G * factorCount d H := by
  let D := disjointSum G H
  have closed : ∀ x y, D x y → side x = side y := by
    rintro (x | x) (y | y) h <;> first | rfl | cases h
  let K := inFiber D side side
  have hl : relabel (K false) (leftSide X Y) (leftSide X Y) = G := by rfl
  have hr : relabel (K true) (rightSide X Y) (rightSide X Y) = H := by rfl
  rw [factorCount_card, factorCount_card, factorCount_card,
    Nat.card_congr (fiberFactors d D side side closed), Nat.card_pi, Fintype.prod_bool, mul_comm]
  have eqL := Nat.card_congr (relabelFactors d (K false) (leftSide X Y) (leftSide X Y))
  have eqR := Nat.card_congr (relabelFactors d (K true) (rightSide X Y) (rightSide X Y))
  rw [hl] at eqL
  rw [hr] at eqR
  exact congrArg₂ (· * ·) eqL eqR

theorem regular_sum {X Y : Type} [Fintype X] [Fintype Y]
    {G : Bipartite X X} {H : Bipartite Y Y} [DecidableRel G] [DecidableRel H]
    [DecidableRel (disjointSum G H)] {d : ℕ} (g : Regular G d) (h : Regular H d) :
    Regular (disjointSum G H) d := by
  classical
  let u : X ↪ X ⊕ Y := ⟨Sum.inl, Sum.inl_injective⟩
  let v : Y ↪ X ⊕ Y := ⟨Sum.inr, Sum.inr_injective⟩
  constructor
  · rintro (x | x)
    · have e : (leftNeighbors G x).map u = leftNeighbors (disjointSum G H) (.inl x) := by
        ext (y | y) <;> simp [u, disjointSum]
      rw [← e, card_map, g.1]
    · have e : (leftNeighbors H x).map v = leftNeighbors (disjointSum G H) (.inr x) := by
        ext (y | y) <;> simp [v, disjointSum]
      rw [← e, card_map, h.1]
  · rintro (y | y)
    · have e : (rightNeighbors G y).map u = rightNeighbors (disjointSum G H) (.inl y) := by
        ext (x | x) <;> simp [u, disjointSum]
      rw [← e, card_map, g.2]
    · have e : (rightNeighbors H y).map v = rightNeighbors (disjointSum G H) (.inr y) := by
        ext (x | x) <;> simp [v, disjointSum]
      rw [← e, card_map, h.2]

theorem regular_relabel {X Y : Type} [Fintype X] [Fintype Y]
    {G : Bipartite X X} [DecidableRel G] (e : Y ≃ X) [DecidableRel (relabel G e e)]
    {d : ℕ} (reg : Regular G d) : Regular (relabel G e e) d := by
  constructor
  · intro x
    have h : (leftNeighbors (relabel G e e) x).map e.toEmbedding = leftNeighbors G (e x) := by
      ext y
      simp [relabel]
    rw [← card_map (f := e.toEmbedding), h, reg.1]
  · intro y
    have h : (rightNeighbors (relabel G e e) y).map e.toEmbedding = rightNeighbors G (e y) := by
      ext x
      simp [relabel]
    rw [← card_map (f := e.toEmbedding), h, reg.2]

end LatinSquareBound

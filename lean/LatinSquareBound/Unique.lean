module

public import LatinSquareBound.Seeds

/-! An extremal graph is determined up to isomorphism by its width. Equality
forces equality in every component. Matching components by their widths then
allows the small isomorphisms to be glued, without a choice of global shore. -/
public section
namespace LatinSquareBound.Recurrence

open Finset

private structure Shape (p : List ℕ) : Prop where
  range : ∀ m ∈ p, 4 ≤ m ∧ m ≤ 7
  sorted : p.Pairwise (· ≤ ·)
  single : nonFour p ≤ 1

private theorem Shape.tail {x : ℕ} {p : List ℕ} (h : Shape (x :: p)) : Shape p := by
  refine ⟨fun m hm ↦ h.range m (List.mem_cons_of_mem _ hm),
    (List.pairwise_cons.mp h.sorted).2, ?_⟩
  have bound := h.single
  unfold nonFour at *
  by_cases hx : x % 4 = 0
  · simpa [hx] using bound
  · rw [List.filter_cons_of_pos (by simp [hx]), List.length_cons] at bound
    omega

private theorem Shape.head {x : ℕ} {p : List ℕ} (h : Shape (x :: p)) (hp : p ≠ []) :
    x = 4 := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hp
  have hx := h.range x (by simp)
  have hy := h.range y (by simp)
  have le := (List.pairwise_cons.mp h.sorted).1 y (by simp)
  by_contra ne
  have h1 : x%4 ≠ 0 := by omega
  have h2 : y%4 ≠ 0 := by omega
  have bound := h.single
  simp [nonFour, h1, h2] at bound

private theorem Shape.eq {p q : List ℕ} (h : Shape p) (k : Shape q) (same : p.sum = q.sum) :
    p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y q =>
      have hy := k.range y (by simp)
      simp only [List.sum_cons, List.sum_nil] at same
      omega
  | cons x p ih =>
    have hx := h.range x (by simp)
    cases q with
    | nil =>
      simp only [List.sum_cons, List.sum_nil] at same
      omega
    | cons y q =>
      have hy := k.range y (by simp)
      simp only [List.sum_cons] at same
      have first : x = y := by
        by_cases hp : p = []
        · subst p
          cases q with
          | nil => simpa using same
          | cons z q =>
            have hz := k.range z (by simp)
            simp only [List.sum_cons, List.sum_nil] at same
            omega
        by_cases hq : q = []
        · subst q
          obtain ⟨z,t,rfl⟩ := List.exists_cons_of_ne_nil hp
          have hz := h.range z (by simp)
          simp only [List.sum_cons, List.sum_nil] at same
          omega
        exact (h.head hp).trans (k.head hq).symm
      exact congrArg₂ List.cons first (ih h.tail k.tail (by omega))

private theorem match_widths {A B : Type} [Fintype A] [Fintype B] (f : A → ℕ) (g : B → ℕ)
    (h : (univ : Finset A).val.map f = (univ : Finset B).val.map g) :
    ∃ e : A ≃ B, ∀ i, f i = g (e i) := by
  have cards (n : ℕ) : Fintype.card {a // f a = n} = Fintype.card {b // g b = n} := by
    have c := congrArg (fun s : Multiset ℕ ↦ (s.filter (· = n)).card) h
    simp only [Multiset.filter_map, Multiset.card_map] at c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact c
  let e (n : ℕ) := Fintype.equivOfCardEq (cards n)
  exact ⟨Equiv.ofFiberEquiv e, fun a ↦ (Equiv.ofFiberEquiv_map e a).symm⟩

/-- A bijection of components together with an isomorphism on each matched
pair gives an isomorphism on vertices. -/
private theorem join_isos {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G.ConnectedComponent ≃ H.ConnectedComponent)
    (f : ∀ i : G.ConnectedComponent, i.toSimpleGraph ≃g (e i).toSimpleGraph) :
    Nonempty (G ≃g H) := by
  let t : (Σ i : G.ConnectedComponent, ↥i) ≃ (Σ j : H.ConnectedComponent, ↥j) :=
    Equiv.sigmaCongr e (fun i ↦ (f i).toEquiv)
  let a := G.verticesEquivSigmaConnectedComponent
  let b := H.verticesEquivSigmaConnectedComponent
  refine ⟨⟨a.trans (t.trans b.symm), ?_⟩⟩
  intro x y
  obtain ⟨⟨i,u⟩, rfl⟩ := a.symm.surjective x
  obtain ⟨⟨j,v⟩, rfl⟩ := a.symm.surjective y
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change H.Adj (f i u).val (f j v).val ↔ G.Adj u.val v.val
  by_cases hij : i = j
  · subst j
    exact (f i).map_rel_iff
  have no_edge {A : Type} {K : SimpleGraph A} {i j : K.ConnectedComponent} (u : i) (v : j)
      (h : K.Adj u.val v.val) : i = j :=
    u.property.symm.trans
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).trans v.property)
  exact ⟨fun h ↦ (hij (e.injective (no_edge (f i u) (f j v) h))).elim,
    fun h ↦ (hij (no_edge u v h)).elim⟩

variable {L R X Y : Type}

private abbrev sectionGraph (G : Bipartite L R) (i : (asSimpleGraph G).ConnectedComponent) :=
  inFiber G (leftComponent G) (rightComponent G) i

private noncomputable def sectionWidth (G : Bipartite L R)
    (i : (asSimpleGraph G).ConnectedComponent) := Nat.card (Fiber (leftComponent G) i)

private def sectionIso (G : Bipartite L R) (i : (asSimpleGraph G).ConnectedComponent) :
    asSimpleGraph (sectionGraph G i) ≃g i.toSimpleGraph :=
  let label : (Fiber (leftComponent G) i ⊕ Fiber (rightComponent G) i) ≃ i :=
    ⟨fun x ↦ match x with
      | .inl x => ⟨.inl x.val, x.property⟩
      | .inr y => ⟨.inr y.val, y.property⟩,
     fun x ↦ match x with
      | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
      | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩,
     by rintro (x | y) <;> rfl,
     by rintro ⟨(x | y), hx⟩ <;> rfl⟩
  ⟨label, by rintro (x | x) (y | y) <;> rfl⟩

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private theorem profile_eq (caps : ConnectedCap 4 target (fun n ↦ n ≤ 7))
    (G : Bipartite L R) [DecidableRel G] (reg : Regular G 4) (hn : 4 ≤ Fintype.card L)
    (eq : factorCount 4 G = target (Fintype.card L)) :
    Shape (componentWidths G) ∧ (componentWidths G).sum = Fintype.card L ∧
    factorCount 4 G = ((componentWidths G).map target).prod := by
  obtain ⟨sum, lo, order, bound, hi⟩ := component_profile G (by decide : 0 < 4) reg
    (cap := target) (ok := fun n ↦ n ≤ 7) (fun m _ ↦ target_pos m) @caps
  have ne : componentWidths G ≠ [] := by
    intro h
    rw [h, List.sum_nil] at sum
    omega
  obtain ⟨up, uniq⟩ := joined _ lo ne
  have sat := bound.antisymm (up.trans (by rw [sum, eq]))
  refine ⟨⟨fun m hm ↦ ⟨lo m hm, hi sat m hm⟩, order, (uniq ?_).1⟩, sum, sat⟩
  exact sat.symm.trans (eq.trans (congrArg target sum.symm))

private theorem each_maximal (caps : ConnectedCap 4 target (fun n ↦ n ≤ 7))
    (G : Bipartite L R) [DecidableRel G] (reg : Regular G 4)
    (all : factorCount 4 G = ((componentWidths G).map target).prod)
    (i : (asSimpleGraph G).ConnectedComponent) :
    Nat.card (OrderedFactors 4 (sectionGraph G i)) = target (sectionWidth G i) ∧
      sectionWidth G i ≤ 7 := by
  classical
  let C := (asSimpleGraph G).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite _
  let value (j : C) := Nat.card (OrderedFactors 4 (sectionGraph G j))
  let cap (j : C) := target (sectionWidth G j)
  have per (j : C) : value j ≤ cap j ∧ (value j = cap j → sectionWidth G j ≤ 7) := by
    have pr : Regular (sectionGraph G j) 4 := regular_fiber in_same_component reg j
    unfold value cap sectionWidth
    rw [← factorCount_card, Nat.card_eq_fintype_card]
    exact caps (sectionGraph G j) pr (component_connected G j)
  have count : factorCount 4 G = ∏ j : C, value j := by
    rw [factorCount_card,
      Nat.card_congr (fiberFactors 4 G (leftComponent G) (rightComponent G) in_same_component),
      Nat.card_pi]
  have sorted : (↑(componentWidths G) : Multiset ℕ) = (univ : Finset C).val.map (sectionWidth G) :=
    Multiset.sort_eq _ _
  have product : ((componentWidths G).map target).prod = ∏ j : C, cap j := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, sorted, Multiset.map_map]
    rfl
  have sat : value i = cap i := by
    apply (per i).1.eq_or_lt.resolve_right
    intro strict
    rw [count, product, ← mul_prod_erase _ value (mem_univ i),
      ← mul_prod_erase _ cap (mem_univ i)] at all
    have rest : (∏ j ∈ univ.erase i, value j) ≤ ∏ j ∈ univ.erase i, cap j :=
      prod_le_prod fun j _ ↦ (per j).1
    have pos : 0 < ∏ j ∈ univ.erase i, cap j := prod_pos fun j _ ↦ target_pos _
    exact all.not_lt
      ((Nat.mul_le_mul_left _ rest).trans_lt (Nat.mul_lt_mul_of_pos_right strict pos))
  exact ⟨sat, (per i).2 sat⟩

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Two extremal graphs of the same width are isomorphic, even when disconnected. -/
theorem extremal_unique (mw : McKayWanless) (caps : ConnectedCap 4 target (fun n ↦ n ≤ 7))
    (G : Bipartite L R) (H : Bipartite X Y) [DecidableRel G] [DecidableRel H]
    (reg : Regular G 4) (reg' : Regular H 4) (size : Fintype.card L = Fintype.card X)
    (hn : 4 ≤ Fintype.card L) (eq : factorCount 4 G = target (Fintype.card L))
    (eq' : factorCount 4 H = target (Fintype.card X)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  classical
  obtain ⟨p, ps, gp⟩ := profile_eq caps G reg hn eq
  obtain ⟨q, qs, hq⟩ := profile_eq caps H reg' (hn.trans size.le) eq'
  have same := p.eq q (ps.trans (size.trans qs.symm))
  let A := (asSimpleGraph G).ConnectedComponent
  let B := (asSimpleGraph H).ConnectedComponent
  let _ : Fintype A := Fintype.ofFinite _
  let _ : Fintype B := Fintype.ofFinite _
  have sa : (↑(componentWidths G) : Multiset ℕ) = (univ : Finset A).val.map (sectionWidth G) :=
    Multiset.sort_eq _ _
  have sb : (↑(componentWidths H) : Multiset ℕ) = (univ : Finset B).val.map (sectionWidth H) :=
    Multiset.sort_eq _ _
  obtain ⟨e, ew⟩ := match_widths (sectionWidth G) (sectionWidth H)
    (sa.symm.trans (by rw [same, sb]))
  have pieces (i : A) : Nonempty (i.toSimpleGraph ≃g (e i).toSimpleGraph) := by
    have rg : Regular (sectionGraph G i) 4 := regular_fiber in_same_component reg i
    have rh : Regular (sectionGraph H (e i)) 4 := regular_fiber in_same_component reg' (e i)
    obtain ⟨g, small⟩ := each_maximal caps G reg gp i
    have h := (each_maximal caps H reg' hq (e i)).1
    have width := ew i
    unfold sectionWidth at g small h width
    rw [← factorCount_card, Nat.card_eq_fintype_card] at g h
    rw [Nat.card_eq_fintype_card] at small
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at width
    obtain ⟨u⟩ := seed_unique mw _ _ rg rh (component_connected G i) (component_connected H (e i))
      width small g h
    exact ⟨(sectionIso G i).symm.trans (u.trans (sectionIso H (e i)))⟩
  exact join_isos e (fun i ↦ Classical.choice (pieces i))

end LatinSquareBound.Recurrence

module

public import LatinSquareBound.StarWeight

/-! The star estimate on connected four-regular graphs. Exceptional stars
with a repeated column are excluded by applying the table on the other shore.
If every pair of meeting rows has at least three common neighbours then
meeting is transitive, contradicting connectedness and the degree count. -/

public section
namespace LatinSquareBound.Recurrence

open Finset
namespace Star

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

private def Meets (G : Bipartite L R) (x y : L) := ∃ i, G x i ∧ G y i

private def Large (G : Bipartite L R) [DecidableRel G] :=
  810 / 1000 * b^(Fintype.card L) < (Fintype.card (PerfectMatching G) : ℝ)

private theorem exceptional (reg : Regular G 4) (br : BregmanEstimate) (bad : Large G) (x : L) :
    ((∃ y, y ≠ x ∧ leftNeighbors G y = leftNeighbors G x) →
      ∀ y, Meets G x y → leftNeighbors G y = leftNeighbors G x) ∧
    ((∀ y, Meets G x y → 3 ≤ (leftNeighbors G y ∩ leftNeighbors G x).card) ∨
      ∃ i j, i ≠ j ∧ rightNeighbors G i = rightNeighbors G j) := by
  classical
  let f := (equivFinOfCardEq (reg.1 x)).symm
  let e : Fin 4 ↪ R := f.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i : Fin 4) : G x (e i) := mem_leftNeighbors.mp (f i).property
  have onto (i : R) (h : G x i) : ∃ j, e j = i := by
    obtain ⟨j, hj⟩ := f.surjective ⟨i,mem_leftNeighbors.mpr h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  have meet (y : L) : Meets G x y ↔ (mark G e y).Nonempty := by
    constructor
    · rintro ⟨i,hi,hy⟩
      obtain ⟨j,rfl⟩ := onto i hi
      exact ⟨j,mem_mark.mpr hy⟩
    · rintro ⟨i,h⟩
      exact ⟨e i, he i, mem_mark.mp h⟩
  have same (y : L) : leftNeighbors G y = leftNeighbors G x ↔ mark G e y = univ := by
    constructor
    · intro eq
      exact eq_univ_of_forall fun i ↦ mem_mark.mpr
        (mem_leftNeighbors.mp (eq.symm ▸ (mem_leftNeighbors.mpr (he i))))
    · intro eq
      symm
      apply eq_of_subset_of_card_le _ (by rw [reg.1, reg.1])
      intro i hi
      obtain ⟨j,rfl⟩ := onto i (mem_leftNeighbors.mp hi)
      exact mem_leftNeighbors.mpr (mem_mark.mp (by rw [eq]; exact mem_univ j : j ∈ mark G e y))
  let S := univ.filter fun y ↦ y ≠ x ∧ (mark G e y).Nonempty
  let ge (y z : L) := decide (rank (mark G e z) ≤ rank (mark G e y))
  let rows := S.toList.mergeSort ge
  let p := rows.map (mark G e)
  have mem (y : L) : y ∈ rows ↔ y ≠ x ∧ (mark G e y).Nonempty := by simp [rows,S]
  have nd : rows.Nodup := (List.mergeSort_perm S.toList ge).nodup_iff.mpr S.nodup_toList
  have sorted : p.Pairwise (fun y z ↦ rank z ≤ rank y) := by
    have hs : rows.Pairwise (fun y z ↦ ge y z = true) :=
      List.pairwise_mergeSort
        (by simp only [ge, decide_eq_true_eq]; exact fun _ _ _ h g ↦ g.trans h)
        (by simp only [ge, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ ↦ le_total _ _) _
    rw [show p = rows.map (mark G e) from rfl, List.pairwise_map]
    simpa only [ge, decide_eq_true_eq] using hs
  have ne : ∀ s ∈ p, s.Nonempty := by
    intro s hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hs
    exact ((mem y).mp hy).2
  have counts (i : Fin 4) : (p.map fun s ↦ if i ∈ s then (1 : ℕ) else 0).sum = 3 := by
    let T := rows.toFinset.filter fun y ↦ i ∈ mark G e y
    have h : T = (rightNeighbors G (e i)).erase x := by
      ext y
      simp only [T, mem_filter, List.mem_toFinset, mem, mem_erase, mem_rightNeighbors]
      exact ⟨fun ⟨⟨h,_⟩,hi⟩ ↦ ⟨h,mem_mark.mp hi⟩,
        fun ⟨h,hi⟩ ↦ ⟨⟨h, ⟨i,mem_mark.mpr hi⟩⟩, mem_mark.mpr hi⟩⟩
    have hc : T.card = 3 := by
      rw [h, card_erase_of_mem (mem_rightNeighbors.mpr (he i)), reg.2]
    unfold T at hc
    rw [card_filter, List.sum_toFinset _ nd] at hc
    simpa only [p, List.map_map, Function.comp_def] using hc
  obtain t | ⟨twins,other⟩ := certified p ne sorted counts
  · have cover : ∀ y i, G y (e i) → y ∈ x :: rows := by
      intro y i hy
      by_cases h : y = x
      · simp [h]
      · exact List.mem_cons_of_mem _ ((mem _).mpr ⟨h,⟨i,mem_mark.mpr hy⟩⟩)
    have nr : (x :: rows).Nodup := List.nodup_cons.mpr ⟨by simp [mem],nd⟩
    refine False.elim (bad.not_ge (apply_table reg br e _ nr cover ?_))
    simpa only [List.map_cons, List.length_cons, (same x).mp rfl, p, List.length_map] using t
  constructor
  · rintro ⟨y,hne,hy⟩ z hz
    by_cases h : z = x
    · rw [h]
    have my := (same _).mp hy
    have hy' := (mem y).mpr ⟨hne, by rw [my]; exact univ_nonempty⟩
    have hz' := (mem z).mpr ⟨h, (meet z).mp hz⟩
    exact (same z).mpr (twins (List.mem_map.mpr ⟨y,hy',my⟩)
      _ (List.mem_map.mpr ⟨z,hz',rfl⟩))
  · rcases other with all | ⟨i,j,hij,eq⟩
    · left
      intro y hy
      by_cases h : y = x
      · rw [h, inter_self, reg.1]
        decide
      have hmem := (mem y).mpr ⟨h,(meet y).mp hy⟩
      refine (all _ (List.mem_map.mpr ⟨y,hmem,rfl⟩)).trans ?_
      rw [← card_map (f := e)]
      apply card_le_card
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_leftNeighbors.mpr (mem_mark.mp hi),mem_leftNeighbors.mpr (he i)⟩
    · right
      refine ⟨e i, e j, e.injective.ne hij, ?_⟩
      ext y
      rw [mem_rightNeighbors, mem_rightNeighbors]
      by_cases h : y = x
      · rw [h]; exact iff_of_true (he i) (he j)
      by_cases h' : (mark G e y).Nonempty
      · have inP : mark G e y ∈ p := List.mem_map.mpr ⟨y,(mem y).mpr ⟨h,h'⟩,rfl⟩
        simpa only [mem_mark] using eq _ inP
      · exact iff_of_false (fun hi ↦ h' ⟨i,mem_mark.mpr hi⟩) (fun hj ↦ h' ⟨j,mem_mark.mpr hj⟩)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableRel G] in
private theorem propagate (conn : (asSimpleGraph G).Connected) (P : L → Prop)
    (x : L) (hp : P x) (next : ∀ y z, P y → Meets G y z → P z) (z : L) : P z := by
  let Q : L ⊕ R → Prop := Sum.elim P (fun i ↦ ∃ y, P y ∧ G y i)
  have step : ∀ a c, (asSimpleGraph G).Adj a c → Q a → Q c := by
    rintro (y|i) (w|j) h hs
    · cases h
    · exact ⟨y,hs,h⟩
    · obtain ⟨y,hy,hi⟩ := hs
      exact next y w hy ⟨i,hi,h⟩
    · cases h
  have reach (v : L ⊕ R) : Q v := by
    have path := conn (.inl x) v
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact hp
    | tail _ h ih => exact step _ _ h ih
  exact reach (.inl z)

omit [DecidableEq L] in
private theorem incidence (reg : Regular G 4) (large : 6 ≤ Fintype.card L) (x : L)
    (all : ∀ y, 3 ≤ (leftNeighbors G y ∩ leftNeighbors G x).card) : False := by
  let S := leftNeighbors G x
  have row (y : L) : (leftNeighbors G y ∩ S).card = ∑ i ∈ S, if G y i then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext i
    simp [and_comm]
  have total : ∑ y, (leftNeighbors G y ∩ S).card = 16 := by
    simp_rw [row]
    rw [sum_comm]
    simp only [← card_filter]
    change ∑ i ∈ S, (rightNeighbors G i).card = 16
    simp [reg.2, S, reg.1]
  have lower : ∑ _ : L, (3 : ℕ) ≤ ∑ y, (leftNeighbors G y ∩ S).card :=
    sum_le_sum fun y _ ↦ all y
  rw [total, sum_const, card_univ, smul_eq_mul] at lower
  omega

private theorem distinct (reg : Regular G 4) (br : BregmanEstimate)
    (conn : (asSimpleGraph G).Connected) (large : 6 ≤ Fintype.card L) (bad : Large G)
    {x y : L} (ne : y ≠ x) (eq : leftNeighbors G y = leftNeighbors G x) : False := by
  have dup := (exceptional reg br bad x).1 ⟨y,ne,eq⟩
  have all (w : L) : leftNeighbors G w = leftNeighbors G x := by
    refine propagate conn (fun z ↦ leftNeighbors G z = leftNeighbors G x) x rfl ?_ w
    rintro z u hz ⟨i,hi,hu⟩
    exact dup u ⟨i, mem_leftNeighbors.mp (hz ▸ mem_leftNeighbors.mpr hi), hu⟩
  apply incidence reg large x
  intro w
  rw [all w, inter_self, reg.1]
  decide

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableRel G] in
private theorem swap_conn (conn : (asSimpleGraph G).Connected) :
    (asSimpleGraph (fun i x ↦ G x i)).Connected := by
  let H := asSimpleGraph (fun i x ↦ G x i)
  have adj : ∀ a c, (asSimpleGraph G).Adj a c → H.Adj a.swap c.swap := by
    rintro (a|a) (c|c) h <;> exact h
  have path (a c : L ⊕ R) : H.Reachable a.swap c.swap := by
    have h := conn a c
    rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (adj _ _ step)
  obtain ⟨v⟩ := conn.nonempty
  have : Nonempty (R ⊕ L) := ⟨v.swap⟩
  refine ⟨fun a c ↦ ?_⟩
  simpa using path a.swap c.swap

private theorem no_large (reg : Regular G 4) (br : BregmanEstimate)
    (conn : (asSimpleGraph G).Connected) (large : 6 ≤ Fintype.card L) (bad : Large G) :
    False := by
  let H : Bipartite R L := fun i x ↦ G x i
  let _ : DecidableRel H := fun i x ↦ inferInstanceAs (Decidable (G x i))
  have hr : Regular H 4 := ⟨reg.2,reg.1⟩
  have size := regular_balanced (by decide : 0 < 4) reg
  have hb : Large H := by
    let tr : PerfectMatching G ≃ PerfectMatching H := {
      toFun := fun m ↦ ⟨m.val.symm, fun i ↦ by
        change G (m.val.symm i) i
        simpa using m.property (m.val.symm i)⟩
      invFun := fun m ↦ ⟨m.val.symm, fun x ↦ by
        have h : H (m.val.symm x) (m.val (m.val.symm x)) := m.property _
        rw [Equiv.apply_symm_apply] at h
        exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
    }
    unfold Large at *
    rwa [← Fintype.card_congr tr, ← size]
  have triples (y z : L) (h : Meets G y z) :
      3 ≤ (leftNeighbors G z ∩ leftNeighbors G y).card := by
    rcases (exceptional reg br bad y).2 with hy | ⟨i,j,ne,eq⟩
    · exact hy z h
    · exact False.elim (distinct hr br (swap_conn conn) (size ▸ large) hb ne eq)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by omega)
  apply incidence reg large x
  refine propagate conn (fun y ↦ 3 ≤ (leftNeighbors G y ∩ leftNeighbors G x).card)
    x (by rw [inter_self,reg.1]; decide) ?_
  intro y z hy meet
  have hz := triples y z meet
  let A := leftNeighbors G y ∩ leftNeighbors G x
  let B := leftNeighbors G z ∩ leftNeighbors G y
  have sub : A ∪ B ⊆ leftNeighbors G y := union_subset inter_subset_left inter_subset_right
  have hu := (card_le_card sub).trans_eq (reg.1 y)
  have hc := card_inter_add_card_union A B
  change 3 ≤ A.card at hy
  change 3 ≤ B.card at hz
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  exact triples x z ⟨i, mem_leftNeighbors.mp (mem_inter.mp ha).2,
    mem_leftNeighbors.mp (mem_inter.mp hb).1⟩

end Star
/-- A uniform permanent bound at all connected widths above five. -/
theorem star_bound {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (reg : Regular G 4)
    (conn : (asSimpleGraph G).Connected) (large : 6 ≤ Fintype.card L) (br : BregmanEstimate) :
    (Fintype.card (PerfectMatching G) : ℝ) ≤ 810 / 1000 * b^(Fintype.card L) :=
  le_of_not_gt (Star.no_large reg br conn large)

end LatinSquareBound.Recurrence

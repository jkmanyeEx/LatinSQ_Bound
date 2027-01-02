module

public import LatinSquareBound.StarTable

/-! Lift the finite table to a matching estimate by splitting actual perfect
matchings according to the preimages of four distinct columns. -/
public section
namespace LatinSquareBound.Recurrence.Star

open Finset LocalMatching

noncomputable def weight (d : ℕ) : ℝ := coeff d / (1000 : ℝ)

private theorem weight_le (d : ℕ) : weight d ≤ 1 := by
  unfold weight
  have hd : coeff d ≤ 1000 := by
    unfold coeff
    split <;> decide
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr (by norm_cast)

private theorem degree (d : ℕ) (pos : 0 < d) (le : d ≤ 4) :
    (d.factorial : ℝ) ^ (1 / d : ℝ) ≤ b * weight (4-d) := by
  have hb := b_pos
  have hw : ∀ k, 0 ≤ weight k := fun k ↦ by unfold weight; positivity
  interval_cases d
  · apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hb.le (hw _))
    rw [mul_pow, b_fourth]
    norm_num [weight, coeff]
  · apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hb.le (hw _))
    rw [mul_pow, b_fourth, ← Real.rpow_mul_natCast (by positivity)]
    norm_num [weight, coeff, Nat.factorial]
  · apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (mul_nonneg hb.le (hw _))
    rw [mul_pow, show b^12 = 24^3 by rw [show 12 = 4*3 by rfl, pow_mul, b_fourth],
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num [weight, coeff, Nat.factorial]
  · norm_num [weight, coeff, Nat.factorial, b]

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
@[expose] def mark (G : Bipartite L R) [DecidableRel G] (e : Fin 4 ↪ R) (x : L) : Mask :=
  univ.filter fun i ↦ G x (e i)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
@[simp] theorem mem_mark {x : L} {e : Fin 4 ↪ R} {i : Fin 4} :
    i ∈ mark G e x ↔ G x (e i) := by simp [mark]

private theorem fixed (reg : Regular G 4) (br : BregmanEstimate)
    (e : Fin 4 ↪ R) (E : Finset (PerfectMatching G)) (A : Finset L)
    (agree : ∀ m ∈ E, ∀ n ∈ E, ∀ i, m.val.symm (e i) = n.val.symm (e i))
    (avoid : ∀ x ∈ A, ∀ m ∈ E, ∀ i, m.val.symm (e i) ≠ x) :
    (E.card : ℝ) ≤ b^(Fintype.card L-4) * ∏ x ∈ A, weight (mark G e x).card := by
  classical
  have hb := b_pos
  have hw : ∀ k, 0 ≤ weight k := fun k ↦ by unfold weight; positivity
  by_cases emp : E = ∅
  · rw [emp, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ hw _)
  obtain ⟨m₀, h₀⟩ := nonempty_iff_ne_empty.mpr emp
  let I := univ.map (e.trans m₀.val.symm.toEmbedding)
  let J := univ.map e
  let X := univ \ I
  let Y := univ \ J
  have inI (x : L) : x ∈ I ↔ ∃ i, m₀.val.symm (e i) = x := by simp [I]
  have inJ (y : R) : y ∈ J ↔ ∃ i, e i = y := by simp [J]
  have inX (x : L) : x ∈ X ↔ x ∉ I := by simp [X]
  have inY (y : R) : y ∈ Y ↔ y ∉ J := by simp [Y]
  have cross (m : E) (x : L) : x ∈ X ↔ m.val.val x ∈ Y := by
    rw [inX, inY, inI, inJ]
    simp only [agree m₀ h₀ m.val m.property, Equiv.symm_apply_eq]
  let minor (m : E) : Matching G X Y :=
    ⟨m.val.val.subtypeEquiv (cross m), fun x ↦ m.val.property x.val⟩
  have inj : Function.Injective minor := by
    intro m n eq
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases h : x ∈ X
    · exact congrArg (fun k : Matching G X Y ↦ (k.val ⟨x,h⟩).val) eq
    · obtain ⟨i,rfl⟩ := (inI x).mp (by simpa only [inX, not_not] using h)
      exact ((m.val.val.symm_apply_eq).mp
        (agree _ m.property _ h₀ i)).symm.trans
          ((n.val.val.symm_apply_eq).mp (agree _ n.property _ h₀ i))
  have eqcard (x : X) :
      (leftNeighbors (induced G X Y) x).card + (mark G e x.val).card = 4 := by
    have h1 : (leftNeighbors (induced G X Y) x).card = (leftNeighbors G x.val \ J).card := by
      apply card_bij (fun y _ ↦ y.val)
      · intro y hy
        exact mem_sdiff.mpr ⟨mem_leftNeighbors.mpr ((mem_leftNeighbors (G := induced G X Y)).mp hy),
          (inY y.val).mp y.property⟩
      · exact fun _ _ _ _ h ↦ Subtype.ext h
      · intro y hy
        obtain ⟨hy, h⟩ := mem_sdiff.mp hy
        exact ⟨⟨y, (inY y).mpr h⟩, mem_leftNeighbors.mpr ((mem_leftNeighbors (G := G)).mp hy), rfl⟩
    have h2 : (mark G e x.val).card = (leftNeighbors G x.val ∩ J).card := by
      apply card_bij (fun i _ ↦ e i)
      · intro i hi
        exact mem_inter.mpr ⟨mem_leftNeighbors.mpr (mem_mark.mp hi), (inJ _).mpr ⟨i,rfl⟩⟩
      · exact fun _ _ _ _ h ↦ e.injective h
      · intro y hy
        obtain ⟨hy, h⟩ := mem_inter.mp hy
        obtain ⟨i,rfl⟩ := (inJ _).mp h
        exact ⟨i,mem_mark.mpr (mem_leftNeighbors.mp hy),rfl⟩
    rw [h1, h2, card_sdiff_add_card_inter, reg.1]
  have sub : A ⊆ X := by
    intro x hx
    rw [inX, inI]
    exact fun ⟨i,h⟩ ↦ avoid _ hx _ h₀ i h
  let w (x : L) := weight (mark G e x).card
  calc
    _ ≤ (Fintype.card (Matching G X Y) : ℝ) := by
      exact_mod_cast (show E.card ≤ _ by
        rw [← Fintype.card_coe E]
        exact Fintype.card_le_of_injective _ inj)
    _ ≤ _ := br (induced G X Y)
    _ ≤ ∏ x : X, b * (if x.val ∈ A then w x.val else 1) := by
      apply prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro x _
      have h := eqcard x
      have hp := card_pos.mpr (show (leftNeighbors (induced G X Y) x).Nonempty from
        ⟨(minor ⟨m₀,h₀⟩).val x, mem_leftNeighbors.mpr ((minor ⟨m₀,h₀⟩).property x)⟩)
      refine (degree _ hp (by omega)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hb.le
      rw [show 4 - (leftNeighbors (induced G X Y) x).card = (mark G e x.val).card by omega]
      split
      · exact le_rfl
      · exact weight_le _
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe,
        show X.card = Fintype.card L - 4 by simp [X, I, card_sdiff_of_subset],
        ← prod_subtype X (fun _ ↦ Iff.rfl) (fun x ↦ if x ∈ A then w x else 1),
        ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]

/-- The set E records the matchings along a path through the table. Used
columns agree across E, each unused column still has a row in the suffix, and
A records rows already kept in the minor. -/
private theorem gather (reg : Regular G 4) (br : BregmanEstimate)
    (e : Fin 4 ↪ R) (rows : List L) (E : Finset (PerfectMatching G)) (A : Finset L) (u : Mask)
    (nd : rows.Nodup)
    (agree : ∀ m ∈ E, ∀ n ∈ E, ∀ i ∈ u, m.val.symm (e i) = n.val.symm (e i))
    (live : ∀ m ∈ E, ∀ i, m.val.symm (e i) ∈ rows ↔ i ∉ u)
    (avoid : ∀ x ∈ A, x ∉ rows ∧ ∀ m ∈ E, ∀ i, m.val.symm (e i) ≠ x) :
    (E.card : ℝ) * 1000^rows.length ≤ b^(Fintype.card L-4) *
      (∏ x ∈ A, weight (mark G e x).card) * score (rows.map (mark G e)) u := by
  classical
  induction rows generalizing E A u with
  | nil =>
    by_cases emp : E = ∅
    · simp [emp]
      exact mul_nonneg (mul_nonneg (pow_nonneg b_pos.le _)
        (prod_nonneg fun _ _ ↦ by unfold weight; positivity)) (by positivity)
    obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr emp
    have full : u = univ := eq_univ_of_forall fun i ↦ by
      by_contra h
      exact List.not_mem_nil ((live _ hm i).mpr h)
    simpa [score, full] using fixed reg br e E A
      (fun a ha c hc i ↦ agree a ha c hc i (by simp [full])) (fun x hx ↦ (avoid _ hx).2)
  | cons x rows ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have xa : x ∉ A := fun hx ↦ (avoid _ hx).1 (List.mem_cons_self ..)
    let D := E.filter fun m ↦ ∀ i, m.val.symm (e i) ≠ x
    let J := mark G e x \ u
    let F (i : Fin 4) := E.filter fun m ↦ m.val.symm (e i) = x
    have cover : E ⊆ D ∪ J.biUnion F := by
      intro m hm
      apply mem_union.mpr
      by_cases h : ∀ i, m.val.symm (e i) ≠ x
      · exact Or.inl (mem_filter.mpr ⟨hm,h⟩)
      push Not at h
      obtain ⟨i,hi⟩ := h
      have adj : G x (e i) := by rw [m.val.symm_apply_eq.mp hi]; exact m.property x
      have nu := (live _ hm i).mp (by simp [hi])
      exact Or.inr (mem_biUnion.mpr
        ⟨i, mem_sdiff.mpr ⟨mem_mark.mpr adj,nu⟩, mem_filter.mpr ⟨hm,hi⟩⟩)
    have card : E.card ≤ D.card + ∑ i ∈ J, (F i).card :=
      (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
    have drop := ih D (insert x A) u nd
      (fun m hm n hn ↦ agree m (mem_filter.mp hm).1 n (mem_filter.mp hn).1)
      (by
        intro m hm i
        obtain ⟨hm,hi⟩ := mem_filter.mp hm
        simpa only [List.mem_cons, hi i, false_or] using live m hm i)
      (by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨fresh, fun m hm ↦ (mem_filter.mp hm).2⟩
        · exact ⟨fun h ↦ (avoid _ hz).1 (List.mem_cons_of_mem _ h),
            fun m hm ↦ (avoid _ hz).2 _ (mem_filter.mp hm).1⟩)
    have pick (i : Fin 4) (hi : i ∈ J) := ih (F i) A (insert i u) nd
      (by
        intro m hm n hn j hj
        obtain ⟨hm,hx⟩ := mem_filter.mp hm
        obtain ⟨hn,hy⟩ := mem_filter.mp hn
        rcases mem_insert.mp hj with rfl|hj
        · exact hx.trans hy.symm
        · exact agree _ hm _ hn j hj)
      (by
        intro m hm j
        obtain ⟨hm,hx⟩ := mem_filter.mp hm
        have eq : m.val.symm (e j) = x ↔ j = i := by
          rw [← hx, m.val.symm.injective.eq_iff, e.injective.eq_iff]
        by_cases h : j = i
        · subst j
          simp [hx, fresh]
        · simpa [eq, h] using live m hm j)
      (fun z hz ↦ ⟨fun h ↦ (avoid _ hz).1 (List.mem_cons_of_mem _ h),
        fun m hm ↦ (avoid _ hz).2 _ (mem_filter.mp hm).1⟩)
    rw [prod_insert xa] at drop
    let K := b^(Fintype.card L-4) * (∏ z ∈ A, weight (mark G e z).card)
    have d : (D.card : ℝ) * 1000^(rows.length+1) ≤ K *
        (coeff (mark G e x).card * (score (rows.map (mark G e)) u : ℝ)) := by
      rw [pow_succ, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right drop (show (0 : ℝ) ≤ 1000 by norm_num)).trans ?_
      unfold K
      rw [weight]
      exact le_of_eq (by ring)
    have p : (∑ i ∈ J, ((F i).card : ℝ)) * 1000^(rows.length+1) ≤
        K * ∑ i ∈ J, 1000 * (score (rows.map (mark G e)) (insert i u) : ℝ) := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro i hi
      rw [pow_succ, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (pick i hi)
        (show (0 : ℝ) ≤ 1000 by norm_num)).trans ?_
      unfold K
      exact le_of_eq (by ring)
    have cr : (E.card : ℝ) ≤ D.card + ∑ i ∈ J, ((F i).card : ℝ) := by exact_mod_cast card
    rw [List.length_cons, List.map_cons, score]
    push_cast
    refine (mul_le_mul_of_nonneg_right cr (by positivity)).trans ?_
    rw [add_mul, mul_add]
    exact add_le_add d p

/-- The table can be used with any list of distinct rows covering all
neighbours of the selected columns. -/
theorem apply_table (reg : Regular G 4) (br : BregmanEstimate)
    (e : Fin 4 ↪ R) (rows : List L) (nd : rows.Nodup)
    (cover : ∀ x i, G x (e i) → x ∈ rows)
    (tab : 100 * score (rows.map (mark G e)) ∅ ≤ 81 * 24 * 1000^rows.length) :
    (Fintype.card (PerfectMatching G) : ℝ) ≤ 810 / 1000 * b^(Fintype.card L) := by
  have hw := gather reg br e rows univ ∅ ∅ nd (by simp)
    (fun m _ i ↦ by
       have h := m.property (m.val.symm (e i))
       rw [Equiv.apply_symm_apply] at h
       simpa using cover _ i h) (by simp)
  rw [card_univ, prod_empty, mul_one] at hw
  have num : 100 * (score (rows.map (mark G e)) ∅ : ℝ) ≤ 81 * 24 * 1000^rows.length := by
    exact_mod_cast tab
  have size : 4 ≤ Fintype.card L := by
    rw [regular_balanced (by decide : 0 < 4) reg]
    simpa using Fintype.card_le_of_injective e e.injective
  have eq : b^(Fintype.card L) = b^(Fintype.card L-4) * 24 := by
    rw [← b_fourth, ← pow_add, Nat.sub_add_cancel size]
  have h₁ := mul_le_mul_of_nonneg_left num (pow_nonneg b_pos.le (Fintype.card L-4))
  rw [eq]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 1000^rows.length by positivity)
  linarith only [hw,h₁]

end LatinSquareBound.Recurrence.Star

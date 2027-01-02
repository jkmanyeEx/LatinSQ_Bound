module

public import LatinSquareBound.Events

/-! Remove a balanced piece and the exterior endpoints of its forced edges. The
matching on the remaining graph, together with an internal permutation, determines
the full matching. The two-edge cut also leaves two degree defects. -/

public section
namespace LatinSquareBound.Recurrence.Mass
open Finset LocalMatching

variable {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {G : Bipartite L R} [DecidableRel G] {B : Block L R}

omit [DecidableEq L] [Fintype L] in
theorem exit_iff {m : PerfectMatching G} (surv : Survives m B) {x : L} :
    x ∈ exits G B ↔ x ∈ B.1 ∧ m.val x ∉ B.2 := by
  rw [exits, mem_filter]
  refine and_congr_right fun hx ↦ ⟨?_, fun h ↦ ⟨_, h, m.property x⟩⟩
  rintro ⟨y, hy, e⟩
  rwa [surv.1 x hx y hy e]

omit [Fintype L] [Fintype R] [DecidableRel G] [DecidableEq L] in
private theorem stable (p : Equiv.Perm L) (S : Finset L) (sub : ∀ x ∈ S, p x ∈ S) :
    ∀ x, x ∈ S ↔ p x ∈ S := by
  have h : S.map p.toEmbedding = S :=
    eq_of_subset_of_card_le (by
      rintro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact sub x hx) (by rw [card_map])
  exact fun x ↦ ⟨sub x, fun hx ↦ by
    have hm : p x ∈ S.map p.toEmbedding := by rwa [h]
    simpa [mem_map_equiv] using hm⟩

private theorem deficit_two (reg : Regular G 4)
    (m : PerfectMatching G) (surv : Survives m B)
    (one : (exits G B).card = 1)
    (X : Finset L) (sub : B.1 ⊆ X) (sz : X.card = B.1.card + 1) :
    2 ≤ deficit G Xᶜ (X.map m.val.toEmbedding)ᶜ := by
  obtain ⟨x, hx⟩ := card_eq_one.mp one
  have he : x ∈ exits G B := by simp [hx]
  obtain ⟨xin, yout⟩ := (exit_iff surv).mp he
  let y := m.val x
  let Z := rightNeighbors G y
  have bound : Z ⊆ (Z \ X) ∪ insert x (X \ B.1) := by
    intro z hz
    by_cases zx : z ∈ X
    · apply mem_union_right
      by_cases zb : z ∈ B.1
      · exact mem_insert.mpr (Or.inl
          (m.val.injective (surv.1 z zb y yout (mem_rightNeighbors.mp hz))))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨zx, zb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, zx⟩)
  have low : 2 ≤ (Z \ X).card := by
    have h1 := (card_le_card bound).trans (card_union_le _ _)
    have h2 := card_insert_le x (X \ B.1)
    have h3 := card_sdiff_of_subset sub
    have h4 : Z.card = 4 := reg.2 y
    omega
  let d (z) := (leftNeighbors G z \ (X.map m.val.toEmbedding)ᶜ).card
  have each (z) (hz : z ∈ Z \ X) : 1 ≤ d z := by
    refine card_pos.mpr ⟨y, mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact mem_leftNeighbors.mpr (mem_rightNeighbors.mp (mem_sdiff.mp hz).1)
    · simpa [y, mem_map_equiv] using sub xin
  calc
    2 ≤ (Z \ X).card := low
    _ = ∑ _ ∈ Z \ X, 1 := by simp
    _ ≤ ∑ z ∈ Z \ X, d z := sum_le_sum each
    _ ≤ ∑ z ∈ Xᶜ, d z := sum_le_sum_of_subset
      (fun _ hz ↦ mem_compl.mpr (mem_sdiff.mp hz).2)

private theorem restrict_count (m : PerfectMatching G) (T X : Finset L)
    (onT : ∀ u ∈ forced G B, ∀ x ∈ T, m.val.symm (u.val x) ∈ T)
    (TX : T ⊆ X) (agree : ∀ u ∈ forced G B, ∀ x ∈ X, x ∉ T → u.val x = m.val x) :
    (forced G B).card ≤ T.card.factorial *
      Fintype.card (Matching G Xᶜ (X.map m.val.toEmbedding)ᶜ) := by
  let Y := X.map m.val.toEmbedding
  let E := forced G B
  let p (u : E) := u.val.val.trans m.val.symm
  have t (u : E) : ∀ x, x ∈ T ↔ p u x ∈ T :=
    stable (p u) T (onT u.val u.property)
  have x (u : E) : ∀ v, v ∈ X ↔ p u v ∈ X := by
    refine stable (p u) X fun v hv ↦ ?_
    by_cases h : v ∈ T
    · exact TX ((t u _).mp h)
    · simpa [p, agree _ u.property v hv h] using hv
  have cut (u : E) : ∀ v, v ∈ Xᶜ ↔ u.val.val v ∈ Yᶜ := by
    intro v
    simpa [Y, mem_map_equiv, p] using not_congr (x u v)
  let code (u : E) : Equiv.Perm T × Matching G Xᶜ Yᶜ :=
    ⟨(p u).subtypeEquiv (t u), u.val.val.subtypeEquiv (cut u),
      fun v ↦ u.val.property v.val⟩
  have inj : Function.Injective code := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    by_cases hz : z ∈ T
    · apply m.val.symm.injective
      exact congrArg (fun q : Equiv.Perm T × Matching G Xᶜ Yᶜ ↦ (q.1 ⟨z, hz⟩).val) h
    by_cases hx : z ∈ X
    · exact (agree _ u.property z hx hz).trans (agree _ v.property z hx hz).symm
    · exact congrArg (fun q : Equiv.Perm T × Matching G Xᶜ Yᶜ ↦
        (q.2.val ⟨z, mem_compl.mpr hx⟩).val) h
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe] using
    Fintype.card_le_of_injective _ inj

theorem delete_bound (reg : Regular G 4) (br : BregmanEstimate) (h : Eligible G B) :
    let w := B.1.card
    let k := (exits G B).card
    ((forced G B).card : ℝ) ≤
      ((w-k).factorial : ℝ) * (b^(Fintype.card L - (w+k)) *
        (5/6 : ℝ)^(if k = 1 then 2 else 0)) := by
  obtain ⟨m, surv⟩ := h.2.2.2
  let T := B.1 \ exits G B
  let X := B.1 ∪ B.2.map m.val.symm.toEmbedding
  let Y := X.map m.val.toEmbedding
  have tx : T ⊆ X := fun _ hx ↦ mem_union_left _ (mem_sdiff.mp hx).1
  have x (z) : z ∈ X ↔ z ∈ B.1 ∨ m.val z ∈ B.2 := by simp [X, mem_map_equiv]
  have te (u : PerfectMatching G) (hu : Survives u B) (z) :
      z ∈ T ↔ z ∈ B.1 ∧ u.val z ∈ B.2 := by simp [T, exit_iff hu]; tauto
  have teq : T = B.1 ∩ B.2.map m.val.symm.toEmbedding := by
    ext z
    simp [te m surv, mem_map_equiv]
  have tcard : T.card = B.1.card - (exits G B).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have xcard : X.card = B.1.card + (exits G B).card := by
    have card := card_union_add_card_inter B.1 (B.2.map m.val.symm.toEmbedding)
    rw [← teq, card_map, ← h.1] at card
    have le : (exits G B).card ≤ B.1.card := card_filter_le _ _
    change X.card + T.card = _ at card
    omega
  have keep (u) (hu : u ∈ forced G B) (z) (hz : z ∈ T) : m.val.symm (u.val z) ∈ T := by
    obtain ⟨hz', uz⟩ := (te u (mem_forced.mp hu) z).mp hz
    refine (te m surv _).mpr ⟨?_, by simpa using uz⟩
    by_contra he
    have edge : G (m.val.symm (u.val z)) (u.val z) := by
      simpa using m.property (m.val.symm (u.val z))
    have e := u.val.injective ((mem_forced.mp hu).2 _ uz _ he edge)
    exact he (e.symm ▸ hz')
  have fixed (u) (hu : u ∈ forced G B) (z) (hz : z ∈ X) (ht : z ∉ T) :
      u.val z = m.val z := by
    rcases (x z).mp hz with hb | hy
    · have hout := fun q ↦ ht ((te m surv z).mpr ⟨hb, q⟩)
      exact (mem_forced.mp hu).1 z hb _ hout (m.property z)
    · have hout := fun q ↦ ht ((te m surv z).mpr ⟨q, hy⟩)
      exact (mem_forced.mp hu).2 _ hy z hout (m.property z)
  have d : (if (exits G B).card = 1 then 2 else 0) ≤ deficit G Xᶜ Yᶜ := by
    split
    · rename_i one
      exact deficit_two reg m surv one X subset_union_left (by rw [xcard, one])
    · exact Nat.zero_le _
  have bound := restrict_count m T X keep tx fixed
  rw [tcard] at bound
  dsimp only
  apply (Nat.cast_le (α := ℝ) |>.mpr bound).trans
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (matching_bound br reg Xᶜ Yᶜ).trans ?_
  rw [card_compl, xcard]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) d)
    (pow_nonneg b_pos.le _)

end LatinSquareBound.Recurrence.Mass

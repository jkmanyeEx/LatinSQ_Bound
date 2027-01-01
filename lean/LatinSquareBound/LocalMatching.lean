module

public import LatinSquareBound.Bounds

public section

namespace LatinSquareBound

open Finset

/-- Brégman's permanent inequality in its row-degree form. -/
@[expose] def BregmanEstimate : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (H : Bipartite L R) [DecidableRel H],
    (Fintype.card (PerfectMatching H) : ℝ) ≤
      ∏ x, (((leftNeighbors H x).card.factorial : ℝ) ^
        (1 / (leftNeighbors H x).card : ℝ))

namespace LocalMatching

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {G : Bipartite L R} [DecidableRel G]

abbrev induced (G : Bipartite L R) (X : Finset L) (Y : Finset R) : Bipartite X Y :=
  fun x y => G x.val y.val

instance (X : Finset L) (Y : Finset R) : DecidableRel (induced G X Y) :=
  fun x y => inferInstanceAs (Decidable (G x.val y.val))

abbrev Matching (G : Bipartite L R) (X : Finset L) (Y : Finset R) :=
  PerfectMatching (induced G X Y)

private def restrictMatching {X A : Finset L} {Y B : Finset R} (m : Matching G X Y)
    (h : ∀ x : X, x.val ∈ A ↔ (m.val x).val ∈ B) : Matching G (X \ A) (Y \ B) := by
  refine ⟨{
    toFun := fun x =>
      let x' : X := ⟨x, (mem_sdiff.mp x.property).1⟩
      ⟨m.val x', mem_sdiff.mpr ⟨(m.val x').property, fun hy =>
        (mem_sdiff.mp x.property).2 ((h x').mpr hy)⟩⟩
    invFun := fun y =>
      let y' : Y := ⟨y, (mem_sdiff.mp y.property).1⟩
      ⟨m.val.symm y', mem_sdiff.mpr ⟨(m.val.symm y').property, fun hx =>
        (mem_sdiff.mp y.property).2 (by simpa using (h (m.val.symm y')).mp hx)⟩⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
  }, fun x => m.property ⟨x, (mem_sdiff.mp x.property).1⟩⟩

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableRel G] in
theorem cross_of_image {X A : Finset L} {Y B : Finset R} (m : Matching G X Y)
    (sub : A ⊆ X) (size : A.card = B.card)
    (image : ∀ x : X, x.val ∈ A → (m.val x).val ∈ B) :
    ∀ x : X, x.val ∈ A ↔ (m.val x).val ∈ B := by
  let toX (x : A) : X := ⟨x, sub x.property⟩
  let f (x : A) : B := ⟨m.val (toX x), image (toX x) x.property⟩
  have injective : Function.Injective f := by
    intro x y h
    have eq : toX x = toX y := m.val.injective (Subtype.ext (congrArg (fun z : B => z.val) h))
    exact Subtype.ext (congrArg (fun z : X => z.val) eq)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injective, by simpa only [Fintype.card_coe] using size⟩).2
  intro x
  refine ⟨image x, fun hy => ?_⟩
  obtain ⟨z, hz⟩ := onto ⟨(m.val x).val, hy⟩
  have : toX z = x := m.val.injective (Subtype.ext (congrArg (fun y : B => y.val) hz))
  rw [← this]
  exact z.property

omit [Fintype L] [Fintype R] in
theorem card_le_restrict {X A : Finset L} {Y B : Finset R}
    (E : Finset (Matching G X Y))
    (cross : ∀ m ∈ E, ∀ x : X, x.val ∈ A ↔ (m.val x).val ∈ B)
    (agree : ∀ m ∈ E, ∀ n ∈ E, ∀ x : X, x.val ∈ A → m.val x = n.val x) :
    E.card ≤ Fintype.card (Matching G (X \ A) (Y \ B)) := by
  rw [← Fintype.card_coe E]
  refine Fintype.card_le_of_injective (fun m : E => restrictMatching m.val (cross _ m.property)) ?_
  intro m n eq
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : x.val ∈ A
  · exact agree _ m.property _ n.property x hx
  · let u : ↥(X \ A) := ⟨x, mem_sdiff.mpr ⟨x.property, hx⟩⟩
    exact Subtype.ext (congrArg (fun e : Matching G (X \ A) (Y \ B) => (e.val u).val) eq)

@[expose] def deficit (G : Bipartite L R) [DecidableRel G] (X : Finset L) (Y : Finset R) : ℕ :=
  ∑ x ∈ X, (leftNeighbors G x \ Y).card

private theorem b_lower : (221 / 100 : ℝ) < b := by
  apply lt_of_pow_lt_pow_left₀ 4 b_pos.le
  rw [b_fourth]
  norm_num

private theorem degree_factor (d : ℕ) (hd : d ≤ 4) :
    (d.factorial : ℝ) ^ (1 / d : ℝ) ≤ b * (5/6 : ℝ)^(4-d) := by
  have hb := b_pos
  interval_cases d
  · norm_num
    linarith [b_lower]
  · norm_num
    linarith [b_lower]
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    change ((2 : ℝ) ^ (1/2 : ℝ)) ^ (2 : ℕ) ≤ (b * (5/6 : ℝ)^2)^2
    have root : ((2 : ℝ) ^ (1/2 : ℝ)) ^ (2 : ℕ) = 2 := by
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    rw [root]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 221 / 100 * (5/6)^2)
      (mul_le_mul_of_nonneg_right b_lower.le (show (0 : ℝ) ≤ (5/6)^2 by norm_num)) 2
    exact (show (2 : ℝ) ≤ (221 / 100 * (5/6)^2)^2 by norm_num).trans this
  · apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    change ((6 : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) ≤ (b * (5/6 : ℝ)^1)^3
    have root : ((6 : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = 6 := by
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (6 : ℝ))]
      norm_num
    rw [root]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 221 / 100 * (5/6)^1)
      (mul_le_mul_of_nonneg_right b_lower.le (show (0 : ℝ) ≤ (5/6)^1 by norm_num)) 3
    exact (show (6 : ℝ) ≤ (221 / 100 * (5/6)^1)^3 by norm_num).trans this
  · norm_num [b]

theorem matching_bound (bregman : BregmanEstimate) (regular : Regular G 4)
    (X : Finset L) (Y : Finset R) :
    (Fintype.card (Matching G X Y) : ℝ) ≤ b^X.card * (5/6 : ℝ)^(deficit G X Y) := by
  classical
  have card_neighbors (x : X) :
      (leftNeighbors (induced G X Y) x).card = (leftNeighbors G x ∩ Y).card := by
    apply card_bij (fun y _ => y.val)
    · intro y hy
      exact mem_inter.mpr ⟨mem_leftNeighbors.mpr
        ((mem_leftNeighbors (G := induced G X Y)).mp hy), y.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (mem_inter.mp hy).2⟩,
        (mem_leftNeighbors (G := induced G X Y)).mpr
          ((mem_leftNeighbors (G := G) (x := x.val) (y := y)).mp (mem_inter.mp hy).1), rfl⟩
  have degree_loss (x : X) :
      4 - (leftNeighbors (induced G X Y) x).card = (leftNeighbors G x \ Y).card := by
    rw [card_neighbors, ← regular.1 x.val]
    have := card_sdiff_add_card_inter (leftNeighbors G x) Y
    omega
  calc
    _ ≤ _ := bregman (induced G X Y)
    _ ≤ ∏ x : X, b * (5/6 : ℝ)^((leftNeighbors G x.val \ Y).card) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro x _
      rw [← degree_loss x]
      exact degree_factor _ (by rw [card_neighbors, ← regular.1 x.val]; exact card_le_card inter_subset_left)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, card_univ,
        Fintype.card_coe, deficit]
      have attached : X.attach = (univ : Finset X) :=
        eq_univ_of_forall fun x => mem_attach X x
      rw [← attached]
      exact congrArg (fun d : ℕ => b^X.card * (5/6 : ℝ)^d)
        (X.sum_attach (fun x : L => (leftNeighbors G x \ Y).card))

private theorem count_edges (X : Finset L) (Y : Finset R) :
    (∑ x ∈ X, (leftNeighbors G x ∩ Y).card) =
      ∑ y ∈ Y, (rightNeighbors G y ∩ X).card := by
  classical
  have l (x : L) : (leftNeighbors G x ∩ Y).card = ∑ y ∈ Y, if G x y then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    ext y
    simp [and_comm]
  have r (y : R) : (rightNeighbors G y ∩ X).card = ∑ x ∈ X, if G x y then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [l, r]
  exact Finset.sum_comm

private theorem deficit_sdiff {X A : Finset L} {Y B : Finset R} (hA : A ⊆ X) (hB : B ⊆ Y)
    (hclear : ∀ x ∈ A, leftNeighbors G x ⊆ Y) :
    deficit G (X \ A) (Y \ B) =
      deficit G X Y + ∑ y ∈ B, (rightNeighbors G y ∩ (X \ A)).card := by
  classical
  have split (x : L) : leftNeighbors G x \ (Y \ B) =
      (leftNeighbors G x \ Y) ∪ (leftNeighbors G x ∩ B) := by
    ext y
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have disj (x : L) : Disjoint (leftNeighbors G x \ Y) (leftNeighbors G x ∩ B) :=
    disjoint_left.mpr fun y hy e => (mem_sdiff.mp hy).2 (hB (mem_inter.mp e).2)
  have zero : (∑ x ∈ A, (leftNeighbors G x \ Y).card) = 0 :=
    sum_eq_zero fun x hx => by simp [sdiff_eq_empty_iff_subset.mpr (hclear x hx)]
  have remove : (∑ x ∈ X \ A, (leftNeighbors G x \ Y).card) = deficit G X Y := by
    simpa [zero, deficit] using (Finset.sum_sdiff (f := fun x => (leftNeighbors G x \ Y).card) hA)
  unfold deficit at ⊢
  simp_rw [split, card_union_of_disjoint (disj _)]
  rw [sum_add_distrib, remove, count_edges, deficit]

/-- A block labeled by its three core vertices and their three exterior neighbors on each side. -/
structure LabeledBlock (G : Bipartite L R) where
  left : Fin 3 ↪ L
  right : Fin 3 ↪ R
  exteriorLeft : Fin 3 ↪ L
  exteriorRight : Fin 3 ↪ R
  left_disjoint : Disjoint (univ.map left) (univ.map exteriorLeft)
  right_disjoint : Disjoint (univ.map right) (univ.map exteriorRight)
  left_star : ∀ i y, G (left i) y ↔ y ∈ univ.map right ∨ y = exteriorRight i
  right_star : ∀ x j, G x (right j) ↔ x ∈ univ.map left ∨ x = exteriorLeft j

namespace LabeledBlock

variable (C : LabeledBlock G)

abbrev coreLeft := univ.map C.left
abbrev coreRight := univ.map C.right

@[expose] def zoneLeft := C.coreLeft ∪ univ.map C.exteriorLeft
@[expose] def zoneRight := C.coreRight ∪ univ.map C.exteriorRight

structure Intact (X : Finset L) (Y : Finset R) : Prop where
  left_live : C.zoneLeft ⊆ X
  right_live : C.zoneRight ⊆ Y
  left_degree : ∀ x ∈ C.zoneLeft, leftNeighbors G x ⊆ Y
  right_degree : ∀ y ∈ C.zoneRight, rightNeighbors G y ⊆ X

structure Separated (D : LabeledBlock G) : Prop where
  left_disjoint : Disjoint C.zoneLeft D.zoneLeft
  right_disjoint : Disjoint C.zoneRight D.zoneRight
  left_clear : ∀ x ∈ C.zoneLeft, ∀ y ∈ D.zoneRight, ¬ G x y
  right_clear : ∀ x ∈ D.zoneLeft, ∀ y ∈ C.zoneRight, ¬ G x y

private theorem Intact.delete {C D : LabeledBlock G} {X A : Finset L} {Y B : Finset R}
    (active : D.Intact X Y) (sep : C.Separated D)
    (subA : A ⊆ C.zoneLeft) (subB : B ⊆ C.zoneRight) :
    D.Intact (X \ A) (Y \ B) := by
  exact ⟨
    fun x hx => mem_sdiff.mpr ⟨active.left_live hx,
      fun ha => disjoint_left.mp sep.left_disjoint (subA ha) hx⟩,
    fun y hy => mem_sdiff.mpr ⟨active.right_live hy,
      fun hb => disjoint_left.mp sep.right_disjoint (subB hb) hy⟩,
    fun x hx y hy => mem_sdiff.mpr ⟨active.left_degree x hx hy,
      fun hb => sep.right_clear x hx y (subB hb) (mem_leftNeighbors.mp hy)⟩,
    fun y hy x hx => mem_sdiff.mpr ⟨active.right_degree y hy hx,
      fun ha => sep.left_clear x (subA ha) y hy (mem_rightNeighbors.mp hx)⟩⟩

private def leftVertex {X : Finset L} {Y : Finset R} (live : C.Intact X Y) (i : Fin 3) : X :=
  ⟨C.left i, live.left_live (mem_union_left _ (mem_map_of_mem _ (mem_univ _)))⟩

private def exteriorLeftVertex {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (j : Fin 3) : X :=
  ⟨C.exteriorLeft j, live.left_live (mem_union_right _ (mem_map_of_mem _ (mem_univ _)))⟩

private def rightVertex {X : Finset L} {Y : Finset R} (live : C.Intact X Y) (j : Fin 3) : Y :=
  ⟨C.right j, live.right_live (mem_union_left _ (mem_map_of_mem _ (mem_univ _)))⟩

-- An internal image is present exactly when a left core vertex stays within the block.
private abbrev Pattern := {p : Fin 3 → Option (Fin 3) //
  ∀ i j k, p i = some k → p j = some k → i = j}

private def exits (p : Pattern) : Finset (Fin 3) := univ.filter fun i => p.val i = none

private def enters (p : Pattern) : Finset (Fin 3) := univ.filter fun j => ∀ i, p.val i ≠ some j

private theorem enters_card (p : Pattern) : (enters p).card = (exits p).card := by
  have all : ∀ q : Pattern, (enters q).card = (exits q).card := by decide
  exact all p

private noncomputable def localImage {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) (i : Fin 3) : Option (Fin 3) := by
  classical
  exact if h : ∃ j, (m.val (C.leftVertex live i)).val = C.right j then some h.choose else none

private theorem localImage_some {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) (i j : Fin 3) :
    C.localImage live m i = some j ↔ (m.val (C.leftVertex live i)).val = C.right j := by
  classical
  unfold localImage
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => h.choose_spec.trans (congrArg C.right eq),
      fun eq => C.right.injective (h.choose_spec.symm.trans eq)⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun eq => h ⟨j, eq⟩

private noncomputable def classify {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) : Pattern :=
  ⟨C.localImage live m, fun i j k hi hj =>
    C.left.injective (congrArg Subtype.val (m.val.injective (Subtype.ext
      (((C.localImage_some live m i k).mp hi).trans ((C.localImage_some live m j k).mp hj).symm))))⟩

private def destination (p : Pattern) (i : Fin 3) : R :=
  (p.val i).elim (C.exteriorRight i) C.right

private theorem matched_destination {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) (i : Fin 3) :
    (m.val (C.leftVertex live i)).val = C.destination (C.classify live m) i := by
  change _ = (C.localImage live m i).elim _ _
  cases h : C.localImage live m i with
  | some j => exact (C.localImage_some live m i j).mp h
  | none =>
    rcases (C.left_star i _).mp (m.property (C.leftVertex live i)) with core | exterior
    · obtain ⟨j, _, eq⟩ := mem_map.mp core
      simpa [h] using (C.localImage_some live m i j).mpr eq.symm
    · exact exterior

private theorem matched_entrance {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) {j : Fin 3} (free : j ∈ enters (C.classify live m)) :
    (m.val (C.exteriorLeftVertex live j)).val = C.right j := by
  let y := C.rightVertex live j
  let x := m.val.symm y
  have image : m.val x = y := m.val.apply_symm_apply y
  have edge : G x.val (C.right j) := by
    have edge := m.property x
    change G x.val (m.val x).val at edge
    rw [image] at edge
    exact edge
  rcases (C.right_star x.val j).mp edge with core | exterior
  · obtain ⟨i, _, eq⟩ := mem_map.mp core
    have same : C.leftVertex live i = x := Subtype.ext eq
    have points : (C.localImage live m i) = some j :=
      (C.localImage_some live m i j).mpr (by rw [same, image]; rfl)
    exact False.elim ((mem_filter.mp free).2 i points)
  · have same : C.exteriorLeftVertex live j = x := Subtype.ext exterior.symm
    rw [same, image]
    rfl

private def deleteLeft (p : Pattern) := C.coreLeft ∪ (enters p).map C.exteriorLeft
private def deleteRight (p : Pattern) := C.coreRight ∪ (exits p).map C.exteriorRight

omit [Fintype L] [Fintype R] [DecidableEq R] [DecidableRel G] in
private theorem deleteLeft_sub (p : Pattern) : C.deleteLeft p ⊆ C.zoneLeft :=
  union_subset_union Subset.rfl (map_subset_map.mpr (subset_univ _))

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableRel G] in
private theorem deleteRight_sub (p : Pattern) : C.deleteRight p ⊆ C.zoneRight :=
  union_subset_union Subset.rfl (map_subset_map.mpr (subset_univ _))

omit [Fintype L] [Fintype R] [DecidableEq R] [DecidableRel G] in
private theorem deleteLeft_card (p : Pattern) : (C.deleteLeft p).card = 3 + (exits p).card := by
  rw [deleteLeft, card_union_of_disjoint (C.left_disjoint.mono_right
    (map_subset_map.mpr (subset_univ _))), card_map, card_map, card_univ, Fintype.card_fin, enters_card]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableRel G] in
private theorem deleteRight_card (p : Pattern) : (C.deleteRight p).card = 3 + (exits p).card := by
  rw [deleteRight, card_union_of_disjoint (C.right_disjoint.mono_right
    (map_subset_map.mpr (subset_univ _))), card_map, card_map, card_univ, Fintype.card_fin]

private theorem deleted_image {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m : Matching G X Y) (x : X) (hx : x.val ∈ C.deleteLeft (C.classify live m)) :
    (m.val x).val ∈ C.deleteRight (C.classify live m) := by
  rcases mem_union.mp hx with core | exterior
  · obtain ⟨i, _, eq⟩ := mem_map.mp core
    have same : x = C.leftVertex live i := Subtype.ext eq.symm
    rw [same, C.matched_destination]
    unfold destination
    cases h : (C.classify live m).val i with
    | none =>
      exact mem_union_right _ (mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
    | some j => exact mem_union_left _ (mem_map_of_mem _ (mem_univ j))
  · obtain ⟨j, hj, eq⟩ := mem_map.mp exterior
    have same : x = C.exteriorLeftVertex live j := Subtype.ext eq.symm
    rw [same, C.matched_entrance live m hj]
    exact mem_union_left _ (mem_map_of_mem _ (mem_univ j))

private theorem agrees_on_deleted {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (m n : Matching G X Y) (same : C.classify live m = C.classify live n)
    (x : X) (hx : x.val ∈ C.deleteLeft (C.classify live m)) :
    m.val x = n.val x := by
  apply Subtype.ext
  rcases mem_union.mp hx with core | exterior
  · obtain ⟨i, _, eq⟩ := mem_map.mp core
    have hx' : x = C.leftVertex live i := Subtype.ext eq.symm
    rw [hx', C.matched_destination live m, C.matched_destination live n, same]
  · obtain ⟨j, hj, eq⟩ := mem_map.mp exterior
    have hx' : x = C.exteriorLeftVertex live j := Subtype.ext eq.symm
    rw [hx', C.matched_entrance live m hj, C.matched_entrance live n (same ▸ hj)]

private def loss (s : ℕ) := (3 - s) * (1 + s)

private theorem new_loss {X : Finset L} {Y : Finset R} (live : C.Intact X Y)
    (regular : Regular G 4) (p : Pattern) :
    loss (exits p).card ≤
      ∑ y ∈ C.deleteRight p, (rightNeighbors G y ∩ (X \ C.deleteLeft p)).card := by
  classical
  let A := C.deleteLeft p
  let s := (exits p).card
  let hits y := (rightNeighbors G y ∩ (X \ A)).card
  have core (j : Fin 3) (hj : j ∉ enters p) : 1 ≤ hits (C.right j) := by
    apply card_pos.mpr
    refine ⟨C.exteriorLeft j, mem_inter.mpr ⟨mem_rightNeighbors.mpr
      ((C.right_star _ _).mpr (Or.inr rfl)), mem_sdiff.mpr ⟨(C.exteriorLeftVertex live j).property, ?_⟩⟩⟩
    intro ha
    rcases mem_union.mp ha with core | exterior
    · exact disjoint_left.mp C.left_disjoint core (mem_map_of_mem _ (mem_univ j))
    · obtain ⟨i, hi, eq⟩ := mem_map.mp exterior
      exact hj ((C.exteriorLeft.injective eq) ▸ hi)
  have core_sum : 3 - s ≤ ∑ y ∈ C.coreRight, hits y := calc
    _ = ((univ : Finset (Fin 3)) \ enters p).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, enters_card]
    _ = ∑ j : Fin 3, if j ∈ enters p then 0 else 1 := by
      rw [card_eq_sum_ones, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
      congr 1
      funext j
      split_ifs <;> rfl
    _ ≤ ∑ j : Fin 3, hits (C.right j) := sum_le_sum fun j _ => by
      split_ifs with h
      · exact Nat.zero_le _
      · exact core j h
    _ = _ := (sum_map _ _ _).symm
  have exterior (i : Fin 3) : 3 - s ≤ hits (C.exteriorRight i) := by
    let y := C.exteriorRight i
    let N := rightNeighbors G y
    have inside : N ⊆ X := live.right_degree y (mem_union_right _ (mem_map_of_mem _ (mem_univ i)))
    have outside : y ∉ C.coreRight := fun h =>
      disjoint_left.mp C.right_disjoint h (mem_map_of_mem _ (mem_univ i))
    have one : (N ∩ C.coreLeft).card ≤ 1 := by
      suffices sub : N ∩ C.coreLeft ⊆ {C.left i} by simpa using card_le_card sub
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_inter.mp hx).2
      have same := ((C.left_star j y).mp (mem_rightNeighbors.mp (mem_inter.mp hx).1)).resolve_left outside
      exact mem_singleton.mpr (congrArg C.left ((C.exteriorRight.injective same).symm))
    have missing : (N ∩ A).card ≤ 1 + s := by
      change (N ∩ (C.coreLeft ∪ (enters p).map C.exteriorLeft)).card ≤ 1 + s
      rw [inter_union_distrib_left]
      refine (card_union_le _ _).trans (Nat.add_le_add one ?_)
      exact (card_le_card inter_subset_right).trans (by simp [enters_card, s])
    have eq : N ∩ (X \ A) = N \ A := by
      ext x
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside h.1, h.2⟩⟩
    have total := card_sdiff_add_card_inter N A
    rw [show N.card = 4 from regular.2 y] at total
    change 3 - s ≤ (N ∩ (X \ A)).card
    rw [eq]
    omega
  have exterior_sum : s * (3-s) ≤ ∑ y ∈ (exits p).map C.exteriorRight, hits y := calc
    _ = ∑ i ∈ exits p, (3 - s) := by simp [s]
    _ ≤ ∑ i ∈ exits p, hits (C.exteriorRight i) := sum_le_sum fun i _ => exterior i
    _ = _ := (sum_map _ _ _).symm
  change loss s ≤ ∑ y ∈ C.coreRight ∪ (exits p).map C.exteriorRight, hits y
  rw [sum_union (C.right_disjoint.mono_right (map_subset_map.mpr (subset_univ _)))]
  rw [loss, Nat.mul_comm (3-s), Nat.add_mul, one_mul]
  exact Nat.add_le_add core_sum exterior_sum

private noncomputable def weight (s : ℕ) : ℝ := (5/6 : ℝ)^(loss s) / b^(3+s)

private theorem total_weight : (∑ p : Pattern, weight (exits p).card) ≤ 4/5 := by
  have counts : ∀ s : Fin 4, ((univ : Finset Pattern).filter fun p => (exits p).card = s.val).card =
      [6, 18, 9, 1][s.val]! := by decide
  have total : (∑ p : Pattern, weight (exits p).card) =
      ∑ s ∈ range 4, (([6, 18, 9, 1][s]! : ℕ) : ℝ) * weight s := by
    have maps (p : Pattern) (_ : p ∈ univ) : (exits p).card ∈ range 4 := by
      have size := card_le_univ (exits p)
      rw [Fintype.card_fin] at size
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to maps (fun p => weight (exits p).card)]
    refine sum_congr rfl fun s hs => ?_
    calc
      _ = ∑ p ∈ (univ : Finset Pattern).filter (fun p => (exits p).card = s), weight s :=
        sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, counts ⟨s, mem_range.mp hs⟩]
  rw [total]
  calc
    _ ≤ ∑ s ∈ range 4, (([6, 18, 9, 1][s]! : ℕ) : ℝ) *
        ((5/6 : ℝ)^(loss s) / (221/100 : ℝ)^(3+s)) := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) b_lower.le _)
    _ ≤ _ := by norm_num [sum_range_succ, loss]

/-- The local matching estimate, with the initial degree deficit retained for induction. -/
theorem count {I : Type} [DecidableEq I] (blocks : I → LabeledBlock G)
    (bregman : BregmanEstimate) (regular : Regular G 4) {T : Finset I}
    (separated : (↑T : Set I).Pairwise fun i j => (blocks i).Separated (blocks j))
    {X : Finset L} {Y : Finset R} (intact : ∀ i ∈ T, (blocks i).Intact X Y) :
    (Fintype.card (Matching G X Y) : ℝ) ≤ b^X.card * (5/6 : ℝ)^(deficit G X Y) * (4/5 : ℝ)^T.card := by
  classical
  induction T using Finset.induction_on generalizing X Y with
  | empty => simpa using matching_bound bregman regular X Y
  | @insert i T hi ih =>
    let C := blocks i
    have live : C.Intact X Y := intact i (mem_insert_self _ _)
    have tailSplit : (↑T : Set I).Pairwise (fun j k => (blocks j).Separated (blocks k)) :=
      separated.mono (fun _ h => mem_insert_of_mem h)
    let base : ℝ := b^X.card * (5/6 : ℝ)^(deficit G X Y) * (4/5 : ℝ)^T.card
    have hb := b_pos
    have base_pos : 0 < base := by dsimp [base]; positivity
    have fiber_bound (p : Pattern) :
        (((univ : Finset (Matching G X Y)).filter fun m => C.classify live m = p).card : ℝ) ≤
          base * weight (exits p).card := by
      let A := C.deleteLeft p
      let B := C.deleteRight p
      let fiber := (univ : Finset (Matching G X Y)).filter fun m => C.classify live m = p
      have subA : A ⊆ X := (C.deleteLeft_sub p).trans live.left_live
      have subB : B ⊆ Y := (C.deleteRight_sub p).trans live.right_live
      have leftsize : A.card = 3 + (exits p).card := C.deleteLeft_card p
      have rightsize : B.card = 3 + (exits p).card := C.deleteRight_card p
      have card_fiber : fiber.card ≤ Fintype.card (Matching G (X \ A) (Y \ B)) := by
        apply card_le_restrict fiber
        · intro m hm
          apply cross_of_image m subA (leftsize.trans rightsize.symm)
          intro x hx
          have cls : C.classify live m = p := (mem_filter.mp hm).2
          change (m.val x).val ∈ C.deleteRight p
          rw [← cls]
          exact C.deleted_image live m x (cls.symm ▸ hx)
        · intro m hm n hn x hx
          have cm : C.classify live m = p := (mem_filter.mp hm).2
          have cn : C.classify live n = p := (mem_filter.mp hn).2
          exact C.agrees_on_deleted live m n (cm.trans cn.symm) x (cm.symm ▸ hx)
      have smaller (j : I) (hj : j ∈ T) : (blocks j).Intact (X \ A) (Y \ B) :=
        (intact j (mem_insert_of_mem hj)).delete
          (separated (mem_insert_self i T) (mem_insert_of_mem hj) (fun h => hi (h.symm ▸ hj)))
          (C.deleteLeft_sub p) (C.deleteRight_sub p)
      have exponent :
          deficit G X Y + loss (exits p).card ≤ deficit G (X \ A) (Y \ B) := by
        rw [deficit_sdiff subA subB (fun x hx => live.left_degree x (C.deleteLeft_sub p hx))]
        exact Nat.add_le_add_left (C.new_loss live regular p) _
      calc
        _ ≤ (Fintype.card (Matching G (X \ A) (Y \ B)) : ℝ) := by exact_mod_cast card_fiber
        _ ≤ _ := ih tailSplit smaller
        _ ≤ b^(X \ A).card * (5/6 : ℝ)^(deficit G X Y + loss (exits p).card) * (4/5 : ℝ)^T.card := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) exponent)
            (by positivity)) (by positivity)
        _ = _ := by
          rw [card_sdiff_of_subset subA, pow_sub₀ b b_pos.ne' (card_le_card subA),
            pow_add, leftsize]
          dsimp [base, weight]
          ring
    have parts : Fintype.card (Matching G X Y) =
        ∑ p : Pattern, ((univ : Finset (Matching G X Y)).filter fun m => C.classify live m = p).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [parts, Nat.cast_sum, card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ ∑ p : Pattern, base * weight (exits p).card := sum_le_sum fun p _ => fiber_bound p
      _ = base * ∑ p : Pattern, weight (exits p).card := (mul_sum ..).symm
      _ ≤ base * (4/5) := mul_le_mul_of_nonneg_left total_weight base_pos.le
      _ = _ := by dsimp [base]; ring

end LabeledBlock

end LocalMatching

end LatinSquareBound

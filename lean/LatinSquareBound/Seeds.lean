module

public import LatinSquareBound.Exact
public import LatinSquareBound.GlueLabels
public meta import LatinSquareBound.Extremal

/-! Small widths. McKay and Wanless count unordered decompositions. Their
uniqueness assertion is made for the global maximum, including disconnected
graphs. A connected graph cannot tie a disconnected graph. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

/-- An unordered decomposition is a set of four bijections. They are
pointwise disjoint and cover exactly the edges of the graph. -/
abbrev Unordered {L R : Type} (G : Bipartite L R) :=
  { S : Finset (L ≃ R) // S.card = 4 ∧
    (∀ x : L, ∀ p ∈ S, ∀ q ∈ S, p x = q x → p = q) ∧
    (∀ x y, G x y ↔ ∃ p ∈ S, p x = y) }

section Orders

variable {L R : Type} {G : Bipartite L R}

private abbrev Book (G : Bipartite L R) := Σ S : Unordered G, Fin 4 ≃ ↥S.val

private def rows (t : Book G) (i : Fin 4) : L ≃ R := (t.2 i).val

private theorem rows_inj : Function.Injective (@rows L R G) := by
  rintro ⟨S,u⟩ ⟨T,v⟩ h
  change (fun i ↦ (u i).val) = (fun i ↦ (v i).val) at h
  have seteq : S = T := by
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := u.surjective ⟨p,hp⟩
      have eq : (v i).val = p := (congrFun h i).symm.trans (congrArg Subtype.val hi)
      exact eq ▸ (v i).property
    · intro hp
      obtain ⟨i,hi⟩ := v.surjective ⟨p,hp⟩
      have eq : (u i).val = p := (congrFun h i).trans (congrArg Subtype.val hi)
      exact eq ▸ (u i).property
  subst T
  have eq : u = v := Equiv.ext fun i ↦ Subtype.ext (congrFun h i)
  rw [eq]

private theorem books [Nonempty L] : Nonempty (Book G ≃ OrderedFactors 4 G) := by
  classical
  have spec (t : Book G) : (∀ x, Function.Injective (fun i ↦ rows t i x)) ∧
      ∀ x y, G x y ↔ ∃ i, rows t i x = y := by
    constructor
    · intro x i j h
      exact t.2.injective (Subtype.ext (t.1.property.2.1 x _ (t.2 i).property _
        (t.2 j).property h))
    · intro x y
      rw [t.1.property.2.2]
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨i,hi⟩ := t.2.surjective ⟨p,hp⟩
        exact ⟨i, by simp [rows,hi]⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,(t.2 i).property,rfl⟩
  let f (t : Book G) := factorsOfRows (rows t) (spec t).1 (spec t).2
  have fe (t : Book G) : factorRows (f t) = rows t := factorRows_ofRows _ _ _
  refine ⟨Equiv.ofBijective f ⟨fun _ _ h ↦ rows_inj (by rw [← fe, h, fe]), ?_⟩⟩
  intro fs
  obtain ⟨inj, cover⟩ := Glue.rows_spec fs
  obtain ⟨x₀⟩ := ‹Nonempty L›
  have distinct : Function.Injective (factorRows fs) :=
    fun i j h ↦ inj x₀ (congrArg (fun p : L ≃ R ↦ p x₀) h)
  let A := univ.image (factorRows fs)
  have size : A.card = 4 := by simp [A, card_image_of_injective _ distinct]
  have unord : (∀ x : L, ∀ p ∈ A, ∀ q ∈ A, p x = q x → p = q) ∧
      (∀ x y, G x y ↔ ∃ p ∈ A, p x = y) := by
    constructor
    · intro x p hp q hq he
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact congrArg (factorRows fs) (inj x he)
    · intro x y
      simp [A,cover]
  let S : Unordered G := ⟨A,size,unord⟩
  let e (i : Fin 4) : ↥S.val := ⟨factorRows fs i, mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, ?_⟩
    · exact fun i j h ↦ distinct (congrArg Subtype.val h)
    · rw [Fintype.card_fin, Fintype.card_coe, S.property.1]
  exact ⟨⟨S, Equiv.ofBijective _ bij⟩, Glue.rows_inj (by rw [fe]; rfl)⟩

/-- There are 4! possible global orders for every unordered decomposition,
including when the graph has several connected components. -/
theorem ordered_count [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    [DecidableRel G] [Nonempty L] :
    factorCount 4 G = 24 * Nat.card (Unordered G) := by
  classical
  let _ : Fintype (Unordered G) := Fintype.ofFinite _
  obtain ⟨e⟩ := books (G := G)
  have count (S : Unordered G) : Nat.card (Fin 4 ≃ ↥S.val) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (equivFinOfCardEq S.property.1).symm,
      Fintype.card_fin]
    rfl
  rw [factorCount_card, ← Nat.card_congr e, Nat.card_sigma]
  simp only [count, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

end Orders

/-- McKay–Wanless, §6, Table 4, k = 4. Only widths 6 through 11 are used. -/
@[expose] def mwTable : ℕ → ℕ
  | 6 => 224
  | 7 => 576
  | 8 => 13824
  | 9 => 32256
  | 10 => 129024
  | 11 => 331776
  | _ => 0

/-- Literature input. The uniqueness assertion permits isomorphisms
interchanging the two shores. Neither connectedness nor strictness is assumed. -/
@[expose] def McKayWanless : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] (G : Bipartite L R) [DecidableRel G],
    Regular G 4 → 6 ≤ Fintype.card L → Fintype.card L ≤ 11 →
    Nat.card (Unordered G) ≤ mwTable (Fintype.card L) ∧
      (Nat.card (Unordered G) = mwTable (Fintype.card L) →
        ∀ {X Y : Type} [Fintype X] [Fintype Y] (H : Bipartite X Y) [DecidableRel H],
          Regular H 4 → Fintype.card X = Fintype.card L →
          Nat.card (Unordered H) = mwTable (Fintype.card L) →
          Nonempty (asSimpleGraph G ≃g asSimpleGraph H))

theorem mw_conversion {n : ℕ} (lo : 6 ≤ n) (hi : n ≤ 11) : target n = 24 * mwTable n := by
  interval_cases n <;> decide

section Initial

variable {L R X Y : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : Bipartite L R} [DecidableRel G] {H : Bipartite X Y} [DecidableRel H]

theorem ordered_initial_bound (mw : McKayWanless) (reg : Regular G 4)
    (lo : 6 ≤ Fintype.card L) (hi : Fintype.card L ≤ 11) :
    factorCount 4 G ≤ target (Fintype.card L) := by
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  rw [ordered_count, mw_conversion lo hi]
  exact Nat.mul_le_mul_left _ (mw G reg lo hi).1

theorem ordered_initial_unique (mw : McKayWanless)
    (reg : Regular G 4) (lo : 6 ≤ Fintype.card L) (hi : Fintype.card L ≤ 11)
    (eq : factorCount 4 G = target (Fintype.card L))
    (regH : Regular H 4) (size : Fintype.card X = Fintype.card L)
    (eqH : factorCount 4 H = target (Fintype.card L)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  rw [ordered_count, mw_conversion lo hi] at eq eqH
  exact (mw G reg lo hi).2 (Nat.mul_left_cancel (by decide) eq) H regH size
    (Nat.mul_left_cancel (by decide) eqH)

private theorem transfer (l : L ≃ X) (r : R ≃ Y) (h : ∀ x y, G x y ↔ H (l x) (r y)) :
    factorCount 4 G = factorCount 4 H ∧ Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  have eq : relabel H l r = G := funext fun x ↦ funext fun y ↦ propext (h x y).symm
  have card := Nat.card_congr (relabelFactors 4 H l r)
  rw [eq] at card
  refine ⟨by rw [factorCount_card,factorCount_card,card], ⟨{
    toEquiv := Equiv.sumCongr l r
    map_rel_iff' := ?_
  }⟩⟩
  rintro (x|x) (y|y)
  · exact Iff.rfl
  · exact (h x y).symm
  · exact (h y x).symm
  · exact Iff.rfl

/-- All regular graphs of width four are complete. -/
theorem seed_four (reg : Regular G 4) (size : Fintype.card L = 4) :
    factorCount 4 G = 576 ∧ Nonempty
      (asSimpleGraph G ≃g asSimpleGraph (completeBipartite (Fin 4) (Fin 4))) := by
  have right := (regular_balanced (by decide : 0 < 4) reg).symm.trans size
  rw [← complete_four_count]
  apply transfer (Fintype.equivFinOfCardEq size) (Fintype.equivFinOfCardEq right)
  intro x y
  have h : leftNeighbors G x = univ := eq_univ_of_card _ ((reg.1 x).trans right.symm)
  exact iff_of_true (mem_leftNeighbors.mp (h.symm ▸ mem_univ y)) trivial

private theorem five_shape : ∀ i j, five i j ↔ i ≠ j := by native_decide

/-- The missing neighbour in each row at width five gives a bijection
between the shores. Its graph is precisely the bipartite complement. -/
theorem seed_five (reg : Regular G 4) (size : Fintype.card L = 5) :
    factorCount 4 G = 1344 ∧ Nonempty (asSimpleGraph G ≃g asSimpleGraph five) := by
  have right := (regular_balanced (by decide : 0 < 4) reg).symm.trans size
  have miss (x : L) : ∃ i, (leftNeighbors G x)ᶜ = {i} :=
    card_eq_one.mp (by rw [card_compl, right, reg.1])
  choose f hf using miss
  have rel (x y) : G x y ↔ y ≠ f x := by
    have h : ¬ G x y ↔ y = f x := by
      simpa only [mem_compl, mem_leftNeighbors, mem_singleton] using
        (show y ∈ (leftNeighbors G x)ᶜ ↔ y ∈ ({f x} : Finset R) by rw [hf])
    exact (not_not.symm.trans (not_congr h))
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (rightNeighbors G (f y))ᶜ.card = 1 by
      rw [card_compl, size, reg.2])
    have uniq (w) (eq : f w = f y) : w = z := by
      have no : ¬ G w (f y) := by simp [rel,eq]
      exact mem_singleton.mp (hz ▸ (mem_compl.mpr
        (mt mem_rightNeighbors.mp no) : w ∈ (rightNeighbors G (f y))ᶜ))
    exact (uniq x h).trans (uniq y rfl).symm
  let iso := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, size.trans right.symm⟩)
  let e := Fintype.equivFinOfCardEq right
  rw [← five_count]
  apply transfer (iso.trans e) e
  intro x y
  rw [five_shape, rel, Equiv.trans_apply, ne_comm]
  exact (not_congr e.injective.eq_iff).symm

theorem seed_six (mw : McKayWanless) (reg : Regular G 4) (size : Fintype.card L = 6)
    (eq : factorCount 4 G = target (Fintype.card L)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph six) :=
  ordered_initial_unique mw reg (by omega) (by omega) eq six_regular
    (by simp [size]) (by rw [size]; exact six_count)

theorem seed_seven (mw : McKayWanless) (reg : Regular G 4) (size : Fintype.card L = 7)
    (eq : factorCount 4 G = target (Fintype.card L)) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph seven) :=
  ordered_initial_unique mw reg (by omega) (by omega) eq seven_regular
    (by simp [size]) (by rw [size]; exact seven_count)

end Initial

/-- Connected extremizers agree up to isomorphism at all four surviving widths. -/
theorem seed_unique (mw : McKayWanless) {L R L' R' : Type}
    [Fintype L] [Fintype R] [Fintype L'] [Fintype R'] [DecidableEq L] [DecidableEq R]
    [DecidableEq L'] [DecidableEq R'] (G : Bipartite L R) (H : Bipartite L' R')
    [DecidableRel G] [DecidableRel H] (r : Regular G 4) (s : Regular H 4)
    (cg : (asSimpleGraph G).Connected) (_ch : (asSimpleGraph H).Connected)
    (size : Fintype.card L = Fintype.card L') (le : Fintype.card L ≤ 7)
    (eq : factorCount 4 G = target (Fintype.card L))
    (eq' : factorCount 4 H = target (Fintype.card L')) :
    Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  have lo : 4 ≤ Fintype.card L := by
    rcases cg.nonempty with ⟨x|y⟩
    · rw [regular_balanced (by decide : 0 < 4) r]
      exact (r.1 x).symm.le.trans (card_le_univ _)
    · exact (r.2 y).symm.le.trans (card_le_univ _)
  by_cases four : Fintype.card L = 4
  · obtain ⟨e⟩ := (seed_four r four).2
    obtain ⟨f⟩ := (seed_four s (size.symm.trans four)).2
    exact ⟨e.trans f.symm⟩
  by_cases five : Fintype.card L = 5
  · obtain ⟨e⟩ := (seed_five r five).2
    obtain ⟨f⟩ := (seed_five s (size.symm.trans five)).2
    exact ⟨e.trans f.symm⟩
  exact ordered_initial_unique mw r (by omega) (by omega) eq s size.symm (by rwa [size])

private theorem disconnected_sum {X Y : Type} [Nonempty X] [Nonempty Y]
    (G : Bipartite X X) (H : Bipartite Y Y) :
    ¬ (asSimpleGraph (disjointSum G H)).Connected := by
  intro conn
  let side : X ⊕ Y → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  let tag : (X ⊕ Y) ⊕ (X ⊕ Y) → Bool := Sum.elim side side
  have edge : ∀ a c, (asSimpleGraph (disjointSum G H)).Adj a c → tag a = tag c := by
    rintro ((x|x)|(x|x)) ((y|y)|(y|y)) h <;> first | rfl | cases h
  have same (a c) : tag a = tag c := by
    have path := conn a c
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (edge _ _ h)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact Bool.false_ne_true (same (.inl (.inl x)) (.inl (.inr y)))

/-- The maximum in Table 4 has a disconnected witness throughout widths
eight to eleven. Isomorphism invariance excludes a tie by a connected graph. -/
theorem initial_strict {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (mw : McKayWanless)
    (reg : Regular G 4) (conn : (asSimpleGraph G).Connected) (lo : 8 ≤ Fintype.card L)
    (hi : Fintype.card L ≤ 11) : factorCount 4 G < target (Fintype.card L) := by
  classical
  refine (ordered_initial_bound mw reg (by omega) hi).lt_of_ne ?_
  intro eq
  let m := Fintype.card L - 4
  have lower : 4 ≤ m := by unfold m; omega
  have size : m + 4 = Fintype.card L := Nat.sub_add_cancel (by omega)
  obtain ⟨A,inst,hr,hc⟩ := target_attained m lower
  let K := completeBipartite (Fin 4) (Fin 4)
  have rk : Regular K 4 := by
    constructor <;> intro x <;> simp [leftNeighbors, rightNeighbors, K, completeBipartite]
  let H := disjointSum A K
  have rh : Regular H 4 := regular_sum hr rk
  have width : Fintype.card (Fin m ⊕ Fin 4) = Fintype.card L := by simp [size]
  have count : factorCount 4 H = target (Fintype.card L) := by
    rw [show H = disjointSum A K from rfl, sum_count, hc, show factorCount 4 K = 576
      from complete_four_count, mul_comm, ← target_step lower, size]
  obtain ⟨e⟩ := ordered_initial_unique mw reg (by omega) hi eq rh width count
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact disconnected_sum A K (e.connected_iff.mp conn)

/-- The entire initial condition follows from the published unordered
maximum and uniqueness at widths 6 through 11. -/
theorem seeds (mw : McKayWanless) : InitialCases := by
  intro L R _ _ _ _ G _ reg conn lo hi
  by_cases h : Fintype.card L = 4
  · exact ⟨by rw [(seed_four reg h).1, h]; decide, fun _ ↦ by omega⟩
  by_cases k : Fintype.card L = 5
  · exact ⟨by rw [(seed_five reg k).1, k]; decide, fun _ ↦ by omega⟩
  refine ⟨ordered_initial_bound mw reg (by omega) (by omega), ?_⟩
  intro eq
  by_contra! hn
  exact (initial_strict mw reg conn (by omega) (by omega)).ne eq

end LatinSquareBound.Recurrence

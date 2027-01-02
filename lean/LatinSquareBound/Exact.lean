module

public import LatinSquareBound.Reduction
public import LatinSquareBound.Extremal
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Attainment is unconditional. The intermediate theorems here take
InitialCases and GraphInputs explicitly. Main.inputs proves both, and
Main.weighted_step instantiates maximum_step with the literature inputs. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

/-- A number of labelled colourings realized on two specified shores. -/
@[expose] def Attainable (n a : ℕ) : Prop :=
  ∃ (G : Bipartite (Fin n) (Fin n)) (_ : DecidableRel G), Regular G 4 ∧ factorCount 4 G = a

private theorem add_four {n a : ℕ} (h : Attainable n a) : Attainable (n+4) (576*a) := by
  classical
  obtain ⟨G, inst, reg, count⟩ := h
  let K := completeBipartite (Fin 4) (Fin 4)
  let H := disjointSum G K
  let e := (finSumFinEquiv (m := n) (n := 4)).symm
  have regK : Regular K 4 := by
    constructor <;> intro x <;> simp [leftNeighbors, rightNeighbors, K, completeBipartite]
  have regH : Regular H 4 := regular_sum reg regK
  refine ⟨relabel H e e, _, regular_relabel e regH, ?_⟩
  have hc : factorCount 4 H = a * 576 :=
    (sum_count 4 G K).trans (congrArg₂ (· * ·) count complete_four_count)
  rw [factorCount_card, ← Nat.card_congr (relabelFactors 4 H e e), ← factorCount_card, hc, mul_comm]

/-- Every proposed maximum is achieved by a simple 4-regular bipartite graph. -/
theorem target_attained (n : ℕ) (hn : 4 ≤ n) : Attainable n (target n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 8
    · interval_cases n
      · refine ⟨completeBipartite (Fin 4) (Fin 4), _, ?_, complete_four_count⟩
        constructor <;> intro x <;> simp [leftNeighbors, rightNeighbors, completeBipartite]
      · exact ⟨five, _, five_regular, five_count⟩
      · exact ⟨six, _, six_regular, six_count⟩
      · exact ⟨seven, _, seven_regular, seven_count⟩
    have a := add_four (ih (n-4) (by omega) (by omega))
    rw [← target_step (by omega), Nat.sub_add_cancel hn] at a
    exact a

/-- Cut labels and local extension tables. The norm bounds are what the graph
doubling bijection, the small counts and the universal bound must supply. -/
@[expose] def CutData (n v s : ℕ) : Prop :=
  ∃ (t k : ℕ) (e : Fin t → Fin k × Fin k) (f : Fin k → (Fin t → Fin 4) → ℝ)
    (width : Fin k → ℕ),
    (∀ j, (e j).1 ≠ (e j).2) ∧ Cut.Local e f ∧ (∀ i x, 0 ≤ f i x) ∧
    (v : ℝ) = (∑ x, ∏ i, f i x) ∧ (∑ i, width i) = n ∧
    (univ.filter (fun i ↦ width i ≤ 4)).card = s ∧
    ∀ i, (if width i ≤ 4 then (3 : ℝ) else 1) * Cut.normSq 0 e i (f i) ≤ 24^width i

/-- A graph cut with the indicated local norms pays a factor of 3 for every
small component in the square of the normalized colour count. -/
theorem cut_saving {n v s : ℕ} (data : CutData n v s) : 3^s * v^2 ≤ 24^n := by
  obtain ⟨t,k,e,f,w,ne,loc,nn,eq,ws,ss,localBound⟩ := data
  have nnorm (i : Fin k) : 0 ≤ Cut.normSq 0 e i (f i) := by
    unfold Cut.normSq
    exact sum_nonneg fun x _ ↦ by split <;> positivity
  have hp := prod_le_prod₀ (s := univ) (fun i _ ↦ mul_nonneg
    (show 0 ≤ if w i ≤ 4 then (3 : ℝ) else 1 by split <;> norm_num) (nnorm i))
    (fun i _ ↦ localBound i)
  rw [prod_mul_distrib, ← prod_filter, prod_const, ss, prod_pow_eq_pow_sum, ws] at hp
  have h : (3 : ℝ)^s * (v : ℝ)^2 ≤ 24^n := by
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (Cut.contraction_sq 0 e f ne loc nn)
      (by positivity : (0 : ℝ) ≤ 3^s)).trans hp
  exact_mod_cast h

/-- Initial connected cases. McKay-Wanless Section 6 and Table 4 give 6..11,
including uniqueness. At 4 and 5 there is only one graph up to relabelling. -/
@[expose] def InitialCases : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G], Regular G 4 → (asSimpleGraph G).Connected →
    4 ≤ Fintype.card L → Fintype.card L < 12 →
    factorCount 4 G ≤ target (Fintype.card L) ∧
    (factorCount 4 G = target (Fintype.card L) → Fintype.card L ≤ 7)

/-- Graph obligations of the weighted reduction. The canonical residual widths
cannot be replaced by a specially chosen list. -/
@[expose] def GraphInputs : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G], Regular G 4 → (asSimpleGraph G).Connected →
    13 ≤ Fintype.card L → Fintype.card L % 4 ≠ 0 →
    let n := Fintype.card L
    let p := fun m : PerfectMatching G ↦ componentWidths (eraseMatching G m)
    (∀ m, 3 ≤ small (p m) → CutData n (factorCount 4 G) (small (p m))) ∧
      (n < 32 → (∀ m, small (p m) ≤ 2) → MatchingEstimates G n p)

theorem connected_cap (br : BregmanFourEstimate) (iv : ConnectedCubicEstimate)
    (rows : BregmanEstimate) (initial : InitialCases) (inputs : GraphInputs) :
    ConnectedCap 4 target (fun n ↦ n ≤ 7) := by
  intro L R _ _ _ _ G _ reg conn
  have hn : 4 ≤ Fintype.card L := by
    rcases conn.nonempty with ⟨x | y⟩
    · simpa only [reg.1, ← regular_balanced (by decide) reg] using
        card_le_univ (leftNeighbors G x)
    · simpa only [reg.2] using card_le_univ (rightNeighbors G y)
  by_cases h : Fintype.card L < 12
  · exact initial G reg conn hn h
  by_cases hr : Fintype.card L % 4 = 0
  · obtain ⟨bound, equal⟩ := four_row_general G reg br iv rows
    rw [← multiple_value hn hr] at bound equal
    refine ⟨by exact_mod_cast bound, fun he ↦ ?_⟩
    have hw := connected_union_width conn (equal.mp (by exact_mod_cast he))
    omega
  have large : 13 ≤ Fintype.card L := by omega
  obtain ⟨cut, pm⟩ := inputs G reg conn large hr
  have strict := below_target_of_estimates large hr G rfl reg br
    (fun m ↦ componentWidths (eraseMatching G m)) (fun m ↦ residual_profile reg m iv)
    (fun m hm ↦ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hm)).trans
      (cut_saving (cut m hm))) pm
  exact ⟨strict.le, fun eq ↦ (strict.ne eq).elim⟩

/-- The multiplicative bound only uses the connected cases. -/
theorem bound_from_components (caps : ConnectedCap 4 target (fun n ↦ n ≤ 7))
    {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (reg : Regular G 4) (hn : 4 ≤ Fintype.card L) :
    factorCount 4 G ≤ target (Fintype.card L) ∧
      (factorCount 4 G = target (Fintype.card L) →
        (∀ m ∈ componentWidths G, 4 ≤ m ∧ m ≤ 7) ∧ nonFour (componentWidths G) ≤ 1) := by
  obtain ⟨sum, lo, _, p, eq⟩ := component_profile G (by decide : 0 < 4) reg
    (cap := target) (ok := fun n ↦ n ≤ 7) (fun m _ ↦ target_pos m) @caps
  have ne : componentWidths G ≠ [] := by
    intro h
    rw [h, List.sum_nil] at sum
    omega
  obtain ⟨u, same⟩ := joined _ lo ne
  rw [← sum]
  refine ⟨p.trans u, fun h ↦ ⟨fun m hm ↦ ⟨lo m hm, ?_⟩, (same (u.antisymm (h ▸ p))).1⟩⟩
  exact eq (p.antisymm (h ▸ u)) m hm

/-- The necessary width conditions for all extremizers follow from the connected cases. -/
theorem global_bound (br : BregmanFourEstimate) (iv : ConnectedCubicEstimate)
    (rows : BregmanEstimate) (initial : InitialCases) (inputs : GraphInputs)
    {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (reg : Regular G 4) (hn : 4 ≤ Fintype.card L) :
    factorCount 4 G ≤ target (Fintype.card L) ∧
      (factorCount 4 G = target (Fintype.card L) →
        (∀ m ∈ componentWidths G, 4 ≤ m ∧ m ≤ 7) ∧ nonFour (componentWidths G) ≤ 1) := by
  exact bound_from_components (connected_cap br iv rows initial inputs) G reg hn

@[expose] noncomputable def maximum (n : ℕ) := sSup {a | Attainable n a}

/-- Conditional maximum theorem for actual labelled graph colourings. -/
theorem exact_maximum (br : BregmanFourEstimate) (iv : ConnectedCubicEstimate)
    (rows : BregmanEstimate) (initial : InitialCases) (inputs : GraphInputs)
    {n : ℕ} (hn : 4 ≤ n) : maximum n = target n := by
  have h : IsGreatest {a | Attainable n a} (target n) := by
    refine ⟨target_attained n hn, ?_⟩
    rintro a ⟨G, _, reg, rfl⟩
    simpa using (global_bound br iv rows initial inputs G reg (by simpa)).1
  exact h.csSup_eq

theorem maximum_step (br : BregmanFourEstimate) (iv : ConnectedCubicEstimate)
    (rows : BregmanEstimate) (initial : InitialCases) (inputs : GraphInputs)
    {n : ℕ} (hn : 4 ≤ n) : maximum (n+4) = 576 * maximum n := by
  rw [exact_maximum br iv rows initial inputs (show 4 ≤ n+4 by omega),
    exact_maximum br iv rows initial inputs hn, target_step hn]

/-! Latin rectangles. All simple 4-regular graphs occur, including at n = 4. -/

theorem match_regular {n d : ℕ} {H : Bipartite (Fin n) (Fin n)}
    [DecidableRel H] (reg : Regular H (d+1)) : Nonempty (PerfectMatching H) := by
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion (leftNeighbors H)).card := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
    apply card_mul_le_card_mul H
    · intro x hx
      have he : (s.biUnion (leftNeighbors H)).bipartiteAbove H x = leftNeighbors H x := by
        ext y
        change (y ∈ (s.biUnion (leftNeighbors H)).filter (H x)) ↔ _
        rw [mem_filter, mem_leftNeighbors]
        exact ⟨And.right, fun h ↦ ⟨mem_biUnion.mpr ⟨x, hx, mem_leftNeighbors.mpr h⟩, h⟩⟩
      rw [he, reg.1]
    · intro y _
      refine le_trans ?_ (reg.2 y).le
      apply card_le_card
      intro x hx
      exact mem_rightNeighbors.mpr (mem_filter.mp hx).2
  obtain ⟨f, inj, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun x ↦ mem_leftNeighbors.mp (h x)⟩

private theorem realize_rows {n d : ℕ} {H : Bipartite (Fin n) (Fin n)}
    [DecidableRel H] (reg : Regular H d) :
    ∃ P : LatinRectangle d n, ∀ x y, H x y ↔ ∃ i, P.val i x = y := by
  induction d generalizing H with
  | zero =>
    refine ⟨⟨Fin.elim0, fun x i ↦ Fin.elim0 i⟩, fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
    · have hm := mem_leftNeighbors.mpr h
      simp [card_eq_zero.mp (reg.1 x)] at hm
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨m⟩ := match_regular reg
    obtain ⟨p, hp⟩ := ih (regular_erase reg m)
    let r : Fin (d+1) → Equiv.Perm (Fin n) := Fin.cons m.val p.val
    have miss (x i) : m.val x ≠ p.val i x := ((hp x _).mpr ⟨i, rfl⟩).2
    have inj (x) : Function.Injective (fun i ↦ r i x) := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · simp [r, miss]
      · simp [r, Ne.symm (miss x _)]
      · simp only [r, Fin.cons_succ]
        exact fun h ↦ congrArg Fin.succ (p.property x h)
    refine ⟨⟨r, inj⟩, fun x y ↦ ?_⟩
    change H x y ↔ ∃ i, r i x = y
    rw [Fin.exists_fin_succ]
    simp only [r, Fin.cons_zero, Fin.cons_succ, ← hp, eraseMatching]
    by_cases he : m.val x = y
    · subst y
      simp [m.property]
    · simp [he]

/-- Hall's theorem supplies all missing earlier rows of a rectangle. -/
theorem realize_residual {n : ℕ} (G : Bipartite (Fin n) (Fin n)) [DecidableRel G]
    (reg : Regular G 4) : ∃ P : LatinRectangle (n-4) n, residualRectangle P = G := by
  let H : Bipartite (Fin n) (Fin n) := fun x y ↦ ¬ G x y
  let _ : DecidableRel H := fun x y ↦ inferInstanceAs (Decidable (¬ G x y))
  have comp : Regular H (n-4) := by
    constructor
    · intro x
      have he : leftNeighbors H x = (leftNeighbors G x)ᶜ := by ext y; simp [H]
      rw [he, card_compl, reg.1, Fintype.card_fin]
    · intro y
      have he : rightNeighbors H y = (rightNeighbors G y)ᶜ := by ext x; simp [H]
      rw [he, card_compl, reg.2, Fintype.card_fin]
  obtain ⟨P, hp⟩ := realize_rows comp
  refine ⟨P, ?_⟩
  funext x y
  apply propext
  simpa [residualRectangle, H] using (not_congr (hp x y)).symm

/-- Equality of the two sets of attainable values, not just their suprema. -/
theorem rectangle_values {n a : ℕ} (hn : 4 ≤ n) :
    Attainable n a ↔ ∃ P : LatinRectangle (n-4) n, factorCount 4 (residualRectangle P) = a := by
  constructor
  · rintro ⟨G, dg, reg, h⟩
    obtain ⟨P, he⟩ := realize_residual G reg
    refine ⟨P, ?_⟩
    rw [factorCount_card, he]
    exact (factorCount_card 4 G).symm.trans h
  · rintro ⟨P, h⟩
    have r := residual_regular P
    rw [show n-(n-4) = 4 by omega] at r
    exact ⟨residualRectangle P, _, r, h⟩

theorem rectangle_attained {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : LatinRectangle (n-4) n, factorCount 4 (residualRectangle P) = target n :=
  (rectangle_values hn).mp (target_attained _ hn)

end LatinSquareBound.Recurrence

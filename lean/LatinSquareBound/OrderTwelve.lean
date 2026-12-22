module

public import LatinSquareBound.Rectangles
public import LatinSquareBound.Components

public section

namespace LatinSquareBound

open Finset

private theorem four_row_width_twelve {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (hreg : Regular G 4) (width : Fintype.card L = 12)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) :
    factorCount 4 G ≤ 576^3 ∧ (factorCount 4 G = 576^3 ↔ IsK44Union G) := by
  classical
  have hbase : b^(Fintype.card L) = 13824 := by
    rw [width]
    change b^(4*3) = _
    rw [pow_mul, b_fourth]
    norm_num
  have hM := bregman G hreg
  rw [hbase] at hM
  have count_le : Fintype.card (PerfectMatching G) ≤ 13824 := by exact_mod_cast hM.1
  have qcap (m : PerfectMatching G) : (surviving m).card ≤ 4 := by
    have h := candidate_card_bound hreg
    have h' := card_le_card (surviving_subset m)
    omega
  have tight (m : PerfectMatching G) (small : (surviving m).card < 4) :
      factorCount 3 (eraseMatching G m) ≤ 13824 := (cubic_residual_twelve hreg m cubic width).2 small
  have attain : IsK44Union G → factorCount 4 G = 576^3 := by
    intro h
    have hcount := k44_union_count h
    rw [Nat.mul_comm 2, pow_mul, hbase] at hcount
    have hcount' : factorCount 4 G = (13824 : ℕ)^2 := by exact_mod_cast hcount
    exact hcount'.trans (by decide)
  by_cases ex : ∃ m : PerfectMatching G, (surviving m).card = 4
  · obtain ⟨m, hm⟩ := ex
    have count_lt : Fintype.card (PerfectMatching G) < 13824 := by
      refine lt_of_le_of_ne count_le ?_
      intro h
      have hblocks := hM.2 (by exact_mod_cast h)
      have hzero : (surviving m).card ≤ 0 := by
        simpa only [no_candidates_in_k44_union hblocks, card_empty] using card_le_card (surviving_subset m)
      omega
    let rest := (univ : Finset (PerfectMatching G)).erase m
    have rest_card : rest.card ≤ 13822 := by
      change (univ.erase m).card ≤ _
      rw [card_erase_of_mem (mem_univ m), card_univ]
      omega
    have strict : factorCount 4 G < 576^3 := calc
      _ = (∑ p ∈ rest, factorCount 3 (eraseMatching G p)) + factorCount 3 (eraseMatching G m) := by
        rw [factorCount_succ, sum_erase_add _ _ (mem_univ m)]
      _ ≤ rest.card * 13824 + 20736 := by
        apply Nat.add_le_add _ (cubic_residual_twelve hreg m cubic width).1
        calc
          _ ≤ ∑ _ ∈ rest, 13824 := sum_le_sum fun p hp => tight p (by
            by_contra! h
            have eq := surviving_four_unique hreg width hm (le_antisymm (qcap p) h)
            exact (mem_erase.mp hp).1 eq.symm)
          _ = _ := by simp
      _ ≤ 13822 * 13824 + 20736 := Nat.add_le_add_right (Nat.mul_le_mul_right _ rest_card) _
      _ < _ := by decide
    exact ⟨strict.le, ⟨fun h => (strict.ne h).elim, attain⟩⟩
  · have hbound : factorCount 4 G ≤ Fintype.card (PerfectMatching G) * 13824 := by
      rw [factorCount_succ]
      calc
        _ ≤ ∑ _ : PerfectMatching G, 13824 := sum_le_sum fun p _ => tight p (by
          by_contra! h
          exact ex ⟨p, le_antisymm (qcap p) h⟩)
        _ = _ := by simp
    refine ⟨hbound.trans ((Nat.mul_le_mul_right _ count_le).trans (by decide)), ⟨?_, attain⟩⟩
    intro eq
    rw [eq] at hbound
    have hm : Fintype.card (PerfectMatching G) = 13824 := by norm_num at hbound; omega
    exact hM.2 (by exact_mod_cast hm)

/-- The direct order-twelve proof needs only the two published matching/coloring estimates.
It uses the uniqueness of a matching leaving four `K₃,₃` components. -/
theorem four_row_twelve (G : Bipartite (Fin 12) (Fin 12)) [DecidableRel G] (hreg : Regular G 4)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate) :
    factorCount 4 G ≤ 576^3 ∧ (factorCount 4 G = 576^3 ↔ IsK44Union G) :=
  four_row_width_twelve G hreg (Fintype.card_fin 12) bregman cubic

abbrev ReducedSeven := {P : LatinRectangle 7 12 //
  P.val 0 = Equiv.refl _ ∧ ∀ i : Fin 7, P.val i 0 = i.castAdd 5}

abbrev ReducedTwelve := {P : LatinRectangle 12 12 //
  P.val 0 = Equiv.refl _ ∧ ∀ i, P.val i 0 = i}

private abbrev OverReducedSeven := {P : LatinRectangle 12 12 //
  P.val 0 = Equiv.refl _ ∧ ∀ i : Fin 7, P.val (i.castAdd 5) 0 = i.castAdd 5}

private abbrev TailPermutation := {p : Equiv.Perm (Fin 12) // ∀ i : Fin 7, p (i.castAdd 5) = i.castAdd 5}

private noncomputable def firstColumn (P : LatinRectangle 12 12) : Equiv.Perm (Fin 12) :=
  Equiv.ofBijective (fun i => P.val i 0) (Finite.injective_iff_bijective.mp (P.property 0))

private def reorder (P : LatinRectangle 12 12) (e : Equiv.Perm (Fin 12)) : LatinRectangle 12 12 :=
  ⟨fun i => P.val (e i), fun c => (P.property c).comp e.injective⟩

private theorem firstColumn_zero {P : LatinRectangle 12 12}
    (h : ∀ i : Fin 7, P.val (i.castAdd 5) 0 = i.castAdd 5) : (firstColumn P).symm 0 = 0 := by
  apply (firstColumn P).injective
  rw [Equiv.apply_symm_apply]
  exact (h 0).symm

private noncomputable def normalizeSuffix : OverReducedSeven ≃ ReducedTwelve × TailPermutation where
  toFun P :=
    (⟨reorder P.val (firstColumn P.val).symm,
      by change P.val.val ((firstColumn P.val).symm 0) = _; rw [firstColumn_zero P.property.2, P.property.1],
      fun i => (firstColumn P.val).apply_symm_apply i⟩,
     ⟨firstColumn P.val, P.property.2⟩)
  invFun p :=
    ⟨reorder p.1.val p.2.val,
     by change p.1.val.val (p.2.val 0) = _; rw [show p.2.val 0 = 0 from p.2.property 0, p.1.property.1],
     fun i => (p.1.property.2 _).trans (p.2.property i)⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change P.val.val ((firstColumn P.val).symm (firstColumn P.val i)) = _
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    have first : firstColumn (reorder p.1.val p.2.val) = p.2.val :=
      Equiv.ext fun i => p.1.property.2 (p.2.val i)
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      change p.1.val.val (p.2.val ((firstColumn (reorder p.1.val p.2.val)).symm i)) = _
      rw [first, Equiv.apply_symm_apply]
    · exact Subtype.ext first

private theorem tail_count : Nat.card TailPermutation = 120 := by
  let tail : Finset (Fin 12) := univ.filter (fun i => 7 ≤ i.val)
  let e : TailPermutation ≃ ↥(permsOfFinset tail) := Equiv.subtypeEquivRight fun p => by
    rw [mem_perms_of_finset_iff]
    constructor
    · intro fixes x hx
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! lt
      let i : Fin 7 := ⟨x.val, lt⟩
      have hi : i.castAdd 5 = x := Fin.ext rfl
      exact hx (hi ▸ fixes i)
    · intro supported i
      by_contra! ne
      have h := (mem_filter.mp (supported ne)).2
      exact (Nat.not_le_of_lt i.isLt) h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_perms_of_finset]
  have hcard : tail.card = 5 := by decide
  rw [hcard]
  decide

private def firstSeven (P : OverReducedSeven) : ReducedSeven :=
  ⟨⟨fun i => P.val.val (i.castAdd 5), fun c => (P.val.property c).comp (Fin.castAdd_injective 7 5)⟩,
    P.property⟩

private def lastFive (P : OverReducedSeven) (i : Fin 5) : Equiv.Perm (Fin 12) :=
  P.val.val (i.natAdd 7)

private theorem lastFive_cover (P : OverReducedSeven) (c s : Fin 12) :
    residualRectangle (firstSeven P).val c s ↔ ∃ i, lastFive P i c = s := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (P.val.property c) s
    exact Fin.addCases (m := 7) (n := 5)
      (motive := fun r => P.val.val r c = s → ∃ j, lastFive P j c = s)
      (fun j hej => False.elim (h j hej)) (fun j hej => ⟨j, hej⟩) i hi
  · rintro ⟨j, rfl⟩ i hij
    have h := congrArg Fin.val (P.val.property c hij)
    have hv : i.val = 7 + j.val := h
    omega

private def encode (P : OverReducedSeven) :
    Σ r : ReducedSeven, OrderedFactors 5 (residualRectangle r.val) :=
  ⟨firstSeven P, factorsOfRows (lastFive P)
    (fun c _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin 12 → ℕ) (P.val.property c eq))))
    (lastFive_cover P)⟩

private theorem encode_injective : Function.Injective encode := by
  intro P Q eq
  have front := congrArg Sigma.fst eq
  have tail (R : OverReducedSeven) : factorRows (encode R).2 = lastFive R :=
    factorRows_ofRows _ _ _
  have back : lastFive P = lastFive Q := by
    have h := congrArg (fun p : Σ r : ReducedSeven, OrderedFactors 5 (residualRectangle r.val) =>
      factorRows p.2) eq
    exact (tail P).symm.trans (h.trans (tail Q))
  apply Subtype.ext
  apply Subtype.ext
  funext i
  refine Fin.addCases (m := 7) (n := 5) (fun j => ?_) (fun j => ?_) i
  · exact congrArg (fun P : ReducedSeven => P.val.val j) front
  · exact congrFun back j

/-- The order-twelve bound with Staff's count and the uniform degree-five and degree-four
matching estimates as inputs. The 5! normalization is proved by the first-column bijection. -/
theorem reduced_twelve
    (staff : Nat.card ReducedSeven = Finite.reducedSevenAtTwelve)
    (degree5 : ∀ (G : Bipartite (Fin 12) (Fin 12)) [DecidableRel G],
      Regular G 5 → Fintype.card (PerfectMatching G) ≤ 97240)
    (degree4 : ∀ (G : Bipartite (Fin 12) (Fin 12)) [DecidableRel G],
      Regular G 4 → factorCount 4 G ≤ 576^3) :
    Nat.card ReducedTwelve ≤ 83423325107037049841271220411324564197888491520 ∧
      Nat.card ReducedTwelve < 8343 * 10^43 := by
  classical
  let : Fintype ReducedSeven := Fintype.ofFinite _
  have perPrefix (P : ReducedSeven) :
      Nat.card (OrderedFactors 5 (residualRectangle P.val)) ≤ 97240 * 576^3 := by
    let G := residualRectangle P.val
    have hreg : Regular G 5 := residual_regular P.val
    have matchCount : Nat.card (PerfectMatching G) ≤ 97240 := by
      rw [Nat.card_eq_fintype_card]
      exact degree5 G hreg
    calc
      _ = factorCount 5 G := (factorCount_card 5 G).symm
      _ ≤ Nat.card (PerfectMatching G) * 576^3 :=
        factorCount_succ_le (S := ℕ) 4 G (576^3) fun m => degree4 _ (regular_erase hreg m)
      _ ≤ _ := Nat.mul_le_mul_right _ matchCount
  have allPrefixes := Nat.card_le_card_of_injective encode encode_injective
  rw [Nat.card_congr normalizeSuffix, Nat.card_prod, tail_count, Nat.card_sigma] at allPrefixes
  refine reduced12_bound_from_normalized_count staff ?_
  calc
    _ = Nat.card ReducedTwelve * 120 := Nat.mul_comm _ _
    _ ≤ ∑ P : ReducedSeven, Nat.card (OrderedFactors 5 (residualRectangle P.val)) := allPrefixes
    _ ≤ ∑ _ : ReducedSeven, 97240 * (576 : ℕ)^3 := sum_le_sum fun P _ => perPrefix P
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_assoc]

theorem reduced_twelve_of_estimates
    (staff : Nat.card ReducedSeven = Finite.reducedSevenAtTwelve)
    (bregman : BregmanFourEstimate) (cubic : ConnectedCubicEstimate)
    (degree5 : ∀ (G : Bipartite (Fin 12) (Fin 12)) [DecidableRel G],
      Regular G 5 → Fintype.card (PerfectMatching G) ≤ 97240) :
    Nat.card ReducedTwelve ≤ 83423325107037049841271220411324564197888491520 ∧
      Nat.card ReducedTwelve < 8343 * 10^43 :=
  reduced_twelve staff degree5 (fun G _ h => (four_row_twelve G h bregman cubic).1)

end LatinSquareBound

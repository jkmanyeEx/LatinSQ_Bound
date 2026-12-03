module

public import LatinSquareBound.Rectangles

public section

namespace LatinSquareBound

open Finset

abbrev FirstRowNormalized (n : ℕ) [NeZero n] :=
  {P : LatinRectangle n n // P.val 0 = Equiv.refl _}

abbrev ReducedSquare (n : ℕ) [NeZero n] :=
  {P : FirstRowNormalized n // ∀ i, P.val.val i 0 = i}

private def renameSymbols {n : ℕ} (P : LatinRectangle n n) (e : Equiv.Perm (Fin n)) :
    LatinRectangle n n :=
  ⟨fun i => (P.val i).trans e, fun c _ _ h => P.property c (e.injective h)⟩

private def normalizeFirstRow (n : ℕ) [NeZero n] :
    LatinRectangle n n ≃ FirstRowNormalized n × Equiv.Perm (Fin n) where
  toFun P := (⟨renameSymbols P (P.val 0).symm, Equiv.self_trans_symm _⟩, P.val 0)
  invFun pair := renameSymbols pair.1.val pair.2
  left_inv P := by
    apply Subtype.ext
    funext i
    apply Equiv.ext
    intro c
    change P.val 0 ((P.val 0).symm (P.val i c)) = P.val i c
    exact Equiv.apply_symm_apply _ _
  right_inv pair := by
    have row : (renameSymbols pair.1.val pair.2).val 0 = pair.2 := by
      change (pair.1.val.val 0).trans pair.2 = pair.2
      rw [pair.1.property, Equiv.refl_trans]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      apply Equiv.ext
      intro c
      change ((renameSymbols pair.1.val pair.2).val 0).symm (pair.2 (pair.1.val.val i c)) = _
      rw [row, Equiv.symm_apply_apply]
    · exact row

private abbrev FixingZero (n : ℕ) [NeZero n] := {e : Equiv.Perm (Fin n) // e 0 = 0}

private def reorderRows {n : ℕ} (P : LatinRectangle n n) (e : Equiv.Perm (Fin n)) :
    LatinRectangle n n :=
  ⟨fun i => P.val (e i), fun c => (P.property c).comp e.injective⟩

private noncomputable def columnZero {n : ℕ} [NeZero n]
    (P : LatinRectangle n n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => P.val i 0) (Finite.injective_iff_bijective.mp (P.property 0))

private noncomputable def normalizeFirstColumn (n : ℕ) [NeZero n] :
    FirstRowNormalized n ≃ ReducedSquare n × FixingZero n where
  toFun P := by
    let e := columnZero P.val
    have he : e 0 = 0 := by change P.val.val 0 0 = 0; simp [P.property]
    have inv : e.symm 0 = 0 := e.symm_apply_eq.mpr he.symm
    refine (⟨⟨reorderRows P.val e.symm, ?_⟩, fun i => e.apply_symm_apply i⟩, ⟨e, he⟩)
    change P.val.val (e.symm 0) = _
    rw [inv]
    exact P.property
  invFun pair := ⟨reorderRows pair.1.val.val pair.2.val, by
    change pair.1.val.val.val (pair.2.val 0) = _
    rw [pair.2.property]
    exact pair.1.val.property⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change P.val.val ((columnZero P.val).symm (columnZero P.val i)) = _
    rw [Equiv.symm_apply_apply]
  right_inv pair := by
    have hcol : columnZero (reorderRows pair.1.val.val pair.2.val) = pair.2.val :=
      Equiv.ext fun i => pair.1.property (pair.2.val i)
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change pair.1.val.val.val (pair.2.val
        ((columnZero (reorderRows pair.1.val.val pair.2.val)).symm i)) = _
      rw [hcol, Equiv.apply_symm_apply]
    · exact Subtype.ext hcol

private theorem fixingZero_card (n : ℕ) [NeZero n] : Nat.card (FixingZero n) = (n-1).factorial := by
  let tail : Finset (Fin n) := univ.erase 0
  let e : FixingZero n ≃ ↥(permsOfFinset tail) := Equiv.subtypeEquivRight fun p => by
    rw [mem_perms_of_finset_iff]
    constructor
    · intro h x ne
      exact mem_erase.mpr ⟨fun hx => ne (hx ▸ h), mem_univ _⟩
    · intro h
      by_contra ne
      exact (mem_erase.mp (h ne)).1 rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_perms_of_finset]
  change (univ.erase (0 : Fin n)).card.factorial = _
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem labeled_reduced_count (n : ℕ) [NeZero n] :
    Nat.card (LatinRectangle n n) = n.factorial * (n-1).factorial * Nat.card (ReducedSquare n) := by
  rw [Nat.card_congr (normalizeFirstRow n), Nat.card_prod,
    Nat.card_congr (normalizeFirstColumn n), Nat.card_prod, fixingZero_card,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]
  ring

/-- Repeated one-row bounds followed by the four-row bound. -/
theorem repeated_row_bound {n : ℕ} (j : ℕ) (G : Bipartite (Fin n) (Fin n)) [DecidableRel G]
    (hreg : Regular G (4+j))
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ b^(2*n))
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    (factorCount (4+j) G : ℝ) ≤ b^(2*n) * ∏ d ∈ Icc 5 (4+j), (d.factorial : ℝ)^((n : ℝ)/d) := by
  classical
  induction j generalizing G with
  | zero =>
    simpa only [Nat.add_zero, Icc_eq_empty_of_lt (by decide : 4 < 5), prod_empty, mul_one] using
      lastFour G hreg
  | succ j ih =>
    let f (d : ℕ) : ℝ := (d.factorial : ℝ)^((n : ℝ)/d)
    let rest := b^(2*n) * ∏ d ∈ Icc 5 (4+j), f d
    have step : Icc 5 (4+(j+1)) = insert (4+j+1) (Icc 5 (4+j)) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    change (factorCount (4+j+1) G : ℝ) ≤ b^(2*n) * ∏ d ∈ Icc 5 (4+(j+1)), f d
    rw [step, prod_insert (by simp)]
    have prior : (Nat.card (PerfectMatching G) : ℝ) ≤ f (4+j+1) := by
      rw [Nat.card_eq_fintype_card]
      exact earlier G _ (by omega) hreg
    have rest_nonneg : 0 ≤ rest :=
      mul_nonneg (pow_nonneg b_pos.le _) (prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      _ ≤ (Nat.card (PerfectMatching G) : ℝ) * rest :=
        factorCount_succ_le (4+j) G rest fun m => ih _ (regular_erase hreg m)
      _ ≤ f (4+j+1) * rest := mul_le_mul_of_nonneg_right prior rest_nonneg
      _ = _ := by dsimp only [rest]; ac_rfl

private def completeFactors (n : ℕ) (P : LatinRectangle n n) :
    OrderedFactors n (completeBipartite (Fin n) (Fin n)) :=
  factorsOfRows P.val P.property (fun c s => ⟨fun _ =>
    Finite.surjective_of_injective (P.property c) s, fun _ => trivial⟩)

theorem latin_square_bounds {n : ℕ} [NeZero n] (width : 4 ≤ n)
    (lastFour : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H],
      Regular H 4 → (factorCount 4 H : ℝ) ≤ b^(2*n))
    (earlier : ∀ (H : Bipartite (Fin n) (Fin n)) [DecidableRel H] (d : ℕ),
      5 ≤ d → Regular H d → (Fintype.card (PerfectMatching H) : ℝ) ≤ (d.factorial : ℝ)^((n : ℝ)/d)) :
    let upper := b^(2*n) * ∏ d ∈ Icc 5 n, (d.factorial : ℝ)^((n : ℝ)/d)
    (Nat.card (LatinRectangle n n) : ℝ) ≤ upper ∧
      (Nat.card (ReducedSquare n) : ℝ) ≤ upper / ((n.factorial : ℝ)*((n-1).factorial : ℝ)) := by
  dsimp only
  let G := completeBipartite (Fin n) (Fin n)
  have reg : Regular G n := by constructor <;> intro v <;> simp [G, leftNeighbors, rightNeighbors]
  have rows : 4+(n-4) = n := by omega
  have hCount := repeated_row_bound (n-4) G (rows.symm ▸ reg) lastFour earlier
  rw [rows] at hCount
  have hInv : Function.Injective (completeFactors n) := by
    intro P Q eq
    apply Subtype.ext
    simpa [completeFactors, factorRows_ofRows] using congrArg factorRows eq
  have hCards := Nat.card_le_card_of_injective (completeFactors n) hInv
  rw [← factorCount_card] at hCards
  have labeled := (Nat.cast_le.mpr hCards : (Nat.card (LatinRectangle n n) : ℝ) ≤ _).trans hCount
  have denominator_pos : 0 < (n.factorial : ℝ) * ((n-1).factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨labeled, (le_div_iff₀ denominator_pos).mpr ?_⟩
  have h := labeled_reduced_count n
  rw [h, Nat.cast_mul, Nat.cast_mul] at labeled
  simpa [mul_comm, mul_left_comm, mul_assoc] using labeled

end LatinSquareBound

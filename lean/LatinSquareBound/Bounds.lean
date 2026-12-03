module

public import LatinSquareBound.Candidates
public import LatinSquareBound.Finite
public import LatinSquareBound.Weights
public meta import LatinSquareBound.Graph

@[expose] public section

namespace LatinSquareBound

open Finset

noncomputable def b : ℝ := (24 : ℝ) ^ (1/4 : ℝ)
noncomputable def ρ : ℝ := (3/2 : ℝ) ^ (1/4 : ℝ)
noncomputable def g : ℝ := (4/5 : ℝ) ^ (1/79 : ℝ)

theorem b_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
theorem ρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
theorem g_pos : 0 < g := Real.rpow_pos_of_pos (by norm_num) _

theorem b_fourth : b^4 = 24 := by
  unfold b
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem ρ_fourth : ρ^4 = 3/2 := by
  unfold ρ
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem g_pow : g^79 = 4/5 := by
  unfold g
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem ρ_gt_one : 1 < ρ := by
  apply lt_of_pow_lt_pow_left₀ 4 ρ_pos.le
  rw [ρ_fourth]
  norm_num

theorem b_gt_two : 2 < b := by
  apply lt_of_pow_lt_pow_left₀ 4 b_pos.le
  rw [b_fourth]
  norm_num

theorem b_pow_six : 115 < b^6 ∧ b^6 < 120 := by
  have h : (b^6)^2 = (24 : ℝ)^3 := by
    rw [← pow_mul, show 6*2 = 4*3 by decide, pow_mul, b_fourth]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg b_pos.le _)
    rw [h]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [h]; norm_num

theorem cubic_numeric_bound {m : ℕ} (hm : 3 ≤ m) :
    (Finite.cubicBound m : ℝ) ≤ b^m * ρ^(if m = 3 then 1 else 0) := by
  have hThree : b^3 * ρ = 12 := by
    apply (pow_left_inj₀ (mul_nonneg (pow_nonneg b_pos.le _) ρ_pos.le) (by norm_num) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, Nat.mul_comm 3 4, pow_mul, b_fourth, ρ_fourth]
    norm_num
  rcases eq_or_lt_of_le hm with rfl | hm
  · simpa [show Finite.cubicBound 3 = 12 by decide] using hThree.ge
  rw [ite_eq_right hm.ne', pow_zero, mul_one]
  have envelope (k : ℕ) : (2 : ℝ)^(4+k) + 8 ≤ b^(4+k) := by
    induction k with
    | zero => norm_num [b_fourth]
    | succ k ih =>
      change (2 : ℝ)^((4+k)+1) + 8 ≤ b^((4+k)+1)
      rw [pow_succ, pow_succ]
      calc
        (2 : ℝ)^(4+k)*2 + 8 ≤ (2^(4+k)+8)*2 := by linarith
        _ ≤ b^(4+k)*2 := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ b^(4+k)*b := mul_le_mul_of_nonneg_left b_gt_two.le (pow_nonneg b_pos.le _)
  have correction : (if m % 2 = 0 then 8 else 4 : ℕ) ≤ 8 := by split <;> decide
  calc
    (Finite.cubicBound m : ℝ) ≤ (2 : ℝ)^m + 8 := by
      exact_mod_cast (show Finite.cubicBound m ≤ 2^m+8 from Nat.add_le_add_left correction _)
    _ ≤ b^m := by simpa only [show 4 + (m-4) = m by omega] using envelope (m-4)

theorem cubic_product_bound {I : Type*} (parts : Finset I) (size value : I → ℕ)
    (hsize : ∀ i ∈ parts, 3 ≤ size i)
    (hcount : ∀ i ∈ parts, value i ≤ Finite.cubicBound (size i)) :
    ∏ i ∈ parts, (value i : ℝ) ≤
      b^(∑ i ∈ parts, size i) * ρ^((parts.filter (fun i => size i = 3)).card) := by
  have card_eq : (parts.filter (fun i => size i = 3)).card =
      ∑ i ∈ parts, if size i = 3 then 1 else 0 := by simp
  rw [card_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi =>
    (Nat.cast_le.mpr (hcount i hi)).trans (cubic_numeric_bound (hsize i hi))

abbrev completeBipartite (L R : Type) : Bipartite L R := fun _ _ => True

theorem complete_four_count : factorCount 4 (completeBipartite (Fin 4) (Fin 4)) = 576 :=
  by native_decide

theorem complete_three_count : factorCount 3 (completeBipartite (Fin 3) (Fin 3)) = 12 :=
  by native_decide

def IsK44Union {L R : Type} (G : Bipartite L R) : Prop :=
  ∃ (k : ℕ) (left : L ≃ Fin k × Fin 4) (right : R ≃ Fin k × Fin 4),
    ∀ x y, G x y ↔ (left x).1 = (right y).1

/-- The uniform Brégman bound with its equality criterion at degree four. -/
def BregmanFourEstimate : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G], Regular G 4 →
    let cap := b^(Fintype.card L)
    (Fintype.card (PerfectMatching G) : ℝ) ≤ cap ∧
      ((Fintype.card (PerfectMatching G) : ℝ) = cap → IsK44Union G)

theorem no_candidates_in_k44_union {L R : Type} [Fintype L] [Fintype R]
    {G : Bipartite L R} (blocks : IsK44Union G) : candidates G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨k, left, right, char⟩ := blocks
  obtain ⟨⟨hL, hR, edges⟩, m, cross⟩ := mem_candidates.mp hB
  obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.mp (show 1 < B.1.card by rw [hL]; decide)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < B.2.card by rw [hR]; decide)
  have same : (left x).1 = (left x').1 :=
    ((char x y).mp (edges x hx y hy)).trans ((char x' y).mp (edges x' hx' y hy)).symm
  let embedding : Fin 4 ↪ R := ⟨fun j => right.symm ((left x).1, j),
    fun _ _ h => congrArg Prod.snd (right.symm.injective h)⟩
  have hExists : ∃ j : Fin 4, embedding j ∉ B.2 := by
    by_contra! h
    have hle := card_le_card (show (univ : Finset (Fin 4)).map embedding ⊆ B.2 from by
      intro z hz
      obtain ⟨j, _, rfl⟩ := mem_map.mp hz
      exact h j)
    rw [card_map, card_univ, Fintype.card_fin, hR] at hle
    omega
  obtain ⟨j, hj⟩ := hExists
  have hj' : (right (embedding j)).1 = (left x).1 := by
    change (right (right.symm ((left x).1, j))).1 = (left x).1
    rw [Equiv.apply_symm_apply]
  exact hne (m.val.injective ((cross.1 x hx _ hj ((char _ _).mpr hj'.symm)).trans
    (cross.1 x' hx' _ hj ((char _ _).mpr (same.symm.trans hj'.symm))).symm))

theorem k44_count_of_labels {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : Bipartite L R} [DecidableRel G] {k : ℕ}
    (left : L ≃ Fin k × Fin 4) (right : R ≃ Fin k × Fin 4)
    (char : ∀ x y, G x y ↔ (left x).1 = (right y).1) : factorCount 4 G = 576^k := by
  let union : Bipartite (Fin k × Fin 4) (Fin k × Fin 4) :=
    blockSum (fun _ => completeBipartite (Fin 4) (Fin 4))
  have hG : G = relabel union left right := by
    funext x y
    exact propext ⟨fun h => ⟨(char x y).mp h, trivial⟩, fun h => (char x y).mpr h.1⟩
  rw [factorCount_card, hG, ← Nat.card_congr (relabelFactors 4 union left right),
    ← Nat.card_congr (blockFactors 4 (fun _ : Fin k => completeBipartite (Fin 4) (Fin 4)))]
  classical
  rw [Nat.card_pi]
  simp [← factorCount_card, complete_four_count]

theorem k44_union_count {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (h : IsK44Union G) :
    (factorCount 4 G : ℝ) = b^(2 * Fintype.card L) := by
  obtain ⟨k, left, right, char⟩ := h
  have hcard : Fintype.card L = 4*k := by
    simpa [mul_comm] using Fintype.card_congr left
  have hcount := k44_count_of_labels left right char
  rw [hcount, hcard, Nat.cast_pow, ← mul_assoc]
  have h8 : b^8 = 576 := by rw [show b^8 = (b^4)^2 by rw [← pow_mul], b_fourth]; norm_num
  rw [pow_mul]
  change (576 : ℝ)^k = (b^8)^k
  rw [h8]

/-- The forced-set bound needed by the four-row proof. The inputs are the exact candidate
and survival sets of `G`. Each color class is treated separately. -/
def ForcedSetBound {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] : Prop :=
  ∃ color : Block L R → Fin 7, ∀ j : Fin 7, ∀ S ⊆ (candidates G).filter (fun B => color B = j),
    (incidenceCount univ (surviving (G := G)) S : ℝ) ≤
      (b^(Fintype.card L) * g^(candidates G).card) * (1 / ((4/5) * b^6))^S.card

/-- Last-four-row bound and its equality condition from the three estimates in the paper.
`hmatch` and `hequality` are the Brégman bounds. `hcubic` and `hforced` are the paper's
cubic residual and forced-set estimates, stated on the same graph and matching types. -/
theorem four_row_bound {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G]
    (hmatch : (Fintype.card (PerfectMatching G) : ℝ) ≤ b^(Fintype.card L))
    (hequality : (Fintype.card (PerfectMatching G) : ℝ) = b^(Fintype.card L) → IsK44Union G)
    (hcubic : ∀ m : PerfectMatching G, (factorCount 3 (eraseMatching G m) : ℝ) ≤
      b^(Fintype.card L) * ρ^(surviving m).card)
    (hforced : ForcedSetBound G) :
    (factorCount 4 G : ℝ) ≤ b^(2 * Fintype.card L) ∧
      ((factorCount 4 G : ℝ) = b^(2 * Fintype.card L) ↔ IsK44Union G) := by
  classical
  let scale := b^(Fintype.card L)
  have hscale : 0 < scale := pow_pos b_pos _
  have square : b^(2 * Fintype.card L) = scale^2 := by rw [Nat.mul_comm, pow_mul]
  have hsum : (factorCount 4 G : ℝ) ≤ scale * ∑ m : PerfectMatching G, ρ^(surviving m).card := by
    rw [factorCount_succ, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hcubic m
  by_cases empty : candidates G = ∅
  · have empty_eq (m : PerfectMatching G) : surviving m = ∅ := by
      exact Finset.subset_empty.mp (empty ▸ surviving_subset m)
    simp only [empty_eq, Finset.card_empty, pow_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    have hle : (factorCount 4 G : ℝ) ≤ scale^2 := by
      rw [pow_two]
      exact hsum.trans (mul_le_mul_of_nonneg_left hmatch hscale.le)
    refine ⟨square ▸ hle, ⟨?_, k44_union_count⟩⟩
    intro h
    rw [square, pow_two] at h
    exact hequality (le_antisymm hmatch <| le_of_mul_le_mul_left (h ▸ hsum) hscale)
  · obtain ⟨color, hforce⟩ := hforced
    have hweighted : ∑ m : PerfectMatching G, ρ^(surviving m).card < scale :=
      weighted_sum_lt univ (candidates G) (surviving (G := G)) color
        (fun m _ => surviving_subset m) (Finset.nonempty_iff_ne_empty.mpr empty)
        hscale ρ_gt_one.le g_pos (by positivity)
        (weight_slack b_pos b_fourth ρ_gt_one ρ_fourth g_pos g_pow) hforce
    have hlt : (factorCount 4 G : ℝ) < b^(2 * Fintype.card L) := by
      rw [square, pow_two]
      exact hsum.trans_lt (mul_lt_mul_of_pos_left hweighted hscale)
    exact ⟨hlt.le, ⟨fun h => False.elim (hlt.ne h), k44_union_count⟩⟩

end LatinSquareBound

module

public import LatinSquareBound.ForcedMassDelete
public import LatinSquareBound.ForcedMassSym
public import LatinSquareBound.Overlap

/-! Forced matching mass for the weighted proof. For a two-edge cut an edge on one
side determines the other, and global colour symmetry gives the factor of four. -/

public section
namespace LatinSquareBound.Recurrence
open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] {B : Block L R}

namespace Mass

private theorem two_edges (h : Eligible G B) (one : (exits G B).card = 1) :
    ∃ x y, G x y ∧ forced G B =
      univ.filter (fun u : PerfectMatching G ↦ u.val x = y) := by
  obtain ⟨m, surv⟩ := h.2.2.2
  obtain ⟨x, hx⟩ := card_eq_one.mp one
  have xout : x ∈ exits G B := by simp [hx]
  obtain ⟨xin, yout⟩ := (exit_iff surv).mp xout
  let V := B.2.map m.val.symm.toEmbedding
  have ve (z) : z ∈ V ↔ m.val z ∈ B.2 := by simp [V, mem_map_equiv]
  have d : (V \ B.1).card = 1 := by
    have left : B.1 \ V = exits G B := by
      ext z
      rw [mem_sdiff, ve, exit_iff surv]
    have size : V.card = B.1.card := by rw [show V.card = B.2.card from card_map _, h.1]
    have e1 := card_sdiff_add_card_inter V B.1
    have e2 := card_sdiff_add_card_inter B.1 V
    rw [left, inter_comm] at e2
    omega
  have only := card_le_one.mp d.le
  refine ⟨x, _, m.property x, ?_⟩
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_forced]
  refine ⟨fun su ↦ su.1 x xin _ yout (m.property x), fun edge ↦ ?_⟩
  have enter : ∃ z, z ∉ B.1 ∧ u.val z ∈ B.2 := by
    by_contra! none
    have inc : B.2.map u.val.symm.toEmbedding ⊆ B.1 := by
      intro z hz
      by_contra hn
      exact none z hn (by simpa [mem_map_equiv] using hz)
    have eq := eq_of_subset_of_card_le inc (by rw [card_map, h.1])
    have hx' : x ∈ B.2.map u.val.symm.toEmbedding := eq.symm ▸ xin
    exact yout (by simpa [mem_map_equiv, edge] using hx')
  obtain ⟨z, zo, zi⟩ := enter
  have ez := surv.2 _ zi _ zo (u.property z)
  have hz : z ∈ V \ B.1 := mem_sdiff.mpr ⟨(ve z).mpr (ez.symm ▸ zi), zo⟩
  constructor
  · intro v hv y hy g
    have hv' : v ∈ exits G B := mem_filter.mpr ⟨hv, y, hy, g⟩
    have e : v = x := mem_singleton.mp (hx ▸ hv')
    exact e.symm ▸ edge.trans (surv.1 x xin y hy (e ▸ g))
  · intro y hy v hv g
    have mv := surv.2 y hy v hv g
    have hv' : v ∈ V \ B.1 := mem_sdiff.mpr ⟨(ve v).mpr (mv.symm ▸ hy), hv⟩
    have e := only v hv' z hz
    exact (congrArg u.val e).trans (ez.symm.trans ((congrArg m.val e.symm).trans mv))

theorem scale (reg : Regular G 4) (n : 13 ≤ Fintype.card L) (br : BregmanEstimate)
    (h : Eligible G B) (u v : ℝ) (hu : 0 ≤ u)
    (rate : let w := B.1.card
            let k := (exits G B).card
            u * ((w-k).factorial : ℝ) * (5/6 : ℝ)^(if k = 1 then 2 else 0) ≤ v * b^(w+k)) :
    u * ((forced G B).card : ℝ) ≤ v * b^Fintype.card L := by
  let w := B.1.card
  let k := (exits G B).card
  have hw : w ≤ 4 := h.2.2.1
  have hk : k ≤ w := card_filter_le _ _
  let r := Fintype.card L - (w+k)
  have add : w+k+r = Fintype.card L := by unfold r; omega
  refine (mul_le_mul_of_nonneg_left (delete_bound reg br h) hu).trans ?_
  refine (le_of_eq ?_).trans
    ((mul_le_mul_of_nonneg_right rate (pow_nonneg b_pos.le r)).trans_eq ?_)
  · ring
  · change v * b^(w+k) * b^r = _
    rw [mul_assoc, ← pow_add, add]

end Mass

/-- A uniform forced-event estimate; the constant 18 already suffices for a
width-four piece with two or three exits. -/
theorem forced_mass (reg : Regular G 4) (_conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (br : BregmanEstimate) (h : Eligible G B)
    (k : 2 ≤ (exits G B).card) :
    1000 * ((forced G B).card : ℝ) ≤
      (if B.1.card = 3 then 9 else if (exits G B).card = 4 then 2 else 18) * b^Fintype.card L := by
  refine Mass.scale reg n br h _ _ (by norm_num) ?_
  have lo := h.2.1
  have hi := h.2.2.1
  have k' : (exits G B).card ≤ B.1.card := card_filter_le _ _
  dsimp only
  by_cases three : B.1.card = 3
  · rw [eligible_three_exits reg h three, three]
    norm_num [Nat.factorial]
    linarith [b_pow_six.1]
  have four : B.1.card = 4 := by omega
  rw [four]
  rcases (show (exits G B).card = 2 ∨ (exits G B).card = 3 ∨ (exits G B).card = 4 by omega)
    with e | e | e
  · rw [e]
    norm_num [Nat.factorial]
    linarith [b_pow_six.1]
  · rw [e]
    norm_num [Nat.factorial]
    have h7 : 230 < b^7 := by
      rw [show 7 = 6+1 by decide, pow_succ]
      exact (show (230:ℝ) = 115*2 by norm_num).trans_lt
        ((mul_lt_mul_of_pos_left b_gt_two (by norm_num : (0 : ℝ) < 115)).trans
          (mul_lt_mul_of_pos_right b_pow_six.1 b_pos))
    linarith
  · rw [e, show 4 + 4 = 4*2 by decide, pow_mul, b_fourth]
    norm_num [Nat.factorial]

/-- When there is one exit per side, only first matchings containing both crossing
edges need positive weight. The resulting weighted identity counts every colouring. -/
theorem one_weight (reg : Regular G 4) (_conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (br : BregmanEstimate) (h : Eligible G B)
    (k : (exits G B).card = 1) :
    ∃ w : PerfectMatching G → ℝ, (∀ m, 0 ≤ w m) ∧
      (factorCount 4 G : ℝ) = (∑ m, w m * (factorCount 3 (eraseMatching G m) : ℝ)) ∧
      1000 * (∑ m, w m) ≤ 343 * b^Fintype.card L := by
  classical
  obtain ⟨x, y, g, eq⟩ := Mass.two_edges h k
  let w := fun u : PerfectMatching G ↦ if u ∈ forced G B then (4 : ℝ) else 0
  refine ⟨w, fun u ↦ by unfold w; split <;> norm_num, ?_, ?_⟩
  · have c := fixed_edge_count x y g
    rw [← eq] at c
    rw [c, Nat.cast_mul, Nat.cast_sum]
    simp only [w, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    norm_num
  · have total : (∑ m, w m) = (forced G B).card * (4 : ℝ) := by
      simp only [w, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [total, show (1000:ℝ) * ((forced G B).card * (4:ℝ)) =
      4000 * (forced G B).card by ring]
    refine Mass.scale reg n br h _ _ (by norm_num) ?_
    have lo := h.2.1
    have hi := h.2.2.1
    have four : B.1.card = 4 := by
      have h3 := eligible_three_exits reg h
      omega
    have hb : 221/100 < b := by
      apply lt_of_pow_lt_pow_left₀ 4 b_pos.le
      rw [b_fourth]
      norm_num
    dsimp only
    rw [four, k, pow_succ, b_fourth]
    norm_num [Nat.factorial]
    linarith

end LatinSquareBound.Recurrence

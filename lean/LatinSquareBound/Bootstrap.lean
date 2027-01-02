module

public import LatinSquareBound.Reduction

/-! Noncircular version of the sharp bound. The rough estimate does not use the
sharp bound. No application of four_row_general is needed for these implications. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

theorem small_width (p : List ℕ) (h : ∀ m ∈ p, 3 ≤ m) : 3 * small p ≤ p.sum := by
  induction p with
  | nil => simp [small]
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp h
    specialize ih hp
    have s : small (a :: p) = (if a ≤ 4 then 1 else 0) + small p := by
      by_cases e : a ≤ 4 <;> simp [small, e, Nat.add_comm]
    rw [s, List.sum_cons]
    split <;> omega

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

/-- Sum the Ivanov estimates for all first matchings and apply row Brégman. -/
theorem envelope (reg : Regular G 4) (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (s : ℕ) (h : ∀ m : PerfectMatching G, small (componentWidths (eraseMatching G m)) ≤ s) :
    (factorCount 4 G : ℝ) ≤ b^(2*Fintype.card L) *
      ((93/100 : ℝ)^(Fintype.card L) * (7/5 : ℝ)^s) := by
  let n := Fintype.card L
  have pm : (Nat.card (PerfectMatching G) : ℝ) ≤ b^n := by
    rw [Nat.card_eq_fintype_card]
    refine (br G).trans_eq ?_
    simp only [reg.1, prod_const, card_univ]
    have eq : ((Nat.factorial 4 : ℕ) : ℝ) ^ (1 / (4 : ℕ) : ℝ) = b := by
      change ((24 : ℕ) : ℝ) ^ (1 / (4 : ℕ) : ℝ) = b
      norm_num [b]
    rw [eq]
  have step (m : PerfectMatching G) :
      (factorCount 3 (eraseMatching G m) : ℝ) ≤ (b*(93/100))^n * (7/5 : ℝ)^s := by
    obtain ⟨hs, hm, _, bound⟩ := residual_profile reg m iv
    have k := cubic_envelope _ hm
    rw [hs] at k
    refine (Nat.cast_le.mpr bound).trans (k.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (h m))
      (pow_nonneg (mul_nonneg b_pos.le (by norm_num)) _)
  have hb := b_pos
  refine (factorCount_succ_le 3 G _ step).trans
    ((mul_le_mul_of_nonneg_right pm (by positivity)).trans_eq ?_)
  rw [mul_pow, Nat.mul_comm 2, pow_mul]
  change b^n * (b^n * _ * _) = (b^n)^2 * _
  ring

/-- Cubed rough bound for all graphs, including the doubles of large pieces. -/
theorem rough (reg : Regular G 4) (iv : ConnectedCubicEstimate) (br : BregmanEstimate) :
    (factorCount 4 G : ℝ)^3 ≤ (b^(2*Fintype.card L))^3 * (7/5 : ℝ)^(Fintype.card L) := by
  let n := Fintype.card L
  have few (m : PerfectMatching G) : small (componentWidths (eraseMatching G m)) ≤ n/3 := by
    obtain ⟨hs, hm, _, _⟩ := residual_profile reg m iv
    have sw := small_width _ hm
    rw [hs] at sw
    unfold n
    omega
  have cap := pow_le_pow_left₀ (Nat.cast_nonneg _) (envelope reg iv br _ few) 3
  rw [mul_pow, mul_pow, ← pow_mul (7/5 : ℝ)] at cap
  refine cap.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pow_nonneg b_pos.le _) _))
  have h : (93/100 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : ((93/100 : ℝ)^n)^3 ≤ 1 := pow_le_one₀ (by positivity) h
  refine (mul_le_of_le_one_left (by positivity) h3).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (by unfold n; omega)

/-- If every first matching produces at most n/6 small components, the residual
estimate alone gives strictness. -/
theorem sparse_strict (reg : Regular G 4) (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (pos : 0 < Fintype.card L)
    (few : ∀ m : PerfectMatching G, 6*small (componentWidths (eraseMatching G m)) ≤
      Fintype.card L) : (factorCount 4 G : ℝ) < b^(2*Fintype.card L) := by
  let n := Fintype.card L
  have h (m : PerfectMatching G) : small (componentWidths (eraseMatching G m)) ≤ n/6 := by
    specialize few m
    unfold n
    omega
  refine (envelope reg iv br _ h).trans_lt (mul_lt_of_lt_one_right (pow_pos b_pos _) ?_)
  apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
  rw [mul_pow, one_pow, ← pow_mul (7/5 : ℝ)]
  have hle : (7/5 : ℝ)^(n/6*6) ≤ (7/5 : ℝ)^n := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt ?_
  rw [← pow_mul, Nat.mul_comm _ 6, pow_mul, ← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) pos.ne'

/-- Dense case after cubing the squared cut inequality. The combined width
of all large pieces is t. Only the rough bound is used on their doubles. -/
theorem dense_strict {s t n : ℕ} {v : ℝ} (hs : n < 6*s) (ht : 3*s+t ≤ n)
    (cut : (3 : ℝ)^(3*s) * v^6 ≤ (b^(2*n))^6 * (7/5 : ℝ)^(2*t)) :
    v < b^(2*n) := by
  have h : (7/5 : ℝ)^(2*t) < 3^(3*s) := by
    have e := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7/5)
      (show 2*t ≤ 2*(3*s) by omega)
    rw [pow_mul _ 2 (3*s)] at e
    exact e.trans_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  have pos := pow_pos b_pos (2*n)
  apply lt_of_pow_lt_pow_left₀ 6 pos.le
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ 3^(3*s))
  exact cut.trans_lt ((mul_lt_mul_of_pos_left h (pow_pos pos 6)).trans_eq (mul_comm _ _))

/-- Squared norms for the small pieces use the five exact counts.
For every larger piece, we require only that its norm counts some regular
graph of twice its width. No extremal bound on that graph is assumed. -/
@[expose] def Doubles (n v s : ℕ) : Prop :=
  ∃ (t k : ℕ) (e : Fin t → Fin k × Fin k) (f : Fin k → (Fin t → Fin 4) → ℝ)
    (w : Fin k → ℕ),
    (∀ j, (e j).1 ≠ (e j).2) ∧ Cut.Local e f ∧ (∀ i x, 0 ≤ f i x) ∧
    (v : ℝ) = (∑ x, ∏ i, f i x) ∧ (∑ i, w i) = n ∧
    (univ.filter (fun i ↦ w i ≤ 4)).card = s ∧ (∀ i, 3 ≤ w i) ∧
    ∀ i, if w i ≤ 4 then 3 * Cut.normSq 0 e i (f i) ≤ 24^w i
         else ∃ (H : Bipartite (Fin (2*w i)) (Fin (2*w i))) (_ : DecidableRel H),
           Regular H 4 ∧ Cut.normSq 0 e i (f i) = (factorCount 4 H : ℝ)

theorem dense_from_doubles {n v s : ℕ} (hs : n < 6*s) (data : Doubles n v s)
    (iv : ConnectedCubicEstimate) (br : BregmanEstimate) : (v : ℝ) < b^(2*n) := by
  obtain ⟨t,k,e,f,w,ne,loc,nn,eq,ws,ss,lo,rep⟩ := data
  let z := fun i ↦ Cut.normSq 0 e i (f i)
  let rest := fun i ↦ if w i ≤ 4 then 0 else w i
  have hz (i : Fin k) : 0 ≤ z i := by
    unfold z Cut.normSq
    exact sum_nonneg fun x _ ↦ by split <;> positivity
  have hw : 3*s + ∑ i, rest i ≤ n := by
    have sm : (∑ i, if w i ≤ 4 then 3 else 0) = 3*s := by
      rw [← sum_filter, sum_const, ss, smul_eq_mul, mul_comm]
    rw [← sm, ← sum_add_distrib, ← ws]
    exact sum_le_sum fun i _ ↦ by unfold rest; split <;> simp [lo]
  apply dense_strict hs hw
  have each (i) : (if w i ≤ 4 then (27 : ℝ) else 1) * (z i)^3 ≤
      ((24 : ℝ)^3)^w i * ((7/5 : ℝ)^2)^rest i := by
    specialize rep i
    by_cases h : w i ≤ 4
    · rw [ite_eq_left h] at rep
      have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hz i)) rep 3
      rw [mul_pow, ← pow_mul, Nat.mul_comm (w i), pow_mul] at hp
      simpa [rest, h, show (3 : ℝ)^3 = 27 by norm_num] using hp
    · rw [ite_eq_right h] at rep
      obtain ⟨H, _, reg, he⟩ := rep
      have hq := rough reg iv br
      rw [Fintype.card_fin, show 2*(2*w i) = 4*w i by omega, pow_mul b, b_fourth,
        ← pow_mul, Nat.mul_comm (w i), pow_mul, pow_mul _ 2 (w i)] at hq
      simpa [z, he, h, rest] using hq
  have hp := prod_le_prod₀ (s := univ) (fun i _ ↦ mul_nonneg
    (show 0 ≤ if w i ≤ 4 then (27 : ℝ) else 1 by split <;> norm_num)
    (pow_nonneg (hz i) 3)) (fun i _ ↦ each i)
  rw [prod_mul_distrib, ← prod_filter, prod_const, ss, prod_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, ws, prod_pow_eq_pow_sum] at hp
  have cut : (v : ℝ)^2 ≤ ∏ i, z i := by
    rw [eq]
    exact Cut.contraction_sq 0 e f ne loc nn
  have pow6 : (b^(2*n))^6 = ((24 : ℝ)^3)^n := by
    rw [← pow_mul, show 2*n*6 = 4*(3*n) by omega, pow_mul, b_fourth, pow_mul]
  rw [pow6, pow_mul _ 3 s, show (3 : ℝ)^3 = 27 by norm_num,
    show (v : ℝ)^6 = ((v : ℝ)^2)^3 by rw [← pow_mul], pow_mul (7/5 : ℝ)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cut 3)
    (by positivity)).trans hp

/-- Strict universal bound given the graph-to-doubles construction for dense cuts.
In particular, a large double need not be smaller than the original graph. -/
theorem bootstrap_strict (reg : Regular G 4) (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (pos : 0 < Fintype.card L)
    (data : ∀ m : PerfectMatching G,
      let s := small (componentWidths (eraseMatching G m))
      Fintype.card L < 6*s → Doubles (Fintype.card L) (factorCount 4 G) s) :
    (factorCount 4 G : ℝ) < b^(2*Fintype.card L) := by
  by_cases h : ∀ m : PerfectMatching G, 6*small (componentWidths (eraseMatching G m)) ≤
      Fintype.card L
  · exact sparse_strict reg iv br pos h
  push Not at h
  obtain ⟨m, hm⟩ := h
  exact dense_from_doubles hm (data m hm) iv br

end LatinSquareBound.Recurrence

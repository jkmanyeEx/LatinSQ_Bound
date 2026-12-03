module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

namespace LatinSquareBound

open Finset

private theorem sum_powerset_pow {B : Type*} (Q : Finset B) (u : ℝ) :
    ∑ S ∈ Q.powerset, u ^ S.card = (1+u) ^ Q.card := by
  simpa using (Finset.prod_one_add (f := fun _ => u) Q).symm

/-- Number of choices for which all members of `S` survive. -/
def incidenceCount {M B : Type*} [DecidableEq B]
    (A : Finset M) (active : M → Finset B) (S : Finset B) : ℕ :=
  (A.filter fun m => S ⊆ active m).card

private theorem moment_expansion {M B : Type*} [DecidableEq B] (A : Finset M)
    (Q : Finset B) (active : M → Finset B) (u : ℝ) :
    ∑ m ∈ A, (1+u) ^ (Q ∩ active m).card =
      ∑ S ∈ Q.powerset, u ^ S.card * (incidenceCount A active S : ℝ) := by
  have filter_eq (m : M) : Q.powerset.filter (fun S => S ⊆ active m) =
      (Q ∩ active m).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_inter_iff]
  simp_rw [← sum_powerset_pow, ← filter_eq, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp [incidenceCount, mul_comm]

/-- Hölder for seven factors, by applying AM–GM after normalizing each seventh moment. -/
private theorem holder_seven {M : Type*} (A : Finset M) (f : Fin 7 → M → ℝ)
    (hf : ∀ j m, m ∈ A → 0 < f j m) :
    (∑ m ∈ A, ∏ j, f j m) ^ (7 : ℕ) ≤ ∏ j, ∑ m ∈ A, f j m ^ (7 : ℕ) := by
  classical
  by_cases empty : A = ∅
  · simp [empty]
  let T (j : Fin 7) := ∑ m ∈ A, f j m ^ (7 : ℕ)
  let root (j : Fin 7) := T j ^ (1/7 : ℝ)
  have T_pos j : 0 < T j :=
    Finset.sum_pos (fun m hm => pow_pos (hf j m hm) _) (Finset.nonempty_iff_ne_empty.mpr empty)
  have root_pos j : 0 < root j := Real.rpow_pos_of_pos (T_pos j) _
  have root_pow j : root j ^ (7 : ℕ) = T j := by
    dsimp [root]
    rw [← Real.rpow_mul_natCast (T_pos j).le]
    norm_num
  have pointwise m (hm : m ∈ A) : (∏ j, f j m / root j) ≤
      ∑ j, (1/7 : ℝ) * (f j m ^ (7 : ℕ) / T j) := by
    have h := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin 7))
      (fun _ => 1/7) (fun j => f j m ^ (7 : ℕ) / T j)
      (by norm_num) (by norm_num) (fun j _ => div_nonneg (pow_nonneg (hf j m hm).le _) (T_pos j).le)
    convert h using 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← root_pow j, ← div_pow, ← Real.rpow_natCast_mul (div_nonneg (hf j m hm).le (root_pos j).le)]
    norm_num
  let scale := ∏ j, root j
  have scale_pos : 0 < scale := Finset.prod_pos fun j _ => root_pos j
  have bound : (∑ m ∈ A, ∏ j, f j m) ≤ scale := by
    rw [← one_mul scale, ← div_le_iff₀ scale_pos, Finset.sum_div]
    simp_rw [scale, ← Finset.prod_div_distrib]
    calc
      _ ≤ ∑ m ∈ A, ∑ j, (1/7 : ℝ) * (f j m ^ (7 : ℕ) / T j) := sum_le_sum pointwise
      _ = 1 := by
        rw [Finset.sum_comm]
        have part (j : Fin 7) : (∑ m ∈ A, (1/7 : ℝ) * (f j m ^ (7 : ℕ) / T j)) = 1/7 := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          change (1/7 : ℝ) * (T j / T j) = 1/7
          rw [div_self (T_pos j).ne', mul_one]
        simp_rw [part]
        norm_num
  calc
    _ ≤ scale ^ (7 : ℕ) := pow_le_pow_left₀
      (Finset.sum_nonneg fun m hm => Finset.prod_nonneg fun j _ => (hf j m hm).le) bound _
    _ = ∏ j, T j := by dsimp only [scale]; rw [← Finset.prod_pow]; simp_rw [root_pow]

/-- The weighted sum in the four-row proof, expressed for a finite family of surviving blocks. -/
theorem weighted_sum_lt {M B : Type*} [DecidableEq B]
    (A : Finset M) (Q : Finset B) (active : M → Finset B) (color : B → Fin 7)
    (hactive : ∀ m ∈ A, active m ⊆ Q) (hq : Q.Nonempty)
    {c ρ g η : ℝ} (hc : 0 < c) (hρ : 1 ≤ ρ) (hg : 0 < g) (hη : 0 ≤ η)
    (hslack : g^7 * (1 + (ρ^7-1)*η) < 1)
    (hforced : ∀ j : Fin 7, ∀ S ⊆ Q.filter (fun b => color b = j),
      (incidenceCount A active S : ℝ) ≤ (c * g^Q.card) * η^S.card) :
    ∑ m ∈ A, ρ^(active m).card < c := by
  classical
  let classes (j : Fin 7) := Q.filter (fun b => color b = j)
  let count (j : Fin 7) (m : M) := (classes j ∩ active m).card
  let u := (ρ^7-1)*η
  let scale := c * g^Q.card
  have hpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hu₀ : 0 ≤ ρ^7-1 := sub_nonneg.mpr (one_le_pow₀ hρ)
  have hu : 0 ≤ u := mul_nonneg hu₀ hη
  have classes_card : ∑ j, (classes j).card = Q.card :=
    (Finset.card_eq_sum_card_fiberwise (f := color) (t := univ) (by simp)).symm
  have active_card m (hm : m ∈ A) : ∑ j, count j m = (active m).card := by
    have equal j : classes j ∩ active m = (active m).filter (fun b => color b = j) := by
      ext b
      have : b ∈ active m → b ∈ Q := fun hb => hactive m hm hb
      simp [classes]
      tauto
    simpa only [count, equal] using
      (Finset.card_eq_sum_card_fiberwise (s := active m) (f := color) (t := univ) (by simp)).symm
  have moment j : ∑ m ∈ A, (ρ^count j m)^(7 : ℕ) ≤ scale * (1+u)^(classes j).card := by
    simp_rw [← pow_mul, Nat.mul_comm _ 7, pow_mul ρ 7]
    have expand := moment_expansion A (classes j) active (ρ^7-1)
    rw [show 1 + (ρ^7-1) = ρ^7 by ring] at expand
    change ∑ m ∈ A, (ρ^7)^((classes j ∩ active m).card) ≤ _
    rw [expand]
    calc
      _ ≤ ∑ S ∈ (classes j).powerset, (ρ^7-1)^S.card * (scale * η^S.card) :=
        sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (hforced j S (mem_powerset.mp hs))
          (pow_nonneg hu₀ _)
      _ = scale * (1+u)^(classes j).card := by
        rw [← sum_powerset_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [show u = (ρ^7-1)*η by rfl, mul_pow]
        ring
  have bound := holder_seven A (fun j m => ρ^(count j m)) (fun j m _ => pow_pos hpos _)
  have rewrite_sum : (∑ m ∈ A, ∏ j, ρ^(count j m)) = ∑ m ∈ A, ρ^(active m).card := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum, active_card m hm]
  rw [rewrite_sum] at bound
  apply lt_of_pow_lt_pow_left₀ 7 hc.le
  calc
    _ ≤ ∏ j : Fin 7, ∑ m ∈ A, (ρ^count j m)^(7 : ℕ) := bound
    _ ≤ ∏ j : Fin 7, scale * (1+u)^(classes j).card :=
      Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun m _ => by positivity) (fun j _ => moment j)
    _ = c^7 * (g^7 * (1+u))^Q.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, classes_card]
      dsimp only [scale]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm Q.card 7, mul_assoc]
    _ < c^7 := by
      have small : (g^7 * (1+u))^Q.card < 1 := pow_lt_one₀ (by positivity) hslack hq.card_pos.ne'
      nlinarith only [mul_lt_mul_of_pos_left small (pow_pos hc 7)]

set_option maxRecDepth 2048 in
/-- Integer-power check for the constants in the weighted-sum argument. -/
theorem weight_slack {b ρ g : ℝ} (hb : 0 < b) (hb4 : b^4 = 24)
    (hρ : 1 < ρ) (hρ4 : ρ^4 = 3/2) (hg : 0 < g) (hg79 : g^79 = 4/5) :
    g^7 * (1 + (ρ^7-1) * (1 / ((4/5) * b^6))) < 1 := by
  have hb6 : 100 < b^6 := by
    have h : (b^6)^2 = (24 : ℝ)^3 := by rw [← pow_mul, show 6*2 = 4*3 by decide, pow_mul, hb4]
    apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hb.le _)
    rw [h]
    norm_num
  have hρ7 : ρ^7 < 9/4 := calc
    _ < ρ^8 := pow_lt_pow_right₀ hρ (by decide)
    _ = (ρ^4)^2 := by rw [← pow_mul]
    _ = _ := by rw [hρ4]; norm_num
  have hden : (80 : ℝ) < (4/5)*b^6 := by linarith only [hb6]
  have hu : (ρ^7-1) * (1 / ((4/5)*b^6)) < 1/64 := by
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).2
    linarith only [hρ7, hden]
  have h79 : (g^7 * (65/64))^79 < (1 : ℝ)^79 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 7 79, pow_mul, hg79]
    simp only [div_pow, div_mul_div_comm, one_pow]
    have hpos : 0 < (5 : ℝ)^7 * 64^79 := mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
    apply (div_lt_one hpos).mpr
    exact_mod_cast (show (4 : ℕ)^7 * 65^79 < 5^7 * 64^79 by decide)
  exact (mul_lt_mul_of_pos_left (show 1 + _ < (65/64 : ℝ) by linarith only [hu]) (pow_pos hg 7)).trans
    (lt_of_pow_lt_pow_left₀ 79 zero_le_one h79)

end LatinSquareBound

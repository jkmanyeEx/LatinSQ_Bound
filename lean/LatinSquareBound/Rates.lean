module

public import LatinSquareBound.Reduction
public meta import LatinSquareBound.Finite

/-! Rational interpolation of a cubic component bound and a cut bound.
The iteration variable is a rate for every connected graph at once. -/

public section
namespace LatinSquareBound.Recurrence.Rates
open LatinSquareBound.Finite

/-- Upper bounds for the double of a connected residual component. -/
@[expose] def cap (x : ℚ) (tight : Bool) (m : ℕ) : ℚ :=
  if m = 3 then 4608 else if m = 4 then 82944 else if m = 5 then 3096576
  else if m = 6 ∧ tight then 62000000 else x^(2*m)

theorem cap_nonneg {x : ℚ} (hx : 0 ≤ x) (t : Bool) (m : ℕ) : 0 ≤ cap x t m := by
  unfold cap
  split_ifs <;> positivity

private theorem growth {m : ℕ} (hm : 7 ≤ m) :
    (24:ℚ)^m * (cubicBound m : ℚ)^4 ≤ (445/100:ℚ)^(4*m) := by
  have h (i : ℕ) : (24:ℚ)^(7+i) * (cubicBound (7+i) : ℚ)^4 ≤
      (445/100:ℚ)^(4*(7+i)) := by
    induction i using Nat.twoStepInduction with
    | zero => norm_num [cubicBound]
    | one => norm_num [cubicBound]
    | more i ih _ =>
      rw [show 7 + (i+2) = 7+i+2 by omega]
      have step : cubicBound (7+i+2) ≤ 4 * cubicBound (7+i) := by
        unfold cubicBound
        rw [pow_add, show (7+i+2)%2 = (7+i)%2 by omega]
        split <;> omega
      have hd : (cubicBound (7+i+2) : ℚ) ≤ 4 * (cubicBound (7+i) : ℚ) := by
        exact_mod_cast step
      calc
        _ ≤ (24:ℚ)^(7+i+2) * (4 * (cubicBound (7+i) : ℚ))^4 := by gcongr
        _ = (24:ℚ)^(7+i) * (cubicBound (7+i) : ℚ)^4 * (24^2*4^4) := by
          rw [pow_add]; ring
        _ ≤ (445/100:ℚ)^(4*(7+i)) * (445/100:ℚ)^8 :=
          mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
        _ = _ := by rw [← pow_add, show 4*(7+i)+8 = 4*(7+i+2) by omega]
  simpa only [show 7+(m-7) = m by omega] using h (m-7)

@[expose] def slope (t : Bool) : ℚ := if t then 445/100 else 452/100

/-- A single interpolation step with rational coefficients. -/
structure Step (t : Bool) (x y : ℚ) : Prop where
  hx : 0 ≤ x
  hy : 449/100 ≤ y
  change : slope t * x^3 ≤ y^4

private theorem cell {x y : ℚ} {t : Bool} (s : Step t x y) {m : ℕ} (hm : 3 ≤ m) :
    (24:ℚ)^m * (cubicBound m : ℚ)^4 * cap x t m ^ 6 ≤ y^(16*m) := by
  have hx := s.hx
  have base : ∀ j : ℕ, (449/100:ℚ)^j ≤ y^j :=
    fun j ↦ pow_le_pow_left₀ (by norm_num) s.hy j
  by_cases low : m ≤ 5
  · refine le_trans ?_ (base _)
    interval_cases m <;> norm_num [cap, cubicBound]
  by_cases h : m = 6 ∧ t = true
  · obtain ⟨rfl, rfl⟩ := h
    exact le_trans (by norm_num [cap, cubicBound]) (base _)
  have growth' : (24:ℚ)^m * (cubicBound m : ℚ)^4 ≤ (slope t)^(4*m) := by
    by_cases e : m = 6
    · have et : t = false := by cases t <;> simp_all
      subst m t
      norm_num [slope, cubicBound]
    · exact (growth (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) (by cases t <;> norm_num [slope]) _)
  have c : cap x t m = x^(2*m) := by
    simp [cap, show m ≠ 3 by omega, show m ≠ 4 by omega, show m ≠ 5 by omega, h]
  rw [c]
  refine (mul_le_mul_of_nonneg_right growth' (by positivity : (0:ℚ) ≤ (x^(2*m))^6)).trans ?_
  rw [← pow_mul, show 2*m*6 = 3*(4*m) by omega, pow_mul x, ← mul_pow,
    show 16*m = 4*(4*m) by omega, pow_mul y]
  have hpos : 0 ≤ slope t := by cases t <;> norm_num [slope]
  exact pow_le_pow_left₀ (by positivity) s.change _

private theorem product {x y : ℚ} {t : Bool} (s : Step t x y)
    (p : List ℕ) (lo : ∀ m ∈ p, 3 ≤ m) :
    (24:ℚ)^p.sum * ((p.map cubicBound).prod : ℚ)^4 *
      (p.map (cap x t)).prod^6 ≤ y^(16*p.sum) := by
  induction p with
  | nil => simp
  | cons m p ih =>
    obtain ⟨hm, hp⟩ := List.forall_mem_cons.mp lo
    rw [List.sum_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Nat.cast_mul, pow_add, Nat.mul_add, pow_add]
    have hpos : 0 ≤ y := by linarith [s.hy]
    have H := mul_le_mul (cell s hm) (ih hp)
      (by positivity) (by positivity : (0:ℚ) ≤ y^(16*m))
    exact le_trans (le_of_eq (by ring)) H

/-- A single residual partition controls the full sum and its square simultaneously. -/
structure Witness (n v : ℕ) (x : ℚ) (t : Bool) (p : List ℕ) : Prop where
  total : p.sum = n
  lower : ∀ m ∈ p, 3 ≤ m
  sorted : p.Pairwise (· ≤ ·)
  cubic : (v:ℚ)^4 ≤ (82/100:ℚ)^4 * 24^n * ((p.map cubicBound).prod : ℚ)^4
  cut : (v:ℚ)^2 ≤ (p.map (cap x t)).prod
  fives : p = [5,5,5] → (v:ℚ)^2 ≤ 1352^3 * (36^3)^2

variable {n v : ℕ} {x y : ℚ} {t : Bool} {p : List ℕ}

theorem improve (s : Step t x y) (w : Witness n v x t p) : (v:ℚ) ≤ y^n := by
  have hy : 0 ≤ y := by linarith [s.hy]
  have h : (v:ℚ)^4 ≤ 24^n * ((p.map cubicBound).prod : ℚ)^4 := by
    refine w.cubic.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hh := product s p w.lower
  rw [w.total] at hh
  apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
  rw [← pow_mul, Nat.mul_comm n]
  calc
    _ = (v:ℚ)^4 * ((v:ℚ)^2)^6 := by ring
    _ ≤ _ := (mul_le_mul h (pow_le_pow_left₀ (by positivity) w.cut 6)
      (by positivity) (by positivity)).trans hh

private def checks (n : ℕ) (x limit : ℚ) (p : List ℕ) : Bool :=
  decide ((82/100:ℚ)^4 * 24^n * ((p.map cubicBound).prod : ℚ)^4 < limit^4 ∨
    (p.map (cap x false)).prod < limit^2 ∨ p = [5,5,5])

private theorem checks12 :
    (partitions 12 3).all (checks 12 (458/100) 62000000) = true := by native_decide

private theorem checks15 :
    (partitions 15 3).all (checks 15 (449/100) 4586471424) = true := by native_decide

private theorem use_checks {lim : ℚ} (pos : 0 ≤ lim) (w : Witness n v x false p)
    (h : (partitions n 3).all (checks n x lim) = true)
    (exc : n = 15 → (1352:ℚ)^3 * (36^3)^2 < lim^2) : (v:ℚ) < lim := by
  have mem : p ∈ partitions n 3 := w.total ▸
    partitions_complete p 3 (fun i hi ↦ ⟨by have := w.lower i hi; omega, w.lower i hi⟩) w.sorted
  have k := List.all_eq_true.mp h p mem
  rw [checks, decide_eq_true_eq] at k
  rcases k with k | k | k
  · exact lt_of_pow_lt_pow_left₀ 4 (by positivity) (w.cubic.trans_lt k)
  · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (w.cut.trans_lt k)
  · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((w.fives k).trans_lt
      (exc (by rw [← w.total, k]; rfl)))

theorem twelve (w : Witness 12 v (458/100) false p) : (v:ℚ) ≤ 62000000 :=
  (use_checks (by norm_num) w checks12 (by decide)).le

theorem fifteen (w : Witness 15 v (449/100) false p) : v < target 15 := by
  have h : (v:ℚ) < 4586471424 := use_checks (by norm_num) w checks15 (by norm_num)
  exact_mod_cast (show (v:ℚ) < (target 15:ℚ) by simpa [target, base] using h)

/-- For all connected widths at once, first reach 4.58, then reuse the width-twelve
estimate at the last five steps. No estimate is obtained by induction on width. -/
theorem iterate (P : ℚ → Prop) (h0 : P 6)
    (step : ∀ (t : Bool) {x y : ℚ}, Step t x y → (t = true → P (458/100)) → P x → P y) :
    P (449/100) := by
  have h1 : P (5590/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h0
  have h2 : P (5301/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h1
  have h3 : P (5094/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h2
  have h4 : P (4945/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h3
  have h5 : P (4836/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h4
  have h6 : P (4755/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h5
  have h7 : P (4696/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h6
  have h8 : P (4652/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h7
  have h9 : P (4619/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h8
  have h10 : P (4595/1000) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h9
  have h11 : P (458/100) :=
    step false (by constructor <;> norm_num [slope]) (by simp) h10
  have h12 : P (4548/1000) :=
    step true (by constructor <;> norm_num [slope]) (fun _ ↦ h11) h11
  have h13 : P (4524/1000) :=
    step true (by constructor <;> norm_num [slope]) (fun _ ↦ h11) h12
  have h14 : P (4506/1000) :=
    step true (by constructor <;> norm_num [slope]) (fun _ ↦ h11) h13
  have h15 : P (4492/1000) :=
    step true (by constructor <;> norm_num [slope]) (fun _ ↦ h11) h14
  have h16 : P (449/100) :=
    step true (by constructor <;> norm_num [slope]) (fun _ ↦ h11) h15
  exact h16

/-- The exceptional residue at width fifteen has a separate partition check. -/
theorem beats {n : ℕ} (lo : 12 ≤ n) (ne : n ≠ 15) :
    (449/100:ℚ)^n < (target n:ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 19
    · interval_cases n <;> first | contradiction | norm_num [target, base]
    have hi := ih (n-4) (by omega) (by omega) (by omega)
    have step : target n = 576 * target (n-4) := by
      simpa only [show n-4+4 = n by omega] using target_step (n := n-4) (by omega)
    rw [step, Nat.cast_mul, show (449/100:ℚ)^n = (449/100:ℚ)^4 * (449/100:ℚ)^(n-4)
      by rw [← pow_add, Nat.add_sub_of_le (by omega : 4 ≤ n)]]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by norm_num) hi (by positivity) (by norm_num)

end LatinSquareBound.Recurrence.Rates

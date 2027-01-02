module

public import LatinSquareBound.Rates
public import LatinSquareBound.Star
public import LatinSquareBound.Bootstrap
public import LatinSquareBound.Exact
public import LatinSquareBound.Crossing

/-! From a maximizing first matching to a rational witness. -/
public section
namespace LatinSquareBound.Recurrence.Rates
open Finset

/-- The same exponential bound at every connected width ≥ 12. -/
@[expose] def Bound (x : ℚ) : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G], Regular G 4 → (asSimpleGraph G).Connected →
    12 ≤ Fintype.card L → (factorCount 4 G : ℚ) ≤ x^Fintype.card L

@[expose] def AtTwelve : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G], Regular G 4 → (asSimpleGraph G).Connected →
    Fintype.card L = 12 → (factorCount 4 G : ℚ) ≤ 62000000

theorem start (iv : ConnectedCubicEstimate) (br : BregmanEstimate) : Bound 6 := by
  intro L R _ _ _ _ G _ reg _ _
  have k := rough reg iv br
  have h : (b^2)^3 * (7/5:ℝ) ≤ 6^3 := by
    rw [← pow_mul, show 2*3 = 6 by decide]
    linarith [b_pow_six.2]
  have u := pow_le_pow_left₀ (by positivity) h (Fintype.card L)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at u
  have real : (factorCount 4 G : ℝ) ≤ (6:ℝ)^Fintype.card L := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    refine k.trans ?_
    simpa only [← pow_mul, mul_assoc, mul_comm, mul_left_comm] using u
  exact_mod_cast (show factorCount 4 G ≤ 6^Fintype.card L by exact_mod_cast real)

/-- Two consequences of a single matching cut, used only for a maximizing residual. -/
@[expose] def CutBounds (x : ℚ) (t : Bool) (v pm : ℕ) (p : List ℕ) : Prop :=
  (v:ℚ)^2 ≤ (p.map (cap x t)).prod ∧
  (p = [5,5,5] → pm^2 ≤ 1352^3)

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

/-- Choose a perfect matching maximizing the *actual* number of residual colorings.
The same list of widths provides both bounds. -/
theorem choose (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 12 ≤ Fintype.card L) (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (pos : 0 < factorCount 4 G) {x : ℚ} {t : Bool}
    (cut : ∀ m : PerfectMatching G, CutBounds x t
      (factorCount 4 G) (Nat.card (PerfectMatching G)) (componentWidths (eraseMatching G m))) :
    ∃ p, Witness (Fintype.card L) (factorCount 4 G) x t p := by
  have ne : (univ : Finset (PerfectMatching G)).Nonempty := by
    by_contra h
    change 0 < factorCount (3+1) G at pos
    rw [factorCount_succ, not_nonempty_iff_eq_empty.mp h, sum_empty] at pos
    omega
  obtain ⟨m, _, hm⟩ := exists_max_image univ
    (fun a : PerfectMatching G ↦ factorCount 3 (eraseMatching G a)) ne
  let p := componentWidths (eraseMatching G m)
  let J := (p.map Finite.cubicBound).prod
  obtain ⟨total, lower, sorted, hc⟩ := residual_profile reg m iv
  have hsum : factorCount 4 G ≤ Nat.card (PerfectMatching G) * J :=
    factorCount_succ_le 3 G J (fun a ↦ by simpa using (hm a (mem_univ a)).trans hc)
  have hpm : (Nat.card (PerfectMatching G) : ℝ) ≤ 82/100*b^Fintype.card L := by
    rw [Nat.card_eq_fintype_card]
    exact (star_bound reg conn (by omega) br).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg b_pos.le _))
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpm 4
  rw [mul_pow, ← pow_mul, Nat.mul_comm (Fintype.card L), pow_mul, b_fourth] at h4
  have u : (Nat.card (PerfectMatching G) : ℚ)^4 ≤ (82/100:ℚ)^4 * 24^Fintype.card L := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h4
  obtain ⟨d, five⟩ := cut m
  refine ⟨p, total, lower, sorted, ?_, d, ?_⟩
  · have top : (factorCount 4 G : ℚ) ≤ (Nat.card (PerfectMatching G) : ℚ) * (J : ℚ) := by
      exact_mod_cast hsum
    refine (pow_le_pow_left₀ (by positivity) top 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  · intro hp
    have hJ : J = 36^3 := by unfold J; rw [hp]; decide
    have h := Nat.pow_le_pow_left hsum 2
    rw [mul_pow, hJ] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ (five hp))

/-- The product of the two bounds is valid even if the cutting matching leaves a
single component. In this case the rate from the previous step suffices. -/
theorem single {x : ℚ} (hx : Bound x) (t : Bool) (reg : Regular G 4)
    (conn : (asSimpleGraph G).Connected) (n : 12 ≤ Fintype.card L)
    (m : PerfectMatching G) (total : (componentWidths (eraseMatching G m)).sum = Fintype.card L)
    [Subsingleton (asSimpleGraph (eraseMatching G m)).ConnectedComponent] :
    CutBounds x t (factorCount 4 G) (Nat.card (PerfectMatching G))
      (componentWidths (eraseMatching G m)) := by
  classical
  let H := eraseMatching G m
  let C := (asSimpleGraph H).ConnectedComponent
  have ne : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  let i : C := leftComponent H (Classical.choice ne)
  let _ : Fintype C := Fintype.ofFinite _
  have one : (univ : Finset C) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  have singleP : componentWidths H = [Nat.card (Fiber (leftComponent H) i)] := by
    change ((univ : Finset C).val.map fun j ↦ Nat.card (Fiber (leftComponent H) j)).sort
      (· ≤ ·) = _
    rw [one]
    simp
  change (componentWidths H).sum = _ at total
  rw [singleP, List.sum_singleton] at total
  rw [total] at singleP
  change CutBounds x t _ _ (componentWidths H)
  rw [singleP]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (hx G reg conn n) 2
  rw [← pow_mul, Nat.mul_comm] at h
  refine ⟨?_, by simp⟩
  simpa [cap, show Fintype.card L ≠ 3 by omega, show Fintype.card L ≠ 4 by omega,
    show Fintype.card L ≠ 5 by omega, show Fintype.card L ≠ 6 by omega] using h

end LatinSquareBound.Recurrence.Rates

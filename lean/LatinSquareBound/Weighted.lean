module

public import LatinSquareBound.EventCount
public import LatinSquareBound.ForcedMass
public import LatinSquareBound.PMPiece
public import LatinSquareBound.RealCuts
public import LatinSquareBound.RateCuts
public import LatinSquareBound.Seeds

/-! Discharge both graph obligations of the original, weighted-matching proof.
This route does not use the exponential improvement or the final maximum. -/

public section
namespace LatinSquareBound.Recurrence
open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G]

private theorem event_mass (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (br : BregmanEstimate)
    (k : ∀ B ∈ events G, 2 ≤ (exits G B).card) :
    1000 * ((badSet G).card:ℝ) ≤ ((∑ B ∈ events G, charge G B : ℕ):ℝ) * b^Fintype.card L := by
  classical
  have hu : (badSet G).card ≤ ∑ B ∈ events G, (forced G B).card := card_biUnion_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu)
    (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, sum_mul]
  refine sum_le_sum fun B h ↦ ?_
  have bd := forced_mass reg conn n br (occurs_eligible reg (mem_events.mp h)) (k B h)
  simpa [charge, apply_ite (Nat.cast : ℕ → ℝ)] using bd

private theorem fives_mass (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (iv : ConnectedCubicEstimate) (br : BregmanEstimate)
    (mw : McKayWanless) (m : PerfectMatching G)
    (p : componentWidths (eraseMatching G m) = [5,5,5]) :
    1000 * (Fintype.card (PerfectMatching G):ℝ) ≤ 343 * b^Fintype.card L := by
  have total := (residual_profile reg m iv).1
  rw [p] at total
  have len : Fintype.card L = 15 := total.symm
  have five := (Rates.cut_for (t := false) (Rates.start iv br)
    (by simp) iv (seeds mw) reg conn (by omega) m).2 p
  rw [Nat.card_eq_fintype_card] at five
  have h : (Fintype.card (PerfectMatching G):ℝ)^2 ≤ 1352^3 := by exact_mod_cast five
  have hb := b_pos
  rw [len]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, ← pow_mul b, Nat.mul_comm 15, pow_mul, b_fourth,
    show (Fintype.card (PerfectMatching G):ℝ)^4 =
      ((Fintype.card (PerfectMatching G):ℝ)^2)^2 by ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by norm_num : (0:ℝ) ≤ 1000^4)).trans (by norm_num)

private theorem ordinary_pair (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (hi : Fintype.card L < 32) (br : BregmanEstimate)
    (k : ∀ B ∈ events G, 2 ≤ (exits G B).card) :
    ∃ p e : ℕ, (p,e) ∈ limits (Fintype.card L) ∧
      1000 * (Fintype.card (PerfectMatching G):ℝ) ≤ p * b^Fintype.card L ∧
      1000 * ((badSet G).card:ℝ) ≤ e * b^Fintype.card L := by
  classical
  have val : ∀ B ∈ events G, Eligible G B :=
    fun _ h ↦ occurs_eligible reg (mem_events.mp h)
  obtain ⟨all, few⟩ := total_charge reg (events G) val
  have mass := event_mass reg conn n br k
  have transfer (e : ℕ) (h : ∑ B ∈ events G, charge G B ≤ e) :
      1000 * ((badSet G).card:ℝ) ≤ e * b^Fintype.card L :=
    mass.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pow_pos b_pos _).le)
  by_cases zero : events G = ∅
  · refine ⟨810, 0, by simp [limits], ?_, transfer 0 (by simp [zero])⟩
    have hp := star_bound reg conn (by omega) br
    push_cast
    linarith only [hp]
  by_cases triples : ∀ B ∈ events G, B.1.card = 3
  · obtain ⟨B,h⟩ := nonempty_iff_ne_empty.mpr zero
    have v := pm_piece reg conn n br (mem_events.mp h) (k B h)
    specialize few triples
    refine ⟨760, if Fintype.card L = 15 then 45 else 240, by simp [limits], ?_,
      transfer _ (by split <;> omega)⟩
    simpa [triples B h] using v
  push Not at triples
  obtain ⟨B,h,ne⟩ := triples
  have v := pm_piece reg conn n br (mem_events.mp h) (k B h)
  refine ⟨690, if Fintype.card L = 15 then 120 else 240, by simp [limits], ?_,
    transfer _ (by split <;> omega)⟩
  simpa [ne] using v

/-- The original matching estimate on the actual canonical partition at every
width in its domain. No restriction on the number of small components is needed. -/
theorem matching_estimates (reg : Regular G 4) (conn : (asSimpleGraph G).Connected)
    (n : 13 ≤ Fintype.card L) (hi : Fintype.card L < 32)
    (br : BregmanEstimate) (iv : ConnectedCubicEstimate) (mw : McKayWanless) :
    MatchingEstimates G (Fintype.card L)
      (fun m ↦ componentWidths (eraseMatching G m)) := by
  classical
  have total : (factorCount 4 G:ℝ) =
      ∑ m : PerfectMatching G, (1:ℝ) * (factorCount 3 (eraseMatching G m):ℝ) := by
    change (factorCount (3+1) G:ℝ) = _
    simp [factorCount_succ]
  by_cases f : ∃ m : PerfectMatching G, componentWidths (eraseMatching G m) = [5,5,5]
  · obtain ⟨m,hm⟩ := f
    have five := fives_mass reg conn iv br mw m hm
    refine ⟨343,343,fun _ ↦ 1,univ,by simp [limits], fun _ ↦ by norm_num, total,
      ?_, ?_, by simp⟩ <;> simpa using five
  by_cases one : ∃ B ∈ events G, (exits G B).card = 1
  · obtain ⟨B,h,k⟩ := one
    obtain ⟨w,pos,eq,pm⟩ := one_weight reg conn n br (occurs_eligible reg (mem_events.mp h)) k
    refine ⟨343,343,w,univ,by simp [limits],pos,eq,?_,?_,by simp⟩ <;> simpa using pm
  have many (B) (h : B ∈ events G) : 2 ≤ (exits G B).card := by
    have t := positive_exits reg conn n (mem_events.mp h)
    have ne : (exits G B).card ≠ 1 := fun e ↦ one ⟨B,h,e⟩
    omega
  obtain ⟨p,e,bounds,pm,bad⟩ := ordinary_pair reg conn n hi br many
  refine ⟨p,e,fun _ ↦ 1,badSet G,bounds,fun _ ↦ by norm_num,total,?_,?_,?_⟩
  · simpa using pm
  · simpa using bad
  · exact fun m hm ↦ ⟨outside reg iv m hm, fun h ↦ f ⟨m,h⟩⟩

/-- Both graph inputs in the earlier reduction are theorems. -/
theorem graph_inputs (br : BregmanEstimate) (iv : ConnectedCubicEstimate)
    (mw : McKayWanless) : GraphInputs := by
  intro L R _ _ _ _ G _ reg conn n _
  exact ⟨fun m _ ↦ cut_data_of_matching reg conn (by omega) m iv br,
    fun hi _ ↦ matching_estimates reg conn n hi br iv mw⟩

end LatinSquareBound.Recurrence

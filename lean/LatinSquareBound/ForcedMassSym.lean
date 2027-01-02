module

public import LatinSquareBound.GlueLabels
public import LatinSquareBound.Events

/-! Uniformity of the colour on a fixed edge, in the ordered-factor model. -/

public section
noncomputable section
namespace LatinSquareBound.Recurrence

open Finset

variable {L R : Type} {G : Bipartite L R}

/-- A global permutation of colours preserves incidence and coverage. -/
private theorem reorder (c : OrderedFactors 4 G) (p : Equiv.Perm (Fin 4)) :
    ∃ d : OrderedFactors 4 G, factorRows d = (factorRows c) ∘ p := by
  obtain ⟨inj, cv⟩ := Glue.rows_spec c
  refine ⟨_, factorRows_ofRows ((factorRows c) ∘ p) (fun x ↦ (inj x).comp p.injective) ?_⟩
  intro x y
  rw [cv]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨p.symm j, by simp [hj]⟩, fun ⟨j, hj⟩ ↦ ⟨p j, hj⟩⟩

private theorem fixed_swap (x : L) (y : R) (i : Fin 4) :
    Nat.card {c : OrderedFactors 4 G // factorRows c i x = y} =
      Nat.card {c : OrderedFactors 4 G // factorRows c 0 x = y} := by
  let p := Equiv.swap 0 i
  choose f hf using fun c : OrderedFactors 4 G ↦ reorder c p
  have invol (c) : f (f c) = c := by
    apply Glue.rows_inj
    funext j
    simp [hf, p]
  refine Nat.card_congr ⟨fun c ↦ ⟨f c.val, ?_⟩, fun c ↦ ⟨f c.val, ?_⟩,
    fun c ↦ Subtype.ext (invol _), fun c ↦ Subtype.ext (invol _)⟩
  · simpa [hf, p] using c.property
  · simpa [hf, p] using c.property

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableRel G]

/-- Prescribing colour zero on a chosen edge divides the count by exactly four. -/
theorem fixed_edge_count (x : L) (y : R) (h : G x y) :
    factorCount 4 G =
      4 * ∑ m ∈ univ.filter (fun m : PerfectMatching G ↦ m.val x = y),
        factorCount 3 (eraseMatching G m) := by
  classical
  choose colour hc using fun c : OrderedFactors 4 G ↦ (Glue.rows_spec c).2 x y |>.mp h
  have defn (c : OrderedFactors 4 G) (i) : colour c = i ↔ factorRows c i x = y :=
    ⟨fun he ↦ he ▸ hc c, fun he ↦ (Glue.rows_spec c).1 x ((hc c).trans he.symm)⟩
  let zero := { c : OrderedFactors 4 G // factorRows c 0 x = y }
  have fibers (i) : Nat.card { c // colour c = i } = Nat.card zero := by
    refine Eq.trans ?_ (fixed_swap (G := G) x y i)
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun c ↦ defn c i))
  let group := {m : PerfectMatching G // m.val x = y}
  have cards : Nat.card zero =
      Nat.card (Σ m : group, OrderedFactors 3 (eraseMatching G m.val)) := by
    refine Nat.card_congr ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      change (Σ m : PerfectMatching G, OrderedFactors 3 (eraseMatching G m)) at c
      obtain ⟨m, v⟩ := c
      exact ⟨⟨m, by simpa [factorRows] using hc⟩, v⟩
    · rintro ⟨⟨m, hm⟩, v⟩
      exact ⟨⟨m, v⟩, by simpa [factorRows] using hm⟩
    · rintro ⟨c, hc⟩
      change (Σ m : PerfectMatching G, OrderedFactors 3 (eraseMatching G m)) at c
      obtain ⟨m, v⟩ := c
      rfl
    · rintro ⟨⟨m, hm⟩, v⟩
      rfl
  rw [factorCount_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv colour), Nat.card_sigma]
  simp only [fibers, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, cards,
    Nat.card_sigma]
  congr 1
  rw [sum_subtype _ (p := fun m : PerfectMatching G ↦ m.val x = y) (by simp)]
  exact sum_congr rfl fun m _ ↦ (factorCount_card 3 (eraseMatching G m.val)).symm

end LatinSquareBound.Recurrence

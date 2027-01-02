module

public import LatinSquareBound.Graph
public meta import LatinSquareBound.Graph

/-! Small witnesses in the graph model. After the first matching, restrict
the candidate permutations instead of regenerating the entire symmetric group. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

/-- Represent the small extremizers directly in the graph model. -/
def fromRows {n : ℕ} (rows : Fin n → ℕ) : Bipartite (Fin n) (Fin n) :=
  fun x y ↦ (rows x).testBit y.val = true

instance {n : ℕ} (rows : Fin n → ℕ) : DecidableRel (fromRows rows) :=
  fun x y ↦ inferInstanceAs (Decidable ((rows x).testBit y.val = true))

abbrev five : Bipartite (Fin 5) (Fin 5) := fromRows ![30, 29, 27, 23, 15]
abbrev six : Bipartite (Fin 6) (Fin 6) := fromRows ![60, 60, 51, 51, 15, 15]
abbrev seven : Bipartite (Fin 7) (Fin 7) := fromRows ![120, 120, 120, 15, 23, 39, 71]

theorem five_regular : Regular five 4 := by unfold Regular; native_decide
theorem six_regular : Regular six 4 := by unfold Regular; native_decide
theorem seven_regular : Regular seven 4 := by unfold Regular; native_decide

section

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] def perms (G : Bipartite X X) [DecidableRel G] : Finset (Equiv.Perm X) :=
  univ.filter fun p ↦ ∀ x, G x (p x)

@[expose] def choices : ℕ → Finset (Equiv.Perm X) → ℕ
  | 0, _ => 1
  | d+1, s => ∑ p ∈ s, choices d (s.filter fun q ↦ ∀ x, p x ≠ q x)

theorem count_eq {d : ℕ} {G : Bipartite X X} [DecidableRel G] (h : Regular G d) :
    factorCount d G = choices d (perms G) := by
  induction d generalizing G with
  | zero =>
    have empty : ∀ x y, ¬ G x y := by
      intro x y hy
      have he := card_eq_zero.mp (h.1 x)
      have hm := mem_leftNeighbors.mpr hy
      simp [he] at hm
    rw [factorCount, choices, ite_eq_left empty]
  | succ d ih =>
    rw [factorCount_succ, choices]
    refine sum_bij (fun p _ ↦ p.val) (fun p _ ↦ mem_filter.mpr ⟨mem_univ _, p.property⟩)
      (fun _ _ _ _ e ↦ Subtype.ext e) ?_ ?_
    · intro q hq
      exact ⟨⟨q, (mem_filter.mp hq).2⟩, mem_univ _, rfl⟩
    · intro p _
      have he : perms (eraseMatching G p) =
          (perms G).filter (fun q ↦ ∀ x, p.val x ≠ q x) := by
        ext q
        simp [perms, eraseMatching, forall_and]
      rw [ih (regular_erase h p), he]

end

theorem five_count : factorCount 4 five = 1344 := by
  rw [count_eq five_regular]
  native_decide

theorem six_count : factorCount 4 six = 5376 := by
  rw [count_eq six_regular]
  native_decide

theorem seven_count : factorCount 4 seven = 13824 := by
  rw [count_eq seven_regular]
  native_decide

end LatinSquareBound.Recurrence

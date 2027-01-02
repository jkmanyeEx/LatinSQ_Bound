module

public import LatinSquareBound.Extremal

/-! A finite matching can be cached together with the bit mask of its edges.
Disjointness of two permutations is exactly the vanishing of the mask intersection. -/
public section
namespace LatinSquareBound.Pieces

open Finset Recurrence

private abbrev V := Fin 4 ⊕ Fin 4

private def row : V → ℕ
  | .inl x => x.val
  | .inr x => 4 + x.val

private def index (x y : V) := 8 * row x + row y

private theorem index_injective : ∀ a b c d : V, index a b = index c d → a = c ∧ b = d := by
  native_decide

private def rows : List V := (List.finRange 4).map Sum.inl ++ (List.finRange 4).map Sum.inr

private def mask (p : Equiv.Perm V) : List V → ℕ
  | [] => 0
  | x :: xs => (2 ^ index x (p x)) ||| mask p xs

private theorem has_bit (p : Equiv.Perm V) (i : ℕ) (xs : List V) :
    (mask p xs).testBit i = true ↔ ∃ x ∈ xs, index x (p x) = i := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp [mask, Nat.testBit_two_pow, ih]

private theorem disjoint_iff (p q : Equiv.Perm V) :
    mask p rows &&& mask q rows = 0 ↔ ∀ x, p x ≠ q x := by
  have all : ∀ x : V, x ∈ rows := by decide
  constructor
  · intro h x e
    have test := congrArg (fun n : ℕ ↦ n.testBit (index x (p x))) h
    have hp := (has_bit p _ rows).mpr ⟨x, all x, rfl⟩
    have hq := (has_bit q (index x (p x)) rows).mpr ⟨x, all x, by rw [e]⟩
    simp [hp, hq] at test
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra ne
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false ne)
    obtain ⟨x, _, hx⟩ := (has_bit p i rows).mp hp
    obtain ⟨y, _, hy⟩ := (has_bit q i rows).mp hq
    obtain ⟨rfl, eq⟩ := index_injective _ _ _ _ (hx.trans hy.symm)
    exact h x eq

private def pack : Equiv.Perm V ↪ Equiv.Perm V × ℕ :=
  ⟨fun p ↦ (p, mask p rows), fun _ _ e ↦ congrArg Prod.fst e⟩

private def packed : ℕ → Finset (Equiv.Perm V × ℕ) → ℕ
  | 0, _ => 1
  | d+1, s => ∑ p ∈ s, packed d (s.filter fun q ↦ p.2 &&& q.2 = 0)

def packedChoices (d : ℕ) (s : Finset (Equiv.Perm (Fin 4 ⊕ Fin 4))) :=
  packed d (s.map pack)

theorem packed_eq (d : ℕ) (s : Finset (Equiv.Perm (Fin 4 ⊕ Fin 4))) :
    choices d s = packedChoices d s := by
  unfold packedChoices
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [choices, packed, sum_map]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [ih, Finset.filter_map]
    congr 2
    exact filter_congr fun q _ ↦ (disjoint_iff p q).symm

end LatinSquareBound.Pieces

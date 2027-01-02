module

public import LatinSquareBound.Recurrence
public import LatinSquareBound.CutInequality
public import LatinSquareBound.Forcing
public import LatinSquareBound.Rectangles

/-! Arguments for the upper bound. Parameters 'initial' and 'localInputs' below
are proof obligations, not results established by the finite calculations. -/

public section
namespace LatinSquareBound.Recurrence

open Finset

theorem target_pos (n : ℕ) : 0 < target n := by
  have h : ∀ i : Fin 4, 0 < base i := by decide
  unfold target
  exact Nat.mul_pos (by positivity) (h ⟨n%4, by omega⟩)

theorem target_mul_eq_iff {a c : ℕ} (ha : 4 ≤ a) (hc : 4 ≤ c) :
    target a * target c = target (a+c) ↔ a%4 = 0 ∨ c%4 = 0 := by
  have tab : ∀ i j : Fin 4, base i * base j =
      576 ^ (1 + (i.val + j.val) / 4) * base ((i.val + j.val) % 4) ↔
        i.val = 0 ∨ j.val = 0 := by decide
  have he : (a+c)/4-1 = (a/4-1 + (c/4-1)) + (1 + (a%4+c%4)/4) := by omega
  unfold target
  rw [he, show (a+c)%4 = (a%4+c%4)%4 by omega, mul_mul_mul_comm, ← pow_add,
    pow_add _ (a/4-1 + (c/4-1)), mul_assoc, Nat.mul_right_inj (by positivity)]
  exact tab ⟨a%4, by omega⟩ ⟨c%4, by omega⟩

@[expose] def nonFour (p : List ℕ) := (p.filter fun i ↦ i%4 != 0).length

/-- At a product equality at most one connected component can have nonzero residue. -/
theorem joined (p : List ℕ) (h : ∀ m ∈ p, 4 ≤ m) (ne : p ≠ []) :
    (p.map target).prod ≤ target p.sum ∧
    ((p.map target).prod = target p.sum →
      nonFour p ≤ 1 ∧ (p.sum%4 = 0 → nonFour p = 0)) := by
  induction p with
  | nil => exact (ne rfl).elim
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := List.forall_mem_cons.mp h
    by_cases h0 : rest = []
    · subst rest
      by_cases e : a%4 = 0 <;> simp [nonFour, e]
    obtain ⟨j, t, he⟩ := List.exists_cons_of_ne_nil h0
    have hs : 4 ≤ rest.sum := by
      rw [he, List.sum_cons]
      exact (hr j (by simp [he])).trans (Nat.le_add_right _ _)
    obtain ⟨bound, eq⟩ := ih hr h0
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 := Nat.mul_le_mul_left (target a) bound
    have h2 := target_mul_le ha hs
    refine ⟨h1.trans h2, fun het ↦ ?_⟩
    have same := Nat.eq_of_mul_eq_mul_left (target_pos a) (h1.antisymm (het ▸ h2))
    have carry := (target_mul_eq_iff ha hs).mp (h2.antisymm (het ▸ h1))
    obtain ⟨hl, hz⟩ := eq same
    by_cases ea : a%4 = 0
    · have k : nonFour (a :: rest) = nonFour rest := by simp [nonFour, ea]
      rw [k]
      exact ⟨hl, fun hsum ↦ hz (by omega)⟩
    · have k : nonFour (a :: rest) = nonFour rest + 1 := by simp [nonFour, ea]
      rw [k, hz (carry.resolve_left ea)]
      omega

/-- The residual partition is canonical. The only graph input here is Ivanov. -/
theorem residual_profile {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : Bipartite L R} [DecidableRel G] (reg : Regular G 4) (m : PerfectMatching G)
    (cubic : ConnectedCubicEstimate) :
    let p := componentWidths (eraseMatching G m)
    p.sum = Fintype.card L ∧ (∀ i ∈ p, 3 ≤ i) ∧ p.Pairwise (· ≤ ·) ∧
      factorCount 3 (eraseMatching G m) ≤ (p.map Finite.cubicBound).prod := by
  have bound : ConnectedCap 3 Finite.cubicBound (fun _ ↦ True) := by
    intro X Y _ _ _ _ H _ h c
    exact ⟨cubic H h c, fun _ ↦ trivial⟩
  have pos (i : ℕ) (_ : 3 ≤ i) : 0 < Finite.cubicBound i := by
    unfold Finite.cubicBound
    exact Nat.add_pos_left (by positivity) _
  obtain ⟨s, h, p, t, _⟩ := component_profile (eraseMatching G m) (by decide : 0 < 3)
    (regular_erase reg m) pos (ok := fun _ ↦ True) @bound
  exact ⟨s, h, p, t⟩

/-- The common block label is constant along walks, even for arbitrary vertex types. -/
theorem connected_union_width {L R : Type} [Fintype L] {G : Bipartite L R}
    (conn : (asSimpleGraph G).Connected) (blocks : IsK44Union G) : Fintype.card L = 4 := by
  obtain ⟨k, l, r, ed⟩ := blocks
  let tag : L ⊕ R → Fin k := Sum.elim (fun x ↦ (l x).1) (fun y ↦ (r y).1)
  have edge : ∀ x y, (asSimpleGraph G).Adj x y → tag x = tag y := by
    rintro (x | x) (y | y) h
    · cases h
    · exact (ed x y).mp h
    · exact ((ed y x).mp h).symm
    · cases h
  have same (x y) : tag x = tag y := by
    have path := conn x y
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (edge _ _ h)
  have unique (a c : Fin k) : a = c := by
    simpa [tag] using same (.inl (l.symm (a, 0))) (.inl (l.symm (c, 0)))
  obtain ⟨z⟩ := conn.nonempty
  let _ : Unique (Fin k) := ⟨⟨tag z⟩, fun i ↦ unique i (tag z)⟩
  rw [Fintype.card_congr l, Fintype.card_prod, Fintype.card_unique]
  simp

theorem multiple_value {n : ℕ} (hn : 4 ≤ n) (h : n%4 = 0) :
    (target n : ℝ) = b^(2*n) := by
  have he : target n = 576^(n/4) := by
    unfold target
    rw [h, show base 0 = 576 by rfl, ← pow_succ, show n/4-1+1 = n/4 by omega]
  rw [he, Nat.cast_pow, show 2*n = 8*(n/4) by omega, pow_mul,
    show b^8 = 576 by rw [show b^8 = (b^4)^2 by rw [← pow_mul], b_fourth]; norm_num]
  norm_num

end LatinSquareBound.Recurrence

module

public import LatinSquareBound.GlueLabels
public import LatinSquareBound.CutInequality

/-! Restriction and gluing on an arbitrary vertex partition. Unused labels are fixed
only when taking a local norm, so no spare labels contribute to the count. -/

public section
noncomputable section
namespace LatinSquareBound.Glue

open Finset

variable {L R I A K : Type} {G : Bipartite L R} {l : L → I} {r : R → I} {n : ℕ}

abbrev Cross (G : Bipartite L R) (l : L → I) (r : R → I) :=
  { e : Edge G // l (src e) ≠ r (dst e) }

abbrev ends (l : L → I) (r : R → I) (e : Edge G) := (l (src e), r (dst e))

abbrev Touch (l : L → I) (r : R → I) (i : I) (e : Edge G) :=
  Cut.incident (ends l r e) i

abbrev links (u : Fin n ≃ Cross G l r) (j : Fin n) := ends l r (u j).val

abbrev Part (u : Fin n ≃ Cross G l r) (a : A) (mark : A → K → Prop) (i : I) (z : Fin n → A) :=
  { f : Edge G → A //
    (∀ e, ¬ Touch l r i e → f e = a) ∧
    (∀ j, Cut.incident (links u j) i → f (u j).val = z j) ∧
    (∀ x, l x = i → Once src mark f x) ∧
    (∀ y, r y = i → Once dst mark f y) }

variable (u : Fin n ≃ Cross G l r) (a : A) (mark : A → K → Prop)

private theorem congr_once {X E : Type} {v : E → X} {f g : E → A} {x : X}
    (h : Once v mark f x) (same : ∀ e, v e = x → g e = f e) :
    Once v mark g x := by
  intro k
  have e : (fun e ↦ v e = x ∧ mark (g e) k) = (fun e ↦ v e = x ∧ mark (f e) k) := by
    funext e
    by_cases he : v e = x
    · rw [same e he]
    · simp [he]
  exact e.symm ▸ h k

private def takePart (c : Lab G mark) (i : I) :
    Part u a mark i (fun j ↦ c.val (u j).val) := by
  classical
  refine ⟨fun e ↦ if Touch l r i e then c.val e else a, ?_, ?_, ?_, ?_⟩
  · exact fun _ h ↦ ite_eq_right h
  · exact fun _ h ↦ ite_eq_left h
  · intro x hx
    exact congr_once mark (c.property.1 x)
      fun _ he ↦ ite_eq_left (Or.inl (hx.symm.trans (congrArg l he.symm)))
  · intro y hy
    exact congr_once mark (c.property.2 y)
      fun _ he ↦ ite_eq_left (Or.inr (hy.symm.trans (congrArg r he.symm)))

private theorem takePart_edge (c : Lab G mark) (i : I) (e : Edge G) (h : Touch l r i e) :
    (takePart u a mark c i).val e = c.val e := by simp [takePart, h]

private def splitLabels (c : Lab G mark) : Σ z, ∀ i, Part u a mark i z :=
  ⟨fun j ↦ c.val (u j).val, takePart u a mark c⟩

private theorem split_bijective : Function.Bijective (splitLabels u a mark) := by
  constructor
  · intro c c' hc
    apply Subtype.ext
    funext e
    let i := l (src e)
    have h : Touch l r i e := Or.inl rfl
    rw [← takePart_edge u a mark c _ _ h, ← takePart_edge u a mark c' _ _ h]
    exact congrArg (fun z : Σ z, ∀ i, Part u a mark i z ↦ (z.2 i).val e) hc
  · rintro ⟨z, parts⟩
    let f (e : Edge G) := (parts (l (src e))).val e
    have on (j : Fin n) : f (u j).val = z j :=
      (parts _).property.2.1 j (Or.inl rfl)
    have eq (i : I) (e : Edge G) (hi : Touch l r i e) : f e = (parts i).val e := by
      by_cases he : l (src e) = r (dst e)
      · have hl : i = l (src e) := hi.elim id (fun h ↦ h.trans he.symm)
        rw [hl]
      · obtain ⟨j, hj⟩ := u.surjective ⟨e, he⟩
        have hj' : (u j).val = e := congrArg Subtype.val hj
        rw [← hj'] at hi ⊢
        exact (on j).trans ((parts i).property.2.1 j hi).symm
    have valid : (∀ x, Once src mark f x) ∧ ∀ y, Once dst mark f y := by
      constructor
      · intro x
        exact congr_once mark ((parts (l x)).property.2.2.1 x rfl)
          fun e he ↦ eq _ e (Or.inl (congrArg l he.symm))
      · intro y
        exact congr_once mark ((parts (r y)).property.2.2.2 y rfl)
          fun e he ↦ eq _ e (Or.inr (congrArg r he.symm))
    let c : Lab G mark := ⟨f, valid⟩
    refine ⟨c, ?_⟩
    have labels : (fun j ↦ c.val (u j).val) = z := funext on
    suffices ∀ (w : Σ z, ∀ i, Part u a mark i z), (fun j ↦ c.val (u j).val) = w.1 →
        (∀ i e, Touch l r i e → c.val e = (w.2 i).val e) → splitLabels u a mark c = w from
      this ⟨z, parts⟩ labels eq
    rintro ⟨z', p⟩ hz hp
    change (fun j ↦ c.val (u j).val) = z' at hz
    subst z'
    refine congrArg (Sigma.mk _) (funext fun i ↦ Subtype.ext (funext fun e ↦ ?_))
    by_cases h : Touch l r i e
    · exact (takePart_edge _ _ _ _ i e h).trans (hp i e h)
    · exact ((takePart u a mark c i).property.1 e h).trans ((p i).property.1 e h).symm

@[expose] def extensions (i : I) (z : Fin n → A) : ℝ := Nat.card (Part u a mark i z)

theorem extensions_local : Cut.Local (links u) (extensions u a mark) := by
  intro i x y h
  have he : Part u a mark i x = Part u a mark i y := by
    apply congrArg Subtype
    funext f
    have mid : (∀ j, Cut.incident (links u j) i → f (u j).val = x j) ↔
        (∀ j, Cut.incident (links u j) i → f (u j).val = y j) :=
      ⟨fun g j hj ↦ (g j hj).trans (h j hj), fun g j hj ↦ (g j hj).trans (h j hj).symm⟩
    simp only [mid]
  unfold extensions
  rw [he]

theorem extensions_nonneg (i : I) (z : Fin n → A) : 0 ≤ extensions u a mark i z :=
  Nat.cast_nonneg _

theorem extensions_sum [Fintype I] [Finite L] [Finite R] [Fintype A] :
    (Nat.card (Lab G mark) : ℝ) = ∑ z, ∏ i, extensions u a mark i z := by
  classical
  rw [Nat.card_congr (Equiv.ofBijective _ (split_bijective u a mark)), Nat.card_sigma,
    Nat.cast_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Nat.card_pi, Nat.cast_prod]
  rfl

end LatinSquareBound.Glue

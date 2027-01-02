module

public import LatinSquareBound.GlueFold

/-! Ordered pairs of local completions with the same boundary labels correspond
bijectively to admissible labellings of the double. -/

public section
noncomputable section
namespace LatinSquareBound.Glue

open Finset

variable {L R I A K : Type} {n : ℕ}

private theorem once_transport {E E' X X' : Type}
    {v : E → X} {v' : E' → X'} {f : E → A} {f' : E' → A} {x : X} {x' : X'}
    (mark : A → K → Prop) (p : E' → E)
    (down : ∀ w, v' w = x' → v (p w) = x ∧ f' w = f (p w))
    (up : ∀ e, v e = x → ∃! w, v' w = x' ∧ p w = e) :
    Once v' mark f' x' ↔ Once v mark f x := by
  constructor
  · intro h k
    obtain ⟨w, ⟨hw, hm⟩, uniq⟩ := h k
    obtain ⟨hw', he⟩ := down w hw
    refine ⟨p w, ⟨hw', he ▸ hm⟩, ?_⟩
    rintro e ⟨h1, h2⟩
    obtain ⟨u, ⟨hu, eu⟩, _⟩ := up e h1
    have eq := uniq u ⟨hu, by rw [(down u hu).2, eu]; exact h2⟩
    exact eu.symm.trans (congrArg p eq)
  · intro h k
    obtain ⟨e, ⟨he, hm⟩, uniq⟩ := h k
    obtain ⟨w, ⟨hw, ew⟩, only⟩ := up e he
    refine ⟨w, ⟨hw, by rw [(down w hw).2, ew]; exact hm⟩, ?_⟩
    rintro u ⟨hu, h2⟩
    obtain ⟨hu', eu⟩ := down u hu
    exact only u ⟨hu, uniq _ ⟨hu', eu ▸ h2⟩⟩

variable [Fintype L] [Fintype R] [DecidableEq I]
    {G : Bipartite L R} [DecidableRel G] {l : L → I} {r : R → I} {i : I}

private abbrev FaceOK (mark : A → K → Prop) (f : DEdge G l r i → A) :=
  (∀ x, Once src mark f (.inl x)) ∧ ∀ y, Once dst mark f (.inl y)

private theorem two_faces (mark : A → K → Prop) (f : DEdge G l r i → A) :
    ((∀ x, Once src mark f x) ∧ ∀ y, Once dst mark f y) ↔
      FaceOK mark f ∧ FaceOK mark (f ∘ reflectEdge) := by
  have h1 (x : Fiber l i) :
      Once src mark (f ∘ reflectEdge) (.inl x) ↔ Once dst mark f (.inr x) := by
    refine once_transport mark reflectEdge (fun w hw ↦ ⟨?_, rfl⟩) ?_
    · rw [reflection_dst, hw]; rfl
    · intro e he
      refine ⟨reflectEdge e, ⟨?_, reflect_twice e⟩, fun w hw ↦ ?_⟩
      · rw [reflection_src, he]; rfl
      · exact (reflect_twice w).symm.trans (congrArg reflectEdge hw.2)
  have h2 (y : Fiber r i) :
      Once dst mark (f ∘ reflectEdge) (.inl y) ↔ Once src mark f (.inr y) := by
    refine once_transport mark reflectEdge (fun w hw ↦ ⟨?_, rfl⟩) ?_
    · rw [reflection_src, hw]; rfl
    · intro e he
      refine ⟨reflectEdge e, ⟨?_, reflect_twice e⟩, fun w hw ↦ ?_⟩
      · rw [reflection_dst, he]; rfl
      · exact (reflect_twice w).symm.trans (congrArg reflectEdge hw.2)
  constructor
  · exact fun h ↦ ⟨⟨fun x ↦ h.1 _, fun y ↦ h.2 _⟩,
      fun x ↦ (h1 x).mpr (h.2 _), fun y ↦ (h2 y).mpr (h.1 _)⟩
  · intro h
    exact ⟨Sum.rec h.1.1 (fun y ↦ (h2 y).mp (h.2.2 y)),
      Sum.rec h.1.2 (fun x ↦ (h1 x).mp (h.2.1 x))⟩

variable (m : PerfectMatching G) (reg : Regular G 4)
    (closed : ∀ x y, eraseMatching G m x y → l x = r y)

private abbrev Agrees (f : DEdge G l r i → A) (c : Edge G → A) :=
  ∀ w, front w → f w = c (project m w)

include reg closed in
private theorem face_iff (mark : A → K → Prop)
    {f : DEdge G l r i → A} {c : Edge G → A} (agree : Agrees m f c) :
    FaceOK mark f ↔
      (∀ x, l x = i → Once src mark c x) ∧ ∀ y, r y = i → Once dst mark c y := by
  have inj (u v : DEdge G l r i) (hu : front u) (hv : front v) (h : project m u = project m v) :
      u = v := by
    rw [← lift_project m reg closed u hu, ← lift_project m reg closed v hv]
    congr 1
  have h1 (x : Fiber l i) : Once src mark f (.inl x) ↔ Once src mark c x.val := by
    refine once_transport mark (project m)
      (fun w hw ↦ ⟨project_src m hw, agree w (front_src _ _ hw)⟩) ?_
    intro e he
    have hi : Touch l r i e := Or.inl (x.property.symm.trans (congrArg l he.symm))
    exact ⟨liftEdge m reg closed e hi, ⟨lift_src m reg closed e he,
      project_lift m reg closed e hi⟩, fun w hw ↦ inj _ _ (front_src w _ hw.1)
        (lift_front _ _ _ _ _) (hw.2.trans (project_lift m reg closed e hi).symm)⟩
  have h2 (y : Fiber r i) : Once dst mark f (.inl y) ↔ Once dst mark c y.val := by
    refine once_transport mark (project m)
      (fun w hw ↦ ⟨project_dst m hw, agree w (front_dst _ _ hw)⟩) ?_
    intro e he
    have hi : Touch l r i e := Or.inr (y.property.symm.trans (congrArg r he.symm))
    exact ⟨liftEdge m reg closed e hi, ⟨lift_dst m reg closed e he,
      project_lift m reg closed e hi⟩, fun w hw ↦ inj _ _ (front_dst w _ hw.1)
        (lift_front _ _ _ _ _) (hw.2.trans (project_lift m reg closed e hi).symm)⟩
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h1 ⟨x, hx⟩).mp (h.1 _), fun y hy ↦ (h2 ⟨y, hy⟩).mp (h.2 _)⟩,
    fun h ↦ ⟨fun x ↦ (h1 x).mpr (h.1 _ x.property), fun y ↦ (h2 y).mpr (h.2 _ y.property)⟩⟩

abbrev Active (u : Fin n ≃ Cross G l r) (a : A) (i : I) :=
  { z : Fin n → A // ∀ j, ¬ Cut.incident (links u j) i → z j = a }

abbrev Pair (u : Fin n ≃ Cross G l r) (a : A) (mark : A → K → Prop) (i : I) :=
  Σ z : Active u a i, Part u a mark i z.val × Part u a mark i z.val

variable {u : Fin n ≃ Cross G l r} {a : A} {mark : A → K → Prop}

private def joinCopies (p : Pair u a mark i) (e : DEdge G l r i) : A := by
  classical
  exact if front e then p.2.1.val (project m e) else p.2.2.val (project m e)

private theorem join_first (p : Pair u a mark i) :
    Agrees m (joinCopies m p) p.2.1.val := by
  intro e he
  simp [joinCopies, he]

include reg closed in
private theorem join_second (p : Pair u a mark i) :
    Agrees m (joinCopies m p ∘ reflectEdge) p.2.2.val := by
  intro e he
  simp only [Function.comp_apply, joinCopies, project_reflect]
  split
  · rename_i hr
    obtain ⟨j, hj⟩ := u.surjective ⟨project m e, bridge_cross m reg closed he hr⟩
    have eq : (u j).val = project m e := congrArg Subtype.val hj
    have hi : Touch l r i (u j).val := eq.symm ▸ project_touch m e
    rw [← eq]
    exact (p.2.1.property.2.1 j hi).trans (p.2.2.property.2.1 j hi).symm
  · rfl

private def assemble (reg : Regular G 4) (closed : ∀ x y, eraseMatching G m x y → l x = r y)
    (p : Pair u a mark i) : Lab (Pieces.double (induced G l r i)) mark :=
  ⟨joinCopies m p, (two_faces mark _).mpr
    ⟨(face_iff m reg closed mark (join_first m p)).mpr p.2.1.property.2.2,
      (face_iff m reg closed mark (join_second m reg closed p)).mpr p.2.2.property.2.2⟩⟩

variable (u a mark i)

private theorem assemble_inj :
    Function.Injective (assemble (i := i) (u := u) (mark := mark) (a := a) m reg closed) := by
  intro p q h
  have agree : joinCopies m p = joinCopies m q := congrArg Subtype.val h
  have h1 : p.2.1.val = q.2.1.val ∧ p.2.2.val = q.2.2.val := by
    have aux (z z' : Fin n → A) (v : Part u a mark i z) (w : Part u a mark i z')
        (f : DEdge G l r i → A) (a1 : Agrees m f v.val) (a2 : Agrees m f w.val) :
        v.val = w.val := by
      funext e
      by_cases hi : Touch l r i e
      · have hw := lift_front m reg closed e hi
        have hvw := (a1 _ hw).symm.trans (a2 _ hw)
        rwa [project_lift] at hvw
      · exact (v.property.1 _ hi).trans (w.property.1 _ hi).symm
    constructor
    · exact aux _ _ _ _ _ (join_first m p) (agree.symm ▸ join_first m q)
    · exact aux _ _ _ _ _ (join_second m reg closed p) (agree.symm ▸ join_second m reg closed q)
  have eq : p.1 = q.1 := by
    apply Subtype.ext
    funext j
    by_cases hi : Cut.incident (links u j) i
    · exact (p.2.1.property.2.1 j hi).symm.trans
        ((congrFun h1.1 _).trans (q.2.1.property.2.1 j hi))
    · exact (p.1.property j hi).trans (q.1.property j hi).symm
  rcases p with ⟨s, v, w⟩
  rcases q with ⟨s', v', w'⟩
  change s = s' at eq
  subst s'
  exact congrArg (Sigma.mk s) (Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2))

private def readFace (reg : Regular G 4) (closed : ∀ x y, eraseMatching G m x y → l x = r y)
    (f : DEdge G l r i → A) (e : Edge G) : A := by
  classical
  exact if h : Touch l r i e then f (liftEdge m reg closed e h) else a

private theorem read_agrees (f : DEdge G l r i → A) :
    Agrees m f (readFace i m a reg closed f) := by
  intro w hw
  simp [readFace, project_touch, lift_project m reg closed w hw]

private theorem fixed_bridge (j : Fin n) (h : Cut.incident (links u j) i) :
    reflectEdge (liftEdge m reg closed (u j).val h) = liftEdge m reg closed (u j).val h := by
  simp only [liftEdge]
  split_ifs with hx hy
  · exact ((u j).property (hx.trans hy.symm)).elim
  · rfl
  · rfl

private theorem assemble_surj :
    Function.Surjective (assemble (i := i) (u := u) (mark := mark) (a := a) m reg closed) := by
  classical
  intro w
  let f := w.val
  let g := f ∘ reflectEdge
  let v := readFace i m a reg closed f
  let v' := readFace i m a reg closed g
  have h1 : Agrees m f v := read_agrees i m reg closed a f
  have h2 : Agrees m g v' := read_agrees i m reg closed a g
  let z : Active u a i := ⟨fun j ↦ v (u j).val, fun j hj ↦ by
    have hn : ¬ Touch l r i (u j).val := hj
    simp [v, readFace, hn]⟩
  have ok := (two_faces mark _).mp w.property
  let t : Part u a mark i z.val := ⟨v, fun e hn ↦ by simp [v, readFace, hn],
      fun _ _ ↦ rfl, (face_iff m reg closed mark h1).mp ok.1⟩
  have same (j) (hj : Cut.incident (links u j) i) : v' (u j).val = z.val j := by
    have hi : Touch l r i (u j).val := hj
    change v' _ = v _
    simp [v, v', g, readFace, hi, fixed_bridge i m reg closed u j hj]
  let t' : Part u a mark i z.val := ⟨v', fun e hn ↦ by simp [v', readFace, hn],
      same, (face_iff m reg closed mark h2).mp ok.2⟩
  let p : Pair u a mark i := ⟨z, t, t'⟩
  refine ⟨p, Subtype.ext (funext fun e ↦ ?_)⟩
  rcases front_or e with he | he
  · exact (join_first m p e he).trans (h1 e he).symm
  · have h := (join_second m reg closed p _ he).trans (h2 _ he).symm
    change joinCopies m p e = f e
    simpa only [g, Function.comp_apply, reflect_twice] using h

include reg closed in
/-- The local squared norm counts the double, including each bridge label once. -/
theorem extensions_norm [Fintype A] [DecidableEq A] :
    Cut.normSq a (links u) i (extensions u a mark i) =
      (Nat.card (Lab (Pieces.double (induced G l r i)) mark) : ℝ) := by
  classical
  have bij := Equiv.ofBijective _
    ⟨assemble_inj i m reg closed u a mark, assemble_surj i m reg closed u a mark⟩
  rw [← Nat.card_congr bij]
  let test (z : Fin n → A) := ∀ j, ¬ Cut.incident (links u j) i → z j = a
  let s := univ.filter test
  have hs (z) : z ∈ s ↔ test z := by simp [s]
  unfold Cut.normSq
  rw [← sum_filter, sum_subtype s hs, Nat.card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Nat.card_prod, Nat.cast_mul, sq]
  rfl

end LatinSquareBound.Glue

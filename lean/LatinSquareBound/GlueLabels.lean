module

public import LatinSquareBound.GlueBase

/-! Label every edge by a letter. Each vertex sees each prescribed mark exactly once.
A letter supplies one mark for ordered edge-colourings, and zero or one for matchings. -/

public section
noncomputable section
namespace LatinSquareBound.Glue

abbrev Edge {L R : Type} (G : Bipartite L R) := { p : L × R // G p.1 p.2 }

variable {E X A K L R : Type}

@[expose] def Once (v : E → X) (mark : A → K → Prop) (f : E → A) (x : X) : Prop :=
  ∀ k, ∃! e, v e = x ∧ mark (f e) k

abbrev src {G : Bipartite L R} (e : Edge G) := e.val.1
abbrev dst {G : Bipartite L R} (e : Edge G) := e.val.2

abbrev Lab (G : Bipartite L R) (mark : A → K → Prop) :=
  { f : Edge G → A // (∀ x, Once src mark f x) ∧ ∀ y, Once dst mark f y }

variable {G : Bipartite L R} {mark : A → K → Prop}

private theorem edge_ext {e f : Edge G} (a : src e = src f) (b : dst e = dst f) :
    e = f := Subtype.ext (Prod.ext a b)

private theorem of_matchings (m : K → PerfectMatching G) (c : Edge G → A)
    (spec : ∀ e k, mark (c e) k ↔ (m k).val (src e) = dst e) :
    (∀ x, Once src mark c x) ∧ ∀ y, Once dst mark c y := by
  constructor
  · intro x k
    refine ⟨⟨⟨x, (m k).val x⟩, (m k).property x⟩, ⟨rfl, (spec _ _).mpr rfl⟩, ?_⟩
    rintro e ⟨h, he⟩
    exact edge_ext h (((spec e k).mp he).symm.trans (congrArg (m k).val h))
  · intro y k
    let x := (m k).val.symm y
    have hxy : (m k).val x = y := Equiv.apply_symm_apply _ _
    have gxy : G x y := hxy ▸ (m k).property x
    refine ⟨⟨⟨x, y⟩, gxy⟩, ⟨rfl, (spec _ _).mpr hxy⟩, ?_⟩
    rintro e ⟨h, he⟩
    exact edge_ext ((m k).val.injective (((spec e k).mp he).trans (h.trans hxy.symm))) h

private theorem exists_matching (c : Lab G mark) (k : K) :
    ∃ m : PerfectMatching G, ∀ e, mark (c.val e) k ↔ m.val (src e) = dst e := by
  choose f first last using fun x ↦ c.property.1 x k
  have bij : Function.Bijective (fun x ↦ dst (f x)) := by
    constructor
    · intro x y h
      have he := (c.property.2 (dst (f y)) k).unique
        (show dst (f x) = dst (f y) ∧ mark (c.val (f x)) k from ⟨h, (first x).2⟩)
        (show dst (f y) = dst (f y) ∧ mark (c.val (f y)) k from ⟨rfl, (first y).2⟩)
      exact (first x).1.symm.trans ((congrArg src he).trans (first y).1)
    · intro y
      obtain ⟨e, ⟨he, hk⟩, _⟩ := c.property.2 y k
      exact ⟨src e, (congrArg dst (last (src e) e ⟨rfl, hk⟩)).symm.trans he⟩
  refine ⟨⟨Equiv.ofBijective _ bij, ?_⟩, ?_⟩
  · intro x
    change G x (dst (f x))
    exact (congrArg (fun z ↦ G z (dst (f x))) (first x).1).mp (f x).property
  · intro e
    change _ ↔ dst (f (src e)) = dst e
    exact ⟨fun he ↦ congrArg dst (last (src e) e ⟨rfl, he⟩).symm, fun h ↦ by
      have he := edge_ext (first (src e)).1 h
      exact he ▸ (first (src e)).2⟩

private def matching (c : Lab G mark) (k : K) : PerfectMatching G :=
  (exists_matching c k).choose

private theorem matching_spec (c : Lab G mark) (k : K) (e : Edge G) :
    mark (c.val e) k ↔ (matching c k).val (src e) = dst e :=
  (exists_matching c k).choose_spec e

abbrev selection (a : Bool) (_ : Unit) := a = true

theorem selection_count (G : Bipartite L R) :
    Nat.card (Lab G selection) = Nat.card (PerfectMatching G) := by
  classical
  let mode (m : PerfectMatching G) (e : Edge G) := decide (m.val (src e) = dst e)
  have spec (m : PerfectMatching G) (e : Edge G) (k : Unit) :
      selection (mode m e) k ↔ m.val (src e) = dst e := by simp [mode, selection]
  let label (m : PerfectMatching G) : Lab G selection :=
    ⟨mode m, of_matchings (fun _ ↦ m) (mode m) (spec m)⟩
  refine Nat.card_congr ⟨fun c ↦ matching c (), label, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    funext e
    change decide _ = _
    rw [← matching_spec]
    simp [selection]
  · intro m
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact (matching_spec (label m) () ⟨(x, m.val x), m.property x⟩).mp
      ((spec m _ ()).mpr rfl)

variable {d : ℕ}

theorem rows_spec (fs : OrderedFactors d G) :
    (∀ x, Function.Injective (fun i ↦ factorRows fs i x)) ∧
    ∀ x y, G x y ↔ ∃ i, factorRows fs i x = y := by
  induction d generalizing G with
  | zero =>
    change PLift _ at fs
    exact ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _,
      fun x y ↦ ⟨fun h ↦ (fs.down x y h).elim, fun ⟨i, _⟩ ↦ Fin.elim0 i⟩⟩
  | succ d ih =>
    change (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m)) at fs
    obtain ⟨m, t⟩ := fs
    obtain ⟨inj, cv⟩ := ih t
    have other (x) (i) : eraseMatching G m x (factorRows t i x) :=
      (cv _ _).mpr ⟨i, rfl⟩
    constructor
    · intro x i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [factorRows, Fin.cons_zero, Fin.cons_succ]
      · exact fun _ ↦ trivial
      · exact fun h ↦ ((other x _).2 h).elim
      · exact fun h ↦ ((other x _).2 h.symm).elim
      · exact fun h ↦ congrArg Fin.succ (inj x h)
    · intro x y
      simp only [Fin.exists_fin_succ, factorRows, Fin.cons_zero, Fin.cons_succ, ← cv,
        eraseMatching]
      by_cases h : m.val x = y
      · exact iff_of_true (h ▸ m.property x) (Or.inl h)
      · simp [h]

theorem rows_inj : Function.Injective (@factorRows L R d G) := by
  induction d generalizing G with
  | zero =>
    intro a b _
    change PLift _ at a b
    exact Subsingleton.elim (α := PLift (∀ x y, ¬ G x y)) a b
  | succ d ih =>
    intro a b h
    change (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m)) at a b
    obtain ⟨m, s⟩ := a
    obtain ⟨n, t⟩ := b
    have e : m = n := Subtype.ext (by simpa [factorRows] using congrFun h 0)
    subst n
    have e' : s = t := ih (by funext i; simpa [factorRows] using congrFun h i.succ)
    cases e'
    rfl

private def rows (c : Lab G (@Eq (Fin d))) (k : Fin d) := (matching c k).val

private theorem rows_distinct (c : Lab G (@Eq (Fin d))) (x : L) :
    Function.Injective (fun i ↦ rows c i x) := by
  intro i j h
  let e : Edge G := ⟨(x, rows c i x), (matching c i).property x⟩
  exact ((matching_spec c i e).mpr rfl).symm.trans ((matching_spec c j e).mpr h.symm)

private theorem rows_cover (c : Lab G (@Eq (Fin d))) (x : L) (y : R) :
    G x y ↔ ∃ i, rows c i x = y := by
  constructor
  · intro h
    let e : Edge G := ⟨(x, y), h⟩
    exact ⟨_, (matching_spec c (c.val e) e).mp rfl⟩
  · rintro ⟨i, rfl⟩
    exact (matching c i).property x

theorem factor_count [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : Bipartite L R) [DecidableRel G] (d : ℕ) :
    Nat.card (Lab G (@Eq (Fin d))) = factorCount d G := by
  classical
  rw [factorCount_card]
  let make (c : Lab G (@Eq (Fin d))) : OrderedFactors d G :=
    factorsOfRows (rows c) (rows_distinct c) (rows_cover c)
  have recover (c : Lab G (@Eq (Fin d))) : factorRows (make c) = rows c :=
    factorRows_ofRows _ _ _
  refine Nat.card_congr (Equiv.ofBijective make ⟨?_, ?_⟩)
  · intro c c' h
    have he : rows c = rows c' := by rw [← recover, h, recover]
    apply Subtype.ext
    funext e
    exact (matching_spec c' (c.val e) e).mpr (show rows c' (c.val e) (src e) = dst e by
      rw [← he]
      exact (matching_spec c _ e).mp rfl) |>.symm
  · intro fs
    obtain ⟨inj, cover⟩ := rows_spec fs
    let m (i) : PerfectMatching G := ⟨factorRows fs i, fun x ↦ (cover _ _).mpr ⟨i, rfl⟩⟩
    choose c hc using fun e : Edge G ↦ (cover _ _).mp e.property
    have spec (e : Edge G) (k : Fin d) : c e = k ↔ (m k).val (src e) = dst e := by
      exact ⟨fun h ↦ h ▸ hc e, fun h ↦ inj _ ((hc e).trans h.symm)⟩
    let t : Lab G (@Eq (Fin d)) := ⟨c, of_matchings m c spec⟩
    refine ⟨t, rows_inj ?_⟩
    rw [recover]
    funext k
    apply Equiv.ext
    intro x
    exact (matching_spec t k ⟨(x, factorRows fs k x), (m k).property x⟩).mp
      ((spec _ k).mpr rfl)

end LatinSquareBound.Glue

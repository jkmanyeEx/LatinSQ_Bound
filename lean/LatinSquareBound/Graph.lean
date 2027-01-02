module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

public section

namespace LatinSquareBound

open Finset

abbrev Bipartite (L R : Type*) := L → R → Prop

abbrev PerfectMatching {L R : Type*} (G : Bipartite L R) :=
  { e : L ≃ R // ∀ x, G x (e x) }

@[expose] def eraseMatching {L R : Type*} (G : Bipartite L R) (m : PerfectMatching G) : Bipartite L R :=
  fun x y => G x y ∧ m.val x ≠ y

instance {L R : Type*} [DecidableEq R] {G : Bipartite L R} [DecidableRel G]
    (m : PerfectMatching G) : DecidableRel (eraseMatching G m) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Ordered matchings using every edge exactly once. Each recursive step deletes its matching. -/
@[expose] def OrderedFactors {L R : Type} : (d : ℕ) → Bipartite L R → Type
  | 0, G => PLift (∀ x y, ¬ G x y)
  | d + 1, G => Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m)

@[expose] def factorRows {L R : Type} : {d : ℕ} → {G : Bipartite L R} →
    OrderedFactors d G → Fin d → (L ≃ R)
  | 0, _, _ => Fin.elim0
  | _ + 1, _, ⟨m, fs⟩ => Fin.cons m.val (factorRows fs)

/-- Convert a tuple of disjoint rows that covers the graph into ordered factors. -/
def factorsOfRows {L R : Type} : {d : ℕ} → {G : Bipartite L R} → (rows : Fin d → (L ≃ R)) →
    (∀ x, Function.Injective (fun i => rows i x)) →
    (∀ x y, G x y ↔ ∃ i, rows i x = y) → OrderedFactors d G
  | 0, _, _, _, cover => ⟨fun x y hx => let ⟨i, _⟩ := (cover x y).mp hx; Fin.elim0 i⟩
  | _ + 1, G, rows, distinct, cover => by
    let m : PerfectMatching G := ⟨rows 0, fun x => (cover x _).mpr ⟨0, rfl⟩⟩
    refine ⟨m, factorsOfRows (fun i => rows i.succ)
      (fun x i j hij => Fin.succ_injective _ (distinct x hij)) ?_⟩
    intro x y
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨i, hi⟩ := (cover x y).mp hx
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      exact fun h => False.elim (hn h)
    · rintro ⟨i, rfl⟩
      exact ⟨(cover x _).mpr ⟨i.succ, rfl⟩, fun h => Fin.succ_ne_zero i ((distinct x h).symm)⟩

theorem factorRows_ofRows {L R : Type} {d : ℕ} {G : Bipartite L R} (rows : Fin d → (L ≃ R))
    (distinct : ∀ x, Function.Injective (fun i => rows i x))
    (cover : ∀ x y, G x y ↔ ∃ i, rows i x = y) :
    factorRows (factorsOfRows rows distinct cover) = rows := by
  induction d generalizing G with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [factorsOfRows, factorRows]
    · simp only [factorsOfRows, factorRows, Fin.cons_succ]
      exact congrFun (ih _ _ _) j

instance orderedFactorsFinite {L R : Type} [Finite L] [Finite R]
    (d : ℕ) (G : Bipartite L R) : Finite (OrderedFactors d G) := by
  induction d generalizing G with
  | zero =>
    change Finite (PLift (∀ x y, ¬ G x y))
    exact Finite.of_subsingleton
  | succ d ih =>
    change Finite (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m))
    let (m : PerfectMatching G) := ih (eraseMatching G m)
    infer_instance

section Counting

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

@[expose] def factorCount : (d : ℕ) → (G : Bipartite L R) → [DecidableRel G] → ℕ
  | 0, G, _ => if ∀ x y, ¬ G x y then 1 else 0
  | d + 1, G, _ => ∑ m : PerfectMatching G, factorCount d (eraseMatching G m)

theorem factorCount_succ (d : ℕ) (G : Bipartite L R) [DecidableRel G] :
    factorCount (d+1) G = ∑ m : PerfectMatching G, factorCount d (eraseMatching G m) := rfl

/-- A uniform bound for each residual graph bounds the sum over the first matching. -/
theorem factorCount_succ_le {S : Type*} [Semiring S] [Preorder S] [AddLeftMono S]
    (d : ℕ) (G : Bipartite L R) [DecidableRel G] (cap : S)
    (h : ∀ m : PerfectMatching G, (factorCount d (eraseMatching G m) : S) ≤ cap) :
    (factorCount (d+1) G : S) ≤ (Nat.card (PerfectMatching G) : S) * cap := by
  rw [factorCount_succ, Nat.cast_sum, Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ _ : PerfectMatching G, cap := sum_le_sum fun m _ => h m
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem factorCount_card (d : ℕ) (G : Bipartite L R) [DecidableRel G] :
    factorCount d G = Nat.card (OrderedFactors d G) := by
  induction d generalizing G with
  | zero =>
    rw [factorCount]
    split
    · rename_i h
      let : Nonempty (PLift (∀ x y, ¬ G x y)) := ⟨⟨h⟩⟩
      exact (Nat.card_unique (α := PLift (∀ x y, ¬ G x y))).symm
    · rename_i h
      let : IsEmpty (PLift (∀ x y, ¬ G x y)) := ⟨fun p => h p.down⟩
      change 0 = Nat.card (PLift (∀ x y, ¬ G x y))
      simp
  | succ d ih =>
    rw [factorCount_succ]
    change _ = Nat.card (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m))
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun m _ => ih (eraseMatching G m)

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
@[expose] def leftNeighbors (G : Bipartite L R) [DecidableRel G] (x : L) : Finset R :=
  univ.filter (G x)

omit [Fintype R] [DecidableEq L] [DecidableEq R] in
@[expose] def rightNeighbors (G : Bipartite L R) [DecidableRel G] (y : R) : Finset L :=
  univ.filter (fun x => G x y)

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
@[simp] theorem mem_leftNeighbors {G : Bipartite L R} [DecidableRel G] {x : L} {y : R} :
    y ∈ leftNeighbors G x ↔ G x y := by simp [leftNeighbors]

omit [Fintype R] [DecidableEq L] [DecidableEq R] in
@[simp] theorem mem_rightNeighbors {G : Bipartite L R} [DecidableRel G] {x : L} {y : R} :
    x ∈ rightNeighbors G y ↔ G x y := by simp [rightNeighbors]

@[expose] def Regular (G : Bipartite L R) [DecidableRel G] (d : ℕ) : Prop :=
  (∀ x, (leftNeighbors G x).card = d) ∧ (∀ y, (rightNeighbors G y).card = d)

omit [DecidableEq L] in
theorem regular_erase {G : Bipartite L R} [DecidableRel G] {d : ℕ}
    (hreg : Regular G (d+1)) (m : PerfectMatching G) : Regular (eraseMatching G m) d := by
  classical
  constructor
  · intro x
    have h : leftNeighbors (eraseMatching G m) x = (leftNeighbors G x).erase (m.val x) := by
      ext y
      simp [eraseMatching, eq_comm, and_comm]
    rw [h, Finset.card_erase_of_mem (mem_leftNeighbors.mpr (m.property x)), hreg.1]
    omega
  · intro y
    have h : rightNeighbors (eraseMatching G m) y = (rightNeighbors G y).erase (m.val.symm y) := by
      ext x
      simp [eraseMatching, Equiv.eq_symm_apply, and_comm]
    have hy : G (m.val.symm y) y := by simpa using m.property (m.val.symm y)
    rw [h, Finset.card_erase_of_mem (mem_rightNeighbors.mpr hy), hreg.2]
    omega

end Counting

noncomputable section

/-- Relabel each side independently. -/
@[expose] def relabel {L R L' R' : Type*} (G : Bipartite L R) (left : L' ≃ L) (right : R' ≃ R) :
    Bipartite L' R' := fun x y => G (left x) (right y)

private def relabelMatching {L R L' R' : Type*} (G : Bipartite L R)
    (left : L' ≃ L) (right : R' ≃ R) :
    PerfectMatching G ≃ PerfectMatching (relabel G left right) :=
  (Equiv.equivCongr left.symm right.symm).subtypeEquiv fun m => by
    constructor
    · intro h x
      simpa [relabel] using h (left x)
    · intro h x
      simpa [relabel] using h (left.symm x)

private theorem relabel_erase {L R L' R' : Type*} (G : Bipartite L R) (left : L' ≃ L)
    (right : R' ≃ R) (m : PerfectMatching G) :
    relabel (eraseMatching G m) left right =
      eraseMatching (relabel G left right) (relabelMatching G left right m) := by
  funext x y
  change (G (left x) (right y) ∧ m.val (left x) ≠ right y) =
    (G (left x) (right y) ∧ right.symm (m.val (left x)) ≠ y)
  simp only [ne_eq, Equiv.symm_apply_eq]

def relabelFactors {L R L' R' : Type} (d : ℕ) (G : Bipartite L R)
    (left : L' ≃ L) (right : R' ≃ R) :
    OrderedFactors d G ≃ OrderedFactors d (relabel G left right) := by
  induction d generalizing G with
  | zero =>
    change PLift (∀ x y, ¬ G x y) ≃ PLift (∀ x y, ¬ G (left x) (right y))
    exact Equiv.ofBijective (fun h => ⟨fun x y => h.down (left x) (right y)⟩)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun h =>
        ⟨⟨fun x y => by simpa using h.down (left.symm x) (right.symm y)⟩,
          Subsingleton.elim _ _⟩⟩
  | succ d ih =>
    change (Σ m : PerfectMatching G, OrderedFactors d (eraseMatching G m)) ≃
      (Σ m : PerfectMatching (relabel G left right),
        OrderedFactors d (eraseMatching (relabel G left right) m))
    exact Equiv.sigmaCongr (relabelMatching G left right) fun m =>
      (ih (eraseMatching G m)).trans (Equiv.cast (congrArg (OrderedFactors d) (relabel_erase G left right m)))

/-- Disjoint union of graphs with a common pair of vertex types. -/
@[expose] def blockSum {ι L R : Type*} (G : ι → Bipartite L R) : Bipartite (ι × L) (ι × R) :=
  fun x y => x.1 = y.1 ∧ G x.1 x.2 y.2

private def combineMatchings {ι L R : Type*} (G : ι → Bipartite L R)
    (m : ∀ i, PerfectMatching (G i)) : PerfectMatching (blockSum G) :=
  ⟨Equiv.prodCongrRight (fun i => (m i).val), fun x => ⟨rfl, (m x.1).property x.2⟩⟩

private def blockMatchingEquiv {ι L R : Type*} (G : ι → Bipartite L R) :
    (∀ i, PerfectMatching (G i)) ≃ PerfectMatching (blockSum G) := by
  refine Equiv.ofBijective (combineMatchings G) ⟨?_, ?_⟩
  · intro m m' h
    funext i
    apply Subtype.ext
    ext x
    exact congrArg (fun k : PerfectMatching (blockSum G) => (k.val (i, x)).2) h
  · intro m
    have preserves (x : ι × L) : (m.val x).1 = x.1 := (m.property x).1.symm
    have preserves_inv (y : ι × R) : (m.val.symm y).1 = y.1 := by
      simpa using (preserves (m.val.symm y)).symm
    refine ⟨fun i => ⟨⟨fun x => (m.val (i, x)).2, fun y => (m.val.symm (i, y)).2, ?_, ?_⟩,
      fun x => (m.property (i, x)).2⟩, ?_⟩
    · intro x
      have e : (i, (m.val (i, x)).2) = m.val (i, x) := Prod.ext (preserves (i, x)).symm rfl
      change (m.val.symm (i, (m.val (i, x)).2)).2 = x
      rw [e, Equiv.symm_apply_apply]
    · intro y
      have e : (i, (m.val.symm (i, y)).2) = m.val.symm (i, y) :=
        Prod.ext (preserves_inv (i, y)).symm rfl
      change (m.val (i, (m.val.symm (i, y)).2)).2 = y
      rw [e, Equiv.apply_symm_apply]
    · apply Subtype.ext
      ext x : 1
      exact Prod.ext (preserves _).symm rfl

private theorem block_erase {ι L R : Type*} (G : ι → Bipartite L R)
    (m : ∀ i, PerfectMatching (G i)) :
    eraseMatching (blockSum G) (blockMatchingEquiv G m) =
      blockSum (fun i => eraseMatching (G i) (m i)) := by
  funext x y
  apply propext
  change (x.1 = y.1 ∧ G x.1 x.2 y.2) ∧ (x.1, (m x.1).val x.2) ≠ y ↔
    x.1 = y.1 ∧ (G x.1 x.2 y.2 ∧ (m x.1).val x.2 ≠ y.2)
  simp only [ne_eq, show (x.1, (m x.1).val x.2) = y ↔ x.1 = y.1 ∧ (m x.1).val x.2 = y.2 from
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩]
  tauto

def blockFactors {ι L R : Type} (d : ℕ) (G : ι → Bipartite L R) :
    (∀ i, OrderedFactors d (G i)) ≃ OrderedFactors d (blockSum G) := by
  induction d generalizing G with
  | zero =>
    change (∀ i, PLift (∀ x y, ¬ G i x y)) ≃ PLift (∀ x y, ¬ blockSum G x y)
    exact Equiv.ofBijective
      (fun h => ⟨fun x y hedge => (h x.1).down x.2 y.2 hedge.2⟩)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun h =>
        ⟨fun i => ⟨fun x y hedge => h.down (i, x) (i, y) ⟨rfl, hedge⟩⟩,
          Subsingleton.elim _ _⟩⟩
  | succ d ih =>
    change (∀ i, Σ m : PerfectMatching (G i), OrderedFactors d (eraseMatching (G i) m)) ≃
      (Σ m : PerfectMatching (blockSum G), OrderedFactors d (eraseMatching (blockSum G) m))
    let split : (∀ i, Σ m : PerfectMatching (G i), OrderedFactors d (eraseMatching (G i) m)) ≃
        (Σ m : ∀ i, PerfectMatching (G i), ∀ i, OrderedFactors d (eraseMatching (G i) (m i))) :=
      ⟨fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
       fun f i => ⟨f.1 i, f.2 i⟩, fun f => funext fun i => by
         change Sigma.mk (f i).1 (f i).2 = f i
         cases f i
         rfl,
       fun f => by cases f; rfl⟩
    refine split.trans ?_
    exact Equiv.sigmaCongr (blockMatchingEquiv G) fun m =>
      (ih fun i => eraseMatching (G i) (m i)).trans
        (Equiv.cast (congrArg (OrderedFactors d) (block_erase G m).symm))

end

end LatinSquareBound

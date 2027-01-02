module

public import LatinSquareBound.Graph
public import Mathlib.Analysis.Real.Sqrt

/-! Finite contraction inequality for a matching cut. Each crossing edge has one
label, even if other edges have the same endpoints in the quotient. The norm
sums over incident labels only. The graph interpretation is supplied separately. -/
public section
namespace LatinSquareBound.Cut

open Finset

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] {n : ℕ}

abbrev incident (p : I × I) (i : I) := i = p.1 ∨ i = p.2

@[expose] def Local (e : Fin n → I × I) (f : I → (Fin n → A) → ℝ) : Prop :=
  ∀ i x y, (∀ j, incident (e j) i → x j = y j) → f i x = f i y

/-- Sum of squared entries. Fixing all unused coordinates avoids a cardinality factor. -/
@[expose] noncomputable def normSq (a : A) (e : Fin n → I × I) (i : I)
    (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ x, if ∀ j, ¬ incident (e j) i → x j = a then f x ^ 2 else 0

private abbrev join (b : A) (x : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α := fun _ ↦ A) b x

omit [DecidableEq A] in
private theorem sum_cons (g : (Fin (n+1) → A) → ℝ) :
    ∑ x, g x = ∑ x : Fin n → A, ∑ b : A, g (join b x) := by
  let t := Fin.consEquiv (n := n) (fun _ ↦ A)
  rw [← Fintype.sum_equiv t (fun x ↦ g (t x)) g (fun _ ↦ rfl), Fintype.sum_prod_type_right]
  rfl

private noncomputable def reduce (a : A) (p : I × I) (f : I → (Fin (n+1) → A) → ℝ)
    (i : I) (x : Fin n → A) : ℝ :=
  if incident p i then Real.sqrt (∑ b, (f i (join b x))^2) else f i (join a x)

omit [Fintype I] in
private theorem reduce_norm (a : A) (e : Fin (n+1) → I × I)
    (f : I → (Fin (n+1) → A) → ℝ) (i : I) :
    normSq a (fun j ↦ e j.succ) i (reduce a (e 0) f i) = normSq a e i (f i) := by
  unfold normSq
  rw [sum_cons]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : ∀ j : Fin n, ¬ incident (e j.succ) i → x j = a
  · by_cases hi : incident (e 0) i
    · simp only [reduce, hi, ↓reduceIte, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [Fin.forall_fin_succ, join, Fin.cons_succ, hi, eq_true h, not_true_eq_false,
        false_implies, and_self, ↓reduceIte]
    · simp only [Fin.forall_fin_succ, join, Fin.cons_succ, Fin.cons_zero, reduce, hi,
        eq_true h, and_true, ↓reduceIte]
      simp
  · simp only [Fin.forall_fin_succ, join, Fin.cons_succ, h, and_false, ↓reduceIte, sum_const_zero]

omit [Fintype I] [DecidableEq A] in
private theorem reduce_local (a : A) {e : Fin (n+1) → I × I}
    {f : I → (Fin (n+1) → A) → ℝ} (hf : Local e f) :
    Local (fun j : Fin n ↦ e j.succ) (reduce a (e 0) f) := by
  intro i x y h
  have same (b : A) : f i (join b x) = f i (join b y) := by
    apply hf
    intro j
    cases j using Fin.cases with
    | zero => exact fun _ ↦ rfl
    | succ j => simpa [join] using h j
  simp only [reduce, same]

private theorem separate (g : I → ℝ) (u v : I) (h : u ≠ v) :
    ∏ i, g i = g u * g v * ∏ i ∈ (univ.erase u).erase v, g i := by
  rw [mul_assoc, mul_prod_erase _ g (mem_erase.mpr ⟨h.symm, mem_univ v⟩),
    mul_prod_erase _ g (mem_univ u)]

omit [DecidableEq A] in
private theorem reduce_step (a : A) {e : Fin (n+1) → I × I}
    {f : I → (Fin (n+1) → A) → ℝ} (hf : Local e f) (hn : ∀ i x, 0 ≤ f i x)
    (hne : (e 0).1 ≠ (e 0).2) (x : Fin n → A) :
    (∑ b : A, ∏ i, f i (join b x)) ≤ ∏ i, reduce a (e 0) f i x := by
  let u := (e 0).1
  let v := (e 0).2
  let s := (univ.erase u).erase v
  let c := ∏ i ∈ s, f i (join a x)
  have hc : 0 ≤ c := prod_nonneg fun _ _ ↦ hn _ _
  have off (i) (hi : i ∈ s) : ¬ incident (e 0) i := by
    obtain ⟨iv, iu⟩ := mem_erase.mp hi
    exact not_or.mpr ⟨(mem_erase.mp iu).1, iv⟩
  have eq (b : A) : (∏ i, f i (join b x)) = f u (join b x) * f v (join b x) * c := by
    rw [separate _ u v hne]
    congr 1
    refine prod_congr rfl fun i hi ↦ hf i _ _ ?_
    intro j
    cases j using Fin.cases with
    | zero => exact fun h ↦ (off i hi h).elim
    | succ => simp [join]
  have other : (∏ i ∈ s, reduce a (e 0) f i x) = c :=
    prod_congr rfl fun i hi ↦ ite_eq_right (off i hi)
  rw [separate _ u v hne, other]
  simp only [eq, ← sum_mul]
  have hu : incident (e 0) u := Or.inl rfl
  have hv : incident (e 0) v := Or.inr rfl
  simp only [reduce, hu, hv, ↓reduceIte]
  exact mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun b ↦ f u (join b x)) (fun b ↦ f v (join b x))) hc

/-- The product of the local norms bounds the contraction over all edge labels. -/
theorem contraction (a : A) (e : Fin n → I × I) (f : I → (Fin n → A) → ℝ)
    (hne : ∀ j, (e j).1 ≠ (e j).2) (hf : Local e f) (hn : ∀ i x, 0 ≤ f i x) :
    (∑ x, ∏ i, f i x) ≤ ∏ i, Real.sqrt (normSq a e i (f i)) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact le_of_eq (prod_congr rfl fun i _ ↦ by
      simp [normSq, Real.sqrt_sq (hn i default)])
  | succ n ih =>
    rw [sum_cons]
    refine (sum_le_sum fun x _ ↦ reduce_step a hf hn (hne 0) x).trans ?_
    have hp (i) (x : Fin n → A) : 0 ≤ reduce a (e 0) f i x := by
      unfold reduce
      split
      · exact Real.sqrt_nonneg _
      · exact hn _ _
    have h := ih (fun j ↦ e j.succ) _ (fun j ↦ hne j.succ) (reduce_local a hf) hp
    simpa only [reduce_norm] using h

/-- Squared form for the colour count or the perfect-matching count. -/
theorem contraction_sq (a : A) (e : Fin n → I × I) (f : I → (Fin n → A) → ℝ)
    (hne : ∀ j, (e j).1 ≠ (e j).2) (hf : Local e f) (hn : ∀ i x, 0 ≤ f i x) :
    (∑ x, ∏ i, f i x)^2 ≤ ∏ i, normSq a e i (f i) := by
  have h0 : 0 ≤ ∑ x, ∏ i, f i x := sum_nonneg fun x _ ↦ prod_nonneg fun i _ ↦ hn i x
  refine (pow_le_pow_left₀ h0 (contraction a e f hne hf hn) 2).trans_eq ?_
  rw [← prod_pow]
  exact prod_congr rfl fun i _ ↦ Real.sq_sqrt (sum_nonneg fun x _ ↦ by
    split <;> positivity)

end LatinSquareBound.Cut

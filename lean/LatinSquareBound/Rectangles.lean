module

public import LatinSquareBound.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace LatinSquareBound

open Finset

/-- A row is a permutation, and entries in each column are distinct. -/
abbrev LatinRectangle (rows columns : ℕ) :=
  { r : Fin rows → Equiv.Perm (Fin columns) // ∀ c, Function.Injective (fun i => r i c) }

def residualRectangle {k n : ℕ} (P : LatinRectangle k n) : Bipartite (Fin n) (Fin n) :=
  fun c s => ∀ i, P.val i c ≠ s

instance {k n : ℕ} (P : LatinRectangle k n) : DecidableRel (residualRectangle P) :=
  fun _ _ => inferInstanceAs (Decidable (∀ _ : Fin k, _))

theorem residual_regular {k n : ℕ} (P : LatinRectangle k n) :
    Regular (residualRectangle P) (n-k) := by
  constructor
  · intro x
    have h : leftNeighbors (residualRectangle P) x =
        ((univ : Finset (Fin k)).image (fun i => P.val i x))ᶜ := by
      ext y
      simp [residualRectangle]
    rw [h, Finset.card_compl, Finset.card_image_of_injective _ (P.property x)]
    simp
  · intro y
    have inj : Function.Injective (fun i => (P.val i).symm y) := by
      intro i j hij
      change (P.val i).symm y = (P.val j).symm y at hij
      apply P.property ((P.val i).symm y)
      calc
        P.val i ((P.val i).symm y) = y := Equiv.apply_symm_apply _ _
        _ = P.val j ((P.val j).symm y) := (Equiv.apply_symm_apply _ _).symm
        _ = P.val j ((P.val i).symm y) := by rw [hij]
    have h : rightNeighbors (residualRectangle P) y =
        ((univ : Finset (Fin k)).image (fun i => (P.val i).symm y))ᶜ := by
      ext x
      simp only [mem_rightNeighbors, residualRectangle, mem_compl, mem_image, mem_univ,
        true_and, not_exists, ne_eq, Equiv.symm_apply_eq]
      exact ⟨fun h i he => h i he.symm, fun h i he => h i he.symm⟩
    rw [h, Finset.card_compl, Finset.card_image_of_injective _ inj]
    simp

noncomputable def rectangle12 : LatinRectangle 8 12 :=
  ⟨fun i => Equiv.ofBijective (Finite.witness i)
    (Finite.injective_iff_bijective.mp (Finite.witness_rows i)), Finite.witness_columns⟩

theorem rectangle12_missing (c s : Fin 12) :
    residualRectangle rectangle12 c s ↔ c.val / 4 = s.val / 4 := by
  simpa [residualRectangle, rectangle12] using Finite.witness_missing c s

theorem rectangle12_completion_count : factorCount 4 (residualRectangle rectangle12) = 191102976 := by
  let label : Fin 12 ≃ Fin 3 × Fin 4 := (finProdFinEquiv (m := 3) (n := 4)).symm
  have known := k44_count_of_labels label label (G := residualRectangle rectangle12) (fun c s => by
    rw [rectangle12_missing, Fin.ext_iff]
    rfl)
  exact known.trans Finite.order_twelve_arithmetic.2.1

/-- The block-shift construction attains the bound at every positive multiple of four. -/
theorem rectangle_attains_of_multiple {n : ℕ} (width : 4 ≤ n) (multiple : 4 ∣ n) :
    ∃ P : LatinRectangle (n-4) n, factorCount 4 (residualRectangle P) = 576^(n/4) := by
  obtain ⟨k, rfl⟩ := multiple
  have : NeZero k := ⟨by omega⟩
  classical
  let Symbols := ZMod k × ZMod 4
  let Shifts := {a : ZMod k // a ≠ 0} × ZMod 4
  have symbols_card : Fintype.card Symbols = 4*k := by simp [Symbols, ZMod.card, mul_comm]
  have shifts_card : Fintype.card Shifts = 4*k-4 := by
    unfold Shifts
    rw [Fintype.card_prod, Fintype.card_subtype_compl (fun a : ZMod k => a = 0)]
    simp [ZMod.card]
    omega
  let symbols : Fin (4*k) ≃ Symbols := (Fintype.equivFinOfCardEq symbols_card).symm
  let shifts : Fin (4*k-4) ≃ Shifts := (Fintype.equivFinOfCardEq shifts_card).symm
  let delta (i : Fin (4*k-4)) : Symbols := ((shifts i).1.val, (shifts i).2)
  have delta_inj : Function.Injective delta := by
    intro i j eq
    apply shifts.injective
    have first := congrArg (Prod.fst : Symbols → ZMod k) eq
    have second := congrArg (Prod.snd : Symbols → ZMod 4) eq
    exact Prod.ext (Subtype.ext first) second
  let translate (w : Symbols) : Equiv.Perm Symbols :=
    ⟨fun x => x+w, fun x => x-w, by intro x; simp, by intro x; simp⟩
  let P : LatinRectangle (4*k-4) (4*k) :=
    ⟨fun i => symbols.trans ((translate (delta i)).trans symbols.symm), by
      intro c i j eq
      exact delta_inj (add_left_cancel (symbols.symm.injective eq))⟩
  let labels : Fin (4*k) ≃ Fin k × Fin 4 := symbols.trans
    (Equiv.prodCongr (Fintype.equivFinOfCardEq (ZMod.card k)) (Fintype.equivFinOfCardEq (ZMod.card 4)))
  have avail (c s : Fin (4*k)) : residualRectangle P c s ↔ (symbols c).1 = (symbols s).1 := by
    change (∀ i, symbols.symm (symbols c + delta i) ≠ s) ↔ _
    constructor
    · intro missing
      by_contra ne
      let w : Shifts := (⟨(symbols s).1-(symbols c).1, sub_ne_zero.mpr (fun eq => ne eq.symm)⟩,
        (symbols s).2-(symbols c).2)
      apply missing (shifts.symm w)
      apply symbols.injective
      rw [Equiv.apply_symm_apply]
      change symbols c + ((shifts (shifts.symm w)).1.val, (shifts (shifts.symm w)).2) = symbols s
      rw [Equiv.apply_symm_apply]
      change symbols c + (symbols s - symbols c) = symbols s
      abel
    · intro same i eq
      have h := congrArg Prod.fst (symbols.symm.injective (eq.trans (symbols.symm_apply_apply s).symm))
      change (symbols c).1 + (shifts i).1.val = (symbols s).1 at h
      exact (shifts i).1.property (add_left_cancel (h.trans (same.symm.trans (add_zero _).symm)))
  have hcount := k44_count_of_labels labels labels (G := residualRectangle P) (fun c s => by
    rw [avail]
    exact ((Fintype.equivFinOfCardEq (ZMod.card k)).injective.eq_iff).symm)
  refine ⟨P, ?_⟩
  rw [Nat.mul_div_cancel_left k (by decide : 0 < 4)]
  exact hcount

theorem reduced12_bound_from_normalized_count {reduced prefixCount : ℕ}
    (hprefix : prefixCount = Finite.reducedSevenAtTwelve)
    (hcount : 120 * reduced ≤ prefixCount * 97240 * 576^3) :
    reduced ≤ 83423325107037049841271220411324564197888491520 ∧ reduced < 8343*10^43 := by
  rw [hprefix, Finite.reduced_twelve_arithmetic.1] at hcount
  have hle : reduced ≤ 83423325107037049841271220411324564197888491520 := by omega
  exact ⟨hle, hle.trans_lt Finite.reduced_twelve_arithmetic.2.1⟩

end LatinSquareBound

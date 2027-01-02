module

public import LatinSquareBound.Reduction

/-! Events in the original weighted proof. The boundary is a matching on both sides. -/

@[expose] public section
namespace LatinSquareBound.Recurrence

open Finset

variable {L R : Type}

def Eligible (G : Bipartite L R) (B : Block L R) : Prop :=
  B.1.card = B.2.card ∧ 3 ≤ B.1.card ∧ B.1.card ≤ 4 ∧
    ∃ m : PerfectMatching G, Survives m B

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def exits (G : Bipartite L R) [DecidableRel G] (B : Block L R) : Finset L :=
  B.1.filter fun x ↦ ∃ y, y ∉ B.2 ∧ G x y

noncomputable def forced (G : Bipartite L R) [DecidableRel G] (B : Block L R) :
    Finset (PerfectMatching G) := by
  classical
  exact univ.filter fun m ↦ Survives m B

@[simp] theorem mem_forced {G : Bipartite L R} [DecidableRel G] {B : Block L R}
    {m : PerfectMatching G} : m ∈ forced G B ↔ Survives m B := by
  classical
  simp [forced]

end LatinSquareBound.Recurrence

module

public import LatinSquareBound.Graph

/-! Induced bipartite graphs on the parts of a labelled decomposition. -/
public section
namespace LatinSquareBound.Glue

abbrev Fiber {X I : Type} (l : X → I) (i : I) := { x : X // l x = i }

variable {L R I : Type}

@[expose] def induced (G : Bipartite L R) (l : L → I) (r : R → I) (i : I) :
    Bipartite (Fiber l i) (Fiber r i) := fun x y ↦ G x.val y.val

instance (G : Bipartite L R) [DecidableRel G] (l : L → I) (r : R → I) (i : I) :
    DecidableRel (induced G l r i) := fun x y ↦ inferInstanceAs (Decidable (G x.val y.val))

end LatinSquareBound.Glue

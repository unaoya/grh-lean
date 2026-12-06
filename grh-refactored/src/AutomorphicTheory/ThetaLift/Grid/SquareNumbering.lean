module

public import Foundations.LinearAlgebra.General.LinearAlgebra.FiniteIndexEquivalences
public import Representations.DiscreteSeries.YoungDiagram.General.GridIndices

/-!
# Numbering the opposite vertices of a grid square

## Relation to the literature
Source: known.
-/

open DiscreteSeries

@[expose] public section



namespace ThetaLift

/-- Match the two pairs of opposite vertices using the consecutive numbering of the grid. -/
def gridSquareEquivAt {I : Type} {r : ℕ} (number : I ≃ Fin r) (t : ℕ)
    (z : Bool) (a b : ℕ) :
    GridNodeIndex I t z a b ⊕ GridNodeIndex I t z (a + 1) (b + 1) ≃
      GridNodeIndex I t z a (b + 1) ⊕ GridNodeIndex I t z (a + 1) b :=
  Equiv.sumCongrFinOfAddEq
    (gridIndexNumberAt number t z a b) (gridIndexNumberAt number t z (a + 1) (b + 1))
    (gridIndexNumberAt number t z a (b + 1)) (gridIndexNumberAt number t z (a + 1) b) (by
      simp only [Nat.add_mul, Nat.one_mul]
      ac_rfl)

end ThetaLift

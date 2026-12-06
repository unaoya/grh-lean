module

public import MainProof.Data.RowIndices
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.Basic

/-!
# Target Weyl dimension

## Relation to the literature

Source: new. The terminal row uses the Weyl index for its branching columns.
-/

open CyclotomicTower SchurModule

@[expose] public section


namespace AdmissibleData

/-- The cardinality of the Weyl index for the branching columns of the terminal row. -/
noncomputable abbrev targetWeylDimension {P : Parameters} (D : AdmissibleData P) : ℕ :=
  Fintype.card (WeylIndex (D.Y D.m)
    (branchingColumnCountsAt
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (keptColumnsAt D.k D.t D.halfGap)))

end AdmissibleData

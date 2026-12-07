module

public import MainProof.Data.Defs
public import Representations.SchurModule.YoungDiagram.General.TowerWeights
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-!
# Column counts of the initial lift

At each infinite place, the column counts give the Young diagram of the initial lift.
-/

open CyclotomicTower SchurModule

@[expose] public section

noncomputable section

namespace AdmissibleData

/-- The column counts `κ(τ, h)` for the initial lifted diagram. -/
abbrev liftColumnCounts {P : Parameters} (D : AdmissibleData P) : D.Φ → ℕ → ℕ :=
  columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)

end AdmissibleData

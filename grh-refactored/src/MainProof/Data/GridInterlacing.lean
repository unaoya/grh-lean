module

public import MainProof.Data.Sizes.Weights
public import MainProof.Data.HermitianSpaces
public import Representations.DiscreteSeries.YoungDiagram.General.Arithmetic
public import Representations.DiscreteSeries.YoungDiagram.Grids.GridInterlacing
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Ranks

/-!
# Interlacing at the diagonal grid nodes

`gridParamAt_diagonal_interlace` compares the doubled parameters of `Y` and `Ỹ` at
`(m, m)`. The comparison counts the base entries and the
added blocks above a given bound. The cardinality estimate for any node with
`i, j ≤ m` also follows from the lengths of those blocks.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : AdmissibleData P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Gaps, interlacing and sizes of the parameters -/




instance : Nonempty (D.GridIndex z i j) :=
  Nonempty.map (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j)).symm
    (nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty D.RowIndex) D.t z i j)

end Nodes

end AdmissibleData

end

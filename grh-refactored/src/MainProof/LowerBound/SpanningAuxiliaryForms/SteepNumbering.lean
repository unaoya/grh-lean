module

public import MainProof.Data.Parameters
public import Representations.DiscreteSeries.SteepParameters
public import MainProof.Data.RowIndices
public import MainProof.Data.LiftRanks
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.Weil.YoungDiagram.Grids.SteepNumbering
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.LiftIndices

/-!
# Steep numbering of the grid parameters

A common numbering of the base indices makes the parameters of Y₀ and Ỹ^0_0 steep.
The lowest K-type vanishes on the near block and is strictly decreasing on the far block,
where the signs alternate and the weights lie in [-3B, -B].
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open Rows

open PoincareMap

/-! ## Standard data -/

namespace AdmissibleData

/-- Let `D` be admissible data for the fixed parameters `P`. The parameter of the object `Y₀`
(`z = false`), of rank `D.r`, and minus that of `Ỹ^0_0 = Y₀ ⊕ E ẽ` (`z = true`, one more index),
whose doubles are `D.gridParam z 0 0 0 τ` (offset `0` at the node `(0, 0)`, lift number `0`), are
steep: for one numbering `e` of their indices, at every infinite place `τ`, the sign is `+` and the
weight of the lowest `K`-type is `0` on the block `D.InitIndex 0` of the basis indices of `X₀`
other than the last. On the other `2 ϱ + 2` (and for `Ỹ^0_0` one more) indices, `ϱ = D.ϱ` being the
number of hyperbolic planes of `Y₀`, the signs alternate and the weight decreases strictly within
`[-3 B, -B]`, where `B = D.liftWeight 0 τ` is the weight `κ + Δ / 2` for the weight `κ` and gap
`Δ` of the data. -/
noncomputable def steepNumbering {P : Parameters} (D : AdmissibleData P) (z : Bool) :
    D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
  splitNumbering (gridBaseNumber D.basisNumber z) (by grind [D.n_apply_zero])

end AdmissibleData

module

public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.Sizes.Weights

/-! # Parameters -/

section Parameters

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Rows

open Exchange

noncomputable section

namespace AdmissibleData

open Fintype Function Finset BlockIndex Exchange

section Steps

variable {j : ℕ} {P : Parameters} (D : AdmissibleData P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- The doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` with offset `o` has, at the
infinite place `τ`, the gap `D.gap` for the signs of the node (`HasGap`): its entries are distinct,
have the parity of the rank minus one, and differ by at least `2 * D.gap` where the signs differ. -/
lemma hasGap_gridParam (z : Bool) (o i j : ℕ) : (D.gridParam z o i j τ).HasGap D.gap :=
  hasGap_gridParamAt D.basisNumber D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ)

end Steps

end AdmissibleData

end
end

end Parameters

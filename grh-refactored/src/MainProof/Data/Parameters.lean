module

public import MainProof.Data.GridCentres
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Correspondence of the parameters across grid steps

`hasBlockEntriesAndSigns_gridParamAt` identifies the parameter and signs of a node with those
of its centre system. Each step inserts one block and satisfies
`ThetaLift.ParamsCorrespond` for the weights at the two ends.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Rows

open Exchange

noncomputable section

/-! ## Standard data -/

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

/-! ### The parameters at the two ends of a step correspond -/

/-- The separation `D.gap - D.t - 2` of the centres is at least `500 (N + N') ^ 3` for the ranks
`N`, `N'` of two nodes `(i, j)`, `(i', j')` of a grid with `i, j, i', j' ≤ m`. -/
lemma mul_card_gridIndex_add_pow_three_le {i' j' : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hi' : i' ≤ D.m)
    (hj' : j' ≤ D.m) :
    500 * (card (D.GridIndex z i j) + card (D.GridIndex z i' j')) ^ 3 ≤ D.gap - D.t - 2 := by
  rw [Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i j)),
    Fintype.card_congr (Equiv.cast (D.gridIndex_eq_gridNodeIndex z i' j'))]
  exact DiscreteSeries.mul_card_gridNodeIndex_add_pow_three_le
    (by simpa only [D.card_rowIndex] using D.r_add_one) hi hj hi' hj'
    (D.nat_le_of_hasLogBound :
      500 * (2 * D.n D.m + 2 * D.n D.m) ^ 3 + D.t + 2 ≤ D.gap)

end Steps

end AdmissibleData

end

module

public import MainProof.Data.Parameters
public import MainProof.Data.LiftRanks
public import AutomorphicTheory.Weil.YoungDiagram.Grids.TargetParameter
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Gap bounds for the target parameter

The doubled target parameter has gap `D.gap` for the signs of both the initial `Y` space and `W_j`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Ideal

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The number ϱ lies between m/4 and m, so that `exp (logX / 2 - 4) ≤ ϱ ≤ exp (logX / 2 + 2)`;
`u` chooses between the upper and the lower bound. -/
instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  exact .of_mem_Icc (D.m / 4) D.m
    (rowHyperbolicRank_mem_Icc ((by decide : 6 ≤ 10000).trans D.ten_thousand_le_m))
    (by cases u <;> grind [D.scale_inequalities])

end AdmissibleData

namespace AdmissibleData

section RowKernel

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) (v : D.Φ)

grind_pattern targetParameter_add_liftWeight_gap => targetParameterAt D.k (D.weight τ) D.halfGap p, D.liftWeight j τ

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`AdmissibleData.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := 0)
    D.basisNumber D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`AdmissibleData.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  hasGap_paramWAt (t := D.t) (weight := D.weight v) D.basisNumber D.k_pos
    D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v) j
    (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j v)

variable {s : D.RowIndex → ℤˣ}

end RowKernel

end AdmissibleData

end

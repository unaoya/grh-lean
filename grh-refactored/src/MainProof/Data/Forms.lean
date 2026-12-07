module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import MainProof.Data.LiftTowerGrading
public import AutomorphicTheory.AutomorphicForm.Spaces.Forms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.WeightParameters
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

/-!
# Forms on the column and row spaces

The forms on the definite spaces `X_j` use the column weight and the
determinant exponent. The forms on `Y_j` use its doubled Harish-Chandra
parameter and signs, with the conjugate type used in the Petersson pairing.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Exchange Finset Fintype Nat

variable {P : Parameters} (D : AdmissibleData P)

/-- Smooth algebraic forms on `X_j` of weight (`D.liftColumnCounts`, `D.lastEntry j`). -/
abbrev FormX (j : ℕ) : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.liftColumnCounts → ℂ) :=
  AlgForm (D.X j) D.liftColumnCounts (D.lastEntry j)

variable {D}

instance (j : ℕ) : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

variable (D)

/-! ## Standard data -/

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `(branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap))` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam (branchingColumnCountsAt D.liftColumnCounts (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) (D.paramY D.m) := by
  exact DiscreteSeries.isHCParam_gridParamAt_lastRowStage D.basisNumber D.r_add_one
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    (Nat.lt_of_lt_of_le (by decide : 0 < 10000) D.ten_thousand_le_m)
    D.m_even D.k_even D.r_odd D.t_odd D.k_add_t_add_one_le_halfGap
    D.weight (firstRowExcessAt D.aPlaces D.a)
    (fun τ ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ))

end AdmissibleData

end

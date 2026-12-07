module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.ThetaLift.UpperRow.ColumnLiftData
public import MainProof.Data.LiftTowerGrading
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.WeightParameters
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import MainProof.Data.Defs
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices

/-!
## Relation to the literature

Source: undetermined.

# Terminal branching for the composite theta lift

The branching matrix restricts forms from the terminal space of the upper
chain to the lower space. Its norm bound enters both the spanning argument
and the archimedean bound for the composite lift.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The bound `card D.Φ * (D.n D.m)^2 * D.gap` for the number of boxes in the tall columns of
the final diagram. The sum in the definition assigns the same bound to each infinite place. -/
abbrev tallColumnBoxBound : ℕ := SchurModule.tallColumnBoxBound D.Φ (D.n D.m) D.gap

/-- The branching norm exponent `6 l log l`, where `l` bounds the number of tall-column boxes. -/
noncomputable abbrev branchingLogNormSqBound : ℝ :=
  SchurModule.branchingLogNormSqBound D.tallColumnBoxBound

local notation "sourceColumns" =>
  D.liftColumnCounts

local notation "keptColumns" => keptColumnsAt D.k D.t D.halfGap

/-- The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. -/
def branching :
    Matrix (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m)
      (branchingColumnCountsAt sourceColumns keptColumns)) (WeylIndex (D.X D.m) sourceColumns) ℤ :=
  branchingMatrix (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt sourceColumns keptColumns) D.k
    (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)

/-! ## Standard data -/

/-- The branching map is equivariant for block matrices, satisfies the norm bound, and spans
the unitary intertwiners. -/
lemma isBranchingMap_branching :
    SchurModule.IsBranchingMap (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
      sourceColumns (branchingColumnCountsAt sourceColumns keptColumns)
      (sourceColumns - (fun _ ↦ keptColumns)) (D.lastEntry D.m) (D.lastEntry D.m)
      D.branching (Real.exp D.branchingLogNormSqBound) := by
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ + keptColumns (card (RowStageIndex (D.n 0) D.t D.m D.m)) := by
    rw [card_Y_m, SchurModule.keptColumnsAt_columnStageRank_sub_one (k := D.k) D.t_odd
      (Nat.lt_of_lt_of_le (by decide : 0 < 10000) D.ten_thousand_le_m) D.halfGap,
      Nat.cast_zero, add_zero]
  refine SchurModule.isBranchingMap_branchingMatrix
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt sourceColumns keptColumns) D.k (D.lastEntry D.m)
    (D.lastEntry D.m) (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)
    (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ SchurModule.keptColumnsAt_eq_zero_of_lt (k := D.k) D.t D.halfGap) h_last D.tallColumnBoxBound
    (SchurModule.sum_tallColumn_boxes_le
      (fun _ ↦ by simpa only [rankAt, card_Y_m] using Nat.sub_le (D.n D.m) 1)
      (fun τ _ hu ↦ D.columnsY_le τ hu))

/-- The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. -/
def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) sourceColumns (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (RowStageIndex (D.n 0) D.t D.m D.m) (branchingColumnCountsAt sourceColumns keptColumns) (D.lastEntry D.m) :=
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^
      (-branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ))) •
    restrictAlgFormAlongUnitBlock (D.lastIndexEquiv.sumCongr (.refl Unit))
      (D.branching.map (↑)) (fun g x hx ↦ by
        simpa using D.isBranchingMap_branching.mul_weylRep ℂ g 1 x hx)

end AdmissibleData

end

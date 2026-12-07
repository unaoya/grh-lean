module

public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinates
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateIntegrality
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData

/-!
# Degree and coefficient integrality of the line coordinates

Scaling the variables in the added columns gives the degree. The hook number of the
complementary diagram clears the denominators over each subring containing the entries
used in the constant rows.

## Main results

* `Exchange.stackedDetProdCoords_zsmul_isHomogeneous` gives the degree of each scaled coordinate.
* `Exchange.hookNumber_zsmul_stackedDetProdCoords_mem_range_of_targetParameter` gives its coefficient ring.
* `AdmissibleData.stackedMinorDegree_le` bounds the degree.
* `AdmissibleData.stackedMinorDenominator_pos` and `AdmissibleData.stackedMinorDenominator_le`
  give the positivity and upper bound of the denominator.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open _root_.Exchange (positiveColumnEquiv)

open _root_.Exchange (FlatIndex FirstFactorIndex AddedIndex)

noncomputable section

namespace AdmissibleData

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : AdmissibleData P}

/-- The degree from the complementary column heights is `∑ τ, ∑ h ∈ range N, (N - h) * κ τ h` boxes, where
`N = card (FirstFactorIndex D.RowIndex D.m j)` and `κ = (untwistedDescentPair j).colsPlus`. It counts the degree in
the variables of the added columns. -/
abbrev stackedMinorDegree (j : D.LiftIndex) : ℕ :=
  SchurModule.reflectedColumnDegree (untwistedDescentPair j).colsPlus (card (FirstFactorIndex D.RowIndex D.m j))

/-- The hook denominator for the complementary diagram. -/
abbrev stackedMinorDenominator (j : D.LiftIndex) : ℤ :=
  SchurModule.reflectedColumnHookNumber (untwistedDescentPair j).colsPlus (card (FirstFactorIndex D.RowIndex D.m j))

/-- The degree `stackedMinorDegree j` is at most `(10 * D.m + 1)` times the sum of
the determinant counts over the infinite places. -/
lemma stackedMinorDegree_le (j : D.LiftIndex) :
    stackedMinorDegree j ≤ (10 * D.m + 1) * ∑ τ : D.Φ, Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) := by
  simp only [stackedMinorDegree, SchurModule.reflectedColumnDegree, ↓card_detIndex_eq_sum]
  refine SchurModule.reflected_degree_le_of_width _ _ _ ?_
  intro τ h _ h_nonzero
  have h_begin : D.k ≤ h + 1 := by
    refine Nat.le_of_not_gt fun h_below ↦ h_nonzero ?_
    exact Exchange.colsPlus_eq_zero_before_initialRank
      (k := D.k) (weight := D.weight τ) (gap := D.halfGap)
      ((D.t : ℤ) / 2 - D.liftWeight j τ) h_below
  rw [Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
  have h_rank := D.r_add_one
  omega

/-- The hook denominator for the added columns is positive. -/
lemma stackedMinorDenominator_pos (j : D.LiftIndex) : 0 < stackedMinorDenominator j :=
  SchurModule.reflectedColumnHookNumber_pos (untwistedDescentPair j).colsPlus
    (card (FirstFactorIndex D.RowIndex D.m j))

/-- The hook denominator is at most `(d ^ d) ^ 3` for the degree `d` in the added columns. -/
lemma stackedMinorDenominator_le (j : D.LiftIndex) :
    stackedMinorDenominator j ≤ (stackedMinorDegree j ^ stackedMinorDegree j) ^ 3 :=
  SchurModule.reflectedColumnHookNumber_le_degree_pow (untwistedDescentPair j).colsPlus
    (card (FirstFactorIndex D.RowIndex D.m j))

end AdmissibleData

end

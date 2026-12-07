module

public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import MainProof.Data.ComparisonData
public import MainProof.Data.Sizes.Ranks
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateData
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylNormBounds
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SingleColumnWeylCoefficients
public import MainProof.Data.Defs
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Weights

/-!
# Polynomial and norm of the line coordinates

The coordinates of the determinant product in the Weyl basis are polynomials in the
variables of the added columns. Specialising those variables gives a vector whose squared
Weyl norm is bounded by the size of the entries in the determinants.

## Main results

* `Exchange.toPoly_stackedDetProdCoords_of_targetParameter` identifies the polynomial of the coordinate vector.
* `Exchange.sqrt_weylNormSq_zsmul_comp_eval_stackedDetProdCoords_le` bounds the norm after specialisation.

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

open _root_.Exchange (positiveColumnEquiv constantRowUnitColumn)

open _root_.Exchange (FlatIndex FirstFactorIndex AddedIndex)

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

/-!
## The polynomial map ζ

The polynomial P_V, which is `SchurModule.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `(FirstFactorIndex D.RowIndex D.m j)`.
-/

section LineCoordinates

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : AdmissibleData P}

/-- `D.posRank j < Fintype.card (FirstFactorIndex D.RowIndex D.m j)` leaves room for the
positive columns in the first-factor index set. -/
lemma posRank_lt_card_firstFactorIndex (j : D.LiftIndex) :
    D.posRank j < Fintype.card (FirstFactorIndex D.RowIndex D.m j) := by
  have h_stage := j.property.2
  rw [Exchange.card_firstFactorIndex h_stage, D.card_rowIndex]
  have hk := D.k_le_r
  unfold AdmissibleData.posRank DiscreteSeries.positiveRankAt
  omega

/-- The cardinality of `Exchange.DetIndex` with columns `(untwistedDescentPair j).colsPlus τ`
and depth `D.reducedHalfGap` is the sum of the column counts below
`Fintype.card (FirstFactorIndex D.RowIndex D.m j)`. -/
lemma card_detIndex_eq_sum (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) =
      ∑ h ∈ range (Fintype.card (FirstFactorIndex D.RowIndex D.m j)), (untwistedDescentPair j).colsPlus τ h := by
  refine Exchange.card_detIndex_eq_sum_of_targetParameter
    (weight := D.weight τ) (gap := D.halfGap) D.k_pos j.property.1 D.t_odd ?_
  exact posRank_lt_card_firstFactorIndex j

/-- The number of determinants at the infinite place `τ` is at most `natB + offWeight + Δ + m Δ`:
`D.natB` is the weight b at the b-places as a natural number, `D.offWeight` the weight at the other
places, and Δ = `D.gap` = 2 r⁸ the gap of the data. -/
lemma card_detIndex_le (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap := by
  have h_count := Exchange.card_detIndex_le_of_weight_le (t := D.t)
    D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap
    j.property.2 (D.weight_le_natB_add_offWeight τ)
  refine h_count.trans ?_
  calc
    liftWeightAt (D.natB + D.offWeight) D.halfGap D.m =
        D.natB + D.offWeight + D.halfGap + D.m * D.gap := by
      simp only [liftWeightAt, shiftedWeightAt, AdmissibleData.gap]
      ring
    _ ≤ _ := by
      have h_half : D.halfGap ≤ D.gap := by unfold AdmissibleData.gap; omega
      omega

end LineCoordinates

end AdmissibleData

end

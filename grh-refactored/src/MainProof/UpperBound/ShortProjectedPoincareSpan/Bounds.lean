module

public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses.PrimeLossSums
public import MainProof.Data.PoincareMap
public import MainProof.Data.ThetaLifts

/-!
# Bounds for short projected Poincaré lifts

## Relation to the literature

Source: new.
-/

open AutomorphicForm CyclotomicTower DiscreteSeries NumberFields SchurModule ThetaLift UnitaryGroups Weil
open Finset Real

@[expose] public section

noncomputable section

namespace AdmissibleData

/-- The four terms of the squared-norm exponent of the composite lift beyond its main term:
row slack, chain expansion, restriction, and the excess of the long-row size. -/
noncomputable def compositeLiftLogError {P : Parameters} (D : AdmissibleData P) : ℝ :=
  ThetaLift.compositeLiftLogError D.levelX D.m
      (ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
          (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ))
      D.jetExponent D.rowSize
    (rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)))
    (ThetaLift.restrictionLogError D.E D.N
      (SchurModule.branchingLogNormSqBound (SchurModule.tallColumnBoxBound D.Φ (D.n D.m) D.gap))
      (D.m * D.halfGap))
    (ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum)

variable {P : Parameters} (D : AdmissibleData P)

open LevelPlaces.LevelForm in
/-- The class count for the last level times the fourth power of the chosen group order. -/
def projectedPoincareClassFactor : ℝ :=
  UnitaryGroups.Space.projectedPoincareClassFactor
    (blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
      (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) (Nat.card D.chosenGL)

/-- The class count times the fourth power of the chosen group order is positive. -/
lemma projectedPoincareClassFactor_pos : 0 < D.projectedPoincareClassFactor :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)

/-- The short form's logarithmic squared-norm bound after the lift and projection. -/
noncomputable abbrev shortProjectedLiftLogNormSqBound {P : Parameters} (D : AdmissibleData P)
    (B : ℝ) : ℝ :=
  D.mainAmount - D.m * D.totalRemainder +
    2 * D.gainSum + B + D.compositeLiftLogError +
    log D.projectedPoincareClassFactor

end AdmissibleData

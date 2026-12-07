module

public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import MainProof.Data.CharacterLiftNorm
public import MainProof.Data.CriticalPairs
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LiftIndices

/-!
# The standard normalized main-pair reciprocal

The reciprocal combines the modulus factor, the integral value of the empty-row
pair, and the coefficient of the main-pair test form.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

open ProductFormula

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

/-! ## Standard data -/

namespace AdmissibleData

open CriticalPair

variable {P : Parameters} {D : AdmissibleData P}

/-- Multiply the inverse squared main-pair norm by
`ϑ.normQ ^ (card (RankOneIndex p.z) - 1)`, the untwisted empty-row value,
and `c₀ * star c₀`. -/
noncomputable def normalizedMainPairReciprocal {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (c₀ : ℂ) (ϑ : (ClassField.Twist D.E (D.M * D.N))) : ℂ :=
  ThetaLift.testFormReciprocal (ϑ.normQ ^ (card (RankOneIndex p.z) - 1))
    (q.integralAlgebraicPart hq.hasLiftRank .one) c₀ (ClassField.CriticalPair.normalizedPairLiftAtLevel (P := P) (s := D.towerExp)
      (p := p) (n := ClassField.RankOneIndex p.z) hp.hasLiftRank
      ϑ.toTameChar (D.levelPlaces ϑ.toTameChar)
      (p.mul_tamePart_eq_one_off_levelPlaces ϑ.toTameChar) (D.piMBar : ℂ))

end AdmissibleData

end

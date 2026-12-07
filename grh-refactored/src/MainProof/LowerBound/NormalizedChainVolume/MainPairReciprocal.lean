module

public import AutomorphicTheory.ThetaLift.PairLifts.NormalizedTestFormReciprocal
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import MainProof.Data.CriticalPairs
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces

/-! # MainPairReciprocal -/

section MainPairReciprocal

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

open ProductFormula

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace AdmissibleData

open CriticalPair

variable {P : Parameters} {D : AdmissibleData P}

/-- Multiply the inverse squared main-pair norm by
`ϑ.normQ ^ (card (RankOneIndex p.z) - 1)`, the untwisted empty-row value,
and `c₀ * star c₀`. -/
noncomputable abbrev normalizedMainPairReciprocal {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (c₀ : ℂ)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) : ℂ :=
  p.normalizedTestFormReciprocal hp.hasLiftRank hq.hasLiftRank
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (fun χ ↦ (D.levelPlaces χ).apart)
    D.range_chosenPlace (D.piMBar : ℂ) D.M D.f D.chosenGroupOrder c₀ ϑ.toTameChar

end AdmissibleData

end
end

end MainPairReciprocal

module

public import NumberTheory.ClassField.NumberTheory.Twists.RankOneIndex
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacterQuotientPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.CriticalPairs

/-! # CriticalPairs -/

section CriticalPairs

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData.CriticalPair
end AdmissibleData.CriticalPair

@[expose] public section

open Selmer

namespace AdmissibleData

open Set NumberField Finset Fintype AutChar

variable {P : Parameters}

namespace CriticalPair

variable {D : AdmissibleData P} (p : D.CriticalPair)

/-- The pair with the same character and the new point clamped to `[1, p.z]`. -/
noncomputable abbrev lowerPoint (z : ℕ) : D.CriticalPair := ClassField.CriticalPair.lowerPoint p z

end CriticalPair

end AdmissibleData
end

end CriticalPairs

module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import MainProof.Data.Defs
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes

/-! # LevelPrimeLiftLoss -/

section LevelPrimeLiftLoss

open CyclotomicTower NumberFields

@[expose] public section

open ThetaFunction

open Selmer

noncomputable section

namespace AdmissibleData

open Finset

variable {P : Parameters} (D : AdmissibleData P)

section

variable [PadicPlace D.N]

/-- The loss at a chosen place above `N`: the glued weight sum plus the Fourier denominators. -/
def levelPrimeLossAt : ℝ :=
  ThetaFunction.gluedAndDirectLiftLossAt D.gluedLiftExponent (ThetaFunction.directLiftExponentSum D.m D.f D.n)

end

end AdmissibleData

end
end

end LevelPrimeLiftLoss

module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.NearPairs
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PartnerWeightSums
public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries
public import Foundations.LinearAlgebra.NumberTheory.General.PadicFactorials
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import MainProof.Data.Defs

/-! # The number of factors given up at each place for the standard data -/

open CyclotomicTower

@[expose] public section



namespace AdmissibleData

variable {P : Parameters}

/-- The number `n♯ = ⌈6 b / k⌉` of factors given up at each place, for the numbers `b` and `k` of
the data `D`. -/
noncomputable def lossFactorCount (D : AdmissibleData P) : ℕ := ThetaLift.lossFactorCount D.b D.k

end AdmissibleData

module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.NearPairs
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PartnerWeightSums
public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries
public import Foundations.LinearAlgebra.NumberTheory.General.PadicFactorials
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import MainProof.Data.Sizes.ScaleAndTowerBounds

/-! # The number of factors given up at each place for the standard data -/

open CyclotomicTower

@[expose] public section

open Selmer


namespace AdmissibleData

variable {P : Parameters}

/-- The number `n♯ = ⌈6 b / k⌉` of factors given up at each place, for the numbers `b` and `k` of
the data `D`. -/
noncomputable def lossFactorCount (D : AdmissibleData P) : ℕ := ThetaLift.lossFactorCount D.b D.k

end AdmissibleData

module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import MainProof.Data.Defs

/-! # PrimeSums -/

section PrimeSums

open ClassField CyclotomicTower Finset Real ThetaFunction

@[expose] public section

open ThetaFunction


noncomputable section

namespace AdmissibleData

open Parameters Stirling

variable {P : Parameters} (D : AdmissibleData P)

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  have h_card : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  rw [h_card]
  exact numInfPlaces_E D.towerExp

end AdmissibleData

end
end

end PrimeSums

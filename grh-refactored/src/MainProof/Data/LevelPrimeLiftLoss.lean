module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import MainProof.Data.GeneratorPlaces
public import MainProof.Data.Sizes.LiftIndices
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces

/-!
# Glued and direct lift losses at the level prime

## Relation to the literature

Source: undetermined.
-/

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

open scoped Classical in
/-- The exponent for a glued pair of lifts. At each conjugate induced place, use the weight of
the first lift on `piNPlaces` and the weight of the second lift on its complement. -/
noncomputable def gluedPairLiftWeightSum (i : ℕ) : ℕ :=
  ThetaFunction.gluedPairLiftWeightSum D.liftWeight (fun τ ↦ star (inducedPlace τ) ∈ D.piNPlaces) i

/-- The exponent of the glued scalar at the chosen place above `N`. -/
def gluedLiftExponent : ℕ :=
  ∑ i ∈ range (D.ϱ + 1), D.gluedPairLiftWeightSum i

/-- The loss at a chosen place above `N`: the glued weight sum plus the Fourier denominators. -/
def levelPrimeLossAt : ℝ :=
  ThetaFunction.gluedAndDirectLiftLossAt D.gluedLiftExponent (ThetaFunction.directLiftExponentSum D.m D.f D.n)

end

/-- The uniform loss at `N` sums the supremum of the glued weight sums over the places
and the Fourier denominators, which are independent of the place. -/
def levelPrimeLoss : ℝ :=
  ThetaFunction.gluedAndDirectLiftLoss (fun ι : PadicPlace D.N ↦ @gluedLiftExponent P D ι)
    (ThetaFunction.directLiftExponentSum D.m D.f D.n)

end AdmissibleData

end

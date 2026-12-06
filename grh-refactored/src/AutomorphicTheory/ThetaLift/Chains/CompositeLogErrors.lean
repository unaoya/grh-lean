module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent

/-!
# Logarithmic errors for a composite theta lift

The squared-norm comparison includes the restriction cost, the remaining cost of the long rows,
and the coefficient bound after expanding the glued finite data.

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

/-- The logarithmic cost of the branching map together with the level contribution of the
weight shift at every infinite place. -/
def restrictionLogError
    (E : Type) [Field E] [CMType E] (N : ℕ) (branchLog weightShift : ℝ) : ℝ :=
  branchLog + Core.numInfPlaces E * weightShift * Real.log N

/-- The logarithmic excess at the infinite places with long rows, after subtracting the main
prime sum and the corresponding level contribution. -/
def stirlingLevelExcess
    {E : Type} [Field E] [CMType E] (places : Finset (NumberField.InfinitePlace E))
    (N m a : ℕ) (rowLog primeMain : ℝ) : ℝ :=
  places.card * (m * (rowLog - primeMain) - a * Real.log N)

/-- The logarithmic coefficient bound after expanding the glued tensors, with the factor of
the gluing level determined by the rank of the terminal space and the length of the chain. -/
def expandedTranslationLogBound
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I] {ε : I → ℤˣ}
    (_V : Space E I ε) (N m : ℕ) (coeffBound : ℝ) : ℝ :=
  Real.log (coeffBound * (N : ℝ) ^ (Core.numInfPlaces E * m * Fintype.card I))

end ThetaLift

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Complex.Basic

/-!
# Ordered composition of Rallis operators

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace ThetaLift

/-- The product `S 0 * ⋯ * S (m - 1)` of the Rallis operators on the same space in ascending
stage order. The indexing starts at zero, and the product is composition of endomorphisms.
Formerly `AdmissibleData.rallisProduct` for the operators on the standard target forms. -/
def rallisProduct {U : Type*} [AddCommGroup U] [Module ℂ U]
    (m : ℕ) (S : ℕ → Module.End ℂ U) : Module.End ℂ U :=
  ((List.range m).map S).prod

end ThetaLift

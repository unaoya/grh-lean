module

public import AutomorphicTheory.ThetaLift.Weil.Periods.Equivariant

/-!
# Test forms for Bessel periods

A period pairs a function on a graded unitary space with a test form on that
same space.

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

/-- A grading and a conjugate test form on the same hermitian space. The
positive index type is part of the chosen grading. -/
structure GradedConjugateForm {E ι : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε) (N : E) (s : ℕ)
    (kernel : GInf E ε → ℂ) where
  /-- The basis index type of the positive block of the grading. -/
  index : Type
  /-- The finite indexing of the basis of the positive block. -/
  [indexFintype : Fintype index]
  /-- Decidable equality on the basis indices of the positive block. -/
  [indexDecidableEq : DecidableEq index]
  /-- The grading used in computing the Bessel period. -/
  grading : Grading V N index s
  /-- The test form of conjugate kernel on the same space. -/
  form : V.Form (star kernel)

end ThetaLift.Seesaw

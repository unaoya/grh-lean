module

public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.LiftPairings

/-!
# Hecke polynomials of a single lift

Hecke polynomials at split places off the level transfer along a theta lift.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- `O.HasLiftHeckePolynomial (O.thetaLift hfit y) p` holds when the source form `y` has the
Hecke polynomials of `p` at the split places off the level. -/
lemma hasLiftHeckePolynomial_thetaLift [Nonempty r] (O : DescentPair E r n)
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l)
    {p : FinPlace E → ℕ → ℂ} {y : O.FormW l}
    (h_eigen : ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ O.places.conjClosure →
      HasHeckePolynomial (O.W.formRep (FormKernel.ofHC l O.signs)) hw (heckePolyEval r w (p w)) y) :
    O.HasLiftHeckePolynomial (O.thetaLift hfit y) p :=
  fun w hw hw_off ↦ O.hasHeckePolynomial_thetaLift hfit hw hw_off (h_eigen w hw hw_off)

end ThetaLift.DescentPair

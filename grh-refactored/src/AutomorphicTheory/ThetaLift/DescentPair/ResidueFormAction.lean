module

public import AutomorphicTheory.ThetaLift.DescentPair.Basic

/-!
# The residue-group action on algebraic forms

## Main definitions and results

The value of `O.formAction s Ξ` is the right translate of `Ξ` by the lift of
`diag(s, 1)`, multiplied by the product of tame character values.

## Notions from other files

`formAction` is the representation on forms in the level space of the descent pair.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.DescentPair

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- An element `s` of the finite group of the chosen places acts on a form on `V` as
`∏_w ψ_w(det s_w)` times translation by the lift of the family `diag(s_w, 1)`, whose block `s_w`
sits on the rows `O.incl`, the embedding of the indices of `W` into those of `V`. Translation is the
representation `algFormRep` on algebraic forms of weight `O.columnCount`, twisted by the power
`O.detExp` of the determinant. -/
lemma coe_formAction (s : O.ChosenGL r) (Ξ : O.FormV) :
    (O.formAction s Ξ).val =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det) • algFormRep O.columnCount
        O.detExp
        (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val Ξ.val :=
  rfl

end ThetaLift.DescentPair

end

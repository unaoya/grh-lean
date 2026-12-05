module

public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import New.AutomorphicForm.FormSpaces.PrincipalForms

/-!
# Spherical Hecke operators away from the level

Elements of the off-level group algebra that preserve principal level act on all principal form
spaces. The image of this action contains the split Hecke operators away from the chosen places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The Hecke algebra away from the level is the image of the spherical group-ring action. -/
def heckeAlgebra : Subalgebra ℂ
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.PrincipalForm V)) :=
  (AutomorphicForm.sphericalHeckeActionOnForms (Gf.trivialOn D.RowIndex (Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)))
    D.chosenLevel D.paramW).range

end Data

end New

end

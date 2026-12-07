module

public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces

/-! # RegularLiftEigenspaces -/

section RegularLiftEigenspaces

open AutomorphicForm CyclotomicTower NumberFields UnitaryGroups

@[expose] public section

namespace AdmissibleData

noncomputable section

open Submodule MonoidAlgebra Representation Module

variable {P : Parameters} (D : AdmissibleData P)
  {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The part of the forms of principal level on `V` for the eigensystem `p`: the forms on which
the Hecke operator at each `(w, i)` acts by the scalar `p (w, i)`. -/
def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.PrincipalForm V) :=
  ⨅ x : FinPlace D.E × ℕ, ((heckeOperatorAtChosenLevel (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.paramW x).val V).eigenspace (p x)

end

end AdmissibleData
end

end RegularLiftEigenspaces

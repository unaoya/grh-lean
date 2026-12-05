module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import New.AutomorphicForm.FormSpaces.HeckeAlgebra

/-!
# The Hecke action on good forms

The group algebra of the chosen residue groups acts on principal forms through the integral
lift of each residue matrix. Hecke operators away from the level commute with this action,
so they act on the image of the good idempotent.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- A spherical Hecke operator away from `M` preserves the good forms of `V`, the image of the
idempotent `D.e₀` in the forms of principal level. This is the resulting action of the Hecke
algebra on the good forms. -/
def heckeOnGood : D.heckeAlgebra →* End ℂ (D.GoodForm V) where
  toFun T := (T.val V).restrict <| by
    -- The good forms are the range of `e₀`, which commutes with `T`.
    rintro _ ⟨y, rfl⟩
    have h_comm : Commute (T.val V) ((D.principalRep V).asAlgebraHom D.e₀) :=
      commute_sphericalHeckeActionOnForms_levelRep_bot (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.paramW T V D.e₀
    exact ⟨T.val V y, LinearMap.congr_fun h_comm.eq.symm y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end Data

end New

end

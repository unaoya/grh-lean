module

public import MainProof.Data.Forms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.SourceLevel
public import MainProof.Data.PrimeLosses

/-!
# Algebraic source forms

The forms on `X_j` have the given column and last-entry weights. Source forms are the algebraic forms fixed by `D.levelX 0`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The source forms on `X₀`, fixed by the initial level `D.levelX 0`. -/
abbrev SourceForm :=
  levelSpace (algFormRep D.liftColumnCounts (D.lastEntry 0)) (D.levelX 0) 1

/-- Source forms are the initial level-fixed vectors of the algebraic form representation. -/
lemma sourceForm_eq_levelSpace :
    D.SourceForm = levelSpace (algFormRep D.liftColumnCounts (D.lastEntry 0)) (D.levelX 0) 1 := rfl

end AdmissibleData

end ColumnDefs

end

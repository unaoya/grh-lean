module

public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Defs

/-! # SourceFormSpace -/

section SourceFormSpace

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- Source forms are the initial level-fixed vectors of the algebraic form representation. -/
lemma sourceForm_eq_levelSpace :
    D.SourceForm = levelSpace (algFormRep D.liftColumnCounts (D.lastEntry 0)) (D.levelX 0) 1 := rfl

end AdmissibleData

end ColumnDefs

end
end

end SourceFormSpace

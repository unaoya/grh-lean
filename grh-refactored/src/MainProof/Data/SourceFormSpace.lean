module

public import MainProof.Data.Forms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.SourceLevel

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
  levelSpace (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) (D.levelX 0) 1

end AdmissibleData

end ColumnDefs

end

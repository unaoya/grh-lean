module

public import New.AutomorphicForm.Spaces.Forms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import New.YoungDiagram.Weights.Weights
public import New.AutomorphicForm.Levels.SourceLevel

/-!
# Algebraic source forms

The forms on `X_j` have the given column and last-entry weights. Source forms are the algebraic forms fixed by `D.levelX 0`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- Algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`) fixed by `D.levelX j`. -/
abbrev LevelFormX : Submodule ℂ (D.FormX j) :=
  levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j) 1

/-- The source forms on `X₀`, fixed by the initial level `D.levelX 0`. -/
abbrev SourceForm := D.LevelFormX 0

end New.Data

end ColumnDefs

end

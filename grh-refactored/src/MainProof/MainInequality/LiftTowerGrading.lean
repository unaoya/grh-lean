module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import MainProof.Data.HermitianSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.StandardLines
public import AutomorphicTheory.AutomorphicForm.Spaces.LiftTowerGrading
public import MainProof.Data.Defs

/-! # LiftTowerGrading -/

section LiftTowerGrading

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open WeilData NeZero
variable {P : Parameters} {D : AdmissibleData P}

end AdmissibleData

@[expose] public section

noncomputable section

namespace AdmissibleData

open Seesaw WeilData NeZero

variable {P : Parameters} {D : AdmissibleData P}

open Fintype

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
abbrev lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ Grading.ofIsStd D.isStd_spaceY_last D.lastIndexEquiv.symm (by simp [ne])

end AdmissibleData

end
end
end
end

end LiftTowerGrading

module

public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.Sizes.Ranks

/-!
# Standard spaces at the last lift stage

The standard row space at the last lift stage is used by the regular family and the main inequality.

## Relation to the literature

Source: new.
The specialization follows from the signs prescribed for the lift tower in this proof.
-/

open AutomorphicForm CyclotomicTower DiscreteSeries UnitaryGroups

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

instance instIsStdERowIndexSpaceWM : (D.spaceW D.m).IsStd :=
  -- `D.posRank D.m = D.r`, so that every index has the sign `+1`
  isStd_signedSpace (funext fun i ↦ by simp [signsW, signsWAt, positiveRankAt, ← r_add_one])

end AdmissibleData

end

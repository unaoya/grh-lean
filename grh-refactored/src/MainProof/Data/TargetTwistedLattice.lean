module

public import MainProof.Data.TerminalResidueLevel
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses

/-! # The twisted lattice of target forms

The target lattice uses the terminal row-chain lift at each allowed twist.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries ProductFormula

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- `targetTwistedLattice D` is the twisted lattice of the target forms with lifts
`D.Θ ϑ` at the terminal free levels. A twist `ϑ` is allowed at `p` when
`Nat.Coprime p ϑ.normQ`. -/
def targetTwistedLattice : TwistedLattice D.TargetForm (MFoldTwist D.E (D.M * D.N) D.m) :=
  AutomorphicForm.LevelPlaces.twistedLatticeOfFreeLevels
    (fun ϑ : MFoldTwist D.E (D.M * D.N) D.m ↦ D.levelPlaces ϑ.toTameChar)
    (fun ϑ ↦ blockParabolicResidueLevel (D.levelPlaces ϑ.toTameChar).placeAt
      (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
    (fun ϑ ↦ blockParabolicResidueDetChar (D.levelPlaces ϑ.toTameChar).placeAt
      (blockNumber D.m) Fin.succ
      (fun x l ↦ chainTamePart ϑ.toTameChar l ((D.levelPlaces ϑ.toTameChar).placeAt x)))
    D.Θ (fun p ϑ ↦ p.Coprime ϑ.normQ)
    (fun ϑ g ↦ classAut_lastResidueLevel_eq_bot ϑ.toTameChar g)

end AdmissibleData

end

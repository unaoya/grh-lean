module

public import MainProof.Data.LevelsAndForms
public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import MainProof.Data.CriticalPairs
public import MainProof.Data.Defs

/-! # MainPairHeckeBounds -/

section MainPairHeckeBounds

open CyclotomicTower

@[expose] public section

open GoodTwists

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

namespace AdmissibleData

variable {P : Parameters}

/-- The archimedean chain bound uses the base main Hecke allowance minus the jet cost,
multiplied by the number of main Hecke indices counted with multiplicity. -/
theorem chainReciprocalArchLogBound_eq_mainPairHecke (D : AdmissibleData P) :
    D.chainReciprocalArchLogBound =
      ThetaLift.chainReciprocalArchLogBound D.m D.targetDim D.comparisonOperatorArchLogBound
        (D.k * (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog)) := rfl

end AdmissibleData
end

end MainPairHeckeBounds

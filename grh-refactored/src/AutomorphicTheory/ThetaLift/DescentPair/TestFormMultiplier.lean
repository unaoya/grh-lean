module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.VacuumScale

/-!
# Multiplier of the block test form

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower NumberFields ThetaFunction

@[expose] public section


open Exchange

namespace ThetaLift

/-- The sharpness vacuum scale at the finite point `y`, times the untwisted value
of the twist block and the character mean of the last two blocks. The former name
`AdmissibleData.testFormMultiplier` specialized these factors to the standard data. -/
noncomputable def testFormMultiplier (P : Parameters) (s M h : ℕ)
    (degree : P.Φ s → ℕ) (y : Fin 12 × Unit → 𝔸f (P.E s))
    (twistBlockValue lastBlockMean : ℂ) : ℂ :=
  sharpnessVacuumScale P s M h degree y * twistBlockValue * lastBlockMean

end ThetaLift

end

module

public import KeyTheorems.GoodTwists.Denominators.TwistValuationBounds
public import KeyTheorems.GoodTwists.LiftRepresentations.LevelAndWeights
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.Defs

/-! # RegularLiftParameters -/

section RegularLiftParameters

open CyclotomicTower GoodTwists.Selmer

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The two level primes and chosen places of the regular family. -/
abbrev regularLiftLevel : LiftLevel D.E := ⟨D.levelPrime, {w | D.IsChosen w}⟩

/-- The rank and stage bounds of the regular family. -/
abbrev regularLiftRanks : LiftRankBounds := ⟨D.r, D.t, D.m, D.k⟩

/-- Each selected level prime divides the standard level norm. -/
lemma regular_levelPrime_dvd_M (i : Fin 2) : D.levelPrime i ∣ D.M := by
  fin_cases i <;> simp [AdmissibleData.LevelPrimes.M]

/-- The high lift weights and their separation in the regular family. -/
noncomputable abbrev regularLiftWeights : LiftWeightSchedule D.E := ⟨D.halfGap, D.liftWeight⟩

/-- The allowance for the twisted Selmer length at the coefficient prime. -/
noncomputable abbrev regularSelmerLengthBudget (p : ℕ) : NNReal :=
  twistedSelmerLengthBudget p D.f D.r D.chosenGroupOrder (twistRamificationAllowance p)

end AdmissibleData
end

end RegularLiftParameters

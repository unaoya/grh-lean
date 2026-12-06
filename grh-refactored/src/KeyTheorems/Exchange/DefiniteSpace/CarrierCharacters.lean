module

public import AutomorphicTheory.Weil.DualPair.Defs

/-!
# Characters in the carrier exchange

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields Weil

@[expose] public section

namespace Exchange

open WeilData

/-- The exponent of the splitting character in the first factor, for stage `j`,
added rank `t`, and source rank `k`. Formerly `AdmissibleData.firstFactorCharExp`. -/
def firstFactorCharExp (t k j : ℕ) : ℕ :=
  j + (t + k - 1) / 2

theorem firstFactorCharExp_eq (t k j : ℕ) :
    firstFactorCharExp t k j = j + (t + k - 1) / 2 :=
  rfl

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The first-factor character, obtained from the lift character by the prescribed
power of the splitting character. Formerly `AdmissibleData.firstFactorChar`. -/
noncomputable def firstFactorChar (liftCharacter : AutChar E) (t k j : ℕ) : AutChar E :=
  liftCharacter * upsilonU1 ^ firstFactorCharExp t k j

theorem firstFactorChar_eq (liftCharacter : AutChar E) (t k j : ℕ) :
    firstFactorChar liftCharacter t k j = liftCharacter * upsilonU1 ^ firstFactorCharExp t k j :=
  rfl

/-- The carrier character, formed from the reference character at stage zero. The
weight shift is the chain length plus the first-factor exponent, reduced by the
weight gap for each of the `j` stages. Formerly `AdmissibleData.carrierChar`. -/
noncomputable def carrierChar (baseCharacter : AutChar E) (m t k gap j : ℕ) : AutChar E :=
  baseCharacter * upsilonU1 ^ (↑(m + firstFactorCharExp t k j) - j * gap : ℤ)

end Exchange

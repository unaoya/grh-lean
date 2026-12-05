module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.NNReal.Basic

/-!
# Valuation allowances for a twist

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace GoodTwists.Selmer

/-- The arithmetic allowance for the length of a twisted Selmer group, plus the tolerance for
ramification. This is the component form of `New.Selmer.twistedSelmerLengthBound`. -/
noncomputable def twistedSelmerLengthBudget
    (p placeCount rank chosenGroupOrder : ℕ) (ramification : NNReal) : NNReal :=
  (4 * placeCount + 3) * rank * padicValNat p chosenGroupOrder + ramification

/-- The valuation allowance for the inverse ratio at a level prime used in period comparison.
This is the component form of `New.Selmer.inverseRatioValuationBound`. -/
noncomputable def inverseRatioValuationAtLevelPrime
    (p levelPrime : ℕ) (ramification : NNReal) : NNReal :=
  4 * padicValNat p (levelPrime - 1) + ramification

/-- The first level prime whose value differs from `p`. Formerly
`New.Selmer.offPrimeLevelIndex` for the two standard level primes. -/
def offPrimeLevelIndex (levelPrime : Fin 2 → ℕ) (p : ℕ) : Fin 2 :=
  if levelPrime 0 = p then 1 else 0

/-- For distinct level primes the selected prime differs from `p`. -/
theorem offPrimeLevelIndex_ne {levelPrime : Fin 2 → ℕ}
    (h_distinct : levelPrime 0 ≠ levelPrime 1) (p : ℕ) :
    levelPrime (offPrimeLevelIndex levelPrime p) ≠ p := by
  unfold offPrimeLevelIndex
  split_ifs with h
  · exact fun h_one ↦ h_distinct (h.trans h_one.symm)
  · exact h

end GoodTwists.Selmer

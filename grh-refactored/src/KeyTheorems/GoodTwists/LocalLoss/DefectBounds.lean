module

public import GaloisRepresentations.PadicHodge.Lifting.CupOrthogonalityBounds
public import KeyTheorems.GoodTwists.LocalLoss.Basic

/-!
# Tame and crystalline contributions to the local defect

## Relation to the literature

Source: undetermined.
-/

open GoodTwists

@[expose] public section

namespace GoodTwists.Selmer

/-- The coefficient of the level valuation in the tame defect. The factor `length` keeps room
for the loss of the rank-one summands. Formerly `New.Selmer.tameDefectCoefficient`. -/
def tameDefectValuationCoefficient (rank length halfGap : ℕ) : ℕ :=
  length * (2 * PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
    (halfGap ^ 2 + 1) (4 * length))

/-- Add the tame loss at the level to the crystalline loss at the prime `p`.
Formerly `New.Selmer.defectBound`. -/
noncomputable def tameCrystallineDefectBound
    (p level tameCoefficient steps sourceRank halfGap size : ℕ) : NNReal :=
  tameCoefficient * padicValNat p level + 3 * 10 ^ 5 * (steps / sourceRank) * crystallineLoss halfGap size p

/-- The local defect allowance per unit rank, with the infinite-place factor.
Formerly `New.Selmer.localDefectBound`. -/
def localDefectPerRankBound (placeCount : ℕ) (defect : NNReal) : NNReal :=
  4 * placeCount * defect

end GoodTwists.Selmer

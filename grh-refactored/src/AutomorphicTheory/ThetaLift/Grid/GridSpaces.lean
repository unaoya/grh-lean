module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Hermitian spaces along the two grids

The first column of the lower grid and the upper origin supply the nonstandard spaces.
At the origins the offset takes successive negatives. All other nodes are signed standard spaces.
-/

open NumberField NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

/-- Construct the Hermitian space of a grid node and offset from the spaces on the lower first
column and at the upper origin, and the signs on all nodes. -/
noncomputable def gridNodeSpace {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {ι : Bool → ℕ → ℕ → Type}
    [∀ z i j, Fintype (ι z i j)] [∀ z i j, DecidableEq (ι z i j)]
    (ε : (z : Bool) → ℕ → (i j : ℕ) → ι z i j → ℤˣ)
    (lowerColumn : ∀ j, Space E (ι false 0 j) (ε false 0 0 j))
    (upperOrigin : Space E (ι true 0 0) (ε true 0 0 0))
    (h_origin : ∀ z o, -(ε z o 0 0) = ε z (o + 1) 0 0) :
    ∀ (o : ℕ) (z : Bool) (i j : ℕ), Space E (ι z i j) (ε z o i j)
  | 0, true, 0, 0 => upperOrigin
  | 0, false, 0, j => lowerColumn j
  | o + 1, z, 0, 0 => h_origin z o ▸ (gridNodeSpace ε lowerColumn upperOrigin h_origin o z 0 0).neg
  | o, z, i, j => signedSpace E (ε z o i j)

end ThetaLift

end

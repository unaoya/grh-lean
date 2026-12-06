module

public import AutomorphicTheory.ThetaLift.DescentPair.BlockMass
public import Representations.DiscreteSeries.YoungDiagram.General.BlockParabolicOrders

/-!
# The index factors at the last level of a lift chain

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields Weil

@[expose] public section


open Exchange

namespace ThetaLift

open Fintype Matrix

/-- The twist-modulus exponent in the last level index. It is the negative of the number of
entries strictly above the diagonal blocks, with initial block `R` and `m` copies of `T`.
Formerly `AdmissibleData.lastLevelIndexExponent` for the standard blocks. -/
def lastLevelIndexExponent (R T : Type) [Fintype R] [Fintype T] (m : ℕ) : ℤ :=
  -(DiscreteSeries.parabolicEntryCount R T m : ℤ)

/-- The expression obtained by comparing the last level with the first stage of the chain.
The contribution from the single off-diagonal block cancels the product of the first two ranks. -/
theorem lastLevelIndexExponent_eq {R T : Type} [Fintype R] [Fintype T] (m : ℕ) :
    lastLevelIndexExponent R T m =
      ((DiscreteSeries.parabolicEntryCount R T 1 : ℤ) - card T * card R) * m - DiscreteSeries.parabolicEntryCount R T m := by
  simp [lastLevelIndexExponent, DiscreteSeries.parabolicEntryCount, DiscreteSeries.BlockIndex, mul_comm]

/-- The part of the last level index independent of the twist, computed from the first descent
pair `O` at the trivial twist. The two group orders are taken over the residue ring of the
level of `O`. Formerly `AdmissibleData.lastLevelIndexConstant` for the standard chain. -/
noncomputable def lastLevelIndexConstant {E R V : Type}
    [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] (O : DescentPair E R V) (m : ℕ) : ℂ :=
  let A := (O.levelModulus 1).ResidueRing
  (Nat.card (GL R A) : ℂ) * ((Nat.card (GL V A) : ℂ) / O.gramFactor) ^ m

end ThetaLift

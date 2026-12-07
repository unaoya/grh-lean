module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.ResidueTameCharacters
public import AutomorphicTheory.ThetaLift.Grid.PathData
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Tame characters on the edges of the grid

The family of residue characters of a lift is the product of the fixed tame part and the twist
power, with the twist present on the vertical edges. The grid modulus assembles the local
characters into a character of its residue ring.

## Relation to the literature
Source: known.
-/

open ClassField Fintype NumberFields

@[expose] public section


open Exchange


namespace ThetaLift

variable {E : Type} [Field E] [CMType E]

/-- The residue character of an edge uses the tame character at its changing index. -/
noncomputable def gridEdgeResidueCharacter (M : Modulus E)
    (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (e : GridNode × GridNode) : MulChar M.ResidueRing ℂ :=
  M.charOfTamePart
    (tame (IsGridVerticalEdge e.1 e.2) (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1))

end ThetaLift


namespace ThetaLift

variable {E : Type} [Field E] [CMType E]

/-- The two outgoing edges contribute both base powers and the twist power from the vertical edge. -/
lemma gridEdgeResidueCharacter_columnEdge_mul_rowEdge (M : Modulus E)
    (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ) (z : Bool) (a b : ℕ) :
    gridEdgeResidueCharacter M (gridLiftTamePart base twist) (columnEdge z a b) *
        gridEdgeResidueCharacter M (gridLiftTamePart base twist) (rowEdge z a b) =
      M.charOfTamePart (base ^ (a + 1 + (b + 1) : ℤ) *
        twist ^ ((if z then a else b) + 1)) := by
  simp only [gridEdgeResidueCharacter, ← Modulus.charOfTamePart_mul]
  congr 1
  cases z <;> simp [gridLiftTamePart, zpow_add, mul_assoc, mul_comm, mul_left_comm]

end ThetaLift

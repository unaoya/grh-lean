module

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

/-- The tame part of the lift character before reduction modulo the grid modulus. -/
noncomputable def gridLiftTamePart (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (vertical : Bool) (j : ℕ) : ∀ w : FinPlace E, MulChar (ResField w) ℂ :=
  base ^ ((j + 1 : ℕ) : ℤ) * (bif vertical then twist ^ (j + 1) else 1)

/-- The residue character of an edge uses the tame character at its changing index. -/
noncomputable def gridEdgeResidueCharacter (M : Modulus E)
    (tame : Bool → ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ)
    (e : GridNode × GridNode) : MulChar M.ResidueRing ℂ :=
  M.charOfTamePart
    (tame (IsGridVerticalEdge e.1 e.2) (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1))

end ThetaLift

namespace NumberFields.Modulus

variable {E : Type} [Field E] [CMType E]

/-- The character of a residue ring is multiplicative in the given tame parts. -/
lemma charOfTamePart_mul (M : Modulus E) (ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    M.charOfTamePart (ψ * ψ') = M.charOfTamePart ψ * M.charOfTamePart ψ' := by
  ext
  apply finprod_mul_distrib <;> toFinite_tac

end NumberFields.Modulus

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

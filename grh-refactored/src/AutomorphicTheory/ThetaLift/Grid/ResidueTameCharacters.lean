module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Tame characters and residue reduction

The tame part of a lifted character and the multiplicativity of residue reduction.

## Relation to the literature

Source: undetermined.
-/

open ClassField Fintype NumberFields

@[expose] public section

noncomputable section

namespace ThetaLift

variable {E : Type} [Field E] [CMType E]

/-- The tame part of the lift character before reduction modulo the grid modulus. -/
noncomputable def gridLiftTamePart (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (vertical : Bool) (j : ℕ) : ∀ w : FinPlace E, MulChar (ResField w) ℂ :=
  base ^ ((j + 1 : ℕ) : ℤ) * (bif vertical then twist ^ (j + 1) else 1)

end ThetaLift

namespace NumberFields.Modulus

variable {E : Type} [Field E] [CMType E]

/-- The character of a residue ring is multiplicative in the given tame parts. -/
lemma charOfTamePart_mul (M : Modulus E) (ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    M.charOfTamePart (ψ * ψ') = M.charOfTamePart ψ * M.charOfTamePart ψ' := by
  ext
  apply finprod_mul_distrib <;> toFinite_tac

end NumberFields.Modulus

end

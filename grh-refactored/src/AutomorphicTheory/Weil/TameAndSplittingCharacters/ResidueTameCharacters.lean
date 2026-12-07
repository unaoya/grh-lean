module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Tame characters and residue reduction

At stage `j + 1` the tame part is `base ^ ((j + 1 : ℕ) : ℤ)`, multiplied by
`twist ^ (j + 1)` when `vertical` is true. For any modulus `M`,
`M.charOfTamePart` takes products of tame parts to products of residue characters.

## Relation to the literature

Source: undetermined.
-/

open ClassField Fintype NumberFields

@[expose] public section

noncomputable section

namespace ThetaLift

variable {E : Type} [Field E] [CMType E]

/-- At stage `j + 1`, the tame part is `base ^ ((j + 1 : ℕ) : ℤ)`
times `twist ^ (j + 1)` when `vertical` is true, and just the base power otherwise. -/
noncomputable def gridLiftTamePart (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (vertical : Bool) (j : ℕ) : ∀ w : FinPlace E, MulChar (ResField w) ℂ :=
  base ^ ((j + 1 : ℕ) : ℤ) * (bif vertical then twist ^ (j + 1) else 1)

end ThetaLift

namespace NumberFields.Modulus

variable {E : Type} [Field E] [CMType E]

/-- For tame parts `ψ` and `ψ'`, reduction sends `ψ * ψ'`
to `M.charOfTamePart ψ * M.charOfTamePart ψ'`. -/
lemma charOfTamePart_mul (M : Modulus E) (ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    M.charOfTamePart (ψ * ψ') = M.charOfTamePart ψ * M.charOfTamePart ψ' := by
  ext
  apply finprod_mul_distrib <;> toFinite_tac

end NumberFields.Modulus

end

module

public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField

/-!
# Nonsplit primes below a real cutoff

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section


namespace ThetaFunction

/-- Below the cutoff the quadratic character is inert or ramified. -/
abbrev IsSmallNonsplit (d : ℕ) [Fact d.Prime] (x₁ : ℝ) (p : ℕ) : Prop := p < x₁ ∧ chiK d p ≠ 1

end ThetaFunction

end

module

public import NumberTheory.ClassField.SplittingCharacters.Defs

/-!
# Arithmetic data for the Weil representation

The imaginary element `ȷ` specifies the additive pairing. The finite
idele `α` makes the standard lattice self-dual for that pairing, and
the splitting character is prescribed on uniformizers at places fixed
by conjugation.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace Weil

open NumberField Valued

variable (E : Type*) [Field E] [CMType E]

/-- Arithmetic data for the Weil representation on a CM field. The imaginary
element `ȷ` has positive imaginary part throughout the CM type and gives an
integral `(1 - ȷ⁻¹) / 2`. The idele `α` makes the integral finite adeles self-dual
for `(z, u) ↦ ψf (ȷ α ᾱ z u)`. The splitting character is `-1` on the chosen
uniformizers at places fixed by conjugation. -/
class WeilArithmeticData extends SplittingChar E where
  /-- The element ȷ of E. -/
  j : E
  /-- ȷ is purely imaginary: its conjugate is −ȷ. -/
  star_j : star j = -j
  /-- ȷ has positive imaginary part under each embedding of the CM type. -/
  im_pos (w : InfinitePlace E) : 0 < (Φ w j).im
  /-- The finite idele α of E. -/
  α : (𝔸f E)ˣ
  /-- At every finite place w, the order of ȷαᾱ is minus the order of the different of E. -/
  self_dual (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
      v ((algebraMap E (𝔸f E) j * α.1 * star α.1) w) =
        .exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)))
  /-- c₀ = (1 − ȷ⁻¹) / 2 is an algebraic integer. -/
  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)
  /-- At a finite place w fixed by conjugation, υ is −1 on the chosen uniformiser. -/
  υ_inert (w : FinPlace E) : star w = w → υ.atUniformizer w = -1

attribute [simp] WeilArithmeticData.star_j

variable {E} [WeilArithmeticData E]

/-- The element ȷ of the Weil data is nonzero, since Im τȷ > 0 at every infinite place τ. -/
lemma WeilArithmeticData.j_ne_zero : (j : E) ≠ 0 := by
  intro hj
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  simpa [hj] using im_pos w

end Weil

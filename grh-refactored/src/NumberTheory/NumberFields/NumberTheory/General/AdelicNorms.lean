module

public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation

/-! # The integral component of an adelic extension -/

open Analysis ClassField Existence MatrixAlgebra NumberFields

@[expose] public section

open NumberField

namespace NumberFields

/-- Let `σ` be an embedding of the number field `E` into a `p`-adic field `F`, that is, a normed
algebra over `ℚ_p` that is a field, here ultrametric and not necessarily complete. The image of a
finite adele `x` under the extension of `σ` to finite adeles has norm at most one if and only if
the component of `x` at the place induced by `σ` is integral. -/
lemma norm_adeleExtension_le_one_iff {E F : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)
    {x : 𝔸f E} : ‖adeleExtension σ x‖ ≤ 1 ↔ Valued.v (evalAt (placeOfEmb σ) x) ≤ 1 := by
  -- `adeleExtension σ` is by definition the component at the place, mapped by the extension of `σ`.
  change ‖placeOfEmbExtension σ (evalAt (placeOfEmb σ) x)‖ ≤ 1 ↔ _
  exact (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one

end NumberFields

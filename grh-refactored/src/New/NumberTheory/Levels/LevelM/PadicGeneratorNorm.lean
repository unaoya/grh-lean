module

public import NumberTheory.NumberFields.General.NumberTheory.IntegralElementsNorm

/-!
# The p-adic norm of a complex conjugate of an algebraic integer
-/

open NumberFields

@[expose] public section

namespace NumberFields

/-- The complex conjugate of an algebraic integer has p-adic norm at most one
under the specified embedding. The former name `New.Data.norm_star_piMBar_le_one`
applied this to the chosen-level generator. -/
lemma norm_padic_star_le_one_of_isIntegral
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {a : ℂ}
    (ha : IsIntegral ℤ a) : ‖ιₚ (star a)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) ha

end NumberFields

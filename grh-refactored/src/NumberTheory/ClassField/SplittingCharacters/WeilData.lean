module

public import NumberTheory.ClassField.SplittingCharacters.WeilArithmeticData

/-!
# Weil data with a root of unity

The arithmetic data for the Weil representation are combined with the primitive 5040th-root
hypothesis. The scale idele and the element of trace one are determined by the arithmetic data.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace Weil

section WeilData

open MulEquiv NumberField Valued

variable (E : Type*) [Field E] [CMType E]

/-- Arithmetic data for the Weil representation together with a primitive
5040th root of unity in the CM field. -/
class WeilData extends HasPrimitiveRoot5040 E, WeilArithmeticData E

namespace WeilData

export Weil.WeilArithmeticData (j star_j im_pos α self_dual isIntegral_traceOne υ_inert)

export ClassField.SplittingChar (υ υ_unit υ_star)

/-- The idele whose component at each infinite place τ is (2π Im τȷ)^(-1/2) and whose finite
part is α. -/
@[simps! -isSimp val_fst val_snd]
noncomputable def scaleIdele [WeilArithmeticData E] : (𝔸 E)ˣ :=
  prodUnits.symm
    (piUnits.symm fun w ↦
        Units.mk0 ↑(√(2 * Real.pi * (Φ w j).im))⁻¹ (mod_cast by positivity [im_pos w]),
      α)

variable {E} [WeilArithmeticData E]

/-- The element c₀ = (1 − ȷ⁻¹)/2 of E, ȷ from the Weil data; it is an algebraic integer with
c₀ + c̄₀ = 1. -/
def traceOne : E := (1 - j⁻¹) / 2

end WeilData

namespace WeilData

variable {E} [WeilData E]

/-- The imaginary element of `WeilData E` is nonzero. -/
@[grind .]
lemma j_ne_zero : (j : E) ≠ 0 := WeilArithmeticData.j_ne_zero

end WeilData

end WeilData

end Weil

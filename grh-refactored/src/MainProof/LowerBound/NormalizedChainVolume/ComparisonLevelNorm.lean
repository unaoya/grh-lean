module

public import MainProof.Data.ChosenPlaces
import NumberTheory.NumberFields.General.Algebra.ConjugateNormDivisibility
public import MainProof.Data.Defs

/-! # ComparisonLevelNorm -/

section ComparisonLevelNorm

open AutomorphicForm ClassField CyclotomicTower NumberFields

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

open NumberField in
/-- The integer `M ^ c` belongs to the untwisted level ideal of exponent `c`. -/
lemma cast_levelNorm_pow_mem_untwistedModulus (c : ℕ) :
    ((D.M ^ c : ℕ) : RingOfIntegers D.E) ∈ (D.untwistedModulus c).ideal :=
  D.ideal_untwistedModulus_eq_span.ge
    (Ideal.mem_span_singleton.2 (NumberFields.pow_dvd_natCast_pow_of_mul_star_eq D.piM_mul_star c))

open NumberField in
/-- The level norm lies in the product of the chosen place ideals. -/
lemma levelNorm_mem_chosenPlaces :
    (D.M : 𝓞 D.E) ∈ ∏ i, ((D.levelPlaces TameChar.one).chosenPlace i).asIdeal := by
  simpa only [untwistedModulus, twistModulus, LevelPlaces.levelModulus, pow_one,
    Bool.false_eq_true, ite_false, mul_one] using cast_levelNorm_pow_mem_untwistedModulus (D := D) 1

end AdmissibleData
end

end ComparisonLevelNorm

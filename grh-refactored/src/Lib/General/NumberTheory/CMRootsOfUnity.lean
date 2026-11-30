module

public import Lib.General.NumberTheory.NumberFieldEmbeddings

/-!
# Roots of unity in CM fields

Integral roots of unity of orders dividing 5040 give a fourth root and a quadratic period.
The lemmas compute their trace, norm and conjugation.
-/

@[expose] public section

noncomputable section

open NumberField IsCMField

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex conjugation `star` inverts the roots of unity in the ring of integers `𝓞 E` of a CM
number field `E`. -/
lemma star_mul_self_of_isPrimitiveRoot {n : ℕ} {y : 𝓞 E} (hn : n ≠ 0)
    (hy : IsPrimitiveRoot y n) : star y * y = 1 := by
  let u : (𝓞 E)ˣ := (hy.isUnit hn).unit
  have hu : IsOfFinOrder u := (hy.isUnit_unit hn).isOfFinOrder hn
  have h_conj : unitsComplexConj E u = u⁻¹ := unitsComplexConj_torsion E ⟨u, hu⟩
  calc star y * y = (unitsComplexConj E u * u : (𝓞 E)ˣ) := rfl
    _ = 1 := by rw [h_conj, inv_mul_cancel, Units.val_one]

namespace HasPrimitiveRoot5040

/-- Integral primitive root of divisor order obtained by taking a power.
Rewritten from `exists_isPrimitiveRoot_of_dvd`. -/
def divisorRoot (ζ : 𝓞 E) (n : ℕ) : 𝓞 E := ζ ^ (5040 / n)

omit [NumberField E] [IsCMField E] in
/-- The power has precisely the specified order. Rewritten from `exists_isPrimitiveRoot_of_dvd`. -/
lemma divisorRoot_spec {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ 5040) {n : ℕ} (hn : n ∣ 5040) :
    IsPrimitiveRoot (divisorRoot ζ n) n :=
  hζ.pow (by norm_num) (Nat.div_mul_cancel hn).symm

/-- Integral square root of minus one. Rewritten from `exists_mul_self_eq_neg_one`. -/
def fourthRoot (ζ : 𝓞 E) : 𝓞 E := divisorRoot ζ 4

/-- Square and conjugation of the fourth root. Rewritten from `exists_mul_self_eq_neg_one`. -/
lemma fourthRoot_spec {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ 5040) :
    fourthRoot ζ * fourthRoot ζ = -1 ∧ star (fourthRoot ζ) = -fourthRoot ζ := by
  let i := fourthRoot ζ
  have hi : IsPrimitiveRoot i 4 := divisorRoot_spec hζ (by norm_num)
  have hi_sq : i ^ 2 = -1 := (hi.pow (by norm_num) rfl).eq_neg_one_of_two_right
  have h_inv : star i * i = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hi
  change i * i = -1 ∧ star i = -i
  constructor <;> grind

/-- Negative quadratic Gaussian period of the seventh root.
Rewritten from `exists_add_star_eq_one_mul_star_eq_two`. -/
def quadraticPeriod (ζ : 𝓞 E) : 𝓞 E :=
  let η := divisorRoot ζ 7
  Neg.neg (η + η ^ 2 + η ^ 4)

/-- Trace and norm of the quadratic period.
Rewritten from `exists_add_star_eq_one_mul_star_eq_two`. -/
lemma quadraticPeriod_spec {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ 5040) :
    quadraticPeriod ζ + star (quadraticPeriod ζ) = 1 ∧
      quadraticPeriod ζ * star (quadraticPeriod ζ) = 2 := by
  let η := divisorRoot ζ 7
  have hη : IsPrimitiveRoot η 7 := divisorRoot_spec hζ (by norm_num)
  have h_pow : η ^ 7 = 1 := hη.pow_eq_one
  have h_sum : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 + η ^ 5 + η ^ 6 = 0 := by
    simpa [Finset.sum_range_succ] using hη.geom_sum_eq_zero (by norm_num)
  have h_inv : star η * η = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hη
  have h_star : star η = η ^ 6 := by linear_combination η ^ 6 * h_inv - star η * h_pow
  have h_conj : star (-(η + η ^ 2 + η ^ 4)) = -(η ^ 3 + η ^ 5 + η ^ 6) := by
    simp only [star_neg, star_add, star_pow, h_star]
    linear_combination (-η ^ 5 - η ^ 3 * (η ^ 14 + η ^ 7 + 1)) * h_pow
  change -(η + η ^ 2 + η ^ 4) + star (-(η + η ^ 2 + η ^ 4)) = 1 ∧
    -(η + η ^ 2 + η ^ 4) * star (-(η + η ^ 2 + η ^ 4)) = 2
  constructor
  · linear_combination h_conj - h_sum
  · linear_combination -(η + η ^ 2 + η ^ 4) * h_conj + h_sum + (3 + η + η ^ 2 + η ^ 3) * h_pow

/-- An integer with unit difference from its conjugate. Rewritten from `exists_isUnit_sub_star`. -/
def skewUnitGenerator (ζ : 𝓞 E) : 𝓞 E := fourthRoot ζ * quadraticPeriod ζ

/-- The difference is the fourth root itself. Rewritten from `exists_isUnit_sub_star`. -/
lemma skewUnitGenerator_spec {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ 5040) :
    IsUnit (skewUnitGenerator ζ - star (skewUnitGenerator ζ)) := by
  obtain ⟨hi_sq, hi_star⟩ := fourthRoot_spec hζ
  have h_trace := (quadraticPeriod_spec hζ).1
  have h_sub : skewUnitGenerator ζ - star (skewUnitGenerator ζ) = fourthRoot ζ := by
    unfold skewUnitGenerator
    rw [star_mul', hi_star]
    linear_combination fourthRoot ζ * h_trace
  exact .of_mul_eq_one (-fourthRoot ζ) (by rw [h_sub, mul_neg, hi_sq, neg_neg])

end HasPrimitiveRoot5040

end New

end

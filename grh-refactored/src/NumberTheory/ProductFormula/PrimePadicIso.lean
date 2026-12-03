module

public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField -- shake: keep
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# p-adic embeddings of complex numbers

An embedding indexed by a rational prime supplies a place on the completion and a valuation
subring of the complex numbers.

## Relation to the literature

Source: undetermined. Standard facts on embeddings of `ℂ` into a `p`-adic field; no reference is
recorded here.
-/

open MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace ProductFormula

/-- A prime `p` together with an isomorphism of `ℂ` with the algebraic closure `ℚ̄_p` of `ℚ_p`. -/
structure PrimePadicIso : Type where
  /-- The prime `p`. -/
  prime : Nat.Primes
  /-- The isomorphism `ℂ ≃+* ℚ̄_p`. -/
  iso : ℂ ≃+* PadicAlgCl prime

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_p` given by `ι ∣ p`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev integers : ValuationSubring ℂ := (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

open scoped NNReal

/-- The multiplicative valuation of the embedding restricted to its ring of integers. -/
def integerValuation : Valuation ι.integers ℝ≥0 :=
  (NormedField.valuation.comap ι.place.ιₚ).comap ι.integers.subtype

/-- An element of the ring of integers has valuation norm at most one. -/
lemma integerValuation_le_one (z : ι.integers) : ι.integerValuation z ≤ 1 := z.prop

/-- The valuation norm of the rational prime of the place is its reciprocal. -/
lemma integerValuation_prime :
    ι.integerValuation ((ι.prime : ℕ) : ι.integers) = ((ι.prime : ℕ) : ℝ≥0)⁻¹ := by
  apply NNReal.eq
  simpa only [integerValuation, Valuation.comap_apply, NormedField.valuation_apply,
    coe_nnnorm, NNReal.coe_inv, NNReal.coe_natCast,
    map_natCast] using (norm_p_eq_inv (F := ℂ_[ι.prime]))

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

/-- Conjugating the p-adic embedding twice recovers the original embedding. -/
lemma conj_conj : ι.conj.conj = ι := by
  cases ι with
  | mk p f =>
    have h : (⟨p, f⟩ : PrimePadicIso).conj.conj.iso = f := by
      apply RingEquiv.ext
      intro z
      simp [PrimePadicIso.conj, starRingAut_apply]
    exact congrArg (PrimePadicIso.mk p) h

/-- The embedding `ℂ → ℂ_p` given by `ι ∣ p` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- The image of the prime of the p-adic embedding has norm strictly less than one. -/
lemma norm_iso_prime_lt_one :
    ‖ι.iso ((ι.prime : ℕ) : ℂ)‖ < 1 := by
  rw [map_natCast]
  exact norm_p_lt_one

/-- Let `ι` consist of the prime `p = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_p`. If `x`
divides `p ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ p ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

/-- Rational powers of a natural number prime to the prime of `ι` have norm one.
Clearing the denominator of the exponent reduces to an integer power of the same unit. -/
lemma norm_map_ofReal_nat_rpow_eq_one {N : ℕ} (hN : (ι.prime : ℕ).Coprime N) (a : ℚ) :
    ‖ι.iso (((N : ℝ) ^ (a : ℝ) : ℝ) : ℂ)‖ = 1 := by
  have h_exp : (a : ℝ) * a.den = a.num := mod_cast a.mul_den_eq_num
  have h_pow : (((N : ℝ) ^ (a : ℝ) : ℝ) : ℂ) ^ a.den = (N : ℂ) ^ a.num := by
    simp [← Complex.ofReal_pow, ← Real.rpow_mul_natCast, h_exp]
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) a.den_nz, ← norm_pow, ← map_pow, h_pow]
  simp [hN.norm_natCast_eq_one]

end PrimePadicIso

end ProductFormula

end

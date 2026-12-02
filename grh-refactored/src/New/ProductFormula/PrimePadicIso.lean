module

public import Lib.General.NumberTheory.ImaginaryQuadraticField -- shake: keep
public import Lib.General.NumberTheory.PadicAlgebraicClosure
public import Lib.General.Algebra.AdicCompletion

/-!
# p-adic embeddings of complex numbers

An embedding indexed by a rational prime supplies a place on the completion and a valuation
subring of the complex numbers.
-/

@[expose] public section

noncomputable section

namespace New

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

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

/-- The embedding `ℂ → ℂ_p` given by `ι ∣ p` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- Let `ι` consist of the prime `p = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_p`. If `x`
divides `p ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ p ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

end PrimePadicIso

end New

end

module

public import New.ProductFormula.Basic

/-! # Height bounds under multiplication by powers of local units -/

@[expose] public section

namespace New.HeightLe

open Finset

/-- Multiplying each nonzero value by an integer power of a natural number coprime to the
prime of that value's embedding preserves the height bound. Zero values are also allowed. -/
lemma of_eq_zpow_mul_of_coprime {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {q : PrimePadicIso → ℕ} (h_height : HeightLe c y) (hc : c ≤ c')
    (hq : ∀ ι, Nat.Coprime ι.prime (q ι))
    (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (q ι : ℂ) ^ k * y ι) :
    HeightLe c' y' := by
  refine h_height.mono hc fun ι ↦ ?_
  by_cases h_zero : y' ι = 0
  · simp [h_zero]
  · obtain ⟨k, hk⟩ := hy ι h_zero
    rw [hk, map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, (hq ι).norm_natCast_eq_one,
      one_zpow, one_mul]

/-- The inverse of a product of real families times a rational power of a natural number
coprime to the prime of the embedding has height at most the sum of the heights of the
inverse factors. -/
lemma inv_rpow_mul_prod {A : Type*} {s : Finset A} {c : A → ℝ}
    {F : A → PrimePadicIso → ℝ} {q : PrimePadicIso → ℕ}
    (hq : ∀ ι, Nat.Coprime ι.prime (q ι)) (e : PrimePadicIso → ℚ)
    (hF : ∀ a ∈ s, HeightLe (c a) fun ι ↦ (F a ι : ℂ)⁻¹) :
    HeightLe (∑ a ∈ s, c a) fun ι : PrimePadicIso ↦
      ((((q ι : ℝ) ^ (e ι : ℝ) * ∏ a ∈ s, F a ι : ℝ) : ℂ))⁻¹ := by
  refine ((HeightLe.prod hF).rpow_mul le_rfl hq fun ι ↦ -e ι).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [Rat.cast_neg, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv, Finset.prod_apply,
    prod_inv_distrib, ← mul_inv, Complex.ofReal_mul, Complex.ofReal_prod]

end New.HeightLe

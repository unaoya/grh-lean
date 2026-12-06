module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Finite-place bounds for inverse Hecke norm ratios

A rational power of the modulus norm has norm one at a coprime place. The remaining
factors are evaluated at each Hecke point, and their logarithmic bounds add.

## Relation to the literature

Source: undetermined. The estimate uses multiplicativity of the finite-place norm.
-/

open Finset NumberFields

@[expose] public section


namespace ClassField.AutChar

/-- At a prime coprime to the modulus norm, inverse norm ratios contribute the sum of the
bounds at their evaluation points. The modulus norm to the half-integral power contributes
norm one. -/
lemma norm_padic_inv_mul_lValueNormRatioProd_le
    {E I : Type*} [Field E] [CMType E]
    (ι : ProductFormula.PrimePadicIso) (s : Finset I)
    (ϑ : AutChar E) (ν : I → AutChar E) (M : Set (FinPlace E)) (Q : Finset (FinPlace E))
    (n z : I → ℕ) (e : ℤ) (a : I → ℕ → ℝ)
    (hQ : (ι.prime : ℕ).Coprime (∏ w ∈ Q, w.q))
    (ha : ∀ i ∈ s, ∀ k ∈ Finset.Icc 1 (z i),
      ‖ι.iso (((ν i).lValueNormRatio (ϑ ^ n i) M (Q : Set (FinPlace E)) k : ℂ)⁻¹)‖ ≤
        Real.exp (a i k)) :
    ‖ι.iso (((((∏ w ∈ Q, w.q : ℕ) : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ s, (ν i).lValueNormRatioProd (ϑ ^ n i) M (Q : Set (FinPlace E)) (z i) : ℝ) : ℂ)⁻¹)‖ ≤
      Real.exp (∑ i ∈ s, ∑ k ∈ Finset.Icc 1 (z i), a i k) := by
  have h_unit : ‖ι.iso ((((∏ w ∈ Q, w.q : ℕ) : ℝ) ^ (e / 2 : ℝ) : ℝ) : ℂ)‖ = 1 := by
    simpa using ι.norm_map_ofReal_nat_rpow_eq_one hQ ((e : ℚ) / 2)
  rw [Complex.ofReal_mul, mul_inv, map_mul, norm_mul, map_inv₀, norm_inv,
    h_unit, inv_one, one_mul, Complex.ofReal_prod, ← prod_inv_distrib, map_prod, norm_prod, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
  rw [lValueNormRatioProd, Complex.ofReal_prod, ← prod_inv_distrib, map_prod, norm_prod, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (ha i hi)

end ClassField.AutChar

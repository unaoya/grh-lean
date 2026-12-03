module

public import Foundations.LinearAlgebra.Base

/-!
# Roots counted with multiplicity

A polynomial divisible at distinct residue classes has degree at least the sum of their multiplicities.
-/

open MatrixAlgebra

@[expose] public section

namespace FormalSeries

open Polynomial IsLocalRing Function in
/-- Stepanov's count. Let `W` be a local ring with `q` residue classes and `ι : W → R` a ring map.
If a non-zero polynomial `Φ` over `R` is divisible by `(X - ι x) ^ E` for every `x` in `W` (that
is, `X ^ E` divides `Φ(X + ι x)`), then `E * q ≤ deg Φ`. -/
lemma stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
  -- Lift the residue classes to points `a x` of `R` with unit differences. The coprime polynomials
  -- `(X - a x) ^ E` all divide `Φ`, hence so does their product, monic of degree `E q`.
  cases fintypeOrInfinite (ResidueField W) with
  | inr _ => simp [Nat.card_eq_zero_of_infinite (α := ResidueField W)]
  | inl _ =>
  have : Nontrivial R := Nontrivial.of_polynomial_ne hΦ
  let a (x : ResidueField W) : R := ι (surjInv residue_surjective x)
  have h_unit (x y : ResidueField W) (hxy : x ≠ y) : IsUnit (a x - a y) := by
    rw [← map_sub]
    exact .map ι (by simpa [sub_eq_zero, ← residue_ne_zero_iff_isUnit, surjInv_eq] using hxy)
  have h_dvd : ∏ x : ResidueField W, (X - C (a x)) ^ E ∣ Φ := Fintype.prod_dvd_of_coprime
    (fun x y hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (h_unit x y hxy)).pow)
    fun x ↦ X_sub_C_pow_dvd_iff.2 (h_zero _)
  have h_monic : (∏ x : ResidueField W, (X - C (a x))).Monic := monic_prod_X_sub_C a _
  by_contra! h_lt
  exact (h_monic.pow E).not_dvd_of_natDegree_lt hΦ (by simpa [h_monic.natDegree_pow] using h_lt)
    (by rwa [← Finset.prod_pow])

end FormalSeries

end

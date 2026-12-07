module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import KeyTheorems.PoincareMap.AmplitudeBlocks.ScaledPoincare
public import KeyTheorems.PoincareMap.BesselPoincare.GoodTypes
public import KeyTheorems.PoincareMap.NearIsometry

/-!
# Near isometry onto the good target forms

The amplitude blocks and good idempotents give the mean-square estimate
for the normalized Poincaré map.

## Relation to the literature

Source: undetermined.
-/

open FiniteGL MatrixAlgebra NumberFields PoincareMap Weil

@[expose] public section

namespace PoincareMap.BesselSeriesData

open InnerProductSpace EuclideanSpace Fintype

/-- If the bad tuples at each level prime have sufficiently small identity coefficient,
the projector onto the good tuples preserves the near-isometry estimate. -/
theorem HasAmplitudeBlocks.isNearIsometry_goodIdempotents_comp
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
    {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ S.ResidueGL V} {A : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hA : S.HasAmplitudeBlocks ρ A)
    (hρ : ρ.IsUnitary)
    (q₂ : ℕ) [NeZero q₂] (L : ℝ)
    (h_rank : 1 < card 𝔰.BesselIndex)
    (h_prime : ∀ i, card 𝔰.BesselIndex < S.levelPrime i)
    (h_ratio : ∀ i, (1 + q₂ + 2 * card 𝔰.BesselIndex : ℝ) / S.levelPrime i ≤ 1)
    (h_decay : ∀ i, 2 * card 𝔰.BesselIndex *
      (2 * (card 𝔰.BesselIndex * Real.log (S.levelPrime i)) + 1) * L ≤ (Core.numInfPlaces E : ℝ))
    (h_small : ∀ i, Core.numInfPlaces E *
      ((1 + q₂ + 2 * card 𝔰.BesselIndex : ℝ) / S.levelPrime i) + Real.exp (-L) ≤
        (S.b ^ 8)⁻¹ / 2) :
    IsNearIsometry (ρ.asAlgebraHom (piTensorElem (S.goodIdempotentAbove q₂)) ∘ₗ A)
      (nearIsometryError S.b) := by
  classical
  apply hA.isNearIsometry_piTensorElem_comp hρ (S.isCentralProj_goodIdempotentAbove q₂)
  intro i
  exact (re_coeff_one_sub_sum_tupleIdem_le (q := S.levelPrime i) _ L
    (S.card_resField_eq_levelPrime i) rfl (S.card_chosenPlaces i)
    h_rank (h_prime i) (h_ratio i) le_rfl (h_decay i)).trans (h_small i)

end PoincareMap.BesselSeriesData

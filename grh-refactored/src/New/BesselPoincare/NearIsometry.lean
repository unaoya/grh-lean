module

public import New.BesselPoincare.AmplitudeBlocks
public import New.BesselPoincare.GoodTypes
public import KeyTheorems.PoincareMap.NearIsometry

/-!
# Near isometry onto the good target forms

The amplitude blocks and good idempotents give the mean-square estimate
for the normalized Poincaré map.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap FiniteGL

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
    (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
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

/-! ## Standard data -/

namespace New.Data

open Module Submodule Filling BesselSeriesData Fintype

variable {P : Parameters} (D : Data P)

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.filling_fits.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - (b⁻⁶ + 4 b⁻⁴) D_X` for every subspace `U` of the
source. Here `‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.filling_fits.scaledPoincare)
      (nearIsometryError D.b) := by
  have h_projector :
      (D.filling.levelRepresentation (D.principalRep (D.spaceY 0))).asAlgebraHom
          (piTensorElem (D.filling.goodIdempotentAbove (P.q₂ D.towerExp))) =
        (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ :=
    D.filling.levelRepresentation_goodIdempotentAbove_eq (P.q₂ D.towerExp) (D.principalRep (D.spaceY 0))
  rw [← h_projector]
  let ρ : Representation ℂ D.filling.ResidueGL (D.PrincipalForm (D.spaceY 0)) :=
    D.filling.levelRepresentation (D.principalRep (D.spaceY 0))
  have h_blocks : D.filling.HasAmplitudeBlocks ρ D.filling_fits.scaledPoincare :=
    D.filling_fits.hasAmplitudeBlocks_scaledPoincare
  have h_level (i : Fin 2) : D.filling.levelPrime i = D.levelPrime i := rfl
  have h_rank : card D.shape.BesselIndex = card D.RowIndex := rfl
  have h_b : D.filling.b = D.b := rfl
  refine h_blocks.isNearIsometry_goodIdempotents_comp (V := D.PrincipalForm (D.spaceY 0))
    (fun s x y ↦ Space.inner_formRep ..) (P.q₂ D.towerExp) (9 * D.logB)
    (by rw [h_rank]; exact D.nat_lt_of_hasLogBound) ?_ ?_ ?_ ?_
  · intro i
    rw [h_rank, h_level]
    exact D.nat_lt_of_hasLogBound
  · intro i
    rw [h_rank, h_level]
    exact D.le_of_hasLogBound
  · intro i
    rw [h_rank, h_level]
    exact D.le_of_hasLogBound
  · intro i
    rw [h_rank, h_level, h_b]
    exact D.le_of_hasLogBound

end New.Data

module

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
  rw [← D.levelRepresentation_goodIdempotentAbove_eq]
  have h_bad (i : Fin 2) :
      ((1 - D.filling.goodIdempotentAbove (P.q₂ D.towerExp) i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
    classical
    -- The share of the bad types is at most `f ε + b⁻⁹`, with `ε = (1 + q₂ + 2 r) / p_i`.
    have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
        Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := D.le_of_hasLogBound
    have h_one_lt_card : 1 < card D.RowIndex := D.nat_lt_of_hasLogBound
    have h_card_lt_prime : card D.RowIndex < D.levelPrime i := D.nat_lt_of_hasLogBound
    have h_ratio_le_one : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
      D.le_of_hasLogBound
    have h_le_f : 2 * card D.RowIndex *
        (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
      D.le_of_hasLogBound
    exact (re_coeff_one_sub_sum_tupleIdem_le (q := D.levelPrime i) _ (9 * D.logB)
      (card_resField_eq_levelPrime _ i) rfl
      (card_chosenPlaces _ i) h_one_lt_card h_card_lt_prime h_ratio_le_one le_rfl h_le_f).trans
      h_small
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    (fun s x y ↦ Space.inner_formRep ..)
    (D.filling.isCentralProj_goodIdempotentAbove (P.q₂ D.towerExp)) h_bad

end New.Data

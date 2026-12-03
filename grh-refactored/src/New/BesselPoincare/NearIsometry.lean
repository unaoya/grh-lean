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

open PoincareMap

namespace New.Data

open Module Submodule Filling BesselSeriesData Fintype

variable {P : Parameters} (D : Data P)

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - (b⁻⁶ + 4 b⁻⁴) D_X` for every subspace `U` of the
source. Here `‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (nearIsometryError D.b) := by
  rw [← D.levelRepresentation_goodIdempotentAbove_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    D.isCentralProj_goodIdempotentAbove D.re_coeff_one_sub_goodIdempotentAbove_le

end New.Data

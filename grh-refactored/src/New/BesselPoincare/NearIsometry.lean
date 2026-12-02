module

public import New.BesselPoincare.GoodTypes
public import New.PoincareMap.NearIsometry

/-!
# Near isometry onto the good target forms

The amplitude blocks and good idempotents give the mean-square estimate
for the normalized Poincaré map and imply that the target has positive dimension.
-/

@[expose] public section

namespace New.Data

open Module Submodule Filling Fintype

variable {P : Parameters} (D : Data P)

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here
`‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (5 * (D.b ^ 4)⁻¹) := by
  obtain ⟨h_central, h_proj_eq, h_bad⟩ := D.bad_types_rare
  rw [← h_proj_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    h_central h_bad

/-- The target is not zero, as the almost isometry `e₀ P` from the source has a range of positive
dimension. -/
lemma finrank_targetForm_ne_zero : finrank ℂ D.TargetForm ≠ 0 :=
  (D.isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos D.lt_of_hasLogBound).ne'

/-- The good target forms have positive dimension. -/
lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForm_ne_zero.pos

end New.Data

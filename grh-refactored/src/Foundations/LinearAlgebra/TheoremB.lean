module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import Foundations.LinearAlgebra.FewTranslates

/-!
# Theorem B on unitary translates

A mean-square near isometry and a Hilbert–Schmidt second-moment bound
give a small collection of translates whose images of a prescribed source
subspace span most of the target.

| Symbol | Meaning |
|---|---|
| `S` | Source of the map `B` |
| `T` | Unitary representation space, before projection |
| `pr₀.range` | Target of the projected translates |
| `ε` | Common error bound for the two estimates |
| `t` | Finite set of group elements chosen in the conclusion |
-/

open MatrixAlgebra

@[expose] public section

open Module Finset
open scoped InnerProductSpace

namespace MatrixAlgebra

/-- Given a central orthogonal projection onto a nonzero target, a near isometry after projection
and a second-moment bound with the same error `ε`, few projected translates span all but a fraction
`16 ε` of the target. Restricting the source to `U` loses at most its codimension per translate. -/
theorem exists_few_translates_finrank_map_ge
    {S T Γ : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [Nontrivial S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ]
    {ρ : Representation ℂ Γ T} {pr₀ : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T}
    (hρ : ρ.IsUnitary)
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    (hT₀ : 0 < finrank ℂ pr₀.range) (U : Submodule ℂ S)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 16)
    (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ pr₀.range *
        ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    ∃ t : Finset Γ,
      #t * finrank ℂ S ≤
        5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank ℂ pr₀.range ∧
      (1 - 16 * ε) * finrank ℂ pr₀.range -
          #t * (finrank ℂ S - finrank ℂ U : ℝ) ≤
        finrank ℂ ↥(⨆ s ∈ t, U.map (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)) := by
  let translates (s : Γ) := pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B
  have h_spread : HasSmallPreimageFinrank translates (3 / 2 * ε) :=
    hasSmallPreimageFinrank_of_second_moment hρ hpr₀ h_comm hε.le h_isom h_moment
  obtain ⟨t, h_count, h_rank⟩ := h_spread.exists_few_le_finrank_iSup_range hT₀ hε hε_lt
  exact ⟨t, h_count, sub_le_iff_le_add.mpr (h_rank.trans (finrank_biSup_range_le translates t U))⟩

end MatrixAlgebra

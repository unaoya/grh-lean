module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import KeyTheorems.PoincareMap.NearIsometry
public import KeyTheorems.PoincareMap.SecondMoment
public import KeyTheorems.PoincareMap.SiegelWeil.Mass

/-!
# The second moment of translated Poincaré maps

The target dimension bound cancels the formal degree and mass. An isomorphism
of finite groups transports the Hilbert–Schmidt sum to the residue group.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields PoincareMap UnitaryGroups Weil

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Finset Fintype

/-- The target dimension bound cancels the formal degree and unitary mass
in the second moment of the scaled Poincaré map. -/
theorem rank_mul_secondMoment_le_of_card_mul_degree_mass
    {E : Type} [Field E] [CMType E] {shape : Shape} (S : BesselSeriesData E shape)
    {Γ T : Type} [Group Γ] [Fintype Γ]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (ρ : Representation ℂ Γ T)
    (L : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] T) {rank : ℕ}
    (h_rank : (rank : ℝ) ≤ card Γ * S.besselDegree * mass E shape.r)
    (h_moment : ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      secondMomentFactor S.b * S.mainSecondMoment)
    {ε : ℝ} (hε : secondMomentFactor S.b - 1 ≤ ε) :
    rank * ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      card Γ * ((1 + ε) * Module.finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) ^ 2) := by
  rw [finrank_source_eq_sourceDim]
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_mass : 0 < mass E shape.r := mass_pos E shape.r
  calc _ ≤ (card Γ * S.besselDegree * mass E shape.r) *
        (secondMomentFactor S.b * S.mainSecondMoment) :=
      mul_le_mul h_rank h_moment (by positivity) (by positivity)
    _ = card Γ * (secondMomentFactor S.b * S.sourceDim ^ 2) := by
      rw [mainSecondMoment]
      field
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hε]) (by positivity)) (Nat.cast_nonneg _)

/-- Reindexing the chosen-place residue group along an isomorphism preserves the
Hilbert–Schmidt second moment. The amplitude-block estimate applies to the
pullback of the representation. -/
theorem sum_hilbertSchmidtNorm_sq_le_of_residueGroupEquiv
    {E : Type} [Field E] [CMType E] [WeilData E] {shape : Shape}
    (S : BesselSeriesData E shape) [S.HasLevelAndSizeBounds]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {Γ : Type} [Group Γ] [fintypeResidue : Fintype Γ] (e : S.ResidueGL ≃* Γ)
    (ρ : Representation ℂ Γ V)
    (L : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V)
    (h_blocks : S.HasAmplitudeBlocks (.comp ρ e.toMonoidHom) L)
    (h_bounds : S.HasBesselLocalBounds)
    (hρ : ρ.IsUnitary) :
    ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      secondMomentFactor S.b * S.mainSecondMoment := by
  refine le_of_eq_of_le (Eq.symm ?_)
    (h_blocks.sum_hilbertSchmidtNorm_sq_le h_bounds (hρ.comp e.toMonoidHom))
  exact Finset.sum_equiv e.toEquiv (by simp) (fun _ _ ↦ rfl)

end PoincareMap.BesselSeriesData

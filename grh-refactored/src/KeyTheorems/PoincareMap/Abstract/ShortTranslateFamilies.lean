module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import Foundations.LinearAlgebra.General.Groups.CharacterTheory
public import Foundations.LinearAlgebra.TheoremB
public import KeyTheorems.PoincareMap.Abstract.CentralProjections

/-!
# Independent families from short translates

A spanning family supplies independent vectors in the images of projected translates.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace MatrixAlgebra

open Finset Module Submodule

/-- The map `L` followed by the translate `ρ s` and projection into the range of
`ρ.asAlgebraHom idempotent`. -/
noncomputable def translatedProjectedMap
    {S T Γ : Type*} [AddCommMonoid S] [Module ℂ S] [AddCommMonoid T] [Module ℂ T] [Monoid Γ]
    (ρ : Representation ℂ Γ T) (idempotent : MonoidAlgebra ℂ Γ) (L : S →ₗ[ℂ] T)
    (s : Γ) : S →ₗ[ℂ] (ρ.asAlgebraHom idempotent).range :=
  (ρ.asAlgebraHom idempotent).rangeRestrict ∘ₗ ρ s ∘ₗ L

/-- From a spanning set of source forms, the images under few projected translates
contain an independent family. The missing dimension is at most the near-isometry
loss plus the source codimension for each translate. -/
theorem exists_independent_short_translates
    {S S' T Γ : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S]
    [AddCommGroup S'] [Module ℂ S']
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ]
    {ρ : Representation ℂ Γ T} {idempotent : MonoidAlgebra ℂ Γ} {L : S →ₗ[ℂ] T}
    (e : S' ≃ₗ[ℂ] S) {U : Submodule ℂ S'}
    {projected : Γ → U →ₗ[ℂ] (ρ.asAlgebraHom idempotent).range} {short : Set U}
    (hspan : span ℂ short = ⊤)
    (himage : ∀ s, (U.map e.toLinearMap).map (translatedProjectedMap ρ idempotent L s) =
      (projected s).range)
    (hρ : ρ.IsUnitary)
    (hcentral : IsCentralProj idempotent)
    (htarget : 0 < finrank ℂ (ρ.asAlgebraHom idempotent).range)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 16)
    (hisom : IsNearIsometry (ρ.asAlgebraHom idempotent ∘ₗ L) ε)
    (hmoment : finrank ℂ (ρ.asAlgebraHom idempotent).range * ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    ∃ (t : Finset Γ) (n : ℕ) (y : Fin n → (ρ.asAlgebraHom idempotent).range),
      #t * finrank ℂ S' ≤ 5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank ℂ (ρ.asAlgebraHom idempotent).range ∧
      LinearIndependent ℂ y ∧
      (finrank ℂ (ρ.asAlgebraHom idempotent).range : ℝ) -
          (16 * ε * finrank ℂ (ρ.asAlgebraHom idempotent).range + #t * (finrank ℂ S' - finrank ℂ U : ℝ)) ≤ n ∧
      ∀ i, ∃ s ∈ t, y i ∈ projected s '' short := by
  let pr := ρ.asAlgebraHom idempotent
  have hcomm (s : Γ) : Commute pr (ρ s) := by
    simpa using ((hcentral.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  obtain ⟨t, ht, hrank⟩ :=
    exists_few_translates_finrank_map_ge hρ (hcentral.isSymmetricProjection hρ)
      hcomm htarget (U.map e.toLinearMap) hε hε_lt hisom hmoment
  let images : Set pr.range := ⋃ s ∈ t, projected s '' short
  have h_span : span ℂ images = ⨆ s ∈ t, (projected s).range := by
    simp only [images, span_iUnion₂, span_image, hspan, Submodule.map_top]
  have h_image :
      (⨆ s ∈ t, (U.map e.toLinearMap).map (pr.rangeRestrict ∘ₗ ρ s ∘ₗ L)) = span ℂ images := by
    rw [h_span]
    exact iSup_congr fun s ↦ iSup_congr fun _ ↦ by
      simpa only [translatedProjectedMap] using himage s
  rw [h_image, e.finrank_map_eq, ← e.finrank_eq] at hrank
  obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
  refine ⟨t, _, y, ?_, h_indep, ?_, fun i ↦ ?_⟩
  · simpa only [e.finrank_eq] using ht
  · linarith only [hrank]
  · simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i

end MatrixAlgebra

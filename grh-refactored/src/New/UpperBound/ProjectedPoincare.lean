module

public import New.ThetaLift.Chain.RowChainLift
public import New.PoincareMap.NearIsometry.SecondMomentNearIsometry
public import New.PoincareMap.PoincareSeries.SeriesPeriod
public import New.UpperBound.Seesaw.SeesawIdentity

/-!
# The projected Poincaré map

The seesaw constant scales the Poincaré map before projecting its translates to the good part.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

variable (scale : ℂˣ)

/-- The inclusion of the ramified source forms, multiplied by the inverse of `scale`. -/
def scaledInclusion : D.RamifiedSourceForm →ₗ[ℂ] D.SourceForm :=
  (scale⁻¹ : ℂˣ).val • D.RamifiedSourceForm.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = scale⁻¹ 𝒫 φ`, from the source to the target. Here
`𝒫` is the Poincaré map, `Ḡ` the finite group `D.chosenGL` and `e₀` the projection to the good
part. -/
def projectedPoincare (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  D.goodPoincare s ∘ₗ D.scaledInclusion scale

/-- Evaluate the projected Poincaré map by applying the scaled inclusion first. -/
lemma projectedPoincare_apply (s : D.chosenGL) (φ : D.RamifiedSourceForm) :
    D.projectedPoincare scale s φ = D.goodPoincare s (D.scaledInclusion scale φ) := rfl

/-- Scaling the source inclusion by the nonzero seesaw constant preserves the range. -/
lemma range_projectedPoincare (s : D.chosenGL) :
    (D.projectedPoincare scale s).range = D.RamifiedSourceForm.map (D.goodPoincare s) := by
  simp [projectedPoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp]

/-- The seesaw identity for `z = scale⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion scale φ)`.
Each tame character `ϑ` has a chain datum `Ψ` defining the upper chain `B_ϑ = compositeLift ϑ Ψ`, with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. Here `ι_ϑ = D.lowerChain ϑ` is the lower chain of
lifts, from forms on `Y₀` to forms on `Y_m`, for the tame character `ϑ`. -/
lemma exists_lowerChain_poincare_eq
    (h_scale : IsSeesawScale D.besselForm D.besselPoint scale) (ϑ : D.TameChar) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.RamifiedSourceForm,
      D.lowerChain ϑ (D.poincare (D.scaledInclusion scale φ)) =
        compositeLift ϑ Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      ∀ φ : D.RamifiedSourceForm, D.lowerChain ϑ (D.poincare φ) =
        (scale : ℂ) • compositeLift ϑ Ψ φ := h_scale ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

end New.Data

end

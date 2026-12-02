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

/-- A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with
the linear form `D.besselForm` and the archimedean point `D.besselPoint`. -/
def seesawConst : ℂˣ := (D.seesaw_identity D.besselForm D.besselPoint).choose

/-- The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw
identity. -/
def scaledInclusion : D.RamifiedSourceForm →ₗ[ℂ] D.SourceForm :=
  (D.seesawConst⁻¹ : ℂˣ).val • D.RamifiedSourceForm.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. Here
`𝒫` is the Poincaré map, `Ḡ` the finite group `D.chosenGL` and `e₀` the projection to the good
part. The map `normalizedPoincare` multiplied this map by the rational factor
`c_B = ∏ p ^ (-g_p)` to enforce integrality at finite places. -/
abbrev projectedPoincare (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  D.goodPoincare s ∘ₗ D.scaledInclusion

/-- Scaling the source inclusion by the nonzero seesaw constant preserves the range. -/
lemma range_projectedPoincare (s : D.chosenGL) :
    (D.projectedPoincare s).range = D.RamifiedSourceForm.map (D.goodPoincare s) := by
  simp [projectedPoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp]

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion φ)`. Each tame character `ϑ` has
a chain datum `Ψ` (the data of the upper chain of lifts `B_ϑ = compositeLift ϑ Ψ`) with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. Here `ι_ϑ = D.lowerChain ϑ` is the lower chain of
lifts, from forms on `Y₀` to forms on `Y_m`, for the tame character `ϑ`. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.TameChar) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.RamifiedSourceForm,
      D.lowerChain ϑ (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.RamifiedSourceForm,
      D.lowerChain ϑ (D.poincare φ) =
        (D.seesawConst : ℂ) • compositeLift ϑ Ψ φ :=
    (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

end New.Data

end

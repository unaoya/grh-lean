module

public import New.ThetaLift.LowerRow.RowChainLift
public import New.AutomorphicForm.PoincareMap
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.UpperBound.Seesaw.SeesawIdentity

/-!
# The projected Poincaré map

The seesaw constant scales the Poincaré map before projecting its translates to the good part.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

variable (scale : ℂˣ) in
/-- The inclusion of the ramified source forms, multiplied by the inverse of `scale`. -/
def scaledInclusion : D.RamifiedSourceForm →ₗ[ℂ] D.SourceForm :=
  (scale⁻¹ : ℂˣ).val • D.RamifiedSourceForm.subtype

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source
form divided by `scale`. Then project its translate by `s` onto the good forms and multiply by
the order of the chosen residue group. The former name `projectedPoincare` used the point and
coefficient supplied by the Bessel system. -/
def projectedPoincareAt (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) ∘ₗ D.scaledInclusion scale

/-- Evaluate the projected map at a ramified source form using the scaled inclusion. -/
lemma projectedPoincareAt_apply (s : D.chosenGL) (φ : D.RamifiedSourceForm) :
    D.projectedPoincareAt g₀ t₀ scale s φ =
      D.goodProjTranslate s (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) := rfl

/-- The nonzero seesaw scale preserves the image of the ramified source subspace. -/
lemma range_projectedPoincareAt (s : D.chosenGL) :
    (D.projectedPoincareAt g₀ t₀ scale s).range =
      D.RamifiedSourceForm.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) := by
  simp [projectedPoincareAt, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp]

variable {g₀ t₀}

/-- With seesaw scale `scale` for `poincareAt g₀ t₀`, every tame character has a chain datum
whose composite lift equals the lower chain of the normalized Poincaré image on ramified source
forms. -/
lemma exists_lowerChain_poincare_eq
    (h_scale : IsSeesawScale t₀ g₀ scale) (ϑ : D.TameChar) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ D.seesawChainCoeffBound ∧ ∀ φ : D.RamifiedSourceForm,
      D.lowerChain ϑ (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) =
        compositeLift ϑ Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ := h_scale ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

end New.Data

end

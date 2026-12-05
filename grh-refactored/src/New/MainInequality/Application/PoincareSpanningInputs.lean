module

public import New.BesselPoincare.NearIsometry
public import KeyTheorems.PoincareMap.SecondMoment
public import New.UpperBound.ProjectedPoincare
public import New.AutomorphicForm.SourceForms.RamificationProjection
public import New.YoungDiagram.Indices.RowIndices
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.YoungDiagram.Weights.Weights

/-!
# Poincaré map inputs for the spanning argument

The near-isometry and second-moment contributions give a common error. A range
identity relates the two nonzero normalizations of the translated projection on ramified forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
open scoped InnerProductSpace

variable {P : Parameters} (D : Data P)

/-- The error used to span the good target is the larger of the near-isometry error and the
excess of the second-moment factor over one. -/
def poincareSpanningError : ℝ :=
  max (BesselSeriesData.nearIsometryError D.b) (BesselSeriesData.secondMomentFactor D.b - 1)

/-- The near-isometry contribution makes the spreading error positive. -/
lemma poincareSpanningError_pos : 0 < D.poincareSpanningError := by
  have h : 0 < BesselSeriesData.nearIsometryError D.b := by
    unfold BesselSeriesData.nearIsometryError
    positivity
  exact h.trans_le (le_max_left ..)

/-- The filling bound `1000 ≤ D.b` puts both the near-isometry error and the
second-moment excess below `1 / 16`, as required for the spanning bound. -/
lemma poincareSpanningError_lt_one_div_sixteen : D.poincareSpanningError < 1 / 16 := by
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  have h_small_four : (D.b ^ 4)⁻¹ ≤ 1 / 1000 := by
    grw [← hb]
    norm_num
  have h_small_six : (D.b ^ 6)⁻¹ ≤ 1 / 1000 := by
    grw [← hb]
    norm_num
  have h_factor : BesselSeriesData.secondMomentFactor D.b < 1 + 1 / 16 := by
    unfold BesselSeriesData.secondMomentFactor
    refine (div_lt_iff₀ (by linarith)).2 ?_
    rw [div_eq_mul_inv (4 : ℝ)]
    linarith
  refine max_lt_iff.2 ⟨?_, sub_lt_iff_lt_add.2 ?_⟩
  · unfold BesselSeriesData.nearIsometryError
    linarith
  · simpa only [add_comm] using h_factor

/-- The source coordinate map and the two nonzero normalizations preserve the image of the
ramified source under each translated projection. -/
lemma map_scaledPoincare_eq_range_projectedPoincareAt (scale : ℂˣ) (s : D.chosenGL) :
    let period := D.filling_fits.besselPeriodInputs (fun v ↦ (D.besselSystemWithAverage v).2)
    (D.RamifiedSourceForm.map (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap).map
        (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
          D.principalRep (D.spaceY 0) s ∘ₗ D.filling_fits.scaledPoincare) =
      (D.projectedPoincareAt period.1 period.2 scale s).range := by
  intro period
  rw [D.range_projectedPoincareAt]
  have h_scale : (D.filling.poincareScale : ℂ) ≠ 0 := mod_cast D.filling.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  let coords : D.SourceForm →ₗ[ℂ] _ := (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap
  let translatedPoincare := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
    D.principalRep (D.spaceY 0) s ∘ₗ D.filling_fits.scaledPoincare
  have h_coords : translatedPoincare ∘ₗ coords =
        (D.filling.poincareScale : ℂ) •
          (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
            D.principalRep (D.spaceY 0) s ∘ₗ D.poincare) := by
    rw [D.poincare_eq_poincareMap_comp]
    let translate : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] _ :=
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s
    let series : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.poincareMap
    let a : ℂ := D.filling.poincareScale
    change (translate ∘ₗ (a • series)) ∘ₗ coords =
      a • (translate ∘ₗ series ∘ₗ coords)
    exact congrArg (fun L ↦ L ∘ₗ coords)
      (LinearMap.comp_smul translate a series)
  change (D.RamifiedSourceForm.map coords).map translatedPoincare = _
  rw [← Submodule.map_comp, h_coords, Submodule.map_smul _ _ _ h_scale]
  have h_period : D.poincare = D.poincareAt period.1 period.2 := rfl
  simp only [h_period, goodProjTranslate, LinearMap.smul_comp, Submodule.map_smul _ _ _ h_card,
    LinearMap.comp_assoc]

end New.Data

end

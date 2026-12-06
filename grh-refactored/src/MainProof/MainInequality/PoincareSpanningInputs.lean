module

public import KeyTheorems.PoincareMap.BesselPoincare.NearIsometry
public import KeyTheorems.PoincareMap.BesselPoincare.Map
public import MainProof.Data.BesselFillingBounds
public import KeyTheorems.PoincareMap.SecondMoment
public import KeyTheorems.PoincareMap.SpanningError
public import Foundations.LinearAlgebra.TheoremB
public import MainProof.Data.UpperBoundProjectedPoincare
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.RamificationProjection
public import MainProof.Data.RowIndices
public import MainProof.Data.SourceLevel
public import MainProof.Data.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import Representations.SchurModule.YoungDiagram.Weights.Weights

/-!
# Poincaré map inputs for the spanning argument

The near-isometry and second-moment contributions give a common error. A range
identity relates the two nonzero normalizations of the translated projection on ramified forms.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open PoincareMap

noncomputable section

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
open scoped InnerProductSpace

variable {P : Parameters} (D : AdmissibleData P)

/-- The Poincaré map at the point and functional determined by the local averages: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
abbrev poincare : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  D.filling_fits.rieszMapOfBesselAverages
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (fun v ↦ (D.besselSystemWithAverage v).2)

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients given by the Bessel coordinates at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap := by
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  exact D.filling_fits.rieszMap_besselPeriodOn_eq_poincareMap_comp
    (h_dim := inferInstanceAs (FiniteDimensional ℂ (D.PrincipalForm (D.spaceY 0))))
    (D.latticeScale 0) (fun v ↦ (D.besselSystemWithAverage v).2) hj_genericConst

/-- The error used to span the good target is the larger of the near-isometry error and the
excess of the second-moment factor over one. -/
def poincareSpanningError : ℝ :=
  BesselSeriesData.spanningError D.b

/-- The near-isometry contribution makes the spreading error positive. -/
lemma poincareSpanningError_pos : 0 < D.poincareSpanningError := by
  have h : 0 < BesselSeriesData.nearIsometryError D.b := by
    unfold BesselSeriesData.nearIsometryError
    positivity
  exact h.trans_le (le_max_left ..)

/-- The filling bound gives `D.poincareSpanningError < 1 / 16`. -/
lemma poincareSpanningError_lt_one_div_sixteen : D.poincareSpanningError < 1 / 16 := by
  have hb : 1000 ≤ D.b := D.filling.thousand_le_b
  calc
    _ ≤ 6 / D.b ^ 4 := BesselSeriesData.spanningError_le D.b hb
    _ ≤ 6 / (1000 : ℝ) ^ 4 := by gcongr
    _ < _ := by norm_num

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
  let coords : D.SourceForm →ₗ[ℂ] _ :=
    (D.filling_fits.translatedSourceFormCoords (D.latticeScale 0)).toLinearMap
  let translate : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] _ :=
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s
  let series : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.poincareMap
  let a : ℂ := D.filling.poincareScale
  have h_scaled : D.filling_fits.scaledPoincare = a • series := rfl
  have h_translated :
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.filling_fits.scaledPoincare =
        a • (translate ∘ₗ series) := by
    rw [h_scaled]
    exact LinearMap.comp_smul translate a series
  have h_coords : (translate ∘ₗ series) ∘ₗ coords = translate ∘ₗ D.poincare := by
    rw [D.poincare_eq_poincareMap_comp]
    rfl
  calc
    _ = (D.RamifiedSourceForm.map coords).map (a • (translate ∘ₗ series)) :=
      congrArg (fun L ↦ (D.RamifiedSourceForm.map coords).map L) h_translated
    _ = _ := by
      rw [← Submodule.map_comp, LinearMap.smul_comp, h_coords, Submodule.map_smul _ _ _ h_scale]
      have h_period : D.poincare = D.poincareAt period.1 period.2 := rfl
      simp only [h_period, goodProjTranslate, translate, LinearMap.smul_comp,
        Submodule.map_smul _ _ _ h_card,
        LinearMap.comp_assoc]

end AdmissibleData

end

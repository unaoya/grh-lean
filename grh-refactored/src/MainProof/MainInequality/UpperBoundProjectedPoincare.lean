module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincare
public import MainProof.Data.PoincareMap
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces

/-! # UpperBoundProjectedPoincare -/

section UpperBoundProjectedPoincare

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : AdmissibleData P)

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- The nonzero seesaw scale preserves the image of the ramified source subspace. -/
lemma range_projectedPoincareAt (s : D.chosenGL) :
    (D.projectedPoincareAt g₀ t₀ scale s).range =
      D.RamifiedSourceForm.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) := by
  simp [projectedPoincareAt, AutomorphicForm.projectedPoincareMapAt,
    LinearMap.range_comp, LinearMap.range_smul]

end AdmissibleData

end
end

end UpperBoundProjectedPoincare

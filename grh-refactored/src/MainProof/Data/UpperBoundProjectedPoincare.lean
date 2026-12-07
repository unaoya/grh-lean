module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincare
public import MainProof.Data.RowChainLift
public import MainProof.Data.PoincareMap
public import MainProof.Data.GoodProjection
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.RamificationProjection
public import MainProof.Data.Defs
public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.WeightParameters

/-!
# The projected Poincaré map

The seesaw constant scales the Poincaré map before projecting its translates to the good part.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : AdmissibleData P)

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source
form divided by `scale`. Then project its translate by `s` onto the good forms and multiply by
the order of the chosen residue group. -/
def projectedPoincareAt (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm :=
  projectedPoincareMapAt (D.poincareAt g₀ t₀) (D.goodProjTranslate s) D.RamifiedSourceForm scale

/-- The nonzero seesaw scale preserves the image of the ramified source subspace. -/
lemma range_projectedPoincareAt (s : D.chosenGL) :
    (D.projectedPoincareAt g₀ t₀ scale s).range =
      D.RamifiedSourceForm.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) := by
  simp [projectedPoincareAt, AutomorphicForm.projectedPoincareMapAt,
    LinearMap.range_comp, LinearMap.range_smul]

end AdmissibleData

end

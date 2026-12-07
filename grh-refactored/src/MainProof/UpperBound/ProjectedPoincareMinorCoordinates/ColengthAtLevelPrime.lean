module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeStandardBounds
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ProjectedPoincareLocalInputs
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength
public import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime.ExponentBound
import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.ColengthAtLevelPrime.PullbackCoordinates
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import MainProof.Data.Defs
public import MainProof.Data.PrimeLosses
public import MainProof.Data.RamificationProjection
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-!
# Source colength at the level prime

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil HeckeColength ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

open AutomorphicForm.IsSplitLevel
open Matrix Equiv IsSplitLevel NumberField Gf

variable {P : Parameters} (D : AdmissibleData P)

/-- At the level prime outside `D.smallNonsplitPrimes`, the coordinates lie in
`D.upIntegralSourceLatticeAt ι h.2`. The colength norm relative to
`D.ramifiedIntegralLatticeAt ι` is at most the prime raised to
`D.levelPrimeLoss * Module.finrank ℂ D.SourceForm`. -/
theorem exists_ramifiedSourceCoordinates_at_levelPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (h : (ι.prime : ℕ) ∉ D.smallNonsplitPrimes ∧ (ι.prime : ℕ) = D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.upIntegralSourceLatticeAt ι h.2 ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^
        (D.levelPrimeLoss * Module.finrank ℂ D.SourceForm)) :=
  D.exists_levelPrimeUpPullbackCoordinates ι h.2

end AdmissibleData

end

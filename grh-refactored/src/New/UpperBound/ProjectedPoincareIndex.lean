module

public import New.UpperBound.ProjectedPoincare
public import New.AutomorphicForm.SourceForms.Integrality
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts
import AutomorphicTheory.AutomorphicForm.General.IntegralTranslateSums

/-!
# Local integrality of projected Poincaré lifts

At `ι ∣ p`, division by `p ^ gainExponent p` makes the projected lift integral at an allowed
twist when the source vectors satisfy the composite-lift bounds. The ramified source lattice is
defined at each embedding.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P)

/-- Integrality at every place implies integrality at `ι`. -/
lemma integralRamified_subset_integralRamifiedAt (ι : PrimePadicIso) :
    letI := ι.place
    D.integralRamified ⊆ (D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) : Set D.RamifiedSourceForm) := by
  rw [integralRamified, Set.ofPred_forall]
  exact Set.iInter_subset _ ι

end New.Data

end

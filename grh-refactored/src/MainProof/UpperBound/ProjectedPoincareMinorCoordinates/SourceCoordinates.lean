module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule
public import MainProof.Data.RamificationProjection
public import MainProof.Data.IntegralSourceForms
public import MainProof.Data.LiftColumnCounts
public import NumberTheory.ProductFormula.CoordinateColength

/-!
# Source coordinates and lattices for the minor bounds

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower AutomorphicForm NumberFields PadicHodge SchurModule ThetaFunction ThetaLift ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

/-- The class representatives and Weyl basis indices of a source coordinate system. -/
abbrev ramifiedSourceCoordinateIndex :=
  StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.liftColumnCounts

/-- Integral source forms restricted to the ramified subspace at the given embedding. -/
abbrev ramifiedIntegralLatticeAt (ι : PrimePadicIso) :
    Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- The local source module restricted to the ramified subspace at the given embedding. -/
abbrev ramifiedLocalSourceModuleAt (ι : PrimePadicIso) :
    Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  (D.localSourceModule ι.prime).comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

end AdmissibleData

end

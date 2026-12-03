module

public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.ThetaLift.LowerRow.TargetLattice
public import NumberTheory.ProductFormula.ProductFormula

/-!
# Volume and injectivity for the target lattice

The volume estimate for the target lattice and injectivity of the lift on it.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- The volume of the twisted lattice of target forms at `ϑ` is
`chainDeterminant(ϑ) = det (Θ_ϑ* Θ_ϑ)`. -/
lemma volume_targetLattice (ϑ : D.MFoldTwist) : D.targetLattice.volume ϑ = D.chainDeterminant ϑ :=
  rfl

/-- For every `m`-fold twist `ϑ`, the map `D.targetLattice.lift ϑ` is injective on the target forms
`D.TargetForm`. -/
lemma injective_lift_targetLattice (ϑ : D.MFoldTwist) :
    Function.Injective (D.targetLattice.lift ϑ) :=
  D.injective_Θ ϑ

end New.Data

end

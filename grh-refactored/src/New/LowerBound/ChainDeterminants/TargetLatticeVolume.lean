module

public import New.LowerBound.ChainDeterminants.ChainGramForms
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

/-- For every `m`-fold twist `ϑ`, the map `D.targetLattice.lift ϑ` is injective on the target forms
`D.TargetForm`. -/
lemma injective_lift_targetLattice (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) :
    Function.Injective (D.targetLattice.lift ϑ) :=
  (D.lowerChainAtLevel_injective ϑ).comp D.TargetForm.injective_subtype

end New.Data

end

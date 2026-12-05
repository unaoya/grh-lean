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
    Function.Injective (D.targetLattice.lift ϑ) := by
  obtain ⟨d, h_triangle, -⟩ := D.exists_isTriangle false
  exact h_triangle.injective_of_inner_eq_mul_weightedChain_of_isometry
    (t := ϑ) (i := 0) (n := D.m) (by simp) D.TargetForm.subtypeₗᵢ (D.targetLattice.lift ϑ)
    (by simp [relIndex_ne_zero_of_isLevel, -Fintype.card_pi])
    (fun y ↦ D.inner_lowerChainAtLevel ϑ y.val y.val)

end New.Data

end

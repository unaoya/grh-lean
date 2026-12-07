module

public import MainProof.Data.CriticalPairs
import MainProof.Data.StandardGridTriangles
import MainProof.Data.HermitianSpaces
import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Defs
public import MainProof.Data.FirstTriangleLift
public import MainProof.Data.GridNodes
public import MainProof.Data.GridPathData
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.ThetaLifts

/-! # TargetLiftInjectivity -/

section TargetLiftInjectivity

open AutomorphicForm ClassField CyclotomicTower MatrixAlgebra UnitaryGroups
open AutomorphicForm.LevelPlaces.LevelForm

@[expose] public section

namespace AdmissibleData

variable {P : Parameters}

/-- The triangle Gram identity makes the target lift injective at each twist. -/
theorem injective_targetTwistedLattice_lift (D : AdmissibleData P)
    (ϑ : MFoldTwist D.E (D.M * D.N) D.m) :
    Function.Injective (D.targetTwistedLattice.lift ϑ) := by
  obtain ⟨_, h_triangle⟩ := D.exists_isTriangle_standard false
  let c : ℂ := stdLevelIndex (blockParabolicLevel (D.levelPlaces ϑ).placeAt
    (DiscreteSeries.blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)) * D.targetWeylDimension
  refine h_triangle.injective_of_inner_eq_mul_weightedChain_of_isometry
    (t := ϑ) (i := 0) (n := D.m) (c := c) (by simp)
    D.TargetForm.subtypeₗᵢ (D.targetTwistedLattice.lift ϑ) ?h_nonzero ?h_gram
  case h_gram =>
    intro y
    let u : D.TriangleForm false 0 0 →ₗ[ℂ] D.TriangleForm false 0 D.m :=
      MatrixAlgebra.Exchange.weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
    have h_weighted : _ = u :=
      ThetaLift.compUpTo_eq_weightedChain_of_levelIndex
        (D.levelPlaces ϑ) D.Y (D.triangleLift false ϑ) 0 D.m
    refine inner_eq_mul_inner_of_toAlgForm_eq (D.spaceY D.m) D.isHCParam_paramY
      (f := u y.val.val) (g := u y.val.val) ?_ ?_ <;> rw [← h_weighted] <;> rfl
  case h_nonzero =>
    simp [c, relIndex_ne_zero_of_isLevel, -Fintype.card_pi]

/-- The target lift is injective at the trivial twist. -/
theorem injective_targetTwistedLattice_lift_one (D : AdmissibleData P) :
    Function.Injective (D.targetTwistedLattice.lift 1) :=
  injective_targetTwistedLattice_lift D 1

end AdmissibleData

end

end TargetLiftInjectivity

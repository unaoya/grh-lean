module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.Forms
public import MainProof.Data.ColumnLiftData
public import MainProof.Data.LiftTowerGrading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BlockPeriods
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.ThetaLift.UpperRow.FinalRestriction
public import MainProof.Data.TerminalBranching
public import MainProof.Data.Defs
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.WeightParameters

/-!
## Relation to the literature

Source: undetermined.

# Terminal restriction in the seesaw identity

The last grading and the branching matrix determine the restriction of the
terminal lift to the lower space and its period coefficient.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section TopStage

open Space Fintype Matrix Grading MeasureTheory

open AutomorphicForm.Seesaw ThetaLift.Seesaw Weil.Seesaw

namespace AdmissibleData
variable {P : Parameters} {D : AdmissibleData P} {M : ℕ}

/-- The restriction from the algebraic forms on `X_m` to the forms of the lower chain on `Y_m`
is `D.restrictToY` read in automorphic forms. Here `M` is any index equal to `m`. -/
noncomputable def restrictToFormY (hM : D.m = M) :
    AlgForm (D.X M)
      D.liftColumnCounts (D.lastEntry M) →ₗ[ℂ]
      (D.spaceY M).Form (FormKernel.ofHC (D.paramY M) (D.signsY M)) :=
  hM ▸ ((toAlgForm _ D.isHCParam_paramY).symm.toLinearMap ∘ₗ D.restrictToY)

/-- The coefficient of the top restriction period, including the normalization of the Weyl
inner product and the branching power of the CM generator. -/
noncomputable abbrev topRestrictionCoefficient (hM : D.m = M) :
    ((WeylIndex (D.X M) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ) → ℂ :=
  hM ▸ fun t ↦
    scaledBlockPeriodCoefficient (D.lastEntry D.m) (D.lastEntry D.m)
      (σ := D.lastIndexEquiv.sumCongr (.refl Unit)) (by simp) (D.branching.map (↑)) t
      (highestVector (branchingColumnCountsAt
        D.liftColumnCounts
        (keptColumnsAt D.k D.t D.halfGap)) (D.paramY D.m))
      (∏ τ, NumberFields.Φ τ (star ↑D.piN) ^
        (branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)))

/-! ## Standard data -/

/-- The empty-string grading numbers the final definite block by `lastIndexEquiv`. -/
lemma lastGrading_basis_eq (D : AdmissibleData P) :
    (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).symm.trans (D.lastGrading rfl).indexEquiv =
      D.lastIndexEquiv.symm := by
  simp [lastGrading, ← Equiv.trans_assoc]

/-- The standard branching matrix spans the intertwiners for the definite block
enumerated by the last grading. -/
lemma lastGrading_branching_spans (D : AdmissibleData P) :
    SpansBranchingMaps (fun _ : D.Φ ↦
      (((Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).symm.trans
        (D.lastGrading rfl).indexEquiv).symm.sumCongr (.refl Unit)))
      (D.lastEntry D.m) (D.lastEntry D.m) (D.branching.map (↑)) := by
  simpa only [D.lastGrading_basis_eq, Equiv.symm_symm] using
    D.isBranchingMap_branching.spans

/-- The CM generator used in the final restriction has nonzero image in the field. -/
lemma piN_ne_zero (D : AdmissibleData P) : (D.piN : D.E) ≠ 0 := by
  have h : D.piN ≠ 0 := left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _))
  simpa using h

end AdmissibleData

end TopStage

end

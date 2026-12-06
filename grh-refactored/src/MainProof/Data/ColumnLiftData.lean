module

public import MainProof.Data.LiftCharacters
public import AutomorphicTheory.ThetaLift.Chains.Gluing
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import MainProof.Data.LiftTowerGrading
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import MainProof.Data.Size
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothRestriction
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.UpperRow.PairedLiftRestriction
public import AutomorphicTheory.ThetaLift.UpperRow.ColumnLiftData

/-!
# Column data for chains of theta lifts

The column weights, spaces of finite lift parameters, and kernels specify the lifts in the upper chain.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

section LiftKernelDefs

variable {P : Parameters} {D : AdmissibleData P} (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)

/-- The column numbers `(columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))` and determinant exponents `D.lastEntry j` form a lift weight
(`IsLiftWeight`) from `X_j = D.X j` to `X_{j+1}` along the exponent ⌊n_{j+1} / 2⌋ - κ_{j+1}. That
is, n_j < n_{j+1}, and no column has a height strictly between n_j and n_{j+1}. Also,
`D.lastEntry j τ` is this exponent plus the number of columns of height n_j at `τ`. -/
lemma isLiftWeight_columnCount (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.lastEntry j) := by
  have h_rank : Fintype.card (D.X j) < Fintype.card (D.X (j + 1)) := by grind [card_X, columnStageRank_succ]
  refine ⟨fun τ ↦ ⟨h_rank.le, fun u hu ↦ columnCountAt_eq_zero_of_mem_Ioo_columnStageRanks (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k) D.t D.gap (D.liftWeight 1 τ) (firstRowExcessAt D.aPlaces D.a τ) j ?_⟩, h_rank,
    funext fun τ ↦ ?_⟩
  · simpa only [rankAt, card_X] using hu
  · have h_entry :
        D.lastEntry j τ = D.n (j + 1) / 2 - D.liftWeight (j + 1) τ +
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1)
            (firstRowExcessAt D.aPlaces D.a)) τ (D.n j) :=
      SchurModule.lastWeightEntryAt_eq_columnCountAt
        (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
        D.t_odd D.k_add_t_add_one_le_halfGap (firstRowExcessAt D.aPlaces D.a τ) (D.weight τ) j
    rw [h_entry, card_X, card_X, Int.natCast_ediv, Nat.cast_ofNat]

/-- The chain character twisted by the source rank has the last entry of the next stage
as its weight. -/
lemma hasWeight_rankTwist_source :
    (Weil.rankTwist (D.chainChar ϑ (j + 1)) (D.X j)).HasWeight
      (D.lastEntry (j + 1)) (D.liftTamePart (ϑ.pow (j + 1)) (j + 1)) :=
  ((D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist
    (n := D.X j)).of_weight_eq (by grind [lastEntry, lastWeightEntryAt, card_X])

/-- Twisting the chain character by the target rank shifts its weight by half that rank,
rounded down. -/
lemma hasWeight_rankTwist_target :
    (Weil.rankTwist (D.chainChar ϑ (j + 1)) (D.X (j + 1))).HasWeight
      (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.liftTamePart (ϑ.pow (j + 1)) (j + 1)) := by
  simpa only [sub_eq_add_neg] using
    (D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)).hasWeight_rankTwist (n := D.X (j + 1))

/-- The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
and X_{j+1}. -/
abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

/-- The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part
(`AdmissibleData.TameChar`). It goes from forms on X_j to forms on X_{j+1}, and its level on X_j is
`D.levelX j`. Its two characters are the twists `Weil.rankTwist`, by the ranks of X_j and X_{j+1}, of
`D.chainChar ϑ (j + 1)`, the product of `D.untwistedLiftChar (j + 1)` and ϑ^{j+1}. Derivatives are
scaled by π_M times the period `P.jetScale D.towerExp`, where π_M is the conjugate of the integer
`D.piMBar` of K of norm `D.M`. -/
@[simps! -isSimp ω]
def liftKernel :
    Kernel (D.X j) (D.X (j + 1)) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j)
      (D.homX j).finitePart :=
  -- Both characters are twists of `chainChar ϑ (j + 1)`, whose weight is
  -- `-D.liftWeight (j + 1)`; the twist by the rank `n_j` raises this weight to `lastEntry (j + 1)`.
  thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
    (D.hasWeight_rankTwist_source ϑ j) (D.hasWeight_rankTwist_target ϑ j) (D.levelX j)

end LiftKernelDefs

end AdmissibleData

end

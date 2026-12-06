module

public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import MainProof.Data.RowLiftData
public import MainProof.Data.Forms
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.TwistLevelPlaces
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.PrincipalForms
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import MainProof.Data.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters

/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file builds the chain ι_μ = `AdmissibleData.lowerChain` of theta lifts from Y₀ to Y_m
for a tame character ϑ with modulus Q. Each stage uses `ThetaLift.formLiftWithLevelIndex`. The file
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `DiscreteSeries.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `DiscreteSeries.blockNumber` is the number of the block.

## Main definitions and results

* `AdmissibleData.lowerChain`: the algebraic composite of the row lifts. Its level is
  `AutomorphicForm.blockParabolicLevel`, with the character
  `AutomorphicForm.blockParabolicResidueDetChar`.
* `AdmissibleData.hasBlockParabolicLiftLaw_lowerChain`: how block triangular elements act on the image;
  `ThetaLift.algForm_firstBlockLift`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`AdmissibleData.chosenGL`).

Notions from other files:
* `AdmissibleData.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `AutomorphicForm.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `SchurModule.branchingColumnCountsAt` and determinant exponent
  `AdmissibleData.lastEntry` m.
* `AdmissibleData.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `AdmissibleData.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `AdmissibleData.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open Selmer

open FiniteGL

noncomputable section

section RowChain

open Space LevelPlaces Matrix Fin Units

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

variable (D) in
/-- The joint harmonic of lift j + 1: the product over the infinite places of the chosen joint
harmonics for the parameters and signs of Y_j and Y_{j+1}. The splitting character on a space of
rank n has weight ⌊n/2⌋ − w_{j+1}(τ) at τ. -/
abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic
    (fun τ ↦ gridWeightAt true (Fintype.card (D.Y j)) (D.liftWeight (j + 1) τ))
    (fun τ ↦ gridWeightAt true (Fintype.card (D.Y (j + 1))) (D.liftWeight (j + 1) τ))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `AdmissibleData.pointDatumY`. -/
abbrev datumY (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) :
    𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

/-- Successive row spaces `Y_j` and `Y_(j+1)` have corresponding parameters for the two
grid weights at stage `j + 1`. -/
lemma paramsCorrespond_rowStep {j : ℕ} (hj : j < D.m) :
    ParamsCorrespond
      (fun τ ↦ gridWeightAt true (Fintype.card (D.Y j)) (D.liftWeight (j + 1) τ))
      (fun τ ↦ gridWeightAt true (Fintype.card (D.Y (j + 1))) (D.liftWeight (j + 1) τ))
      (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1)) :=
  fun τ ↦ DiscreteSeries.isBlockRule_grid_insert_last
    (t := D.t) (weight := D.weight τ) (o := 0) (i := 0) (j := j) D.basisNumber false
    D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd D.m.zero_le
    (by simpa only [Nat.add_zero] using Nat.succ_le_of_lt hj) (.inl rfl)
    (by
      simpa only [gap, card_gridIndex, card_gridNodeIndex, D.card_rowIndex] using
        D.mul_card_gridIndex_add_pow_three_le (z := false) (j := j) (j' := j + 1)
          D.m.zero_le (Nat.le_of_lt hj) D.m.zero_le (Nat.succ_le_of_lt hj))

local notation "lowerLift(" D "," ϑ ")" =>
  fun (j : ℕ) ↦
    ThetaLift.formLiftWithLevelIndex
      (pairThetaKer (AdmissibleData.spaceY D j) (AdmissibleData.spaceY D (j + 1))
        (rankTwist (AdmissibleData.chainChar D ϑ (j + 1)) (AdmissibleData.Y D j))
        (rankTwist (AdmissibleData.chainChar D ϑ (j + 1)) (AdmissibleData.Y D (j + 1))))
      (typeKernel (AdmissibleData.paramY D j) (AdmissibleData.signsY D j))
      (typeKernel (AdmissibleData.paramY D (j + 1)) (AdmissibleData.signsY D (j + 1)))
      (levelOf (n := AdmissibleData.Y D j) (AutomorphicForm.LevelPlaces.placeAt
        (AdmissibleData.levelPlaces D ϑ)) ⊥) (@AdmissibleData.datumY _ D ϑ j)

/-- The map ι_μ for the twist ϑ: the composite of the m lifts from forms of principal level at the
chosen places on Y₀ to forms on Y_m, read as algebraic forms of weight λ°. The subscript μ stands
for the characters μ_j⁰ϑ^j = `ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ j` (1 ≤ j ≤ m) of the lifts. -/
def lowerChain (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) (branchingColumnCountsAt (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (keptColumnsAt D.k D.t D.halfGap)) (D.lastEntry D.m) :=
  ThetaLift.algebraicChainLift D.spaceY D.paramY D.m D.isHCParam_paramY
    (D.PrincipalForm (D.spaceY 0)).subtype lowerLift(D, ϑ)

/-! ## Standard data -/

/-- The terminal lower chain has the first-block action and the determinant
characters of the later diagonal blocks. -/
lemma hasBlockParabolicLiftLaw_lowerChain (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    ThetaLift.HasBlockParabolicLiftLaw (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
      (D.levelPlaces ϑ) D.m (D.principalRep (D.spaceY 0)) (lowerChain ϑ)
      (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)) := by
  have h_zero (k : stdLevel D.E (RowBasisIndex (D.n 0) D.m))
      (z : D.PrincipalForm (D.spaceY 0)) :
      (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)) k.val z.val =
        (D.principalRep (D.spaceY 0)
          (stdLevel.reduceFamily (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) k) z).val :=
    (apply_liftResidue_eq
      (π := (D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0)))
      (χ := (1 : (⊥ : Subgroup D.chosenGL) →* ℂ)) z k rfl).symm
  exact ThetaLift.hasBlockParabolicLiftLaw_toAlgForm_compUpTo D.spaceY D.paramY
    (D.levelPlaces ϑ) D.m D.isHCParam_paramY (D.principalRep (D.spaceY 0))
    (D.PrincipalForm (D.spaceY 0)).subtype lowerLift(D, ϑ)
    (fun i x ↦ chainTamePart ϑ i ((D.levelPlaces ϑ).placeAt x)) h_zero
    (fun {i} hi {k k' _ _} hk hk' h_incl z ↦ by
      have h_arrow := (D.paramsCorrespond_rowStep hi).isEdge_jointHarmonic.isArrow
        (S := D.spaceY i) (T := D.spaceY (i + 1))
        (rankTwist (D.chainChar ϑ (i + 1)) (D.Y i))
        (rankTwist (D.chainChar ϑ (i + 1)) (D.Y (i + 1))) (pointDatumY ϑ i).prop
      have h_transfer :=
        ThetaLift.formRep_smul_formLift_inclusionPointDatum (D.spaceY i) (D.spaceY (i + 1))
          (D.levelPlaces ϑ) Function.Embedding.inl
          (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
            (ϑ.pow (i + 1)) (i + 1))
          (fun w hw ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces (ϑ.pow (i + 1)) (i + 1) hw)
          (Fock.polyVector _ (D.harmonicY i))
          (stdLevelIndex (levelOf (n := D.Y i) (D.levelPlaces ϑ).placeAt ⊥))
          h_arrow.1
          (k := k') (k' := k) (fun x ↦ by
            have h_at := h_incl x
            rw [← hk, ← hk'] at h_at
            exact h_at) z
      simp only [hk, hk'] at h_transfer
      exact h_transfer)

end AdmissibleData

end RowChain

end

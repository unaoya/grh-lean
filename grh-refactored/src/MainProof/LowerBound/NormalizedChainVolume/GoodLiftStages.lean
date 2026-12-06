module

public import MainProof.Data.DescentPairOfData

public import KeyTheorems.ChainVolume.ChainDeterminants.PrincipalLift
public import MainProof.Data.LiftRankBounds
public import MainProof.Data.GoodProjection
public import AutomorphicTheory.AutomorphicForm.General.TraceTupleIdempotent
public import Foundations.LinearAlgebra.TraceEigenspaceProjection
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.PrincipalForms
public import MainProof.Data.ExchangeModuli
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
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
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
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
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import MainProof.Data.TwistGoodLifts
public import KeyTheorems.ChainVolume.ChainDeterminants.RallisProductDeterminant

/-! # The stage pairings and determinants of the good lifts -/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open GoodTwists.Selmer

open ThetaLift.Rows

open Rows

namespace AdmissibleData

open Module Submodule
open scoped ComplexOrder NumberFields.HasFiniteType

variable {P : Parameters} {D : AdmissibleData P}

open ThetaLift UnitaryGroups

local notation "rallisSupportSubset(" ϑ ")" =>
  Set.Subset.trans (le_of_eq D.range_chosenPlace)
    (Set.Subset.trans Set.subset_union_left
      (le_of_eq (Eq.symm (places_twistModulus (D := D) (c := 1) ϑ))))

local notation "rallisTermsAt(" ϑ "," j ")" =>
  SiegelWeil.rallisSeriesHeckeTerm (D.Y 1) (D.twistModulus ϑ 1)
    (ThetaLift.DescentPair.charV (D.descentPair ϑ j))
    rallisSupportSubset(ϑ) D.chosenLevel D.paramW levelOf_le_stdLevel inf_trivialOn_le_levelOf

/-- The Rallis series of the descent pair acts on the principal forms on `V`. -/
noncomputable def principalRallisOperator (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)
    {signs : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex signs) : Module.End ℂ (D.PrincipalForm V) :=
  let O := D.descentPair ϑ j
  let h_sharp := O.isSharp_blockDatum (.inr ((D.levelPlaces ϑ).nonempty_levelModulus_places 1 true))
  V.rallisOperatorAtLevel _ _ O.charV ((D.levelPlaces ϑ).levelModulus 1 true).places.conjClosureᶜ
    (Fintype.two_mul_card_lt_card_sum_fin D.card_rowIndex_lt_blockLength)
    h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le
    (levelOf_le_stdLevel.trans stdLevel_le_localLevel)

local notation "rallisCosetSumAt(" V "," ϑ "," j ")" =>
  (fun x y ↦ UnitaryGroups.Space.hasSum_cosetTerm_of_eq_rallisSeries V
    (ThetaLift.DescentPair.charV (D.descentPair ϑ j))
    (Set.conjClosure (NumberFields.Modulus.places (D.twistModulus ϑ 1)))ᶜ
    (Fintype.two_mul_card_lt_card_sum_fin D.card_rowIndex_lt_blockLength) x
      (y := y) (z := principalRallisOperator (D := D) ϑ j V y) rfl)

local notation "rallisSumAt(" V "," ϑ "," j ")" =>
  (fun z y ↦ SiegelWeil.hasSum_rescaled_rallisTerm (D.Y 1) (D.twistModulus ϑ 1)
    (ThetaLift.DescentPair.charV (D.descentPair ϑ j))
    rallisSupportSubset(ϑ) D.chosenLevel D.paramW levelOf_le_stdLevel inf_trivialOn_le_levelOf V z y
    (rallisCosetSumAt(V, ϑ, j) z y))

noncomputable section HeckeActionOnGoodForms

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder LinearMap DiscreteSeries

variable {P : Parameters} (D : AdmissibleData P) {s s' : D.RowIndex → ℤˣ}
variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- The Hecke algebra away from the level is the image of the spherical group-ring action. -/
def heckeAlgebra : Subalgebra ℂ
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.PrincipalForm V)) :=
  (AutomorphicForm.sphericalHeckeActionOnForms (Gf.trivialOn D.RowIndex (Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)))
    D.chosenLevel D.paramW).range

/-- A spherical Hecke operator away from `M` preserves the good forms of `V`, the image of the
idempotent `D.e₀` in the forms of principal level. This is the resulting action of the Hecke
algebra on the good forms. -/
abbrev heckeOnGood : D.heckeAlgebra →* End ℂ (D.GoodForm V) :=
  actionOnRange
    { toFun := fun T ↦ T.val V
      map_one' := rfl
      map_mul' _ _ := rfl }
    ((D.principalRep V).asAlgebraHom D.e₀) fun T ↦
      commute_sphericalHeckeActionOnForms_levelRep_bot
        (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.paramW T V D.e₀

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same determinant on the good forms of `V` and of `V'`. -/
private theorem det_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).det = (D.heckeOnGood V' T).det := by
  classical
  exact AutomorphicForm.det_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
    (C := D.ChosenPlace) (B := D.halfGap) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    D.f_even D.nat_le_of_hasLogBound V V' D.paramW
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    hs hs' (P.q₂ D.towerExp) (0 : Fin 2) T

end HeckeActionOnGoodForms

local notation "heckeActionAt(" V ")" =>
  AlgHom.comp (Pi.evalAlgHom ℂ _ V) (AlgHom.comp (Pi.evalAlgHom ℂ _ _) D.heckeAlgebra.val)

local notation "heckePreservesGoodAt(" V ")" =>
  (fun T y hy ↦ Subtype.property (D.heckeOnGood V T (Subtype.mk y hy)))

/-- The Rallis operator restricted to the good forms on the principal level. -/
noncomputable abbrev rallisOnGood (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)
    {signs : D.RowIndex → ℤˣ} [∀ v : D.Φ, (toHCParam signs (D.paramW v)).HasGap D.gap]
    (V : Space D.E D.RowIndex signs) : Module.End ℂ (D.GoodForm V) :=
  LinearMap.restrictOfHasSumInner heckeActionAt(V) rallisTermsAt(ϑ, j)
    (principalRallisOperator (D := D) ϑ j V) (D.GoodForm V) heckePreservesGoodAt(V) rallisSumAt(V, ϑ, j)

/-- The principal-level Rallis pairing is the sum of the corresponding coset pairings. -/
lemma hasSum_cosetTerm_principalRallisOperator
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)
    {signs : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex signs) (x y : D.PrincipalForm V) :
    HasSum (SiegelWeil.cosetTerm (Fintype.card (D.RowIndex ⊕ Fin D.t)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x (principalRallisOperator ϑ j V y)) :=
  rallisCosetSumAt(V, ϑ, j) x y

private theorem goodLiftStage_properties
    (t : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) :
    Function.Injective (D.goodLift t j) ∧
      (∀ x y : D.GoodForm (D.spaceW j),
        inner ℂ (D.goodLift t j x) (D.goodLift t j y) =
          ((D.descentPair t j).rallisGramFactorAtChosenPlaces D.paramW *
            (D.descentPair t j).twistFactor) * inner ℂ x (rallisOnGood t j (D.spaceW j) y)) ∧
      (rallisOnGood t j (D.spaceW j)).det = (rallisOnGood t j (D.spaceY 0)).det := by
  let O := D.descentPair t j
  let liftAtPrincipalLevel : D.PrincipalForm (D.spaceW j) →ₗ[ℂ] O.FormV :=
    O.thetaLiftAtPrincipalLevelOnStages D.m j (fun hj ↦ D.fitsParams_descentPair t ⟨j, hj⟩)
  let _ : Module.Finite ℂ (O.PrincipalFormW D.paramW) :=
    inferInstanceAs (Module.Finite ℂ (D.PrincipalForm (D.spaceW j)))
  let _ : Module.Finite ℂ O.FormV :=
    inferInstanceAs (Module.Finite ℂ (D.descentPair t j).FormV)
  have h_stable := Fintype.two_mul_card_lt_card_sum_fin D.card_rowIndex_lt_blockLength
  have h_sharp := O.isSharp_blockDatum (.inr ((D.levelPlaces t).nonempty_levelModulus_places 1 true))
  have h_operator : O.rallisOperator D.paramW h_stable h_sharp =
      principalRallisOperator t j (D.spaceW j) := rfl
  obtain ⟨h_injective, h_gram⟩ := O.injective_and_adjoint_comp_eq_of_eq_thetaLiftAtPrincipalLevel
    (D.fitsParams_descentPair t j) h_stable h_sharp
    (u := liftAtPrincipalLevel) (dite_eq_left j.property)
  rw [h_operator] at h_gram
  refine ⟨h_injective.comp Subtype.val_injective, ?_⟩
  have h_stage := LinearMap.restrictOfHasSumInner_gram_and_det
    (U := D.PrincipalForm (D.spaceY 0)) (V := D.PrincipalForm (D.spaceW j))
    heckeActionAt(D.spaceY 0) heckeActionAt(D.spaceW j) rallisTermsAt(t, j)
    (principalRallisOperator (D := D) t j (D.spaceY 0)) (principalRallisOperator t j (D.spaceW j))
    (D.GoodForm (D.spaceY 0)) (D.GoodForm (D.spaceW j))
    heckePreservesGoodAt(D.spaceY 0) heckePreservesGoodAt(D.spaceW j)
    rallisSumAt(D.spaceY 0, t, j) rallisSumAt(D.spaceW j, t, j)
    (D.det_heckeOnGood_eq (D.spaceY 0) (D.spaceW j)) liftAtPrincipalLevel h_gram
  dsimp only at h_stage
  change (∀ x y : D.GoodForm (D.spaceW j),
      inner ℂ (liftAtPrincipalLevel x.val) (liftAtPrincipalLevel y.val) =
        (O.rallisGramFactorAtChosenPlaces D.paramW * O.twistFactor) *
          inner ℂ x (rallisOnGood t j (D.spaceW j) y)) ∧
    (rallisOnGood t j (D.spaceW j)).det = (rallisOnGood t j (D.spaceY 0)).det
  dsimp only [rallisOnGood]
  exact h_stage

/-- The good lift at this stage is injective. -/
theorem goodLift_injective (t : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) :
    Function.Injective (D.goodLift t j) :=
  (goodLiftStage_properties t j).1

/-- The Gram form of the good lift is the scaled Rallis pairing on the good forms. -/
theorem inner_goodLift_goodLift (t : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex)
    (x y : D.GoodForm (D.spaceW j)) :
    inner ℂ (D.goodLift t j x) (D.goodLift t j y) =
      ((D.descentPair t j).rallisGramFactorAtChosenPlaces D.paramW *
        (D.descentPair t j).twistFactor) * inner ℂ x (rallisOnGood t j (D.spaceW j) y) :=
  (goodLiftStage_properties t j).2.1 x y

/-- The Rallis operators on the stage and target good forms have the same determinant. -/
theorem det_rallisOnGood_spaceW_eq (t : ClassField.TameChar D.E (D.M * D.N)) (j : D.LiftIndex) :
    (rallisOnGood t j (D.spaceW j)).det = (rallisOnGood t j (D.spaceY 0)).det :=
  (goodLiftStage_properties t j).2.2

end AdmissibleData

module

public import MainProof.Data.RegularLiftEigenspaces
import MainProof.Data.RegularLiftParameters
public import MainProof.Data.DescentPairOfData

public import KeyTheorems.GoodTwists.RegularFamily.CrystallineWindows
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionCosts
public import MainProof.Data.RegularTwistLogBounds
public import MainProof.Data.RegularTwistBounds
public import MainProof.Data.LiftSpaces
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.Data.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionForLifts
public import KeyTheorems.GoodTwists.RegularFamily.MainSummands
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.SplitLevelLValueMeasures
public import MainProof.LowerBound.RegularFamilyExistence.StandardLiftSettings
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.TwistingTheorem
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import MainProof.Data.RowIndices
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import AutomorphicTheory.ThetaLift.Chains.Gluing
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.PairLifts.RankOneProjectionBound
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import MainProof.LowerBound.RegularFamilyExistence.ProjectionBounds
public import MainProof.Data.CriticalPairs
public import MainProof.Data.Defs
public import MainProof.Data.GoodTypes
public import MainProof.Data.GridNodes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.TargetParameter

/-!
# Bounds for a good twist at a given prime and embedding

| Symbol | Meaning |
| --- | --- |
| `p`, `ι` | Coefficient prime and the embedding of `ℂ` into `PadicAlgCl p`. |
| `v`, `w₀` | A finite place and the chosen finite place above a level prime distinct from `p`. |
| `σ` | An embedding into `ℂ`, with infinite place `InfinitePlace.mk σ`. |
| `τ`, `ϑ`, `j` | A multi-fold twist, its `j`-th power, and the lift index. |
| `O`, `O.columnCount` | A descent pair and its column counts for the Harish–Chandra weights. |
| `ranks.t`, `weights.halfGap` | The bound on the rank difference and half the step between successive lift weights. |
| `windows` | Two base weights with a common shift at each lift index, giving the starts of the far jump windows. |
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open GoodTwists

open ProductFormula

open Selmer Submodule AdmissibleData GaloisRep Polynomial Multiset Finset Real

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The block length allows the two row ranks of a main summand. -/
private lemma regular_two_mul_rowRank_le_blockLength_add_one : 2 * D.r ≤ D.t + 1 := by
  have h_length : D.t = 5 * D.r := rfl
  omega


section RegularLiftSummand

open ClassField.Selmer CyclotomicTower.Selmer GoodTwists.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
  PadicHodge.Selmer ThetaLift.Selmer Space

/-- An occurring regular Hecke eigensystem admits a main trace summand at the chosen prime. -/
private theorem exists_regularLiftTraceSummand
    {p : ℕ} [ThePrime p] (ι : PadicIso p)
    (h_level : D.regularLiftLevel.HasMainSummandLevel D.regularLiftRanks D.chiMLocal
      (P.q₂ D.towerExp) D.chosenGroupOrder)
    (h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m)
    (j : D.LiftIndex) (b : FinPlace D.E × ℕ → ℂ)
    (h_occurs : D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) b ≠ ⊥) :
    ∃ T : GalRep p D.E D.RowIndex,
      IsConjSelfDualLiftTraceSummand D.regularLiftLevel.placesAboveLevel D.regularLiftLevel
        D.chosenGroupOrder D.regularLiftRanks D.regularLiftWeights
        (D.descentPair ClassField.TameChar.one j) (fun w i ↦ b (w, i)) T := by
  let level := D.regularLiftLevel
  let ranks := D.regularLiftRanks
  let weights := D.regularLiftWeights
  have h_rank : ∃ a : ℕ, D.r = 3 ^ (a + 1) := ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩
  classical
  set W : Space D.E D.RowIndex (D.signsW D.m) := D.spaceW D.m
  have hκ := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  set d := Exchange.regularParameterColumns D.paramW
  set κ := Exchange.regularParameterDetExp D.paramW
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair .one j
  let chosenDecEq : DecidableEq O.ChosenIndex := Classical.decEq _
  refine exists_isMainSummand_of_principal_eigenform
    (O := O) (chosenDecEq := chosenDecEq) (level := level) (ranks := ranks) (weights := weights)
    (ω := D.chiMLocal) (order := P.q₂ D.towerExp) (groupOrder := D.chosenGroupOrder)
    (places := D.levelPlaces ClassField.TameChar.one) (κ := (d, κ))
    (C := D.goodTupleFamilies) (b := fun w i ↦ b (w, i))
    ι W hκ h_occurs
    (fun _ hc ↦ isLiftSetting_of_goodTupleFamilies (1 : ClassField.Twist D.E (D.M * D.N)) j hc)
    h_level h_rank h_short ?_
  exact isMainSummandWeights_of_targetParameterAt (ranks := ranks) (j := j)
    D.weight D.basisNumber hκ (by simp [DescentPair.rankDiff, ranks]) D.t_odd (fun _ ↦ rfl)
    D.r_add_one D.k_add_t_add_one_le_halfGap
    (D.k_le_r.trans (Nat.le_of_add_right_le D.r_add_six_le_t))
    D.k_pos j.property
    (D.nat_le_of_hasLogBound : 2 * D.m * D.gap ≤ 2 * D.halfGap ^ 2)
    (fun v ↦ (D.nat_lt_of_hasLogBound : 2 * D.halfGap ^ 2 + D.t < D.liftWeight j v))

/-- The selected regular main summand for a stage and an occurring eigensystem. -/
private noncomputable def regularLiftTraceSummand
    {p : ℕ} [ThePrime p] (ι : PadicIso p)
    (h_level : D.regularLiftLevel.HasMainSummandLevel D.regularLiftRanks D.chiMLocal
      (P.q₂ D.towerExp) D.chosenGroupOrder)
    (h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m)
    (j : D.LiftIndex) (b : FinPlace D.E × ℕ → ℂ)
    (h_occurs : D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) b ≠ ⊥) : GalRep p D.E D.RowIndex :=
  Classical.choose (D.exists_regularLiftTraceSummand ι h_level h_short j b h_occurs)

/-- The selected regular summand realizes the supplied Hecke trace. -/
private theorem regularLiftTraceSummand_spec
    {p : ℕ} [ThePrime p] (ι : PadicIso p)
    (h_level : D.regularLiftLevel.HasMainSummandLevel D.regularLiftRanks D.chiMLocal
      (P.q₂ D.towerExp) D.chosenGroupOrder)
    (h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m)
    (j : D.LiftIndex) (b : FinPlace D.E × ℕ → ℂ)
    (h_occurs : D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) b ≠ ⊥) :
    IsConjSelfDualLiftTraceSummand D.regularLiftLevel.placesAboveLevel D.regularLiftLevel
      D.chosenGroupOrder D.regularLiftRanks D.regularLiftWeights
      (D.descentPair ClassField.TameChar.one j) (fun w i ↦ b (w, i))
      (D.regularLiftTraceSummand ι h_level h_short j b h_occurs) :=
  Classical.choose_spec (D.exists_regularLiftTraceSummand ι h_level h_short j b h_occurs)

end RegularLiftSummand


end AdmissibleData

open ClassField.Selmer CyclotomicTower.Selmer GoodTwists.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
  PadicHodge.Selmer ThetaLift.Selmer Space in
/-- At a prime and embedding, a twist gives the inverse-ratio, lift projection, and
main-pair pairing bounds through short Selmer groups. -/
theorem AdmissibleData.exists_twist_with_inverseRatio_projection_and_pairing_bounds
    {P : Parameters} (D : AdmissibleData P) (place : PrimePadicIso) :
    ∃ τ : ClassField.MFoldTwist D.E (D.M * D.N) D.m,
      τ.HasInverseRatioBoundAt (allowed := {w | D.IsChosen w}) (pointUpper := D.t)
        (weightUpper := 4 * D.b) place (D.regularRatioLogBound place.prime) ∧
      ∀ j : D.LiftIndex,
        D.HasRegularProjectionAndPairingBoundsAt (τ.powTwist j).toTameChar j place := by
  let p : ℕ := place.prime
  let ι : PadicIso p := ⟨place.iso⟩
  let : ThePrime p := ⟨⟩
  -- There are finitely many main summands: one for each `j` and each eigensystem of good forms on
  -- `W_m`, one for each main pair. The twisting theorem gives a twist for whose powers all of them
  -- have short Selmer groups, and these bound the denominators.
  let level := D.regularLiftLevel
  let ranks := D.regularLiftRanks
  let weights := D.regularLiftWeights
  obtain ⟨h_projectionLevel, h_mainLevel⟩ :=
    liftLevel_hasProjectionAndMainSummandLevels_of_generator (ranks := ranks)
      (ambientRank := D.r * D.t) (ω := D.chiMLocal)
      D.levelPrime_isSplitPrimeProductNorm
      (max_le D.nat_le_of_hasLogBound ((Nat.sub_le D.t 1).trans D.nat_le_of_hasLogBound))
      (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
      (fun _ hw ↦ FinPlace.orderOf_residueCharOnDivisors hw) D.dvd_levelPrime_sub_one
  have h_rank : ∃ a : ℕ, D.r = 3 ^ (a + 1) := ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩
  have h_short : AvoidsShortTamePowers (P.q₂ D.towerExp) p D.r D.m :=
    avoidsShortTamePowers_of_mul_lt D.nat_lt_of_hasLogBound
  let systems : Set (FinPlace D.E × ℕ → ℂ) :=
    {q | D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
  have : Finite systems :=
    AutomorphicForm.finite_setOf_inf_iInf_eigenspace_ne_bot
      (fun x ↦ (heckeOperatorAtChosenLevel
        (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.paramW x).val (D.spaceW D.m))
      (D.GoodForm (D.spaceW D.m))
  let R (a : D.LiftIndex × systems) :=
    D.regularLiftTraceSummand ι h_mainLevel h_short a.1 a.2.val a.2.prop
  have hR (a : D.LiftIndex × systems) :=
    D.regularLiftTraceSummand_spec ι h_mainLevel h_short a.1 a.2.val a.2.prop
  let R₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) : GalRep p D.E Unit :=
    mainSummandRep ι
      (pair.val.1.lValueData pair.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair 1
  have hR₁ (pair : {pair : D.CriticalPair × D.LiftIndex // pair.1.IsMainPair pair.2}) :=
    mainSummandRep_one_spec_of_mainPair (modulus := D.M * D.N) (j := pair.val.2.val)
      (ranks := ranks) (weights := weights) ι (D.levelPlaces ClassField.TameChar.one) pair.prop
      (isLiftSetting_of_mainPair (1 : ClassField.Twist D.E (D.M * D.N)) pair.prop)
      h_mainLevel h_rank h_short D.regular_two_mul_rowRank_le_blockLength_add_one (fun v ↦
        (D.nat_lt_of_hasLogBound : 2 * D.halfGap ^ 2 + D.t < D.liftWeight pair.val.2 v))
  let : PadicIso p := ι
  let H (pair : D.CriticalPair) (hz : 2 ≤ pair.z) : pair.HasLiftRank (Fin (2 * pair.z)) :=
    ⟨Fintype.card_fin _, hz⟩
  have h_generator : (D.piMBar : ℂ) ≠ 0 := by
    have h_field : (D.piMBar : P.K) ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.mpr D.piMBar_ne_zero
    exact fun h ↦ h_field (Subtype.coe_injective h)
  have h_measures (pair : D.CriticalPair) (hz : 2 ≤ pair.z) :=
    let h_rank := (H pair hz).card_le_twice_of_pointUpper_le
      (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)
    pair.integralAlgebraicPartAtLevel_measure_spec_of_splitGenerator
      (ambientRank := D.r * D.t) (H pair hz) D.levelPrime_isSplitPrimeProductNorm 0
      (D.two_mul_rank_sq_lt_firstLevelPrime h_rank)
      (h_rank.trans D.nat_le_of_hasLogBound) D.range_chosenPlace
      (fun χ ↦ (D.levelPlaces χ).apart) (D.piMBar : ℂ) h_generator
      (fun _ _ _ ↦ norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let ε := twistRamificationAllowance p
  have hε : 0 < ε := by unfold ε twistRamificationAllowance; positivity
  letI : Finite D.CriticalPair := ClassField.finite_criticalPair D.finite_isChosen
  obtain ⟨τ, h_coprime, hτ⟩ := GoodTwists.Selmer.exists_mFoldTwist_for_two_families_of_generator
    (s := D.towerExp) (modulus := D.M * D.N) (R₀ := R) (R₁ := R₁)
    (level := level)
    (allowed := {w | D.IsChosen w}) (pointUpper := D.t) (weightUpper := 4 * D.b)
    hm hε (fun a ↦ ⟨_, (hR a).left⟩) (fun b ↦ ⟨_, (hR₁ b).left⟩)
    D.levelPrime_isSplitPrimeProductNorm rfl D.t_odd.pos rfl rfl
    (fun pair hz ↦ AdmissibleData.CriticalPair.integralAlgebraicPart (H pair hz))
    h_measures
    (fun x ↦ D.card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl x)
    (fun i ↦ dvd_mul_of_dvd_left (D.regular_levelPrime_dvd_M i) D.N)
  refine ⟨τ, ⟨h_coprime, fun j ↦ (hτ j).2.2.2⟩, fun j ↦ ?_⟩
  obtain ⟨h_aux, h_selmer, h_selmer₁, _⟩ := hτ j
  exact D.hasProjectionAndPairingBounds_of_selmer ι j (τ.powTwist j) h_projectionLevel h_aux
    (R := fun a ↦ R₁ ⟨(a.val, j), a.prop⟩)
    (fun q hq ↦ ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer (j, ⟨q, hq⟩)⟩)
    (fun a ↦ hR₁ ⟨(a.val, j), a.prop⟩) (fun a ↦ h_selmer₁ ⟨(a.val, j), a.prop⟩)

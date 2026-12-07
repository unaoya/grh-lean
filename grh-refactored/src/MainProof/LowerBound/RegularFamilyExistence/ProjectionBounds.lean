module

public import MainProof.Data.RegularLiftEigenspaces
public import MainProof.Data.RegularLiftParameters
public import MainProof.Data.DescentPairOfData

public import KeyTheorems.GoodTwists.RegularFamily.CrystallineWindows
public import KeyTheorems.GoodTwists.RegularFamily.LiftSummandProjectionBounds
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionCosts
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import MainProof.Data.RegularTwistLogBounds
public import MainProof.Data.RegularTwistBounds
public import MainProof.LowerBound.RegularFamilyExistence.GoodLiftSpan
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionForLifts
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import MainProof.LowerBound.RegularFamilyExistence.StandardLiftSettings
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.Scales
public import MainProof.LowerBound.RegularFamilyExistence.Sizes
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
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.PairLifts.RankOneProjectionBound
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import MainProof.Data.CriticalPairs
public import MainProof.Data.Defs
public import MainProof.Data.GoodTypes
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.LiftCharacters
public import MainProof.Data.PrincipalForms
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.TwistGoodLifts
public import MainProof.Data.TwistLevelPlaces

/-!
# Projection and pairing bounds for regular twists

Short Selmer groups for the reference eigensystems and main pairs give the
two denominator bounds for the standard lift at a single twist.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

open Rows

open GoodTwists ProductFormula
open Selmer Submodule AdmissibleData GaloisRep Polynomial Multiset Finset Real

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The half gap bounds the number of complex embeddings counted in the defect estimate. -/
private lemma regular_card_embeddings_le_halfGap : Nat.card (D.E →+* ℂ) ≤ D.halfGap := by
  simpa [NumberField.Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
    (D.nat_le_of_hasLogBound : 2 * D.f ≤ D.halfGap)

/-- The half gap can accommodate three block lengths. -/
private lemma regular_three_mul_blockLength_le_halfGap : 3 * D.t ≤ D.halfGap :=
  D.nat_le_of_hasLogBound

/-- The low base weight at the maximal jump, with the defect margin, is below each level prime. -/
private lemma regular_otherBase_jump_margin_lt_levelPrime (n : Fin 2) :
    D.offWeight + (D.m * (2 * D.halfGap) + D.halfGap) +
      (6 * (4 * D.t + (D.halfGap ^ 2 + 1)) + (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2)) <
      D.levelPrime n :=
  D.nat_lt_of_hasLogBound

/-- The high base weight at the maximal jump, with the defect margin, is below each level prime. -/
private lemma regular_highBase_jump_margin_lt_levelPrime (n : Fin 2) :
    D.natB + (D.m * (2 * D.halfGap) + D.halfGap) +
      (6 * (4 * D.t + (D.halfGap ^ 2 + 1)) + (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2)) <
      D.levelPrime n :=
  D.nat_lt_of_hasLogBound

/-- The product of the weight and block ranks is positive. -/
private lemma regular_rankProduct_pos : 0 < D.k * D.t :=
  D.nat_le_of_hasLogBound

/-- The half gap dominates the quadratic term in the crystalline rank estimate. -/
private lemma regular_crystalline_rank_le_halfGap :
    99 * ((D.k * D.t) * (D.k * D.t) + (4 * D.t + 1) * (D.k * D.t) +
      (D.k * D.t) + 4 * D.t + D.m) ≤ D.halfGap :=
  D.nat_le_of_hasLogBound

/-- The low base weight dominates the cube of the half gap with its crystalline coefficient. -/
private lemma regular_crystalline_cube_le_otherBase :
    99 * D.halfGap ^ 3 ≤ D.offWeight :=
  D.nat_le_of_hasLogBound

/-- The high base weight dominates the low base weight times the crystalline factor. -/
private lemma regular_crystalline_otherBase_le_highBase :
    99 * (D.offWeight * D.halfGap ^ 3 + D.offWeight) ≤ D.natB :=
  D.nat_le_of_hasLogBound

/-- Twice the logarithm of the rescaled high base weight is below the number of lifts. -/
private lemma regular_crystalline_log_highBase_lt_liftCount :
    2 * Real.log (4 * D.natB : ℝ) < D.m :=
  D.lt_of_hasLogBound

/-- The maximal jump shift before subtracting the offset is below the crystalline bound. -/
private lemma regular_crystalline_shift_lt_halfGap_sq_add_one :
    D.m * D.gap + D.halfGap < D.halfGap ^ 2 + 1 :=
  D.nat_lt_of_hasLogBound

/-- The contribution from the lower jumps and the ranks fits within the cubic bound. -/
private lemma regular_crystalline_lowJump_le_halfGap_cube :
    99 * ((D.halfGap ^ 2 + 1 + 4 * D.t) * (D.k * D.t) + (D.halfGap ^ 2 + 1) + D.halfGap) ≤
      D.halfGap ^ 3 :=
  D.nat_le_of_hasLogBound

/-- The standard field has at least four infinite places. -/
private lemma regular_four_le_numInfPlaces : 4 ≤ D.f :=
  calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
    _ ≤ D.f := D.f_mem_Icc.1

/-- The jump windows determined by the standard lift weights. -/
private noncomputable abbrev regularLiftJumpWindows : LiftJumpWindows D.E :=
  LiftJumpWindows.ofLiftWeights D.bPlaces D.offWeight D.natB D.halfGap D.t

/-- The standard windows have the required endpoints, level margins, and crystalline sizes. -/
private lemma regularLiftJumpWindows_bounds :
    D.regularLiftJumpWindows.HasWeightEndpoints D.regularLiftRanks D.regularLiftWeights ∧
      (∀ n, ∀ i ≤ D.m, ∀ σ : D.E →+* ℂ,
        D.regularLiftJumpWindows.start i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
          D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n) ∧
      ∀ i ≤ D.m, CrystallineSizes (D.k * D.t) D.m D.halfGap
        D.offWeight D.natB (D.regularLiftJumpWindows.shift i) (D.halfGap ^ 2 + 1) (4 * D.t) :=
  LiftJumpWindows.ofLiftWeights_bounds D.bPlaces D.weight D.offWeight D.natB D.halfGap
    D.regularLiftRanks D.levelPrime (fun v ↦ by by_cases hv : v ∈ D.bPlaces <;> simp [D.weight_eq_ite, hv])
    D.t_odd.pos D.regular_three_mul_blockLength_le_halfGap
    D.regular_otherBase_jump_margin_lt_levelPrime D.regular_highBase_jump_margin_lt_levelPrime
    ⟨D.regular_rankProduct_pos, D.regular_crystalline_rank_le_halfGap,
      D.regular_crystalline_cube_le_otherBase, D.regular_crystalline_otherBase_le_highBase,
      D.regular_crystalline_log_highBase_lt_liftCount, D.regular_crystalline_shift_lt_halfGap_sq_add_one,
      D.regular_crystalline_lowJump_le_halfGap_cube⟩

/-- Twisting the standard descent pair multiplies its first character by the twist character. -/
private lemma regularDescentPair_u1Char_eq (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (D.descentPair ϑ j).u1Char = (D.descentPair ClassField.TameChar.one j).u1Char * ϑ.toAutChar := by
  have h_one : (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).toAutChar = 1 := rfl
  simp [descentPair, ThetaLift.liftChar_eq, h_one]

open scoped NumberFields.HasFiniteType in
/-- The main-pair pairing allowance is the projection allowance plus the rank-one class term. -/
private lemma regularMainPair_projectionPairing_budget (p : ℕ) (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (a : {pair : D.CriticalPair // pair.IsMainPair j}) :
    (D.projectionDenominatorValuationBound p : ℝ) * log p +
      padicValNat p (Nat.card (StdClasses (a.val.lValueData a.prop.hasLiftRank ϑ).chosenLevel)) * log p ≤
      D.mainPairProjectionPairingLogBound p := by
  have h_level : (a.val.lValueData a.prop.hasLiftRank ϑ).chosenLevel = D.chosenLevel := rfl
  rw [h_level, AdmissibleData.mainPairProjectionPairingLogBound, GoodTwists.Selmer.projectionPairingLogAtPrime_eq_add]

open ClassField.Selmer CyclotomicTower.Selmer GoodTwists.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
  PadicHodge.Selmer ThetaLift.Selmer Space in
/-- At a fixed twist, the Selmer length bounds imply the projection and main-pair pairing estimates. -/
theorem hasProjectionAndPairingBounds_of_selmer
    {p : ℕ} [ThePrime p] (ι : PadicIso p)
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N))
    (h_projectionLevel : D.regularLiftLevel.HasProjectionLevel D.regularLiftRanks D.chiMLocal D.chosenGroupOrder)
    (h_aux : IsAuxTwist (badPlaces D.E (p * (D.M * D.N))) ϑ.Q ϑ.invAvatar (twistRamificationAllowance p))
    {R : {pair : D.CriticalPair // pair.IsMainPair j} → GalRep p D.E Unit}
    (h_summand : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ →
      ∃ T : GalRep p D.E D.RowIndex,
        IsConjSelfDualLiftTraceSummand D.regularLiftLevel.placesAboveLevel D.regularLiftLevel
          D.chosenGroupOrder D.regularLiftRanks D.regularLiftWeights (D.descentPair ClassField.TameChar.one j)
          (fun w i ↦ q (w, i)) T ∧
        ∃ (γ : Gal(Ω/D.E)) (ζ : intQpBar p),
          HasDivisibleSelmerLengthLe D.regularLiftLevel.placesAboveLevel ϑ.invAvatar T ϑ.Q γ ζ (D.regularSelmerLengthBudget p))
    (h_pair_rep : ∀ a, IsConjSelfDualLiftTraceSummand D.regularLiftLevel.placesAboveLevel D.regularLiftLevel
      D.chosenGroupOrder D.regularLiftRanks D.regularLiftWeights
      (a.val.lValueData a.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair 1 (R a))
    (h_pair_selmer : ∀ a, ∃ (γ : Gal(Ω/D.E)) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe D.regularLiftLevel.placesAboveLevel ϑ.invAvatar (R a) ϑ.Q γ ζ (D.regularSelmerLengthBudget p)) :
    D.HasRegularProjectionAndPairingBoundsAt ϑ.toTameChar j ⟨⟨p, Fact.out⟩, ι.ιℓ⟩ := by
  let : PadicIso p := ι
  let level := D.regularLiftLevel
  let ranks := D.regularLiftRanks
  let weights := D.regularLiftWeights
  let sel := D.regularSelmerLengthBudget p
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let error := ribetErrorAtGroupVal D.t D.f
    (padicValNat p (oddClassLengthBoundingInteger D.t (P.algebraMap_mem_cycloField (s := D.towerExp))))
    (padicValNat p D.chosenGroupOrder) D.halfGap
  obtain ⟨h_windows, h_large, h_sizes⟩ := D.regularLiftJumpWindows_bounds
  refine HasProjectionAndPairingBounds.of_lift_summands_at_cyclotomicTower
    (P := P) (stage := D.towerExp) (p := p) (ι := ι)
    (Pair := {pair : D.CriticalPair // pair.IsMainPair j})
    (pairRank := fun a ↦ ClassField.RankOneIndex a.val.z)
    (O := D.descentPair ϑ j) (e₀ := D.e₀) (Z := (D.goodLift ϑ j).range)
    (pairData := fun a ↦ a.val.lValueData a.prop.hasLiftRank ϑ)
    (liftVector := D.regularMainPairLift ϑ.toTameChar j)
    (level := level) (ranks := ranks) (weights := weights) (ω := D.chiMLocal)
    (groupOrder := D.chosenGroupOrder) (ram := twistRamificationAllowance p)
    (chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (sel := sel) ϑ (D.levelPlaces ϑ).apart
    h_projectionLevel (placesDividing_union_subset_badPlaces p D.levelPrime D.N)
    h_aux ENNReal.coe_ne_top D.regularLiftJumpWindows h_windows D.sparse D.placeClass_of_mem_bPlaces
    D.regular_card_embeddings_le_halfGap D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
    (primary := D.M) (NeZero.ne _) D.regular_levelPrime_dvd_M D.levelPrime_modEq_one h_large
    D.regular_three_mul_blockLength_le_halfGap D.nat_le_of_hasLogBound h_sizes
    D.nat_lt_of_hasLogBound D.regular_four_le_numInfPlaces
    (O₀ := D.descentPair ClassField.TameChar.one j)
    (occurs := fun q ↦ D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥)
    (pairRef := fun a ↦ (a.val.lValueData a.prop.hasLiftRank (1 : ClassField.Twist D.E (D.M * D.N))).descentPair)
    (R := R)
    (bound := D.projectionDenominatorValuationBound p)
    (D.regularDescentPair_u1Char_eq j ϑ) ?_
    h_summand
    ?_ (fun a ↦ Selmer.isLiftSetting_of_mainPair ϑ a.prop)
    h_pair_rep h_pair_selmer
    (fun a ↦ a.val.span_liftNormalization_smul_pairLift_eq (generator := (D.piMBar : ℂ)) (by simp)
      (a.val.lValueData a.prop.hasLiftRank ϑ))
    (fun _ ↦ D.classAut_eq_bot_of_le_chosenLevel le_rfl
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)) ?_
    (D.regularMainPair_projectionPairing_budget p j ϑ) ?_
  -- The spanning lemma already uses the standard lift and stage parameters.
  · apply D.goodLift_range_le_span_hasLiftHeckePolynomial_of_regularLevel j ϑ
  · intro a
    simp [ClassField.toAutChar_one_and_toTwist_one_and_Q_one
      (E := D.E) (levelModulus := D.M * D.N) (m := D.m)]
  · exact le_rfl
  · dsimp only
    intro i k _ _ _ _ Q e U v d hd
    exact hd.type_spec.2.1.projectionCosts D.r_add_one hm
      (D.nat_le_of_hasLogBound : D.r ≤ D.r * D.t) rfl
      (fun h _ hK g ↦ D.card_classAut_dvd_chosenGroupOrder h hK g)
      (localDefectBound D p) error (padicValNat p D.chosenGroupOrder)

end AdmissibleData

module

public import MainProof.Data.ShortProjectedLiftBound

import MainProof.Data.GoodCentralProjection
import MainProof.Data.RowChainLift
public import MainProof.Data.RowChain

public import MainProof.Data.CompositeLiftBounds
public import MainProof.Data.TerminalBranching
public import MainProof.Data.PrimeLosses
public import MainProof.Data.ProjectedPoincare
public import MainProof.Data.RamificationProjection
public import MainProof.Data.SourceForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import AutomorphicTheory.AutomorphicForm.Spaces.ProjectedPoincareNorm
public import MainProof.Data.UpperBoundProjectedPoincare
public import AutomorphicTheory.ThetaLift.Size.CompositeLiftSize
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Size.ChainSize
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Chains.CompositeLogErrors
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.DirichletL.LegendrePrimeSum
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning
public import MainProof.Data.ChosenLevel
public import MainProof.Data.CompositeLift
public import MainProof.Data.Defs
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.LiftCharacters
public import MainProof.Data.LiftRanks
public import MainProof.Data.LiftTowerGrading
public import MainProof.Data.PoincareMap
public import MainProof.Data.PrincipalForms
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-! # Size of the restricted untwisted upper lift -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : AdmissibleData P)

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group on Y_m to that on X_m,
relabelling along `AdmissibleData.lastIndexEquiv`. -/
def borderU :
    U (1 : Matrix (RowStageIndex (D.n 0) D.t D.m D.m) (RowStageIndex (D.n 0) D.t D.m D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  U.unitBlock (D.lastIndexEquiv.sumCongr (.refl Unit))

/-- The seesaw coefficient bound is positive because the auxiliary level is positive. -/
private lemma seesawChainCoefficientBound_pos :
    0 < seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ := by
  have hM : 0 < D.M := NeZero.pos D.M
  rw [seesawChainCoeffBound.eq_def, residueMatrixCardBound.eq_def]
  have h_card := pow_pos hM (D.f * D.n D.m ^ 2)
  exact mul_pos (Nat.cast_pos.2 (pow_pos h_card _)) (pow_pos (Nat.cast_pos.2 h_card) _)

/-- The factor from the `ϱ + 1` glued pairs has logarithmic cost at most
`expandedTranslationLogBound` for the `m` lifts. -/
private lemma log_levelTranslationCost_le {c : ℝ} (hc : 0 < c)
    (h_card : #D.piNPlaces = D.f) :
    log (c * (D.N : ℝ) ^ (#D.piNPlaces * D.n D.m * (D.ϱ + 1))) ≤
      ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m c := by
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.N_prime.one_lt.le
  have h_exp : #D.piNPlaces * D.n D.m * (D.ϱ + 1) ≤ D.f * D.m * D.n D.m := by
    have h_m := D.m_eq_two_mul_varrho_add_two
    rw [h_card, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  simp only [ThetaLift.expandedTranslationLogBound, D.card_X]
  exact Real.log_le_log (mul_pos hc (pow_pos (zero_lt_one.trans_le hN) _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN h_exp) hc.le)

open NumberField in
/-- The translated vacuum at one step meets the standard conjugate growth bound. -/
private lemma translateDatum_mem_conjGrowth (σ : ℂ ≃+* ℂ) (t : D.Translations) (j : ℕ) :
    D.translateDatum t j ∈ (D.liftKernel ClassField.TameChar.one j).conjGrowth σ
      (exp (D.jetExponent j)) := by
  intro g g' ξ
  have h_pi : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M :=
    norm_embedding_sq_of_mul_star_eq_natCast
      (σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)) (a := (D.piMBar : P.K))
      (by simpa [AdmissibleData.M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star)
  simpa only [D.card_X, AdmissibleData.jetExponent, h_pi, ThetaLift.jetRowSize, AdmissibleData.jetSize] using!
    sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp P D.towerExp
      (D.isLiftWeight_columnCount j) σ (star (D.piMBar : P.K).val) _ rfl D.a (t j) g g' ξ

/-- The row costs, after subtracting the branching contribution at the level, fit the prime budget. -/
private lemma sum_rowSize_sub_branchingLevel_le :
    (∑ j ∈ range D.m, D.rowSize j) -
      (∑ τ : D.Φ, branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ) : ℝ) * log D.N ≤
      D.mainAmount - D.m * D.totalRemainder + 2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) +
        rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
          (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) +
        D.f * (D.m * D.halfGap) * log D.N +
        ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum :=
  ThetaLift.sum_rowSize_sub_branchingWeightSumDiff_mul_log_le (d := P.d) (N := D.N)
    (shortBound := D.natB + D.offWeight) D.aPlaces D.placeOfInt D.weight (D.M / P.bigOmega D.towerExp)
    D.mainPrimeSum (exp_pos D.logX₁) D.nat_le_of_hasLogBound
    (fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩) D.le_of_hasLogBound
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    D.k_even D.t_odd D.k_add_t_add_one_le_halfGap D.nat_le_of_hasLogBound
    D.weight_le_natB_add_offWeight D.nat_le_of_hasLogBound


/-- The logarithmic squared-norm bound for the restricted upper lift of a source of size `exp B`. -/
noncomputable abbrev shortRestrictedCompositeLiftLogNormSqBound (B : ℝ) : ℝ :=
  B + (D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError)

/-- Projection adds the logarithm of the class-count and coefficient factor. -/
lemma shortRestrictedCompositeLiftLogNormSqBound_add_log_classFactor (B : ℝ) :
    D.shortRestrictedCompositeLiftLogNormSqBound B + log D.projectedPoincareClassFactor =
      D.shortProjectedLiftLogNormSqBound B := by
  simp only [shortRestrictedCompositeLiftLogNormSqBound, shortProjectedLiftLogNormSqBound]
  ring

variable {scale : ℂˣ}

open NumberField in
/-- At the trivial character, the datum `Ψ` realizes the lower chain as
`(scale : ℂ) • compositeLift ClassField.TameChar.one Ψ φ`.
A source bound `weylNormSq (σ ∘ φ.val.val g) ≤ exp B` at every `g` gives the bound
`exp (D.shortRestrictedCompositeLiftLogNormSqBound B)` on the squared Weyl norm
of the restricted upper lift at every `y`. -/
theorem exists_untwistedCompositeLift_with_shortNormSqBound {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.liftColumnCounts → ℂ) →ₗ[ℂ] ℂ}
    (h_scale : IsSeesawScale t₀ g₀ scale) (B : ℝ) :
    ∃ Ψ : D.Translations →₀ ℂ,
      (∀ φ : D.RamifiedSourceForm,
        D.lowerChain ClassField.TameChar.one (D.poincareAt g₀ t₀ φ) =
          (scale : ℂ) • compositeLift ClassField.TameChar.one Ψ φ) ∧
      ∀ (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ),
        (∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B) →
        ∀ y : Gf D.E (D.Y D.m),
          weylNormSq (σ ∘ (compositeLift ClassField.TameChar.one Ψ φ).val y) ≤
            exp (D.shortRestrictedCompositeLiftLogNormSqBound B) := by
  classical
  obtain ⟨Ψ, ⟨h_coeff, h_glued⟩, hSeesaw⟩ :=
    h_scale (.one : ClassField.TameChar D.E (D.M * D.N))
  let Sₙ := D.piNPlaces
  have h_mod := D.N_modEq_one_conductor
  have h_card : #Sₙ = D.f := card_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_atLevel (w : FinPlace D.E) (hw : ↑D.N ∈ w.asIdeal) : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, FinPlace.Divides, w.isPrime.mul_mem_iff_mem_or_mem] using
      (D.not_isChosen_of_N_mem hw)
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_rank (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m :=
    (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by omega))
  let coeffBound := seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ
  let coeffLog := ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m coeffBound
  have hCoeffPos : 0 < coeffBound := D.seesawChainCoefficientBound_pos
  have hCoeffLog := D.log_levelTranslationCost_le hCoeffPos h_card
  have hFree (j : ℕ) (hj : j < D.m) (g : Gf D.E (D.X j)) :
      classAut stdRatPoints (D.levelX j) g = ⊥ := by
    apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left _ g
    rw [D.card_X]
    have h_rank := D.n_mono hj.le
    omega
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  have hUpper (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ)
      (hShort : ∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B)
      (y : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (compositeLift ClassField.TameChar.one Ψ φ).val y) ≤ exp (D.shortRestrictedCompositeLiftLogNormSqBound B) := by
    have hRestricted := ThetaLift.Seesaw.weylNormSq_restrictedGluedChain_le
      (D.liftKernel ClassField.TameChar.one)
      (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) h_m.symm h_rank h_atLevel
      (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).coprime.coprime_mul_left
      h_coeff h_glued rfl hCoeffPos hFree σ D.jetExponent D.rowSize
      (fun t j _ ↦ D.translateDatum_mem_conjGrowth σ t j) φ.val.prop hShort (Pi.mulSingle D.m (D.borderU y))
      (D.piN : D.E) (by exact_mod_cast D.piN_mul_star) exponent D.branching D.branchingLogNormSqBound
      (SchurModule.IsBranchingMap.weylNormSq_le D.isBranchingMap_branching)
    simp only [Pi.mulSingle_eq_same] at hRestricted
    refine hRestricted.trans ?_
    apply exp_le_exp.2
    calc
      _ ≤ B + (∑ j ∈ range D.m, D.rowSize j) -
            (∑ τ : D.Φ, exponent τ : ℝ) * log D.N +
            ThetaLift.chainCombinationLogError D.levelX D.m coeffLog D.jetExponent D.rowSize +
            D.branchingLogNormSqBound := by
        simp only [ThetaLift.chainCombinationLogError]
        linarith only [hCoeffLog]
      _ ≤ D.shortRestrictedCompositeLiftLogNormSqBound B := by
        simp only [shortRestrictedCompositeLiftLogNormSqBound, compositeLiftLogError, ThetaLift.compositeLiftLogError,
          ThetaLift.restrictionLogError]
        have h_rows := D.sum_rowSize_sub_branchingLevel_le
        dsimp only [exponent]
        linarith only [h_rows]
  exact ⟨Ψ, hSeesaw, hUpper⟩

end AdmissibleData

end

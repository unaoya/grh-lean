module

public import MainProof.Data.RowChain

public import MainProof.Data.CompositeLiftBounds
public import MainProof.Data.TerminalBranching
public import MainProof.Data.PrimeSums
public import MainProof.Data.ProjectedPoincare
public import MainProof.Data.RamificationProjection
public import MainProof.Data.SourceForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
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
public import MainProof.Data.PrimeLossBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumRemainder
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning

/-!
# Integral ramified forms with bounded projected lifts

The ramified source is spanned by integral forms whose projected lifts satisfy
the archimedean bound for every translate.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : AdmissibleData P) {scale : ℂˣ}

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
  unfold seesawChainCoeffBound residueMatrixCardBound
  positivity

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

/-- The initial diagram and source rank contribute at most `k f + f a` boxes. -/
private lemma sourceRank_mul_places_add_boxes_le :
    let columns :=
      columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
    Fintype.card (D.X 0) * D.f + boxes columns (Fintype.card (D.X 0)) ≤
      D.k * D.f + D.f * D.a := by
  intro columns
  have hRankZero : Fintype.card (D.X 0) = D.k := (D.card_X 0).trans D.n_apply_zero
  have h : boxes columns (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦
      sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1) τ hRankZero
  simpa only [hRankZero] using Nat.add_le_add_left h (D.k * D.f)

variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
open NumberField in
/-- Integral ramified forms whose projected lifts have squared norm at most
`exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) +
  B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and
complex conjugate span the ramified source when `exp B` covers the short-basis threshold. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
          log D.projectedPoincareClassFactor)} = ⊤ := by
  classical
  let columns := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
  obtain ⟨Ψ, ⟨h_coeff, h_glued⟩, hSeesaw⟩ :=
    h_scale (.one : ClassField.TameChar D.E (D.M * D.N))
  let J : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError
  let Sₙ := D.piNPlaces
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P)
    (s := D.towerExp) D.N_modEq_one_q₂_sq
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
  let jetExponent (j : ℕ) := ThetaLift.jetMapConjugateExponentAt
    (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
    (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
    columns D.jetSize
  let rowSize (j : ℕ) := rowSizeSumAt (D.n j) (D.n (j + 1))
    columns D.jetSize
  have hGrowth (σ : ℂ ≃+* ℂ) (t : D.Translations) (j : ℕ) :
      D.translateDatum t j ∈ (D.liftKernel ClassField.TameChar.one j).conjGrowth σ
        (exp (jetExponent j)) := by
    intro g g' ξ
    have h_pi : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M :=
      norm_embedding_sq_of_mul_star_eq_natCast
        (σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)) (a := (D.piMBar : P.K))
        (by simpa [AdmissibleData.M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star)
    simpa only [D.card_X, jetExponent, h_pi, columns, ThetaLift.jetRowSize, AdmissibleData.jetSize] using!
      sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp P D.towerExp
        (D.isLiftWeight_columnCount j) σ (star (D.piMBar : P.K).val) _ rfl D.a (t j) g g' ξ
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  have hBudget : (∑ j ∈ range D.m, rowSize j) - (∑ τ : D.Φ, exponent τ : ℝ) * log D.N ≤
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
  have hUpper (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ)
      (hShort : ∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B)
      (y : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (compositeLift ClassField.TameChar.one Ψ φ).val y) ≤ exp (B + J) := by
    have hRestricted := ThetaLift.Seesaw.weylNormSq_restrictedGluedChain_le
      (D.liftKernel ClassField.TameChar.one)
      (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) h_m.symm h_rank h_atLevel
      (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).coprime.coprime_mul_left
      h_coeff h_glued rfl hCoeffPos hFree σ jetExponent rowSize
      (fun t j _ ↦ hGrowth σ t j) φ.val.prop hShort (Pi.mulSingle D.m (D.borderU y))
      (D.piN : D.E) (by exact_mod_cast D.piN_mul_star) exponent D.branching D.branchingLogNormSqBound
      (SchurModule.IsBranchingMap.weylNormSq_le D.isBranchingMap_branching)
    simp only [Pi.mulSingle_eq_same] at hRestricted
    refine hRestricted.trans (exp_le_exp.2 ?_)
    simp only [J, compositeLiftLogError, ThetaLift.compositeLiftLogError,
      ThetaLift.restrictionLogError, ThetaLift.chainCombinationLogError]
    linarith only [hBudget, hCoeffLog]
  let S := Sₙ.attach
  have hBoxes := D.sourceRank_mul_places_add_boxes_le
  have hRange : D.RamifiedSourceForm =
      (AutomorphicForm.centralDifferenceProduct (κ := columns) (e := D.lastEntry 0)
        (K := D.levelX 0) S D.scalingGenerator).range := by
    have hOp : D.ramifyingOp S = AutomorphicForm.centralDifferenceProduct S D.scalingGenerator := rfl
    rw [D.ramifiedSourceForm_eq_range, ← hOp]
    congr 2
  have hThreshold : 4 ^ #S * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ exp B := by
    simpa only [S, card_attach, h_card, shortSpanningThreshold] using hB
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let projCoeff (u : D.chosenGL) : ℂ := Nat.card D.chosenGL * D.e₀.coeff u
  let project (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :=
    (D.Θ 1 (D.goodProjTranslate s z)) g
  let translate (s u : D.chosenGL) (g : Gf D.E (D.Y D.m)) :=
    g * ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ClassField.TameChar.one) D.m (u * s)
  have hProject (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
      project s z g = ∑ u, projCoeff u • (D.lowerChain ClassField.TameChar.one z).val (translate s u g) := by
    have h_apply : project s z g =
        (D.lowerChain ClassField.TameChar.one (D.goodProjTranslate s z).val).val g := rfl
    rw [h_apply]
    let ϑ : ClassField.TameChar D.E (D.M * D.N) := .one
    let ρ := D.principalRep (D.spaceY 0)
    let rightTranslate := ThetaLift.liftFirstBlockResidue (R := RowBasisIndex (D.n 0) D.m)
      (T := Fin D.t) (D.levelPlaces ϑ) D.m
    let levelLift :=
      let S := D.levelPlaces ϑ
      let ψ := fun x (l : Fin D.m) ↦ chainTamePart ϑ l (S.placeAt x)
      ThetaLift.blockParabolicLevelLift (R := D.RowIndex) (T := Fin D.t)
        S D.m ρ (D.lowerChain ϑ) ψ
        (blockParabolicResidueDetChar S.placeAt (blockNumber D.m) Fin.succ ψ)
        (hasBlockParabolicLiftLaw_lowerChain ϑ)
        (fun g ↦ blockParabolicResidueDetChar_apply _ _ _ _ g)
    have h_translate (u : D.chosenGL) (v : D.PrincipalForm (D.spaceY 0)) (a : Gf D.E (D.Y D.m)) :
        (D.lowerChain ϑ (ρ u v)).val a = (D.lowerChain ϑ v).val (a * rightTranslate u) :=
      congrArg (fun f ↦ f.val a) <|
        ThetaLift.algForm_firstBlockLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
          (D.levelPlaces ϑ) D.m ρ (lowerChain ϑ)
          (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
          (hasBlockParabolicLiftLaw_lowerChain ϑ) u v
    exact ThetaLift.lift_scaledCentralProjection_translate_apply (ε := D.e₀) (L := levelLift)
      (ρ := ρ) (rightTranslate := rightTranslate) h_translate s z g
  let K_target := blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
    (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)
  have hSpan := ThetaLift.span_integral_with_bounded_projectedLifts_of_centralDifferences
    (κ₀ := columns) (e₀ := D.lastEntry 0) (K₀ := D.levelX 0)
    (B := B) (J := J) K_target S D.scalingGenerator
    (fun w _ ↦ mem_of_le_of_mem inf_le_left (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X 0) w.val
      (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)))
    (hFree 0 (lt_of_lt_of_le (by decide : 0 < 2) D.two_le_m)) P.conductor_mem_differentIdeal hBoxes
    hThreshold D.RamifiedSourceForm hRange
    ((D.poincareAt g₀ t₀).comp D.RamifiedSourceForm.subtype) (D.lowerChain ClassField.TameChar.one)
    project projCoeff translate hProject scale (fun φ ↦ compositeLift ClassField.TameChar.one Ψ φ)
    hSeesaw hUpper
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  let scaledSource : D.SourceForm := (scale⁻¹ : ℂˣ).val • (φ : D.SourceForm)
  have hP : D.poincareAt g₀ t₀ scaledSource =
      (scale⁻¹).val • D.poincareAt g₀ t₀ φ := map_smul _ _ _
  have h_e₀_central : MatrixAlgebra.IsCentralProj D.e₀ := by
    classical
    exact FiniteGL.isCentralProj_sum_tupleIdem
  have hClass : Nat.card (StdClasses K_target) *
      (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 ≤ D.projectedPoincareClassFactor :=
    h_e₀_central.mul_sq_sum_norm_map_card_mul_coeff_le σ (Nat.cast_nonneg _)
  calc
    _ ≤ Nat.card (StdClasses K_target) *
        (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 * exp (B + J) := by
      have hNormSq : (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ =
          classSum stdRatPoints K_target
            (fun g ↦ weylNormSq (σ ∘ project s (D.poincareAt g₀ t₀ scaledSource) g)) := rfl
      rw [hNormSq, hP]
      exact hBound s σ
    _ ≤ D.projectedPoincareClassFactor * exp (B + J) :=
      mul_le_mul_of_nonneg_right hClass (exp_nonneg _)
    _ = exp (B + J + log D.projectedPoincareClassFactor) := by
      rw [exp_add (B + J), exp_log D.projectedPoincareClassFactor_pos, mul_comm]
    _ = _ := by
      dsimp [J]
      congr 1
      ring

end AdmissibleData

end

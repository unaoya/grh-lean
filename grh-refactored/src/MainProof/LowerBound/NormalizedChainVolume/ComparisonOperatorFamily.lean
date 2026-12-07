module

public import KeyTheorems.ChainVolume.ComparisonOperators.ArchimedeanLogBounds
import MainProof.LowerBound.NormalizedChainVolume.FirstFactorSeriesPadic
import MainProof.LowerBound.NormalizedChainVolume.FirstFactorSeriesArchimedean
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonLevelNorm
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonResidueCardinality
import KeyTheorems.ChainVolume.CarrierForms.FirstFactorDegreeBounds
import KeyTheorems.ChainVolume.CarrierForms.NumberedClassSum
import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
import KeyTheorems.ChainVolume.ComparisonOperators.ClassProductOrthogonality
import MainProof.Data.LevelsAndForms
public import MainProof.Data.ThetaLifts
import MainProof.Data.ChosenPlaces
import MainProof.LowerBound.NormalizedChainVolume.ExchangeModuli

public import MainProof.LowerBound.NormalizedChainVolume.ClassSumExchanges
import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.RapidAtPrincipalLevel

public import MainProof.LowerBound.NormalizedChainVolume.FirstFactorKernelBounds

public import MainProof.LowerBound.NormalizedChainVolume.FirstFactorBounds

public import KeyTheorems.ChainVolume.ComparisonOperators.OperatorHeight
import MainProof.Data.HermitianSpaces



import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus

public import MainProof.Data.CriticalPairs
public import MainProof.LowerBound.NormalizedChainVolume.LiftRankBounds
public import KeyTheorems.ChainVolume.ComparisonGeometry.ThirdExchangeRanks
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FamilyTransport
public import KeyTheorems.ChainVolume.ComparisonOperators.StageGluing
public import KeyTheorems.ChainVolume.ComparisonOperators.ProductsSpan
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.SparseThetaSums
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.ModelFunction
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData
public import MainProof.Data.Sizes.Ranks
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import MainProof.LowerBound.NormalizedChainVolume.ProductsSpan
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonGluingData
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonOrthogonality
public import NumberTheory.NumberFields.General.Algebra.ConjugateNormDivisibility
public import MainProof.LowerBound.NormalizedChainVolume.ClassNumberBounds
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinateIntegrality
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonOperatorMaps

/-!
# Comparison operators for the normalized chain volume

The operators use a single family of short bases and the same gluing
lattices at every twist.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil
open ThetaLift.Rows Rows

@[expose] public section

open GoodTwists

open ChainVolume

open ThetaLift

open GoodTwists.Selmer Selmer

open Exchange

open ThetaLift.Rows Rows

namespace AdmissibleData

open AutChar Finset Module Real Submodule LevelPlaces.LevelForm
open UnitaryGroups NumberField ComplexConjugate Matrix Function DescentPair Rows
  LinearMap Space _root_.Exchange GoodTwists.Selmer _root_.Selmer
open scoped ComplexOrder NumberFields.HasFiniteType

variable {P : Parameters} {D : AdmissibleData P}

/-- A lift index gives a nonzero tame-character power with the chosen support. -/
private lemma chiMLocal_zpow_liftIndex_ne_one_iff_isChosen (j : D.LiftIndex) (w : FinPlace D.E) :
    (D.chiMLocal ^ ((j : ℕ) : ℤ)) w ≠ 1 ↔ D.IsChosen w := by
  refine D.chiMLocal_zpow_ne_one_iff_isChosen _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt j.2.1)) ?_ w
  simpa only [Int.natAbs_natCast] using
    j.2.2.trans (Nat.le_mul_of_pos_left D.m (by decide : 0 < (8 : ℕ)))

section CarrierTrace

open DiscreteSeries SchurModule ThetaLift.Rows

/-- A good source form is rapidly decreasing at every multiple of the chosen level. -/
private lemma goodForm_mem_rapidAtDivisor (j : D.LiftIndex) (F : D.GoodForm (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by
  obtain ⟨⟨⟨f, hf_form⟩, hf_principal⟩, -⟩ := F
  exact ThetaLift.Rows.mem_rapidOfLevel_of_isCuspKernel D.isCuspKernel_typeKernel_paramW hf_form
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (Space.mem_levelSpace_formRep_iff.1 hf_principal)
    (fun ⟨_, _, hw, _⟩ ↦ hw) ha

/-- The conjugate of a good source form is adelically holomorphic. -/
private lemma star_goodForm_isAdelicHol (j : D.LiftIndex) (F : D.GoodForm (D.spaceW j)) :
    ThetaLift.Rows.IsAdelicHol (orderW j) (conjHolomorphicWeight j)
      (star (F : UnitaryGroups.G D.E (D.signsW j) → ℂ)) := by
  have fit := D.fitsParams_descentPair .one j
  let : Module.Finite ℂ ((untwistedDescentPair j).PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (D.spaceW j)))
  exact fit.isAdelicHol_star_principalForm 1
    (Fintype.two_mul_card_lt_card_sum_fin D.card_rowIndex_lt_blockLength)
    (.inr ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 1 true))
    F.val

/-- The second carrier index has room for two copies of the source rows. -/
private lemma twice_card_rowIndex_lt_secondFactorIndex : 2 * Fintype.card D.RowIndex <
      Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) := by
  have h_rows : 9 * D.m + 3 ≤ D.r := by
    simpa only [D.card_rowIndex] using D.nine_mul_m_add_three_le_card_rowIndex
  rw [D.card_rowIndex, Fintype.card_sum, D.card_rowIndex, Fintype.card_fin, D.t_eq_five_mul_r]
  omega

/-- The standard block has room for the carrier rows. -/
private lemma eleven_mul_length_add_one_le_blockLength : 11 * D.m + 1 ≤ D.t := by
  have hmk := D.hundred_mul_m_le_k
  have hkr := D.k_le_r
  have hrt := D.r_add_six_le_t
  omega

/-- The determinant index and the first-factor character recover the standard lift weight. -/
private lemma carrierDetIndex_add_characterWeight (j : D.LiftIndex) (τ : D.Φ) :
      Fintype.card (Exchange.DetIndex
        (fun h : Fin (D.posRank j) ↦ SchurModule.positiveColumnCounts
          (SchurModule.targetParameterAt D.k (D.weight τ) D.halfGap)
          ((D.t : ℤ) / 2 - SchurModule.liftWeightAt (D.weight τ) D.halfGap j) h)
        D.reducedHalfGap) + Exchange.firstFactorCharExp D.t D.k j = D.liftWeight 0 τ + j * D.gap := by
  rw [← D.liftWeight_add 0, Nat.zero_add]
  exact Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
    (k := D.k) (t := D.t) (gap := D.halfGap) (j := j) (weight := D.weight τ)
    D.k_pos j.2.1 D.k_even D.k_add_t_add_one_le_halfGap

/-- Multiplying a good source form by a carrier trace is rapidly decreasing at the squared level. -/
private lemma goodForm_mul_carrierTrace_mem_rapid (j : D.LiftIndex) (F : D.GoodForm (D.spaceW j))
    (bases : Exchange.ShortRowBases D.m D.piM) (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) :
      (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) * traceDatumCarrierPeriod (bases := bases) j i ∈
        ThetaLift.Rows.rapidOfLevel (D.spaceW j) (D.piM ^ 2) := by
  exact Exchange.mul_carrierIntegral_mem_rapidOfLevel_of_targetParameter
    (gap := D.gap) D.basisNumber (D.spaceW j) D.k_pos D.k_le_r j.2.1 j.2.2 D.r_add_one
    D.m_even D.k_even D.t_odd (eleven_mul_length_add_one_le_blockLength (D := D)) D.weight (D.liftWeight 0)
    (carrierDetIndex_add_characterWeight j)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (chiMLocal_zpow_liftIndex_ne_one_iff_isChosen j)
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le) 1 i.matrix i.rowChoice.rows
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) i.rowChoice.classRep
    (D.ideal_untwistedModulus_eq_span (c := 2)) (F : UnitaryGroups.G D.E (D.signsW j) → ℂ)
    (goodForm_mem_rapidAtDivisor j F (dvd_pow_self D.piM two_ne_zero))

/-- A carrier trace has the difference weight needed for the staircase pairing. -/
private lemma carrierTrace_isAdelicHol (j : D.LiftIndex)
    (bases : Exchange.ShortRowBases D.m D.piM) (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) :
      ThetaLift.Rows.IsAdelicHol (orderW j) (conjHolomorphicWeight j - kernelWeight j)
        (traceDatumCarrierPeriod (bases := bases) j i) := by
  have fit := D.fitsParams_descentPair .one j
  have h_result := Exchange.isAdelicHol_carrierIntegral_of_targetParameter
    (gap := D.gap) D.basisNumber (D.spaceW j) D.k_pos D.k_le_r j.2.1 j.2.2 D.r_add_one
    D.m_even D.k_even D.t_odd (eleven_mul_length_add_one_le_blockLength (D := D)) D.weight (D.liftWeight 0)
    (carrierDetIndex_add_characterWeight j)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (chiMLocal_zpow_liftIndex_ne_one_iff_isChosen j)
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le) 1 i.matrix i.rowChoice.rows
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) i.rowChoice.classRep
    (l := D.paramW 1) (isPosFirstOrder_orderW (j := j))
    (fun _ _ ↦ fit.param_lt_of_positiveFirstOrder_lt 1)
    (fit.paramsCorrespond 1).hasGap_left.injective (fit.numbering_eq 1)
    fit.colsPlus_eq_zero
  unfold traceDatumCarrierPeriod Exchange.carrierTracePeriodAtChoice Exchange.carrierTracePeriod
  simpa only [Pi.sub_def, conjHolomorphicWeight_eq_add_kernelWeight, add_sub_cancel_right,
    ← D.liftWeight_add 0, Nat.zero_add] using! h_result

/-- Orthogonality to all carrier trace pairings implies that the source good form vanishes. -/
private lemma eq_zero_of_orthogonal_carrierTrace
    (j : D.LiftIndex) (bases : Exchange.ShortRowBases D.m D.piM) (F : D.GoodForm (D.spaceW j))
    (h_orth : ∀ (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM
        (D.untwistedModulus 2)) (ζ : Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM →
        WeylIndexFamily (fun _ : D.Φ ↦ Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)
          (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : UnitaryGroups.G D.E (D.signsW j), (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) g *
        traceDatumCarrierPeriod (bases := bases) j i g * kernelClassPairing
          (fun g c ↦ (untwistedDescentPair j).secondFactorKernel
            (WeilData.upsilonU1 ^ (D.m / 2 - j : ℤ)) .inl g c.out) ζ g ∂(D.spaceW j).quotMeasure = 0) :
    F = 0 := by
  let rowForm (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ := F.1.1.1 g
  -- Suppose `F ≠ 0`. The peaks of `conj F` lie away from the cusp, where a combination of the
  -- `F_i` is close to a fixed `F₀`. Then `norm_apply_one_le_of_forall_isPeak` makes `F₀ 1` too
  -- small.
  have h_rank : Fintype.card D.RowIndex ≤ D.t := D.card_rowIndex_lt_blockLength.le
  obtain ⟨F₀, C, error, h_coefficient_ne, h_coefficient_bound, h_error, h_period_approx⟩ :=
    exists_uniformCarrierPeriodApproximation (j := j) bases h_rank
  suffices h_zero : rowForm = 0 from
    Subtype.ext (Subtype.ext (Subtype.ext h_zero))
  -- `conj F` has level `M √(-d)`, so its peaks are not deep in a cusp.
  have F_level : star rowForm ∈
      ThetaLift.Rows.rapidOfLevel (D.spaceW j) (D.M * P.sqrtNegDInE D.towerExp) :=
    ThetaLift.Rows.star_mem_rapidOfLevel
      (goodForm_mem_rapidAtDivisor j F (.mul_right ⟨_, D.piM_mul_star.symm⟩ _))
  have fit := D.fitsParams_descentPair .one j
  let degreeBound : D.Φ → ℕ := fun _ ↦ 2 * ⌊5 * D.b⌋₊ + Fintype.card D.RowIndex
  have hL (τ : D.Φ) (i : D.RowIndex) :
      |2 * conjHolomorphicWeight j τ i + DiscreteSeries.twoRho (-orderW j) ⊤ i| ≤ degreeBound τ :=
    DiscreteSeries.abs_two_mul_add_twoRho_le_of_abs_le (orderW j) (conjHolomorphicWeight j τ) i
      (abs_conjHolomorphicWeight_le j τ i)
  exact DiscreteSeries.eq_zero_of_orthogonal_staircase_class_pairing
    (D.spaceW j) (A := 5 * D.b) (t := D.t) (A' := D.b ^ 23) h_rank
    ⟨isPosFirstOrder_orderW, isKDominant_conjHolomorphicWeight j, hasHolGap_conjHolomorphicWeight j⟩
    hL (paramW_lt_of_orderW_lt 1)
    (fit.paramsCorrespond 1).hasGap_left.injective (fit.numbering_eq 1)
    (abs_conjHolomorphicWeight_le j) (by linarith [(D.lt_of_hasLogBound : 10 < D.b)])
    D.le_of_hasLogBound (by simp [P.star_sqrtNegDInE])
    (by simpa [NeZero.pos] using D.le_of_hasLogBound) fit.colsMinus_eq_zero
    (D.untwistedModulus 2) (D.ideal_untwistedModulus_eq_span (c := 2))
    ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 2 false)
    (WeilData.hasWeight_upsilonU1_pow (Exchange.negCount (D.signsW j)))
    (WeilData.hasWeight_upsilonU1_zpow (D.m / 2 - j)) (twice_card_rowIndex_lt_secondFactorIndex (D := D)) .inl
    rowForm (traceDatumCarrierPeriod (bases := bases) j) F_level
    (star_goodForm_isAdelicHol j F)
    (goodForm_mul_carrierTrace_mem_rapid j F bases) h_coefficient_ne h_coefficient_bound h_error
    ⟨isPosFirstOrder_orderW, isKDominant_kernelWeight j, hasHolGap_kernelWeight j⟩
    (carrierTrace_isAdelicHol j bases) h_orth h_period_approx

end CarrierTrace

open NumberField in
/-- The logarithmic allowance for the squared gluing scale at a standard lift stage. -/
noncomputable abbrev comparisonGluingScaleLogBound (D : AdmissibleData P) (j : D.LiftIndex) : ℝ :=
  Exchange.gluingScaleLogBound D.E D.RowIndex D.m j D.reducedHalfGap D.M D.chosenGroupOrder
    (Exchange.gluingDenominatorExponentBound (Fintype.card (InfinitePlace D.E)) D.m
      (D.natB + D.offWeight + D.gap + D.m * D.gap) D.t D.gap)
    (2 * Core.numInfPlaces D.E) D.b

/-- At each lift stage, the squared gluing scale fits the carrier logarithmic bound. -/
lemma comparisonGluingScaleLogBound_le_carrierArchLogBound (j : D.LiftIndex) :
    D.comparisonGluingScaleLogBound j ≤ ThetaLift.carrierArchLogBound D.f D.m D.b D.logB := by
  let T := ThetaLift.carrierArchLogBound D.f D.m D.b D.logB
  let e := Exchange.gluingDenominatorExponentBound (Fintype.card (InfinitePlace D.E)) D.m
    (D.natB + D.offWeight + D.gap + D.m * D.gap) D.t D.gap
  let a : ℝ := Fintype.card (Exchange.CarrierIndex D.m) *
    (Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j) *
      ((↑(2 * Core.numInfPlaces D.E : ℕ) : ℝ) * (2 * log D.M)))
  let c : ℝ := Fintype.card (InfinitePlace D.E) *
    (D.halfGap * ((2 * D.m : ℕ) * (Fintype.card (Exchange.FlatIndex D.m) : ℝ)))
  have h_round : 2 * (e * log D.M) + (D.b + 2 * (a + (D.b + c) + D.b +
      (D.b + log D.chosenGroupOrder))) ≤ T := by
    simpa [T, ThetaLift.carrierArchLogBound, e, Exchange.gluingDenominatorExponentBound,
      a, c, Nat.mul_add, D.t_eq_five_mul_r,
      Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex, add_assoc]
      using D.le_of_hasLogBound
  exact (Exchange.gluingScaleLogBound_le_of_rows_le D.E D.RowIndex
    (Nat.sub_le D.halfGap ((D.t + 1) / 2))).trans h_round

/-- The frame costs at most one quarter of the carrier logarithmic bound. -/
lemma comparisonFrameArchLogBound_le_carrierArchLogBound_div_four (D : AdmissibleData P) :
    comparisonFrameArchLogBound (Fintype.card (InfinitePlace D.E)) D.t D.gap ≤
      ThetaLift.carrierArchLogBound D.f D.m D.b D.logB / 4 := by
  simpa [comparisonFrameArchLogBound, ThetaLift.carrierArchLogBound] using D.le_of_hasLogBound

/-- The comparison allowance at one stage is the sum used by the glued product family. -/
noncomputable abbrev comparisonStageArchLogBound (D : AdmissibleData P) (j : D.LiftIndex) : ℝ :=
  ThetaLift.comparisonStageArchLogBound (D.comparisonGluingScaleLogBound j)
    (ThetaLift.carrierArchLogBound D.f D.m D.b D.logB)
    (comparisonFrameArchLogBound (Fintype.card (InfinitePlace D.E)) D.t D.gap)

/-- Sum the exact comparison allowances over the lift stages. -/
noncomputable abbrev chainComparisonArchLogBound (D : AdmissibleData P) : ℝ :=
  ∑ j : D.LiftIndex, D.comparisonStageArchLogBound j

/-- The second-factor index has at most `t` elements. -/
private lemma card_secondFactorIndex_le_t :
    Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ D.t :=
  Exchange.card_secondFactorIndex_le D.card_rowIndex.le (by rw [D.card_rowIndex, D.t_eq_five_mul_r]; omega)

/-- The flat row index has size at most twice the final rank. -/
private lemma card_flatIndex_le_two_mul_finalRank :
    Fintype.card (Exchange.FlatIndex D.m) ≤ 2 * D.n D.m := by
  simp only [Exchange.FlatIndex, Fintype.card_fin]
  have h_rank : 6 * D.r ≤ D.n D.m := D.nat_le_of_hasLogBound
  have h_stage : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
  have h_k := D.k_le_r
  omega

/-- The second-factor index has size at most twice the final rank. -/
private lemma card_secondFactorIndex_le_two_mul_finalRank :
    Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ 2 * D.n D.m := by
  have h := (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m)
  refine (card_secondFactorIndex_le_t (D := D)).trans ?_
  rw [D.t_eq_five_mul_r]
  omega

open NumberField in
/-- The positive column sizes of the untwisted comparison pair have the standard sum bound. -/
private lemma comparison_sum_colsPlus_le (j : D.LiftIndex) (τ : InfinitePlace D.E) :
    ∑ i ∈ Finset.range (Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j)),
      (untwistedDescentPair j).colsPlus τ i ≤ D.natB + D.offWeight + D.gap + D.m * D.gap :=
  (card_detIndex_eq_sum j τ) ▸ card_detIndex_le j τ

open NumberField in
/-- Each negative column size of the untwisted comparison pair is at most the weight gap. -/
private lemma comparison_colsMinus_le (j : D.LiftIndex) (τ : InfinitePlace D.E) (i : ℕ) :
    (untwistedDescentPair j).colsMinus τ i ≤ D.gap :=
  SchurModule.negativeColumnCount_targetParameterAt_le D.k_pos
    (D.weight τ) D.halfGap D.t j.property.1 (D.r - i)

/-- The square of the level generator belongs to the level of the untwisted comparison pair. -/
private lemma piM_sq_mem_untwistedDescentPair_levelModulus (j : D.LiftIndex) :
    D.piM ^ 2 ∈ ((D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).levelModulus 2).ideal := by
  with_unfolding_all
    exact D.ideal_untwistedModulus_eq_span.ge (by simp)

/-- Six times the row rank is at most the final rank. -/
private lemma six_mul_card_rowIndex_le_finalRank : 6 * Fintype.card D.RowIndex ≤ D.n D.m := by
  simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m)

/-- The row and tail index has size at most twice the final rank. -/
private lemma card_rowIndex_sum_fin_le_two_mul_finalRank : Fintype.card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m :=
  (Exchange.card_rowIndex_sum_fin_le (R := D.RowIndex)
    (by simpa only [D.card_rowIndex] using D.t_eq_five_mul_r)
    six_mul_card_rowIndex_le_finalRank).trans (by omega)

/-- The first-factor index has size at most twice the final rank. -/
private lemma card_firstFactorIndex_le_two_mul_finalRank (j : D.LiftIndex) :
    Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j) ≤ 2 * D.n D.m := by
  have h_extra : 9 * D.m + 1 ≤ Fintype.card D.RowIndex := by
    rw [D.card_rowIndex]
    have h_rows := D.r_add_one
    have h_length : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
    omega
  have h_terminal := six_mul_card_rowIndex_le_finalRank (D := D)
  exact (Exchange.card_firstFactorIndex_le_twice_rowRank j.2.2 h_extra).trans (by omega)

open UnitaryGroups Space in
open scoped NumberFields.HasFiniteType in
/-- At the squared principal level, the class count is at most `exp b` in the relevant ranks. -/
private lemma card_stdClasses_principalLevel_piMSq_le_exp {u : Type} [Fintype u] [DecidableEq u]
    (hu : Fintype.card u ≤ 2 * D.n D.m) : Nat.card (StdClasses (principalLevel u (D.piM ^ 2))) ≤ exp D.b := by
  have h_level : principalLevel u ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) ≤
      principalLevel u (D.piM ^ 2) := principalLevel_le_of_dvd
        (NumberFields.pow_dvd_natCast_pow_of_mul_star_eq D.piM_mul_star 2)
  exact (D.card_stdClasses_le_exp_mul_log _ hu h_level).trans (exp_le_exp.2 D.le_of_hasLogBound)

open ThetaLift UnitaryGroups Space in
open scoped NumberFields.HasFiniteType in
/-- The classes of the untwisted target level are bounded by the squared principal-level budget. -/
private lemma card_stdClasses_comparisonLevel_le_exp (j : D.LiftIndex) :
    (Nat.card (StdClasses (untwistedDescentPair j).levelGroup) : ℝ) ≤ exp D.b :=
  (Nat.cast_le.2 (ThetaLift.DescentPair.card_stdClasses_levelGroup_le_of_mem_levelModulus
    (untwistedDescentPair j) (piM_sq_mem_untwistedDescentPair_levelModulus j))).trans
      (card_stdClasses_principalLevel_piMSq_le_exp card_rowIndex_sum_fin_le_two_mul_finalRank)

open ThetaLift UnitaryGroups Space Matrix in
open scoped NumberFields.HasFiniteType in
/-- At every residue matrix, the classes at the level fixing the gluing rows are bounded by the
squared principal-level budget in the first-factor rank. -/
private lemma card_stdClasses_comparisonRowFixingLevel_le_exp (j : D.LiftIndex)
    (s : Matrix (Exchange.CarrierIndex D.m) (Exchange.FirstFactorIndex D.RowIndex D.m j)
      (untwistedDescentPair j).chosenModulusSq.ResidueRing) :
    (Nat.card (StdClasses (rowFixingLevel (untwistedDescentPair j).toLevelPlaces
      ((D.comparisonCarrierSplitting j 1).stackOverGenScalar s) (D.comparisonCarrierSplitting j 1).fixedEmb)) : ℝ) ≤ exp D.b :=
  (Nat.cast_le.2 (ThetaLift.DescentPair.card_stdClasses_rowFixingLevel_le_of_mem_levelModulus
    (D.comparisonCarrierSplitting j 1) s (piM_sq_mem_untwistedDescentPair_levelModulus j))).trans
      (card_stdClasses_principalLevel_piMSq_le_exp (card_firstFactorIndex_le_two_mul_finalRank j))

/-- The comparison operator at a stage and twist, with the shared bases and gluing lattices. -/
noncomputable def comparisonOperatorAt
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) : Module.End ℂ (D.descentPair ϑ j).FormV :=
  (D.descentPair ϑ j).comparisonOperator (gluedClassProductMapAt bases j L ϑ)
    D.chosenGroupOrder (AdmissibleData.hookNumberMinus j)

private lemma goodLift_eq_thetaLiftAtPrincipalLevel (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (y : D.GoodForm (D.spaceW j)) :
    D.goodLift ϑ j y =
      (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) y.val := by
  change (D.descentPair ϑ j).thetaLiftAtPrincipalLevelOnStages D.m j
    (fun hj ↦ D.fitsParams_descentPair ϑ ⟨j, hj⟩) y.val = _
  rw [ThetaLift.DescentPair.thetaLiftAtPrincipalLevelOnStages, dite_eq_left j.property]

private lemma firstFactorChar_mul_eq_charV (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j *
      (WeilData.upsilonU1 ^ (D.m / 2 - j : ℤ) : AutChar D.E) = (D.descentPair ϑ j).charV :=
  Exchange.firstFactorChar_mul_upsilonU1_zpow_eq_rankTwist (n := D.RowIndex ⊕ Fin D.t)
    (D.liftChar ϑ j) j D.k_pos (by rw [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex])
    D.r_add_one D.m_even

private lemma firstFactorChar_hasWeight (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j).HasWeight
      (fun τ : D.Φ ↦ Exchange.firstFactorCharExp D.t D.k j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) :=
  (D.hasWeight_liftChar (ϑ := ϑ.toTameChar) (j := j)).mul_upsilonU1_pow
    (Exchange.firstFactorCharExp D.t D.k j)

/-- The class sum of the comparison kernel is the left side of the third exchange. -/
theorem kernelClassSum_firstFactorSeries_eq_thirdExchangeLeftSide
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N))
    (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
    (g : UnitaryGroups.G D.E (D.signsW j)) :
    kernelClassSum (D.descentPair ϑ j) (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
        ((D.comparisonCarrierSplitting j ϑ).stackOverGenScalar i.1)
        (D.comparisonCarrierSplitting j ϑ).fixedEmb
        (AdmissibleData.firstFactorSeries j ϑ bases i) g =
      Exchange.thirdExchangeLeftSide D.m j
          (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
          (D.twistModulus ϑ 2) (D.untwistedModulus 2)
          (ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
          (liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
          i.matrix (thirdExchangeKernel (bases := bases) ϑ j i g) := by
  let splitting := D.comparisonCarrierSplitting j ϑ
  let w := splitting.stackOverGenScalar i.1
  have hw := splitting.fromCols_one_zero_mul_stackOverGenScalar i.1
  have h_tame :=
    Exchange.isTameFor_twistedPower_levelModulus j ϑ (D.levelPlaces ϑ.toTameChar)
      D.range_chosenPlace Subtype.range_coe 2 D.chiM_hasWeight
      (chiMLocal_zpow_liftIndex_ne_one_iff_isChosen j)
  have h_a := Exchange.isTameFor_mul_carrierChar_of_detCount D.m D.t D.k D.gap j h_tame D.chiZero_hasWeight
    (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ j)
    (fun τ ↦ by
      exact Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
        (k := D.k) (t := D.t) (gap := D.halfGap) (j := j) (weight := D.weight τ)
        D.k_pos j.2.1 D.k_even D.k_add_t_add_one_le_halfGap)
  rw [← Exchange.firstFactorLiftChar_mul_upsilonU1_pow D.chiZero D.chiM ϑ.toTameChar D.m D.t D.k D.gap j] at h_a
  have h_class := Exchange.thirdExchangeLeftSide_eq_classSum_of_numberedRows
    (k := D.k) (t := D.t) (halfGap := D.halfGap)
    D.basisNumber D.r_add_one D.k_pos j.property.2 (D.spaceW j)
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
    (Exchange.firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j)
    (D.twistModulus ϑ 2) (D.untwistedModulus 2)
    (ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
    (Exchange.liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
    w i.matrix i.rowChoice.classRep D.weight (Exchange.RowChoice.rows i.rowChoice)
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) hw
    j.property.1 D.t_odd (posRank_lt_card_firstFactorIndex j) g
    (by convert h_a using 1)
  rw [Exchange.firstFactorLiftChar_mul_upsilonU1_pow D.chiZero D.chiM ϑ.toTameChar D.m D.t D.k D.gap j] at h_class
  exact h_class.symm

/-- The scaled adjoint period at the trivial twist is injective on good source forms. -/
theorem injective_scaledAdjoint_gluedClassProductMapAt
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (hL : ∀ s, (D.comparisonCarrierSplitting j (1 : ClassField.Twist D.E (D.M * D.N))).IsGlued s (L s)) (c : ℂ)
    (h_trace : ∀ (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
      (g : UnitaryGroups.G D.E (D.signsW j)),
      c * kernelClassSum (D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j) (Exchange.firstFactorChar (D.liftChar (1 : ClassField.Twist D.E (D.M * D.N)) j) D.t D.k j)
        ((D.comparisonCarrierSplitting j (1 : ClassField.Twist D.E (D.M * D.N))).stackOverGenScalar i.1)
        (D.comparisonCarrierSplitting j (1 : ClassField.Twist D.E (D.M * D.N))).fixedEmb
        (AdmissibleData.firstFactorSeries j (1 : ClassField.Twist D.E (D.M * D.N)) bases i) g =
          traceDatumCarrierPeriod (bases := bases) j i g) :
    Function.Injective (c • (gluedClassProductMapAt bases j L (1 : ClassField.Twist D.E (D.M * D.N))).adjoint ∘ₗ
      D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j) := by
  let I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)
  let J := Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM
  let V := D.comparisonCarrierSplitting j (1 : ClassField.Twist D.E (D.M * D.N))
  let glued := AdmissibleData.glueLattice j (1 : ClassField.Twist D.E (D.M * D.N)) L
  let x (q : J) := q.out
  have h_glued (i : I) : V.IsGlued i.1 (glued i) := { hL i.1 with }
  have h_cusp : IsCuspKernel D.halfGap (FormKernel.ofHC D.paramW (D.signsW j)) :=
    D.isCuspKernel_typeKernel_paramW
  have h_scale : leftSideSeriesScale j ≠ 0 := by
    exact Exchange.leftSideSeriesScaleAt_ne_zero (n := D.RowIndex)
      P D.towerExp D.m j (stackedMinorDegree j) (pow_ne_zero 2 (NeZero.ne D.M))
      (NeZero.ne D.chosenGroupOrder) (stackedMinorDenominator_pos j).ne'
  have h := V.injective_scaledAdjoint_classProductMap_comp_thetaLift
    ((D.M : ℝ) ^ V.denominatorExponent)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D.M)))
    (fun i : I ↦ i.1) glued (fun i ↦ (h_glued i).toHasBlockNormalisation)
    (firstFactorChar_mul_eq_charV j (1 : ClassField.Twist D.E (D.M * D.N))) (firstFactorChar_hasWeight j (1 : ClassField.Twist D.E (D.M * D.N)))
    (WeilData.hasWeight_upsilonU1_zpow _) (fun _ _ ↦ rfl) x
    (AdmissibleData.firstFactorSeries j (1 : ClassField.Twist D.E (D.M * D.N)) bases) (D.fitsParams_descentPair .one j)
    h_cusp (D.GoodForm (D.spaceW j))
    c (leftSideSeriesScale j) h_scale
    (traceDatumCarrierPeriod (bases := bases) j) h_trace
    (eq_zero_of_orthogonal_carrierTrace j bases)
  have h_eq : c • (gluedClassProductMapAt bases j L (1 : ClassField.Twist D.E (D.M * D.N))).adjoint ∘ₗ
      D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j =
      c • (gluedClassProductMapAt bases j L (1 : ClassField.Twist D.E (D.M * D.N))).adjoint ∘ₗ (D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).thetaLiftAtPrincipalLevel
        (D.fitsParams_descentPair .one j) ∘ₗ (D.GoodForm (D.spaceW j)).subtype :=
    LinearMap.ext fun y ↦ congrArg (fun z ↦ c • (gluedClassProductMapAt bases j L (1 : ClassField.Twist D.E (D.M * D.N))).adjoint z)
      (goodLift_eq_thetaLiftAtPrincipalLevel j (1 : ClassField.Twist D.E (D.M * D.N)) y)
  rw [h_eq]
  simp only [gluedClassProductMapAt, Complex.ofReal_pow, Complex.ofReal_natCast] at h ⊢
  apply h

/-- At each twist, the scaled adjoint pairing is the carrier trace integral. -/
theorem mul_inner_adjoint_gluedClassProductMapAt_eq_carrierTraceIntegral
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (hL : ∀ s, (D.comparisonCarrierSplitting j 1).IsGlued s (L s))
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (c : ℂ)
    (h_trace : ∀ (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
      (g : UnitaryGroups.G D.E (D.signsW j)),
      c * kernelClassSum (D.descentPair ϑ j) (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
        ((D.comparisonCarrierSplitting j ϑ).stackOverGenScalar i.1)
        (D.comparisonCarrierSplitting j ϑ).fixedEmb
        (AdmissibleData.firstFactorSeries j ϑ bases i) g =
          traceDatumCarrierPeriod (bases := bases) j i g)
    (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    c * inner ℂ ζ ((gluedClassProductMapAt bases j L ϑ).adjoint (D.goodLift ϑ j y)) =
      carrierTraceIntegral bases j L y ζ := by
  let I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)
  let J := Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM
  let V (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.comparisonCarrierSplitting j ϑ
  let glued := AdmissibleData.glueLattice j ϑ L
  let x (q : J) := q.out
  have h_glued (i : I) : (V ϑ).IsGlued i.1 (glued i) := { hL i.1 with }
  have h_cusp : IsCuspKernel D.halfGap (FormKernel.ofHC D.paramW (D.signsW j)) :=
    D.isCuspKernel_typeKernel_paramW
  have h_integral := (V ϑ).mul_inner_adjoint_scaledSumOfClassMaps_thetaLift_of_kernelClassSum_eq
    ((D.M : ℝ) ^ (V 1).denominatorExponent) (fun i : I ↦ i.1)
    glued (fun i ↦ (h_glued i).toHasBlockNormalisation)
    (firstFactorChar_mul_eq_charV j ϑ) (firstFactorChar_hasWeight j ϑ)
    (WeilData.hasWeight_upsilonU1_zpow _) (fun _ _ ↦ rfl) x
    (AdmissibleData.firstFactorSeries j ϑ bases) ζ (D.fitsParams_descentPair ϑ j) y.val
    h_cusp c (leftSideSeriesScale j)
    (traceDatumCarrierPeriod (bases := bases) j) h_trace
  rw [goodLift_eq_thetaLiftAtPrincipalLevel j ϑ y]
  simp only [carrierTraceIntegral, DividedSplitting.gluingPeriodFactor, Complex.ofReal_pow, Complex.ofReal_natCast,
    mul_assoc] at h_integral ⊢
  convert h_integral using 1 <;> rfl

/-- The comparison operators from the shared bases and gluing lattices have the
orthogonality, period and archimedean bounds used in the normalized volume. -/
theorem isComparisonOperatorFamily_comparisonOperatorAt
    (bases : Exchange.ShortRowBases D.m D.piM)
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases)
    (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (hL : ∀ s, (D.comparisonCarrierSplitting j 1).IsGlued s (L s))
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) :
    IsComparisonOperatorFamily (𝒯 := ClassField.Twist D.E (D.M * D.N))
      (fun ϑ ↦ D.descentPair ϑ j) (fun ϑ ↦ D.goodLift ϑ j) (comparisonOperatorAt bases j L)
      1 (heckeValueProd j) (fun _ ↦ D.e₀) (D.comparisonStageArchLogBound j)
      (fun ϑ p ↦ p.Coprime ϑ.normQ) := by
  let comparisonProperties (logBound : ℝ) : Prop :=
    IsComparisonOperatorFamily (𝒯 := ClassField.Twist D.E (D.M * D.N))
      (fun ϑ ↦ D.descentPair ϑ j) (fun ϑ ↦ D.goodLift ϑ j) (comparisonOperatorAt bases j L)
      1 (heckeValueProd j) (fun _ ↦ D.e₀) logBound (fun ϑ p ↦ p.Coprime ϑ.normQ)
  let T := ThetaLift.carrierArchLogBound D.f D.m D.b D.logB
  let S := D.comparisonGluingScaleLogBound j
  obtain ⟨h_card, h_large, h_t_rank⟩ := Exchange.thirdExchange_rank_bounds
    (R := D.RowIndex) (m := D.m) (k := D.k) (j := j) (tail := D.t)
    (by rw [D.card_rowIndex]; exact D.r_add_one) (Nat.lt_of_lt_of_le j.2.1 j.2.2) j.2.2
    D.m_even D.k_even
    ((Nat.mul_le_mul_right D.m (by decide : 11 ≤ 100)).trans D.hundred_mul_m_le_k)
    (D.k_le_r.trans_lt (by have h := D.r_add_six_le_t; omega))
  obtain ⟨C, c, h_exchange⟩ := Exchange.exists_mul_thirdExchangeLeftSide_eq_carrierIntegral
    (extra := D.reducedHalfGap) (t := D.t) (gap := D.gap) D.basisNumber (D.spaceW j)
    D.k_pos D.k_le_r j.2.2 (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
    D.m_even D.t_odd h_t_rank h_card h_large (untwistedDescentPair j).colsPlus (D.liftWeight 0)
    (fun τ ↦ by
      rw [← D.liftWeight_add 0, Nat.zero_add]
      exact Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
        (k := D.k) (t := D.t) (gap := D.halfGap) (j := j) (weight := D.weight τ)
        D.k_pos j.2.1 D.k_even D.k_add_t_add_one_le_halfGap)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (chiMLocal_zpow_liftIndex_ne_one_iff_isChosen j)
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le)
  have hc (ϑ : ClassField.Twist D.E (D.M * D.N)) :
      ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
      ∀ (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
        (g : UnitaryGroups.G D.E (D.signsW j)),
        c ϑ * Exchange.thirdExchangeLeftSide D.m j
          (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
          (D.twistModulus ϑ 2) (D.untwistedModulus 2)
          (ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
          (liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
          i.matrix (thirdExchangeKernel (bases := bases) ϑ j i g) =
          traceDatumCarrierPeriod (bases := bases) j i g := by
    refine ⟨?_, fun i g ↦ ?_⟩
    · have h_norm := (h_exchange ϑ).1
      dsimp only at h_norm
      conv at h_norm =>
        rhs
        rw [places_twistModulus]
      exact h_norm
    · exact (h_exchange ϑ).2 i.matrix i.rowChoice.rows
        (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) g i.rowChoice.classRep
  have h_trace (ϑ : ClassField.Twist D.E (D.M * D.N))
      (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))
      (g : UnitaryGroups.G D.E (D.signsW j)) :
      c ϑ * kernelClassSum (D.descentPair ϑ j) (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
        ((D.comparisonCarrierSplitting j ϑ).stackOverGenScalar i.1)
        (D.comparisonCarrierSplitting j ϑ).fixedEmb
        (AdmissibleData.firstFactorSeries j ϑ bases i) g =
          traceDatumCarrierPeriod (bases := bases) j i g := by
    rw [kernelClassSum_firstFactorSeries_eq_thirdExchangeLeftSide bases j ϑ i g]
    exact (hc ϑ).2 i g
  let I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)
  let J := Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM
  let O (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.descentPair ϑ j
  let V (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.comparisonCarrierSplitting j ϑ
  let glued (ϑ : ClassField.Twist D.E (D.M * D.N)) := AdmissibleData.glueLattice j ϑ L
  let x (q : J) := q.out
  have h_glued (ϑ : ClassField.Twist D.E (D.M * D.N)) (i : I) :
      (V ϑ).IsGlued i.1 (glued ϑ i) := { hL i.1 with }
  let period := c 1 • (gluedClassProductMapAt bases j L 1).adjoint ∘ₗ
    D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j
  have h_period : Function.Injective period :=
    injective_scaledAdjoint_gluedClassProductMapAt bases j L hL (c 1) (h_trace 1)
  have h_integral_at (ϑ : ClassField.Twist D.E (D.M * D.N))
      (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
      c ϑ * inner ℂ ζ ((gluedClassProductMapAt bases j L ϑ).adjoint (D.goodLift ϑ j y)) =
        carrierTraceIntegral bases j L y ζ :=
    mul_inner_adjoint_gluedClassProductMapAt_eq_carrierTraceIntegral bases j L hL ϑ (c ϑ) (h_trace ϑ) y ζ
  have h_reference (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
      inner ℂ ζ (period y) = carrierTraceIntegral bases j L y ζ := by
    simpa only [period, LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right]
      using h_integral_at 1 y ζ
  have h_all : comparisonProperties (D.comparisonStageArchLogBound j) := by
    dsimp only [comparisonProperties, comparisonOperatorAt, gluedClassProductMapAt]
    refine ThetaLift.DescentPair.isComparisonOperatorFamily_of_gluedProductFamily
      (E := D.E) (r := D.RowIndex) (n := D.RowIndex ⊕ Fin D.t)
      (N := Exchange.FirstFactorIndex D.RowIndex D.m j)
      (m := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (a := Exchange.CarrierIndex D.m)
      (I := I) (J := J) (P := ClassField.Twist D.E (D.M * D.N)) (W := D.ChosenPlace 0)
      (X := D.GoodForm (D.spaceW j)) (U := FormTuple j)
      O Function.Embedding.inl V (fun _ (i : I) ↦ i.1) glued x
      (fun ϑ ↦ AdmissibleData.firstFactor (bases := bases) j ϑ) (M := D.M) 1
      (A := D.chosenGroupOrder) (rank := D.t) (gap := D.gap) (q := D.levelPrime 0)
      (b := D.b) (S := S) (T := T) ?hA (fun ϑ p ↦ p.Coprime ϑ.normQ)
      (fun ϑ ↦ D.goodLift ϑ j) ?h_source (fun _ ↦ D.e₀) ?h_lattice ?h_carrier
      (fun _ ↦ LinearIsometryEquiv.refl ℂ (FormTuple j)) period (H := AdmissibleData.hookNumberMinus j) ?h_hook
      (c := c) (value := heckeValueProd j) (C := C)
      ?h_period ?h_value₀ ?h_norm ?h_orth ?h_second ?h_columns ?h_outer ?h_inner ?h_stabilizer ?h_scale
      (fun _ w ↦ ⟨0, w⟩) ?h_family ?h_firstSize ?hM
    case hA => exact NeZero.pos D.chosenGroupOrder
    case h_source => exact h_source
    case h_lattice => exact h_glued
    case h_carrier =>
      intro ϑ i h
      exact ⟨fun p _ ι hp ↦
        let _ : PadicPlace p := ι
        weylGauge_firstFactor_le_one bases h_bases j ϑ i h p hp,
        fun ht σ ↦ weylNormSq_firstFactor_le_exp_carrierArchLogBound
          bases h_bases j ϑ i h (by rw [ht]; rfl) σ⟩
    case h_hook => exact fun _ ↦ rfl
    case h_period =>
      intro ϑ
      refine LinearMap.IsScaledAdjointPeriod.comp_refl
        (LinearMap.IsScaledAdjointPeriod.of_inner_eq h_period fun y ζ ↦ ?_)
      exact (h_integral_at ϑ y ζ).trans (h_reference y ζ).symm
    case h_value₀ => exact heckeValueProd_ne_zero j 1
    case h_norm => exact fun ϑ ↦ (eq_div_iff (heckeValueProd_ne_zero j ϑ)).1 (hc ϑ).1
    case h_orth =>
      intro ϑ v
      exact gluedClassProductMapAt_isOrthogonalToFalseLifts bases j L ϑ v (period v)
        (h_reference v)
    case h_second => exact card_secondFactorIndex_le_t
    case h_columns => exact comparison_colsMinus_le j
    case h_outer => exact card_stdClasses_comparisonLevel_le_exp j
    case h_inner => exact fun i ↦ card_stdClasses_comparisonRowFixingLevel_le_exp j i.1
    case h_stabilizer =>
      exact fun ϑ ↦ D.card_classAut_dvd_chosenGroupOrder card_rowIndex_sum_fin_le_two_mul_finalRank levelOf_le_stdLevel
    case h_scale =>
      rw [← Nat.card_eq_fintype_card]
      exact Exchange.pow_denominatorExponent_sq_mul_le_exp_of_column_bounds (D.comparisonCarrierSplitting j 1)
        (Nat.one_le_cast.2 (NeZero.one_le (n := D.M))) NeZero.one_le
        (cast_levelNorm_pow_mem_untwistedModulus 2) (comparison_sum_colsPlus_le j)
        (comparison_colsMinus_le j) card_secondFactorIndex_le_t
        (card_stdClasses_principalLevel_piMSq_le_exp card_flatIndex_le_two_mul_finalRank)
        (card_stdClasses_principalLevel_piMSq_le_exp card_secondFactorIndex_le_two_mul_finalRank)
    case h_family =>
      exact fun _ ↦ chosenPlaces_isCommonResidueCardSubfamily (D := D) 0
    case h_firstSize =>
      exact D.two_mul_rank_sq_lt_firstLevelPrime (card_firstFactorIndex_le_two_mul_finalRank j)
    case hM =>
      have h_mem : (D.M : RingOfIntegers D.E) ∈ (D.untwistedModulus 1).ideal := by
        simpa only [pow_one] using cast_levelNorm_pow_mem_untwistedModulus (D := D) 1
      exact fun _ ↦ h_mem
  exact h_all

end AdmissibleData

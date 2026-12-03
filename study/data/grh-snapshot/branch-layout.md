# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### New.Data.mul_totalRemainder_le_of_short_target_family：`New.Data.mul_totalRemainder_le_of_short_target_family`（1390）

- `New.Data.mul_totalRemainder_le_of_short_target_family` ［1390］ ｛MainInequality.Application.VolumeProductFormula｝
  - `New.Data.exists_normalizedChainVolume_at_goodTwists` ［528］ ｛LowerBound.TheoremC｝
    - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` ［80］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.ProductsSpan｝
      - `New.Data.carrierCoefficientIntegral_spec` ［20］ ｛LowerBound.ComparisonOperators.ProductsSpan｝
        - （小さい子 15、計 19 宣言）
      - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛LowerBound.ComparisonOperators.ThetaKernelIsolation｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 40、計 51 宣言）
    - `New.Data.mainPairTestCoefficient_spec` ［78］ ｛LowerBound.HeckeValues.TestFormPairings｝
      - `New.Data.sharpnessVacuumScale_spec` ［47］ ｛JetEstimates.Sharpness.AdmissibleData｝
        - `New.Data.sharpnessVacuumScale_spec_of_degreeConditions` → `New.Data.hasSharpnessCouplings_of_degreeConditions` → `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` ［36］ ｛JetEstimates.Sharpness.AdmissibleData ×3｝
          - `New.Data.partnerMinSum_le` ［7］ ｛NumberTheory.PrimeSums.NearPairs｝
            - （小さい子 5、計 6 宣言）
          - （小さい子 21、計 26 宣言）
        - `New.Data.sharpnessDegreeConditions_of_degreeInWeightInterval` → `New.Data.error_le_padicValNat_lossProduct` ［8］ ｛JetEstimates.Sharpness.AdmissibleData、NumberTheory.PrimeSums.NearPairs｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 2、計 2 宣言）
      - `New.Data.monomialKernelTestForm_spec` ［15］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 6、計 14 宣言）
      - `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le` → `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le_classBound` ［8］ ｛ThetaLift.PairLifts.AlgebraicPartJetBounds ×2｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 6、計 7 宣言）
    - `New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero` ［38］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
      - `New.Data.exists_inner_chain_eq` ［6］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
        - （小さい子 2、計 5 宣言）
      - `New.Data.det_rallisOnGood_eq` ［5］ ｛LowerBound.ChainDeterminants.RallisHeckeOperator｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 19、計 26 宣言）
    - `New.Rows.isIntegralAndSmall_firstFactor` → `New.Data.leftSideSeriesScale_spec` ［27］ ｛LowerBound.ComparisonOperators.FirstFactorPairings、LowerBound.CarrierForms.FirstFactorBounds｝
      - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛LowerBound.CarrierForms.FirstFactorKernelBounds｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 13、計 18 宣言）
    - `New.Data.norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` → `New.Data.norm_map_normalizedMainPairReciprocal_one_le` → `New.Data.norm_map_untwistedNormMultiplier_le` ［27］ ｛LowerBound.ChainVolumeBounds、LowerBound.HeckeValues.MainPairReciprocal、LowerBound.HeckeValues.UntwistedPairNorm｝
      - `New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` → `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` ［17］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2｝
        - `New.Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` → `New.Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` → `New.LValueData.map_pairLift` ［11］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2、ThetaLift.PairLifts.PairLiftGaloisEquivariance｝
          - （小さい子 4、計 5 宣言）
        - （小さい子 4、計 4 宣言）
      - （小さい子 5、計 5 宣言）
    - `New.Data.comparisonOp_isOrthogonalToFalseLifts` → `New.Rows.isOrthogonalToFalseLifts_glue_periodLift` → `New.Rows.thetaKernelPairing_adjoint_glue_eq_zero` → `New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` ［14］ ｛LowerBound.ComparisonOperators.OperatorHeight、LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluedFalseLiftPeriods ×2｝
      - （小さい子 3、計 8 宣言）
    - `New.Data.normSqAt_comparisonOp_le` ［14］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
      - `New.Rows.normSqAt_glue_le` ［6］ ｛LowerBound.ComparisonOperators.GluingMapBounds｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 4、計 7 宣言）
    - `New.Data.norm_padic_chainVolumeReciprocalAtVacuumPoint_le` ［12］ ｛LowerBound.ChainVolumeBounds｝
      - `New.Data.norm_padic_normalizedMainPairReciprocal_le` ［5］ ｛LowerBound.HeckeValues.MainPairReciprocal｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 5、計 6 宣言）
    - `New.Rows.twistFactor_mul_inner_adjoint_glue` → `New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral` ［11］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluingMap｝
      - （小さい子 4、計 7 宣言）
    - `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` ［8］ ｛LowerBound.CarrierForms.ClassSumExchanges｝
      - （小さい子 7、計 7 宣言）
    - `New.Data.chainVolumeReciprocalAtVacuumPoint_mul_volume` ［6］ ｛LowerBound.ChainVolumeBounds｝
      - （小さい子 2、計 5 宣言）
    - `New.Rows.splittingV` ［6］ ｛LowerBound.ComparisonOperators.GluingData｝
      - （小さい子 5、計 5 宣言）
    - `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` ［5］ ｛LowerBound.CarrierForms.ClassSumExchanges｝
      - （小さい子 3、計 4 宣言）
    - `New.Data.comparisonOp_mem_integralForm` ［5］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 180、計 196 宣言）
  - `New.Data.exists_spanningAuxiliaryForms_at_goodTwists` ［290］ ｛LowerBound.TheoremC｝
    - `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` ［84］ ｛LowerBound.AuxiliaryFormSpanning｝
      - `New.Data.dualPairing_eq_mul_lastPathPeriod` → `New.Data.integral_lowerChainUpTo_eq_lastPathPeriod` → `New.Data.HasPeterssonDiagonalPeriodFormula.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［17］ ｛LowerBound.AuxiliaryForms.LowerChainPairings ×2、LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.GridFirstColumns｝
        - （小さい子 4、計 9 宣言）
      - `New.Data.lastPathPeriodTermCount_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
        - （小さい子 5、計 6 宣言）
      - `New.Data.gridLevelForm_eq_map_transposedChain` ［5］ ｛LowerBound.AuxiliaryForms.FirstPath｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.transposedChainPeterssonMap_spec` ［5］ ｛LowerBound.AuxiliaryForms.FirstPath｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 38、計 49 宣言）
    - `New.Data.exists_transfersPeriods_of_turn` ［49］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.Data.exists_transfersPeriods_diagonal` ［34］ ｛LowerBound.AuxiliaryForms.DiagonalTurnKernels｝
        - （小さい子 25、計 33 宣言）
      - `New.Data.exists_transfersPeriods_off_diagonal` ［6］ ｛LowerBound.AuxiliaryForms.TurnPeriodTransfer｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 6、計 8 宣言）
    - `New.Data.isPathDatum_firstPathDatum` ［10］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
      - （小さい子 5、計 9 宣言）
    - `New.Data.isBranchingPairing_lastPathBranching` → `New.Data.gridParam_interlace` ［10］ ｛LowerBound.AuxiliaryForms.LastPathData、YoungDiagram.Grids.GridInterlacing｝
      - （小さい子 6、計 8 宣言）
    - `New.Data.exists_firstPathPeriodTransfer` → `New.Data.gridPeriodsProportionalTo_lastPathPeriod` → `New.Data.gridPeriod_last_eq_proportionalFactor_mul` ［8］ ｛LowerBound.AuxiliaryForms.LowerChainPairings、LowerBound.AuxiliaryForms.LastPathPeriods ×2｝
      - （小さい子 2、計 4 宣言）
    - `New.GridPath` ［7］ ｛LowerBound.GridPaths.Paths｝
      - （小さい子 5、計 6 宣言）
    - `New.TwoGridPath.turn_induction` ［5］ ｛LowerBound.GridPaths.Paths｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 106、計 116 宣言）
  - `New.exists_isRegularFamily` → `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［184］ ｛LowerBound.RegularFamily、LowerBound.RegularFamily.TwistAtOnePrime｝
    - `New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` → `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` ［82］ ｛LowerBound.RegularFamily.Twisting.TwistingTheorem ×2｝
      - `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` → `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` ［53］ ｛LowerBound.RegularFamily.Twisting.LValueSystems ×2｝
        - `New.Data.CriticalPair.criticalTwistMeasure_spec` ［27］ ｛LowerBound.RegularFamily.Twisting.ClassSums｝
          - `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` → `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` ［19］ ｛LowerBound.RegularFamily.Twisting.ClassSums、ThetaLift.PairLifts.AlgebraicPartIntegrality｝
            - `New.Data.CriticalPair.integralAlgebraicPart_eq_sum` ［5］ ｛ThetaLift.PairLifts.AlgebraicPartIntegrality｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 7、計 9 宣言）
          - `New.Data.CriticalPair.isTwistMeasure_detPeriodMeasure` ［6］ ｛LowerBound.RegularFamily.Twisting.ClassSums｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 1、計 1 宣言）
        - `New.Selmer.stickelbergerOfTwistMeasure` ［5］ ｛LowerBound.RegularFamily.Twisting.LValueSystems｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 15、計 18 宣言）
      - `New.Selmer.exists_selmerData_isTorsionLevel` → `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum` ［19］ ｛LowerBound.RegularFamily.Twisting.TwistingTheorem、LowerBound.RegularFamily.Twisting.MainSummands｝
        - `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.normLength_placeTerms_add_firstPrimeTerms_le` ［5］ ｛LowerBound.RegularFamily.Twisting.MainSummands｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 6、計 12 宣言）
      - （小さい子 7、計 7 宣言）
    - `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` ［34］ ｛LowerBound.RegularFamily.DenominatorForLifts｝
      - `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` ［27］ ｛LowerBound.RegularFamily.DenominatorForLifts｝
        - `New.Selmer.summand_defect_le_at_place` ［12］ ｛LowerBound.RegularFamily.CrystallineDefectData｝
          - `New.Selmer.eventually_exists_lettersReadThick_of_admissibleData` ［6］ ｛LowerBound.RegularFamily.CrystallineDefectData｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 5、計 5 宣言）
        - （小さい子 11、計 14 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` → `New.Data.finrank_goodForm_inf_eigenPart_eq` → `New.Data.exists_heckeSeparatingProduct_coordinates` ［11］ ｛LowerBound.RegularFamily.ProjectionForLifts ×2、AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2、AutomorphicForm.FormSpaces.HeckeEigensystems｝
      - （小さい子 2、計 4 宣言）
    - `ThetaLift.Selmer.DenominatorLe.norm_inner_starProjection_le` → `ThetaLift.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［11］ ｛ThetaLift.PairLifts.RankOneProjectionBound ×2、ThetaLift.PairLifts.CentralTranslations｝
      - （小さい子 5、計 7 宣言）
    - `New.Selmer.exists_isMainSummand_descentPair` ［5］ ｛LowerBound.RegularFamily.MainSummands｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 32、計 39 宣言）
  - `New.Data.exists_isTriangle` ［41］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［19］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
      - （小さい子 14、計 18 宣言）
    - （小さい子 18、計 21 宣言）
  - `New.Data.chainReciprocalLogBound_add_sum_le` ［21］ ｛LowerBound.ChainVolumeBounds｝
    - `New.Data.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget` ［6］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 3、計 5 宣言）
    - `New.Data.sum_regularProjectionLogBound_le` ［5］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.LValueData.inner_pairLift_self_eq_L` ［16］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
    - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 9 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［14］ ｛ThetaLift.SingleLifts.DescentPairOfData ×2｝
    - （小さい子 7、計 12 宣言）
  - `New.Data.triangleFirstLiftRallis_spec` ［12］ ｛LowerBound.ChainDeterminants.FirstTriangleLift｝
    - （小さい子 6、計 11 宣言）
  - `New.Rows.modKernelScale_spec` ［10］ ｛ThetaLift.Kernels.DefiniteKernelSize｝
    - （小さい子 6、計 9 宣言）
  - `New.Data.mainAmount_nonneg` → `New.Data.le_mainAmount` → `New.Data.directionAmount_mem_Icc` → `New.Data.jetSize_sub_primeSum_mem_Icc` ［8］ ｛NumberTheory.PrimeSums.PrimeSumRemainder ×4｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.CriticalPair.isTameFor_inv_mul_pow` → `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` ［6］ ｛LowerBound.Chain.Moduli ×2｝
    - （小さい子 3、計 4 宣言）
  - `New.Data.iSup_eigenPart_eq_top` ［5］ ｛AutomorphicForm.FormSpaces.HeckeEigensystems｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 223、計 254 宣言）

### New.Data.exists_targetMinorCoordinates_projectedPoincare：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（222）

- `New.Data.exists_targetMinorCoordinates_projectedPoincare` ［222］ ｛UpperBound.ProjectedPoincareLocalBounds｝
  - `New.Data.localSourceModule_gauge` ［140］ ｛UpperBound.Divisibility.LocalDivisibility｝
    - `New.Data.gaugeLe_terminalChain_at_N` ［57］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
      - `New.Data.gluedDoubleLiftChainFactor_spec` ［38］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
        - `New.Data.doubleLiftChain_eq_smul_chain` ［33］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
          - `AutomorphicForm.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［24］ ｛ThetaLift.UpperRow.LiftLawsModuloN｝
            - `AutomorphicForm.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator` → `AutomorphicForm.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum` ［8］ ｛ThetaLift.UpperRow.LiftLawsModuloN ×2｝
              - （小さい子 6、計 6 宣言）
            - （小さい子 12、計 15 宣言）
          - （小さい子 8、計 8 宣言）
        - （小さい子 1、計 4 宣言）
      - `New.Data.schrodingerOpAtN_directDatum_mem_raises` ［8］ ｛UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 9、計 10 宣言）
    - `New.Data.IsWeakChainDatum.gaugeLe_chain_on_fullMarkModule` → `New.Data.IsWeakChainDatum.gaugeLe_chain_of_isFullMark` ［57］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation ×2｝
      - `New.Data.IsWeakChainDatum.gaugeLe_chain_scaledHeckeOperator_pow` ［49］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
        - `New.Data.IsWeakChainDatum.datumTransferProduct_spec` ［33］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
          - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` → `New.omega_ofSplitPlaces_mem_raises_of_neighbors` ［17］ ｛UpperBound.Divisibility.NeighborLiftValuation ×2｝
            - （小さい子 10、計 13 宣言）
          - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` → `New.Data.heckeTransferCoeff_spec` → `New.Data.chainTransferCoeff_spec` → `New.Data.scaledLiftTransferCoeff_spec` ［10］ ｛ThetaLift.UpperRow.HeckeTransfer ×4｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 4、計 5 宣言）
        - （小さい子 11、計 15 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Data.le_divisibilityBound_sub_liftDiagramLoss` → `New.le_divisibilityBound_for_diagrams` ［15］ ｛UpperBound.Divisibility.GainComparison、UpperBound.Divisibility.DiagramComparison｝
      - （小さい子 7、計 11 宣言）
    - （小さい子 8、計 10 宣言）
  - `New.Data.exists_exceptionalSourceCoordinates` ［38］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates｝
    - `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［32］ ｛UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
      - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［13］ ｛AutomorphicForm.SourceForms.HeckeEdgeCoordinates｝
        - （小さい子 11、計 12 宣言）
      - `New.Data.IsMarked.markedFrobeniusCycle` ［6］ ｛NumberTheory.Marked.MarkedPlaces｝
        - （小さい子 4、計 5 宣言）
      - （小さい子 9、計 12 宣言）
    - （小さい子 5、計 5 宣言）
  - `New.Data.exists_sourceCoordinates_at_levelPrime` ［14］ ｛UpperBound.Divisibility.SourceMinorCoordinates｝
    - （小さい子 10、計 13 宣言）
  - （小さい子 25、計 29 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（91）

- `New.Data.seesaw_identity` ［91］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.lowerChainCutScale_spec` ［31］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［23］ ｛UpperBound.Seesaw.UnfoldingStages｝
      - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` ［6］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - （小さい子 2、計 5 宣言）
      - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 8、計 11 宣言）
    - （小さい子 5、計 7 宣言）
  - `New.Data.gluedVacuumScale_seesawDatum_spec` → `New.Data.evaluatedDatumScale_spec` ［8］ ｛UpperBound.Seesaw.AdmissibleChainData ×2｝
    - （小さい子 2、計 5 宣言）
  - （小さい子 45、計 51 宣言）

### New.Data.instHasLevelAndSizeBoundsEFilling：`New.Data.instHasLevelAndSizeBoundsEFilling`（16）

- `New.Data.instHasLevelAndSizeBoundsEFilling` ［16］ ｛BesselPoincare.LevelAndVolume｝
  - `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` → `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` → `New.Data.log_filling_besselDegree_mem_Icc` ［9］ ｛BesselPoincare.LevelAndVolume ×3｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 4、計 6 宣言）

### New.Data.sum_allowedLoss_mul_log_le：`New.Data.sum_allowedLoss_mul_log_le`（15）

- `New.Data.sum_allowedLoss_mul_log_le` ［15］ ｛UpperBound.Divisibility.PrimeLossTotals｝
  - （小さい子 10、計 14 宣言）

### New.Data.le_finrank_ramifiedSourceForm：`New.Data.le_finrank_ramifiedSourceForm`（13）

- `New.Data.le_finrank_ramifiedSourceForm` ［13］ ｛AutomorphicForm.SourceForms.RamificationDimensions｝
  - `New.Data.le_finrank_ramifiedSourceForm_of_scalingIndices` ［5］ ｛AutomorphicForm.SourceForms.RamificationDimensions｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 6、計 7 宣言）

### New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top：`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`（10）

- `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` ［10］ ｛UpperBound.TheoremASpanning｝
  - （小さい子 5、計 9 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（10）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［10］ ｛AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2｝
  - （小さい子 6、計 7 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | New.Data.mul_totalRemainder_le_of_short_target_family | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.sum_allowedLoss_mul_log_le | New.Data.le_finrank_ramifiedSourceForm | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AutomorphicForm.FormSpaces.ClassNumberBounds` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.GoodFormMultiplicities` | 10 | 50% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  | 4 | 1 |  |
| `AutomorphicForm.FormSpaces.GoodLevelDimension` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.GoodProjection` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.FormSpaces.GoodTypes` | 7 | 57% | 共有 | 3 |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.HeckeAlgebra` | 23 | 65% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  | 8 |  |
| `AutomorphicForm.FormSpaces.HeckeEigensystems` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalForms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.PrincipalHeckeActions` | 9 | 56% | New.Data.trace_heckeOnGood_eq | 1 |  |  |  |  |  |  | 5 | 3 |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelDimension` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelTrace` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.ChosenLevel` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Levels.ChosenLevelPlaces` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ExchangeModuli` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.FirstFactorModulus` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.GluedLevel` | 5 | 100% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.SourceForms` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.SourceLevel` | 5 | 80% | 共有 |  |  | 1 |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.SourceLevelMembership` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevelContainment` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevels` | 12 | 50% | シーソー恒等式 | 1 |  | 6 |  |  |  |  |  | 5 |  |
| `AutomorphicForm.PoincareMap` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.Integrality` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.SourceForms.LevelPrimeColength` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.LevelPrimeSourceForms` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.MarkedHeckeOperators` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.RamificationDimensions` | 3 | 67% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  | 2 |  |  | 1 |  |
| `AutomorphicForm.SourceForms.RamificationProjection` | 33 | 67% | 共有 |  |  |  |  |  | 11 |  |  | 22 |  |
| `AutomorphicForm.SourceForms.RamifiedShortSpanning` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.SourceForms.ScalingPrimitives` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Spaces.Forms` | 5 | 80% | 共有 |  |  | 1 |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Spaces.GradedLiftSpaces` | 18 | 94% | 共有 |  |  | 1 |  |  |  |  |  | 17 |  |
| `AutomorphicForm.Spaces.LiftTowerGrading` | 8 | 62% | シーソー恒等式 |  |  | 5 |  |  |  |  |  | 3 |  |
| `BesselPoincare.AmplitudeBlocks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `BesselPoincare.GoodTypes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `BesselPoincare.LevelAndVolume` | 13 | 77% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  | 10 |  |  |  |  | 3 |  |
| `BesselPoincare.LocalBesselSystems` | 13 | 92% | 共有 |  |  |  | 1 |  |  |  |  | 12 |  |
| `BesselPoincare.Map` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  | 8 |  |
| `BesselPoincare.NearIsometry` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 1 |
| `JetEstimates.Sharpness.AdmissibleData` | 7 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 7 |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.AdjugateConjugation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 71% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  | 2 |  |
| `LowerBound.AuxiliaryForms.DeepLevelVanishing` | 4 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurnKernels` | 33 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 33 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurns` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods` | 13 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 13 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstPath` | 16 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 16 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.GridFirstColumns` | 24 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 24 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathBounds` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathClassSums` | 5 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathData` | 24 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 24 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathPeriods` | 5 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LowerChainPairings` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnPeriodTransfer` | 12 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 12 |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.ClassSumExchanges` | 41 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 41 |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.DeterminantKernelEquivariance` | 3 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorBounds` | 4 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorKernelBounds` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.Moduli` | 31 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 31 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.ChainGramForms` | 29 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 29 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.FirstTriangleLift` | 26 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 26 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisHeckeOperator` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisProductDeterminant` | 3 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TargetLatticeVolume` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TriangleLifts` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainVolumeBounds` | 13 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 13 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainVolumeReciprocal` | 3 | 67% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonGeometry.ComparisonData` | 66 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 66 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinateData` | 14 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 14 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinateIntegrality` | 8 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 8 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinates` | 11 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 11 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FirstFactorPairings` | 7 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 7 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluedFalseLiftPeriods` | 5 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingData` | 25 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 25 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMap` | 9 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 9 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMapBounds` | 10 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 10 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMaps` | 8 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 8 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.OperatorHeight` | 13 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 13 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ProductsSpan` | 35 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 35 |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ThetaKernelIsolation` | 18 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 18 |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.PathData` | 52 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 52 |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.Paths` | 63 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 63 |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.HeckeValueFactors` | 14 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 14 |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.MainPairReciprocal` | 6 | 83% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.HeckeValues.TestFormPairings` | 31 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 31 |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.UntwistedPairNorm` | 10 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 10 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.CrystallineDefectData` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.DenominatorForLifts` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.HighWeightPlaces` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LevelGroupOrders` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LiftSettings` | 3 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LocalExponents` | 34 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 34 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.MainSummands` | 7 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 7 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.ProjectionForLifts` | 4 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RepresentationData` | 8 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 8 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RibetBounds` | 5 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.SelmerHypothesesData` | 15 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 15 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Statement` | 10 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 10 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.TwistAtOnePrime` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.ClassSums` | 21 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 21 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.LValueSystems` | 19 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 19 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.MainSummands` | 17 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 17 |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.TwistingTheorem` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `LowerBound.SingleLiftVolumeReciprocal` | 5 | 80% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.TheoremC` | 5 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 5 |  |  |  |  |  |  |  |  |  |
| `MainInequality.Application.PoincareSpanningInputs` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  | 4 |  |
| `MainInequality.Application.SecondMoment` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `MainInequality.Application.VolumeProductFormula` | 3 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  |  |  |
| `MainInequality.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.DataExistence.BehrendPlaces` | 15 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 15 |
| `NumberTheory.DataExistence.DataScales` | 19 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 19 |
| `NumberTheory.DataExistence.Existence` | 67 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 67 |
| `NumberTheory.DataExistence.PrimeWindowNorms` | 24 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 24 |
| `NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenIdeles` | 7 | 71% | シーソー恒等式 |  |  | 5 |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceFamily` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceIdeal` | 2 | 50% | 共有 |  |  | 1 |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaces` | 40 | 88% | 共有 | 5 |  |  |  |  |  |  |  | 35 |  |
| `NumberTheory.Levels.LevelM.ChosenResidueGroupOrders` | 17 | 88% | 共有 | 2 |  |  |  |  |  |  |  | 15 |  |
| `NumberTheory.Levels.LevelM.PadicGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelN.Idele` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelN.LevelPrimePlaces` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelN.LevelRange` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 1 |
| `NumberTheory.Levels.LevelN.Size` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  | 9 |  |
| `NumberTheory.Levels.LevelN.SplitPrimeValuations` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Marked.ExceptionalPrimeBounds` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |
| `NumberTheory.Marked.MarkedPlaces` | 55 | 53% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 29 |  |  |  |  |  |  | 26 |  |
| `NumberTheory.PrimeSums.LocalPrimeSums` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.PrimeSums.NearPairs` | 41 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 41 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums.PrimeLossBounds` | 37 | 76% | 共有 |  | 4 |  |  | 5 |  |  |  | 28 |  |
| `NumberTheory.PrimeSums.PrimeSumBounds` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.PrimeSums.PrimeSumRemainder` | 27 | 48% | 骨格より上 | 7 |  |  |  |  |  | 3 |  | 4 | 13 |
| `NumberTheory.PrimeSums.PrimeSums` | 2 | 50% | 骨格より上 |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.Sizes.ArithmeticScaleBounds` | 6 | 67% | 共有 | 2 |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Sizes.JetSizeBound` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Sizes.LevelPrimes` | 3 | 67% | シーソー恒等式 |  |  | 2 |  |  |  |  |  | 1 |  |
| `NumberTheory.Twists.CriticalPairRamification` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.CriticalPairs` | 27 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 27 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.CriticalPairRatio` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.LValueRatios` | 9 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 9 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LevelPrimeCharacters` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LiftCharacters` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  | 7 |  |
| `NumberTheory.Twists.TameCharacters` | 20 | 85% | 共有 | 3 |  |  |  |  |  |  |  | 17 |  |
| `NumberTheory.Twists.TrivialTwist` | 4 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.TwistConductorPlaces` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  | 9 |
| `Setting.Data` | 83 | 61% | 骨格より上 | 1 |  |  |  |  |  |  |  | 31 | 51 |
| `Setting.Data.CyclotomicPlaceOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.Field` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.LiftIndices` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.Magnitudes` | 93 | 55% | 共有 | 1 |  |  | 3 |  |  |  |  | 51 | 38 |
| `Setting.Sizes.RegularFamilyBudget` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ResidueCharacterOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ScaleAndTowerBounds` | 7 | 43% | 共有 | 1 | 2 |  |  |  |  |  | 1 | 3 |  |
| `Setting.Sizes.Weights` | 13 | 85% | 共有 |  |  |  | 2 |  |  |  |  | 11 |  |
| `ThetaLift.Kernels.DefiniteKernelScale` | 13 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 13 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelSize` | 9 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 9 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.LowerRow.GoodProjectionLifts` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.InclusionPointDatum` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.RowChain` | 20 | 60% | 共有 | 1 |  | 7 |  |  |  |  |  | 12 |  |
| `ThetaLift.LowerRow.RowChainLift` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.LowerRow.RowLiftData` | 12 | 50% | 共有 | 1 |  | 5 |  |  |  |  |  | 6 |  |
| `ThetaLift.LowerRow.RowResidueLevel` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaLift.LowerRow.TargetLattice` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.PairLifts.AlgebraicPart` | 14 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 14 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartIntegrality` | 18 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 18 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartJetBounds` | 9 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 9 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CentralTranslations` | 14 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 14 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterLiftNorm` | 20 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 20 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterPairLift` | 36 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 36 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CriticalCharacterPairLift` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.MonomialWeylCoefficients` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.NormalizedPairLiftExpansion` | 10 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 10 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftConjugateNorm` | 13 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 13 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftGaloisEquivariance` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftLocalFactors` | 12 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 12 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.RankOneProjectionBound` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.TameCharacterMeasures` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.AdjointThetaLift` | 17 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 17 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ChainGoodLifts` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.DescentPairOfData` | 9 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 9 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.LiftHeckePolynomials` | 2 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ParamWOrdering` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.TwistGoodLifts` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainDatumExpansion` | 11 | 73% | 共有 |  | 3 |  |  |  |  |  |  | 8 |  |
| `ThetaLift.UpperRow.ChainValuation` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ColumnLiftData` | 38 | 92% | 共有 |  | 1 | 1 |  |  |  | 1 |  | 35 |  |
| `ThetaLift.UpperRow.FinalRestriction` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.FlipScaleOfData` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.HeckeTransfer` | 23 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 23 |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.LiftLawsModuloN` | 26 | 96% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.LiftsAtLevelPrime` | 15 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 15 |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.RamifiedLiftVanishing` | 5 | 80% | シーソー恒等式 |  |  | 4 |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.RankTwistSpaceCharacter` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.TranslationSupport` | 3 | 67% | シーソー恒等式 |  |  | 2 |  |  |  |  |  | 1 |  |
| `UpperBound.ChainCoefficientBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.DiagramComparison` | 18 | 89% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation` | 4 | 50% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.GainComparison` | 2 | 50% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  | 1 |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation` | 5 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ValuationAtLevel` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.NeighborLiftValuation` | 17 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 17 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.PrimeLossTotals` | 16 | 44% | New.Data.sum_allowedLoss_mul_log_le |  | 2 |  |  | 7 |  |  |  | 7 |  |
| `UpperBound.Divisibility.RestrictedChainValuation` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.SourceMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.StandardLiftValuation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.GainExponentBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincare` | 4 | 75% | 共有 |  | 1 |  |  |  |  |  |  | 3 |  |
| `UpperBound.ProjectedPoincareIndex` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.ProjectedPoincareLocalBounds` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `UpperBound.ProjectedPoincareNorm` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Seesaw.AdmissibleChainData` | 7 | 100% | シーソー恒等式 |  |  | 7 |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 13 | 100% | シーソー恒等式 |  |  | 13 |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.Sandwich` | 10 | 100% | シーソー恒等式 |  |  | 10 |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 3 | 67% | シーソー恒等式 |  |  | 2 |  |  |  |  |  | 1 |  |
| `UpperBound.Seesaw.UnfoldingStageEvaluation` | 5 | 100% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.UnfoldingStages` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.WeightedLevelClasses` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |
| `UpperBound.Size.ChainSize` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Size.CompositeLiftSize` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.TheoremASpanning` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  | 1 |  |  |  |
| `YoungDiagram.General.GridIndices` | 5 | 80% | 共有 | 1 |  |  |  |  |  |  |  | 4 |  |
| `YoungDiagram.General.GridMatching` | 3 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.GridParameters` | 4 | 75% | New.Data.mul_totalRemainder_le_of_short_target_family | 3 |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.RowBasis` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.General.TowerWeights` | 13 | 100% | 共有 |  |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.CornerCounts` | 6 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 6 |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Grids.DescentCentres` | 6 | 67% | New.Data.mul_totalRemainder_le_of_short_target_family | 4 |  |  |  |  |  |  |  | 2 |  |
| `YoungDiagram.Grids.GridCentres` | 16 | 100% | 共有 |  |  |  |  |  |  |  |  | 16 |  |
| `YoungDiagram.Grids.GridInterlacing` | 9 | 67% | 共有 | 3 |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.Grids.GridNodes` | 27 | 52% | New.Data.mul_totalRemainder_le_of_short_target_family | 14 |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.Parameters` | 12 | 75% | 共有 | 3 |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.Grids.SteepNumbering` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.Grids.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Indices.IndexCounts` | 3 | 67% | New.Data.mul_totalRemainder_le_of_short_target_family | 2 |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.LabelsAndIndexTypes` | 1 | 100% | New.Data.mul_totalRemainder_le_of_short_target_family | 1 |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Indices.LiftRanks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.RowIndices` | 10 | 100% | 共有 |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.Indices.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Parameters.GridCentres` | 6 | 50% | 共有 | 3 |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Sizes.RowSize` | 10 | 90% | 共有 |  |  |  |  |  |  | 1 |  | 9 |  |
| `YoungDiagram.Sizes.SourceBoxCounts` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |
| `YoungDiagram.Sizes.SourceColumnBounds` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Sizes.TruncatedDiagramCounts` | 7 | 57% | 共有 |  | 1 |  |  | 2 |  |  |  | 4 |  |
| `YoungDiagram.Weights.SourceDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Weights.WeightColumns` | 19 | 100% | 共有 |  |  |  |  |  |  |  |  | 19 |  |
| `YoungDiagram.Weights.WeightParameters` | 30 | 100% | 共有 |  |  |  |  |  |  |  |  | 30 |  |
| `YoungDiagram.Weights.Weights` | 6 | 67% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  | 4 |  | 2 |  |

ファイル 256。純度 100% のファイル 196、80% 以上 214、50% 未満 3。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | New.Data.mul_totalRemainder_le_of_short_target_family | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.sum_allowedLoss_mul_log_le | New.Data.le_finrank_ramifiedSourceForm | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LowerBound` | 964 | 959 |  |  |  |  |  |  |  | 5 |  |
| `NumberTheory` | 478 | 105 | 53 | 8 |  | 5 |  | 3 |  | 164 | 140 |
| `ThetaLift` | 390 | 219 | 71 | 23 |  |  |  | 1 |  | 76 |  |
| `AutomorphicForm` | 235 | 50 | 36 | 19 |  |  | 13 |  | 9 | 108 |  |
| `YoungDiagram` | 214 | 44 | 2 |  |  | 2 |  | 5 |  | 161 |  |
| `Setting` | 209 | 3 | 2 |  | 5 |  |  |  | 1 | 109 | 89 |
| `UpperBound` | 133 |  | 57 | 41 |  | 8 |  | 1 |  | 26 |  |
| `BesselPoincare` | 37 |  |  |  | 11 |  |  |  |  | 26 |  |
| `MainInequality` | 11 | 3 |  |  |  |  |  |  |  | 8 |  |
| `OneSidedBound` | 9 |  |  |  |  |  |  |  |  |  | 9 |
| `JetEstimates` | 7 | 7 |  |  |  |  |  |  |  |  |  |
| `Criterion` | 1 |  |  |  |  |  |  |  |  |  | 1 |
| `LinearAlgebra` | 1 |  | 1 |  |  |  |  |  |  |  |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| New.Data.mul_totalRemainder_le_of_short_target_family | 1390 | 129 | 8 | LowerBound 959、ThetaLift 219、NumberTheory 105、AutomorphicForm 50 |
| New.Data.exists_targetMinorCoordinates_projectedPoincare | 222 | 38 | 7 | ThetaLift 71、UpperBound 57、NumberTheory 53、AutomorphicForm 36 |
| シーソー恒等式 | 91 | 23 | 4 | UpperBound 41、ThetaLift 23、AutomorphicForm 19、NumberTheory 8 |
| New.Data.instHasLevelAndSizeBoundsEFilling | 16 | 4 | 2 | BesselPoincare 11、Setting 5 |
| New.Data.sum_allowedLoss_mul_log_le | 15 | 4 | 3 | UpperBound 8、NumberTheory 5、YoungDiagram 2 |
| New.Data.le_finrank_ramifiedSourceForm | 13 | 2 | 1 | AutomorphicForm 13 |
| New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 10 | 5 | 4 | YoungDiagram 5、NumberTheory 3、ThetaLift 1、UpperBound 1 |
| New.Data.trace_heckeOnGood_eq | 10 | 3 | 2 | AutomorphicForm 9、Setting 1 |


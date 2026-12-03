# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### New.Data.integral_forms_long_of_targetIndexNorm_le：`New.Data.integral_forms_long_of_targetIndexNorm_le`（2001）

- `New.Data.integral_forms_long_of_targetIndexNorm_le` ［2001］ ｛LowerBound.TheoremC｝
  - `New.Data.isComparisonOperator_comparisonOp` ［300］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
    - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` ［93］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.ProductsSpan｝
      - `New.Data.carrierCoefficientIntegral_spec` ［33］ ｛LowerBound.ComparisonOperators.ProductsSpan｝
        - `New.Data.averagedKernelDatum_error_le` → `New.Rows.averagedKernelDatum_spec` ［13］ ｛LowerBound.ComparisonOperators.ProductsSpan、LowerBound.ComparisonOperators.SparseThetaSums｝
          - （小さい子 5、計 10 宣言）
        - （小さい子 15、計 19 宣言）
      - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛LowerBound.ComparisonOperators.ThetaKernelIsolation｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 40、計 51 宣言）
    - `New.Rows.isIntegralAndSmall_firstFactor` → `New.Data.leftSideSeriesScale_spec` ［27］ ｛LowerBound.ComparisonOperators.FirstFactorPairings、LowerBound.CarrierForms.FirstFactorBounds｝
      - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛LowerBound.CarrierForms.FirstFactorKernelBounds｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 13、計 18 宣言）
    - `New.Rows.twistFactor_mul_inner_adjoint_glue` → `New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral` ［24］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluingMap｝
      - `New.Rows.conj_normalizedDescent_glue` → `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm` → `New.Rows.DividedSplitting.normalizedDescent_productForm` ［13］ ｛LowerBound.ComparisonOperators.GluingMap、LowerBound.ComparisonGeometry.GluedForms ×2｝
        - （小さい子 5、計 9 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Data.isOrthogonalToFalseLifts_comparisonOp` → `New.Rows.isOrthogonalToFalseLifts_glue_periodLift` → `New.Rows.thetaKernelPairing_adjoint_glue_eq_zero` → `New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` ［19］ ｛LowerBound.ComparisonOperators.OperatorHeight、LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluedFalseLiftPeriods ×2｝
      - `New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero` ［5］ ｛LowerBound.FalseLifts.PeriodVanishing｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 3、計 8 宣言）
    - `New.Data.hasWeightNormSqLeIf_stackedDetProd` ［17］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
      - `New.Data.hasWeightNormSqLeIf_stackedDet` ［10］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
        - （小さい子 6、計 9 宣言）
      - `New.HasWeightNormSqLeIf.prod` ［6］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
        - （小さい子 5、計 5 宣言）
    - `New.Data.normSqAt_comparisonOp_le` ［16］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
      - `New.Rows.normSqAt_glue_le` ［6］ ｛LowerBound.ComparisonOperators.GluingMapBounds｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Data.comparisonOp_mem_integralForm` → `New.Rows.glue_mem_integralForm` → `New.Rows.DividedSplitting.weylGauge_cartanProduct_le` ［9］ ｛LowerBound.ComparisonOperators.OperatorHeight、LowerBound.ComparisonOperators.GluingMapBounds、LowerBound.ComparisonGeometry.GluedForms｝
      - （小さい子 3、計 4 宣言）
    - `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` ［8］ ｛LowerBound.CarrierForms.ClassSumExchanges｝
      - （小さい子 7、計 7 宣言）
    - `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` ［5］ ｛LowerBound.CarrierForms.ClassSumExchanges｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 75、計 81 宣言）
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
  - `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` → `New.Data.span_short_lifts_eq_top` ［172］ ｛LowerBound.AuxiliaryFormSpanning、LowerBound.AuxiliaryForms.SpanningForms｝
    - `New.Data.lowerChain_integral_and_weylNormSq_le` ［68］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
      - `New.Data.dualPairing_eq_mul_lastPathPeriod` → `New.Data.integral_lowerChainUpTo_eq_lastPathPeriod` → `New.Data.HasPeterssonDiagonalPeriodFormula.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［19］ ｛LowerBound.AuxiliaryForms.LowerChainPairings ×2、LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.GridFirstColumns｝
        - `New.Data.pairing_transposedChain_eq_sum` ［5］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 3、計 6 宣言）
      - `New.Data.lastPathPeriodTermCount_spec` ［12］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
        - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 4、計 6 宣言）
      - `New.Data.lastPathPeriodDenominator_spec` ［6］ ｛LowerBound.AuxiliaryForms.LastPathBounds｝
        - （小さい子 3、計 5 宣言）
      - `New.Data.norm_lastPathPeriod_le` ［6］ ｛LowerBound.AuxiliaryForms.LastPathBounds｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 22、計 24 宣言）
    - `New.Data.transposedChainPeterssonMap_range_eq_top` → `New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero` → `New.Data.gridRestrictionPoint_spec` → `New.Exchange.peterssonRestrictPoint_spec` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［58］ ｛LowerBound.AuxiliaryForms.FirstPath ×2、LowerBound.AuxiliaryForms.DeepLevelVanishing、LowerBound.AuxiliaryForms.DeepLevelRestriction ×2｝
      - `New.Exchange.norm_le_half_of_le_firstMinimum` ［35］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
        - `New.Exchange.norm_realConv_translatedCoeff_le` ［29］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
          - `New.Exchange.norm_poincare_period_sub_le` ［22］ ｛LowerBound.AuxiliaryForms.DeepLevelPeriods｝
            - （小さい子 15、計 21 宣言）
          - （小さい子 6、計 6 宣言）
        - （小さい子 4、計 5 宣言）
      - （小さい子 12、計 15 宣言）
    - `New.Data.transposedChainPeterssonMap_spec` → `New.Data.diagonalPeterssonMap_spec` ［6］ ｛LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods｝
      - （小さい子 3、計 4 宣言）
    - `New.Data.gridLevelForm_eq_map_transposedChain` ［5］ ｛LowerBound.AuxiliaryForms.FirstPath｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 27、計 31 宣言）
  - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` ［142］ ｛LowerBound.FalseLifts.PeriodVanishing、LowerBound.FalseLifts.KernelPeriodVanishing ×2｝
    - `New.Rows.descentsVanish_hyperbolicSum` ［132］ ｛LowerBound.FalseLifts.DescentTowerVanishing｝
      - `ThetaLift.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［110］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
        - `ThetaLift.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［42］ ｛LowerBound.FalseLifts.DescentKernelAverages｝
          - `ThetaLift.DescentPair.eq_smul_translatedBlockFn` ［15］ ｛LowerBound.FalseLifts.DescentPointActions｝
            - `ThetaLift.DescentPair.assembleCompletedBlockColumns_spec` ［7］ ｛LowerBound.FalseLifts.DescentPointActions｝
              - （小さい子 5、計 6 宣言）
            - （小さい子 6、計 7 宣言）
          - （小さい子 18、計 26 宣言）
        - `ThetaLift.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［38］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
          - `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio` ［11］ ｛LowerBound.FalseLifts.FiniteAdelicCosets｝
            - （小さい子 6、計 10 宣言）
          - `ThetaLift.DescentPair.sum_blockAction_eq_zero` ［7］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - （小さい子 4、計 6 宣言）
          - `ThetaLift.DescentPair.stdLevelAtPlaceOuterProduct_spec` ［6］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - （小さい子 5、計 5 宣言）
          - （小さい子 12、計 13 宣言）
        - （小さい子 26、計 29 宣言）
      - `New.SiegelWeil.descentsVanish_add_planes` ［19］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep｝
        - `ThetaLift.SiegelWeil.DescentsVanish.bddAbove_lift` → `New.SiegelWeil.norm_theta_sub_zeroTerm_le_after_translation` ［11］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep ×2｝
          - （小さい子 6、計 7 宣言）
        - （小さい子 3、計 7 宣言）
      - （小さい子 2、計 2 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.exists_transfersPeriods_first_last` ［126］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
    - `New.Data.exists_transfersPeriods_of_turn` ［99］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.Data.exists_transfersPeriods_diagonal` ［32］ ｛LowerBound.AuxiliaryForms.DiagonalTurnKernels｝
        - （小さい子 23、計 31 宣言）
      - `New.Data.Corner.IsTurn.isPathDatum_turned` ［22］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
        - `New.Data.Corner.IsTurn.turned_tupleAction` ［6］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
          - （小さい子 5、計 5 宣言）
        - `New.Data.Corner.IsTurn.columnFourier_tupleAction` ［5］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 10、計 10 宣言）
      - `New.Data.exists_transfersPeriods_off_diagonal` ［7］ ｛LowerBound.AuxiliaryForms.TurnPeriodTransfer｝
        - （小さい子 5、計 6 宣言）
      - `New.Data.Corner.IsTurn.sum_eq_of_squareLaw` ［6］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
        - （小さい子 5、計 5 宣言）
      - `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower` ［5］ ｛LowerBound.AuxiliaryForms.TurnPeriodTransfer｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 26、計 26 宣言）
    - `New.Data.firstLastPathDatum_spec` ［23］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.TwoGridPath.turn_induction` ［8］ ｛LowerBound.GridPaths.Paths｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 10、計 14 宣言）
    - （小さい子 3、計 3 宣言）
  - `New.Data.mainPairTestCoefficient_spec` ［103］ ｛LowerBound.HeckeValues.TestFormPairings｝
    - `New.Data.sharpnessVacuumScale_spec` ［65］ ｛JetEstimates.Sharpness.AdmissibleData｝
      - `New.Data.sharpnessVacuumScale_spec_of_degreeConditions` ［49］ ｛JetEstimates.Sharpness.AdmissibleData｝
        - `New.Data.SharpnessDegreeConditions.hasSharpnessCouplings` → `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` ［36］ ｛JetEstimates.Sharpness.AdmissibleData ×2｝
          - `New.Data.partnerMinSum_le` ［7］ ｛NumberTheory.PrimeSums.NearPairs｝
            - （小さい子 5、計 6 宣言）
          - （小さい子 21、計 26 宣言）
        - `New.Data.levelFrame_spec` ［5］ ｛JetEstimates.Sharpness.LevelFrame｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 6、計 7 宣言）
      - `New.Data.IsDegreeInWeightInterval.toSharpnessDegreeConditions` → `New.Data.error_le_padicValNat_lossProduct` ［9］ ｛JetEstimates.Sharpness.AdmissibleData、NumberTheory.PrimeSums.NearPairs｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Data.monomialKernelTestForm_spec` ［19］ ｛LowerBound.HeckeValues.TestFormPairings｝
      - `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` ［6］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 5、計 12 宣言）
    - `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le` → `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le_classBound` ［9］ ｛ThetaLift.PairLifts.AlgebraicPartJetBounds ×2｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［69］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
    - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［22］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant ×2｝
      - `_private.New.LowerBound.ChainDeterminants.RallisProductDeterminant.0.New.Data.chainGramCoefficient_spec` → `New.Data.lastLevelIndexFactors_spec` ［10］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant、LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 7、計 8 宣言）
    - `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` ［18］ ｛LowerBound.ChainDeterminants.RallisHeckeOperator｝
      - （小さい子 13、計 17 宣言）
    - `New.Data.normDet_goodLift_sq_eq` ［12］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
      - `New.Data.adjoint_singleLift_comp_eq` ［5］ ｛ThetaLift.SingleLifts.AdjointThetaLift｝
        - （小さい子 2、計 4 宣言）
      - `New.Data.det_rallisOnGood_eq` ［5］ ｛LowerBound.ChainDeterminants.RallisHeckeOperator｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 1、計 1 宣言）
    - （小さい子 13、計 16 宣言）
  - `New.Data.exists_isTriangle` ［57］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［26］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［5］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 13、計 20 宣言）
    - （小さい子 25、計 30 宣言）
  - `New.Rows.exists_gluingLattices` → `New.Rows.DividedSplitting.exists_isGlued` ［28］ ｛LowerBound.ComparisonOperators.GluingData、LowerBound.ComparisonGeometry.GluedLattices｝
    - `New.Rows.DividedSplitting.isGlued_gluedLatticeFromFactors` ［12］ ｛LowerBound.ComparisonGeometry.GluedLattices｝
      - （小さい子 7、計 11 宣言）
    - （小さい子 13、計 14 宣言）
  - `New.Data.norm_map_normalizedMainPairReciprocal_one_le` → `New.Data.norm_map_untwistedNormMultiplier_le` ［23］ ｛LowerBound.HeckeValues.MainPairReciprocal、LowerBound.HeckeValues.UntwistedPairNorm｝
    - `New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` → `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` ［17］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2｝
      - `New.Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` → `New.Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` → `New.LValueData.map_pairLift` ［11］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2、ThetaLift.PairLifts.PairLiftGaloisEquivariance｝
        - （小さい子 4、計 5 宣言）
      - （小さい子 4、計 4 宣言）
    - （小さい子 4、計 4 宣言）
  - `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` ［20］ ｛LowerBound.TheoremC｝
    - `New.Data.sum_regularProjectionLogBound_le` ［5］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 2、計 4 宣言）
    - `New.Data.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget` ［5］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.Data.isBranchingPairing_lastPathBranching` ［17］ ｛LowerBound.AuxiliaryForms.LastPathData｝
    - `New.Data.gridParam_interlace` ［9］ ｛YoungDiagram.Grids.GridInterlacing｝
      - （小さい子 6、計 8 宣言）
    - `New.Exchange.branchingPairingMatrix_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPathData｝
      - （小さい子 5、計 6 宣言）
  - `New.LValueData.inner_pairLift_self_eq_L` ［16］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
    - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 9 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［14］ ｛ThetaLift.SingleLifts.DescentPairOfData ×2｝
    - （小さい子 7、計 12 宣言）
  - `New.Data.triangleFirstLiftRallis_spec` ［13］ ｛LowerBound.ChainDeterminants.FirstTriangleLift｝
    - （小さい子 6、計 12 宣言）
  - `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` → `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` ［11］ ｛LowerBound.SingleLiftVolumeReciprocal、LowerBound.ComparisonOperators.OperatorHeight｝
    - （小さい子 4、計 6 宣言）
  - `New.Data.isPathDatum_firstPathDatum` ［11］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
    - （小さい子 5、計 10 宣言）
  - `New.Data.exists_firstPathPeriodTransfer` → `New.Data.gridPeriodsProportionalTo_lastPathPeriod` ［11］ ｛LowerBound.AuxiliaryForms.LowerChainPairings、LowerBound.AuxiliaryForms.LastPathPeriods｝
    - （小さい子 5、計 9 宣言）
  - `New.Rows.modKernelScale_spec` ［10］ ｛ThetaLift.Kernels.DefiniteKernelSize｝
    - （小さい子 6、計 9 宣言）
  - `New.GridPath` ［7］ ｛LowerBound.GridPaths.Paths｝
    - （小さい子 5、計 6 宣言）
  - `New.Data.CriticalPair.isTameFor_inv_mul_pow` → `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` ［6］ ｛LowerBound.Chain.Moduli ×2｝
    - （小さい子 3、計 4 宣言）
  - `New.Rows.splittingV` ［6］ ｛LowerBound.ComparisonOperators.GluingData｝
    - （小さい子 5、計 5 宣言）
  - `New.Data.norm_padic_normalizedMainPairReciprocal_le` ［5］ ｛LowerBound.HeckeValues.MainPairReciprocal｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.norm_padic_normalizedLiftVolumeReciprocal_le` ［5］ ｛LowerBound.SingleLiftVolumeReciprocal｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq` ［5］ ｛NumberTheory.Twists.LValues.LValueRatios｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.iSup_eigenPart_eq_top` ［5］ ｛AutomorphicForm.FormSpaces.HeckeEigensystems｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 574、計 634 宣言）

### New.Data.exists_targetMinorCoordinates_projectedPoincare：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（267）

- `New.Data.exists_targetMinorCoordinates_projectedPoincare` ［267］ ｛UpperBound.ProjectedPoincareLocalBounds｝
  - `New.Data.targetIndexNorm_projectedPoincare_le` → `New.Data.zpow_smul_projectedPoincare_lift_mem_lattice` → `New.Data.localSourceModule_gauge` ［166］ ｛UpperBound.ProjectedPoincareMinors ×2、UpperBound.Divisibility.LocalDivisibility｝
    - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［67］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation ×2｝
      - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` ［58］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
        - `New.Data.IsWeakChainDatum.datumTransferProduct_spec` ［38］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
          - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` → `New.omega_ofSplitPlaces_mem_raises_of_neighbors` ［18］ ｛UpperBound.Divisibility.NeighborLiftValuation ×2｝
            - （小さい子 10、計 13 宣言）
          - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` → `New.Data.heckeTransferCoeff_spec` → `New.Data.chainTransferCoeff_spec` → `New.Data.scaledLiftTransferCoeff_spec` ［10］ ｛ThetaLift.UpperRow.HeckeTransfer ×4｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 8、計 9 宣言）
        - （小さい子 15、計 19 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Data.gaugeLe_compositeLift_at_N` ［60］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
      - `New.Data.gluedDoubleLiftChainFactor_spec` ［38］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
        - `New.Data.doubleLiftChain_eq_smul_chain` ［33］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
          - `AutomorphicForm.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［24］ ｛ThetaLift.UpperRow.LiftLawsModuloN｝
            - `AutomorphicForm.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator` → `AutomorphicForm.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum` ［8］ ｛ThetaLift.UpperRow.LiftLawsModuloN ×2｝
              - （小さい子 6、計 6 宣言）
            - （小さい子 12、計 15 宣言）
          - （小さい子 8、計 8 宣言）
        - （小さい子 1、計 4 宣言）
      - `New.Data.gaugeLe_compositeLift_at_N_mul` ［16］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
        - `New.Data.schrodingerOpAtN_directDatum_mem_raises` ［8］ ｛UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation｝
          - （小さい子 5、計 7 宣言）
        - （小さい子 4、計 7 宣言）
      - （小さい子 5、計 5 宣言）
    - `New.Data.le_divisibilityBound_sub_liftDiagramLoss` → `New.le_divisibilityBound_for_diagrams` ［16］ ｛UpperBound.Divisibility.GainComparison、UpperBound.Divisibility.DiagramComparison｝
      - （小さい子 7、計 11 宣言）
    - （小さい子 12、計 17 宣言）
  - `New.Data.exists_sourceColengthNorms` → `New.Data.exists_localSourceModule_colengthNorm` ［72］ ｛UpperBound.ProjectedPoincareLocalBounds ×2｝
    - `New.Data.exists_exceptionalSourceCoordinates` ［42］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates｝
      - `_private.New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates.0.New.Data.IsMarked.exists_truncatedColengthMatrix_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［36］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates、UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
        - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［13］ ｛AutomorphicForm.SourceForms.HeckeEdgeCoordinates｝
          - （小さい子 11、計 12 宣言）
        - `New.Data.IsMarked.markedFrobeniusCycle` ［6］ ｛NumberTheory.Marked.MarkedPlaces｝
          - （小さい子 4、計 5 宣言）
        - `New.Data.isLargeDegree_of_le_card` ［6］ ｛UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
          - （小さい子 2、計 5 宣言）
        - （小さい子 7、計 8 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Data.exists_sourceCoordinates_at_levelPrime` ［17］ ｛UpperBound.Divisibility.SourceMinorCoordinates｝
      - `New.Data.localSourceModule_colengthDvd_at_levelPrime` → `New.Data.upIntegralExponent_spec` ［8］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.LevelPrime.ColengthAtLevel｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 6、計 8 宣言）
    - （小さい子 9、計 10 宣言）
  - （小さい子 26、計 28 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（147）

- `New.Data.seesaw_identity` ［147］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.lowerChainCutScale_spec` ［45］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［25］ ｛UpperBound.Seesaw.UnfoldingStages｝
      - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` ［8］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - （小さい子 2、計 7 宣言）
      - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 8、計 11 宣言）
    - `New.Data.integral_mul_liftY_poincareAt` ［5］ ｛UpperBound.Seesaw.SeesawIdentity｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 13、計 14 宣言）
  - `New.Data.gluedVacuumScale_seesawDatum_spec` ［19］ ｛UpperBound.Seesaw.AdmissibleChainData｝
    - `New.Data.gluedVacuumScale_spec` → `New.Data.evaluatedDatumScale_spec` ［10］ ｛UpperBound.Seesaw.AdmissibleChainData ×2｝
      - （小さい子 3、計 8 宣言）
    - `New.Data.isAdmissibleCombination_cutSum` → `New.Data.isAdmissibleCombination_cutSumAt` ［7］ ｛UpperBound.Seesaw.WeightedLevelClasses ×2｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、UpperBound.Seesaw.WeightedLevelClasses ×3｝
    - （小さい子 4、計 6 宣言）
  - `New.Data.exists_unfoldStage_eq_algFormCoeff` → `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` ［7］ ｛UpperBound.Seesaw.UnfoldingStageEvaluation ×2｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 52、計 63 宣言）

### New.Data.instHasLevelAndSizeBoundsEFilling：`New.Data.instHasLevelAndSizeBoundsEFilling`（50）

- `New.Data.instHasLevelAndSizeBoundsEFilling` ［50］ ｛BesselPoincare.LevelAndVolume｝
  - `New.Data.scaledSiegelConst_le` ［23］ ｛BesselPoincare.LevelAndVolume｝
    - `New.Data.prod_frameMass_mul_openCellConst_eq` ［6］ ｛BesselPoincare.FrameMass｝
      - （小さい子 5、計 5 宣言）
    - `New.Data.card_mul_card_classes_mul_prod_le` ［6］ ｛BesselPoincare.LevelAndVolume｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 9、計 10 宣言）
  - `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` → `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` → `New.Data.log_filling_besselDegree_mem_Icc` ［12］ ｛BesselPoincare.LevelAndVolume ×3｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 13、計 14 宣言）

### New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top：`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`（34）

- `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` ［34］ ｛UpperBound.TheoremASpanning｝
  - `New.Data.normSqAt_projectedPoincare_le` ［28］ ｛UpperBound.ProjectedPoincareNorm｝
    - `New.Data.weylNormSq_compositeLift_le` → `New.Data.weylNormSq_restrictedChain_le` ［21］ ｛UpperBound.Size.CompositeLiftSize ×2｝
      - `New.Data.sum_rowSizeSum_le` ［6］ ｛YoungDiagram.Sizes.RowSize｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 5、計 13 宣言）
    - `New.Data.normSqAt_lowerChainAtLevel_goodProjTranslate_le` ［5］ ｛ThetaLift.LowerRow.GoodProjectionLifts｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.span_isShort_ramifiedSourceForm_eq_top` ［5］ ｛AutomorphicForm.SourceForms.RamifiedShortSpanning｝
    - （小さい子 3、計 4 宣言）

### New.Data.sum_allowedLoss_mul_log_le：`New.Data.sum_allowedLoss_mul_log_le`（24）

- `New.Data.sum_allowedLoss_mul_log_le` ［24］ ｛UpperBound.Divisibility.PrimeLossTotals｝
  - `New.Data.chainDiagramLoss_le` → `New.Data.liftDiagramLoss_le` ［6］ ｛UpperBound.Divisibility.GainComparison ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 9、計 17 宣言）

### New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq：`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`（14）

- `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` ［14］ ｛ThetaLift.UpperRow.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛ThetaLift.UpperRow.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 5、計 6 宣言）

### New.Data.le_finrank_ramifiedSourceForm：`New.Data.le_finrank_ramifiedSourceForm`（11）

- `New.Data.le_finrank_ramifiedSourceForm` ［11］ ｛AutomorphicForm.SourceForms.RamificationDimensions｝
  - （小さい子 7、計 10 宣言）

### New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le：`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（11）

- `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` → `New.Data.filling_hasBesselLocalBounds` → `New.Data.besselSystem_hasLocalBounds` ［11］ ｛MainInequality.Application.SecondMoment ×2、BesselPoincare.LocalBesselSystems ×2｝
  - （小さい子 1、計 4 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（10）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［10］ ｛AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2｝
  - （小さい子 6、計 7 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.sum_allowedLoss_mul_log_le | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AutomorphicForm.FormSpaces.ClassNumberBounds` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.GoodFormMultiplicities` | 10 | 50% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  | 4 | 1 |  |
| `AutomorphicForm.FormSpaces.GoodLevelDimension` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.GoodProjection` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.FormSpaces.GoodTypes` | 7 | 57% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.HeckeAlgebra` | 24 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.HeckeEigensystems` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalForms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.PrincipalHeckeActions` | 9 | 56% | New.Data.trace_heckeOnGood_eq | 1 |  |  |  |  |  |  |  |  | 5 | 3 |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelDimension` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  |  |  |  |  |  |  | 1 |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelTrace` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.ChosenLevel` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Levels.ChosenLevelPlaces` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ExchangeModuli` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.FirstFactorModulus` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.GluedLevel` | 5 | 100% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.SourceForms` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.SourceLevel` | 5 | 80% | 共有 |  |  | 1 |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.SourceLevelMembership` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevelContainment` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevels` | 13 | 54% | シーソー恒等式 | 1 |  | 7 |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.PoincareMap` | 6 | 83% | 共有 |  |  | 1 |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.Integrality` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.SourceForms.LevelPrimeColength` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.LevelPrimeSourceForms` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.MarkedHeckeOperators` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.RamificationDimensions` | 3 | 67% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  |  |  | 2 |  |  | 1 |  |
| `AutomorphicForm.SourceForms.RamificationProjection` | 33 | 73% | 共有 |  |  |  |  |  |  |  | 9 |  |  | 24 |  |
| `AutomorphicForm.SourceForms.RamifiedShortSpanning` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  | 5 |  |  |  |  |  | 3 |  |
| `AutomorphicForm.SourceForms.ScalingPrimitives` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `AutomorphicForm.Spaces.Forms` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Spaces.GradedLiftSpaces` | 19 | 95% | 共有 |  |  | 1 |  |  |  |  |  |  |  | 18 |  |
| `AutomorphicForm.Spaces.LiftTowerGrading` | 8 | 62% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  | 3 |  |
| `BesselPoincare.AmplitudeBlocks` | 8 | 88% | 共有 |  |  |  |  |  |  |  |  | 1 |  | 7 |  |
| `BesselPoincare.FrameMass` | 22 | 100% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  | 22 |  |  |  |  |  |  |  |  |
| `BesselPoincare.GoodTypes` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `BesselPoincare.LevelAndVolume` | 25 | 88% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  | 22 |  |  |  |  |  |  | 3 |  |
| `BesselPoincare.LocalBesselSystems` | 26 | 73% | 共有 |  |  |  | 1 |  |  |  |  | 6 |  | 19 |  |
| `BesselPoincare.Map` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `BesselPoincare.NearIsometry` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `JetEstimates.Sharpness.AdmissibleData` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.LevelFrame` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.AdjugateConjugation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  | 2 |  |
| `LowerBound.AuxiliaryForms.DeepLevelDecay` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelPeriods` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelRestriction` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelVanishing` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurnKernels` | 34 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 34 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurns` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstPath` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.GridFirstColumns` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathBounds` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathClassSums` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathData` | 54 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 54 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathPeriods` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LowerChainPairings` | 23 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 23 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.QuotientPeriods` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.RationalLineColumns` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.SpanningForms` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnPeriodTransfer` | 23 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 23 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnedPathData` | 60 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 60 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.ClassSumExchanges` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.DeterminantKernelEquivariance` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorBounds` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorKernelBounds` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.Moduli` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.BlockParabolicOrders` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.ChainGramForms` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.FirstTriangleLift` | 28 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 28 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisHeckeOperator` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisProductDeterminant` | 22 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 22 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.SignReversedThetaLifts` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TargetLatticeVolume` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TriangleLifts` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainVolumeReciprocal` | 10 | 90% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonGeometry.ComparisonData` | 66 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 66 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedForms` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedLattices` | 72 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 72 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinates` | 47 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 47 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FirstFactorPairings` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FockCoefficientDecay` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluedFalseLiftPeriods` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingData` | 26 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 26 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMap` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMapBounds` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMaps` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.OperatorHeight` | 38 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 38 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ProductsSpan` | 35 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 35 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.SparseThetaSums` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ThetaKernelIsolation` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentKernelAverages` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentPointActions` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentTowerVanishing` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.FiniteAdelicCosets` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperbolicPlaneStep` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperplaneSums` | 24 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 24 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.InitialDescentVanishing` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.KernelPeriodVanishing` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.PeriodVanishing` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.PathData` | 104 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 104 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.Paths` | 50 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 50 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.HeckeValueFactors` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.MainPairReciprocal` | 7 | 86% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.HeckeValues.TestFormPairings` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.UntwistedPairNorm` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.CrystallineDefectData` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.DenominatorForLifts` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.HighWeightPlaces` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LevelGroupOrders` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LiftSettings` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LocalExponents` | 32 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 32 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.MainSummands` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.ProjectionForLifts` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RepresentationData` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RibetBounds` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.SelmerHypothesesData` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Statement` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.TwistAtOnePrime` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.ClassSums` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.LValueSystems` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.MainSummands` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.TwistingTheorem` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 83% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.TheoremC` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality.Application.PoincareSpanningInputs` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `MainInequality.Application.SecondMoment` | 3 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  |  |  |  |  |  |  | 3 |  |  |  |
| `MainInequality.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.DataExistence.BehrendPlaces` | 15 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 15 |
| `NumberTheory.DataExistence.DataScales` | 19 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 19 |
| `NumberTheory.DataExistence.Existence` | 67 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 67 |
| `NumberTheory.DataExistence.PrimeWindowNorms` | 24 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 24 |
| `NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenIdeles` | 7 | 71% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceFamily` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceIdeal` | 2 | 50% | 共有 |  |  | 1 |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaces` | 40 | 88% | 共有 | 5 |  |  |  |  |  |  |  |  |  | 35 |  |
| `NumberTheory.Levels.LevelM.ChosenResidueGroupOrders` | 17 | 88% | 共有 | 2 |  |  |  |  |  |  |  |  |  | 15 |  |
| `NumberTheory.Levels.LevelM.PadicGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelN.Idele` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelN.LevelPrimePlaces` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelN.LevelRange` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `NumberTheory.Levels.LevelN.Size` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `NumberTheory.Levels.LevelN.SplitPrimeValuations` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Marked.ExceptionalPrimeBounds` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Marked.MarkedPlaces` | 55 | 53% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 29 |  |  |  |  |  |  |  |  | 26 |  |
| `NumberTheory.PrimeSums.LocalPrimeSums` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.PrimeSums.NearPairs` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums.PrimeLossBounds` | 37 | 76% | 共有 |  | 4 |  |  |  | 5 |  |  |  |  | 28 |  |
| `NumberTheory.PrimeSums.PrimeSumBounds` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.PrimeSums.PrimeSumRemainder` | 27 | 48% | 骨格より上 |  |  |  |  | 3 |  |  |  |  |  | 11 | 13 |
| `NumberTheory.PrimeSums.PrimeSums` | 2 | 50% | 骨格より上 |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.Sizes.ArithmeticScaleBounds` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  |  |  | 5 |  |
| `NumberTheory.Sizes.JetSizeBound` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Sizes.LevelPrimes` | 3 | 67% | シーソー恒等式 |  |  | 2 |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Twists.CriticalPairRamification` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.CriticalPairs` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.CriticalPairRatio` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.LValueRatios` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LevelPrimeCharacters` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LiftCharacters` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `NumberTheory.Twists.TameCharacters` | 20 | 85% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 17 |  |
| `NumberTheory.Twists.TrivialTwist` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.TwistConductorPlaces` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `Setting.Data` | 83 | 61% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  | 31 | 51 |
| `Setting.Data.CyclotomicPlaceOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.Field` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.LiftIndices` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.Magnitudes` | 93 | 55% | 共有 | 1 |  |  | 3 |  |  |  |  |  |  | 51 | 38 |
| `Setting.Sizes.RegularFamilyBudget` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ResidueCharacterOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ScaleAndTowerBounds` | 7 | 43% | 共有 | 1 | 2 |  |  |  |  |  |  |  | 1 | 3 |  |
| `Setting.Sizes.Weights` | 13 | 85% | 共有 |  |  |  | 2 |  |  |  |  |  |  | 11 |  |
| `ThetaLift.Kernels.DefiniteKernelScale` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelSize` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.LowerRow.BlockResidueLevel` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.LowerRow.GoodProjectionLifts` | 9 | 56% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 2 |  |  |  | 5 |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.InclusionPointDatum` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.RowChain` | 26 | 69% | 共有 | 1 |  | 7 |  |  |  |  |  |  |  | 18 |  |
| `ThetaLift.LowerRow.RowChainLift` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.LowerRow.RowLiftData` | 14 | 57% | 共有 | 1 |  | 5 |  |  |  |  |  |  |  | 8 |  |
| `ThetaLift.LowerRow.RowResidueLevel` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `ThetaLift.LowerRow.TargetLattice` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ThetaLift.PairLifts.AlgebraicPart` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartIntegrality` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartJetBounds` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CentralTranslations` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterLiftNorm` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterPairLift` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CriticalCharacterPairLift` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.MonomialWeylCoefficients` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.NormalizedPairLiftExpansion` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftConjugateNorm` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftGaloisEquivariance` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftLocalFactors` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.RankOneProjectionBound` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.TameCharacterMeasures` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.AdjointThetaLift` | 26 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 26 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ChainGoodLifts` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.DescentPairOfData` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.LiftHeckePolynomials` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ParamWOrdering` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.TwistGoodLifts` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainConjugateNorm` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  | 1 |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainDatumExpansion` | 25 | 56% | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq |  | 5 |  |  |  |  | 14 |  |  |  | 6 |  |
| `ThetaLift.UpperRow.ChainValuation` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ColumnLiftData` | 40 | 92% | 共有 |  | 1 | 1 |  | 1 |  |  |  |  |  | 37 |  |
| `ThetaLift.UpperRow.FinalRestriction` | 4 | 100% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.FlipScaleOfData` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.HeckeTransfer` | 23 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 23 |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.LiftLawsModuloN` | 26 | 96% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.LiftsAtLevelPrime` | 15 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 15 |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.RamifiedLiftVanishing` | 5 | 80% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.RankTwistSpaceCharacter` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.TranslationSupport` | 4 | 50% | シーソー恒等式 |  | 1 | 2 |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.DiagramComparison` | 15 | 93% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 14 |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation` | 4 | 50% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.GainComparison` | 10 | 40% | New.Data.sum_allowedLoss_mul_log_le |  | 3 |  |  |  | 4 |  |  |  |  | 3 |  |
| `UpperBound.Divisibility.LevelPrime.ColengthAtLevel` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation` | 5 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ValuationAtLevel` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.NeighborLiftValuation` | 18 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 18 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.PrimeLossTotals` | 30 | 43% | New.Data.sum_allowedLoss_mul_log_le |  | 4 |  |  |  | 13 |  |  |  |  | 13 |  |
| `UpperBound.Divisibility.RestrictedChainValuation` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.SourceMinorCoordinates` | 6 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.StandardLiftValuation` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.GainExponentBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincare` | 5 | 80% | 共有 |  | 1 |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.ProjectedPoincareIndex` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareLocalBounds` | 4 | 75% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.ProjectedPoincareMinors` | 7 | 71% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareNorm` | 5 | 60% | 共有 |  |  |  |  | 2 |  |  |  |  |  | 3 |  |
| `UpperBound.Seesaw.AdmissibleChainData` | 16 | 100% | シーソー恒等式 |  |  | 16 |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 18 | 89% | シーソー恒等式 |  |  | 16 |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.Sandwich` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 9 | 78% | シーソー恒等式 |  |  | 7 |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.UnfoldingStageEvaluation` | 19 | 79% | シーソー恒等式 |  |  | 15 |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Seesaw.UnfoldingStages` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.WeightedLevelClasses` | 27 | 100% | シーソー恒等式 |  |  | 27 |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ChainSize` | 8 | 75% | 共有 |  |  |  |  | 2 |  |  |  |  |  | 6 |  |
| `UpperBound.Size.CompositeLiftSize` | 10 | 60% | 共有 |  |  |  |  | 4 |  |  |  |  |  | 6 |  |
| `UpperBound.TheoremASpanning` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  | 1 |  |  |  |  |  |  |  |
| `YoungDiagram.General.GridIndices` | 5 | 80% | 共有 | 1 |  |  |  |  |  |  |  |  |  | 4 |  |
| `YoungDiagram.General.GridMatching` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.GridParameters` | 4 | 75% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.RowBasis` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.General.TowerWeights` | 13 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.CornerCounts` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Grids.DescentCentres` | 6 | 67% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  | 2 |  |
| `YoungDiagram.Grids.GridCentres` | 16 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `YoungDiagram.Grids.GridInterlacing` | 9 | 67% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.Grids.GridNodes` | 27 | 52% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.Parameters` | 12 | 75% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.Grids.SteepNumbering` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.Grids.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Indices.IndexCounts` | 3 | 67% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.LabelsAndIndexTypes` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Indices.LiftRanks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.RowIndices` | 10 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.Indices.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Parameters.GridCentres` | 6 | 50% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Sizes.RowCosts` | 2 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  | 2 |  |  |  |  |  |  |  |
| `YoungDiagram.Sizes.RowSize` | 13 | 69% | 共有 |  |  |  |  | 4 |  |  |  |  |  | 9 |  |
| `YoungDiagram.Sizes.SourceBoxCounts` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Sizes.SourceColumnBounds` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Sizes.TruncatedDiagramCounts` | 7 | 57% | 共有 |  | 1 |  |  |  | 2 |  |  |  |  | 4 |  |
| `YoungDiagram.Weights.SourceDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Weights.WeightColumns` | 19 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 19 |  |
| `YoungDiagram.Weights.WeightParameters` | 30 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  | 30 |  |
| `YoungDiagram.Weights.Weights` | 6 | 67% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  | 4 |  |  |  |  |  | 2 |  |

ファイル 280。純度 100% のファイル 210、80% 以上 232、50% 未満 4。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.sum_allowedLoss_mul_log_le | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LowerBound` | 1548 | 1543 |  |  |  |  |  |  |  |  |  | 5 |  |
| `NumberTheory` | 478 | 96 | 52 | 8 |  | 3 | 5 |  |  |  |  | 174 | 140 |
| `ThetaLift` | 450 | 232 | 78 | 24 |  | 7 |  | 14 |  |  |  | 95 |  |
| `UpperBound` | 269 |  | 95 | 95 |  | 9 | 17 |  |  |  |  | 53 |  |
| `AutomorphicForm` | 253 | 52 | 37 | 20 |  | 5 |  |  | 11 | 1 | 9 | 118 |  |
| `YoungDiagram` | 220 | 45 | 2 |  |  | 10 | 2 |  |  |  |  | 161 |  |
| `Setting` | 209 | 3 | 2 |  | 5 |  |  |  |  |  | 1 | 109 | 89 |
| `BesselPoincare` | 94 |  |  |  | 45 |  |  |  |  | 7 |  | 42 |  |
| `JetEstimates` | 30 | 30 |  |  |  |  |  |  |  |  |  |  |  |
| `OneSidedBound` | 9 |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `MainInequality` | 8 |  |  |  |  |  |  |  |  | 3 |  | 5 |  |
| `Criterion` | 1 |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `LinearAlgebra` | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| New.Data.integral_forms_long_of_targetIndexNorm_le | 2001 | 147 | 7 | LowerBound 1543、ThetaLift 232、NumberTheory 96、AutomorphicForm 52 |
| New.Data.exists_targetMinorCoordinates_projectedPoincare | 267 | 41 | 7 | UpperBound 95、ThetaLift 78、NumberTheory 52、AutomorphicForm 37 |
| シーソー恒等式 | 147 | 23 | 4 | UpperBound 95、ThetaLift 24、AutomorphicForm 20、NumberTheory 8 |
| New.Data.instHasLevelAndSizeBoundsEFilling | 50 | 5 | 2 | BesselPoincare 45、Setting 5 |
| New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 34 | 12 | 5 | YoungDiagram 10、UpperBound 9、ThetaLift 7、AutomorphicForm 5 |
| New.Data.sum_allowedLoss_mul_log_le | 24 | 4 | 3 | UpperBound 17、NumberTheory 5、YoungDiagram 2 |
| New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | 14 | 1 | 1 | ThetaLift 14 |
| New.Data.le_finrank_ramifiedSourceForm | 11 | 2 | 1 | AutomorphicForm 11 |
| New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | 11 | 4 | 3 | BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| New.Data.trace_heckeOnGood_eq | 10 | 3 | 2 | AutomorphicForm 9、Setting 1 |


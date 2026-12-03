# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### New.Data.integral_forms_long_of_targetIndexNorm_le：`New.Data.integral_forms_long_of_targetIndexNorm_le`（2492）

- `New.Data.integral_forms_long_of_targetIndexNorm_le` ［2492］ ｛LowerBound.TheoremC｝
  - `New.Data.isComparisonOperator_comparisonOp` ［308］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
    - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` ［96］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.ProductsSpan｝
      - `New.Data.carrierCoefficientIntegral_spec` ［35］ ｛LowerBound.ComparisonOperators.ProductsSpan｝
        - `New.Data.averagedKernelDatum_error_le` → `New.Rows.averagedKernelDatum_spec` ［15］ ｛LowerBound.ComparisonOperators.ProductsSpan、LowerBound.ComparisonOperators.SparseThetaSums｝
          - （小さい子 5、計 10 宣言）
        - （小さい子 15、計 19 宣言）
      - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛LowerBound.ComparisonOperators.ThetaKernelIsolation｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 40、計 52 宣言）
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
    - `New.Data.coe_adjoint_singleLift` ［5］ ｛ThetaLift.SingleLifts.AdjointThetaLift｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 76、計 81 宣言）
  - `New.Data.mainPairTestCoefficient_spec` ［306］ ｛LowerBound.HeckeValues.TestFormPairings｝
    - `New.Data.sharpnessVacuumScale_spec` ［258］ ｛JetEstimates.Sharpness.AdmissibleData｝
      - `New.Data.sharpnessVacuumScale_spec_of_degreeConditions` ［242］ ｛JetEstimates.Sharpness.AdmissibleData｝
        - `New.sharpnessVacuumScale_spec_of_tightFrame` ［157］ ｛JetEstimates.Sharpness.BoundAttained｝
          - `New.leastValLE_twelve_of_couplings` ［128］ ｛JetEstimates.Sharpness.GeneralCases｝
            - `New.CMLattice.leastValLE_six_of_isCouplingFamily` → `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily` ［50］ ｛ThetaFunction.LeastValuation、ThetaFunction.LeastValuation.Couplings｝
              - `New.IsCouplingFamily.norm_coeff_pairExponent` ［29］ ｛ThetaFunction.LeastValuation.Couplings｝
                - `New.IsCouplingFamily.norm_coeff_powerDegree` → `New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` ［15］ ｛ThetaFunction.LeastValuation.Couplings ×2｝
                  - `New.residue_coeff_pderiv_couplingSum_eq` ［6］ ｛ThetaFunction.General.CouplingNormalForm｝
                    - （小さい子 2、計 5 宣言）
                  - （小さい子 5、計 6 宣言）
                - `New.copyDeriv_spec` ［7］ ｛ThetaFunction.LeastValuation.Couplings｝
                  - （小さい子 4、計 6 宣言）
                - （小さい子 6、計 6 宣言）
              - （小さい子 12、計 16 宣言）
            - `New.CMLattice.leastValLE_of_unit_coefficients` ［26］ ｛ThetaFunction.LeastValuation｝
              - `New.CMLattice.katz_divisibility_bound` ［18］ ｛ThetaFunction.CurveTheta.OneCurve｝
                - `New.CMLattice.maxDerivNorm_add_le` ［5］ ｛ThetaFunction.CurveTheta.OneCurve｝
                  - （小さい子 2、計 4 宣言）
                - （小さい子 8、計 12 宣言）
              - （小さい子 7、計 7 宣言）
            - `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees` ［8］ ｛JetEstimates.Sharpness.GeneralCases｝
              - （小さい子 3、計 7 宣言）
            - `New.CMLattice.leastValLE_of_copySubst` ［5］ ｛ThetaFunction.LeastValuation.CoefficientBounds｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 32、計 38 宣言）
          - `New.exists_le_norm_coeff_indicatorDatum` ［16］ ｛JetEstimates.Sharpness.IndicatorValuations｝
            - （小さい子 9、計 15 宣言）
          - （小さい子 11、計 12 宣言）
        - `New.Data.SharpnessDegreeConditions.hasSharpnessCouplings` → `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` ［37］ ｛JetEstimates.Sharpness.AdmissibleData ×2｝
          - `New.Data.partnerMinSum_le` ［7］ ｛NumberTheory.PrimeSums.NearPairs｝
            - （小さい子 5、計 6 宣言）
          - `New.Data.powerDegree_add_partnerDegree_le_of_isNearPair` ［5］ ｛JetEstimates.Sharpness.AdmissibleData｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 20、計 22 宣言）
        - `New.Data.levelFrame_spec` ［18］ ｛JetEstimates.Sharpness.LevelFrame｝
          - `New.Data.shortPairedOrbit_spec` → `New.Data.le_b_of_eq_dualResolutionFactor` ［9］ ｛JetEstimates.Sharpness.LevelFrame ×2｝
            - （小さい子 4、計 7 宣言）
          - `New.Parameters.unitLinearVector_spec` ［6］ ｛ThetaFunction.TightFrames.UnitLinearForm｝
            - （小さい子 2、計 5 宣言）
          - （小さい子 2、計 2 宣言）
        - （小さい子 28、計 29 宣言）
      - `New.Data.IsDegreeInWeightInterval.toSharpnessDegreeConditions` → `New.Data.error_le_padicValNat_lossProduct` ［9］ ｛JetEstimates.Sharpness.AdmissibleData、NumberTheory.PrimeSums.NearPairs｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Data.monomialKernelTestForm_spec` ［29］ ｛LowerBound.HeckeValues.TestFormPairings｝
      - `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` ［7］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 3、計 6 宣言）
      - `New.Data.inner_pointForm_kernelForm` ［7］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 6、計 14 宣言）
    - `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le` → `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le_classBound` ［9］ ｛ThetaLift.PairLifts.AlgebraicPartJetBounds ×2｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.exists_isRegularFamily` → `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［187］ ｛LowerBound.RegularFamily、LowerBound.RegularFamily.TwistAtOnePrime｝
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
    - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` → `New.Data.finrank_goodForm_inf_eigenPart_eq` → `New.Data.exists_heckeSeparatingProduct_coordinates` ［12］ ｛LowerBound.RegularFamily.ProjectionForLifts ×2、AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2、AutomorphicForm.FormSpaces.HeckeEigensystems｝
      - （小さい子 2、計 4 宣言）
    - `New.Selmer.DenominatorLe.norm_inner_starProjection_le` → `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［11］ ｛ThetaLift.PairLifts.RankOneProjectionBound ×2、ThetaLift.PairLifts.CentralTranslations｝
      - （小さい子 5、計 7 宣言）
    - `New.Selmer.exists_isMainSummand_descentPair` ［5］ ｛LowerBound.RegularFamily.MainSummands｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 34、計 41 宣言）
  - `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` → `New.Data.span_short_lifts_eq_top` ［186］ ｛LowerBound.AuxiliaryFormSpanning、LowerBound.AuxiliaryForms.SpanningForms｝
    - `New.Data.lowerChain_integral_and_weylNormSq_le` ［71］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
      - `New.Data.dualPairing_eq_mul_lastPathPeriod` → `New.Data.integral_lowerChainUpTo_eq_lastPathPeriod` → `New.Data.HasPeterssonDiagonalPeriodFormula.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［19］ ｛LowerBound.AuxiliaryForms.LowerChainPairings ×2、LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.GridFirstColumns｝
        - `New.Data.pairing_transposedChain_eq_sum` ［5］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 3、計 6 宣言）
      - `New.Data.lastPathPeriodTermCount_spec` ［13］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
        - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 5、計 7 宣言）
      - `New.Data.lastPathPeriodDenominator_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPathBounds｝
        - （小さい子 3、計 6 宣言）
      - `New.Data.norm_lastPathPeriod_le` ［7］ ｛LowerBound.AuxiliaryForms.LastPathBounds｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 22、計 24 宣言）
    - `New.Data.transposedChainPeterssonMap_range_eq_top` → `New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero` → `New.Data.gridRestrictionPoint_spec` ［67］ ｛LowerBound.AuxiliaryForms.FirstPath ×2、LowerBound.AuxiliaryForms.DeepLevelVanishing｝
      - `New.Exchange.peterssonRestrictPoint_spec` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［52］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction ×2｝
        - `New.Exchange.norm_le_half_of_le_firstMinimum` ［35］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
          - `New.Exchange.norm_realConv_translatedCoeff_le` ［29］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
            - `New.Exchange.norm_poincare_period_sub_le` ［22］ ｛LowerBound.AuxiliaryForms.DeepLevelPeriods｝
              - （小さい子 15、計 21 宣言）
            - （小さい子 6、計 6 宣言）
          - （小さい子 4、計 5 宣言）
        - （小さい子 12、計 15 宣言）
      - `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` ［9］ ｛DiscreteSeries.StationaryPeriod｝
        - （小さい子 8、計 8 宣言）
      - （小さい子 2、計 2 宣言）
    - `New.Data.transposedChainPeterssonMap_spec` → `New.Data.diagonalPeterssonMap_spec` ［6］ ｛LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods｝
      - （小さい子 3、計 4 宣言）
    - `New.Data.gridLevelForm_eq_map_transposedChain` ［5］ ｛LowerBound.AuxiliaryForms.FirstPath｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 29、計 33 宣言）
  - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` ［142］ ｛LowerBound.FalseLifts.PeriodVanishing、LowerBound.FalseLifts.KernelPeriodVanishing ×2｝
    - `New.Rows.descentsVanish_hyperbolicSum` ［132］ ｛LowerBound.FalseLifts.DescentTowerVanishing｝
      - `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［110］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
        - `New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［42］ ｛LowerBound.FalseLifts.DescentKernelAverages｝
          - `New.DescentPair.eq_smul_translatedBlockFn` ［15］ ｛LowerBound.FalseLifts.DescentPointActions｝
            - `New.DescentPair.assembleCompletedBlockColumns_spec` ［7］ ｛LowerBound.FalseLifts.DescentPointActions｝
              - （小さい子 5、計 6 宣言）
            - （小さい子 6、計 7 宣言）
          - （小さい子 18、計 26 宣言）
        - `New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［38］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
          - `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio` ［11］ ｛LowerBound.FalseLifts.FiniteAdelicCosets｝
            - （小さい子 6、計 10 宣言）
          - `New.DescentPair.sum_blockAction_eq_zero` ［7］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - （小さい子 4、計 6 宣言）
          - `New.DescentPair.stdLevelAtPlaceOuterProduct_spec` ［6］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - （小さい子 5、計 5 宣言）
          - （小さい子 12、計 13 宣言）
        - （小さい子 26、計 29 宣言）
      - `New.SiegelWeil.descentsVanish_add_planes` ［19］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep｝
        - `New.SiegelWeil.DescentsVanish.bddAbove_lift` → `New.SiegelWeil.norm_theta_sub_zeroTerm_le_after_translation` ［11］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep ×2｝
          - （小さい子 6、計 7 宣言）
        - （小さい子 3、計 7 宣言）
      - （小さい子 2、計 2 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.exists_transfersPeriods_first_last` ［127］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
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
    - （小さい子 3、計 4 宣言）
  - `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［96］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
    - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［37］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant ×2｝
      - `New.Data.exists_inner_weightedChain_eq` → `New.Exchange.IsTriangle.exists_inner_weightedChain_eq` ［16］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant、LinearAlgebra.WeightedTriangleChains｝
        - （小さい子 8、計 14 宣言）
      - `_private.New.LowerBound.ChainDeterminants.RallisProductDeterminant.0.New.Data.chainGramCoefficient_spec` → `New.Data.lastLevelIndexFactors_spec` ［10］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant、LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 6、計 7 宣言）
    - `New.Data.normDet_goodLift_sq_eq` ［19］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
      - `New.Data.adjoint_singleLift_comp_eq` ［12］ ｛ThetaLift.SingleLifts.AdjointThetaLift｝
        - （小さい子 7、計 11 宣言）
      - `New.Data.det_rallisOnGood_eq` ［5］ ｛LowerBound.ChainDeterminants.RallisHeckeOperator｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` ［18］ ｛LowerBound.ChainDeterminants.RallisHeckeOperator｝
      - （小さい子 13、計 17 宣言）
    - （小さい子 17、計 21 宣言）
  - `New.Data.exists_isTriangle` ［60］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［27］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
      - `New.Data.exists_inner_triangleReversedLift_eq` ［5］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［5］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 12、計 16 宣言）
    - （小さい子 25、計 32 宣言）
  - `New.Rows.exists_gluingLattices` → `New.Rows.DividedSplitting.exists_isGlued` ［28］ ｛LowerBound.ComparisonOperators.GluingData、LowerBound.ComparisonGeometry.GluedLattices｝
    - `New.Rows.DividedSplitting.isGlued_gluedLatticeFromFactors` ［12］ ｛LowerBound.ComparisonGeometry.GluedLattices｝
      - （小さい子 7、計 11 宣言）
    - （小さい子 13、計 14 宣言）
  - `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` → `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` → `New.Data.normSqAt_starProjection_range_goodLift_le` ［23］ ｛LowerBound.SingleLiftVolumeReciprocal、LowerBound.ComparisonOperators.OperatorHeight ×2｝
    - `New.DescentPair.normSqAt_starProjection_le` ［9］ ｛ThetaLift.DescentPair.FalseLifts｝
      - （小さい子 5、計 8 宣言）
    - （小さい子 2、計 5 宣言）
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
  - `New.Data.isBranchingPairing_lastPathBranching` ［20］ ｛LowerBound.AuxiliaryForms.LastPathData｝
    - `New.Data.gridParam_interlace` ［12］ ｛YoungDiagram.Grids.GridInterlacing｝
      - （小さい子 9、計 11 宣言）
    - `New.Exchange.branchingPairingMatrix_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPathData｝
      - （小さい子 5、計 6 宣言）
  - `New.LValueData.inner_pairLift_self_eq_L` ［16］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
    - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 9 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［15］ ｛ThetaLift.SingleLifts.DescentPairOfData ×2｝
    - （小さい子 8、計 13 宣言）
  - `New.Data.triangleFirstLiftRallis_spec` ［13］ ｛LowerBound.ChainDeterminants.FirstTriangleLift｝
    - （小さい子 6、計 12 宣言）
  - `New.Rows.modKernelScale_spec` ［12］ ｛ThetaLift.Kernels.DefiniteKernelSize｝
    - （小さい子 6、計 11 宣言）
  - `New.Data.exists_firstPathPeriodTransfer` → `New.Data.gridPeriodsProportionalTo_lastPathPeriod` ［11］ ｛LowerBound.AuxiliaryForms.LowerChainPairings、LowerBound.AuxiliaryForms.LastPathPeriods｝
    - （小さい子 5、計 9 宣言）
  - `New.Data.isPathDatum_firstPathDatum` ［11］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
    - （小さい子 5、計 10 宣言）
  - `New.DescentPair.isSharp_blockDatum` ［9］ ｛ThetaLift.DescentPair.BlockMass｝
    - （小さい子 4、計 8 宣言）
  - `New.DescentPair.blockDatum_eq_sum_modDatum` ［7］ ｛ThetaLift.DescentPair.FiniteDatum｝
    - （小さい子 4、計 6 宣言）
  - `New.GridPath` ［7］ ｛LowerBound.GridPaths.Paths｝
    - （小さい子 5、計 6 宣言）
  - `New.Data.principalHeckeSplit_mem_heckeAlgebra` ［6］ ｛AutomorphicForm.FormSpaces.HeckeAlgebra｝
    - （小さい子 4、計 5 宣言）
  - `New.Data.iSup_eigenPart_eq_top` ［6］ ｛AutomorphicForm.FormSpaces.HeckeEigensystems｝
    - （小さい子 4、計 5 宣言）
  - `New.Data.CriticalPair.isTameFor_inv_mul_pow` → `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` ［6］ ｛LowerBound.Chain.Moduli ×2｝
    - （小さい子 3、計 4 宣言）
  - `New.Rows.splittingV` ［6］ ｛LowerBound.ComparisonOperators.GluingData｝
    - （小さい子 5、計 5 宣言）
  - `New.Data.norm_padic_normalizedMainPairReciprocal_le` ［5］ ｛LowerBound.HeckeValues.MainPairReciprocal｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq` ［5］ ｛NumberTheory.Twists.LValues.LValueRatios｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.norm_padic_normalizedLiftVolumeReciprocal_le` ［5］ ｛LowerBound.SingleLiftVolumeReciprocal｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 739、計 825 宣言）

### New.Data.exists_targetMinorCoordinates_projectedPoincare：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（618）

- `New.Data.exists_targetMinorCoordinates_projectedPoincare` ［618］ ｛UpperBound.ProjectedPoincareLocalBounds｝
  - `New.Data.targetIndexNorm_projectedPoincare_le` → `New.Data.zpow_smul_projectedPoincare_lift_mem_lattice` ［281］ ｛UpperBound.ProjectedPoincareMinors ×2｝
    - `New.Data.localSourceModule_gauge` ［273］ ｛UpperBound.Divisibility.LocalDivisibility｝
      - `New.Data.gaugeLe_compositeLift_at_N` ［92］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
        - `New.Data.gluedDoubleLiftChainFactor_spec` ［59］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
          - `New.Data.doubleLiftChain_eq_smul_chain` ［53］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
            - `New.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［31］ ｛ThetaLift.UpperRow.LiftLawsModuloN｝
              - `New.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator` → `New.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum` ［9］ ｛ThetaLift.UpperRow.LiftLawsModuloN ×2｝
                - （小さい子 7、計 7 宣言）
              - （小さい子 15、計 21 宣言）
            - `New.Data.liftInPairs_gluedDoubleLiftDatum` → `New.IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` ［9］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime、ThetaLift.Chains.Gluing｝
              - （小さい子 5、計 7 宣言）
            - （小さい子 9、計 12 宣言）
          - `New.Data.norm_gluedDoubleLiftChainFactor_le_liftWeights` ［5］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
            - （小さい子 3、計 4 宣言）
        - `New.Data.gaugeLe_compositeLift_at_N_mul` ［19］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
          - `New.Data.schrodingerOpAtN_directDatum_mem_raises` ［9］ ｛UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation｝
            - （小さい子 5、計 8 宣言）
          - （小さい子 4、計 9 宣言）
        - （小さい子 13、計 13 宣言）
      - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［68］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation ×2｝
        - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` ［58］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
          - `New.Data.IsWeakChainDatum.datumTransferProduct_spec` ［38］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
            - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` → `New.omega_ofSplitPlaces_mem_raises_of_neighbors` ［18］ ｛UpperBound.Divisibility.NeighborLiftValuation ×2｝
              - （小さい子 10、計 13 宣言）
            - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` → `New.Data.heckeTransferCoeff_spec` → `New.Data.chainTransferCoeff_spec` → `New.Data.scaledLiftTransferCoeff_spec` ［10］ ｛ThetaLift.UpperRow.HeckeTransfer ×4｝
              - （小さい子 3、計 5 宣言）
            - （小さい子 8、計 9 宣言）
          - （小さい子 15、計 19 宣言）
        - （小さい子 3、計 5 宣言）
      - `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss` ［68］ ｛JetEstimates.Divisibility.VacuumJetBounds｝
        - `New.Parameters.norm_jet_minorProd_le_of_charges_factorialLoss` ［58］ ｛JetEstimates.Divisibility.MinorJetDivisibility｝
          - `New.exists_congruenceDirectionInputs` ［35］ ｛JetEstimates.Divisibility.NullFrames｝
            - `New.directionRowOperations_congruence_spec` ［14］ ｛JetEstimates.Divisibility.NullFrames｝
              - （小さい子 9、計 13 宣言）
            - （小さい子 18、計 20 宣言）
          - （小さい子 11、計 22 宣言）
        - （小さい子 5、計 9 宣言）
      - `New.Data.le_divisibilityBound_sub_liftDiagramLoss` ［19］ ｛UpperBound.Divisibility.GainComparison｝
        - `New.le_divisibilityBound_for_diagrams` ［14］ ｛UpperBound.Divisibility.DiagramComparison｝
          - （小さい子 8、計 13 宣言）
        - （小さい子 3、計 4 宣言）
      - `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` ［5］ ｛UpperBound.Divisibility.RestrictedChainValuation｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 17、計 20 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Data.exists_sourceColengthNorms` → `New.Data.exists_localSourceModule_colengthNorm` ［264］ ｛UpperBound.ProjectedPoincareLocalBounds ×2｝
    - `New.Data.exists_exceptionalSourceCoordinates` ［217］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates｝
      - `_private.New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates.0.New.Data.IsMarked.exists_truncatedColengthMatrix_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［211］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates、UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
        - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［183］ ｛AutomorphicForm.SourceForms.HeckeEdgeCoordinates｝
          - `New.Average.invariantAverage_spec` ［25］ ｛LinearAlgebra.LeviSchur.InvariantAverage｝
            - （小さい子 13、計 24 宣言）
          - `New.prod_mul_volume_real_inter_degreeSlab` → `New.volume_real_inter_degreeSlab_eq_signed_sum` ［19］ ｛LinearAlgebra.InterlacingGeometry.PieriCone ×2｝
            - （小さい子 9、計 14 宣言）
          - `New.Average.adjointWeight_spec` ［5］ ｛LinearAlgebra.LeviSchur.AdjointWeights｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 116、計 133 宣言）
        - `New.Data.IsMarked.markedFrobeniusCycle` ［7］ ｛NumberTheory.Marked.MarkedPlaces｝
          - （小さい子 4、計 6 宣言）
        - `New.Data.isLargeDegree_of_le_card` ［6］ ｛UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
          - （小さい子 2、計 5 宣言）
        - （小さい子 8、計 11 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Data.exists_sourceCoordinates_at_levelPrime` ［24］ ｛UpperBound.Divisibility.SourceMinorCoordinates｝
      - `New.Data.upOperator_mem_sourceForm` ［9］ ｛AutomorphicForm.SourceForms.LevelPrimeSourceForms｝
        - （小さい子 5、計 8 宣言）
      - `New.Data.localSourceModule_colengthDvd_at_levelPrime` → `New.Data.upIntegralExponent_spec` ［8］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.LevelPrime.ColengthAtLevel｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 6、計 6 宣言）
    - （小さい子 17、計 20 宣言）
  - （小さい子 62、計 72 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（486）

- `New.Data.seesaw_identity` ［486］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.gluedVacuumScale_seesawDatum_spec` ［172］ ｛UpperBound.Seesaw.AdmissibleChainData｝
    - `New.Data.gluedVacuumScale_spec` → `New.Data.evaluatedDatumScale_spec` ［163］ ｛UpperBound.Seesaw.AdmissibleChainData ×2｝
      - `New.Data.isAdmissibleEval_doubleLiftEvalY` ［142］ ｛UpperBound.Seesaw.AdmissibleChainData｝
        - `New.Seesaw.isAdmissibleEval_finEval` ［120］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation｝
          - `New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec` ［29］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation｝
            - `New.Seesaw.DoubleLiftData.zeroTermLattice_splitting_eq` → `New.Seesaw.zeroTermLattice_eq_map_of_le` ［7］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation、ThetaLift.EdgePairs.Evaluation｝
              - （小さい子 2、計 5 宣言）
            - （小さい子 12、計 21 宣言）
          - `New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep` ［17］ ｛ThetaLift.EdgePairs.NeighbourVacuum｝
            - `New.Seesaw.neighbourTranslationPhase_spec` ［5］ ｛ThetaLift.EdgePairs.NeighbourVacuum｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 9、計 11 宣言）
          - `New.Seesaw.DoubleLiftData.conjTranspose_iFin_mulVec_mem` → `New.Seesaw.DoubleLiftData.conjTranspose_latticeLift_mulVec_mem` → `New.Seesaw.DoubleLiftData.evalAt_neighbourLift_eq_zero` ［8］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation ×3｝
            - （小さい子 1、計 4 宣言）
          - `New.Seesaw.DoubleLiftData.isIntMatrix_latticeLift` → `New.Seesaw.isNeighbourVector_col_neighbourMatrix` ［7］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation、ThetaLift.EdgePairs.NeighbourLattice｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 48、計 58 宣言）
        - （小さい子 19、計 21 宣言）
      - `New.Data.isAdmissibleCombination_arrowProduct_translatedPointDatumY` → `New.Data.isAdmissibleCombination_translatedPointDatumY` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、ThetaLift.LowerRow.RowLiftData｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 4、計 4 宣言）
    - `New.Data.isAdmissibleCombination_cutSum` → `New.Data.isAdmissibleCombination_cutSumAt` ［7］ ｛UpperBound.Seesaw.WeightedLevelClasses ×2｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.lowerChainCutScale_spec` ［103］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［70］ ｛UpperBound.Seesaw.UnfoldingStages｝
      - `New.Data.map_stringMapFin_latticePlus_gradingY` → `New.Grading.SpansLattice.map_stringMapFin_latticePlus` ［13］ ｛AutomorphicForm.Spaces.LiftTowerGrading、AutomorphicForm.Spaces.StandardLines｝
        - （小さい子 5、計 8 宣言）
      - `New.Grading.smul_map_stringMapFin_latticePlus_le` ［12］ ｛ThetaLift.EdgePairs.ZeroTermLatticeMaps｝
        - （小さい子 7、計 11 宣言）
      - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` → `New.Data.doubleLiftChain_eq_zero_of_ramified` ［9］ ｛UpperBound.Seesaw.UnfoldingStages、ThetaLift.UpperRow.RamifiedLiftVanishing｝
        - （小さい子 1、計 4 宣言）
      - `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt` → `New.Grading.SpansLattice.odd_and_exists_place_of_notMem_latticeMinus` ［9］ ｛UpperBound.Seesaw.Sandwich、AutomorphicForm.Spaces.StandardLines｝
        - （小さい子 6、計 6 宣言）
      - `New.Grading.SpansLattice.mem_lattice_iff` ［6］ ｛AutomorphicForm.Spaces.StandardLines｝
        - （小さい子 2、計 5 宣言）
      - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 13、計 15 宣言）
    - `New.Data.integral_mul_liftY_poincareAt` → `New.Data.integral_mul_poincareAt` ［10］ ｛UpperBound.Seesaw.SeesawIdentity、AutomorphicForm.PoincareMap｝
      - （小さい子 4、計 5 宣言）
    - `New.Grading.cutIntegral_spec` ［7］ ｛AutomorphicForm.General.IntegralAsCosetSum｝
      - （小さい子 6、計 6 宣言）
    - （小さい子 13、計 15 宣言）
  - `New.Data.exists_unfoldStage_eq_algFormCoeff` → `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` ［24］ ｛UpperBound.Seesaw.UnfoldingStageEvaluation ×2｝
    - `_private.New.UpperBound.Seesaw.UnfoldingStageEvaluation.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn` → `New.Seesaw.DoubleLiftData.doubleBesselMeanFactor_spec` ［16］ ｛UpperBound.Seesaw.UnfoldingStageEvaluation、ThetaLift.EdgePairs.BesselConstantTerms｝
      - `New.Seesaw.DoubleLiftData.zeroTerm_stackedStringMap_planes` ［7］ ｛ThetaLift.EdgePairs.BesselConstantTerms｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 5、計 5 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Data.exists_positiveStageCuts` → `New.Data.isIntegralBoundedOrbitCover_coverCut` → `New.Seesaw.coverCut_spec` ［12］ ｛UpperBound.Seesaw.WeightedLevelClasses ×2、AutomorphicForm.General.IntegralAsCosetSum｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、UpperBound.Seesaw.WeightedLevelClasses ×3｝
    - （小さい子 4、計 6 宣言）
  - `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 5、計 5 宣言）
  - `New.Seesaw.GradeZeroPart.splitting` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 132、計 150 宣言）

### New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（202）

- `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` ［202］ ｛DiscreteSeries.StationaryPeriod｝
  - `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` ［197］ ｛DiscreteSeries.StationaryPeriod｝
    - `New.DiscreteSeries.IsLaplaceDatum.laplace_method` ［172］ ｛DiscreteSeries.LaplaceMethod｝
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add` ［159］ ｛DiscreteSeries.LaplaceMethod ×3｝
        - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near` ［109］ ｛DiscreteSeries.LaplaceMethod｝
          - `New.DiscreteSeries.gaussianAmplitude_spec` ［99］ ｛DiscreteSeries.Laplace.GaussianShape｝
            - `New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp` → `New.DiscreteSeries.weightMinors_conj_triangularCorrectedExp_eq_cexp` → `New.DiscreteSeries.principalMinor_conj_triangularCorrectedExp_eq_cexp` ［66］ ｛DiscreteSeries.Laplace.GaussianShape ×2、DiscreteSeries.Minors.NearIdentity｝
              - `New.DiscreteSeries.det_one_add_proj_mul_eq_exp` ［42］ ｛DiscreteSeries.Minors.SecondOrder｝
                - `New.DiscreteSeries.expMinorError_spec` ［16］ ｛DiscreteSeries.Minors.SecondOrder｝
                  - （小さい子 10、計 15 宣言）
                - `New.DiscreteSeries.norm_logMinorRemainder_le` ［16］ ｛DiscreteSeries.Minors.SecondOrder｝
                  - （小さい子 10、計 15 宣言）
                - （小さい子 8、計 9 宣言）
              - `New.DiscreteSeries.norm_crossTraceSum_sub_le` ［5］ ｛DiscreteSeries.Minors.NearIdentity｝
                - （小さい子 1、計 4 宣言）
              - （小さい子 7、計 12 宣言）
            - `New.DiscreteSeries.flenstedJensen_triangularCorrectedExp` ［7］ ｛DiscreteSeries.Minors.NearIdentity｝
              - （小さい子 5、計 6 宣言）
            - `New.DiscreteSeries.norm_weightMinors_sq_le_exp` ［5］ ｛DiscreteSeries.Laplace.GaussianShape｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 19、計 20 宣言）
          - `New.DiscreteSeries.IsLaplaceDatum.laplaceIntegrand_eq_mul_dsCoeff_div_exp` ［5］ ｛DiscreteSeries.LaplaceMethod｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 4、計 4 宣言）
        - `New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec` ［32］ ｛DiscreteSeries.Laplace.Localization｝
          - `New.DiscreteSeries.IsLaplaceDatum.blockTranslate_spec` ［12］ ｛DiscreteSeries.Laplace.Localization｝
            - （小さい子 9、計 11 宣言）
          - （小さい子 12、計 19 宣言）
        - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_of_far` ［6］ ｛DiscreteSeries.LaplaceMethod｝
          - （小さい子 2、計 5 宣言）
        - （小さい子 5、計 5 宣言）
      - （小さい子 10、計 12 宣言）
    - `New.DiscreteSeries.IsStationary.isLaplaceDatum` ［16］ ｛DiscreteSeries.StationaryPeriod｝
      - （小さい子 8、計 15 宣言）
    - （小さい子 8、計 8 宣言）
  - （小さい子 3、計 4 宣言）

### New.Parameters.hasNormalForm_atRoot：`New.Parameters.hasNormalForm_atRoot`（58）

- `New.Parameters.hasNormalForm_atRoot` ［58］ ｛ThetaFunction.ThetaProducts.NormalForm｝
  - `New.CMLattice.exponentAtRoot_spec` ［20］ ｛ThetaFunction.CurveTheta.Exponent｝
    - `New.CMLattice.inertExponentTsum_spec` → `New.CMLattice.norm_coeff_exponentSeries_eq_one` → `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one` → `New.CMLattice.norm_coeff_pow_taylorVia_translatedX_lt_one` ［13］ ｛ThetaFunction.CurveTheta.Exponent ×2、ThetaFunction.CurveTheta.FrobeniusCongruence ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 4、計 6 宣言）
  - `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` → `New.Parameters.dvd_pow_sub_sum_partner` → `New.Parameters.norm_conj_pow_sub_partner_le` ［12］ ｛ThetaFunction.ThetaProducts.NormalForm ×3｝
    - （小さい子 4、計 7 宣言）
  - （小さい子 20、計 25 宣言）

### New.DiscreteSeries.IsSteep.stationaryMatrices_spec：`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`（53）

- `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` ［53］ ｛DiscreteSeries.Positions.Stationary｝
  - `New.DiscreteSeries.IsSteep.isPosition` ［11］ ｛DiscreteSeries.Positions.Stationary｝
    - `New.DiscreteSeries.IsSteep.gram_positionIsometry_inr` ［6］ ｛DiscreteSeries.Positions.Stationary｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 4 宣言）
  - （小さい子 32、計 41 宣言）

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

### New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top：`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`（37）

- `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` ［37］ ｛UpperBound.TheoremASpanning｝
  - `New.Data.normSqAt_projectedPoincare_le` ［31］ ｛UpperBound.ProjectedPoincareNorm｝
    - `New.Data.weylNormSq_compositeLift_le` → `New.Data.weylNormSq_restrictedChain_le` ［24］ ｛UpperBound.Size.CompositeLiftSize ×2｝
      - `New.Data.sum_rowSizeSum_le` ［6］ ｛YoungDiagram.Sizes.RowSize｝
        - （小さい子 3、計 5 宣言）
      - `New.Data.weylNormSq_chainCombination_le` ［5］ ｛UpperBound.Size.ChainSize｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.sum_branchExponent` ［5］ ｛YoungDiagram.Weights.Weights｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 3、計 6 宣言）
    - `New.Data.normSqAt_lowerChainAtLevel_goodProjTranslate_le` ［5］ ｛ThetaLift.LowerRow.GoodProjectionLifts｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.span_isShort_ramifiedSourceForm_eq_top` ［5］ ｛AutomorphicForm.SourceForms.RamifiedShortSpanning｝
    - （小さい子 3、計 4 宣言）

### New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul：`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（37）

- `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` ［37］ ｛ThetaFunction.JetNormalForm｝
  - （小さい子 28、計 36 宣言）

### New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le：`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（34）

- `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` ［34］ ｛MainInequality.Application.SecondMoment ×2｝
  - `New.sum_height_inv_cube_le` → `New.sum_weight_filter_denominator_eq_le` ［19］ ｛NumberTheory.General.FrequencySums ×2｝
    - `New.sum_coset_weight_le` ［9］ ｛NumberTheory.General.FrequencySums｝
      - （小さい子 5、計 8 宣言）
    - （小さい子 7、計 7 宣言）
  - `New.Data.filling_hasBesselLocalBounds` → `New.Data.besselSystem_hasLocalBounds` ［6］ ｛BesselPoincare.LocalBesselSystems ×2｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 5、計 5 宣言）

### New.Data.sum_allowedLoss_mul_log_le：`New.Data.sum_allowedLoss_mul_log_le`（26）

- `New.Data.sum_allowedLoss_mul_log_le` ［26］ ｛UpperBound.Divisibility.PrimeLossTotals｝
  - `New.Data.chainDiagramLoss_le` → `New.Data.liftDiagramLoss_le` ［8］ ｛UpperBound.Divisibility.GainComparison ×2｝
    - （小さい子 4、計 6 宣言）
  - （小さい子 9、計 17 宣言）

### New.Parameters.norm_jet_le_of_isVacuumCombination：`New.Parameters.norm_jet_le_of_isVacuumCombination`（21）

- `New.Parameters.norm_jet_le_of_isVacuumCombination` → `New.Parameters.norm_jet_translate_le` ［21］ ｛JetEstimates.Size.GaloisJetBounds ×2｝
  - `New.Parameters.IsJetConjugation.norm_map_intVacuum_le` → `New.Parameters.IsJetConjugation.norm_map_intVacuum_le_packing` → `New.Parameters.norm_omega_vac_le_packing` ［12］ ｛ThetaFunction.GaloisConjugation ×2、ThetaFunction.Galois.JetConjugationData｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 5、計 6 宣言）

### New.Parameters.norm_jet_jetSeries_le_one：`New.Parameters.norm_jet_jetSeries_le_one`（20）

- `New.Parameters.norm_jet_jetSeries_le_one` ［20］ ｛JetEstimates.Divisibility.VacuumJetBounds｝
  - `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` ［12］ ｛ThetaFunction.ThetaProducts.ProductJetIntegrality｝
    - `New.CMLattice.pderiv_mem_jetRing` ［5］ ｛ThetaFunction.ThetaProducts.JetRing｝
      - （小さい子 4、計 4 宣言）
    - （小さい子 6、計 6 宣言）
  - `New.Parameters.norm_periodFactor_mul_daggerForms_le_one` ［6］ ｛ThetaFunction.Bridge.Scale｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 1、計 1 宣言）

### New.Parameters.pairedOrbitLength_spec：`New.Parameters.pairedOrbitLength_spec`（20）

- `New.Parameters.pairedOrbitLength_spec` ［20］ ｛NumberTheory.Field.CyclotomicFrames｝
  - `New.Parameters.pairedOrbitVector_spec` ［12］ ｛NumberTheory.Field.CyclotomicFrames｝
    - `New.Parameters.isTightFrame_sumElim_inv_pow_orbit` ［6］ ｛NumberTheory.Field.CyclotomicFrames｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 6、計 7 宣言）

### New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq：`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`（16）

- `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` ［16］ ｛ThetaLift.UpperRow.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛ThetaLift.UpperRow.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 7、計 8 宣言）

### New.Data.le_finrank_ramifiedSourceForm：`New.Data.le_finrank_ramifiedSourceForm`（16）

- `New.Data.le_finrank_ramifiedSourceForm` ［16］ ｛AutomorphicForm.SourceForms.RamificationDimensions｝
  - `New.Data.le_finrank_ramifiedSourceForm_of_scalingIndices` → `New.Data.finrank_ker_ramifyingOp_le_sum` → `New.Data.finrank_ker_one_sub_scalingGenerator_eq` ［8］ ｛AutomorphicForm.SourceForms.RamificationDimensions、AutomorphicForm.SourceForms.RamificationProjection ×2｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 6、計 7 宣言）

### New.Parameters.exists_isJetConjugation：`New.Parameters.exists_isJetConjugation`（13）

- `New.Parameters.exists_isJetConjugation` → `New.Parameters.exists_isJetConjugate_translates` ［13］ ｛ThetaFunction.GaloisConjugation、ThetaFunction.Galois.ConjugateTranslates｝
  - `New.Parameters.IsThetaProduct.isJetConjugate_translates_of_taylorVia` ［6］ ｛ThetaFunction.Galois.ConjugateTranslates｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 3、計 4 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（12）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［12］ ｛AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2｝
  - （小さい子 7、計 8 宣言）

### New.CMLattice.negLogThetaFrobeniusQuotient_spec：`New.CMLattice.negLogThetaFrobeniusQuotient_spec`（12）

- `New.CMLattice.negLogThetaFrobeniusQuotient_spec` → `New.CMLattice.thetaRescaleQuotientSubOneDivPrime_spec` → `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` ［12］ ｛ThetaFunction.CurveTheta.FrobeniusCongruence ×3｝
  - （小さい子 2、計 5 宣言）

### New.CMLattice.exponentCongruenceCoeff_spec：`New.CMLattice.exponentCongruenceCoeff_spec`（11）

- `New.CMLattice.exponentCongruenceCoeff_spec` ［11］ ｛ThetaFunction.CurveTheta.Exponent｝
  - `New.CMLattice.exponentFrobeniusTail_spec` ［5］ ｛ThetaFunction.CurveTheta.Exponent｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 5、計 5 宣言）

### New.exists_few_translates_finrank_map_ge：`New.exists_few_translates_finrank_map_ge`（11）

- `New.exists_few_translates_finrank_map_ge` ［11］ ｛LinearAlgebra.TheoremB｝
  - `New.HasSmallPreimageFinrank.exists_few_le_finrank_iSup_range` ［5］ ｛LinearAlgebra.FewTranslates｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 3、計 5 宣言）

### New.Data.compositeLiftLogError_le_errorUnit：`New.Data.compositeLiftLogError_le_errorUnit`（11）

- `New.Data.compositeLiftLogError_le_errorUnit` ［11］ ｛UpperBound.Size.CompositeLiftSize｝
  - `New.Data.card_aPlaces_mul_excess_le` → `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` ［6］ ｛NumberTheory.PrimeSums.PrimeSumRemainder ×2｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 3、計 4 宣言）

### New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt：`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`（11）

- `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` → `New.Seesaw.isUnimodular_gradedLatticeBasis_gram` ［11］ ｛AutomorphicForm.Spaces.GradedLiftSpaces、AutomorphicForm.Spaces.GradedLattices｝
  - （小さい子 9、計 9 宣言）

### New.Parameters.instWeilDataE：`New.Parameters.instWeilDataE`（10）

- `New.Parameters.instWeilDataE` ［10］ ｛NumberTheory.Field.WeilData｝
  - （小さい子 6、計 9 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Parameters.hasNormalForm_atRoot | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | New.Data.sum_allowedLoss_mul_log_le | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Parameters.pairedOrbitLength_spec | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Parameters.exists_isJetConjugation | New.Data.trace_heckeOnGood_eq | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.CMLattice.exponentCongruenceCoeff_spec | New.exists_few_translates_finrank_map_ge | New.Data.compositeLiftLogError_le_errorUnit | New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | New.Parameters.instWeilDataE | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AutomorphicForm.FormSpaces.ClassNumberBounds` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.GoodFormMultiplicities` | 10 | 50% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.FormSpaces.GoodLevelDimension` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.GoodProjection` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.FormSpaces.GoodTypes` | 7 | 57% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.HeckeAlgebra` | 24 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.HeckeEigensystems` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalForms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.PrincipalHeckeActions` | 9 | 56% | New.Data.trace_heckeOnGood_eq | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelDimension` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelTrace` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.CentralTranslation` | 6 | 67% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.ClassCount` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.General.CyclicAverages` | 6 | 83% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.General.FreeLevelCoordinates` | 3 | 67% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.General.FreeLevelTrace` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.General.GaugeBounds` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.IntegralAsCosetSum` | 20 | 100% | シーソー恒等式 |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.LastRowCongruence` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.General.LevelTrace` | 9 | 56% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.General.LocalCongruenceConjugation` | 2 | 100% | シーソー恒等式 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.LocalScalingUnits` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.General.ModulusQuotientValuation` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.ShortForms` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `AutomorphicForm.General.SphericalHeckeAction` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.SphericalHeckeAtSplitPlace` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.StandardLevelBlocks` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.TraceTupleIdempotent` | 2 | 100% | New.Data.trace_heckeOnGood_eq |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.UpOperator` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ChosenLevel` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Levels.ChosenLevelPlaces` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ExchangeModuli` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.FirstFactorModulus` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.GluedLevel` | 5 | 100% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.SourceForms` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.SourceLevel` | 5 | 80% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.SourceLevelMembership` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevelContainment` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevels` | 13 | 54% | シーソー恒等式 | 1 |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.PoincareMap` | 6 | 83% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.Integrality` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.SourceForms.LevelPrimeColength` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.LevelPrimeSourceForms` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.MarkedHeckeOperators` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.RamificationDimensions` | 3 | 67% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.SourceForms.RamificationProjection` | 33 | 73% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  | 24 |  |
| `AutomorphicForm.SourceForms.RamifiedShortSpanning` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.SourceForms.ScalingPrimitives` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `AutomorphicForm.Spaces.Forms` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Spaces.GradedLattices` | 23 | 52% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  | 12 |  |
| `AutomorphicForm.Spaces.GradedLiftSpaces` | 19 | 89% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  | 17 |  |
| `AutomorphicForm.Spaces.LiftTowerGrading` | 8 | 62% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.Spaces.StandardLines` | 31 | 100% | シーソー恒等式 |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `BesselPoincare.AmplitudeBlocks` | 8 | 88% | 共有 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `BesselPoincare.FrameMass` | 22 | 100% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `BesselPoincare.GoodTypes` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `BesselPoincare.LevelAndVolume` | 25 | 88% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `BesselPoincare.LocalBesselSystems` | 26 | 73% | 共有 |  |  |  |  |  |  | 1 |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |
| `BesselPoincare.Map` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `BesselPoincare.NearIsometry` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `DiscreteSeries.Laplace.GaussianShape` | 18 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Laplace.Localization` | 42 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Laplace.Phase` | 14 | 86% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `DiscreteSeries.LaplaceMethod` | 24 | 96% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `DiscreteSeries.Minors.NearIdentity` | 35 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Minors.SecondOrder` | 48 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Positions.Stationary` | 60 | 88% | New.DiscreteSeries.IsSteep.stationaryMatrices_spec |  |  |  |  |  | 53 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `DiscreteSeries.Positions.Traces` | 49 | 76% | 共有 |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `DiscreteSeries.StationaryPeriod` | 40 | 38% | 共有 | 13 |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `DiscreteSeries.SteepParameters` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `JetEstimates.Divisibility.CongruenceCover` | 25 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.DeductionSum` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.MinorDirectionJets` | 14 | 64% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `JetEstimates.Divisibility.MinorJetDivisibility` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.NullFrames` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.PredictedDivisibility` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `JetEstimates.Divisibility.SchurEntryBounds` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.VacuumJetBounds` | 3 | 33% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `JetEstimates.Sharpness.AdmissibleData` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.BoundAttained` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.GeneralCases` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.IndicatorValuations` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.LevelFrame` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.PowerSeriesCopies` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.ResolutionForms` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Size.GaloisJetBounds` | 14 | 57% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `LinearAlgebra.AdjugateConjugation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.BlockMatrices` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.Colength` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.CommutingProjections` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `LinearAlgebra.CoordinateRestriction` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.FewTranslates` | 10 | 100% | New.exists_few_translates_finrank_map_ge |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |
| `LinearAlgebra.HilbertSchmidt` | 25 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 25 |  |
| `LinearAlgebra.InterlacingGeometry.DegreeSlabEstimates` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.InterlacingGeometry.PieriCone` | 25 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.InterlacingGeometry.RootVectors` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.AdjointWeights` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.InvariantAverage` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LargeWeightTrace` | 12 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LeviSchurAlgebra` | 34 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LocalPolynomialDensity` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.PolynomialConjugation` | 12 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.TensorProductFunctionals` | 13 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.TheoremB` | 1 | 100% | New.exists_few_translates_finrank_map_ge |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |
| `LinearAlgebra.TraceEigenspaceProjection` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.ValuationMatrices` | 11 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.WeightedTriangleChains` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `LowerBound.AuxiliaryForms.DeepLevelDecay` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelPeriods` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelRestriction` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelVanishing` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurnKernels` | 34 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurns` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstColumnDiagonalPeriods` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstPath` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.GridFirstColumns` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathBounds` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathClassSums` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathData` | 54 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 54 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathPeriods` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LowerChainPairings` | 23 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.QuotientPeriods` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.RationalLineColumns` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.SpanningForms` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnPeriodTransfer` | 23 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnedPathData` | 60 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 60 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.ClassSumExchanges` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.DeterminantKernelEquivariance` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorBounds` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorKernelBounds` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.Moduli` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.BlockParabolicOrders` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.ChainGramForms` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.FirstTriangleLift` | 28 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisHeckeOperator` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisProductDeterminant` | 22 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.SignReversedThetaLifts` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TargetLatticeVolume` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TriangleLifts` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainVolumeReciprocal` | 10 | 90% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonGeometry.ComparisonData` | 66 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 66 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedForms` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedLattices` | 72 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 72 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinates` | 47 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 47 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FirstFactorPairings` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FockCoefficientDecay` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluedFalseLiftPeriods` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingData` | 26 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMap` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMapBounds` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMaps` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.OperatorHeight` | 38 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ProductsSpan` | 35 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.SparseThetaSums` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ThetaKernelIsolation` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentKernelAverages` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentPointActions` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentTowerVanishing` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.FiniteAdelicCosets` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperbolicPlaneStep` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperplaneSums` | 24 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.InitialDescentVanishing` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.KernelPeriodVanishing` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.PeriodVanishing` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.PathData` | 103 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 103 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.Paths` | 50 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.HeckeValueFactors` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.MainPairReciprocal` | 7 | 86% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.HeckeValues.TestFormPairings` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.UntwistedPairNorm` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.CrystallineDefectData` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.DenominatorForLifts` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.HighWeightPlaces` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LevelGroupOrders` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LiftSettings` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LocalExponents` | 32 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.MainSummands` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.ProjectionForLifts` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RepresentationData` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RibetBounds` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.SelmerHypothesesData` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Statement` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.TwistAtOnePrime` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.ClassSums` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.LValueSystems` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.MainSummands` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.TwistingTheorem` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 83% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.TheoremC` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality.Application.PoincareSpanningInputs` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `MainInequality.Application.SecondMoment` | 3 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.DataExistence.BehrendPlaces` | 15 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |
| `NumberTheory.DataExistence.DataScales` | 19 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |
| `NumberTheory.DataExistence.Existence` | 67 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |
| `NumberTheory.DataExistence.PrimeWindowNorms` | 24 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |
| `NumberTheory.Field.CyclotomicDifferent` | 47 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 | 19 |
| `NumberTheory.Field.CyclotomicFrames` | 64 | 45% | 共有 | 15 |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  | 29 |  |
| `NumberTheory.Field.FiniteImageTrace` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `NumberTheory.Field.InfinitePlacePermutation` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Field.ModulusCardinality` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Field.PrimeDecomposition` | 36 | 92% | 共有 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 33 | 1 |
| `NumberTheory.Field.PrimePartners` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Field.PrimeScaleNorm` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Field.QuadraticPrimeValuations` | 17 | 35% | New.Parameters.hasNormalForm_atRoot |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  | 5 |  |
| `NumberTheory.Field.SplitPrimePlaces` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `NumberTheory.Field.WeilData` | 29 | 55% | 共有 | 2 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 | 16 |  |
| `NumberTheory.General.AdelicMatrices` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.General.AdelicNorms` | 1 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.General.AdelicRepresentatives` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `NumberTheory.General.FactorialValuation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.General.FrequencySums` | 23 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.General.IntegralMatrixScaling` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.General.IntegralVectorCounts` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.General.PadicPlaces` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.General.ValuationRingRowOperations` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenIdeles` | 7 | 71% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceFamily` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaceIdeal` | 2 | 50% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelM.ChosenPlaces` | 40 | 88% | 共有 | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |
| `NumberTheory.Levels.LevelM.ChosenResidueGroupOrders` | 17 | 88% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `NumberTheory.Levels.LevelM.PadicGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelN.EmbeddedMatrices` | 11 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelN.Idele` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Levels.LevelN.LevelPrimePlaces` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelN.LevelRange` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `NumberTheory.Levels.LevelN.MatrixReduction` | 20 | 55% | 共有 |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `NumberTheory.Levels.LevelN.ResidueData` | 38 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Levels.LevelN.Residues` | 17 | 71% | 共有 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `NumberTheory.Levels.LevelN.ScalarFinAtPlace` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Levels.LevelN.Size` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `NumberTheory.Levels.LevelN.SplitPrimeValuations` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Levels.LevelN.SquarefreeIdeles` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Marked.ExceptionalPrimeBounds` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Marked.MarkedPlaces` | 55 | 53% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 26 |  |
| `NumberTheory.Places.InducedPlaces` | 7 | 57% | 共有 |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Places.PlaceClasses` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Polynomials.HomogeneousExponentPacking` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.LinearSubstitutionDegree` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MonomialDeterminants` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MultiplicityCount` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.ShiftCoefficients` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.WeightedPolynomialFiltrations` | 18 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums.LocalPrimeSums` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.PrimeSums.NearPairs` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums.PartnerWeightSums` | 5 | 80% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.PrimeSums.PrimeLossBounds` | 37 | 76% | 共有 |  | 4 |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |
| `NumberTheory.PrimeSums.PrimeSumBounds` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.PrimeSums.PrimeSumRemainder` | 27 | 48% | 骨格より上 |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  | 8 | 13 |
| `NumberTheory.PrimeSums.PrimeSums` | 2 | 50% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.PrimeSums.PrimeValuationSums` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums.VonMangoldtSums` | 2 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.Sizes.ArithmeticScaleBounds` | 6 | 67% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  | 4 |  |
| `NumberTheory.Sizes.JetSizeBound` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Sizes.LevelPrimes` | 3 | 67% | シーソー恒等式 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Twists.CriticalPairRamification` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.CriticalPairs` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.CriticalPairRatio` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.HeckeValueNormRatios` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.LValueRatios` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LValues.ModulusNormPowers` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LevelPrimeCharacters` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.LiftCharacters` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `NumberTheory.Twists.TameCharacters` | 20 | 85% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `NumberTheory.Twists.TrivialTwist` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twists.TwistConductorPlaces` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Zeros.PrimeError` | 28 | 93% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  | 26 |
| `NumberTheory.Zeros.PrimeNumberTheorem` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `Setting.Data` | 83 | 61% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 31 | 51 |
| `Setting.Data.CyclotomicPlaceOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Parameters.FieldTower` | 39 | 95% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 37 |
| `Setting.Parameters.FieldsAndPlaces` | 28 | 64% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 | 18 |
| `Setting.Sizes.Field` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.LiftIndices` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Setting.Sizes.Magnitudes` | 93 | 55% | 共有 | 1 |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 51 | 38 |
| `Setting.Sizes.RegularFamilyBudget` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ResidueCharacterOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.Sizes.ScaleAndTowerBounds` | 7 | 43% | 共有 | 1 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 3 |  |
| `Setting.Sizes.Weights` | 13 | 85% | 共有 |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `ThetaFunction.Bridge.Scale` | 1 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Bridge.StandardDataProducts` | 34 | 100% | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul |  |  |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.CMConstants.CMCurve` | 3 | 67% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 2 |
| `ThetaFunction.CMConstants.VacuumCMConstants` | 2 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |
| `ThetaFunction.CurveTheta.Exponent` | 55 | 45% | New.Parameters.hasNormalForm_atRoot |  |  |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  | 19 |  |
| `ThetaFunction.CurveTheta.FrobeniusCongruence` | 17 | 41% | New.Parameters.hasNormalForm_atRoot |  |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  | 4 |  |
| `ThetaFunction.CurveTheta.OneCurve` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Galois.ConjugateTranslates` | 9 | 100% | New.Parameters.exists_isJetConjugation |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Galois.JetConjugationData` | 18 | 61% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  | 1 |  |  |  |  |  |  |  | 6 |  |
| `ThetaFunction.GaloisConjugation` | 3 | 67% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.CoefficientMaxima` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.Copies` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.CouplingNormalForm` | 36 | 53% | 共有 | 11 | 3 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |
| `ThetaFunction.General.DaggerForms` | 6 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaFunction.General.JetRescaling` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.General.LineRestriction` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaFunction.General.LinearSubstitution` | 6 | 83% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ThetaFunction.General.QuadraticAutomorphisms` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaFunction.IntegralVacuum` | 5 | 60% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.JetNormalForm` | 3 | 67% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.JetScale.Periods` | 21 | 81% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `ThetaFunction.JetScale.VacuumRoot` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaFunction.LeastValuation` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.LeastValuation.CoefficientBounds` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.LeastValuation.Couplings` | 39 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.SpaceTheta.CyclotomicThetaProduct` | 19 | 89% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  | 17 |  |
| `ThetaFunction.SpaceTheta.JetLines` | 8 | 88% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `ThetaFunction.SpaceTheta.ResolutionProducts` | 18 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `ThetaFunction.SpaceTheta.ScaledVacuumDatum` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.SpaceTheta.StandardDataStability` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `ThetaFunction.SpaceTheta.VacuumCombinations` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.SpaceTheta.VacuumData` | 18 | 89% | 共有 |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `ThetaFunction.SpaceTheta.VacuumLattice` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaFunction.ThetaProducts.JetRing` | 9 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.ThetaProducts.NormalForm` | 14 | 86% | New.Parameters.hasNormalForm_atRoot |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaFunction.ThetaProducts.ProductJetIntegrality` | 2 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.ThetaProducts.Resolution` | 17 | 53% | 共有 | 2 |  |  |  | 4 |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `ThetaFunction.TightFrames.UnitLinearForm` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.AdmissibleCombinations` | 24 | 88% | 共有 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |
| `ThetaLift.Chains.AdmissibleTranslateCombinations` | 17 | 65% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaLift.Chains.FlipScale` | 2 | 100% | シーソー恒等式 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.Gluing` | 7 | 43% | 共有 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaLift.Chains.LiftChains` | 17 | 88% | 共有 | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `ThetaLift.Chains.ScaledLiftPairing` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.SchrodingerAtSplitLevel` | 7 | 86% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.Chains.VacuumDatumCombinations` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.Basic` | 34 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.BlockMass` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.ChosenGLRep` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.DescentPairSplitPlaces` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.FalseLifts` | 22 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.FiniteDatum` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.Harmonics` | 25 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.LevelResidues` | 19 | 89% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.DescentPair.LiftPairings` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.NormalizedDescent` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.PointForms` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.ProjectionDenominators` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.RallisOperator` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.ThetaLift` | 16 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.VectorKernel` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.AdmissibleEvaluation` | 34 | 100% | シーソー恒等式 |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.BesselConstantTerms` | 12 | 100% | シーソー恒等式 |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.CompositeThetaIntegral` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.Evaluation` | 80 | 100% | シーソー恒等式 |  |  | 80 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.FiniteZeroTermLattice` | 8 | 100% | シーソー恒等式 |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourLattice` | 91 | 100% | シーソー恒等式 |  |  | 91 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourVacuum` | 20 | 100% | シーソー恒等式 |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.ZeroTermLatticeMaps` | 12 | 100% | シーソー恒等式 |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelScale` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelSize` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DiagonalWeight` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.KernelConjugateGrowth` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.KernelGauge` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.SchurJetGauge` | 4 | 50% | 共有 | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.StandardKernelTranslation` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.LowerRow.BlockResidueLevel` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.LowerRow.GoodProjectionLifts` | 9 | 56% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 2 |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.InclusionPointDatum` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.RowChain` | 26 | 69% | 共有 | 1 |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `ThetaLift.LowerRow.RowChainLift` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.LowerRow.RowLiftData` | 14 | 57% | 共有 | 1 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `ThetaLift.LowerRow.RowResidueLevel` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `ThetaLift.LowerRow.TargetLattice` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ThetaLift.PairLifts.AlgebraicPart` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartIntegrality` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartJetBounds` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CentralTranslations` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterLiftNorm` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterPairLift` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CriticalCharacterPairLift` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.MonomialWeylCoefficients` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.NormalizedPairLiftExpansion` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftConjugateNorm` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftGaloisEquivariance` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftLocalFactors` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.RankOneProjectionBound` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.TameCharacterMeasures` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.AdjointThetaLift` | 26 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ChainGoodLifts` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.DescentPairOfData` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.LiftHeckePolynomials` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ParamWOrdering` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.TwistGoodLifts` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainConjugateNorm` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainDatumExpansion` | 25 | 56% | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaLift.UpperRow.ChainValuation` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ColumnLiftData` | 40 | 92% | 共有 |  | 1 | 1 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `ThetaLift.UpperRow.FinalRestriction` | 4 | 100% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.FlipScaleOfData` | 1 | 100% | シーソー恒等式 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.HeckeTransfer` | 23 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.LiftLawsModuloN` | 26 | 96% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.LiftsAtLevelPrime` | 15 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.RamifiedLiftVanishing` | 5 | 80% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.RankTwistSpaceCharacter` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.TranslationSupport` | 4 | 50% | シーソー恒等式 |  | 1 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.DiagramComparison` | 15 | 93% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation` | 4 | 50% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.GainComparison` | 10 | 40% | New.Data.sum_allowedLoss_mul_log_le |  | 3 |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Divisibility.LevelPrime.ColengthAtLevel` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation` | 5 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ValuationAtLevel` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.NeighborLiftValuation` | 18 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.PrimeLossTotals` | 30 | 43% | 共有 |  | 4 |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `UpperBound.Divisibility.RestrictedChainValuation` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.SourceMinorCoordinates` | 6 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.StandardLiftValuation` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.GainExponentBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincare` | 5 | 80% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.ProjectedPoincareIndex` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareLocalBounds` | 4 | 75% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.ProjectedPoincareMinors` | 7 | 71% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareNorm` | 5 | 60% | 共有 |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Seesaw.AdmissibleChainData` | 16 | 100% | シーソー恒等式 |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 18 | 89% | シーソー恒等式 |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.Sandwich` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 9 | 78% | シーソー恒等式 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.UnfoldingStageEvaluation` | 19 | 79% | シーソー恒等式 |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Seesaw.UnfoldingStages` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.WeightedLevelClasses` | 27 | 100% | シーソー恒等式 |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ChainSize` | 8 | 38% | 共有 |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  | 3 |  |
| `UpperBound.Size.CompositeLiftSize` | 10 | 40% | 共有 |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  | 4 |  |
| `UpperBound.TheoremASpanning` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.Arithmetic` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.BlockIndex` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.General.Blocks` | 2 | 50% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.ColumnCounts` | 6 | 67% | 共有 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `YoungDiagram.General.DeterminantProducts.StackedDeterminant` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DeterminantProducts.Substitutions` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DiagramWeightBounds` | 2 | 50% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.GridIndices` | 5 | 80% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `YoungDiagram.General.GridMatching` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.GridParameters` | 4 | 75% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.ProductsOfMinors` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.RegularParameters.WeightsOfRegularParameters` | 14 | 71% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.General.RowBasis` | 6 | 83% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.General.Signs` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.General.TowerWeights` | 13 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.CornerCounts` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Grids.DescentCentres` | 6 | 67% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `YoungDiagram.Grids.GridCentres` | 16 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `YoungDiagram.Grids.GridInterlacing` | 9 | 67% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.Grids.GridNodes` | 27 | 52% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `YoungDiagram.Grids.Parameters` | 12 | 75% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.Grids.SteepNumbering` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.Grids.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Indices.IndexCounts` | 3 | 67% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.LabelsAndIndexTypes` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Indices.LiftRanks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.RowIndices` | 10 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.Indices.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Parameters.CentreSystem` | 40 | 92% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `YoungDiagram.Parameters.GridBlocks` | 4 | 50% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `YoungDiagram.Parameters.GridCentres` | 6 | 50% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.Sizes.RowCosts` | 2 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Sizes.RowSize` | 13 | 69% | 共有 |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.Sizes.SourceBoxCounts` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Sizes.SourceColumnBounds` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Sizes.TruncatedDiagramCounts` | 7 | 57% | 共有 |  | 1 |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `YoungDiagram.Weights.SourceDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Weights.WeightColumns` | 19 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |
| `YoungDiagram.Weights.WeightParameters` | 30 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 30 |  |
| `YoungDiagram.Weights.Weights` | 6 | 67% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |

ファイル 475。純度 100% のファイル 348、80% 以上 388、50% 未満 13。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | シーソー恒等式 | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Parameters.hasNormalForm_atRoot | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Data.instHasLevelAndSizeBoundsEFilling | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | New.Data.sum_allowedLoss_mul_log_le | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Parameters.pairedOrbitLength_spec | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Parameters.exists_isJetConjugation | New.Data.trace_heckeOnGood_eq | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.CMLattice.exponentCongruenceCoeff_spec | New.exists_few_translates_finrank_map_ge | New.Data.compositeLiftLogError_le_errorUnit | New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | New.Parameters.instWeilDataE | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LowerBound` | 1547 | 1542 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ThetaLift` | 993 | 430 | 88 | 302 |  |  |  |  | 8 |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  | 149 |  |
| `NumberTheory` | 927 | 132 | 160 | 9 |  | 6 |  |  | 3 |  | 23 | 5 |  | 1 | 20 |  |  |  |  | 6 |  |  | 6 |  | 10 | 350 | 196 |
| `ThetaFunction` | 457 | 131 | 5 |  |  | 52 |  |  | 1 | 37 |  |  | 13 | 18 |  |  |  | 13 |  | 6 | 11 |  |  |  |  | 166 | 4 |
| `AutomorphicForm` | 404 | 62 | 51 | 80 |  |  |  |  | 5 |  | 1 |  |  |  |  |  | 16 |  | 11 |  |  |  |  | 11 |  | 167 |  |
| `DiscreteSeries` | 336 | 13 |  |  | 202 |  | 53 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 68 |  |
| `YoungDiagram` | 318 | 69 | 7 |  |  |  |  |  | 11 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 229 |  |
| `Setting` | 276 | 3 | 2 |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 121 | 144 |
| `UpperBound` | 269 |  | 95 | 95 |  |  |  |  | 9 |  |  | 17 |  |  |  |  |  |  |  |  |  |  | 5 |  |  | 48 |  |
| `LinearAlgebra` | 222 | 34 | 150 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  | 27 |  |
| `JetEstimates` | 159 | 76 | 60 |  |  |  |  |  |  |  |  | 2 | 8 | 1 |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `BesselPoincare` | 94 |  |  |  |  |  |  | 45 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 42 |  |
| `OneSidedBound` | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `MainInequality` | 8 |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Criterion` | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| New.Data.integral_forms_long_of_targetIndexNorm_le | 2492 | 204 | 10 | LowerBound 1542、ThetaLift 430、NumberTheory 132、ThetaFunction 131 |
| New.Data.exists_targetMinorCoordinates_projectedPoincare | 618 | 89 | 9 | NumberTheory 160、LinearAlgebra 150、UpperBound 95、ThetaLift 88 |
| シーソー恒等式 | 486 | 43 | 4 | ThetaLift 302、UpperBound 95、AutomorphicForm 80、NumberTheory 9 |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 202 | 8 | 1 | DiscreteSeries 202 |
| New.Parameters.hasNormalForm_atRoot | 58 | 7 | 2 | ThetaFunction 52、NumberTheory 6 |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 53 | 1 | 1 | DiscreteSeries 53 |
| New.Data.instHasLevelAndSizeBoundsEFilling | 50 | 5 | 2 | BesselPoincare 45、Setting 5 |
| New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 37 | 15 | 6 | YoungDiagram 11、UpperBound 9、ThetaLift 8、AutomorphicForm 5 |
| New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | 37 | 3 | 1 | ThetaFunction 37 |
| New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | 34 | 5 | 4 | NumberTheory 23、BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| New.Data.sum_allowedLoss_mul_log_le | 26 | 5 | 4 | UpperBound 17、NumberTheory 5、YoungDiagram 2、JetEstimates 2 |
| New.Parameters.norm_jet_le_of_isVacuumCombination | 21 | 3 | 2 | ThetaFunction 13、JetEstimates 8 |
| New.Parameters.norm_jet_jetSeries_le_one | 20 | 8 | 3 | ThetaFunction 18、JetEstimates 1、NumberTheory 1 |
| New.Parameters.pairedOrbitLength_spec | 20 | 1 | 1 | NumberTheory 20 |
| New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | 16 | 2 | 1 | ThetaLift 16 |
| New.Data.le_finrank_ramifiedSourceForm | 16 | 4 | 1 | AutomorphicForm 16 |
| New.Parameters.exists_isJetConjugation | 13 | 4 | 1 | ThetaFunction 13 |
| New.Data.trace_heckeOnGood_eq | 12 | 4 | 2 | AutomorphicForm 11、Setting 1 |
| New.CMLattice.negLogThetaFrobeniusQuotient_spec | 12 | 2 | 2 | NumberTheory 6、ThetaFunction 6 |
| New.CMLattice.exponentCongruenceCoeff_spec | 11 | 1 | 1 | ThetaFunction 11 |
| New.exists_few_translates_finrank_map_ge | 11 | 2 | 1 | LinearAlgebra 11 |
| New.Data.compositeLiftLogError_le_errorUnit | 11 | 5 | 2 | NumberTheory 6、UpperBound 5 |
| New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | 11 | 2 | 1 | AutomorphicForm 11 |
| New.Parameters.instWeilDataE | 10 | 1 | 1 | NumberTheory 10 |


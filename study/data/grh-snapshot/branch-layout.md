# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### New.Data.integral_forms_long_of_signedIndexAtLe：`New.Data.integral_forms_long_of_signedIndexAtLe`（4406）

- `New.Data.integral_forms_long_of_signedIndexAtLe` ［4406］ ｛LowerBound.Twist.LongForms｝
  - `New.exists_isRegularFamily` ［1888］ ｛GoodTwists.FitTwistsExist｝
    - `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［1874］ ｛GoodTwists.FitTwistsExist｝
      - `New.Selmer.denominatorLe_clearingBound` → `New.Selmer.exists_operator_det_clearingBound` ［1127］ ｛GoodTwists.FirstOrder.DenominatorBound ×2｝
        - `New.Selmer.exists_operator_ellVal_le_liftValuationBound` ［1118］ ｛GoodTwists.FirstOrder.DenominatorBound｝
          - `New.Selmer.exists_linearMap_eq_smul_mem_integralForm` ［1109］ ｛GoodTwists.FirstOrder.DenominatorBound｝
            - `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` ［1049］ ｛GoodTwists.FirstOrder.DenominatorBound｝
              - `New.Selmer.exists_isCommonRibetElement_ellVal_le` → `New.Selmer.ribet_columns` ［747］ ｛GoodTwists.FirstOrder.DenominatorBound、GoodTwists.FirstOrder.RibetElement｝
                - `New.Selmer.eventually_exists_inClass_sum_dualDefect_le` ［531］ ｛GoodTwists.FirstOrder.TraceRelations｝
                  - `New.Selmer.summand_defect_le_at_place` → `New.Selmer.normLength_dualDefect_le_of_isSummandClass` ［523］ ｛GoodTwists.LocalLoss.CrystallineDefect ×2｝
                    - `New.Selmer.normLength_dualDefect_le_of_crystallineSizes` ［167］ ｛GoodTwists.LocalLoss.CrystallineCocycles｝
                      - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows` ［65］ ｛GoodTwists.Lifting.CutLatticeBounds｝
                        - `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap` → `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap` → `New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty` → `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap` ［31］ ｛GoodTwists.Lifting.CutLatticeBounds ×3、GoodTwists.Lifting.LongGap｝
                          - `New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap` ［16］ ｛GoodTwists.Lifting.LongGap｝
                            - `New.Lift.KummerChart.JumpLattice.exists_taylor_expansion_of_mem_stdOrdersPart` ［6］ ｛GoodTwists.Lifting.LongGap｝
                              - （小さい子 5、計 5 宣言）
                            - （小さい子 4、計 9 宣言）
                          - （小さい子 5、計 5 宣言）
                        - `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_next_le` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_jumps_le` ［15］ ｛GoodTwists.Lifting.CutLatticeBounds ×2、GoodTwists.Lifting.CupProductBound｝
                          - `New.Lift.KummerChart.PairingSide.stepBackExponents_spec` → `New.Lift.KummerChart.PairingSide.p_pow_mul_z_pow_div_mem_liftIdeal` ［6］ ｛GoodTwists.Lifting.CupProductBound ×2｝
                            - （小さい子 1、計 4 宣言）
                          - （小さい子 3、計 4 宣言）
                        - （小さい子 15、計 18 宣言）
                      - `New.Selmer.normLength_dualDefect_le_of_noMultipleNear` → `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le` → `New.Lift.KummerChart.dualDefect_le_of_few_low_weights` ［56］ ｛GoodTwists.LocalLoss.CrystallineCocycles、GoodTwists.Lifting.CupOrthogonalityBounds ×2｝
                        - `New.Lift.KummerChart.PairingSide.scaledCupLattice_spec` ［41］ ｛GoodTwists.Lifting.FewLowJumps｝
                          - `New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le` ［33］ ｛GoodTwists.Lifting.FewLowJumps ×2｝
                            - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le` ［16］ ｛GoodTwists.Lifting.FewLowJumps｝
                              - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le_sum_cost` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_raiseOrder_le` → `New.Lift.KummerChart.PairingSide.exists_sum_smul_sub_mem_deepElements` ［10］ ｛GoodTwists.Lifting.DeepConstantBounds ×4｝
                                - （小さい子 1、計 4 宣言）
                              - （小さい子 3、計 5 宣言）
                            - `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup` ［9］ ｛GoodTwists.Lifting.HodgeExpansion｝
                              - （小さい子 6、計 8 宣言）
                            - （小さい子 4、計 6 宣言）
                          - （小さい子 5、計 7 宣言）
                        - （小さい子 8、計 8 宣言）
                      - `New.Selmer.LettersReadThick.hasCupExponent_of_le` → `New.Lift.KummerChart.hasCupExponent_sparse_thick` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick` ［10］ ｛GoodTwists.LocalLoss.CrystallineCocycles、GoodTwists.Lifting.CupOrthogonalityBounds、GoodTwists.Lifting.CutExponentBounds｝
                        - （小さい子 6、計 6 宣言）
                      - `New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le` → `New.Lift.KummerChart.hasCupExponent_any_pattern` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern` ［8］ ｛GoodTwists.LocalLoss.CrystallineCocycles、GoodTwists.Lifting.CupOrthogonalityBounds、GoodTwists.Lifting.CutExponentBounds｝
                        - （小さい子 4、計 5 宣言）
                      - （小さい子 25、計 27 宣言）
                    - `New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` → `New.Lift.hasCupExponent_of_isTameType` ［46］ ｛GoodTwists.LocalLoss.CrystallineDefect、GoodTwists.Lifting.CupOrthogonalityBounds｝
                      - `New.Lift.TameChart.killsCokernel_of_isKilledBy` ［14］ ｛GoodTwists.Lifting.TameCharts｝
                        - `New.Lift.TameChart.aeval_tameMultiplier_pow_mul_mem_liftIdeal` ［9］ ｛GoodTwists.Lifting.TameCharts｝
                          - （小さい子 5、計 8 宣言）
                        - （小さい子 3、計 4 宣言）
                      - `New.Lift.exists_tameChart_e_eq_lcm` → `New.Lift.exists_tameChart` ［12］ ｛GoodTwists.Lifting.CupOrthogonalityBounds、GoodTwists.Lifting.TameCharts｝
                        - （小さい子 9、計 10 宣言）
                      - `New.Lift.TameChart.inClass_of_pow_sub_one` ［6］ ｛GoodTwists.Lifting.CupOrthogonalityBounds｝
                        - （小さい子 2、計 5 宣言）
                      - （小さい子 11、計 11 宣言）
                    - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops` ［37］ ｛GoodTwists.Lifting.SafeMoves｝
                      - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath` ［24］ ｛GoodTwists.Lifting.SafeMoves｝
                        - `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath` ［10］ ｛GoodTwists.Lifting.ScaledCupPairing｝
                          - （小さい子 9、計 9 宣言）
                        - （小さい子 10、計 13 宣言）
                      - （小さい子 11、計 12 宣言）
                    - `New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements` → `New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ` ［18］ ｛GoodTwists.Lifting.SidePoints ×2｝
                      - `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ` ［8］ ｛GoodTwists.Lifting.ExponentLattices｝
                        - （小さい子 2、計 7 宣言）
                      - （小さい子 3、計 6 宣言）
                    - `New.Lift.KummerChart.PairingSide.SidePairing.isSafe_of_orders` ［14］ ｛GoodTwists.Lifting.SafeMoves｝
                      - `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders` ［6］ ｛GoodTwists.Lifting.HodgeExpansion｝
                        - （小さい子 4、計 5 宣言）
                      - （小さい子 4、計 7 宣言）
                    - `New.Selmer.eventually_exists_lettersReadThick` ［10］ ｛GoodTwists.LocalLoss.CrystallineDefect｝
                      - （小さい子 5、計 9 宣言）
                    - `New.Lift.KummerChart.PairingSide.wittFst_kerWithOrders_spec` ［8］ ｛GoodTwists.Lifting.SidePoints｝
                      - （小さい子 4、計 7 宣言）
                    - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_killsCokernel` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_jumps_nonpos` ［8］ ｛GoodTwists.Lifting.DeepPoints ×2｝
                      - （小さい子 3、計 4 宣言）
                    - `New.Lift.KummerChart.exists_isDepthStep` ［6］ ｛GoodTwists.Lifting.KisinOrders｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 177、計 206 宣言）
                  - （小さい子 6、計 7 宣言）
                - `New.Selmer.exists_isCommonRibetElement_addVal_le` ［129］ ｛GoodTwists.FirstOrder.RibetLemma｝
                  - `New.Selmer.nonempty_characterRows` ［31］ ｛GoodTwists.FirstOrder.RibetMatrices｝
                    - `New.Selmer.exists_mem_fittingIdeal_character` → `New.Selmer.exists_mul_prod_X_mem_fittingIdeal` ［8］ ｛GoodTwists.FirstOrder.RibetMatrices、GoodTwists.FirstOrder.TriangleFitting｝
                      - （小さい子 1、計 4 宣言）
                    - （小さい子 10、計 22 宣言）
                  - `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det` ［26］ ｛GoodTwists.FirstOrder.RibetLemma｝
                    - `New.Selmer.exists_ribet_element_of_tied_rows` ［15］ ｛GoodTwists.FirstOrder.RibetMethod｝
                      - `New.Selmer.exists_ribet_polynomial` ［6］ ｛GoodTwists.FirstOrder.RibetMethod｝
                        - （小さい子 2、計 5 宣言）
                      - （小さい子 8、計 8 宣言）
                    - `New.Selmer.exists_mulVec_eq_add_mul_of_mem_tiedRows` → `New.Selmer.tieIdeal_le` ［9］ ｛GoodTwists.FirstOrder.RibetLemma、GoodTwists.FirstOrder.RibetMatrices｝
                      - （小さい子 4、計 4 宣言）
                    - （小さい子 1、計 1 宣言）
                  - `New.Selmer.exists_tiedRows_addVal_det_le` ［6］ ｛GoodTwists.FirstOrder.RibetMatrices｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 55、計 65 宣言）
                - `New.Selmer.mainLatticeSelmerBound_spec` ［18］ ｛GoodTwists.FirstOrder.RibetElement｝
                  - `New.Selmer.crystallineColength_le_sum_dualDefect` → `New.Selmer.relLength_ribetCocycles_le` → `New.Selmer.relLength_le_of_comesFromClass` ［11］ ｛GoodTwists.FirstOrder.TraceRelations、GoodTwists.LocalLoss.TateDualBound ×2｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 3、計 6 宣言）
                - `New.Selmer.eventually_exists_twistedLattice_and_block_lattices` ［7］ ｛GoodTwists.FirstOrder.RibetElement｝
                  - （小さい子 3、計 6 宣言）
                - `New.Selmer.hasTriangleCost_of_isCharacterCocycle` → `New.Selmer.hasTriangleCost_tateTwist` ［6］ ｛GoodTwists.FirstOrder.TraceRelations、GoodTwists.FirstOrder.TateTwistCocycles｝
                  - （小さい子 4、計 4 宣言）
                - （小さい子 46、計 54 宣言）
              - `New.Selmer.exists_taylorWilesPlaces_hasRootChain` ［138］ ｛GoodTwists.FirstOrder.DenominatorBound｝
                - `New.Selmer.exists_isPrimeTriangle` → `New.Selmer.exists_isPrimeTriangle_on_testPoints` → `New.Selmer.exists_isPrimeTriangle_on_testPoints_exact` ［119］ ｛GoodTwists.FirstOrder.TrianglePrimes ×3｝
                  - `New.Selmer.TriangleEntry.exists_forall_mayFollow` ［28］ ｛GoodTwists.FirstOrder.TrianglePrimes｝
                    - `New.Selmer.TriangleEntry.exists_mayFollow` ［22］ ｛GoodTwists.FirstOrder.TrianglePrimes｝
                      - `New.Selmer.exists_isKummerMap_notMem_span` → `New.Selmer.exists_card_lt_finrank_kummerReductions` ［9］ ｛GoodTwists.FirstOrder.TrianglePrimes、GoodTwists.FirstOrder.KummerMaps｝
                        - （小さい子 5、計 6 宣言）
                      - `New.Selmer.exists_separating_element` ［7］ ｛GoodTwists.FirstOrder.TrianglePrimes｝
                        - （小さい子 4、計 6 宣言）
                      - （小さい子 3、計 5 宣言）
                    - （小さい子 5、計 5 宣言）
                  - `New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow` ［15］ ｛GoodTwists.FirstOrder.TrianglePrimes｝
                    - `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` → `New.Selmer.IsKummerMap.sum_eq_zero` ［9］ ｛GoodTwists.FirstOrder.KummerMaps ×2｝
                      - （小さい子 3、計 5 宣言）
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 64、計 72 宣言）
                - `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` ［17］ ｛GoodTwists.FirstOrder.DenominatorBound｝
                  - `New.Selmer.eventually_exists_hasRootChain` → `New.Selmer.exists_rootChainIntegralFactor` ［10］ ｛GoodTwists.FirstOrder.HeckeStrings ×2｝
                    - （小さい子 4、計 7 宣言）
                  - （小さい子 4、計 6 宣言）
                - （小さい子 1、計 1 宣言）
              - `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm` ［133］ ｛GoodTwists.FirstOrder.AuxiliaryPrimeTie｝
                - `New.Patching.BaseLevel.tiedTopCoefficient_spec` → `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm` ［120］ ｛GoodTwists.FirstOrder.AuxiliaryPrimeTie ×2｝
                  - `New.Patching.BaseLevel.exists_deformed_norm_family_of_higman` ［104］ ｛GoodTwists.FirstOrder.AuxiliaryNormFamily｝
                    - `New.Patching.BaseLevel.deformedNormFamily_spec` ［64］ ｛GoodTwists.FirstOrder.AuxiliaryNormFamily｝
                      - `New.Patching.BaseLevel.tameTraceDerivative_spec` ［47］ ｛GoodTwists.FirstOrder.AuxiliaryNormFamily｝
                        - `New.Patching.TaylorWilesPlaces.LocalChoice.transfer_indLine` → `New.Patching.transfer_comp_firstEntry` → `New.Patching.transfer_firstEntry` ［7］ ｛GoodTwists.FirstOrder.TiedTraces、GoodTwists.FirstOrder.OnePrime ×2｝
                          - （小さい子 2、計 4 宣言）
                        - `New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace` ［5］ ｛GoodTwists.FirstOrder.TiedTraces｝
                          - （小さい子 2、計 4 宣言）
                        - （小さい子 27、計 34 宣言）
                      - `New.Patching.normFamilyCoefficients_spec` ［6］ ｛GoodTwists.FirstOrder.OnePrime｝
                        - （小さい子 4、計 5 宣言）
                      - （小さい子 6、計 10 宣言）
                    - （小さい子 34、計 39 宣言）
                  - （小さい子 10、計 12 宣言）
                - （小さい子 9、計 12 宣言）
              - `New.Selmer.exists_prod_sub_det_one_sub_eq_zero` ［5］ ｛GoodTwists.FirstOrder.DenominatorBound｝
                - （小さい子 2、計 4 宣言）
              - （小さい子 22、計 25 宣言）
            - `New.Selmer.baseLevelOfLabels_spec` ［25］ ｛GoodTwists.GaloisRepresentations.BaseLevelOfLabel｝
              - `New.Selmer.IsFormOfType.isRepOfType_normalisedRep` ［9］ ｛GoodTwists.GaloisRepresentations.BaseLevelOfLabel｝
                - （小さい子 7、計 8 宣言）
              - （小さい子 12、計 15 宣言）
            - `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts` ［6］ ｛GoodTwists.FirstOrder.DenominatorBound｝
              - （小さい子 2、計 5 宣言）
            - （小さい子 24、計 28 宣言）
          - （小さい子 5、計 8 宣言）
        - （小さい子 6、計 7 宣言）
      - `New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` → `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` ［536］ ｛GoodTwists.FitTwistsExist、GoodTwists.Selmer.TwistingTheorem｝
        - `New.Selmer.exists_anticyclotomic_twist` ［375］ ｛GoodTwists.Selmer.GeneralTheorem｝
          - `New.Selmer.exists_twistPolynomials` ［293］ ｛GoodTwists.Selmer.Line｝
            - `New.Selmer.exists_isTiedPrimes_length_le_with_bound` ［139］ ｛GoodTwists.Selmer.Descent｝
              - `New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le` ［117］ ｛GoodTwists.Selmer.Descent｝
                - `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le` ［90］ ｛GoodTwists.Selmer.Descent｝
                  - `New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit` ［82］ ｛GoodTwists.Selmer.Descent｝
                    - `New.Selmer.SelmerDatum.length_dualSelmer_le` ［36］ ｛GoodTwists.Selmer.Mirror｝
                      - `New.Selmer.SelmerDatum.mirrorForm_eq_zero` ［19］ ｛GoodTwists.Selmer.Mirror｝
                        - `New.Selmer.SelmerDatum.mirrorForm_add_swap_eq_zero` → `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero` ［14］ ｛GoodTwists.Selmer.Mirror ×2｝
                          - `New.Selmer.SelmerDatum.dualSelmer_frob_add_conj_frob_eq_zero` ［5］ ｛GoodTwists.Selmer.Mirror｝
                            - （小さい子 4、計 4 宣言）
                          - （小さい子 5、計 7 宣言）
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 12、計 16 宣言）
                    - `New.Selmer.SelmerDatum.exists_length_tiedSelmer_comparison_le` → `New.Selmer.SelmerDatum.sum_length_tiedComparisonPlace_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placeOver_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placesDividing_le` ［12］ ｛GoodTwists.Selmer.TiedSelmerLengths ×4｝
                      - （小さい子 2、計 4 宣言）
                    - （小さい子 28、計 33 宣言）
                  - `New.Selmer.exists_le_length_selmerModule_pow_and_isUnit` ［7］ ｛GoodTwists.Selmer.Descent｝
                    - （小さい子 6、計 6 宣言）
                - `New.Selmer.exists_slope_totalTiedLength_lt` ［11］ ｛GoodTwists.Selmer.Descent｝
                  - （小さい子 7、計 10 宣言）
                - `New.Selmer.IsTiedPrimes.insert_of_isNewAuxiliaryPrime` ［5］ ｛GoodTwists.Selmer.SelmerData｝
                  - （小さい子 4、計 4 宣言）
                - （小さい子 10、計 10 宣言）
              - `New.Selmer.exists_isAuxPrimeDataAt` ［12］ ｛GoodTwists.Selmer.AuxiliaryPrimes｝
                - （小さい子 9、計 11 宣言）
              - （小さい子 8、計 9 宣言）
            - `New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes` ［116］ ｛GoodTwists.Selmer.Line｝
              - `New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le` ［41］ ｛GoodTwists.Selmer.Line｝
                - `New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd` ［36］ ｛GoodTwists.Selmer.Line｝
                  - `New.Selmer.exists_sharp_polynomial` ［31］ ｛GoodTwists.Selmer.OneSystem｝
                    - `New.Selmer.openNormalCocycleStabilizer_spec` ［5］ ｛GoodTwists.Selmer.OneSystem｝
                      - （小さい子 2、計 4 宣言）
                    - `New.Selmer.selmerRelationMatrixEquiv` ［5］ ｛GoodTwists.Selmer.OneSystem｝
                      - （小さい子 3、計 4 宣言）
                    - `New.Selmer.selmerAtPointMinors_spec` ［5］ ｛GoodTwists.Selmer.OneSystem｝
                      - （小さい子 1、計 4 宣言）
                    - （小さい子 14、計 15 宣言）
                  - （小さい子 3、計 4 宣言）
                - （小さい子 3、計 4 宣言）
              - `New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le` ［32］ ｛GoodTwists.Selmer.StickelbergerLine｝
                - `New.Selmer.StickelbergerSystem.ellVal_one_element_singleton_le` → `New.Selmer.ellVal_eulerFactor_le` → `New.Selmer.ellVal_one_sub_mul_one_sub_inv_le` ［8］ ｛GoodTwists.Selmer.StickelbergerLine ×3｝
                  - （小さい子 3、計 4 宣言）
                - `New.Selmer.StickelbergerSystem.congruence_lineChar_element` ［7］ ｛GoodTwists.Selmer.StickelbergerLine｝
                  - （小さい子 4、計 6 宣言）
                - （小さい子 13、計 16 宣言）
              - `New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_eq` → `New.Selmer.sub_one_smul_eq_of_isAuxPrimeDataAt` → `New.Selmer.sub_one_smul_eq_of_tame` ［17］ ｛GoodTwists.Selmer.Untied ×5｝
                - （小さい子 4、計 6 宣言）
              - `New.Selmer.SelmerDatum.twistedLengthLe_pointChar` → `New.Selmer.SelmerDatum.divisibleLength_pointChar_le` ［7］ ｛GoodTwists.Selmer.Line ×2｝
                - （小さい子 2、計 5 宣言）
              - （小さい子 13、計 18 宣言）
            - （小さい子 37、計 37 宣言）
          - `New.Selmer.exists_rootsOfUnity_ellVal_eval_le` → `New.Selmer.exists_evaluationRootCutoff` ［35］ ｛GoodTwists.Selmer.GeneralTheorem、GoodTwists.Selmer.RootsOfUnity｝
            - `New.Selmer.evaluationRoots_spec_of_primitiveRoot` → `New.Selmer.exists_orderedEvaluationRoots` → `New.Selmer.exists_updateCoordinate_le` ［21］ ｛GoodTwists.Selmer.RootsOfUnity ×3｝
              - `New.Selmer.exists_primitiveRoot_eval_le` ［11］ ｛GoodTwists.Selmer.RootsOfUnity｝
                - `New.Selmer.exists_le_weighted_rootCount` ［5］ ｛GoodTwists.Selmer.RootsOfUnity｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 4、計 5 宣言）
              - （小さい子 7、計 7 宣言）
            - （小さい子 7、計 11 宣言）
          - `New.Selmer.TwistPolynomials.isSmallTwist_twist` ［16］ ｛GoodTwists.Selmer.GeneralTheorem｝
            - （小さい子 8、計 15 宣言）
          - （小さい子 27、計 30 宣言）
        - `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` → `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` ［59］ ｛GoodTwists.Selmer.LValueSystems ×2｝
          - `New.Data.CriticalPair.criticalTwistMeasure_spec` ［27］ ｛GoodTwists.Selmer.ClassSums｝
            - `New.Data.CriticalPair.isTwistMeasure_detPeriodMeasure` ［14］ ｛GoodTwists.Selmer.ClassSums｝
              - `New.Data.CriticalPair.detPeriod_mul_upsilonU1_insert` → `New.Rows.detPeriod_insert` ［7］ ｛GoodTwists.Selmer.ClassSums、Exchange.PeriodAtOne｝
                - （小さい子 2、計 5 宣言）
              - （小さい子 4、計 6 宣言）
            - `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` → `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` ［11］ ｛GoodTwists.Selmer.ClassSums、JetEstimates.AlgebraicPartIntegrality｝
              - （小さい子 5、計 6 宣言）
            - （小さい子 1、計 1 宣言）
          - `New.Selmer.stickelbergerOfTwistMeasure` ［6］ ｛GoodTwists.Selmer.LValueSystems｝
            - （小さい子 2、計 5 宣言）
          - `New.Selmer.exists_groupRingEval_eq_of_isIntegralMeasure` ［5］ ｛GoodTwists.Selmer.LValueSystems｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 16、計 17 宣言）
        - `New.Selmer.exists_selmerData_isTorsionLevel` → `New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum` ［26］ ｛GoodTwists.Selmer.TwistingTheorem、GoodTwists.Selmer.MainSummands｝
          - `New.Selmer.IsMainSummandLike.normLength_congruenceTerm_le` → `New.Selmer.congruenceTerm_le` ［7］ ｛GoodTwists.Selmer.MainSummands、GoodTwists.Selmer.SelmerData｝
            - （小さい子 4、計 4 宣言）
          - `New.Selmer.IsMainSummandLike.normLength_placeTerms_add_firstPrimeTerms_le` ［6］ ｛GoodTwists.Selmer.MainSummands｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 5、計 11 宣言）
        - （小さい子 68、計 73 宣言）
      - `New.Selmer.mainSummandRep_spec` → `New.Selmer.IsRepOfType.isMainSummandLike_twistByChar` → `New.Selmer.IsRepOfType.isMainSummandLike` ［26］ ｛GoodTwists.GaloisRepresentations.RowsFromEigensystems ×2、GoodTwists.GaloisRepresentations.RowsAndColumnsFromLabels｝
        - `New.Selmer.IsLiftSetting.commonRootExponent_spec` → `New.Selmer.IsLiftSetting.commonRootExponent_primitive_spec` ［7］ ｛GoodTwists.GaloisRepresentations.RowsAndColumnsFromLabels ×2｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 12、計 13 宣言）
      - `New.Selmer.DenominatorLe.norm_inner_starProjection_le` → `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［10］ ｛ThetaLift.HeckeValues.CentralAction ×3｝
        - （小さい子 5、計 6 宣言）
      - `New.Selmer.exists_isMainSummand_descentPair` ［8］ ｛GoodTwists.GaloisRepresentations.RowsFromEigensystems｝
        - （小さい子 3、計 7 宣言）
      - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` → `New.Data.finrank_goodForm_inf_eigenPart_eq` ［8］ ｛GoodTwists.FitTwistsExist ×2、AutomorphicForm.GoodFormMultiplicities ×2｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 131、計 158 宣言）
    - `New.Selmer.sum_clearingBound_add_padicValNat_le` ［9］ ｛GoodTwists.FitTwistsExist｝
      - （小さい子 3、計 8 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.heightLe_liftDeterminant_ratio` ［949］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight｝
    - `New.Data.heightLe_inv_heckeValueProd_div` ［345］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
      - `New.Data.heightLe_inv_ratio` ［333］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
        - `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift` ［297］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
          - `New.Data.sharpnessVacuumScale_spec` ［242］ ｛JetEstimates.Sharpness.BoundAttained｝
            - `New.Data.leastValLE_twelve` ［184］ ｛JetEstimates.Sharpness.Cases｝
              - `New.CMLattice.leastValLE_six_of_isCouplingFamily` ［51］ ｛ThetaFunction.FormalGroup.Couplings｝
                - `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily` ［46］ ｛ThetaFunction.FormalGroup.Couplings｝
                  - `New.IsCouplingFamily.norm_coeff_pairExponent` ［29］ ｛ThetaFunction.FormalGroup.Couplings｝
                    - `New.IsCouplingFamily.norm_coeff_powerDegree` → `New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` ［15］ ｛ThetaFunction.FormalGroup.Couplings ×2｝
                      - `New.residue_coeff_pderiv_couplingSum_eq` ［6］ ｛ThetaFunction.FormalGroup.NormalForm｝
                        - （小さい子 2、計 5 宣言）
                      - （小さい子 5、計 6 宣言）
                    - `New.copyDeriv_spec` ［7］ ｛ThetaFunction.FormalGroup.Couplings｝
                      - （小さい子 4、計 6 宣言）
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 12、計 16 宣言）
                - （小さい子 4、計 4 宣言）
              - `New.Data.leastValLE_twelve_localPrimeSumTotal_of_le` ［42］ ｛JetEstimates.Sharpness.Cases｝
                - `New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` ［16］ ｛JetEstimates.Sharpness.Cases｝
                  - `New.Data.partnerMinSum_le` ［7］ ｛NumberTheory.Size.NearPairs｝
                    - （小さい子 5、計 6 宣言）
                  - （小さい子 6、計 8 宣言）
                - `New.Data.powerDegree_add_partnerDegree_le_of_isNearPair` ［5］ ｛JetEstimates.Sharpness.Cases｝
                  - （小さい子 3、計 4 宣言）
                - （小さい子 14、計 20 宣言）
              - `New.CMLattice.leastValLE_of_unit_coefficients` ［26］ ｛ThetaFunction.FormalGroup.LeastValuation｝
                - `New.CMLattice.katz_divisibility_bound` ［19］ ｛ThetaFunction.FormalGroup.OneCurve｝
                  - `New.CMLattice.maxDerivNorm_add_le` ［5］ ｛ThetaFunction.FormalGroup.OneCurve｝
                    - （小さい子 2、計 4 宣言）
                  - （小さい子 9、計 13 宣言）
                - （小さい子 6、計 6 宣言）
              - `New.Data.leastValLE_twelve_of_lt` ［11］ ｛JetEstimates.Sharpness.Cases｝
                - （小さい子 5、計 10 宣言）
              - `New.CMLattice.leastValLE_of_copySubst` ［5］ ｛ThetaFunction.FormalGroup.LeastValuation｝
                - （小さい子 1、計 4 宣言）
              - （小さい子 44、計 48 宣言）
            - `New.Data.exists_le_norm_coeff_indicatorDatum` ［17］ ｛JetEstimates.Sharpness.BoundAttained｝
              - （小さい子 11、計 16 宣言）
            - `New.Data.levelFrame_spec` ［17］ ｛ThetaFunction.Vacuum.ShortVectors｝
              - `New.Data.shortPairedOrbit_spec` → `New.Data.le_b_of_eq_dualResolutionFactor` ［9］ ｛ThetaFunction.Vacuum.ShortVectors ×2｝
                - （小さい子 4、計 7 宣言）
              - `New.Parameters.unitLinearVector_spec` ［5］ ｛ThetaFunction.Vacuum.ShortVectors｝
                - （小さい子 1、計 4 宣言）
              - （小さい子 2、計 2 宣言）
            - （小さい子 21、計 23 宣言）
          - `New.Data.monomialKernelTestForm_spec` ［22］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
            - `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` ［7］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
              - （小さい子 3、計 6 宣言）
            - `New.Data.inner_pointForm_kernelForm` ［7］ ｛LowerBound.HeckeValues.HeckeRatioHeightBounds｝
              - （小さい子 3、計 6 宣言）
            - （小さい子 5、計 7 宣言）
          - （小さい子 26、計 32 宣言）
        - `New.Data.heightLe_norm_normalizedPairLift_sq` ［22］ ｛LowerBound.HeckeValues.LiftHeights｝
          - `New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` ［17］ ｛ThetaLift.HeckeValues.PairLiftConjugateNorm｝
            - `New.Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` → `New.Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` → `New.LValueData.map_pairLift` ［11］ ｛ThetaLift.HeckeValues.PairLiftConjugateNorm ×2、ThetaLift.HeckeValues.PairLiftGaloisEquivariance｝
              - （小さい子 4、計 5 宣言）
            - （小さい子 5、計 5 宣言）
          - （小さい子 3、計 4 宣言）
        - （小さい子 12、計 13 宣言）
      - （小さい子 8、計 11 宣言）
    - `New.Data.isComparisonOperator_comparisonOp` ［296］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight｝
      - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` ［89］ ｛LowerBound.ComparisonOperator.GluingMaps、LowerBound.ComparisonOperator.ProductsSpan｝
        - `New.Data.exists_choiceFn_approx` ［39］ ｛LowerBound.ComparisonOperator.ProductsSpan｝
          - `New.Data.averagedKernelDatum_error_le` → `New.Rows.averagedKernelDatum_spec` ［14］ ｛LowerBound.ComparisonOperator.ProductsSpan、LowerBound.ComparisonOperator.ThetaKernelEstimates｝
            - （小さい子 5、計 9 宣言）
          - （小さい子 18、計 24 宣言）
        - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛LowerBound.ComparisonOperator.ThetaKernelEstimates｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 34、計 41 宣言）
      - `New.Data.leftSideSeriesScale_spec` ［28］ ｛LowerBound.ComparisonOperator.FirstFactorBounds｝
        - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛LowerBound.ComparisonOperator.FirstFactorBounds｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 16、計 20 宣言）
      - `New.Rows.twistFactor_mul_inner_adjoint_glue` → `New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral` ［21］ ｛LowerBound.ComparisonOperator.GluingMaps ×2｝
        - `New.Rows.conj_normalizedDescent_glue` → `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm` → `New.Rows.DividedSplitting.normalizedDescent_productForm` ［12］ ｛LowerBound.ComparisonOperator.GluingMaps、LowerBound.ComparisonOperator.GluedForms ×2｝
          - （小さい子 4、計 8 宣言）
        - （小さい子 4、計 6 宣言）
      - `New.Data.isOrthogonalToFalseLifts_comparisonOp` → `New.Rows.isOrthogonalToFalseLifts_glue_periodLift` → `New.Rows.thetaKernelPairing_adjoint_glue_eq_zero` → `New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` ［17］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight、LowerBound.ComparisonOperator.GluingMaps ×3｝
        - `New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero` ［5］ ｛LowerBound.ComparisonOperator.PeriodsOfFalseLifts｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 3、計 7 宣言）
      - `New.Data.hasWeightNormSqLeIf_stackedDetProd` ［16］ ｛LowerBound.ComparisonOperator.LineCoordinates｝
        - `New.Data.hasWeightNormSqLeIf_stackedDet` ［9］ ｛LowerBound.ComparisonOperator.LineCoordinates｝
          - （小さい子 5、計 8 宣言）
        - `New.HasWeightNormSqLeIf.prod` ［6］ ｛LowerBound.ComparisonOperator.LineCoordinates｝
          - （小さい子 5、計 5 宣言）
      - `New.Data.normSqAt_comparisonOp_le` ［16］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight｝
        - `New.Rows.normSqAt_glue_le` ［6］ ｛LowerBound.ComparisonOperator.GluingMaps｝
          - （小さい子 3、計 5 宣言）
        - （小さい子 6、計 9 宣言）
      - `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` → `New.Data.stdClassSum_thirdExchangeKernel_eq_productDatum` → `New.Rows.stdClassSum_rowStabilizer_eq` ［12］ ｛LowerBound.ComparisonOperator.CarrierFormExchanges ×2、LowerBound.ComparisonOperator.CarrierClassSumIntegral｝
        - （小さい子 3、計 6 宣言）
      - `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` ［8］ ｛LowerBound.ComparisonOperator.CarrierFormExchanges｝
        - （小さい子 6、計 7 宣言）
      - `New.Data.comparisonOp_mem_integralForm` → `New.Rows.glue_mem_integralForm` ［7］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight、LowerBound.ComparisonOperator.GluingMaps｝
        - （小さい子 2、計 5 宣言）
      - `New.Data.coe_adjoint_singleLift` ［5］ ｛ThetaLift.Norms.AdjointThetaLift｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 65、計 76 宣言）
    - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` ［135］ ｛LowerBound.ComparisonOperator.PeriodsOfFalseLifts ×3｝
      - `New.Rows.descentsVanish_hyperbolicSum` ［128］ ｛LowerBound.ComparisonOperator.PeriodsOfFalseLifts｝
        - `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［107］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
          - `New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［41］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - `New.DescentPair.eq_smul_translatedBlockFn` ［14］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
              - `New.DescentPair.translatedBlockLevel_spec` ［6］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
                - （小さい子 5、計 5 宣言）
              - （小さい子 6、計 7 宣言）
            - （小さい子 18、計 26 宣言）
          - `New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［36］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
            - `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio` ［9］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
              - （小さい子 6、計 8 宣言）
            - `New.DescentPair.sum_blockAction_eq_zero` ［7］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
              - （小さい子 4、計 6 宣言）
            - `New.DescentPair.singleShearLevel_spec` ［6］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 12、計 13 宣言）
          - （小さい子 26、計 29 宣言）
        - `New.SiegelWeil.descentsVanish_add_planes` ［19］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep｝
          - `New.SiegelWeil.DescentsVanish.bddAbove_lift` → `New.SiegelWeil.norm_theta_sub_zeroTerm_le_after_translation` ［11］ ｛LowerBound.FalseLifts.HyperbolicPlaneStep ×2｝
            - （小さい子 6、計 7 宣言）
          - （小さい子 3、計 7 宣言）
        - （小さい子 1、計 1 宣言）
      - （小さい子 4、計 4 宣言）
    - `_private.New.LowerBound.ComparisonHeights.LiftVolumeHeight.0.New.Data.heightLe_det_liftCompression_div` ［23］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight｝
      - `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` → `New.Data.normSqAt_starProjection_range_goodLift_le` → `New.DescentPair.normSqAt_starProjection_le` ［16］ ｛LowerBound.ComparisonHeights.LiftVolumeHeight ×2、ThetaLift.Descent.FalseLifts｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Rows.DividedSplitting.exists_isGlued` ［18］ ｛LowerBound.ComparisonOperator.GluedLattices｝
      - （小さい子 15、計 17 宣言）
    - `New.Rows.splittingV` ［6］ ｛LowerBound.ComparisonOperator.GluingMaps｝
      - （小さい子 5、計 5 宣言）
    - （小さい子 114、計 125 宣言）
  - `New.Data.exists_span_isAuxiliaryForm_eq_top` ［525］ ｛LowerBound.Twist.LongForms｝
    - `New.Data.span_short_lifts_eq_top` ［164］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
      - `New.Data.lowerChain_integral_and_weylNormSq_le` ［64］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
        - `New.Data.dualPairing_eq_mul_lastPathPeriod` → `New.Data.integral_lowerChainUpTo_eq_lastPathPeriod` → `New.Data.IsFlatRestriction.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［16］ ｛LowerBound.AuxiliaryForms.SpanningForms ×2、LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.GridFirstColumns｝
          - `New.Data.pairing_transposedChain_eq_sum` ［5］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 3、計 5 宣言）
        - `New.Data.lastPathPeriodTermCount_spec` ［13］ ｛LowerBound.AuxiliaryForms.LastPath｝
          - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛LowerBound.AuxiliaryForms.LastPath｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 5、計 7 宣言）
        - `New.Data.lastPathPeriodDenominator_spec` ［7］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
          - （小さい子 3、計 6 宣言）
        - `New.Data.norm_lastPathPeriod_le` ［7］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
          - （小さい子 3、計 6 宣言）
        - （小さい子 19、計 20 宣言）
      - `New.Data.flatRestriction_range_eq_top` → `New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero` → `New.Data.gridRestrictionPoint_spec` ［63］ ｛LowerBound.AuxiliaryForms.FirstPath ×2、LowerBound.AuxiliaryForms.DeepLevelVanishing｝
        - `New.Exchange.peterssonRestrictPoint_spec` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［50］ ｛LowerBound.AuxiliaryForms.DeepLevelVanishing ×2｝
          - `New.Exchange.norm_le_half_of_le_firstMinimum` ［35］ ｛LowerBound.AuxiliaryForms.DeepLevelVanishing｝
            - `New.Exchange.norm_realConv_translatedCoeff_le` ［28］ ｛LowerBound.AuxiliaryForms.DeepLevelVanishing｝
              - `New.Exchange.norm_poincare_period_sub_le` ［21］ ｛LowerBound.AuxiliaryForms.DeepLevelPeriods｝
                - （小さい子 14、計 20 宣言）
              - （小さい子 6、計 6 宣言）
            - （小さい子 5、計 6 宣言）
          - （小さい子 10、計 13 宣言）
        - `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` ［8］ ｛PoincareMap.BesselFunctions.Periods.PositionGroup｝
          - （小さい子 7、計 7 宣言）
        - （小さい子 2、計 2 宣言）
      - （小さい子 29、計 36 宣言）
    - `New.Data.exists_transfersPeriods_first_last` ［132］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.Data.exists_transfersPeriods_of_turn` ［107］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
        - `New.Data.exists_transfersPeriods_diagonal` ［32］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
          - （小さい子 24、計 31 宣言）
        - `New.Data.Corner.IsTurn.isPathDatum_turned` ［30］ ｛LowerBound.AuxiliaryForms.Turns｝
          - `New.Data.Corner.IsTurn.turned_tupleAction` ［8］ ｛LowerBound.AuxiliaryForms.Turns｝
            - （小さい子 7、計 7 宣言）
          - `New.Data.Corner.IsTurn.areMatched_columnFourier` ［5］ ｛LowerBound.AuxiliaryForms.Turns｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 12、計 16 宣言）
        - `New.Data.exists_transfersPeriods_off_diagonal` ［8］ ｛LowerBound.AuxiliaryForms.Turns｝
          - （小さい子 5、計 7 宣言）
        - `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower` ［5］ ｛LowerBound.AuxiliaryForms.Turns｝
          - （小さい子 3、計 4 宣言）
        - `New.Data.Corner.IsTurn.sum_eq_of_squareLaw` ［5］ ｛LowerBound.AuxiliaryForms.Turns｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 26、計 26 宣言）
      - `New.Data.firstLastPathDatum_spec` ［21］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
        - `New.TwoGridPath.turn_induction` ［8］ ｛LowerBound.Chain.GridPaths｝
          - （小さい子 3、計 7 宣言）
        - （小さい子 8、計 12 宣言）
      - （小さい子 3、計 3 宣言）
    - `New.Data.isBranchingPairing_lastPathBranching` ［17］ ｛LowerBound.AuxiliaryForms.LastPath｝
      - `New.Data.gridParam_interlace` ［9］ ｛YoungDiagram.Parameters｝
        - （小さい子 8、計 8 宣言）
      - `New.Exchange.branchingPairingMatrix_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPath｝
        - （小さい子 5、計 6 宣言）
    - `New.Data.exists_firstPathPeriodTransfer` → `New.Data.isProportional_lastPathPeriod` ［11］ ｛LowerBound.AuxiliaryForms.SpanningForms、LowerBound.AuxiliaryForms.LastPath｝
      - （小さい子 5、計 9 宣言）
    - `New.Data.isPathDatum_firstPathDatum` ［11］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
      - （小さい子 5、計 10 宣言）
    - `New.GridPath` ［7］ ｛LowerBound.Chain.GridPaths｝
      - （小さい子 5、計 6 宣言）
    - （小さい子 173、計 182 宣言）
  - `New.Exchange.exchange_identity` ［282］ ｛Exchange.TheoremForPartners｝
    - `New.Exchange.exchange_theorem` ［277］ ｛Exchange.TheoremForPartners｝
      - `New.Exchange.exchange_of_matches` ［87］ ｛Exchange.TheoremForPartners｝
        - `New.Exchange.exists_standardExchangeAt_of_even_rank` ［78］ ｛Exchange.TheoremForPartners｝
          - `New.Exchange.exists_standardExchangeAt_sum_of_realSlice` ［59］ ｛Exchange.RealVectors｝
            - `New.Exchange.IsWittBump.isPeriodIdentity` ［7］ ｛Exchange.RealVectors｝
              - （小さい子 6、計 6 宣言）
            - `New.Exchange.norm_sq_and_standardExchangeAt_of_periodIdentity` ［6］ ｛Exchange.LargeTriple｝
              - （小さい子 2、計 5 宣言）
            - `New.Exchange.exists_contDiff_witt_and_bump` ［6］ ｛Exchange.RealVectors｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 32、計 39 宣言）
          - `New.Exchange.exists_standardExchangeAt_removePlanes` → `New.Exchange.exists_standardExchangeAt_removePlane` → `New.Exchange.removePlaneVector_spec` → `New.Exchange.StandardExchangeAt.of_planeConstantTerm_eq` ［11］ ｛Exchange.RemovingPlanes ×4｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 7、計 7 宣言）
        - （小さい子 4、計 8 宣言）
      - `New.Exchange.standardExchangeAt_of_periodIdentity` ［56］ ｛Exchange.LargeTriple｝
        - `New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity` ［45］ ｛Exchange.LargeTriple｝
          - `New.Exchange.centreCoeff_eq_zero_of_not_representedBy` → `New.Exchange.exists_isometry_fock_functional_eq_zero` ［19］ ｛Exchange.NegativeIndices ×2｝
            - `New.Exchange.eq_zero_of_stabilizer_fixes_polyVector` → `New.Exchange.eval_eq_zero_of_rotation_fixed` ［8］ ｛Exchange.NegativeIndices ×2｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 5、計 6 宣言）
          - `New.Exchange.exists_integral_thetaTerm_eq_of_periods` ［13］ ｛Exchange.LargeTriple｝
            - （小さい子 12、計 12 宣言）
          - `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero` ［5］ ｛Exchange.LargeTriple｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 7、計 7 宣言）
        - `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched` ［9］ ｛Exchange.StableSpacesStandardData｝
          - （小さい子 5、計 8 宣言）
        - （小さい子 1、計 1 宣言）
      - `New.Exchange.exists_normalizedEqualRankPeriod_eq_const` ［45］ ｛Exchange.TheoremForPartners｝
        - `New.Exchange.exists_cone_scaling_ramifiedThetaIntegral` ［24］ ｛Exchange.ConeImage｝
          - `New.Exchange.exists_coneIntegrand_eq_smul` ［15］ ｛Exchange.ConeImage｝
            - `New.Exchange.exists_hasPosMellinTransform_mulVec_eq_smul` ［10］ ｛Exchange.ConeImage｝
              - `New.Exchange.hasPosMellinTransform_comp_conePoint` ［5］ ｛Exchange.ConeImage｝
                - （小さい子 3、計 4 宣言）
              - （小さい子 4、計 4 宣言）
            - （小さい子 4、計 4 宣言）
          - （小さい子 8、計 8 宣言）
        - `New.Exchange.exists_positive_normalizedEqualRankPeriod_const` ［16］ ｛Exchange.TheoremForPartners｝
          - `New.Exchange.exists_normalizedEqualRankPeriod_ne_zero` ［10］ ｛Exchange.TheoremForPartners｝
            - （小さい子 3、計 9 宣言）
          - （小さい子 2、計 5 宣言）
        - （小さい子 3、計 4 宣言）
      - `New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference` ［23］ ｛Exchange.EquivariantDifference｝
        - `New.Exchange.exists_linear_ramifiedThetaIntegral` → `New.Exchange.sameSectionPairs.exists_linear_factor` ［9］ ｛Exchange.EquivariantDifference、Exchange.MatchingPartners｝
          - （小さい子 2、計 5 宣言）
        - （小さい子 10、計 13 宣言）
      - `New.AreMatched.mem_sameSectionPairs` ［8］ ｛Exchange.MatchingPartners｝
        - （小さい子 6、計 7 宣言）
      - `New.Exchange.match_mem_of_stdColDatum` ［7］ ｛Exchange.StableSpacesStandardData｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 43、計 50 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.heightLe_chainDeterminant_one_div` ［95］ ｛LowerBound.Twist.LongForms｝
    - `New.Data.exists_chainDeterminant_one_div_eq` → `New.Data.exists_div_chainDeterminant_one_eq` → `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［89］ ｛LowerBound.Twist.LongForms、LowerBound.Chain.ChainDeterminant ×2｝
      - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［34］ ｛LowerBound.Chain.ChainDeterminant ×2｝
        - `New.Data.exists_inner_weightedChain_eq` → `New.Exchange.IsTriangle.exists_inner_weightedChain_eq` ［16］ ｛LowerBound.Chain.ChainDeterminant、LowerBound.Chain.TriangleNorms｝
          - （小さい子 8、計 14 宣言）
        - `New.Data.lastLevelIndexFactors_spec` ［7］ ｛LowerBound.Chain.ChainNorms｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 6、計 7 宣言）
      - `New.Data.normDet_goodLift_sq_eq` ［12］ ｛LowerBound.Chain.ChainDeterminant｝
        - `New.Data.adjoint_singleLift_comp_eq` → `New.Data.hasSum_inner_singleLift` ［6］ ｛ThetaLift.Norms.AdjointThetaLift ×2｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 2、計 5 宣言）
      - `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` ［7］ ｛LowerBound.Multiplicities.RallisHeckeOperator｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 27、計 32 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Data.exists_isTriangle` ［70］ ｛LowerBound.Chain.ChainNorms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［31］ ｛LowerBound.Chain.ChainNorms｝
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［11］ ｛LowerBound.Chain.ChainNorms｝
        - （小さい子 6、計 10 宣言）
      - （小さい子 14、計 19 宣言）
    - （小さい子 28、計 38 宣言）
  - `New.Exchange.one_square_identity_of_isEdgeFamily` ［48］ ｛LowerBound.Exchange.OneSquare｝
    - `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` ［43］ ｛LowerBound.Exchange.OneSquare｝
      - `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul` ［29］ ｛LowerBound.Exchange.OneSquare｝
        - `New.Exchange.exists_integral_upIntegrand_eq_mul_integral_lift` ［8］ ｛LowerBound.Exchange.OneSquare｝
          - （小さい子 5、計 7 宣言）
        - `New.Exchange.integral_integral_sum_downIntegrand` ［6］ ｛LowerBound.Exchange.OneSquare｝
          - （小さい子 3、計 5 宣言）
        - （小さい子 13、計 14 宣言）
      - （小さい子 11、計 13 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale` → `New.Exchange.exists_twistedClassSum_comparison` → `New.Exchange.standardFrameDeterminantPoly_classSum` ［29］ ｛Exchange.ExplicitMatching.DefiniteExchange ×3｝
    - `New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval` ［17］ ｛Exchange.ExplicitMatching.DefiniteExchange｝
      - `New.Exchange.exists_stackedDetProd_eq_sum_unitary` ［9］ ｛Exchange.ExplicitMatching.DefiniteExchange｝
        - （小さい子 7、計 8 宣言）
      - （小さい子 4、計 7 宣言）
    - （小さい子 5、計 5 宣言）
  - `New.LValueData.inner_pairLift_self_eq_L` ［16］ ｛ThetaLift.HeckeValues.CharacterLiftNorm｝
    - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛ThetaLift.HeckeValues.CharacterLiftNorm｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 9 宣言）
  - `New.Data.triangleFirstLiftRallis_spec` ［15］ ｛LowerBound.Chain.TriangleLifts｝
    - （小さい子 8、計 14 宣言）
  - `New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe` ［15］ ｛Lattice.TwistedLattice｝
    - （小さい子 5、計 14 宣言）
  - `New.Rows.modKernelScale_spec` ［11］ ｛JetEstimates.Kernels.DefiniteKernelSize｝
    - `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` ［6］ ｛JetEstimates.Kernels.DefiniteKernelSize｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 3、計 4 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［11］ ｛ThetaLift.RowLiftData ×2｝
    - （小さい子 6、計 9 宣言）
  - `New.Data.CriticalPair.normalizedPairLift_apply` → `New.Data.CriticalPair.smul_kernelForm_apply` → `New.DescentPair.blockDatum_eq_sum_modDatum` ［9］ ｛ThetaLift.HeckeValues.NormalizedPairLiftExpansion ×2、ThetaLift.AuxiliaryPair｝
    - （小さい子 4、計 6 宣言）
  - `New.DescentPair.isSharp_blockDatum` ［9］ ｛ThetaLift.Norms.AdjointThetaLift｝
    - （小さい子 4、計 8 宣言）
  - `New.Data.CriticalPair.isTameFor_inv_mul_pow` → `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` ［6］ ｛LowerBound.Chain.Moduli ×2｝
    - （小さい子 3、計 4 宣言）
  - `New.Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one` ［5］ ｛Exchange.FirstExchange｝
    - （小さい子 2、計 4 宣言）
  - `New.DescentPair.chosenGLRep` ［5］ ｛ThetaLift.AuxiliaryPair｝
    - （小さい子 3、計 4 宣言）
  - `New.Data.heckeOperator` ［5］ ｛AutomorphicForm.HeckeEigensystems｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 364、計 412 宣言）

### New.Data.localSourceModule_spec：`New.Data.localSourceModule_spec`（950）

- `New.Data.localSourceModule_spec` ［950］ ｛UpperBound.Divisibility.LocalDivisibility｝
  - `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［611］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation、UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
    - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［570］ ｛AutomorphicForm.HeckeEdgeCoordinates｝
      - `New.FrobeniusCycle.elementary_divisors` ［491］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
        - `New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator` ［472］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
          - `New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction` ［439］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
            - `New.FrobeniusCycle.exists_edgeConditionData` ［327］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.defectAverage_spec` ［106］ ｛ElementaryDivisors.AveragingMap｝
                - `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies` → `New.FrobeniusCycle.abs_weight_div_sub_defect_le` ［29］ ｛ElementaryDivisors.AveragingMap ×2｝
                  - `New.FrobeniusCycle.abs_defect_sub_copyWeight_le` ［19］ ｛ElementaryDivisors.FrobeniusFactors｝
                    - `New.FrobeniusCycle.substitutionOperator_conj_mem_gaussFiltration` ［12］ ｛ElementaryDivisors.FrobeniusFactors｝
                      - （小さい子 7、計 11 宣言）
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 5、計 8 宣言）
                - `New.Average.invariantAverage_spec` ［25］ ｛ElementaryDivisors.InvariantAverage｝
                  - （小さい子 13、計 24 宣言）
                - `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub` ［11］ ｛ElementaryDivisors.AveragingMap｝
                  - （小さい子 7、計 10 宣言）
                - `New.FrobeniusCycle.substitutionOperator_map_eq_conj` → `New.FrobeniusCycle.substitutionLetterMatrix_map` ［7］ ｛ElementaryDivisors.FrobeniusFactors ×2｝
                  - （小さい子 3、計 5 宣言）
                - `New.FrobeniusCycle.substitutionOperator_mem` ［5］ ｛ElementaryDivisors.FrobeniusFactors｝
                  - （小さい子 3、計 4 宣言）
                - `New.FrobeniusCycle.partialAverage_empty` ［5］ ｛ElementaryDivisors.AveragingMap｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 19、計 23 宣言）
              - `New.FrobeniusCycle.defect_nonpos_of_extreme_term` ［79］ ｛ElementaryDivisors.RootLemma｝
                - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le` ［66］ ｛ElementaryDivisors.RootLemma｝
                  - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem` ［17］ ｛ElementaryDivisors.RootLemma｝
                    - `New.FrobeniusCycle.RootAt.shiftCoeff_aeval_swapTransvection_X` ［5］ ｛ElementaryDivisors.RootLemma｝
                      - （小さい子 3、計 4 宣言）
                    - （小さい子 8、計 11 宣言）
                  - （小さい子 44、計 48 宣言）
                - （小さい子 12、計 12 宣言）
              - `New.FrobeniusCycle.index_mul_finrank_defectConditions_le` ［66］ ｛ElementaryDivisors.DefectCount｝
                - `New.FrobeniusCycle.exists_defectSlabDegrees` → `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le` ［31］ ｛ElementaryDivisors.DefectLatticePoints ×2｝
                  - `New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab` ［12］ ｛ElementaryDivisors.DefectLatticePoints｝
                    - （小さい子 6、計 11 宣言）
                  - `New.FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos` ［7］ ｛ElementaryDivisors.DefectLatticePoints｝
                    - （小さい子 4、計 6 宣言）
                  - （小さい子 6、計 7 宣言）
                - `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab` → `New.prod_mul_volume_real_inter_degreeSlab` → `New.volume_real_inter_degreeSlab_eq_signed_sum` ［22］ ｛ElementaryDivisors.DefectCount、ElementaryDivisors.PieriCone ×2｝
                  - （小さい子 9、計 14 宣言）
                - （小さい子 10、計 12 宣言）
              - `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` → `New.FrobeniusCycle.pow_add_dvd_of_le_defect` ［9］ ｛ElementaryDivisors.Edges ×2｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 59、計 66 宣言）
            - `New.FrobeniusCycle.exists_basis_det_dvd` ［54］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.sum_finrank_deepForms_le` ［48］ ｛ElementaryDivisors.DeepForms｝
                - `New.FrobeniusCycle.exists_monomialWeight_ge_of_mem_deepForms` ［41］ ｛ElementaryDivisors.DeepForms｝
                  - `New.FrobeniusCycle.entryDotPolynomial_spec` ［7］ ｛ElementaryDivisors.DeepForms｝
                    - （小さい子 4、計 6 宣言）
                  - `New.FrobeniusCycle.specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow` ［5］ ｛ElementaryDivisors.DeepForms｝
                    - （小さい子 3、計 4 宣言）
                  - （小さい子 24、計 28 宣言）
                - （小さい子 6、計 6 宣言）
              - （小さい子 2、計 5 宣言）
            - `New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span` ［17］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one` ［6］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 7、計 10 宣言）
            - （小さい子 33、計 40 宣言）
          - `New.Average.adjointWeight_spec` ［5］ ｛ElementaryDivisors.AdjointWeights｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 24、計 27 宣言）
        - （小さい子 16、計 18 宣言）
      - `New.Columns.HeckeEdges.heckeSplit_apply_rep` ［8］ ｛AutomorphicForm.HeckeEdges｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 66、計 70 宣言）
    - `New.Data.IsMarked.markedFrobeniusCycle` ［7］ ｛NumberTheory.Fields.MarkedPlaces｝
      - （小さい子 4、計 6 宣言）
    - `New.Data.isLargeDegree_of_le_card` ［6］ ｛UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 20、計 23 宣言）
  - `New.Data.gaugeLe_compositeLift_at_N` ［84］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
    - `New.Data.gluedDoubleLiftChainFactor_spec` ［53］ ｛ThetaLift.Chain.LiftsAtLevelPrime｝
      - `New.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［28］ ｛ThetaLift.LiftLawsModuloN｝
        - `New.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator` → `New.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum` ［7］ ｛ThetaLift.LiftLawsModuloN ×2｝
          - （小さい子 5、計 5 宣言）
        - （小さい子 14、計 20 宣言）
      - `New.Data.liftInPairs_gluedDoubleLiftDatum` → `New.IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` ［9］ ｛ThetaLift.Chain.LiftsAtLevelPrime、ThetaLift.ColumnLiftData｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 11、計 15 宣言）
    - `New.Data.schrodingerOpAtN_directDatum_mem_raises` → `New.Data.schrodingerOpAt_directDatum_mem_raises` ［7］ ｛JetEstimates.Kernels.LevelPrimeLiftValuation ×2｝
      - （小さい子 4、計 4 宣言）
    - `New.Data.IsChainDatum.isWeakChainDatum_of_exp` ［5］ ｛ThetaLift.ChainDatumExpansion｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 16、計 18 宣言）
  - `New.Parameters.norm_schurJet_jetSeries_le_of_charges` ［69］ ｛JetEstimates.Vacuum.Divisibility｝
    - `New.Parameters.norm_jet_minorProd_le_of_charges` ［61］ ｛JetEstimates.Divisibility.MinorJetDivisibility｝
      - `New.exists_congruenceDirectionInputs` ［34］ ｛JetEstimates.Divisibility.NullFrames｝
        - （小さい子 27、計 33 宣言）
      - `New.mul_sum_deductionTerm_le` ［7］ ｛JetEstimates.Divisibility.MinorJetDivisibility｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 11、計 19 宣言）
    - （小さい子 4、計 7 宣言）
  - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［65］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation ×2｝
    - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` ［51］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
      - `New.Data.IsWeakChainDatum.datumTransfer_spec` ［31］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
        - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` ［14］ ｛JetEstimates.Divisibility.NeighborLiftValuation｝
          - （小さい子 9、計 13 宣言）
        - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` → `New.Data.IsWeakChainDatum.chainTransferCoeff_spec` → `New.Data.IsWeakChainDatum.scaledLiftTransferCoeff_spec` ［9］ ｛ThetaLift.Chain.HeckeTransfer ×3｝
          - （小さい子 3、計 5 宣言）
        - （小さい子 7、計 7 宣言）
      - （小さい子 15、計 19 宣言）
    - （小さい子 7、計 9 宣言）
  - `New.Data.upIntegralExponent_spec` → `New.Data.colengthDvd_comap_upOperator_pow` ［17］ ｛UpperBound.Divisibility.LevelPrime.ColengthAtLevel、AutomorphicForm.Levels.LevelPrimeColength｝
    - `New.Data.upOperator_mem_integralFormAt` → `New.Data.upOperator_mem_sourceForm` ［10］ ｛AutomorphicForm.Levels.LevelPrimeColength、AutomorphicForm.Levels.LevelPrimeSourceForms｝
      - （小さい子 5、計 8 宣言）
    - （小さい子 4、計 5 宣言）
  - `New.Data.le_divisibilityBound` ［17］ ｛JetEstimates.Divisibility.JetExponent｝
    - （小さい子 11、計 16 宣言）
  - （小さい子 73、計 86 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（483）

- `New.Data.seesaw_identity` ［483］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.gluedVacuumScale_seesawDatum_spec` ［172］ ｛UpperBound.Seesaw.AdmissibleChainData｝
    - `New.Data.gluedVacuumScale_spec` → `New.Data.evaluatedDatumScale_spec` ［163］ ｛UpperBound.Seesaw.AdmissibleChainData ×2｝
      - `New.Data.isAdmissibleEval_doubleLiftEvalY` ［142］ ｛UpperBound.Seesaw.AdmissibleChainData｝
        - `New.Seesaw.isAdmissibleEval_finEval` ［121］ ｛ThetaLift.EdgePairs.AdmissibleEvaluation｝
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
          - （小さい子 49、計 59 宣言）
        - （小さい子 18、計 20 宣言）
      - `New.Data.isAdmissibleCombination_arrowProduct_translatedPointDatumY` → `New.Data.isAdmissibleCombination_translatedPointDatumY` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、ThetaLift.RowLiftData｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 4、計 4 宣言）
    - `New.Data.isAdmissibleCombination_cutSum` → `New.Data.isAdmissibleCombination_cutSumAt` ［7］ ｛UpperBound.Seesaw.WeightedLevelClasses ×2｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.exists_lowerChainUpTo_poincareAt_eq` ［143］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.lowerChainCutScale_spec` ［101］ ｛UpperBound.Seesaw.SeesawIdentity｝
      - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［70］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - `New.Data.map_stringMapFin_latticePlus_gradingY` → `New.Grading.SpansLattice.map_stringMapFin_latticePlus` ［13］ ｛AutomorphicForm.Spaces.LiftTowerGrading、Lattice.StandardLines｝
          - （小さい子 5、計 8 宣言）
        - `New.Grading.smul_map_stringMapFin_latticePlus_le` ［12］ ｛Lattice.Frequency｝
          - （小さい子 7、計 11 宣言）
        - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` → `New.Data.doubleLiftChain_eq_zero_of_ramified` ［9］ ｛UpperBound.Seesaw.UnfoldingStages、ThetaLift.RamifiedLiftVanishing｝
          - （小さい子 1、計 4 宣言）
        - `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt` → `New.Grading.SpansLattice.odd_and_exists_place_of_notMem_latticeMinus` ［9］ ｛Lattice.Sandwich、Lattice.StandardLines｝
          - （小さい子 6、計 6 宣言）
        - `New.Grading.SpansLattice.mem_lattice_iff` ［6］ ｛Lattice.StandardLines｝
          - （小さい子 2、計 5 宣言）
        - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 13、計 15 宣言）
      - `New.Data.integral_mul_liftY_poincareAt` → `New.Data.integral_mul_poincareAt` ［9］ ｛UpperBound.Seesaw.SeesawIdentity、PoincareMap.PoincareSeries.BesselPeriod｝
        - （小さい子 4、計 4 宣言）
      - `New.Grading.cutIntegral_spec` ［7］ ｛AutomorphicForm.Levels.IntegralAsCosetSum｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 13、計 14 宣言）
    - `New.Data.exists_unfoldStage_eq_algFormCoeff` → `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` ［24］ ｛UpperBound.Seesaw.UnfoldingStages ×2｝
      - `_private.New.UpperBound.Seesaw.UnfoldingStages.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn` → `New.Seesaw.DoubleLiftData.doubleBesselMeanFactor_spec` ［16］ ｛UpperBound.Seesaw.UnfoldingStages、ThetaLift.EdgePairs.BesselConstantTerms｝
        - `New.Seesaw.DoubleLiftData.zeroTerm_stackedStringMap_planes` ［7］ ｛ThetaLift.EdgePairs.BesselConstantTerms｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 5、計 5 宣言）
      - （小さい子 3、計 5 宣言）
    - （小さい子 13、計 17 宣言）
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、UpperBound.Seesaw.WeightedLevelClasses ×3｝
    - （小さい子 4、計 6 宣言）
  - `New.Data.exists_isStageCut` ［10］ ｛UpperBound.Seesaw.WeightedLevelClasses｝
    - `New.Seesaw.coverCut_spec` ［5］ ｛AutomorphicForm.Levels.IntegralAsCosetSum｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 5、計 5 宣言）
  - `New.Seesaw.GradeZeroPart.splitting` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 122、計 133 宣言）

### New.Data.exists_le_finrank_iSup_map_goodPoincare：`New.Data.exists_le_finrank_iSup_map_goodPoincare`（452）

- `New.Data.exists_le_finrank_iSup_map_goodPoincare` ［452］ ｛Spanning.EnoughForms｝
  - `New.Data.isSpread_goodPoincare` ［443］ ｛Spanning.SecondMoment.SpanningTheorem｝
    - `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` → `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` → `New.Filling.sum_secondMoment_le` → `_private.New.Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds.0.New.Filling.sum_secondMoment_le_div` ［436］ ｛Spanning.SecondMoment.SpanningTheorem ×2、Spanning.SecondMoment.MomentBounds.HilbertSchmidtBounds、Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds ×2｝
      - `New.Filling.secondMoment_fixer_isOpenElement_le` → `New.Filling.linkSecondMoment_isOpenElement_le` ［391］ ｛Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds、Spanning.MainTerm.EnergyEstimate｝
        - `New.Filling.sum_norm_sum_cosetAmplitude_sq_le` ［346］ ｛Spanning.MainTerm.EnergyEstimate｝
          - `New.Filling.sieve` ［103］ ｛Spanning.MainTerm.GlobalSieve｝
            - `New.Filling.densitySum_le` → `New.Filling.densitySum_succ_le_mul_densitySum_add` → `New.Filling.densitySum_succ_le` ［27］ ｛Spanning.MainTerm.GlobalSieve ×3｝
              - `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` ［17］ ｛Spanning.MainTerm.GlobalSieve｝
                - `New.Filling.integral_stdAddChar_mul_extendToAdeles` ［6］ ｛Spanning.MainTerm.GlobalSieve｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 10、計 10 宣言）
              - （小さい子 3、計 4 宣言）
            - `_private.New.Spanning.MainTerm.GlobalSieve.0.New.Filling.boundsDecay_prod_of_frequencyScaleBound_le` → `New.Filling.sum_frequencies_le` ［27］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - `New.sum_height_inv_cube_le` → `New.sum_weight_filter_denominator_eq_le` ［19］ ｛Spanning.MainTerm.Frequencies ×2｝
                - `New.sum_coset_weight_le` ［9］ ｛Spanning.MainTerm.Frequencies｝
                  - （小さい子 5、計 8 宣言）
                - （小さい子 7、計 7 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.Filling.sq_sum_globalWeight_le` → `New.Filling.sum_globalWeight_le` ［13］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - （小さい子 7、計 9 宣言）
            - （小さい子 32、計 35 宣言）
          - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` ［66］ ｛Spanning.MainTerm.EnergyEstimate｝
            - `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` ［61］ ｛Spanning.MainTerm.SiegelTopBound｝
              - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` ［30］ ｛Spanning.MainTerm.SiegelTopBound｝
                - `New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq` → `New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude` ［24］ ｛Spanning.MainTerm.SiegelTopBound、Spanning.MainTerm.GlobalToLocal｝
                  - `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply` ［7］ ｛Spanning.MainTerm.KloostermanSum｝
                    - （小さい子 3、計 6 宣言）
                  - `New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul` ［7］ ｛Spanning.MainTerm.GlobalToLocal｝
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 7、計 7 宣言）
                - （小さい子 2、計 5 宣言）
              - `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere` ［16］ ｛Spanning.MainTerm.SiegelTopBound｝
                - `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure` → `New.Filling.normDensity_indicator_eq_mul` ［10］ ｛Spanning.MainTerm.SiegelTopBound ×2｝
                  - （小さい子 4、計 7 宣言）
                - （小さい子 5、計 5 宣言）
              - `New.Filling.IsFillingData.exists_step_sum_fiberPairing` ［6］ ｛Spanning.MainTerm.SiegelTopBound｝
                - （小さい子 5、計 5 宣言）
              - （小さい子 6、計 8 宣言）
            - （小さい子 2、計 4 宣言）
          - `New.Filling.IsFillingData.sieveSystem_vectorFixerOnPlaces` ［44］ ｛Spanning.MainTerm.FiniteSieveSystem｝
            - `New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity` ［14］ ｛Spanning.LocalDensities.FinitePlaces.TopFloor｝
              - `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric` → `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral` ［7］ ｛Spanning.LocalDensities.FinitePlaces.TopFloor、Spanning.LocalDensities.FinitePlaces.TopCorrelation｝
                - （小さい子 3、計 5 宣言）
              - `New.Floors.HyperbolicBasis.integral_floorQuadricMeasure_top` → `New.Floors.HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart` ［6］ ｛Spanning.LocalDensities.FinitePlaces.FiberMeasures ×2｝
                - （小さい子 4、計 4 宣言）
            - `New.Filling.IsFillingData.norm_floorForm_div_massRatio_le` → `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le` ［9］ ｛Spanning.MainTerm.FiniteSieveSystem、PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
              - （小さい子 2、計 6 宣言）
            - `New.Filling.IsFillingData.norm_floorForm_div_le_vectorFixerOnPlaces` ［5］ ｛Spanning.MainTerm.FiniteSieveSystem｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 12、計 15 宣言）
          - `New.Filling.IsFillingData.vectorFixerOnPlaces_spec` ［29］ ｛Spanning.MainTerm.FixedLines｝
            - `New.Filling.IsFillingData.onePlaceVectorFixer_spec` ［12］ ｛Spanning.MainTerm.FixedLines｝
              - `New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq` ［5］ ｛Spanning.MainTerm.FixedLines｝
                - （小さい子 4、計 4 宣言）
              - （小さい子 5、計 6 宣言）
            - `New.Filling.IsFillingData.massIntegral_pi_mul_le` → `New.Filling.IsFillingData.massIntegral_pi_eq` ［10］ ｛Spanning.MainTerm.FixedLines ×2｝
              - （小さい子 4、計 7 宣言）
            - （小さい子 5、計 6 宣言）
          - `New.Floors.IntegralPlace.IsLargeLatticeData.fiberPairingMultipliers_mem_nhds` ［6］ ｛Spanning.LocalDensities.FinitePlaces.TopFloor｝
            - （小さい子 2、計 5 宣言）
          - `New.Filling.sieve_constant_le` ［6］ ｛Spanning.MainTerm.EnergyEstimate｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 78、計 91 宣言）
        - `New.Filling.exists_amplitudeSum_eq_sum_cosetAmplitude` ［12］ ｛Spanning.MainTerm.GlobalToLocal｝
          - （小さい子 7、計 11 宣言）
        - （小さい子 24、計 29 宣言）
      - `New.Filling.sum_not_isOpenElement_le` → `New.Filling.sum_leadingMinor_eq_zero_le` → `New.card_mul_sum_det_eq_zero_le` ［12］ ｛Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds ×2、Spanning.Abstract.PositiveType｝
        - （小さい子 3、計 6 宣言）
      - `New.Filling.secondMoment_fixer_univ_le` ［8］ ｛Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 14、計 14 宣言）
    - （小さい子 4、計 6 宣言）
  - （小さい子 4、計 8 宣言）

### New.Filling.enorm_amplitudeSum_mul_le：`New.Filling.enorm_amplitudeSum_mul_le`（369）

- `New.Filling.enorm_amplitudeSum_mul_le` → `New.Filling.enorm_amplitudeSum_le_tsum_termSize` → `New.Filling.enorm_amplitudeSum_le_orbitBound` ［369］ ｛PoincareMap.RemainingTerms.Sum、PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize ×2｝
  - `New.Filling.enorm_amplitudeSum_le_orbitBound_top` ［204］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
    - `New.Filling.enorm_integral_besselKernel_le` → `New.BesselSystem.enorm_integral_pairKernel_cut_le` → `New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le` ［184］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize、PoincareMap.RemainingTerms.OpenCell.OpenCellPairing ×2｝
      - `New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le` ［171］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellPairing｝
        - `New.BesselSystem.openCellBound_spec` ［127］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellBound｝
          - `New.BesselSystem.gramKernelBound_spec` ［108］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellBound｝
            - `New.BesselSystem.isL2Contraction_gramSection` ［83］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellBound｝
              - `New.RealPlace.lintegral_gramSection_integral_le` ［77］ ｛PoincareMap.RemainingTerms.OpenCell.SobolevBound｝
                - `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords` ［68］ ｛PoincareMap.RemainingTerms.OpenCell.SobolevBound｝
                  - `New.RealPlace.lintegral_lintegral_gramSection_le` → `New.RealPlace.lintegral_gramSection_le` ［37］ ｛PoincareMap.RemainingTerms.OpenCell.SobolevBound、PoincareMap.RemainingTerms.OpenCell.MeanValue｝
                    - `New.RealPlace.leGramFibre_gramSectionMeasure` ［28］ ｛PoincareMap.RemainingTerms.OpenCell.MeanValue｝
                      - `New.RealPlace.lintegral_eq_dualFrameOfGram_mul` → `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram` ［6］ ｛PoincareMap.RemainingTerms.OpenCell.MeanValue ×2｝
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 18、計 21 宣言）
                    - （小さい子 4、計 4 宣言）
                  - `New.RealPlace.HasDerivWords.gramSectionWordDeriv_spec` → `New.RealPlace.gramSectionMulLogDeriv_spec` → `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` → `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le` → `New.RealPlace.norm_sectionMatrix_le_pow` ［14］ ｛PoincareMap.RemainingTerms.OpenCell.SobolevBound ×2、PoincareMap.RemainingTerms.OpenCell.GramSection ×3｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 13、計 16 宣言）
                - （小さい子 8、計 8 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.norm_inv_mul_le_of_besselLength_le` ［5］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellBound｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 17、計 19 宣言）
          - `New.RealPlace.gramSectionShift_spec` → `New.RealPlace.gramSectionTransport_spec` ［6］ ｛PoincareMap.RemainingTerms.OpenCell.OpenCellBound、PoincareMap.RemainingTerms.OpenCell.GramSection｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 11、計 12 宣言）
        - （小さい子 38、計 43 宣言）
      - （小さい子 6、計 7 宣言）
    - `New.Filling.prod_pairingBoundSq_le` ［7］ ｛PoincareMap.RemainingTerms.Data.OrbitSize｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 6、計 12 宣言）
  - `New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le` ［154］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
    - `New.Filling.tsum_amplitudeMajorant_orbit_le` → `New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le` → `New.Filling.tsum_schurIntegral_le` ［134］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit ×3｝
      - `New.Filling.schurProductMajorant_spec` ［45］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit｝
        - `New.Filling.HasCellRank.schurLocalMajorant_spec` → `New.Filling.schurLocalMajorant_spec_of_mem_frameBox` → `New.RealPlace.volumeRatioMajorant_spec` ［33］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit ×2、PoincareMap.RemainingTerms.Schur.OneRealPlace｝
          - `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` → `New.RealPlace.IsNegativeBasis.volumeRatio_eq` ［12］ ｛PoincareMap.RemainingTerms.Schur.OneRealPlace ×2｝
            - （小さい子 6、計 7 宣言）
          - （小さい子 14、計 18 宣言）
        - （小さい子 8、計 11 宣言）
      - `New.Filling.lintegral_boxCutoff_le_of_average` ［7］ ｛PoincareMap.RemainingTerms.Schur.SchurTest｝
        - （小さい子 5、計 6 宣言）
      - `New.Filling.tsum_orbit_le_of_isLatticeTranslate` ［6］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 56、計 69 宣言）
    - （小さい子 14、計 19 宣言）
  - （小さい子 7、計 7 宣言）

### New.Filling.sum_termSize_mul_le：`New.Filling.sum_termSize_mul_le`（197）

- `New.Filling.sum_termSize_mul_le` ［197］ ｛PoincareMap.RemainingTerms.Sum｝
  - `New.Filling.sum_pairDiscriminant_inv_le` ［185］ ｛PoincareMap.RemainingTerms.Count.Count｝
    - `New.Filling.sum_pairDiscriminant_inv_le_tsum` ［108］ ｛PoincareMap.RemainingTerms.Count.Count｝
      - `New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le` ［96］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
        - `New.Filling.IsFrameSet.encard_le` ［90］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
          - `_private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq` ［80］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
            - `New.Filling.IsFrameSet.encard_le_of_le_termLattice` ［73］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
              - `New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq` ［54］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
                - `New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq` ［33］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
                  - `New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq` → `_private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.Filling.exists_frameImage_mul_eq_of_sub_mem` → `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq` ［20］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice ×2、PoincareMap.RemainingTerms.Count.FrameCount｝
                    - （小さい子 10、計 12 宣言）
                  - `New.Filling.IsFrameSet.encard_range_sharedVectors_le` → `New.Filling.HasCellRank.norm_sharedVectors_le` ［10］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice、PoincareMap.RemainingTerms.Count.FrameCount｝
                    - （小さい子 5、計 7 宣言）
                  - （小さい子 2、計 2 宣言）
                - `New.Filling.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` ［7］ ｛PoincareMap.RemainingTerms.Count.FrameParts｝
                  - （小さい子 2、計 6 宣言）
                - （小さい子 11、計 13 宣言）
              - （小さい子 11、計 18 宣言）
            - （小さい子 6、計 6 宣言）
          - （小さい子 9、計 9 宣言）
        - （小さい子 4、計 5 宣言）
      - （小さい子 11、計 11 宣言）
    - `New.Filling.sum_discriminant_inv_le` ［68］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
      - `New.Filling.sum_tsum_discWeightIfRowVanishes_le` ［47］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
        - `New.Filling.tsum_index_saturatedLattice_le` → `New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le` → `New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le` ［18］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank、PoincareMap.RemainingTerms.Lattices.Discriminants ×2｝
          - `New.Filling.submoduleZeta_pi_le` ［8］ ｛PoincareMap.RemainingTerms.Lattices.Discriminants｝
            - （小さい子 4、計 7 宣言）
          - （小さい子 6、計 7 宣言）
        - `New.Filling.tsum_sublatticeDiscriminant_inv_le` → `New.Filling.exists_inv_sublatticeDiscriminant_pow_le_prod` → `New.Filling.siegel_lemma` ［13］ ｛PoincareMap.RemainingTerms.Lattices.SiegelLemma ×3｝
          - （小さい子 8、計 8 宣言）
        - `New.Filling.sum_discWeightIfRowVanishes_le_rationalSpan` → `New.Filling.rationalSpan_encard_rowVanishesModPiN_le` → `New.Filling.encard_rowVanishesModPiN_le` ［13］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank ×3｝
          - （小さい子 3、計 5 宣言）
        - （小さい子 2、計 2 宣言）
      - `New.Filling.tsum_discriminant_inv_le_of_out_eq` ［6］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 11、計 14 宣言）
    - （小さい子 8、計 8 宣言）
  - （小さい子 8、計 11 宣言）

### New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（195）

- `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` → `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` ［195］ ｛PoincareMap.BesselFunctions.Periods.PositionGroup ×2｝
  - `New.DiscreteSeries.IsLaplaceDatum.laplace_method` ［168］ ｛PoincareMap.BesselFunctions.Periods.Periods｝
    - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add` ［156］ ｛PoincareMap.BesselFunctions.Periods.Periods ×3｝
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near` ［108］ ｛PoincareMap.BesselFunctions.Periods.Periods｝
        - `New.DiscreteSeries.gaussianAmplitude_spec` ［99］ ｛PoincareMap.BesselFunctions.Periods.GaussianShape｝
          - `New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp` → `New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp` → `New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp` ［66］ ｛PoincareMap.BesselFunctions.Periods.GaussianShape ×2、PoincareMap.BesselFunctions.Periods.OneMinor｝
            - `New.DiscreteSeries.det_one_add_proj_mul_eq_exp` ［42］ ｛PoincareMap.BesselFunctions.Periods.MinorSecondOrder｝
              - `New.DiscreteSeries.expMinorError_spec` ［16］ ｛PoincareMap.BesselFunctions.Periods.MinorSecondOrder｝
                - （小さい子 10、計 15 宣言）
              - `New.DiscreteSeries.norm_logMinorRemainder_le` ［16］ ｛PoincareMap.BesselFunctions.Periods.MinorSecondOrder｝
                - （小さい子 10、計 15 宣言）
              - （小さい子 7、計 9 宣言）
            - `New.DiscreteSeries.norm_crossTraceSum_sub_le` ［5］ ｛PoincareMap.BesselFunctions.Periods.OneMinor｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 7、計 12 宣言）
          - `New.DiscreteSeries.flenstedJensen_reducedExp` ［7］ ｛PoincareMap.BesselFunctions.Periods.OneMinor｝
            - （小さい子 5、計 6 宣言）
          - `New.DiscreteSeries.norm_weightMinors_sq_le_exp` ［5］ ｛PoincareMap.BesselFunctions.Periods.GaussianShape｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 19、計 20 宣言）
        - （小さい子 5、計 8 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec` ［31］ ｛PoincareMap.BesselFunctions.Periods.Localization｝
        - `New.DiscreteSeries.IsLaplaceDatum.blockTranslate_spec` ［12］ ｛PoincareMap.BesselFunctions.Periods.Localization｝
          - （小さい子 9、計 11 宣言）
        - （小さい子 11、計 18 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_of_far` ［6］ ｛PoincareMap.BesselFunctions.Periods.Periods｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 5、計 5 宣言）
    - （小さい子 10、計 11 宣言）
  - `New.DiscreteSeries.IsStationary.isLaplaceDatum` ［14］ ｛PoincareMap.BesselFunctions.Periods.PositionGroup｝
    - （小さい子 8、計 13 宣言）
  - （小さい子 8、計 8 宣言）

### New.Data.besselSystem：`New.Data.besselSystem`（168）

- `New.Data.besselSystem` ［168］ ｛PoincareMap.PoincareSeries.FillingData｝
  - `New.Floors.cutBesselLocalCorrelation_spec` ［137］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
    - `New.Floors.RealPlaceSizes.gauge` ［27］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
      - `New.Floors.RealPlaceSizes.commonVectorBound_spec` ［16］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
        - `New.Floors.kernelEigenFrame_lintegral_le` ［5］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 8、計 10 宣言）
      - （小さい子 9、計 10 宣言）
    - `New.Floors.IsCutBessel.hasDeepVector_of_notMem` ［19］ ｛PoincareMap.LocalDensities.RealPlace.RealShells｝
      - `New.Floors.RealPlaceSizes.stableProducts_eq` → `New.Floors.realDepth_lt_iff` ［9］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge ×2｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 9、計 9 宣言）
    - `New.Floors.IsCutBessel.norm_floorForm_zero_le` ［17］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
      - `New.Floors.IsCutBessel.setLIntegral_quotientPairing_sq_le` ［8］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 8、計 8 宣言）
    - `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul` ［17］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
      - `New.Floors.RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul` → `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar` → `New.Floors.lintegral_dualColumnGaussian_ascConv` ［10］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge ×3｝
        - （小さい子 2、計 4 宣言）
      - `New.Floors.RealPlaceSizes.haarRatio_le` ［5］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Floors.IsCutBessel.formConst_mul_lintegral_le` ［13］ ｛PoincareMap.LocalDensities.RealPlace.RealShells｝
      - `New.Floors.IsCutBessel.pairingNormSq_le` ［6］ ｛PoincareMap.LocalDensities.RealPlace.RealShells｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Floors.IsCutBessel.norm_floorForm_le` ［7］ ｛PoincareMap.LocalDensities.RealPlace.RealShells｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 30、計 36 宣言）
  - `New.IsBesselFunction.hasSchurBound_of_convolve_eq` ［11］ ｛PoincareMap.BesselFunctions.SchurBound｝
    - `New.derivativeKernel_spec` ［6］ ｛PoincareMap.BesselFunctions.SchurBound｝
      - （小さい子 4、計 5 宣言）
    - （小さい子 4、計 4 宣言）
  - （小さい子 15、計 19 宣言）

### New.Data.hasAmplitudeBlocks_scaledPoincare：`New.Data.hasAmplitudeBlocks_scaledPoincare`（82）

- `New.Data.hasAmplitudeBlocks_scaledPoincare` ［82］ ｛PoincareMap.NearIsometry.SecondMomentNearIsometry｝
  - `New.Data.poincare_eq_poincareMap_comp` → `New.Data.poincareAt_besselPoint_besselForm` → `New.Filling.Fits.integral_poincareSeries_eq_period_of_average` ［46］ ｛PoincareMap.PoincareSeries.SeriesPeriod ×3｝
    - `New.Filling.Fits.dotProduct_besselFn_eq_integral_of_average` → `New.Filling.Fits.besselFn_eq_integral_of_average` ［13］ ｛PoincareMap.PoincareSeries.SeriesPeriod、PoincareMap.PoincareSeries.BesselFormula｝
      - （小さい子 6、計 10 宣言）
    - `New.Filling.Fits.integral_besselMeasure_eq_sum` ［7］ ｛PoincareMap.PoincareSeries.SeriesPeriod｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 15、計 22 宣言）
  - `New.Filling.Fits.integral_mul_poincareSeries_eq_sum_classes` → `New.Filling.Fits.integral_mul_poincareSeries` ［9］ ｛PoincareMap.PoincareSeries.PoincareSeries ×2｝
    - （小さい子 4、計 4 宣言）
  - `New.Filling.Fits.poincareBasisForm` → `New.Filling.Fits.poincareBasisSeries_spec` ［6］ ｛PoincareMap.PoincareSeries.PoincareSeries ×2｝
    - （小さい子 1、計 4 宣言）
  - `New.Filling.Fits.petersson_poincare` ［6］ ｛PoincareMap.PoincareSeries.PoincareSeries｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 12、計 14 宣言）

### New.Filling.nonempty_linkSplitting：`New.Filling.nonempty_linkSplitting`（74）

- `New.Filling.nonempty_linkSplitting` ［74］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
  - `New.Filling.minorNorm_sq_le_linkDiscSq_mul` ［40］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
    - `New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal` → `New.Filling.le_genIndex_det_of_le_meetNorm` → `New.Filling.meetNorm_le_genIndex_det` ［21］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice、PoincareMap.Terms.Contributing.Climbing ×2｝
      - `New.Filling.reduceAboveM_det_eq_zero_of_meetsAt` → `New.Filling.pairOccursInColumnsAt_top_of_shared` → `New.Filling.pairOccursInColumnsAt_succ_of_agree` → `New.Filling.vecMul_frameImage_dotProduct_cons_init_eq_of_agrees` ［12］ ｛PoincareMap.Terms.Contributing.Climbing ×4｝
        - （小さい子 6、計 8 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.Filling.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le` → `New.Filling.HasCellRank.norm_det_gram_linkVectors` → `New.Filling.HasCellRank.det_gram_linkVectors_mul` ［8］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice、PoincareMap.RemainingTerms.Links.LinkVectors ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 10、計 10 宣言）
  - `New.Filling.HasLevelLifts.discriminant_sq_le` ［9］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
    - （小さい子 6、計 8 宣言）
  - `New.Filling.exists_hasLevelLifts_linkDiscSq_le` ［7］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
    - （小さい子 2、計 6 宣言）
  - （小さい子 15、計 17 宣言）

### New.Parameters.hasNormalForm_atRoot：`New.Parameters.hasNormalForm_atRoot`（55）

- `New.Parameters.hasNormalForm_atRoot` ［55］ ｛ThetaFunction.FormalGroup.ThetaProducts｝
  - `New.CMLattice.exponentAtRoot_spec` ［20］ ｛ThetaFunction.FormalGroup.Exponent｝
    - `New.CMLattice.inertExponentTsum_spec` → `New.CMLattice.norm_coeff_exponentSeries_eq_one` → `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one` → `New.CMLattice.norm_coeff_pow_taylorVia_translatedX_lt_one` ［13］ ｛ThetaFunction.FormalGroup.Exponent ×2、ThetaFunction.FormalGroup.FrobeniusCongruence ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 4、計 6 宣言）
  - `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` → `New.Parameters.dvd_pow_sub_sum_partner` ［8］ ｛ThetaFunction.FormalGroup.ThetaProducts ×2｝
    - （小さい子 2、計 5 宣言）
  - （小さい子 23、計 26 宣言）

### New.Data.instIsAdmissibleEFilling：`New.Data.instIsAdmissibleEFilling`（54）

- `New.Data.instIsAdmissibleEFilling` ［54］ ｛PoincareMap.PoincareSeries.FillingAdmissible｝
  - `New.Data.scaledSiegelConst_le` ［23］ ｛PoincareMap.PoincareSeries.FillingAdmissible｝
    - `New.Data.prod_frameMass_mul_openCellConst_eq` ［6］ ｛PoincareMap.PoincareSeries.FrameMass｝
      - （小さい子 5、計 5 宣言）
    - `New.Data.card_mul_card_classes_mul_prod_le` ［6］ ｛PoincareMap.PoincareSeries.FillingAdmissible｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 9、計 10 宣言）
  - `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` → `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` → `New.Data.log_filling_besselDegree_mem_Icc` ［11］ ｛PoincareMap.PoincareSeries.FillingAdmissible ×3｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 14、計 19 宣言）

### New.DiscreteSeries.IsSteep.stationaryMatrices_spec：`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`（52）

- `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` ［52］ ｛PoincareMap.BesselFunctions.Periods.StationaryPosition｝
  - `New.DiscreteSeries.IsSteep.isPosition` ［11］ ｛PoincareMap.BesselFunctions.Periods.StationaryPosition｝
    - `New.DiscreteSeries.IsSteep.gram_positionIsometry_inr` ［6］ ｛PoincareMap.BesselFunctions.Periods.StationaryPosition｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 4 宣言）
  - （小さい子 32、計 40 宣言）

### New.Floors.Gauge.lintegral_le_of_shells：`New.Floors.Gauge.lintegral_le_of_shells`（47）

- `New.Floors.Gauge.lintegral_le_of_shells` → `New.Floors.Gauge.IsShell.setLIntegral_le_inv_height` ［47］ ｛PoincareMap.LocalDensities.Places.Shells ×2｝
  - `New.Floors.Gauge.IsShell.setLIntegral_le` → `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq` ［38］ ｛PoincareMap.LocalDensities.Places.Shells、PoincareMap.LocalDensities.Places.OneFrame｝
    - `New.Floors.Gauge.lintegral_weightedSquareIntegral_le` → `New.Floors.Gauge.lintegral_weightedSquare_le` ［31］ ｛PoincareMap.LocalDensities.Places.OneFrame ×2｝
      - `New.Floors.Gauge.lintegral_depthWeight_le` → `New.Floors.Gauge.lintegral_depthWeight_succ_le` → `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le` ［10］ ｛PoincareMap.LocalDensities.Places.FrameDepth ×3｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 13、計 18 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 3、計 5 宣言）

### _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt：`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt`（45）

- `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt` ［45］ ｛PoincareMap.RemainingTerms.SquareExpansion｝
  - `New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq` ［25］ ｛PoincareMap.RemainingTerms.SquareExpansion｝
    - `New.Filling.AvoidsScalarCosets.not_normOnePairOccursFrom_zero` → `New.Filling.firstFrameScalar_spec` ［10］ ｛PoincareMap.RemainingTerms.SquareExpansion ×2｝
      - （小さい子 5、計 7 宣言）
    - `New.Filling.CharsAgree.normOnePairOccursFrom_zero` → `New.Filling.CharsAgree.hasCellRank_of_add_finrank_eq` → `New.Filling.CharsAgree.add_finrank_commonIsotropic_eq` ［9］ ｛PoincareMap.Terms.Contributing.TermStructure ×3｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Filling.secondMoment_remainingTerms_le` → `New.Filling.enorm_amplitudeSum_sq_le` ［8］ ｛PoincareMap.RemainingTerms.Sum ×2｝
    - （小さい子 4、計 4 宣言）
  - `New.Filling.isStable_remainingTerms` ［5］ ｛PoincareMap.Terms.Contributing.TermStructure｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 4、計 6 宣言）

### New.Data.isNearIsometry_e₀_comp_scaledPoincare：`New.Data.isNearIsometry_e₀_comp_scaledPoincare`（43）

- `New.Data.isNearIsometry_e₀_comp_scaledPoincare` ［43］ ｛PoincareMap.NearIsometry.SecondMomentNearIsometry｝
  - `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` ［29］ ｛PoincareMap.SecondMoment.Moments ×3｝
    - `New.Filling.re_sum_coeff_mul_trace_besselTranslate_le` ［17］ ｛PoincareMap.SecondMoment.Moments｝
      - `New.Filling.sum_norm_reducedCharMean_sq_le` ［8］ ｛PoincareMap.SecondMoment.Moments｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 6、計 8 宣言）
    - `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le` ［5］ ｛PoincareMap.SecondMoment.Moments｝
      - （小さい子 2、計 4 宣言）
  - `New.Data.bad_types_rare` → `New.Data.re_coeff_one_sub_goodIdempotentAbove_le` → `New.re_coeff_one_sub_sum_tupleIdem_le` ［12］ ｛PoincareMap.NearIsometry.SecondMomentNearIsometry ×2、PoincareMap.SecondMoment.BadTypes｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 1、計 1 宣言）

### New.Filling.lintegral_classCutoff_eq_unipotentCovolume：`New.Filling.lintegral_classCutoff_eq_unipotentCovolume`（38）

- `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` ［38］ ｛PoincareMap.Terms.Cutoffs.CutoffIntegral｝
  - `New.Filling.rowDomains_spec` ［21］ ｛PoincareMap.Terms.Cutoffs.CutoffIntegral｝
    - （小さい子 15、計 20 宣言）
  - （小さい子 15、計 16 宣言）

### New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul：`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（36）

- `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` ［36］ ｛ThetaFunction.Vacuum.StandardDataProducts｝
  - `New.Parameters.exists_isVacuumExpansion` ［11］ ｛ThetaFunction.Vacuum.StandardDataProducts｝
    - `New.Parameters.exists_intVacuum_eq_sum_of_fourierRepresentatives` ［5］ ｛ThetaFunction.Vacuum.StandardDataProducts｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 5、計 5 宣言）
  - （小さい子 21、計 24 宣言）

### New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top：`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`（34）

- `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` ［34］ ｛UpperBound.TheoremASpanning｝
  - `New.Data.normSqAt_projectedPoincare_le` ［28］ ｛UpperBound.ProjectedPoincareNorm｝
    - `New.Data.weylNormSq_compositeLift_le` → `New.Data.weylNormSq_restrictedChain_le` ［21］ ｛UpperBound.Size.CompositeLiftSize ×2｝
      - `New.Data.weylNormSq_chainCombination_le` ［5］ ｛UpperBound.Size.ChainSize｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.sum_branchExponent` ［5］ ｛YoungDiagram.Weights｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 4、計 9 宣言）
    - `New.Data.normSqAt_lowerChainAtLevel_goodProjTranslate_le` ［5］ ｛ThetaLift.GoodProjectionLifts｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.span_isShort_ramifiedSourceForm_eq_top` ［5］ ｛AutomorphicForm.RamifiedShortSpanning｝
    - （小さい子 3、計 4 宣言）

### New.Data.besselAveragePoint_spec：`New.Data.besselAveragePoint_spec`（32）

- `New.Data.besselAveragePoint_spec` ［32］ ｛PoincareMap.PoincareSeries.FillingData｝
  - `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec` ［25］ ｛PoincareMap.BesselFunctions.LargeFunction｝
    - （小さい子 14、計 24 宣言）
  - （小さい子 4、計 6 宣言）

### New.Filling.pairDiscriminant_sq_le：`New.Filling.pairDiscriminant_sq_le`（30）

- `New.Filling.pairDiscriminant_sq_le` → `New.Filling.torsionIndex_mul_discriminant_commonPart_le` ［30］ ｛PoincareMap.RemainingTerms.Links.Gain ×2｝
  - `New.Filling.LinkSplitting.one_le_mul_linkDiscSq` ［21］ ｛PoincareMap.RemainingTerms.Links.Gain｝
    - `New.Filling.one_le_mul_linkDiscSq` ［8］ ｛PoincareMap.RemainingTerms.Links.Gain｝
      - （小さい子 7、計 7 宣言）
    - （小さい子 12、計 12 宣言）
  - （小さい子 4、計 4 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le：`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`（27）

- `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` ［27］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
  - `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell` ［13］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
    - `New.Floors.IntegralPlace.IsLargeLatticeData.hasDeepVector_of_mem_idealShell` ［7］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio` ［6］ ｛PoincareMap.LocalDensities.FinitePlaces.BesselVector｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 7、計 7 宣言）

### New.Filling.exists_lifts_linkDiscSq_le：`New.Filling.exists_lifts_linkDiscSq_le`（26）

- `New.Filling.exists_lifts_linkDiscSq_le` ［26］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
  - `New.Filling.IsOrthogonalLift.linkDiscSq_mul_sq_eq` ［9］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
    - （小さい子 7、計 8 宣言）
  - `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex` ［5］ ｛PoincareMap.RemainingTerms.Links.OrthogonalLifts｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 8、計 11 宣言）

### New.normalizedBesselAverage_spec：`New.normalizedBesselAverage_spec`（23）

- `New.normalizedBesselAverage_spec` ［23］ ｛PoincareMap.BesselFunctions.CutTailBound｝
  - `New.besselAverageMajorant_spec` ［5］ ｛PoincareMap.BesselFunctions.CutTailBound｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 13、計 17 宣言）

### New.Filling.exists_isFillingData：`New.Filling.exists_isFillingData`（22）

- `New.Filling.exists_isFillingData` ［22］ ｛PoincareMap.Terms.Setting.FillingLevel.FillingLevelData｝
  - `New.Filling.exists_integralPlace` → `New.Filling.integralPlaceOfSkewTrace` ［9］ ｛PoincareMap.Terms.Setting.FillingLevel.FillingLevelData ×2｝
    - （小さい子 6、計 6 宣言）
  - （小さい子 6、計 12 宣言）

### New.Filling.card_reducedImage_besselU：`New.Filling.card_reducedImage_besselU`（22）

- `New.Filling.card_reducedImage_besselU` ［22］ ｛PoincareMap.Terms.Contributing.ReducedGroups｝
  - `New.Filling.mem_reducedImage_besselU` ［16］ ｛PoincareMap.Terms.Contributing.ReducedGroups｝
    - （小さい子 11、計 15 宣言）
  - （小さい子 4、計 5 宣言）

### New.Parameters.pairedOrbitLength_spec：`New.Parameters.pairedOrbitLength_spec`（20）

- `New.Parameters.pairedOrbitLength_spec` ［20］ ｛ThetaFunction.Vacuum.ShortVectors｝
  - `New.Parameters.pairedOrbitVector_spec` ［12］ ｛ThetaFunction.Vacuum.ShortVectors｝
    - `New.Parameters.isTightFrame_sumElim_inv_pow_orbit` ［6］ ｛ThetaFunction.Vacuum.ShortVectors｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 6、計 7 宣言）

### New.Parameters.norm_jet_le_of_isVacuumCombination：`New.Parameters.norm_jet_le_of_isVacuumCombination`（18）

- `New.Parameters.norm_jet_le_of_isVacuumCombination` → `New.Parameters.norm_jet_translate_le` ［18］ ｛JetEstimates.Kernels.GaloisJetBounds ×2｝
  - `New.Parameters.IsJetConjugation.norm_map_intVacuum_le` → `New.Parameters.norm_omega_vac_le` ［9］ ｛ThetaFunction.Vacuum.GaloisConjugation ×2｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 5、計 6 宣言）

### New.Parameters.norm_jet_jetSeries_le_one：`New.Parameters.norm_jet_jetSeries_le_one`（18）

- `New.Parameters.norm_jet_jetSeries_le_one` ［18］ ｛JetEstimates.Vacuum.Divisibility｝
  - `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` ［12］ ｛JetEstimates.Vacuum.ThetaProductJets｝
    - `New.CMLattice.pderiv_mem_jetRing` ［5］ ｛ThetaFunction.FormalGroup.JetRing｝
      - （小さい子 4、計 4 宣言）
    - （小さい子 6、計 6 宣言）
  - （小さい子 4、計 5 宣言）

### New.Filling.isBoxPartitionOfUnity_reducedIndicator：`New.Filling.isBoxPartitionOfUnity_reducedIndicator`（17）

- `New.Filling.isBoxPartitionOfUnity_reducedIndicator` → `New.Filling.IsResidueDomain.isBoxPartitionOfUnity` → `New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` ［17］ ｛PoincareMap.Terms.Cutoffs.Packing、PoincareMap.Terms.Cutoffs.ReducedPoints ×2｝
  - `New.Filling.exists_classUnipotent_frameMatrix_eq` ［6］ ｛PoincareMap.Terms.Cutoffs.ReducedPoints｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 5、計 8 宣言）

### New.Data.signedIndexAtLe_projectedPoincare：`New.Data.signedIndexAtLe_projectedPoincare`（17）

- `New.Data.signedIndexAtLe_projectedPoincare` ［17］ ｛UpperBound.ProjectedPoincareIndex｝
  - `_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` ［5］ ｛UpperBound.ProjectedPoincareIndex｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 7、計 11 宣言）

### New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq：`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`（16）

- `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` ［16］ ｛ThetaLift.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛ThetaLift.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 7、計 8 宣言）

### New.Floors.Gauge.lintegral_mul_invDepthWeight_le：`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`（15）

- `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_succ_le` → `New.Floors.Gauge.lintegral_depth_pow_section_le` ［15］ ｛PoincareMap.LocalDensities.Places.FrameDepth ×4｝
  - （小さい子 10、計 11 宣言）

### New.Filling.isLatticeOfRank_and_pairDiscriminant_le：`New.Filling.isLatticeOfRank_and_pairDiscriminant_le`（14）

- `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` → `New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex` → `New.Filling.map_commonPart_le` → `New.Filling.sub_one_mulVec_mem_colSpan_isotropicFramePair` → `New.Filling.exists_sub_one_mul_eq_isotropicFramePair_mul_add` ［14］ ｛PoincareMap.RemainingTerms.Links.Gain ×5｝
  - （小さい子 2、計 4 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts：`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts`（13）

- `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` → `New.Floors.IntegralPlace.IsLargeLatticeData.exists_stableProducts_eq_unit_mul_integers` ［13］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth ×2｝
  - （小さい子 7、計 9 宣言）

### New.Filling.HasCellRank.finrank_linkedX₀_add_sub：`New.Filling.HasCellRank.finrank_linkedX₀_add_sub`（12）

- `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` → `New.Filling.finrank_linkedX₀_add_one` ［12］ ｛PoincareMap.Terms.Contributing.TermStructure ×2｝
  - （小さい子 5、計 10 宣言）

### New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts：`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`（11）

- `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` ［11］ ｛PoincareMap.LocalDensities.Places.FrameDepth｝
  - `New.Floors.Gauge.hasMatrixSize_sub_one_of_forall_stableProducts` ［6］ ｛PoincareMap.LocalDensities.Places.FrameDepth｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 3、計 4 宣言）

### New.Parameters.exists_isJetConjugation：`New.Parameters.exists_isJetConjugation`（11）

- `New.Parameters.exists_isJetConjugation` → `New.Parameters.exists_isJetConjugate_translates` ［11］ ｛ThetaFunction.Vacuum.GaloisConjugation、ThetaFunction.Vacuum.IntegralVacuum｝
  - （小さい子 6、計 8 宣言）

### New.CMLattice.negLogThetaFrobeniusQuotient_spec：`New.CMLattice.negLogThetaFrobeniusQuotient_spec`（11）

- `New.CMLattice.negLogThetaFrobeniusQuotient_spec` → `New.CMLattice.thetaFrobeniusRemainder_spec` → `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` ［11］ ｛ThetaFunction.FormalGroup.FrobeniusCongruence ×3｝
  - （小さい子 2、計 5 宣言）

### New.Data.compositeLiftLogError_le_errorUnit：`New.Data.compositeLiftLogError_le_errorUnit`（10）

- `New.Data.compositeLiftLogError_le_errorUnit` → `New.Data.card_aPlaces_mul_excess_le` → `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` ［10］ ｛UpperBound.Size.CompositeLiftSize、NumberTheory.Size.PrimeSumRemainder ×2｝
  - （小さい子 2、計 4 宣言）

### New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads：`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`（10）

- `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` ［10］ ｛PoincareMap.LocalDensities.Places.Gains｝
  - （小さい子 4、計 9 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（10）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［10］ ｛AutomorphicForm.GoodFormMultiplicities ×2｝
  - （小さい子 6、計 7 宣言）

### New.Floors.Gauge.pivotL1Norm_sq_le_of_deep：`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`（10）

- `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` → `New.Floors.Gauge.lintegral_deepModulus_sq_le` ［10］ ｛PoincareMap.LocalDensities.Places.Gains ×2｝
  - （小さい子 3、計 5 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | New.Data.integral_forms_long_of_signedIndexAtLe | New.Data.localSourceModule_spec | シーソー恒等式 | New.Data.exists_le_finrank_iSup_map_goodPoincare | New.Filling.enorm_amplitudeSum_mul_le | New.Filling.sum_termSize_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Data.besselSystem | New.Data.hasAmplitudeBlocks_scaledPoincare | New.Filling.nonempty_linkSplitting | New.Parameters.hasNormalForm_atRoot | New.Data.instIsAdmissibleEFilling | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Floors.Gauge.lintegral_le_of_shells | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.besselAveragePoint_spec | New.Filling.pairDiscriminant_sq_le | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Filling.exists_lifts_linkDiscSq_le | New.normalizedBesselAverage_spec | New.Filling.exists_isFillingData | New.Filling.card_reducedImage_besselU | New.Parameters.pairedOrbitLength_spec | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Data.signedIndexAtLe_projectedPoincare | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | New.Parameters.exists_isJetConjugation | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.Data.compositeLiftLogError_le_errorUnit | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AutomorphicForm.ChosenLevelPlaces` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.ClassCounts.ClassCount` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.ClassCounts.ClassNumberBounds` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.DiagonalWeight` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Forms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.GaugeBounds` | 4 | 50% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.GoodFormMultiplicities` | 10 | 50% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  | 1 |  |
| `AutomorphicForm.GoodProjection` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.HeckeEdgeCoordinates` | 16 | 100% | New.Data.localSourceModule_spec |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.HeckeEdges` | 41 | 100% | New.Data.localSourceModule_spec |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.HeckeEigensystems` | 46 | 57% | New.Data.integral_forms_long_of_signedIndexAtLe | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  | 15 |  |
| `AutomorphicForm.LevelTrace` | 8 | 50% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.ChosenLevel` | 5 | 80% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.ExchangeModuli` | 5 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.FirstFactorModulus` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.IntegralAsCosetSum` | 20 | 100% | シーソー恒等式 |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.LevelPrimeColength` | 9 | 78% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.LevelPrimeSourceForms` | 9 | 78% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.SourceLevel` | 5 | 80% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.SourceLevelMembership` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevelContainment` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevels` | 12 | 58% | シーソー恒等式 | 1 |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.UpOperator` | 8 | 88% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.MarkedHeckeOperators` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.RamifiedShortSpanning` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.RamifiedSourceForms.Integrality` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.RamifiedSourceForms.RamificationProjection` | 39 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 39 |  |
| `AutomorphicForm.RamifiedSourceForms.ScalingPrimitives` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `AutomorphicForm.ShortForms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.SourceForms` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.Spaces.GradedLiftSpaces` | 17 | 94% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `AutomorphicForm.Spaces.LiftTowerGrading` | 8 | 62% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `ElementaryDivisors.AdjointWeights` | 7 | 100% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.AveragingMap` | 17 | 100% | New.Data.localSourceModule_spec |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.DeepForms` | 47 | 100% | New.Data.localSourceModule_spec |  | 47 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.DefectCount` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.DefectLatticePoints` | 30 | 100% | New.Data.localSourceModule_spec |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.DegreeSlabEstimates` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.EdgeCoordinates` | 15 | 100% | New.Data.localSourceModule_spec |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.EdgeHeckeOperator` | 5 | 100% | New.Data.localSourceModule_spec |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Edges` | 30 | 100% | New.Data.localSourceModule_spec |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.ElementaryDivisorTheorem` | 16 | 100% | New.Data.localSourceModule_spec |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.FrobeniusFactors` | 42 | 100% | New.Data.localSourceModule_spec |  | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.InvariantAverage` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.LargeDegreeBounds` | 21 | 100% | New.Data.localSourceModule_spec |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.LargeWeightTrace` | 12 | 100% | New.Data.localSourceModule_spec |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.LeviSchurAlgebra` | 34 | 100% | New.Data.localSourceModule_spec |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.LocalPolynomialDensity` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.PieriCone` | 25 | 100% | New.Data.localSourceModule_spec |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.PolynomialConjugation` | 12 | 100% | New.Data.localSourceModule_spec |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.RootLemma` | 25 | 100% | New.Data.localSourceModule_spec |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.RootSubstitutions` | 56 | 100% | New.Data.localSourceModule_spec |  | 56 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.TensorProductFunctionals` | 13 | 100% | New.Data.localSourceModule_spec |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.TwistingData` | 39 | 100% | New.Data.localSourceModule_spec |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.WeightedPolynomialFiltrations` | 18 | 100% | New.Data.localSourceModule_spec |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.ConeImage` | 25 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DeterminantProducts.StackedDeterminant` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DeterminantProducts.Substitutions` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DeterminantProducts.TwoSidedSubstitution` | 10 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.EquivariantDifference` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.ExplicitMatching.DefiniteExchange` | 39 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.ExplicitMatching.ModifiedKernelDecay` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.FirstExchange` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.LargeTriple` | 49 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 49 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.MatchingPartners` | 34 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.NegativeIndices` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.PeriodAtOne` | 10 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.RealVectors` | 56 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 56 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.RemovingPlanes` | 22 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Setup` | 6 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.StableSpacesStandardData` | 24 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TheoremForPartners` | 32 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.VanishingDescends` | 5 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Auxiliary.PrimeSets` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.AuxiliaryNormFamily` | 10 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.AuxiliaryPrimeTie` | 12 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.ClearingBound` | 4 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.DenominatorBound` | 61 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 61 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.DiagonalOperators` | 4 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.EvenClasses` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.FittingBlock` | 33 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.HeckeStrings` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.KummerMaps` | 76 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 76 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.OnePrime` | 67 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 67 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.RibetElement` | 11 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.RibetLemma` | 20 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.RibetMatrices` | 69 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.RibetMethod` | 20 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.TateTwistCocycles` | 5 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.TiedTraces` | 46 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 46 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.TraceRelations` | 32 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.TriangleFitting` | 7 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FirstOrder.TrianglePrimes` | 40 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.FitTwistsExist` | 21 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.AttachedRepresentations` | 26 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.BaseLevelOfLabel` | 23 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.LocalLattices` | 15 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.RowsAndColumnsFromLabels` | 34 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.RowsFromEigensystems` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.GaloisRepresentations.SelmerHypotheses` | 73 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 73 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CupOrthogonalityBounds` | 27 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CupProductBound` | 38 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CutExponentBounds` | 12 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CutLatticeBounds` | 38 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.DeepConstantBounds` | 14 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.DeepPoints` | 12 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.ExponentLattices` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.FewLowJumps` | 18 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.HodgeExpansion` | 34 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.KisinOrders` | 66 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 66 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.LongGap` | 22 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.SafeMoves` | 45 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.ScaledCupPairing` | 31 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.SidePoints` | 57 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.TameCharts` | 33 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.Basic` | 41 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.CrystallineCocycles` | 33 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.CrystallineDefect` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.TateDualBound` | 9 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.AuxiliaryPrimes` | 42 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.AuxiliaryTwists` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.ClassSums` | 22 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Descent` | 31 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.GeneralTheorem` | 30 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.LValueSystems` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Line` | 48 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.MainSummands` | 17 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Mirror` | 27 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.OneSystem` | 42 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.RootsOfUnity` | 33 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.SelmerData` | 76 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 76 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.StickelbergerLine` | 31 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.StickelbergerSystems` | 29 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.TiedSelmerLengths` | 30 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.TwistingTheorem` | 11 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Untied` | 25 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Statement` | 18 | 94% | New.Data.integral_forms_long_of_signedIndexAtLe | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `JetEstimates.AlgebraicPartIntegrality` | 6 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.JetExponent` | 10 | 100% | New.Data.localSourceModule_spec |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.MinorJetDivisibility` | 26 | 100% | New.Data.localSourceModule_spec |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.NeighborLiftValuation` | 14 | 100% | New.Data.localSourceModule_spec |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.NullFrames` | 28 | 100% | New.Data.localSourceModule_spec |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.PredictedDivisibility` | 4 | 100% | New.Data.localSourceModule_spec |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.StandardLiftValuation` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.HeckeValues.AlgebraicPartJetBounds` | 4 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Kernels.DefiniteKernelSize` | 7 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Kernels.GaloisJetBounds` | 14 | 57% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `JetEstimates.Kernels.LevelPrimeLiftValuation` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Kernels.ThetaLiftGauge` | 4 | 50% | 共有 | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `JetEstimates.Sharpness.BoundAttained` | 20 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.Cases` | 36 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Vacuum.Divisibility` | 3 | 33% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `JetEstimates.Vacuum.ThetaProductJets` | 2 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.Colength` | 17 | 82% | New.Data.localSourceModule_spec |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Lattice.CoordinateRestriction` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.FiniteZeroTermLattice` | 8 | 100% | シーソー恒等式 |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.FlagCount` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.Frequency` | 12 | 100% | シーソー恒等式 |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.GluedLevel` | 5 | 100% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.GradedLattices` | 21 | 95% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| `Lattice.Heights` | 15 | 80% | New.Data.integral_forms_long_of_signedIndexAtLe | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Lattice.IntegralMatrixScaling` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Lattice.ParahoricCosets` | 2 | 100% | New.Data.localSourceModule_spec |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.RootSubgroups` | 2 | 100% | New.Data.localSourceModule_spec |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.Sandwich` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.StandardLines` | 31 | 100% | シーソー恒等式 |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Lattice.TwistedLattice` | 47 | 51% | 共有 | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `Lattice.ValuationMatrices` | 11 | 100% | New.Data.localSourceModule_spec |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelPeriods` | 25 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelVanishing` | 32 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurns` | 45 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstPath` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.GridFirstColumns` | 39 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPath` | 70 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 70 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.SpanningForms` | 38 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.Turns` | 82 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 82 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.ChainDeterminant` | 20 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.ChainNorms` | 32 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.GridPaths` | 51 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 51 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.Moduli` | 33 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.PathData` | 91 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 91 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.TriangleLifts` | 55 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.TriangleNorms` | 39 | 97% | New.Data.integral_forms_long_of_signedIndexAtLe | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonData` | 55 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonHeights.LiftVolumeHeight` | 41 | 98% | New.Data.integral_forms_long_of_signedIndexAtLe | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonOperator.CarrierClassSumIntegral` | 15 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.CarrierFormExchanges` | 43 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.FirstFactorBounds` | 22 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.GluedForms` | 13 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.GluedLattices` | 65 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 65 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.GluingMaps` | 69 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.LineCoordinates` | 45 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.PeriodsOfFalseLifts` | 15 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.ProductsSpan` | 27 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperator.ThetaKernelEstimates` | 29 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Exchange.OneSquare` | 48 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Exchange.SquareLaw` | 35 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperbolicPlaneStep` | 19 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.InitialDescentVanishing` | 114 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 114 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.HeckeRatioHeightBounds` | 34 | 97% | New.Data.integral_forms_long_of_signedIndexAtLe | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.HeckeValues.LiftHeights` | 5 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Multiplicities.RallisHeckeOperator` | 18 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Twist.LongForms` | 11 | 73% | New.Data.integral_forms_long_of_signedIndexAtLe | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `LowerBound.Twist.TargetLatticeVolume` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.TwistRatios.TwistedValueHeightBound` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.ChosenIdeles` | 11 | 64% | シーソー恒等式 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.ChosenPlaces` | 43 | 91% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 39 |  |
| `NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal` | 3 | 67% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders` | 17 | 94% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `NumberTheory.Fields.ChosenPlaces.CriticalPairRamification` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.CriticalPairs` | 25 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.DataExistence.Existence` | 123 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 123 |
| `NumberTheory.Fields.DataExistence.LevelRange` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds` | 6 | 67% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  | 4 |  |
| `NumberTheory.Fields.FieldSizes.JetSizeBound` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.FrobeniusCycles` | 22 | 100% | New.Data.localSourceModule_spec |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.IntegralVectorCounts` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.LevelPrimeCharacters` | 10 | 70% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Fields.LevelPrimePlaces` | 8 | 50% | 共有 |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.LiftWeightsLevelsAndTwists` | 51 | 90% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 46 |  |
| `NumberTheory.Fields.MarkedPlaces` | 62 | 56% | New.Data.localSourceModule_spec |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `NumberTheory.Fields.ModulusCardinality` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.PadicPlaces` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.PrimeDecomposition` | 83 | 73% | 共有 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 61 | 20 |
| `NumberTheory.Fields.PrimePartners` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.SplitLevel.EmbeddedMatrices` | 11 | 82% | New.Data.localSourceModule_spec |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.SplitLevel.MatrixReduction` | 20 | 80% | 共有 |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `NumberTheory.Fields.SplitLevel.ResidueData` | 35 | 91% | New.Data.localSourceModule_spec |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Fields.SplitLevel.Residues` | 16 | 69% | 共有 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `NumberTheory.Fields.SplitLevel.ScalarFinAtPlace` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.SplitLevel.SplitPrimeValuations` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Fields.SplitLevel.SquarefreeIdeles` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.WeilData` | 37 | 92% | 共有 | 2 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `NumberTheory.LValues.TwistRatio.CriticalPairRatio` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.LValues.TwistRatio.LValueRatios` | 9 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.LinearSubstitutionDegree` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MonomialDeterminants` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MultiplicityCount` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums` | 2 | 50% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.Size.ExceptionalPrimeBounds` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.FactorialValuation` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.LocalPrimeSums` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Size.NearPairs` | 43 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.PrimeLossBounds` | 33 | 67% | 共有 |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 22 |  |
| `NumberTheory.Size.PrimeSumBounds` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Size.PrimeSumRemainder` | 27 | 48% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  | 8 | 13 |
| `NumberTheory.Size.ValuationRingRowOperations` | 7 | 100% | New.Data.localSourceModule_spec |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twist.TrivialTwist` | 4 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Zeros.PrimeError` | 23 | 87% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  | 1 | 20 |
| `NumberTheory.Zeros.PrimeNumberTheorem` | 11 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |
| `OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `PoincareMap.Abstract.HilbertSchmidt` | 23 | 83% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |
| `PoincareMap.Abstract.SieveSystem` | 23 | 83% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 19 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.BesselFunctions.Average` | 18 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `PoincareMap.BesselFunctions.Basic.BesselBasic` | 109 | 86% | 共有 |  |  |  | 2 | 7 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  | 1 |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 94 |  |
| `PoincareMap.BesselFunctions.Basic.FrameDiscriminant` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.BesselFunctions.CutTailBound` | 28 | 75% | New.normalizedBesselAverage_spec |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.BesselFunctions.LargeFunction` | 52 | 50% | 共有 |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 24 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 26 |  |
| `PoincareMap.BesselFunctions.Orthonormality` | 7 | 57% | New.Data.besselSystem |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.BesselFunctions.Periods.GaussianShape` | 18 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.BesselFunctions.Periods.LaplacePhase` | 13 | 85% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.BesselFunctions.Periods.Localization` | 41 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.BesselFunctions.Periods.MinorSecondOrder` | 48 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.BesselFunctions.Periods.OneMinor` | 35 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.BesselFunctions.Periods.Periods` | 22 | 95% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.BesselFunctions.Periods.PositionGroup` | 34 | 35% | New.Data.integral_forms_long_of_signedIndexAtLe | 12 |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `PoincareMap.BesselFunctions.Periods.Positions` | 47 | 72% | 共有 |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `PoincareMap.BesselFunctions.Periods.StationaryPosition` | 59 | 88% | New.DiscreteSeries.IsSteep.stationaryMatrices_spec |  |  |  |  |  |  |  |  |  |  |  |  | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `PoincareMap.BesselFunctions.SchurBound` | 12 | 100% | New.Data.besselSystem |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.BesselVector` | 41 | 71% | 共有 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  | 29 |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth` | 1 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth` | 26 | 35% | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteShells` | 29 | 48% | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.LocalDensities.FinitePlaces.StandardLevel.BesselStandardLevel` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel` | 57 | 84% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 48 |  |
| `PoincareMap.LocalDensities.Places.Correlations` | 59 | 92% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  | 54 |  |
| `PoincareMap.LocalDensities.Places.Densities` | 33 | 97% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 32 |  |
| `PoincareMap.LocalDensities.Places.FrameDepth` | 45 | 42% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  | 6 |  |  |  |  |  | 2 | 19 |  |
| `PoincareMap.LocalDensities.Places.Gains` | 21 | 38% | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  | 5 | 7 |  |
| `PoincareMap.LocalDensities.Places.Lengths` | 66 | 95% | 共有 |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  | 63 |  |
| `PoincareMap.LocalDensities.Places.OneFrame` | 32 | 56% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 | 11 |  |
| `PoincareMap.LocalDensities.Places.PlaceData` | 71 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |  |
| `PoincareMap.LocalDensities.Places.QuadricPlancherel` | 10 | 80% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  | 8 |  |
| `PoincareMap.LocalDensities.Places.QuadricVolumes` | 25 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.LocalDensities.Places.Shells` | 12 | 83% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.LocalDensities.Places.TwoGauges` | 11 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `PoincareMap.LocalDensities.RealPlace.RealBandLimits` | 27 | 100% | New.Data.besselSystem |  |  |  |  |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.RealPlace.RealPlaceGauge` | 74 | 100% | New.Data.besselSystem |  |  |  |  |  |  |  | 74 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.RealPlace.RealShells` | 40 | 100% | New.Data.besselSystem |  |  |  |  |  |  |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.NearIsometry.ReductionNearIsometry` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.NearIsometry.SecondMomentNearIsometry` | 16 | 44% | 共有 |  |  |  | 2 |  |  |  |  | 1 |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `PoincareMap.PoincareSeries.BesselFormula` | 26 | 62% | 共有 |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.PoincareSeries.BesselPeriod` | 6 | 83% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.PoincareSeries.FillingAdmissible` | 26 | 88% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.PoincareSeries.FillingData` | 34 | 68% | 共有 |  |  |  |  |  |  |  | 6 |  |  |  | 1 |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 23 |  |
| `PoincareMap.PoincareSeries.FrameMass` | 21 | 100% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.PoincareSeries.PoincareSeries` | 68 | 49% | 共有 |  |  |  |  |  |  |  |  | 33 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 33 |  |
| `PoincareMap.PoincareSeries.SeriesPeriod` | 43 | 77% | New.Data.hasAmplitudeBlocks_scaledPoincare |  |  |  |  |  |  |  |  | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `PoincareMap.RemainingTerms.Count.ColumnLattice` | 16 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.Count` | 15 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.FrameCount` | 35 | 97% | New.Filling.sum_termSize_mul_le |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Count.FrameParts` | 42 | 90% | New.Filling.sum_termSize_mul_le |  |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.RemainingTerms.Count.FramesOverLattice` | 26 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.LatticesOfCorank` | 30 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Data.Data` | 17 | 94% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.RemainingTerms.Data.OrbitSize` | 15 | 67% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.RemainingTerms.Lattices.Discriminants` | 59 | 59% | 共有 |  |  |  |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |
| `PoincareMap.RemainingTerms.Lattices.SiegelLemma` | 43 | 49% | 共有 |  |  |  |  |  | 14 |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |
| `PoincareMap.RemainingTerms.Links.CommonLinkLattice` | 30 | 50% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Links.Gain` | 35 | 49% | New.Filling.pairDiscriminant_sq_le |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.RemainingTerms.Links.LinkLattice` | 35 | 43% | New.Filling.exists_lifts_linkDiscSq_le |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  | 9 |  |
| `PoincareMap.RemainingTerms.Links.LinkVectors` | 19 | 89% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Links.OrthogonalLifts` | 26 | 54% | 共有 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `PoincareMap.RemainingTerms.OpenCell.GramSection` | 59 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 59 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.OpenCell.MeanValue` | 35 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.OpenCell.OpenCellBound` | 45 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.OpenCell.OpenCellPairing` | 10 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.OpenCell.SobolevBound` | 28 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.OneRealPlace` | 77 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 77 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.SchurOrbit` | 39 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.SchurTest` | 15 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize` | 25 | 60% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  | 1 | 15 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `PoincareMap.RemainingTerms.Schur.Size.SecondMomentSize` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.RemainingTerms.SquareExpansion` | 42 | 50% | 共有 |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |
| `PoincareMap.RemainingTerms.Sum` | 26 | 35% | 共有 |  |  |  |  | 1 | 8 |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `PoincareMap.SecondMoment.BadTypes` | 6 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.SecondMoment.Moments` | 39 | 59% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.Terms.Cells.BorderedDeterminant` | 48 | 88% | 共有 |  |  |  |  | 2 | 1 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 42 |  |
| `PoincareMap.Terms.Cells.Link` | 78 | 94% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  | 73 |  |
| `PoincareMap.Terms.Cells.Terms` | 58 | 86% | 共有 |  |  |  | 1 | 5 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 50 |  |
| `PoincareMap.Terms.Contributing.Climbing` | 75 | 56% | 共有 |  |  |  | 10 |  |  |  |  |  | 20 |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 42 |  |
| `PoincareMap.Terms.Contributing.ReducedGroups` | 28 | 79% | New.Filling.card_reducedImage_besselU |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.Terms.Contributing.TermStructure` | 72 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  | 43 |  |
| `PoincareMap.Terms.Cutoffs.AmplitudeSums` | 38 | 89% | 共有 |  |  |  |  | 1 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `PoincareMap.Terms.Cutoffs.CutoffIntegral` | 42 | 90% | New.Filling.lintegral_classCutoff_eq_unipotentCovolume |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.Terms.Cutoffs.Packing` | 16 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.Terms.Cutoffs.ReducedPoints` | 30 | 53% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.Terms.Setting.AdelicMatrices` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.Terms.Setting.BesselLevelStructure` | 79 | 96% | 共有 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 76 |  |
| `PoincareMap.Terms.Setting.Box.BoxMeasurability` | 1 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Terms.Setting.Box.UnfoldingBox` | 15 | 93% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `PoincareMap.Terms.Setting.FillingDataAndTerms` | 149 | 95% | 共有 |  |  |  | 3 | 2 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 141 |  |
| `PoincareMap.Terms.Setting.FillingLevel.FillingChosenPlaces` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.Terms.Setting.FillingLevel.FillingLevelComparison` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.Terms.Setting.FillingLevel.FillingLevelData` | 32 | 53% | New.Filling.exists_isFillingData |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.Terms.Setting.FillingLevel.FillingLocalCharacter` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Setting.AdmissibleData` | 83 | 61% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 31 | 51 |
| `Setting.CMConstants.CMCurve` | 3 | 67% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 2 |
| `Setting.CMConstants.VacuumCMConstants` | 2 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |
| `Setting.CyclotomicPlaceOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.FieldsAndPlaces` | 67 | 82% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 | 55 |
| `Setting.LiftIndices` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Setting.Magnitudes` | 93 | 56% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 52 | 38 |
| `Setting.ResidueCharacterOrder` | 1 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Setting.ScaleAndTowerBounds` | 7 | 29% | 共有 | 1 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  | 2 |  |
| `Spanning.Abstract.FewTranslates` | 10 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Abstract.PositiveType` | 8 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.EnoughForms` | 2 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.LocalDensities.FinitePlaces.FiberMeasures` | 19 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.LocalDensities.FinitePlaces.TopCorrelation` | 32 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.LocalDensities.FinitePlaces.TopFloor` | 38 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.CosetAmplitude` | 11 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.EnergyEstimate` | 17 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.FiniteSieveSystem` | 9 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.FixedLines` | 39 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.Frequencies` | 22 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.GlobalSieve` | 66 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 66 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.GlobalToLocal` | 38 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.KloostermanSum` | 13 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.SiegelTopBound` | 31 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds` | 15 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.SecondMoment.MomentBounds.HilbertSchmidtBounds` | 3 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.SecondMoment.SpanningTheorem` | 6 | 100% | New.Data.exists_le_finrank_iSup_map_goodPoincare |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.FormalGroup.Couplings` | 41 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.FormalGroup.Exponent` | 61 | 52% | 共有 |  |  |  |  |  |  |  |  |  |  | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 32 |  |
| `ThetaFunction.FormalGroup.FrobeniusCongruence` | 23 | 48% | New.CMLattice.negLogThetaFrobeniusQuotient_spec |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  | 4 |  |
| `ThetaFunction.FormalGroup.JetRing` | 9 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.FormalGroup.LeastValuation` | 40 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.FormalGroup.NormalForm` | 33 | 55% | 共有 | 11 | 3 |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `ThetaFunction.FormalGroup.OneCurve` | 28 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.FormalGroup.Resolution` | 18 | 56% | 共有 |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `ThetaFunction.FormalGroup.ThetaProducts` | 16 | 81% | New.Parameters.hasNormalForm_atRoot |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaFunction.Vacuum.AdelicRepresentatives` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaFunction.Vacuum.GaloisConjugation` | 18 | 56% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  | 6 |  |
| `ThetaFunction.Vacuum.IntegralVacuum` | 50 | 74% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  | 37 |  |
| `ThetaFunction.Vacuum.IntegralVacuumLattice` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.Vacuum.Scale` | 4 | 50% | New.Parameters.norm_jet_jetSeries_le_one | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.Vacuum.ShortVectors` | 70 | 37% | New.Data.integral_forms_long_of_signedIndexAtLe | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `ThetaFunction.Vacuum.StandardDataNormalForm` | 2 | 100% | New.Data.localSourceModule_spec |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Vacuum.StandardDataProducts` | 34 | 100% | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Vacuum.StandardDataStability` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `ThetaFunction.Vacuum.TightFrames` | 49 | 96% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 47 |  |
| `ThetaFunction.Vacuum.VacuumCombinations` | 2 | 50% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.AdmissibleTranslateCombinations` | 41 | 66% | 共有 |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `ThetaLift.AuxiliaryPair` | 89 | 93% | New.Data.integral_forms_long_of_signedIndexAtLe | 83 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaLift.Chain.ChainConjugateNorm` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chain.ChainValuation` | 5 | 100% | New.Data.localSourceModule_spec |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chain.HeckeTransfer` | 21 | 100% | New.Data.localSourceModule_spec |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chain.KernelConjugateGrowth` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chain.KernelGauge` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Chain.LiftsAtLevelPrime` | 10 | 100% | New.Data.localSourceModule_spec |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chain.RowChainLift` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.ChainDatumExpansion` | 29 | 48% | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `ThetaLift.ColumnLiftData` | 55 | 75% | 共有 |  | 10 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  | 41 |  |
| `ThetaLift.Descent.ChosenGLRep` | 4 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Descent.FalseLifts` | 21 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Descent.PointForms` | 17 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPairSplitPlaces` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.AdmissibleEvaluation` | 37 | 100% | シーソー恒等式 |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.BesselConstantTerms` | 12 | 100% | シーソー恒等式 |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.CompositeThetaIntegral` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.Evaluation` | 80 | 100% | シーソー恒等式 |  |  | 80 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourLattice` | 91 | 100% | シーソー恒等式 |  |  | 91 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourVacuum` | 20 | 100% | シーソー恒等式 |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.FinalRestriction` | 3 | 100% | シーソー恒等式 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.GoodLifts.ChainGoodLifts` | 3 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.GoodLifts.LiftHeckePolynomials` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.GoodLifts.TwistGoodLifts` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.GoodProjectionLifts` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.HeckeValues.CentralAction` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.CharacterLiftNorm` | 28 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.CriticalCharacterPairLift` | 40 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.MonomialWeylCoefficients` | 5 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.NormalizedPairLiftExpansion` | 10 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.PairLiftConjugateNorm` | 11 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.PairLiftGaloisEquivariance` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.HeckeValues.TameCharacterMeasures` | 2 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.LiftChains` | 18 | 89% | 共有 | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `ThetaLift.LiftLawsModuloN` | 23 | 100% | New.Data.localSourceModule_spec |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Norms.AdjointThetaLift` | 57 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Norms.DefiniteKernelScale` | 9 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Norms.LiftPairings` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Norms.VectorKernel` | 9 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPart` | 16 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.RamifiedLiftVanishing` | 5 | 80% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.RankTwistSpaceCharacter` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.RowChain` | 37 | 76% | 共有 | 1 |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |
| `ThetaLift.RowLiftData` | 29 | 48% | New.Data.integral_forms_long_of_signedIndexAtLe | 14 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `ThetaLift.SecondMoment.ParamWOrdering` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.TargetLattice` | 5 | 80% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.TranslationSupport` | 4 | 50% | シーソー恒等式 |  | 1 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.VacuumDatumCombinations` | 8 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` | 3 | 100% | New.Data.localSourceModule_spec |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes` | 9 | 100% | New.Data.localSourceModule_spec |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ColengthAtLevel` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ValuationAtLevel` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.RestrictedChainValuation` | 5 | 100% | New.Data.localSourceModule_spec |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.GainExponentBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincare` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `UpperBound.ProjectedPoincareIndex` | 7 | 57% | New.Data.signedIndexAtLe_projectedPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.ProjectedPoincareNorm` | 5 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Seesaw.AdmissibleChainData` | 16 | 100% | シーソー恒等式 |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 14 | 100% | シーソー恒等式 |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 9 | 100% | シーソー恒等式 |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.UnfoldingStages` | 22 | 100% | シーソー恒等式 |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.WeightedLevelClasses` | 25 | 100% | シーソー恒等式 |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ChainSize` | 8 | 38% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  | 3 |  |
| `UpperBound.Size.CompositeLiftSize` | 8 | 50% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  | 3 |  |
| `UpperBound.TheoremASpanning` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.InsertBlock` | 40 | 92% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `YoungDiagram.LabelsAndIndexTypes` | 1 | 100% | New.Data.integral_forms_long_of_signedIndexAtLe | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.LiftIndicesAndLabels` | 34 | 79% | 共有 | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `YoungDiagram.LiftRanks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.MarkedDiagramCounts` | 1 | 100% | New.Data.localSourceModule_spec |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Parameters` | 69 | 65% | 共有 | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 45 |  |
| `YoungDiagram.ProductsOfMinors` | 2 | 100% | New.Data.localSourceModule_spec |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.RegularParameters.CompatibleDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.RegularParameters.WeightsOfRegularParameters` | 13 | 69% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.RowSize` | 11 | 73% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `YoungDiagram.SourceDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.SteepNumbering` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.SteepParameters` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.TruncatedDiagramCounts` | 16 | 100% | New.Data.localSourceModule_spec |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Weights` | 59 | 90% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 53 |  |

ファイル 483。純度 100% のファイル 338、80% 以上 394、50% 未満 19。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | New.Data.integral_forms_long_of_signedIndexAtLe | New.Data.localSourceModule_spec | シーソー恒等式 | New.Data.exists_le_finrank_iSup_map_goodPoincare | New.Filling.enorm_amplitudeSum_mul_le | New.Filling.sum_termSize_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Data.besselSystem | New.Data.hasAmplitudeBlocks_scaledPoincare | New.Filling.nonempty_linkSplitting | New.Parameters.hasNormalForm_atRoot | New.Data.instIsAdmissibleEFilling | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Floors.Gauge.lintegral_le_of_shells | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.Data.besselAveragePoint_spec | New.Filling.pairDiscriminant_sq_le | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Filling.exists_lifts_linkDiscSq_le | New.normalizedBesselAverage_spec | New.Filling.exists_isFillingData | New.Filling.card_reducedImage_besselU | New.Parameters.pairedOrbitLength_spec | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Data.signedIndexAtLe_projectedPoincare | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | New.Parameters.exists_isJetConjugation | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.Data.compositeLiftLogError_le_errorUnit | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `PoincareMap` | 3178 | 12 |  | 1 | 73 | 369 | 197 | 195 | 168 | 82 | 74 |  | 50 | 52 | 47 | 45 | 41 | 38 |  |  | 32 | 30 | 27 | 26 | 23 | 22 | 22 |  |  |  | 17 |  |  | 15 | 14 | 13 | 12 | 11 |  |  |  | 10 |  | 10 | 1450 |  |
| `GoodTwists` | 1862 | 1861 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound` | 1393 | 1387 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaLift` | 895 | 363 | 79 | 281 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  | 1 | 16 |  |  |  |  |  |  |  |  |  |  |  | 147 |  |
| `NumberTheory` | 780 | 99 | 145 | 9 |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  | 327 | 189 |
| `ThetaFunction` | 514 | 151 | 5 |  |  |  |  |  |  |  |  | 55 |  |  |  |  |  |  | 36 | 1 |  |  |  |  |  |  |  | 20 | 10 | 15 |  |  |  |  |  |  |  |  | 11 | 11 |  |  |  |  | 199 |  |
| `ElementaryDivisors` | 476 |  | 476 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning` | 379 |  |  |  | 379 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange` | 352 | 352 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm` | 314 | 41 | 79 | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 9 |  | 141 |  |
| `Setting` | 261 | 3 | 2 |  |  |  |  |  |  |  |  |  | 2 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  | 103 | 148 |
| `YoungDiagram` | 261 | 39 | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 194 |  |
| `Lattice` | 188 | 24 | 33 | 68 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  | 52 |  |
| `JetEstimates` | 182 | 74 | 88 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `UpperBound` | 147 |  | 23 | 86 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  | 4 |  |  |  | 21 |  |
| `OneSidedBound` | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `Criterion` | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `MainInequality` | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| New.Data.integral_forms_long_of_signedIndexAtLe | 4406 | 192 | 12 | GoodTwists 1861、LowerBound 1387、ThetaLift 363、Exchange 352 |
| New.Data.localSourceModule_spec | 950 | 83 | 10 | ElementaryDivisors 476、NumberTheory 145、JetEstimates 88、AutomorphicForm 79 |
| シーソー恒等式 | 483 | 35 | 6 | ThetaLift 281、UpperBound 86、Lattice 68、AutomorphicForm 38 |
| New.Data.exists_le_finrank_iSup_map_goodPoincare | 452 | 33 | 2 | Spanning 379、PoincareMap 73 |
| New.Filling.enorm_amplitudeSum_mul_le | 369 | 19 | 1 | PoincareMap 369 |
| New.Filling.sum_termSize_mul_le | 197 | 14 | 1 | PoincareMap 197 |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 195 | 8 | 1 | PoincareMap 195 |
| New.Data.besselSystem | 168 | 11 | 1 | PoincareMap 168 |
| New.Data.hasAmplitudeBlocks_scaledPoincare | 82 | 7 | 1 | PoincareMap 82 |
| New.Filling.nonempty_linkSplitting | 74 | 7 | 1 | PoincareMap 74 |
| New.Parameters.hasNormalForm_atRoot | 55 | 5 | 1 | ThetaFunction 55 |
| New.Data.instIsAdmissibleEFilling | 54 | 8 | 3 | PoincareMap 50、NumberTheory 2、Setting 2 |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 52 | 1 | 1 | PoincareMap 52 |
| New.Floors.Gauge.lintegral_le_of_shells | 47 | 5 | 1 | PoincareMap 47 |
| _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | 45 | 5 | 1 | PoincareMap 45 |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | 43 | 7 | 2 | PoincareMap 41、Setting 2 |
| New.Filling.lintegral_classCutoff_eq_unipotentCovolume | 38 | 1 | 1 | PoincareMap 38 |
| New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | 36 | 2 | 1 | ThetaFunction 36 |
| New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 34 | 13 | 6 | UpperBound 9、YoungDiagram 8、ThetaLift 8、AutomorphicForm 5 |
| New.Data.besselAveragePoint_spec | 32 | 4 | 1 | PoincareMap 32 |
| New.Filling.pairDiscriminant_sq_le | 30 | 2 | 1 | PoincareMap 30 |
| New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | 27 | 3 | 1 | PoincareMap 27 |
| New.Filling.exists_lifts_linkDiscSq_le | 26 | 2 | 1 | PoincareMap 26 |
| New.normalizedBesselAverage_spec | 23 | 3 | 1 | PoincareMap 23 |
| New.Filling.exists_isFillingData | 22 | 2 | 1 | PoincareMap 22 |
| New.Filling.card_reducedImage_besselU | 22 | 1 | 1 | PoincareMap 22 |
| New.Parameters.pairedOrbitLength_spec | 20 | 1 | 1 | ThetaFunction 20 |
| New.Parameters.norm_jet_le_of_isVacuumCombination | 18 | 2 | 2 | ThetaFunction 10、JetEstimates 8 |
| New.Parameters.norm_jet_jetSeries_le_one | 18 | 5 | 2 | ThetaFunction 15、JetEstimates 3 |
| New.Filling.isBoxPartitionOfUnity_reducedIndicator | 17 | 4 | 1 | PoincareMap 17 |
| New.Data.signedIndexAtLe_projectedPoincare | 17 | 4 | 4 | Lattice 11、UpperBound 4、AutomorphicForm 1、ThetaLift 1 |
| New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | 16 | 2 | 1 | ThetaLift 16 |
| New.Floors.Gauge.lintegral_mul_invDepthWeight_le | 15 | 2 | 1 | PoincareMap 15 |
| New.Filling.isLatticeOfRank_and_pairDiscriminant_le | 14 | 4 | 1 | PoincareMap 14 |
| New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | 13 | 2 | 1 | PoincareMap 13 |
| New.Filling.HasCellRank.finrank_linkedX₀_add_sub | 12 | 2 | 1 | PoincareMap 12 |
| New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | 11 | 3 | 1 | PoincareMap 11 |
| New.Parameters.exists_isJetConjugation | 11 | 2 | 1 | ThetaFunction 11 |
| New.CMLattice.negLogThetaFrobeniusQuotient_spec | 11 | 1 | 1 | ThetaFunction 11 |
| New.Data.compositeLiftLogError_le_errorUnit | 10 | 5 | 2 | NumberTheory 6、UpperBound 4 |
| New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | 10 | 2 | 1 | PoincareMap 10 |
| New.Data.trace_heckeOnGood_eq | 10 | 3 | 2 | AutomorphicForm 9、Setting 1 |
| New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | 10 | 3 | 1 | PoincareMap 10 |


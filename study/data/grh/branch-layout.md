# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### C：`New.Data.integral_forms_long`（3887）

- `New.Data.integral_forms_long` ［3887］ ｛Determinant.Twist.LongForms｝
  - `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` ［2761］ ｛Determinant.Twist.LongForms｝
    - `New.exists_isRegularFamily` ［1693］ ｛Congruences.FitTwistsExist｝
      - `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［1668］ ｛Congruences.FitTwistsExist｝
        - `New.Selmer.denominatorLe_clearingBound` → `New.Selmer.exists_operator_det_clearingBound` ［1023］ ｛Congruences.FirstOrder.DenominatorBound ×2｝
          - `New.Selmer.exists_operator_ellVal_le_liftValuationBound` ［1013］ ｛Congruences.FirstOrder.DenominatorBound｝
            - `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` ［1005］ ｛Congruences.FirstOrder.DenominatorBound｝
              - `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` ［949］ ｛Congruences.FirstOrder.DenominatorBound｝
                - `New.Selmer.exists_isCommonRibetElement_ellVal_le` → `New.Selmer.ribet_columns` ［698］ ｛Congruences.FirstOrder.DenominatorBound、Congruences.FirstOrder.RibetElement｝
                  - `New.Selmer.eventually_exists_inClass_sum_dualDefect_le` ［508］ ｛Congruences.FirstOrder.TraceRelations｝
                    - `New.Selmer.summand_defect_le_at_place` → `New.Selmer.normLength_dualDefect_le_of_isSummandClass` ［501］ ｛Congruences.LocalLoss.CrystallineDefect ×2｝
                      - `New.Selmer.normLength_dualDefect_le_of_crystallineSizes` ［158］ ｛Congruences.LocalLoss.CrystallineCocycles｝
                        - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows` ［61］ ｛Congruences.Lifting.CutExponentBounds｝
                          - `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap` → `New.Lift.KummerChart.PairingSide.exists_mem_pointsOver_ruleBound_le_of_isLongGap` → `New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty` → `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap` ［28］ ｛Congruences.Lifting.CutExponentBounds ×3、Congruences.Lifting.LongGap｝
                            - `New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap` ［13］ ｛Congruences.Lifting.LongGap｝
                              - `New.Lift.KummerChart.JumpLattice.exists_taylor_expansion_of_mem_stdOrdersPart` ［5］ ｛Congruences.Lifting.LongGap｝
                                - （小さい子 4、計 4 宣言）
                              - （小さい子 3、計 7 宣言）
                            - （小さい子 5、計 5 宣言）
                          - `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_next_le` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_jumps_le` → `New.Lift.KummerChart.PairingSide.exists_p_pow_mul_z_pow_mem_liftIdeal_and_le` → `New.Lift.KummerChart.PairingSide.p_pow_mul_z_pow_div_mem_liftIdeal` → `New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_E_pow` → `New.Lift.KummerChart.exists_smul_frobE_eq_mul_and_zTau_mul_eq` ［14］ ｛Congruences.Lifting.CutExponentBounds ×2、Congruences.Lifting.CupProductBound ×4、Congruences.Lifting.ExponentLattices｝
                            - （小さい子 4、計 4 宣言）
                          - （小さい子 15、計 18 宣言）
                        - `New.Selmer.normLength_dualDefect_le_of_noMultipleNear` → `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le` → `New.Lift.KummerChart.dualDefect_le_of_few_low_weights` ［51］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds ×2｝
                          - `New.Lift.KummerChart.PairingSide.exists_relLength_le_and_isScaledCupCoboundary` ［40］ ｛Congruences.Lifting.FewLowJumps｝
                            - `New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le` ［29］ ｛Congruences.Lifting.FewLowJumps ×2｝
                              - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le` ［16］ ｛Congruences.Lifting.FewLowJumps｝
                                - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le_sum_cost` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_raiseOrder_le` → `New.Lift.KummerChart.PairingSide.exists_sum_smul_sub_mem_deepElements` ［10］ ｛Congruences.Lifting.FewLowJumps ×4｝
                                  - （小さい子 1、計 4 宣言）
                                - （小さい子 3、計 5 宣言）
                              - `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup` ［5］ ｛Congruences.Lifting.HodgeExpansion｝
                                - （小さい子 3、計 4 宣言）
                              - （小さい子 4、計 6 宣言）
                            - （小さい子 8、計 10 宣言）
                          - （小さい子 4、計 4 宣言）
                        - `New.Selmer.LettersReadThick.hasCupExponent_of_le` → `New.Lift.KummerChart.hasCupExponent_sparse_thick` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick` ［10］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.CutExponentBounds｝
                          - （小さい子 6、計 6 宣言）
                        - `New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le` → `New.Lift.KummerChart.hasCupExponent_any_pattern` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern` ［8］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.CutExponentBounds｝
                          - （小さい子 4、計 5 宣言）
                        - （小さい子 25、計 27 宣言）
                      - `New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` → `New.Lift.hasCupExponent_of_isTameType` ［41］ ｛Congruences.LocalLoss.CrystallineDefect、Congruences.Lifting.CupOrthogonalityBounds｝
                        - `New.Lift.TameChart.killsCokernel_of_isKilledBy` ［12］ ｛Congruences.Lifting.TameCharts｝
                          - `New.Lift.TameChart.aeval_tameMultiplier_pow_mul_mem_liftIdeal` ［7］ ｛Congruences.Lifting.TameCharts｝
                            - （小さい子 3、計 6 宣言）
                          - （小さい子 3、計 4 宣言）
                        - `New.Lift.exists_tameChart_e_eq_lcm` → `New.Lift.exists_tameChart` ［9］ ｛Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.TameCharts｝
                          - （小さい子 7、計 7 宣言）
                        - `New.Lift.TameChart.inClass_of_pow_sub_one` ［6］ ｛Congruences.Lifting.CupOrthogonalityBounds｝
                          - （小さい子 2、計 5 宣言）
                        - （小さい子 11、計 11 宣言）
                      - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops` ［34］ ｛Congruences.Lifting.SafeMoves｝
                        - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath` ［22］ ｛Congruences.Lifting.SafeMoves｝
                          - `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath` ［8］ ｛Congruences.Lifting.CupProductBound｝
                            - （小さい子 7、計 7 宣言）
                          - （小さい子 10、計 13 宣言）
                        - （小さい子 8、計 11 宣言）
                      - `New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements` → `New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ` ［18］ ｛Congruences.Lifting.SidePoints ×2｝
                        - `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ` ［8］ ｛Congruences.Lifting.ExponentLattices｝
                          - （小さい子 2、計 7 宣言）
                        - （小さい子 3、計 6 宣言）
                      - `New.Lift.KummerChart.PairingSide.SidePairing.isSafe_of_orders` ［14］ ｛Congruences.Lifting.SafeMoves｝
                        - `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders` ［6］ ｛Congruences.Lifting.HodgeExpansion｝
                          - （小さい子 4、計 5 宣言）
                        - （小さい子 4、計 7 宣言）
                      - `New.Selmer.eventually_exists_lettersReadThick` ［10］ ｛Congruences.LocalLoss.CrystallineDefect｝
                        - （小さい子 5、計 9 宣言）
                      - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_killsCokernel` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_jumps_nonpos` ［8］ ｛Congruences.Lifting.DeepPoints ×2｝
                        - （小さい子 3、計 4 宣言）
                      - `New.Lift.KummerChart.PairingSide.exists_inclKer_eq_of_kerWithOrders` ［8］ ｛Congruences.Lifting.SidePoints｝
                        - （小さい子 4、計 7 宣言）
                      - `New.Lift.KummerChart.exists_isDepthStep` ［6］ ｛Congruences.Lifting.ExponentLattices｝
                        - （小さい子 5、計 5 宣言）
                      - （小さい子 171、計 201 宣言）
                    - （小さい子 5、計 6 宣言）
                  - `New.Selmer.exists_isCommonRibetElement_addVal_le` ［113］ ｛Congruences.FirstOrder.RibetLemma｝
                    - `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det` ［25］ ｛Congruences.FirstOrder.RibetLemma｝
                      - `New.Selmer.exists_ribet_element_of_tied_rows` ［15］ ｛Congruences.FirstOrder.RibetMethod｝
                        - `New.Selmer.exists_ribet_polynomial` ［6］ ｛Congruences.FirstOrder.RibetMethod｝
                          - （小さい子 2、計 5 宣言）
                        - （小さい子 8、計 8 宣言）
                      - `New.Selmer.exists_mulVec_eq_add_mul_of_mem_tiedRows` → `New.Selmer.tieIdeal_le` ［8］ ｛Congruences.FirstOrder.RibetLemma、Congruences.FirstOrder.RibetMatrices｝
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 1、計 1 宣言）
                    - `New.Selmer.nonempty_characterRows` ［24］ ｛Congruences.FirstOrder.RibetMatrices｝
                      - `New.Selmer.exists_mem_fittingIdeal_character` ［6］ ｛Congruences.FirstOrder.RibetMatrices｝
                        - （小さい子 3、計 5 宣言）
                      - （小さい子 9、計 17 宣言）
                    - `New.Selmer.exists_tiedRows_addVal_det_le` ［6］ ｛Congruences.FirstOrder.RibetMatrices｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 47、計 57 宣言）
                  - `New.Selmer.exists_length_le_loss_add_crystallineSelmerLength` ［15］ ｛Congruences.FirstOrder.RibetElement｝
                    - `New.Selmer.crystallineColength_le_sum_dualDefect` → `New.Selmer.relLength_ribetCocycles_le` ［8］ ｛Congruences.FirstOrder.TraceRelations、Congruences.LocalLoss.TateDualBound｝
                      - （小さい子 3、計 5 宣言）
                    - （小さい子 3、計 6 宣言）
                  - `New.Selmer.hasTriangleCost_of_isCharacterCocycle` → `New.Selmer.hasTriangleCost_tateTwist` ［8］ ｛Congruences.FirstOrder.TraceRelations、Congruences.FirstOrder.TateTwistCocycles｝
                    - （小さい子 5、計 6 宣言）
                  - （小さい子 43、計 52 宣言）
                - `New.Selmer.exists_taylorWilesPlaces_hasRootChain` ［120］ ｛Congruences.FirstOrder.DenominatorBound｝
                  - `New.Selmer.exists_isPrimeTriangle` ［108］ ｛Congruences.FirstOrder.TrianglePrimes｝
                    - `New.Selmer.TriangleEntry.exists_forall_mayFollow` ［25］ ｛Congruences.FirstOrder.TrianglePrimes｝
                      - `New.Selmer.TriangleEntry.exists_mayFollow` ［19］ ｛Congruences.FirstOrder.TrianglePrimes｝
                        - `New.Selmer.exists_isKummerMap_notMem_span` → `New.Selmer.exists_card_lt_finrank_kummerReductions` ［8］ ｛Congruences.FirstOrder.TrianglePrimes、Congruences.FirstOrder.KummerMaps｝
                          - （小さい子 4、計 5 宣言）
                        - `New.Selmer.exists_separating_element` ［5］ ｛Congruences.FirstOrder.TrianglePrimes｝
                          - （小さい子 2、計 4 宣言）
                        - （小さい子 3、計 5 宣言）
                      - （小さい子 5、計 5 宣言）
                    - `New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow` ［14］ ｛Congruences.FirstOrder.TrianglePrimes｝
                      - `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` → `New.Selmer.IsKummerMap.sum_eq_zero` ［8］ ｛Congruences.FirstOrder.KummerMaps ×2｝
                        - （小さい子 3、計 4 宣言）
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 63、計 68 宣言）
                  - `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` → `New.Selmer.eventually_exists_hasRootChain` ［10］ ｛Congruences.FirstOrder.DenominatorBound、Congruences.FirstOrder.HeckeStrings｝
                    - （小さい子 3、計 5 宣言）
                  - （小さい子 1、計 1 宣言）
                - `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms` ［112］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                  - `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms` ［101］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                    - `New.Patching.BaseLevel.exists_deformed_norm_family` ［91］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                      - `New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob` ［73］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                        - `New.Patching.TaylorWilesPlaces.LocalChoice.transfer_indLine` → `New.Patching.transfer_comp_firstEntry` → `New.Patching.transfer_firstEntry` ［7］ ｛Congruences.FirstOrder.TiedTraces、Congruences.FirstOrder.OnePrime ×2｝
                          - （小さい子 2、計 4 宣言）
                        - `New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace` ［5］ ｛Congruences.FirstOrder.TiedTraces｝
                          - （小さい子 2、計 4 宣言）
                        - （小さい子 51、計 60 宣言）
                      - `New.Patching.exists_empty_eq_sum_and_insert_eq_mul` ［8］ ｛Congruences.FirstOrder.OnePrime｝
                        - （小さい子 6、計 7 宣言）
                      - （小さい子 5、計 9 宣言）
                    - （小さい子 7、計 9 宣言）
                  - （小さい子 9、計 10 宣言）
                - （小さい子 15、計 18 宣言）
              - `New.Selmer.exists_baseLevel` ［28］ ｛Congruences.GaloisRepresentations.BaseLevelOfLabel｝
                - `New.Selmer.IsFormOfType.isRepOfType_normalisedRep` ［9］ ｛Congruences.GaloisRepresentations.BaseLevelOfLabel｝
                  - （小さい子 7、計 8 宣言）
                - （小さい子 15、計 18 宣言）
              - `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts` ［6］ ｛Congruences.FirstOrder.DenominatorBound｝
                - （小さい子 2、計 5 宣言）
              - （小さい子 17、計 21 宣言）
            - （小さい子 5、計 7 宣言）
          - （小さい子 6、計 8 宣言）
        - `New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` → `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` ［461］ ｛Congruences.FitTwistsExist、Congruences.Selmer.TwistingTheorem｝
          - `New.Selmer.exists_anticyclotomic_twist` ［314］ ｛Congruences.Selmer.GeneralTheorem｝
            - `New.Selmer.exists_twistPolynomials` ［242］ ｛Congruences.Selmer.Line｝
              - `New.Selmer.exists_isTiedPrimes_card_le_and_length_le` ［120］ ｛Congruences.Selmer.Descent｝
                - `New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le` ［104］ ｛Congruences.Selmer.Descent｝
                  - `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le` → `New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit` ［80］ ｛Congruences.Selmer.Descent ×2｝
                    - `New.Selmer.SelmerDatum.length_dualSelmer_le` ［36］ ｛Congruences.Selmer.Mirror｝
                      - `New.Selmer.SelmerDatum.exists_linearMap_apply_eq_dualSelmer_conj` → `New.Selmer.SelmerDatum.mirrorForm_eq_zero` ［22］ ｛Congruences.Selmer.Mirror ×2｝
                        - `New.Selmer.SelmerDatum.mirrorForm_add_swap_eq_zero` → `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero` ［14］ ｛Congruences.Selmer.Mirror ×2｝
                          - `New.Selmer.SelmerDatum.dualSelmer_frob_add_conj_frob_eq_zero` ［5］ ｛Congruences.Selmer.Mirror｝
                            - （小さい子 4、計 4 宣言）
                          - （小さい子 5、計 7 宣言）
                        - （小さい子 4、計 4 宣言）
                      - `New.Selmer.SelmerDatum.span_image_sahGroup_eq_top` ［5］ ｛Congruences.Selmer.SelmerData｝
                        - （小さい子 2、計 4 宣言）
                      - （小さい子 7、計 8 宣言）
                    - `New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` → `New.Selmer.SelmerDatum.exists_sum_length_localCocycles_tied_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placeOver_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placesDividing_le` ［12］ ｛Congruences.Selmer.Count ×4｝
                      - （小さい子 2、計 4 宣言）
                    - （小さい子 23、計 27 宣言）
                  - `New.Selmer.exists_slope_totalTiedLength_lt` ［8］ ｛Congruences.Selmer.Descent｝
                    - （小さい子 6、計 7 宣言）
                  - `New.Selmer.IsTiedPrimes.insert_of_isNewAuxiliaryPrime` ［5］ ｛Congruences.Selmer.SelmerData｝
                    - （小さい子 4、計 4 宣言）
                  - （小さい子 10、計 10 宣言）
                - `New.Selmer.exists_isAuxPrimeDataAt` ［6］ ｛Congruences.Selmer.AuxiliaryPrimes｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 8、計 9 宣言）
              - `New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes` ［91］ ｛Congruences.Selmer.Line｝
                - `New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le` ［27］ ｛Congruences.Selmer.StickelbergerLine｝
                  - `New.Selmer.StickelbergerSystem.ellVal_one_element_singleton_le` → `New.Selmer.ellVal_eulerFactor_le` → `New.Selmer.ellVal_one_sub_mul_one_sub_inv_le` ［8］ ｛Congruences.Selmer.StickelbergerLine ×3｝
                    - （小さい子 3、計 4 宣言）
                  - `New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element` ［7］ ｛Congruences.Selmer.StickelbergerLine｝
                    - （小さい子 4、計 6 宣言）
                  - （小さい子 10、計 11 宣言）
                - `New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le` ［24］ ｛Congruences.Selmer.Line｝
                  - `New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd` ［19］ ｛Congruences.Selmer.Line｝
                    - `New.Selmer.exists_sharp_polynomial` → `New.Selmer.exists_isLeast_length_selmerAtPoint` → `New.Selmer.exists_matrix_selmerAtPoint_equiv` → `New.Selmer.exists_matrix_selmerModule_equiv` ［14］ ｛Congruences.Selmer.OneSystem ×4｝
                      - （小さい子 5、計 8 宣言）
                    - （小さい子 3、計 4 宣言）
                  - （小さい子 3、計 4 宣言）
                - `New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_eq` → `New.Selmer.sub_one_smul_eq_of_isAuxPrimeDataAt` → `New.Selmer.sub_one_smul_eq_of_tame` ［16］ ｛Congruences.Selmer.Untied ×5｝
                  - （小さい子 4、計 6 宣言）
                - `New.Selmer.SelmerDatum.twistedLengthLe_pointChar` ［5］ ｛Congruences.Selmer.Line｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 13、計 18 宣言）
              - （小さい子 30、計 30 宣言）
            - `New.Selmer.exists_rootsOfUnity_ellVal_eval_le` → `New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add` ［30］ ｛Congruences.Selmer.GeneralTheorem、Congruences.Selmer.RootsOfUnity｝
              - `New.Selmer.exists_ellVal_eval_piecewise_le_add` → `New.Selmer.exists_ellVal_eval_update_le_add` ［21］ ｛Congruences.Selmer.RootsOfUnity ×2｝
                - `New.Selmer.exists_rootOfUnity_eval_le_gaussVal_add` ［12］ ｛Congruences.Selmer.RootsOfUnity｝
                  - `New.Selmer.exists_card_rootsOfValuation_mul_le` ［5］ ｛Congruences.Selmer.RootsOfUnity｝
                    - （小さい子 1、計 4 宣言）
                  - （小さい子 4、計 6 宣言）
                - （小さい子 7、計 7 宣言）
              - （小さい子 5、計 6 宣言）
            - `New.Selmer.TwistPolynomials.isSmallTwist_twist` ［14］ ｛Congruences.Selmer.GeneralTheorem｝
              - （小さい子 7、計 13 宣言）
            - （小さい子 24、計 27 宣言）
          - `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` → `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` ［52］ ｛Congruences.Selmer.LValueSystems ×2｝
            - `New.Data.CriticalPair.exists_isTwistMeasure` ［28］ ｛Congruences.Selmer.ClassSums｝
              - `New.Data.CriticalPair.exists_isTwistMeasure_of_z_eq_one` ［16］ ｛Congruences.Selmer.ClassSums｝
                - `New.Data.CriticalPair.detPeriod_mul_upsilonU1_insert` → `New.Rows.detPeriod_insert` ［7］ ｛Congruences.Selmer.ClassSums、OneLift.HeckeValues.PeriodAtOne｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 6、計 8 宣言）
              - `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` → `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` ［10］ ｛Congruences.Selmer.ClassSums、OneLift.HeckeValues.AlgebraicPartIntegrality｝
                - （小さい子 5、計 6 宣言）
              - （小さい子 1、計 1 宣言）
            - （小さい子 13、計 20 宣言）
          - `New.Selmer.exists_selmerData_isTorsionLevel` → `New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum` ［24］ ｛Congruences.Selmer.TwistingTheorem、Congruences.Selmer.MainSummands｝
            - `New.Selmer.IsMainSummandLike.normLength_congruenceTerm_le` → `New.Selmer.congruenceTerm_le` ［7］ ｛Congruences.Selmer.MainSummands、Congruences.Selmer.SelmerData｝
              - （小さい子 4、計 4 宣言）
            - `New.Selmer.IsMainSummandLike.normLength_placeTerms_add_firstPrimeTerms_le` ［6］ ｛Congruences.Selmer.MainSummands｝
              - （小さい子 4、計 5 宣言）
            - （小さい子 5、計 9 宣言）
          - （小さい子 63、計 68 宣言）
        - `New.Selmer.exists_isMainSummand_of_isRepOfType` → `New.Selmer.IsRepOfType.isMainSummandLike_twistByChar` → `New.Selmer.IsRepOfType.isMainSummandLike` ［26］ ｛Congruences.GaloisRepresentations.RowsFromEigensystems ×2、Congruences.GaloisRepresentations.RowsAndColumnsFromLabels｝
          - `New.Selmer.IsLiftSetting.exists_isCommonRootPower` → `New.Selmer.IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial` ［8］ ｛Congruences.GaloisRepresentations.RowsAndColumnsFromLabels ×2｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 11、計 12 宣言）
        - `New.Selmer.DenominatorLe.norm_inner_starProjection_le` → `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［10］ ｛OneLift.HeckeValues.CentralAction ×3｝
          - （小さい子 5、計 6 宣言）
        - `New.Selmer.exists_isMainSummand_descentPair` ［8］ ｛Congruences.GaloisRepresentations.RowsFromEigensystems｝
          - （小さい子 3、計 7 宣言）
        - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForms_inf_eigenPart_eq_bot_of_eq_bot` ［7］ ｛Congruences.FitTwistsExist ×2、Spanning.Multiplicities.EqualMultiplicities｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 111、計 132 宣言）
      - `New.Selmer.sum_clearingBound_add_padicValNat_le` ［9］ ｛Congruences.FitTwistsExist｝
        - （小さい子 3、計 8 宣言）
      - （小さい子 14、計 15 宣言）
    - `New.Data.heightLe_liftDeterminant_ratio` ［829］ ｛OneLift.LiftVolumeHeight｝
      - `New.Data.heightLe_inv_heckeValueProd_div` ［287］ ｛OneLift.HeckeValues.TwistedValueHeights｝
        - `New.Data.heightLe_inv_ratio` ［281］ ｛OneLift.HeckeValues.TwistedValueHeights｝
          - `New.Data.exists_isTestForm_le_norm_inner_trivialLift` ［254］ ｛OneLift.HeckeValues.TwistedValueHeights｝
            - `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` ［210］ ｛Derivatives.Sharpness.BoundAttained｝
              - `New.Data.leastValLE_twelve` ［171］ ｛Derivatives.Sharpness.Cases｝
                - `New.CMLattice.leastValLE_six_of_isCouplingFamily` ［42］ ｛Derivatives.Sharpness.Couplings｝
                  - `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily` ［37］ ｛Derivatives.Sharpness.Couplings｝
                    - `New.IsCouplingFamily.norm_coeff_pairExponent` ［25］ ｛Derivatives.Sharpness.Couplings｝
                      - `New.IsCouplingFamily.norm_coeff_powerDegree` → `New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` ［15］ ｛Derivatives.Sharpness.Couplings ×2｝
                        - `New.residue_coeff_pderiv_couplingSum_eq` ［6］ ｛Derivatives.Divisibility.NormalForm｝
                          - （小さい子 2、計 5 宣言）
                        - （小さい子 5、計 6 宣言）
                      - `New.exists_jet_prod_copySubst_couplingSubst` ［7］ ｛Derivatives.Sharpness.Couplings｝
                        - （小さい子 4、計 6 宣言）
                      - （小さい子 2、計 2 宣言）
                    - （小さい子 9、計 11 宣言）
                  - （小さい子 4、計 4 宣言）
                - `New.Data.leastValLE_twelve_localPrimeSumTotal_of_le` ［42］ ｛Derivatives.Sharpness.Cases｝
                  - `New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` ［16］ ｛Derivatives.Sharpness.Cases｝
                    - `New.Data.partnerMinSum_le` ［7］ ｛Derivatives.Sharpness.NearPairs｝
                      - （小さい子 5、計 6 宣言）
                    - （小さい子 6、計 8 宣言）
                  - `New.Data.powerDegree_add_partnerDegree_le_of_isNearPair` ［5］ ｛Derivatives.Sharpness.Cases｝
                    - （小さい子 3、計 4 宣言）
                  - （小さい子 14、計 20 宣言）
                - `New.CMLattice.leastValLE_of_unit_coefficients` → `New.CMLattice.katz_divisibility_limit` ［21］ ｛Derivatives.Sharpness.LeastValuation、Derivatives.Sharpness.OneCurve｝
                  - `New.CMLattice.maxDerivNorm_add_le` ［5］ ｛Derivatives.Sharpness.OneCurve｝
                    - （小さい子 2、計 4 宣言）
                  - （小さい子 9、計 13 宣言）
                - `New.Data.leastValLE_twelve_of_lt` ［11］ ｛Derivatives.Sharpness.Cases｝
                  - （小さい子 5、計 10 宣言）
                - `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one` ［7］ ｛Derivatives.Sharpness.LeastValuation｝
                  - （小さい子 6、計 6 宣言）
                - `New.CMLattice.leastValLE_of_copySubst` ［5］ ｛Derivatives.Sharpness.LeastValuation｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 38、計 42 宣言）
              - `New.Data.exists_isTightFrame` → `New.Data.exists_short_isTightFrame_coprime` ［16］ ｛Derivatives.Vacuum.ShortVectors ×2｝
                - `New.Data.le_b_of_eq_dualResolutionFactor` ［8］ ｛Derivatives.Vacuum.ShortVectors｝
                  - （小さい子 4、計 7 宣言）
                - `New.Parameters.exists_hasUnitLinearForm` ［5］ ｛Derivatives.Vacuum.ShortVectors｝
                  - （小さい子 1、計 4 宣言）
              - `New.Data.exists_le_norm_coeff_indicatorDatum` ［9］ ｛Derivatives.Sharpness.BoundAttained｝
                - （小さい子 7、計 8 宣言）
              - （小さい子 12、計 13 宣言）
            - `New.Data.exists_isTestForm_inner_kernelForm_eq` ［30］ ｛OneLift.HeckeValues.TwistedValueHeights｝
              - `New.Data.isTestForm_trivialLiftClassSum_pointForm` ［7］ ｛OneLift.HeckeValues.TwistedValueHeights｝
                - （小さい子 3、計 6 宣言）
              - `New.Data.inner_pointForm_kernelForm` ［7］ ｛OneLift.HeckeValues.TwistedValueHeights｝
                - （小さい子 3、計 6 宣言）
              - （小さい子 13、計 15 宣言）
            - （小さい子 10、計 13 宣言）
          - `New.Data.heightLe_norm_trivialLift_sq` → `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` → `New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` → `New.LValueData.map_trivialLift` ［14］ ｛OneLift.HeckeValues.AlgebraicPartSize ×3、OneLift.HeckeValues.CharacterLift｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 11、計 12 宣言）
        - （小さい子 2、計 5 宣言）
      - `New.Data.isComparisonOperator_comparisonOp` ［233］ ｛OneLift.LiftVolumeHeight｝
        - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` ［86］ ｛OneLift.ComparisonOperator.GluingMaps、OneLift.ComparisonOperator.ProductsSpan｝
          - `New.Data.exists_choiceFn_approx` ［36］ ｛OneLift.ComparisonOperator.ProductsSpan｝
            - `New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le` → `New.Rows.exists_norm_modKernel_sub_fockInner_le` ［14］ ｛OneLift.ComparisonOperator.ProductsSpan、OneLift.ComparisonOperator.ThetaKernelEstimates｝
              - （小さい子 5、計 9 宣言）
            - （小さい子 15、計 21 宣言）
          - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛OneLift.ComparisonOperator.ThetaKernelEstimates｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 34、計 41 宣言）
        - `New.Rows.twistFactor_mul_inner_adjoint_glue` → `New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral` ［21］ ｛OneLift.ComparisonOperator.GluingMaps ×2｝
          - `New.Rows.conj_normalizedDescent_glue` → `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm` → `New.Rows.DividedSplitting.normalizedDescent_productForm` ［12］ ｛OneLift.ComparisonOperator.GluingMaps、OneLift.ComparisonOperator.GluedForms ×2｝
            - （小さい子 4、計 8 宣言）
          - （小さい子 4、計 6 宣言）
        - `New.Data.normSqAt_comparisonOp_le` ［16］ ｛OneLift.LiftVolumeHeight｝
          - `New.Rows.normSqAt_glue_le` ［6］ ｛OneLift.ComparisonOperator.GluingMaps｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 5、計 9 宣言）
        - `New.Data.isOrthogonalToFalseLifts_comparisonOp` → `New.Rows.isOrthogonalToFalseLifts_glue_periodLift` → `New.Rows.thetaKernelPairing_adjoint_glue_eq_zero` → `New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` ［15］ ｛OneLift.LiftVolumeHeight、OneLift.ComparisonOperator.GluingMaps ×3｝
          - （小さい子 4、計 10 宣言）
        - `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` → `New.Data.stdClassSum_thirdExchangeKernel_eq_productDatum` → `New.Rows.stdClassSum_rowStabilizer_eq` ［12］ ｛OneLift.ComparisonOperator.ThreeExchanges ×2、OneLift.ComparisonOperator.OneExchange｝
          - （小さい子 3、計 6 宣言）
        - `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` ［8］ ｛OneLift.ComparisonOperator.ThreeExchanges｝
          - （小さい子 6、計 7 宣言）
        - `New.Data.comparisonOp_mem_integralForms` → `New.Rows.glue_mem_integralForms` ［7］ ｛OneLift.LiftVolumeHeight、OneLift.ComparisonOperator.GluingMaps｝
          - （小さい子 2、計 5 宣言）
        - `New.Data.coe_adjoint_singleLift` ［5］ ｛Determinant.Norms.AdjointThetaLift｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 53、計 62 宣言）
      - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` → `New.Rows.descentsVanish_hyperbolicSum` ［112］ ｛OneLift.FalseLifts.PeriodsOfFalseLifts ×4｝
        - `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［90］ ｛OneLift.FalseLifts.BottomOfTower｝
          - `New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［33］ ｛OneLift.FalseLifts.BottomOfTower｝
            - `New.DescentPair.eq_smul_translatedBlockFn` → `New.DescentPair.exists_leftMul_eq_of_translatedBlockFn_ne_zero` ［9］ ｛OneLift.FalseLifts.BottomOfTower ×2｝
              - （小さい子 7、計 7 宣言）
            - （小さい子 16、計 23 宣言）
          - `New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［29］ ｛OneLift.FalseLifts.BottomOfTower｝
            - `New.DescentPair.exists_leftMul_eq_and_blockAction_eq` ［10］ ｛OneLift.FalseLifts.BottomOfTower｝
              - （小さい子 9、計 9 宣言）
            - `New.DescentPair.sum_blockAction_eq_zero` ［7］ ｛OneLift.FalseLifts.BottomOfTower｝
              - （小さい子 4、計 6 宣言）
            - （小さい子 8、計 11 宣言）
          - （小さい子 24、計 27 宣言）
        - `New.SiegelWeil.descentsVanish_add_planes` ［15］ ｛OneLift.FalseLifts.HyperbolicPlaneStep｝
          - `New.SiegelWeil.DescentsVanish.bddAbove_lift` → `New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le` ［7］ ｛OneLift.FalseLifts.HyperbolicPlaneStep ×2｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 3、計 7 宣言）
        - （小さい子 1、計 1 宣言）
      - `New.Data.exists_isIntegralAndSmall_leftSideSeries` ［28］ ｛OneLift.ComparisonOperator.FirstFactors｝
        - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛OneLift.ComparisonOperator.FirstFactors｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 16、計 20 宣言）
      - `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` → `New.Data.normSqAt_starProjection_range_goodLift_le` → `New.DescentPair.normSqAt_starProjection_le` ［15］ ｛OneLift.LiftVolumeHeight ×2、OneLift.TestedForms｝
        - （小さい子 4、計 6 宣言）
      - `New.Data.hasWeightNormSqLeIf_stackedDetProd` ［13］ ｛OneLift.ComparisonOperator.LineCoordinates｝
        - `New.HasWeightNormSqLeIf.prod` ［7］ ｛OneLift.ComparisonOperator.LineCoordinates｝
          - （小さい子 4、計 6 宣言）
        - `New.Data.hasWeightNormSqLeIf_stackedDet` ［5］ ｛OneLift.ComparisonOperator.LineCoordinates｝
          - （小さい子 2、計 4 宣言）
      - `New.Rows.DividedSplitting.exists_isGlued` ［11］ ｛OneLift.ComparisonOperator.GluedLattices｝
        - （小さい子 8、計 10 宣言）
      - `New.Rows.splittingV` ［6］ ｛OneLift.ComparisonOperator.GluingMaps｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 112、計 123 宣言）
    - `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel` → `New.Rows.exists_stdClassSum_eq_mul_integral_modKernel` → `New.Rows.exists_stdClassSum_eq_of_exchange` → `New.Rows.exists_mul_apply_eq_apply_matchedPoly` ［19］ ｛Determinant.Exchange.ExplicitMatching ×4｝
      - （小さい子 7、計 12 宣言）
    - `New.LValueData.inner_trivialLift_self_eq_L` ［16］ ｛OneLift.HeckeValues.CharacterLiftNorm｝
      - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛OneLift.HeckeValues.CharacterLiftNorm｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Rows.exists_ne_zero_isModKernelScale` ［12］ ｛UpperBound.Kernels.DefiniteKernelSize｝
      - `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` ［6］ ｛UpperBound.Kernels.DefiniteKernelSize｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.Data.CriticalPair.trivialLift_apply` → `New.Data.CriticalPair.smul_kernelForm_apply` → `New.DescentPair.blockDatum_eq_sum_modDatum` ［9］ ｛OneLift.HeckeValues.AlgebraicPartIntegrality ×2、UpperBound.Objects.AuxiliaryPair｝
      - （小さい子 4、計 6 宣言）
    - `New.Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one` ［6］ ｛OneLift.ComparisonOperator.ThreeExchanges｝
      - （小さい子 2、計 5 宣言）
    - `New.DescentPair.chosenGLRep` ［5］ ｛UpperBound.Objects.AuxiliaryPair｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 146、計 171 宣言）
  - `New.Data.exists_span_isAuxiliaryForm_eq_top` → `New.Data.exists_span_short_lifts_eq_top` ［452］ ｛Determinant.Twist.LongForms、Determinant.AuxiliaryForms.SpanningForms｝
    - `New.Data.exists_lowerChain_integral_and_weylNormSq_le` ［428］ ｛Determinant.AuxiliaryForms.SpanningForms｝
      - `New.Data.exists_dualPairing_eq_mul_lastPathPeriod` → `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod` ［297］ ｛Determinant.AuxiliaryForms.SpanningForms ×2｝
        - `New.Data.exists_transfersPeriods_first_last` ［144］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
          - `New.Data.exists_transfersPeriods_of_turn` ［120］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
            - `New.Data.exists_transfersPeriods_diagonal` ［30］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
              - （小さい子 23、計 29 宣言）
            - `New.Data.Corner.IsTurn.exists_isPathDatum` ［29］ ｛Determinant.AuxiliaryForms.Turns｝
              - `New.Data.Corner.IsTurn.turned_tupleAction` ［8］ ｛Determinant.AuxiliaryForms.Turns｝
                - （小さい子 7、計 7 宣言）
              - （小さい子 13、計 20 宣言）
            - `New.Data.exists_transfersPeriods_off_diagonal` ［9］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 6、計 8 宣言）
            - `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower` ［6］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 4、計 5 宣言）
            - `New.Data.Corner.IsTurn.sum_eq_of_squareLaw` ［5］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 4、計 4 宣言）
            - （小さい子 40、計 40 宣言）
          - `New.TwoGridPath.turn_induction` ［7］ ｛Determinant.AuxiliaryForms.GridPaths｝
            - （小さい子 3、計 6 宣言）
          - （小さい子 12、計 16 宣言）
        - `New.Data.exists_isPathDatum_first` ［119］ ｛Determinant.AuxiliaryForms.FirstPath｝
          - `New.Data.exists_isFlatRestriction_range_eq_top` ［71］ ｛Determinant.AuxiliaryForms.FirstPath｝
            - `New.Data.exists_forall_diagonalPeriodForm_ne_zero` → `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms` ［63］ ｛Determinant.AuxiliaryForms.FirstPath、Determinant.AuxiliaryForms.DeepLevelVanishing｝
              - `New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［40］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing ×2｝
                - `New.Exchange.norm_le_half_of_le_firstMinimum` ［30］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing｝
                  - `New.Exchange.norm_realConv_translatedCoeff_le` ［24］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing｝
                    - `New.Exchange.norm_poincare_period_sub_le` ［19］ ｛Determinant.AuxiliaryForms.DeepLevelPoincarePeriod｝
                      - （小さい子 13、計 18 宣言）
                    - （小さい子 4、計 4 宣言）
                  - （小さい子 5、計 5 宣言）
                - （小さい子 5、計 8 宣言）
              - `New.DiscreteSeries.IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` ［11］ ｛Appendix.DiscreteSeries.PositionGroup｝
                - （小さい子 10、計 10 宣言）
              - （小さい子 10、計 10 宣言）
            - （小さい子 2、計 7 宣言）
          - `New.Data.exists_isPathDatum_integral_eq` → `New.Data.exists_isPathDatum_diagonalPeriodForm_eq` ［38］ ｛Determinant.AuxiliaryForms.FirstPath、Determinant.AuxiliaryForms.GridFirstColumns｝
            - `New.Data.exists_diagonalPeriodForm_transposedChain_eq` ［12］ ｛Determinant.AuxiliaryForms.GridFirstColumns｝
              - `New.Data.pairing_transposedChain_eq_sum` ［6］ ｛Determinant.AuxiliaryForms.GridFirstColumns｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 3、計 5 宣言）
            - `New.Data.isPathDatum_firstPathDatum` ［11］ ｛Determinant.AuxiliaryForms.GridFirstColumns｝
              - （小さい子 5、計 10 宣言）
            - （小さい子 12、計 12 宣言）
          - （小さい子 8、計 9 宣言）
        - （小さい子 27、計 31 宣言）
      - `New.Data.exists_lastPathPeriod_mem_smul_norm_le` ［13］ ｛Determinant.AuxiliaryForms.LastPath｝
        - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛Determinant.AuxiliaryForms.LastPath｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 5、計 7 宣言）
      - `New.Data.gridParam_interlace` ［9］ ｛UpperBound.Objects.Parameters｝
        - （小さい子 8、計 8 宣言）
      - `New.Data.exists_mul_lastPathPeriod_mem_embValRing` → `New.Data.exists_norm_mul_lastPathPairing_le_one` ［8］ ｛Determinant.AuxiliaryForms.SpanningForms ×2｝
        - （小さい子 2、計 4 宣言）
      - `New.Exchange.exists_isBranchingPairing` ［7］ ｛Determinant.AuxiliaryForms.LastPath｝
        - （小さい子 5、計 6 宣言）
      - `New.GridPath` ［7］ ｛Determinant.AuxiliaryForms.GridPaths｝
        - （小さい子 5、計 6 宣言）
      - `New.Data.norm_lastPathPeriod_le` ［6］ ｛Determinant.AuxiliaryForms.SpanningForms｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 78、計 80 宣言）
    - （小さい子 18、計 22 宣言）
  - `New.Exchange.exchange_identity` → `New.Exchange.exchange_theorem` ［214］ ｛Determinant.Exchange.TheoremForPartners ×2｝
    - `New.Exchange.exchange_of_matches` ［62］ ｛Determinant.Exchange.TheoremForPartners｝
      - `New.Exchange.exists_rowColExchangeIdentity_of_even_rank` ［52］ ｛Determinant.Exchange.TheoremForPartners｝
        - `New.Exchange.exists_rowColExchangeIdentity_sum` ［37］ ｛Determinant.Exchange.RealVectors｝
          - `New.Exchange.IsWittBump.isPeriodIdentity` ［10］ ｛Determinant.Exchange.RealVectors｝
            - （小さい子 7、計 9 宣言）
          - （小さい子 19、計 26 宣言）
        - `New.Exchange.exists_rowColExchangeIdentity_removing_planes` → `New.Exchange.exists_rowColExchangeIdentity_removing_plane` → `New.Exchange.RowColExchangeIdentity.of_planeConstantTerm_eq` ［11］ ｛Determinant.Exchange.RemovingPlanes ×3｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 3、計 3 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity` ［50］ ｛Determinant.Exchange.LargeTriple｝
      - `New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity` ［40］ ｛Determinant.Exchange.LargeTriple｝
        - `New.Exchange.centreCoeff_eq_zero_of_not_representedBy` → `New.Exchange.exists_isometry_fock_functional_eq_zero` ［14］ ｛Determinant.Exchange.NegativeIndices ×2｝
          - `New.Exchange.eq_zero_of_stabilizer_fixes_polyVector` ［5］ ｛Determinant.Exchange.NegativeIndices｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 4、計 4 宣言）
        - `New.Exchange.exists_integral_thetaTerm_eq_of_periods` ［13］ ｛Determinant.Exchange.LargeTriple｝
          - （小さい子 12、計 12 宣言）
        - `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero` ［5］ ｛Determinant.Exchange.LargeTriple｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 7、計 7 宣言）
      - `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched` ［8］ ｛Determinant.Exchange.StableSpacesStandardData｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Exchange.exists_equalRankThetaRatio_eq_const` ［40］ ｛Determinant.Exchange.TheoremForPartners｝
      - `New.Exchange.exists_thetaLarge_cone_eq_mul` ［21］ ｛Determinant.Exchange.ConeImage｝
        - `New.Exchange.exists_coneIntegrand_eq_smul` ［16］ ｛Determinant.Exchange.ConeImage｝
          - `New.Exchange.exists_hasPosMellinTransform_mulVec_eq_smul` ［10］ ｛Determinant.Exchange.ConeImage｝
            - `New.Exchange.hasPosMellinTransform_comp_conePoint` ［5］ ｛Determinant.Exchange.ConeImage｝
              - （小さい子 3、計 4 宣言）
            - （小さい子 4、計 4 宣言）
          - （小さい子 5、計 5 宣言）
        - （小さい子 4、計 4 宣言）
      - `New.Exchange.exists_equalRankThetaRatio_const_ne_zero` ［14］ ｛Determinant.Exchange.TheoremForPartners｝
        - `New.Exchange.exists_equalRankThetaRatio_ne_zero` ［9］ ｛Determinant.Exchange.TheoremForPartners｝
          - （小さい子 3、計 8 宣言）
        - （小さい子 1、計 4 宣言）
      - （小さい子 3、計 4 宣言）
    - `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul` ［17］ ｛Determinant.Exchange.EquivariantDifference｝
      - `New.Exchange.exists_linear_thetaLarge` ［7］ ｛Determinant.Exchange.EquivariantDifference｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 8、計 9 宣言）
    - `New.AreMatched.mem_sameSectionPairs` ［7］ ｛Determinant.Exchange.MatchingPartners｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 28、計 36 宣言）
  - `New.Data.heightLe_chainDeterminant_one_div` ［72］ ｛Determinant.Twist.LongForms｝
    - `New.Data.exists_chainDeterminant_one_div_eq` → `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` → `New.Data.exists_div_chainDeterminant_one_eq` → `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［66］ ｛Determinant.Twist.LongForms、Determinant.Chain.NormOfChain ×3｝
      - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［24］ ｛Determinant.Chain.NormOfChain ×2｝
        - `New.Data.exists_inner_weightedChain_eq` → `New.Exchange.IsTriangle.exists_inner_weightedChain_eq` ［13］ ｛Determinant.Chain.NormOfChain、Determinant.Chain.TriangleNorms｝
          - （小さい子 7、計 11 宣言）
        - `New.Data.exists_stdLevelIndex_lastLevel_eq` ［7］ ｛Determinant.Chain.ChainNorms｝
          - （小さい子 4、計 6 宣言）
      - `New.Data.exists_normDet_goodLift_sq_eq` ［11］ ｛Determinant.Chain.NormOfChain｝
        - `New.Data.exists_adjoint_singleLift_comp_eq` ［5］ ｛Determinant.Norms.AdjointThetaLift｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 2、計 5 宣言）
      - `New.Data.exists_hecke_eq_rallisOperator` → `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` → `New.Data.exists_rallisTerm_eq_inner` → `New.Data.exists_heckeAlgebra_inner_eq_inner_translate` ［8］ ｛Spanning.Multiplicities.EqualMultiplicities ×4｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 12、計 15 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Data.exists_isTriangle` ［60］ ｛Determinant.Chain.ChainNorms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［25］ ｛Determinant.Chain.ChainNorms｝
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［9］ ｛Determinant.Chain.ChainNorms｝
        - （小さい子 4、計 8 宣言）
      - （小さい子 10、計 15 宣言）
    - （小さい子 24、計 34 宣言）
  - `New.Exchange.one_square_identity_of_isEdgeFamily` → `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` ［39］ ｛Determinant.Exchange.OneSquare ×2｝
    - `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul` ［22］ ｛Determinant.Exchange.OneSquare｝
      - `New.Exchange.exists_integral_upIntegrand_eq_mul_integral_lift` ［7］ ｛Determinant.Exchange.OneSquare｝
        - （小さい子 4、計 6 宣言）
      - `New.Exchange.integral_integral_sum_downIntegrand` ［5］ ｛Determinant.Exchange.OneSquare｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 9、計 9 宣言）
    - （小さい子 11、計 13 宣言）
  - `New.TwistedLattice.covolume_add_index_nonneg` ［18］ ｛Reduction.Lattices.TwistedLattice｝
    - `New.TwistedLattice.heightLe_pow_mul_det_gram` → `New.TwistedLattice.norm_pow_mul_det_gram_le` ［6］ ｛Reduction.Lattices.TwistedLattice ×2｝
      - （小さい子 2、計 4 宣言）
    - `New.HeightLe.neg_le_of_norm_map_le` ［5］ ｛Reduction.Lattices.Heights｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 3、計 6 宣言）
  - `New.Data.exists_hasSum_inner_triangleFirstLift` ［15］ ｛Determinant.Chain.TriangleLifts｝
    - （小さい子 8、計 14 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［11］ ｛UpperBound.Objects.Rows ×2｝
    - （小さい子 6、計 9 宣言）
  - `New.DescentPair.isSharp_blockDatum` ［9］ ｛Determinant.Norms.AdjointThetaLift｝
    - （小さい子 4、計 8 宣言）
  - `New.Data.CriticalPair.isTameFor_inv_mul_pow` → `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` ［6］ ｛Determinant.Chain.Moduli ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 207、計 229 宣言）

### New.Data.exists_err_gaugeLe_compositeLift：`New.Data.exists_err_gaugeLe_compositeLift`（924）

- `New.Data.exists_err_gaugeLe_compositeLift` ［924］ ｛UpperBound.Divisibility.LocalDivisibility｝
  - `New.Data.exists_colengthDvd_gaugeLe_compositeLift` ［917］ ｛UpperBound.Divisibility.LocalDivisibility｝
    - `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［554］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.MarkOperator｝
      - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［515］ ｛UpperBound.Divisibility.HeckeEdges｝
        - `New.FrobeniusCycle.elementary_divisors` ［445］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
          - `New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction` ［404］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
            - `New.FrobeniusCycle.exists_isEdgeCondition` ［304］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.exists_average_mem_defectConditions_and_dvd_sub` ［132］ ｛UpperBound.ElementaryDivisors.AveragingMap｝
                - `New.Average.exists_isAverage` ［50］ ｛UpperBound.ElementaryDivisors.InvariantAverage｝
                  - （小さい子 34、計 49 宣言）
                - `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies` → `New.FrobeniusCycle.abs_weight_div_sub_defect_le` ［24］ ｛UpperBound.ElementaryDivisors.AveragingMap ×2｝
                  - `New.FrobeniusCycle.abs_defect_sub_copyWeight_le` ［16］ ｛UpperBound.ElementaryDivisors.FrobeniusFactors｝
                    - `New.FrobeniusCycle.substitutionOperator_conj_mem_gaussFiltration` ［9］ ｛UpperBound.ElementaryDivisors.FrobeniusFactors｝
                      - （小さい子 6、計 8 宣言）
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 3、計 6 宣言）
                - `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub` ［11］ ｛UpperBound.ElementaryDivisors.AveragingMap｝
                  - （小さい子 7、計 10 宣言）
                - `New.FrobeniusCycle.substitutionOperator_map_eq_conj` → `New.FrobeniusCycle.substitutionLetterMatrix_map` ［6］ ｛UpperBound.ElementaryDivisors.FrobeniusFactors ×2｝
                  - （小さい子 3、計 4 宣言）
                - `New.FrobeniusCycle.substitutionOperator_mem` ［5］ ｛UpperBound.ElementaryDivisors.FrobeniusFactors｝
                  - （小さい子 3、計 4 宣言）
                - （小さい子 28、計 35 宣言）
              - `New.FrobeniusCycle.defect_nonpos_of_extreme_term` ［79］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le` ［66］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                  - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem` ［17］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                    - `New.FrobeniusCycle.RootAt.shiftCoeff_aeval_swapTransvection_X` ［5］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                      - （小さい子 3、計 4 宣言）
                    - （小さい子 8、計 11 宣言）
                  - （小さい子 44、計 48 宣言）
                - （小さい子 12、計 12 宣言）
              - `New.FrobeniusCycle.index_mul_finrank_defectConditions_le` ［56］ ｛UpperBound.ElementaryDivisors.DefectCount｝
                - `New.FrobeniusCycle.exists_finrank_defectConditions_le_volume` → `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le` ［26］ ｛UpperBound.ElementaryDivisors.DefectCount ×2｝
                  - `New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab` → `New.FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking` ［9］ ｛UpperBound.ElementaryDivisors.DefectCount ×2｝
                    - （小さい子 3、計 5 宣言）
                  - `New.FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos` ［6］ ｛UpperBound.ElementaryDivisors.DefectCount｝
                    - （小さい子 3、計 5 宣言）
                  - （小さい子 6、計 7 宣言）
                - `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab` → `New.prod_mul_volume_real_inter_degreeSlab` → `New.volume_real_inter_degreeSlab_eq_signed_sum` ［17］ ｛UpperBound.ElementaryDivisors.DefectCount、UpperBound.ElementaryDivisors.PieriCone ×2｝
                  - （小さい子 6、計 9 宣言）
                - （小さい子 10、計 12 宣言）
              - `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` → `New.FrobeniusCycle.pow_add_dvd_of_le_defect` ［9］ ｛UpperBound.ElementaryDivisors.Edges ×2｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 25、計 27 宣言）
            - `New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd` ［40］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.sum_finrank_deepForms_le` ［33］ ｛UpperBound.ElementaryDivisors.Depth｝
                - `New.FrobeniusCycle.exists_le_weight_of_mem_deepForms` ［28］ ｛UpperBound.ElementaryDivisors.Depth｝
                  - `New.FrobeniusCycle.exists_eval_entryFormValue_eq_dotProduct` → `New.FrobeniusCycle.mem_lowPowerForms` ［8］ ｛UpperBound.ElementaryDivisors.Depth ×2｝
                    - （小さい子 3、計 5 宣言）
                  - （小さい子 14、計 19 宣言）
                - （小さい子 4、計 4 宣言）
              - （小さい子 3、計 6 宣言）
            - `New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span` ［17］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one` ［7］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
                - （小さい子 3、計 6 宣言）
              - （小さい子 6、計 9 宣言）
            - （小さい子 36、計 42 宣言）
          - `New.Average.exists_isAdjointWeight` ［5］ ｛UpperBound.ElementaryDivisors.InvariantAverage｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 31、計 35 宣言）
        - `New.Columns.HeckeEdges.heckeSplit_apply_rep` ［5］ ｛UpperBound.Divisibility.HeckeEdges｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 60、計 64 宣言）
      - `New.Data.IsMarked.exists_frobeniusCycle` ［5］ ｛UpperBound.Divisibility.MarkOperator｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 24、計 29 宣言）
    - `New.Data.gaugeLe_compositeLift_at_N` ［76］ ｛UpperBound.Divisibility.ValuationAtLevel｝
      - `New.Data.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain` ［51］ ｛UpperBound.Divisibility.ValuationAtLevel｝
        - `New.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［25］ ｛UpperBound.Objects.LiftLawsModuloN｝
          - （小さい子 15、計 24 宣言）
        - `New.Data.liftInPairs_gluedDoubleLiftDatum` → `New.IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` ［8］ ｛UpperBound.Divisibility.ValuationAtLevel、UpperBound.Objects.Columns｝
          - （小さい子 5、計 6 宣言）
        - （小さい子 14、計 17 宣言）
      - `New.Data.schrodingerOpAtN_directDatum_mem_raises` ［5］ ｛UpperBound.Divisibility.ValuationAtLevel｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 14、計 19 宣言）
    - `New.Parameters.norm_jet_minorProd_le_of_charges` ［60］ ｛Derivatives.Divisibility.Count｝
      - `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` ［50］ ｛Derivatives.Divisibility.Count｝
        - `New.exists_newDirection_dvd` ［29］ ｛Derivatives.Divisibility.NullFrames｝
          - （小さい子 22、計 28 宣言）
        - （小さい子 12、計 20 宣言）
      - `New.mul_sum_deductionTerm_le` ［7］ ｛Derivatives.Divisibility.Count｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 2、計 2 宣言）
    - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［50］ ｛UpperBound.Divisibility.LocalDivisibility ×2｝
      - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` → `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator` ［37］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes ×2｝
        - `New.Data.IsWeakChainDatum.exists_hecke_transfer` ［14］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
          - `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul` → `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul` ［8］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes ×2｝
            - （小さい子 3、計 6 宣言）
          - （小さい子 5、計 5 宣言）
        - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` ［13］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
          - （小さい子 10、計 12 宣言）
        - （小さい子 5、計 8 宣言）
      - （小さい子 7、計 9 宣言）
    - `New.Data.le_divisibilityBound` ［19］ ｛UpperBound.Divisibility.JetExponent｝
      - （小さい子 13、計 18 宣言）
    - `New.Data.exists_colengthDvd_upIntegralForms_pow` → `New.Data.colengthDvd_comap_upOperator_pow` ［19］ ｛UpperBound.Divisibility.ColengthAtLevel ×2｝
      - `New.Data.upOperator_mem_integralFormsAt` → `New.Data.upOperator_mem_sourceForm` ［9］ ｛UpperBound.Divisibility.ColengthAtLevel、UpperBound.Divisibility.SetupAtLevel｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` → `New.Data.mem_raises_neg_divisibilityBound` → `New.Parameters.mem_raises_predictedDivisibility` ［9］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.ValuationAtNonSplitPrimes、UpperBound.Kernels.ThetaLiftGauge｝
      - （小さい子 2、計 5 宣言）
    - `New.IsSplitLevel.lastRowDatum_conj_diagNInv` ［7］ ｛UpperBound.Objects.LiftLawsModuloN｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 111、計 122 宣言）
  - （小さい子 5、計 6 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（418）

- `New.Data.seesaw_identity` ［418］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.exists_isAdmissibleCombination_seesawDatum` ［194］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.exists_isAdmissibleCombination_gluedVacuum` → `New.Data.exists_isAdmissibleCombination_evaluatedDatum` ［185］ ｛UpperBound.Seesaw.GoodDatum ×2｝
      - `New.Data.isAdmissibleEval_doubleLiftEvalY` ［164］ ｛UpperBound.Seesaw.GoodDatum｝
        - `New.Seesaw.isAdmissibleEval_finEval` ［129］ ｛UpperBound.Seesaw.AdmissibleEvaluation｝
          - `New.Seesaw.DoubleLiftData.exists_zeroTermFin_splitting_vacElem_eq_sum` ［21］ ｛UpperBound.Seesaw.AdmissibleEvaluation｝
            - （小さい子 6、計 20 宣言）
          - `New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep` ［14］ ｛UpperBound.Seesaw.NeighbourVacuum｝
            - `New.Seesaw.exists_sum_finHeisenbergOp_neighbourTranslation_eq` ［5］ ｛UpperBound.Seesaw.NeighbourVacuum｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 6、計 8 宣言）
          - `New.Seesaw.DoubleLiftData.conjTranspose_iFin_mulVec_mem` → `New.Seesaw.DoubleLiftData.conjTranspose_latticeLift_mulVec_mem` → `New.Seesaw.DoubleLiftData.evalAt_neighbourLift_eq_zero` ［8］ ｛UpperBound.Seesaw.AdmissibleEvaluation ×3｝
            - （小さい子 1、計 4 宣言）
          - `New.Seesaw.DoubleLiftData.isIntMatrix_latticeLift` → `New.Seesaw.isNeighbourVector_col_neighbourMatrix` ［7］ ｛UpperBound.Seesaw.AdmissibleEvaluation、UpperBound.Seesaw.NeighbourLattice｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 63、計 78 宣言）
        - `New.Data.isScalingAtM_of_eq_one_or_eq` ［5］ ｛UpperBound.Seesaw.GoodDatum｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 27、計 29 宣言）
      - `New.Data.isAdmissibleCombination_arrowProduct_translatedPointDatumY` → `New.Data.isAdmissibleCombination_translatedPointDatumY` ［10］ ｛UpperBound.Seesaw.GoodDatum ×2｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Data.isAdmissibleCombination_cutSum` → `New.Data.isAdmissibleCombination_cutSumAt` ［7］ ｛UpperBound.Seesaw.Cut ×2｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.exists_lowerChainUpTo_poincareAt_eq` ［127］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.exists_integral_mul_lowerChainUpTo_eq_cutSum` ［96］ ｛UpperBound.Seesaw.SeesawIdentity｝
      - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［64］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - `New.Data.map_stringMapFin_latticePlus_gradingY` → `New.Grading.SpansLattice.map_stringMapFin_latticePlus` ［13］ ｛UpperBound.Seesaw.UnfoldingStages、UpperBound.Seesaw.StandardLines｝
          - （小さい子 5、計 8 宣言）
        - `New.Grading.smul_map_stringMapFin_latticePlus_le` ［11］ ｛UpperBound.Seesaw.Frequency｝
          - （小さい子 6、計 10 宣言）
        - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` → `New.Data.doubleLiftChain_eq_zero_of_ramified` ［9］ ｛UpperBound.Seesaw.UnfoldingStages、UpperBound.Objects.CharactersAtLevel｝
          - （小さい子 1、計 4 宣言）
        - `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt` ［6］ ｛UpperBound.Seesaw.Sandwich｝
          - （小さい子 2、計 5 宣言）
        - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 14、計 19 宣言）
      - `New.Data.integral_mul_liftY_poincareAt` → `New.Data.integral_mul_poincareAt` ［9］ ｛UpperBound.Seesaw.SeesawIdentity、UpperBound.Objects.PoincareMap｝
        - （小さい子 4、計 4 宣言）
      - `New.Grading.exists_integral_eq_sum_over_cut` ［7］ ｛UpperBound.Seesaw.IntegralAsCosetSum｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 14、計 15 宣言）
    - `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` ［17］ ｛UpperBound.Seesaw.UnfoldingStages｝
      - `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq` ［11］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - `New.Seesaw.DoubleLiftData.zeroTerm_stackedStringMap_planes` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 5、計 5 宣言）
      - （小さい子 3、計 5 宣言）
    - （小さい子 11、計 13 宣言）
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［11］ ｛UpperBound.Seesaw.SeesawIdentity、UpperBound.Seesaw.Cut ×3｝
    - （小さい子 3、計 5 宣言）
  - `New.Seesaw.GradeZeroPart.splitting` ［6］ ｛UpperBound.Seesaw.EdgePairEvaluation｝
    - （小さい子 4、計 5 宣言）
  - `New.Data.exists_isStageCut` ［6］ ｛UpperBound.Seesaw.Cut｝
    - （小さい子 2、計 5 宣言）
  - `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` ［6］ ｛UpperBound.Seesaw.EdgePairEvaluation｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 66、計 67 宣言）

### B：`New.Data.enough_forms`（403）

- `New.Data.enough_forms` → `New.Data.exists_le_finrank_iSup_range_normalizedPoincare` ［403］ ｛Reduction.ShortAndEnough ×2｝
  - `New.Data.isSpread_goodPoincare` ［392］ ｛Spanning.SecondMoment.SpanningTheorem｝
    - `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` → `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` → `New.Filling.sum_secondMoment_le` ［385］ ｛Spanning.SecondMoment.SpanningTheorem ×2、Spanning.Unfolding.Moments、Spanning.Unfolding.MomentBounds｝
      - `New.Filling.secondMoment_fixer_isOpenElement_le` → `New.Filling.linkSecondMoment_isOpenElement_le` ［344］ ｛Spanning.Unfolding.MomentBounds、Spanning.MainTerm.EnergyEstimate｝
        - `New.Filling.sum_norm_sum_cosetAmplitude_sq_le` ［303］ ｛Spanning.MainTerm.EnergyEstimate｝
          - `New.Filling.sieve` ［95］ ｛Spanning.MainTerm.GlobalSieve｝
            - `New.Filling.densitySum_le` → `New.Filling.densitySum_succ_le_mul_densitySum_add` → `New.Filling.densitySum_succ_le` ［27］ ｛Spanning.MainTerm.GlobalSieve ×3｝
              - `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` ［17］ ｛Spanning.MainTerm.GlobalSieve｝
                - `New.Filling.integral_stdAddChar_mul_extendToAdeles` ［6］ ｛Spanning.MainTerm.GlobalSieve｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 10、計 10 宣言）
              - （小さい子 3、計 4 宣言）
            - `New.Filling.boundsDecay_prod` → `New.Filling.sum_frequencies_le` ［21］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - `New.sum_height_inv_cube_le` → `New.sum_weight_filter_denominator_eq_le` → `New.sum_coset_weight_le` ［14］ ｛Spanning.MainTerm.Frequencies ×3｝
                - （小さい子 5、計 8 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.Filling.sq_sum_globalWeight_le` → `New.Filling.sum_globalWeight_le` ［13］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - （小さい子 7、計 9 宣言）
            - （小さい子 30、計 33 宣言）
          - `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem` ［68］ ｛Spanning.MainTerm.FiniteSieveSystem｝
            - `New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le` ［36］ ｛Spanning.MainTerm.FiniteSieveSystem｝
              - `New.Filling.IsFillingData.exists_intermediateGroup_places` ［31］ ｛Spanning.Frames.FixedLines｝
                - `New.Filling.IsFillingData.exists_intermediateGroup_one_place` ［11］ ｛Spanning.Frames.FixedLines｝
                  - （小さい子 6、計 10 宣言）
                - `New.Filling.IsFillingData.massIntegral_pi_mul_le` → `New.Filling.IsFillingData.exists_massIntegral_pi_eq` ［9］ ｛Spanning.Frames.FixedLines ×2｝
                  - （小さい子 4、計 7 宣言）
                - （小さい子 9、計 10 宣言）
              - （小さい子 2、計 4 宣言）
            - `New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity` ［14］ ｛Spanning.Frames.TopFloor｝
              - `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric` → `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral` ［7］ ｛Spanning.Frames.TopFloor、Spanning.Frames.TopCorrelation｝
                - （小さい子 3、計 5 宣言）
              - `New.Floors.HyperbolicBasis.integral_floorQuadricMeasure_top` → `New.Floors.HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart` ［6］ ｛Spanning.Frames.FiberMeasures ×2｝
                - （小さい子 4、計 4 宣言）
            - `New.Filling.IsFillingData.norm_floorForm_div_massRatio_le` → `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le` ［7］ ｛Spanning.MainTerm.FiniteSieveSystem、Spanning.Frames.FiniteShells｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 6、計 10 宣言）
          - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` ［59］ ｛Spanning.MainTerm.EnergyEstimate｝
            - `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` ［54］ ｛Spanning.MainTerm.SiegelTopBound｝
              - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` ［28］ ｛Spanning.MainTerm.SiegelTopBound｝
                - `New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq` → `New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude` ［22］ ｛Spanning.MainTerm.SiegelTopBound、Spanning.MainTerm.GlobalToLocal｝
                  - `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply` ［6］ ｛Spanning.MainTerm.KloostermanSum｝
                    - （小さい子 3、計 5 宣言）
                  - `New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul` ［6］ ｛Spanning.MainTerm.GlobalToLocal｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 7、計 7 宣言）
                - （小さい子 2、計 5 宣言）
              - `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere` ［16］ ｛Spanning.MainTerm.SiegelTopBound｝
                - `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure` → `New.Filling.normDensity_indicator_eq_mul` ［10］ ｛Spanning.MainTerm.SiegelTopBound ×2｝
                  - （小さい子 4、計 7 宣言）
                - （小さい子 5、計 5 宣言）
              - （小さい子 7、計 9 宣言）
            - （小さい子 2、計 4 宣言）
          - `New.Floors.IntegralPlace.IsLargeLatticeData.exists_step_function_eqOn_fiberPairing` ［11］ ｛Spanning.Frames.TopFloor｝
            - （小さい子 4、計 10 宣言）
          - `New.Filling.sieve_constant_le` ［6］ ｛Spanning.MainTerm.EnergyEstimate｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 57、計 63 宣言）
        - `New.Filling.exists_amplitudeSum_eq_sum_cosetAmplitude` ［12］ ｛Spanning.MainTerm.GlobalToLocal｝
          - （小さい子 7、計 11 宣言）
        - （小さい子 21、計 25 宣言）
      - `New.Filling.sum_not_isOpenElement_le` → `New.Filling.sum_leadingMinor_eq_zero_le` → `New.card_mul_sum_det_eq_zero_le` ［12］ ｛Spanning.Unfolding.MomentBounds ×2、Spanning.SecondMoment.PositiveType｝
        - （小さい子 3、計 6 宣言）
      - `New.Filling.secondMoment_fixer_univ_le` ［8］ ｛Spanning.Unfolding.MomentBounds｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 13、計 13 宣言）
    - （小さい子 4、計 6 宣言）
  - （小さい子 4、計 8 宣言）

### New.Filling.enorm_amplitudeSum_mul_le：`New.Filling.enorm_amplitudeSum_mul_le`（339）

- `New.Filling.enorm_amplitudeSum_mul_le` → `New.Filling.enorm_amplitudeSum_le_tsum_termSize` → `New.Filling.enorm_amplitudeSum_le_orbitBound` ［339］ ｛Spanning.RemainingTerms.Sum、Spanning.RemainingTerms.Size ×2｝
  - `New.Filling.enorm_amplitudeSum_le_orbitBound_top` ［189］ ｛Spanning.RemainingTerms.Size｝
    - `New.Filling.enorm_integral_besselKernel_le` → `New.BesselSystem.enorm_integral_pairKernel_cut_le` → `New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le` ［171］ ｛Spanning.RemainingTerms.Size、Spanning.Bessel.OpenCellPairing ×2｝
      - `New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le` ［160］ ｛Spanning.Bessel.OpenCellPairing｝
        - `New.BesselSystem.exists_isOpenCellBound` ［148］ ｛Spanning.Bessel.OpenCellBound｝
          - `New.BesselSystem.exists_isKernelBound_gramSection` ［105］ ｛Spanning.Bessel.OpenCellBound｝
            - `New.BesselSystem.isL2Contraction_gramSection` ［80］ ｛Spanning.Bessel.OpenCellBound｝
              - `New.RealPlace.lintegral_gramSection_integral_le` ［74］ ｛Spanning.Bessel.SobolevBound｝
                - `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords` ［65］ ｛Spanning.Bessel.SobolevBound｝
                  - `New.RealPlace.lintegral_lintegral_gramSection_le` → `New.RealPlace.lintegral_gramSection_le` ［37］ ｛Spanning.Bessel.SobolevBound、Spanning.Bessel.MeanValue｝
                    - `New.RealPlace.leGramFibre_gramSectionMeasure` ［28］ ｛Spanning.Bessel.MeanValue｝
                      - `New.RealPlace.lintegral_eq_dualFrameOfGram_mul` → `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram` ［6］ ｛Spanning.Bessel.MeanValue ×2｝
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 18、計 21 宣言）
                    - （小さい子 4、計 4 宣言）
                  - `New.RealPlace.HasDerivWords.exists_hasDerivAt_gramSection_mul` → `New.RealPlace.exists_hasDerivAt_gramSection_mul_norm_le` → `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` → `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le` → `New.RealPlace.norm_sectionMatrix_le_pow` ［13］ ｛Spanning.Bessel.SobolevBound ×2、Spanning.Bessel.GramSection ×3｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 11、計 14 宣言）
                - （小さい子 8、計 8 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.norm_inv_mul_le_of_besselLength_le` ［5］ ｛Spanning.Bessel.OpenCellBound｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 17、計 19 宣言）
          - `New.exists_mul_eq_mul_gramSection_mul` → `New.RealPlace.exists_eq_mul_gramSection_mul` ［6］ ｛Spanning.Bessel.OpenCellBound、Spanning.Bessel.GramSection｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 31、計 36 宣言）
        - （小さい子 11、計 11 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.Filling.prod_pairingBoundSq_le` ［7］ ｛Spanning.RemainingTerms.OrbitSize｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 6、計 10 宣言）
  - `New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le` ［138］ ｛Spanning.RemainingTerms.Size｝
    - `New.Filling.tsum_amplitudeMajorant_orbit_le` → `New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le` → `New.Filling.tsum_schurIntegral_le` ［118］ ｛Spanning.RemainingTerms.SchurOrbit ×3｝
      - `New.Filling.exists_tsum_schurWeight_le` ［57］ ｛Spanning.RemainingTerms.SchurOrbit｝
        - `New.Filling.HasCellRank.exists_majorant_lintegral_le_kernelBound` → `New.RealPlace.exists_majorant_volumeRatio_inv_pow` ［45］ ｛Spanning.RemainingTerms.SchurOrbit、Spanning.RemainingTerms.OneRealPlace｝
          - `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` → `New.RealPlace.IsNegativeBasis.volumeRatio_eq` ［12］ ｛Spanning.RemainingTerms.OneRealPlace ×2｝
            - （小さい子 6、計 7 宣言）
          - （小さい子 25、計 30 宣言）
        - （小さい子 8、計 11 宣言）
      - `New.Filling.lintegral_boxCutoff_le_of_average` ［7］ ｛Spanning.RemainingTerms.SchurTest｝
        - （小さい子 5、計 6 宣言）
      - `New.Filling.exists_isAddFundamentalDomain_columnLattice` ［6］ ｛Spanning.RemainingTerms.ColumnLattice｝
        - （小さい子 4、計 5 宣言）
      - `New.Filling.tsum_orbit_le_of_isLatticeTranslate` ［5］ ｛Spanning.RemainingTerms.SchurOrbit｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 30、計 36 宣言）
    - （小さい子 14、計 19 宣言）
  - （小さい子 7、計 7 宣言）

### ベッセルの系：`New.Data.exists_besselSystem`（222）

- `New.Data.exists_besselSystem` ［222］ ｛Spanning.Bessel.FillingData｝
  - `New.Floors.exists_hasLocalBounds_of_isCutBessel` ［131］ ｛Spanning.Frames.RealBandLimits｝
    - `New.Floors.RealPlaceSizes.gauge` ［21］ ｛Spanning.Frames.RealPlaceGauge｝
      - `New.Floors.RealPlaceSizes.exists_isCommonBound` ［16］ ｛Spanning.Frames.RealPlaceGauge｝
        - `New.Floors.exists_orthonormal_ker_lintegral_le` ［6］ ｛Spanning.Frames.RealPlaceGauge｝
          - （小さい子 5、計 5 宣言）
        - （小さい子 7、計 9 宣言）
      - （小さい子 3、計 4 宣言）
    - `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul` ［17］ ｛Spanning.Frames.RealPlaceGauge｝
      - `New.Floors.RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul` → `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar` → `New.Floors.lintegral_dualColumnGaussian_ascConv` ［10］ ｛Spanning.Frames.RealPlaceGauge ×3｝
        - （小さい子 2、計 4 宣言）
      - `New.Floors.RealPlaceSizes.haarRatio_le` ［5］ ｛Spanning.Frames.RealPlaceGauge｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Floors.IsCutBessel.norm_floorForm_zero_le` ［17］ ｛Spanning.Frames.RealBandLimits｝
      - `New.Floors.IsCutBessel.setLIntegral_quotientPairing_sq_le` ［8］ ｛Spanning.Frames.RealBandLimits｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 8、計 8 宣言）
    - `New.Floors.IsCutBessel.hasDeepVector_of_notMem` ［16］ ｛Spanning.Frames.RealShells｝
      - `New.Floors.RealPlaceSizes.stableProducts_eq` → `New.Floors.realDepth_lt_iff` ［9］ ｛Spanning.Frames.RealPlaceGauge ×2｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Floors.IsCutBessel.formConst_mul_lintegral_le` ［11］ ｛Spanning.Frames.RealShells｝
      - `New.Floors.IsCutBessel.pairingNormSq_le` ［5］ ｛Spanning.Frames.RealShells｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Floors.IsCutBessel.norm_floorForm_le` ［7］ ｛Spanning.Frames.RealShells｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 35、計 41 宣言）
  - `New.exists_isCutPair_besselAverage` ［19］ ｛Spanning.Bessel.CutTailBound｝
    - `New.exists_isDecayMajorant_besselAverage` ［5］ ｛Spanning.Bessel.CutTailBound｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 10、計 13 宣言）
  - `New.DiscreteSeries.IsSteep.exists_stationary_point` ［18］ ｛Spanning.Bessel.LargeFunction｝
    - （小さい子 10、計 17 宣言）
  - `New.IsBesselFunction.hasSchurBound_of_convolve_eq` → `New.exists_derivative_kernels` ［9］ ｛Spanning.Bessel.SchurBound ×2｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 39、計 44 宣言）

### New.Filling.sum_termSize_mul_le：`New.Filling.sum_termSize_mul_le`（178）

- `New.Filling.sum_termSize_mul_le` ［178］ ｛Spanning.RemainingTerms.Sum｝
  - `New.Filling.sum_pairDiscriminant_inv_le` ［166］ ｛Spanning.RemainingTerms.Count｝
    - `New.Filling.sum_pairDiscriminant_inv_le_tsum` ［96］ ｛Spanning.RemainingTerms.Count｝
      - `New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le` → `New.Filling.IsFrameSet.encard_le` ［84］ ｛Spanning.RemainingTerms.FramesOverLattice ×2｝
        - `_private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq` ［70］ ｛Spanning.RemainingTerms.FramesOverLattice｝
          - `New.Filling.IsFrameSet.encard_le_of_le_termLattice` ［63］ ｛Spanning.RemainingTerms.FramesOverLattice｝
            - `New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq` ［48］ ｛Spanning.RemainingTerms.FramesOverLattice｝
              - `New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq` ［29］ ｛Spanning.RemainingTerms.FramesOverLattice｝
                - `New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq` → `_private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.exists_frameImage_mul_eq_of_sub_mem` → `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq` ［17］ ｛Spanning.RemainingTerms.FramesOverLattice ×2、Spanning.RemainingTerms.FrameCount｝
                  - （小さい子 9、計 9 宣言）
                - `New.Filling.IsFrameSet.encard_range_sharedVectors_le` → `New.Filling.HasCellRank.norm_sharedVectors_le` ［10］ ｛Spanning.RemainingTerms.FramesOverLattice、Spanning.RemainingTerms.FrameCount｝
                  - （小さい子 5、計 7 宣言）
                - （小さい子 1、計 1 宣言）
              - `New.Filling.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` ［5］ ｛Spanning.RemainingTerms.FrameParts｝
                - （小さい子 1、計 4 宣言）
              - （小さい子 11、計 13 宣言）
            - （小さい子 8、計 14 宣言）
          - （小さい子 6、計 6 宣言）
        - （小さい子 9、計 9 宣言）
      - （小さい子 11、計 11 宣言）
    - `New.Filling.sum_discriminant_inv_le` ［62］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
      - `New.Filling.sum_tsum_discWeightIfRowVanishes_le` ［41］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
        - `New.Filling.tsum_index_saturatedLattice_le` → `New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le` → `New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le` ［17］ ｛Spanning.RemainingTerms.LatticesOfCorank、Spanning.RemainingTerms.Discriminants ×2｝
          - `New.Filling.submoduleZeta_pi_le` ［8］ ｛Spanning.RemainingTerms.Discriminants｝
            - （小さい子 4、計 7 宣言）
          - （小さい子 5、計 6 宣言）
        - `New.Filling.exists_sum_discWeightIfRowVanishes_le` → `New.Filling.exists_saturatedLattice_encard_rowVanishesModPiN_le` → `New.Filling.encard_rowVanishesModPiN_le` ［11］ ｛Spanning.RemainingTerms.LatticesOfCorank ×3｝
          - （小さい子 3、計 5 宣言）
        - `New.Filling.tsum_sublatticeDiscriminant_inv_le` → `New.Filling.exists_inv_sublatticeDiscriminant_pow_le_prod` → `New.Filling.siegel_lemma` ［11］ ｛Spanning.RemainingTerms.SiegelLemma ×3｝
          - （小さい子 7、計 7 宣言）
        - （小さい子 1、計 1 宣言）
      - `New.Filling.tsum_discriminant_inv_le_of_out_eq` ［6］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 11、計 14 宣言）
    - （小さい子 7、計 7 宣言）
  - （小さい子 8、計 11 宣言）

### New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（177）

- `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` → `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` ［177］ ｛Appendix.DiscreteSeries.PositionGroup ×2｝
  - `New.DiscreteSeries.IsLaplaceDatum.laplace_method` ［154］ ｛Appendix.DiscreteSeries.Periods｝
    - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add` ［142］ ｛Appendix.DiscreteSeries.Periods ×3｝
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near` ［96］ ｛Appendix.DiscreteSeries.Periods｝
        - `New.DiscreteSeries.exists_norm_dsCoeff_div_cexp_sub_le` ［89］ ｛Appendix.DiscreteSeries.GaussianShape｝
          - `New.DiscreteSeries.exists_weightMinors_neg_paramAddRho_eq_cexp` → `New.DiscreteSeries.exists_weightMinors_conj_reducedExp_eq_cexp` → `New.DiscreteSeries.exists_principalMinor_conj_reducedExp_eq_cexp` ［64］ ｛Appendix.DiscreteSeries.GaussianShape ×2、Appendix.DiscreteSeries.OneMinor｝
            - `New.DiscreteSeries.exists_det_one_add_proj_mul_eq_exp` ［38］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
              - `New.DiscreteSeries.norm_logMinorRemainder_le` ［16］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
                - （小さい子 10、計 15 宣言）
              - `New.DiscreteSeries.exists_expMinor_eq_cexp` ［14］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
                - （小さい子 10、計 13 宣言）
              - （小さい子 6、計 7 宣言）
            - `New.DiscreteSeries.norm_crossTraceSum_sub_le` ［5］ ｛Appendix.DiscreteSeries.OneMinor｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 9、計 14 宣言）
          - `New.DiscreteSeries.flenstedJensen_reducedExp` ［7］ ｛Appendix.DiscreteSeries.OneMinor｝
            - （小さい子 5、計 6 宣言）
          - `New.DiscreteSeries.norm_weightMinors_sq_le_exp` ［5］ ｛Appendix.DiscreteSeries.GaussianShape｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 11、計 12 宣言）
        - （小さい子 3、計 6 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le` ［32］ ｛Appendix.DiscreteSeries.Localization｝
        - `New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_onBlock_eq` ［12］ ｛Appendix.DiscreteSeries.Localization｝
          - （小さい子 9、計 11 宣言）
        - （小さい子 12、計 19 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_of_far` ［6］ ｛Appendix.DiscreteSeries.Periods｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 2、計 2 宣言）
    - （小さい子 10、計 11 宣言）
  - `New.DiscreteSeries.IsStationary.isLaplaceDatum` ［14］ ｛Appendix.DiscreteSeries.PositionGroup｝
    - （小さい子 8、計 13 宣言）
  - （小さい子 4、計 4 宣言）

### New.Parameters.exists_hasNormalForm：`New.Parameters.exists_hasNormalForm`（77）

- `New.Parameters.exists_hasNormalForm` ［77］ ｛Derivatives.FormalGroup.ThetaProducts｝
  - `New.CMLattice.exists_exponent_tsum` ［54］ ｛Derivatives.FormalGroup.Exponent｝
    - `New.CMLattice.exists_functional_equation_exponentSeries` → `New.CMLattice.exists_smul_rescale_negLogThetaPart_sub_rescale_eq` → `New.CMLattice.exists_smul_negLogThetaPart_sub_rescale_eq` → `New.CMLattice.exists_negLogTheta_frobenius_congruence` → `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul` → `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` ［17］ ｛Derivatives.FormalGroup.Exponent ×3、Derivatives.FormalGroup.FrobeniusCongruence ×3｝
      - （小さい子 2、計 5 宣言）
    - `New.CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert` → `New.CMLattice.norm_coeff_exponentSeries_eq_one` → `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one` → `New.CMLattice.norm_coeff_pow_taylorVia_translatedX_lt_one` ［13］ ｛Derivatives.FormalGroup.Exponent ×2、Derivatives.FormalGroup.FrobeniusCongruence ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 17、計 23 宣言）
  - `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` → `New.Parameters.dvd_pow_sub_sum_partner` ［7］ ｛Derivatives.FormalGroup.ThetaProducts ×2｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 13、計 15 宣言）

### New.Data.exists_poincareAt_eq_poincareMap_comp：`New.Data.exists_poincareAt_eq_poincareMap_comp`（68）

- `New.Data.exists_poincareAt_eq_poincareMap_comp` → `New.Filling.Fits.exists_integral_poincareSeries_eq_period` ［68］ ｛Spanning.Unfolding.SeriesPeriod ×2｝
  - `New.Filling.Fits.exists_dotProduct_besselFn_eq_integral` → `New.Filling.Fits.exists_besselFn_eq_integral` ［28］ ｛Spanning.Unfolding.SeriesPeriod、Spanning.Unfolding.BesselFormula｝
    - `New.Filling.Fits.exists_integral_pi_eq` → `New.Filling.Fits.besselRealEquiv` ［9］ ｛Spanning.Unfolding.BesselFormula ×2｝
      - （小さい子 5、計 7 宣言）
    - （小さい子 10、計 16 宣言）
  - `New.Filling.Fits.exists_integral_besselMeasure_eq_sum` ［7］ ｛Spanning.Unfolding.SeriesPeriod｝
    - （小さい子 3、計 6 宣言）
  - （小さい子 25、計 31 宣言）

### New.Filling.nonempty_linkSplitting：`New.Filling.nonempty_linkSplitting`（66）

- `New.Filling.nonempty_linkSplitting` ［66］ ｛Spanning.RemainingTerms.Cut｝
  - `New.Filling.minorNorm_sq_le_linkDiscSq_mul` ［32］ ｛Spanning.RemainingTerms.Cut｝
    - `New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal` → `New.Filling.le_genIndex_det_of_le_meetNorm` → `New.Filling.meetNorm_le_genIndex_det` → `New.Filling.reduceAboveM_det_eq_zero_of_meetsAt` → `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt` → `New.Filling.pairOccursInColumnsAt_succ_of_agree` → `New.Filling.vecMul_frameImage_dotProduct_cons_init_eq_of_agrees` ［14］ ｛Spanning.RemainingTerms.Cut、Spanning.Unfolding.Climbing ×6｝
      - （小さい子 5、計 5 宣言）
    - `New.Filling.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le` → `New.Filling.HasCellRank.norm_det_gram_linkVectors` ［7］ ｛Spanning.RemainingTerms.Cut、Spanning.RemainingTerms.LinkVectors｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 10、計 10 宣言）
  - `New.Filling.HasLevelLifts.discriminant_sq_le` ［10］ ｛Spanning.RemainingTerms.Cut｝
    - （小さい子 6、計 9 宣言）
  - `New.Filling.exists_hasLevelLifts_linkDiscSq_le` ［7］ ｛Spanning.RemainingTerms.LinkLattice｝
    - （小さい子 2、計 6 宣言）
  - （小さい子 14、計 16 宣言）

### New.DiscreteSeries.IsSteep.exists_isStationary：`New.DiscreteSeries.IsSteep.exists_isStationary`（55）

- `New.DiscreteSeries.IsSteep.exists_isStationary` ［55］ ｛Appendix.DiscreteSeries.StationaryPosition｝
  - `New.DiscreteSeries.IsSteep.isPosition` ［11］ ｛Appendix.DiscreteSeries.StationaryPosition｝
    - `New.DiscreteSeries.IsSteep.gram_positionIsometry_inr` ［6］ ｛Appendix.DiscreteSeries.StationaryPosition｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 4 宣言）
  - （小さい子 35、計 43 宣言）

### New.Data.instIsAdmissibleEFilling：`New.Data.instIsAdmissibleEFilling`（52）

- `New.Data.instIsAdmissibleEFilling` ［52］ ｛Spanning.Unfolding.FillingAdmissible｝
  - `New.Data.scaledSiegelConst_le` ［22］ ｛Spanning.Unfolding.FillingAdmissible｝
    - `New.Data.card_mul_card_classes_mul_prod_le` ［6］ ｛Spanning.Unfolding.FillingAdmissible｝
      - （小さい子 2、計 5 宣言）
    - `New.Data.prod_frameMass_mul_openCellConst_eq` ［6］ ｛Spanning.Unfolding.FrameMass｝
      - （小さい子 5、計 5 宣言）
    - （小さい子 9、計 9 宣言）
  - `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` → `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` → `New.Data.log_filling_besselDegree_mem_Icc` ［11］ ｛Spanning.Unfolding.FillingAdmissible ×3｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 14、計 18 宣言）

### New.Filling.sqrt_secondMoment_compl_besselS_le：`New.Filling.sqrt_secondMoment_compl_besselS_le`（48）

- `New.Filling.sqrt_secondMoment_compl_besselS_le` ［48］ ｛Spanning.Unfolding.SquareExpansion｝
  - `New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq` ［25］ ｛Spanning.Unfolding.SquareExpansion｝
    - `New.Filling.AvoidsScalarCosets.not_normOnePairOccursFrom_zero` → `New.Filling.exists_scalar_mul_besselS` ［10］ ｛Spanning.Unfolding.SquareExpansion ×2｝
      - （小さい子 5、計 7 宣言）
    - `New.Filling.CharsAgree.normOnePairOccursFrom_zero` → `New.Filling.CharsAgree.hasCellRank_of_add_finrank_eq` → `New.Filling.CharsAgree.add_finrank_commonIsotropic_eq` ［9］ ｛Spanning.Unfolding.TermStructure ×3｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Filling.secondMoment_remainingTerms_le` → `New.Filling.enorm_amplitudeSum_sq_le` ［8］ ｛Spanning.RemainingTerms.Sum ×2｝
    - （小さい子 4、計 4 宣言）
  - `New.Filling.isStable_remainingTerms` ［5］ ｛Spanning.Unfolding.TermStructure｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 5、計 9 宣言）

### New.Floors.Gauge.lintegral_le_of_shells：`New.Floors.Gauge.lintegral_le_of_shells`（42）

- `New.Floors.Gauge.lintegral_le_of_shells` → `New.Floors.Gauge.IsShell.setLIntegral_le_inv_height` ［42］ ｛Spanning.Frames.Shells ×2｝
  - `New.Floors.Gauge.IsShell.setLIntegral_le` → `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq` ［33］ ｛Spanning.Frames.Shells、Spanning.Frames.OneFrame｝
    - `New.Floors.Gauge.lintegral_weightedSquareIntegral_le` → `New.Floors.Gauge.lintegral_weightedSquare_le` ［26］ ｛Spanning.Frames.OneFrame ×2｝
      - `New.Floors.Gauge.lintegral_depthWeight_le` → `New.Floors.Gauge.lintegral_depthWeight_succ_le` → `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le` ［10］ ｛Spanning.Frames.Depth ×3｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 9、計 13 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 3、計 5 宣言）

### A：`New.Data.span_short_integralRamified_eq_top`（40）

- `New.Data.span_short_integralRamified_eq_top` ［40］ ｛Reduction.ShortAndEnough｝
  - `New.Data.weylNormSq_compositeLift_le` → `New.Data.weylNormSq_restrictedChain_le` ［31］ ｛UpperBound.Size.ArchimedeanSize ×2｝
    - `New.Data.chainSize_sub_le` → `New.Data.card_aPlaces_mul_excess_le` → `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` ［9］ ｛UpperBound.Size.ArchimedeanSize ×3｝
      - （小さい子 2、計 4 宣言）
    - `New.Data.sum_branchExponent` ［5］ ｛UpperBound.Objects.Weights｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 9、計 15 宣言）
  - `New.Data.span_isShort_ramifiedSourceForms_eq_top` ［5］ ｛UpperBound.Size.ShortColumns｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 2、計 3 宣言）

### New.Data.isNearIsometry_e₀_comp_scaledPoincare：`New.Data.isNearIsometry_e₀_comp_scaledPoincare`（39）

- `New.Data.isNearIsometry_e₀_comp_scaledPoincare` ［39］ ｛Spanning.SecondMoment.SpanningTheorem｝
  - `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` ［25］ ｛Spanning.Unfolding.Moments ×3｝
    - `New.Filling.re_sum_coeff_mul_trace_besselTranslate_le` ［13］ ｛Spanning.Unfolding.Moments｝
      - `New.Filling.sum_norm_reducedCharMean_sq_le` ［6］ ｛Spanning.Unfolding.Moments｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le` ［5］ ｛Spanning.Unfolding.Moments｝
      - （小さい子 2、計 4 宣言）
  - `New.Data.bad_types_rare` → `New.Data.re_coeff_one_sub_goodIdempotentAbove_le` → `New.re_coeff_one_sub_sum_tupleIdem_le` ［12］ ｛Spanning.SecondMoment.SpanningTheorem ×2、Spanning.MainTerm.BadTypes｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 1、計 1 宣言）

### New.Filling.lintegral_classCutoff_eq_unipotentCovolume：`New.Filling.lintegral_classCutoff_eq_unipotentCovolume`（34）

- `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` ［34］ ｛Spanning.Unfolding.CutoffIntegral｝
  - `New.Filling.exists_box_existsUnique_rowCoords_mem` ［26］ ｛Spanning.Unfolding.CutoffIntegral｝
    - （小さい子 20、計 25 宣言）
  - （小さい子 6、計 7 宣言）

### New.Filling.pairDiscriminant_sq_le：`New.Filling.pairDiscriminant_sq_le`（30）

- `New.Filling.pairDiscriminant_sq_le` → `New.Filling.torsionIndex_mul_discriminant_commonPart_le` ［30］ ｛Spanning.RemainingTerms.Gain ×2｝
  - `New.Filling.LinkSplitting.one_le_mul_linkDiscSq` ［21］ ｛Spanning.RemainingTerms.Gain｝
    - `New.Filling.one_le_mul_linkDiscSq` ［8］ ｛Spanning.RemainingTerms.Gain｝
      - （小さい子 7、計 7 宣言）
    - （小さい子 12、計 12 宣言）
  - （小さい子 4、計 4 宣言）

### New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul：`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（28）

- `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` ［28］ ｛Derivatives.Vacuum.StandardDataProducts｝
  - `New.Parameters.exists_isVacuumExpansion` ［6］ ｛Derivatives.Vacuum.StandardDataProducts｝
    - （小さい子 2、計 5 宣言）
  - （小さい子 18、計 21 宣言）

### New.Filling.exists_lifts_linkDiscSq_le：`New.Filling.exists_lifts_linkDiscSq_le`（23）

- `New.Filling.exists_lifts_linkDiscSq_le` ［23］ ｛Spanning.RemainingTerms.LinkLattice｝
  - `New.Filling.IsOrthogonalLift.linkDiscSq_mul_sq_eq` ［9］ ｛Spanning.RemainingTerms.LinkLattice｝
    - （小さい子 7、計 8 宣言）
  - `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex` ［5］ ｛Spanning.RemainingTerms.OrthogonalLifts｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 8、計 8 宣言）

### New.Parameters.exists_isTightFrame_coprime：`New.Parameters.exists_isTightFrame_coprime`（21）

- `New.Parameters.exists_isTightFrame_coprime` ［21］ ｛Derivatives.Vacuum.ShortVectors｝
  - `New.Parameters.exists_isTightFrame_factor_eq_add` ［13］ ｛Derivatives.Vacuum.ShortVectors｝
    - `New.Parameters.isTightFrame_sumElim_inv_pow_orbit` ［6］ ｛Derivatives.Vacuum.ShortVectors｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 4、計 6 宣言）
  - （小さい子 6、計 7 宣言）

### New.Filling.exists_isFillingData：`New.Filling.exists_isFillingData`（19）

- `New.Filling.exists_isFillingData` ［19］ ｛Spanning.MainTerm.FillingLevel｝
  - `New.Floors.IntegralPlace.exists_isLatticeData` → `New.Floors.IntegralPlace.exists_measure_floorGroup_top` ［10］ ｛Spanning.Frames.StandardLevel ×2｝
    - （小さい子 5、計 5 宣言）
  - `New.Filling.exists_integralPlace` ［6］ ｛Spanning.MainTerm.FillingLevel｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 2、計 2 宣言）

### New.Parameters.norm_jet_le_of_isVacuumCombination：`New.Parameters.norm_jet_le_of_isVacuumCombination`（19）

- `New.Parameters.norm_jet_le_of_isVacuumCombination` → `New.Parameters.norm_jet_translate_le` ［19］ ｛UpperBound.Kernels.JetConjugatesAndBounds ×2｝
  - `New.Parameters.IsJetConjugation.norm_map_intVacuum_le` → `New.Parameters.norm_omega_vac_le` ［9］ ｛UpperBound.Kernels.JetConjugatesAndBounds ×2｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 5、計 6 宣言）

### New.Parameters.norm_jet_jetSeries_le_one：`New.Parameters.norm_jet_jetSeries_le_one`（18）

- `New.Parameters.norm_jet_jetSeries_le_one` ［18］ ｛Derivatives.Vacuum.Divisibility｝
  - `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` ［12］ ｛Derivatives.Vacuum.JetIntegrality｝
    - `New.CMLattice.pderiv_mem_jetRing` ［5］ ｛Derivatives.Vacuum.JetIntegrality｝
      - （小さい子 4、計 4 宣言）
    - （小さい子 6、計 6 宣言）
  - （小さい子 4、計 5 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le：`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`（18）

- `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` ［18］ ｛Spanning.Frames.FiniteShells｝
  - `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell` ［7］ ｛Spanning.Frames.FiniteShells｝
    - （小さい子 4、計 6 宣言）
  - `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio` ［6］ ｛Spanning.Frames.BesselVector｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 4、計 4 宣言）

### New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq：`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`（18）

- `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` ［18］ ｛UpperBound.Divisibility.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛UpperBound.Divisibility.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 9、計 10 宣言）

### New.Filling.card_reducedImage_besselU：`New.Filling.card_reducedImage_besselU`（17）

- `New.Filling.card_reducedImage_besselU` ［17］ ｛Spanning.Unfolding.ReducedGroups｝
  - `New.Filling.mem_reducedImage_besselU` ［11］ ｛Spanning.Unfolding.ReducedGroups｝
    - （小さい子 5、計 10 宣言）
  - （小さい子 4、計 5 宣言）

### A：`New.Data.indexLe_normalizedPoincare`（16）

- `New.Data.indexLe_normalizedPoincare` ［16］ ｛Reduction.ShortAndEnough｝
  - `New.Data.indexLe_of_mem_image_normalizedPoincare` ［11］ ｛Reduction.ShortAndEnough｝
    - `New.Data.normalizedPoincare_mem_integralVectors` ［5］ ｛Reduction.ShortAndEnough｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 4、計 5 宣言）
  - （小さい子 1、計 4 宣言）

### New.Floors.Gauge.lintegral_mul_invDepthWeight_le：`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`（15）

- `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_succ_le` → `New.Floors.Gauge.lintegral_depth_pow_section_le` ［15］ ｛Spanning.Frames.Depth ×4｝
  - （小さい子 10、計 11 宣言）

### New.Filling.isLatticeOfRank_and_pairDiscriminant_le：`New.Filling.isLatticeOfRank_and_pairDiscriminant_le`（12）

- `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` → `New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex` → `New.Filling.map_commonPart_le` → `New.Filling.sub_one_mulVec_mem_colSpan_isotropicFramePair` ［12］ ｛Spanning.RemainingTerms.Gain ×4｝
  - （小さい子 2、計 4 宣言）

### New.Filling.HasCellRank.finrank_linkedX₀_add_sub：`New.Filling.HasCellRank.finrank_linkedX₀_add_sub`（12）

- `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` → `New.Filling.finrank_linkedX₀_add_one` ［12］ ｛Spanning.Unfolding.TermStructure ×2｝
  - （小さい子 5、計 10 宣言）

### New.Filling.isBoxPartitionOfUnity_reducedIndicator：`New.Filling.isBoxPartitionOfUnity_reducedIndicator`（11）

- `New.Filling.isBoxPartitionOfUnity_reducedIndicator` → `New.Filling.IsResidueDomain.isBoxPartitionOfUnity` → `New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` ［11］ ｛Spanning.Unfolding.Packing、Spanning.Unfolding.ReducedPoints ×2｝
  - （小さい子 5、計 8 宣言）

### New.Floors.Gauge.pivotL1Norm_sq_le_of_deep：`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`（10）

- `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` → `New.Floors.Gauge.lintegral_deepModulus_sq_le` ［10］ ｛Spanning.Frames.Gains ×2｝
  - （小さい子 3、計 5 宣言）

### New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads：`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`（10）

- `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` ［10］ ｛Spanning.Frames.Gains｝
  - （小さい子 4、計 9 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（10）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［10］ ｛Spanning.Multiplicities.EqualMultiplicities ×2｝
  - （小さい子 6、計 7 宣言）

### New.Parameters.exists_isJetConjugation：`New.Parameters.exists_isJetConjugation`（10）

- `New.Parameters.exists_isJetConjugation` → `New.Parameters.exists_isJetConjugate_translates` ［10］ ｛UpperBound.Kernels.JetConjugatesAndBounds、Derivatives.Vacuum.IntegralVacuum｝
  - （小さい子 5、計 7 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | C | New.Data.exists_err_gaugeLe_compositeLift | シーソー恒等式 | B | New.Filling.enorm_amplitudeSum_mul_le | ベッセルの系 | New.Filling.sum_termSize_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Parameters.exists_hasNormalForm | New.Data.exists_poincareAt_eq_poincareMap_comp | New.Filling.nonempty_linkSplitting | New.DiscreteSeries.IsSteep.exists_isStationary | New.Data.instIsAdmissibleEFilling | New.Filling.sqrt_secondMoment_compl_besselS_le | New.Floors.Gauge.lintegral_le_of_shells | A | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Filling.pairDiscriminant_sq_le | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Filling.exists_lifts_linkDiscSq_le | New.Parameters.exists_isTightFrame_coprime | New.Filling.exists_isFillingData | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | New.Filling.card_reducedImage_besselU | A | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | New.Parameters.exists_isJetConjugation | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Appendix.DiscreteSeries.GaussianShape` | 15 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.Localization` | 37 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.MinorSecondOrder` | 40 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.OneMinor` | 34 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.Periods` | 22 | 95% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Appendix.DiscreteSeries.PositionGroup` | 30 | 37% | C | 11 |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `Appendix.DiscreteSeries.Positions` | 44 | 70% | 共有 |  |  |  |  |  | 2 |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 31 |  |
| `Appendix.DiscreteSeries.StationaryPosition` | 55 | 100% | New.DiscreteSeries.IsSteep.exists_isStationary |  |  |  |  |  |  |  |  |  |  |  | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.SteepParameters` | 19 | 58% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Congruences.FirstOrder.AuxiliaryPrimeTie` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.DenominatorBound` | 44 | 100% | C | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.EvenClasses` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.FittingBlock` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.HeckeStrings` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.KummerMaps` | 71 | 100% | C | 71 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.OnePrime` | 56 | 100% | C | 56 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetElement` | 9 | 100% | C | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetLemma` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetMatrices` | 69 | 100% | C | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetMethod` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TateTwistCocycles` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TiedTraces` | 43 | 100% | C | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TraceRelations` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TrianglePrimes` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FitTwistsExist` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.AttachedRepresentations` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.BaseLevelOfLabel` | 22 | 100% | C | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.RowsAndColumnsFromLabels` | 30 | 100% | C | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.RowsFromEigensystems` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.SelmerHypotheses` | 72 | 100% | C | 72 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CupOrthogonalityBounds` | 27 | 100% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CupProductBound` | 62 | 100% | C | 62 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CutExponentBounds` | 50 | 100% | C | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.DeepPoints` | 12 | 100% | C | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.ExponentLattices` | 84 | 100% | C | 84 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.FewLowJumps` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.HodgeExpansion` | 30 | 100% | C | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.LongGap` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.SafeMoves` | 44 | 100% | C | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.SidePoints` | 57 | 100% | C | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.TameCharts` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.Basic` | 37 | 100% | C | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.CrystallineCocycles` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.CrystallineDefect` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.LocalLattices` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.TateDualBound` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.AuxiliaryPrimes` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.ClassSums` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Count` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Descent` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.GeneralTheorem` | 25 | 100% | C | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.LValueSystems` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Line` | 42 | 100% | C | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.MainSummands` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Mirror` | 26 | 100% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.OneSystem` | 25 | 100% | C | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.RootsOfUnity` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.SelmerData` | 77 | 100% | C | 77 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.StickelbergerLine` | 26 | 100% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.StickelbergerSystems` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.TwistingTheorem` | 11 | 100% | C | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Untied` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Divisibility.Count` | 40 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Divisibility.NormalForm` | 29 | 48% | 共有 | 11 | 3 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `Derivatives.Divisibility.NullFrames` | 32 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Field.ChosenPlaces` | 42 | 67% | 共有 | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |
| `Derivatives.Field.PrimeDecomposition` | 78 | 60% | 共有 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 47 | 26 |
| `Derivatives.Field.WeilData` | 35 | 54% | 骨格より上 | 2 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 | 19 |
| `Derivatives.FormalGroup.Exponent` | 40 | 100% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.FormalGroup.FrobeniusCongruence` | 20 | 100% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.FormalGroup.Resolution` | 15 | 53% | 共有 |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Derivatives.FormalGroup.ThetaProducts` | 17 | 76% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Derivatives.Sharpness.BoundAttained` | 14 | 100% | C | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.Cases` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.Couplings` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.LeastValuation` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.NearPairs` | 45 | 96% | C | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Derivatives.Sharpness.OneCurve` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Vacuum.Divisibility` | 6 | 67% | New.Data.exists_err_gaugeLe_compositeLift |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Derivatives.Vacuum.IntegralVacuum` | 44 | 39% | 骨格より上 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 | 15 | 17 |
| `Derivatives.Vacuum.JetIntegrality` | 18 | 61% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `Derivatives.Vacuum.Scale` | 4 | 50% | New.Parameters.norm_jet_jetSeries_le_one | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Derivatives.Vacuum.ShortVectors` | 47 | 45% | New.Parameters.exists_isTightFrame_coprime | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `Derivatives.Vacuum.StandardDataProducts` | 26 | 100% | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Vacuum.TightFrames` | 50 | 76% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 | 38 |
| `Determinant.AuxiliaryForms.DeepLevelPoincarePeriod` | 25 | 92% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Determinant.AuxiliaryForms.DeepLevelVanishing` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.DiagonalTurns` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.FirstPath` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.GridFirstColumns` | 38 | 100% | C | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.GridPaths` | 44 | 100% | C | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.LastPath` | 52 | 100% | C | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.PathData` | 86 | 100% | C | 86 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.RegularParameters` | 7 | 57% | C | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Determinant.AuxiliaryForms.SpanningForms` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.Turns` | 78 | 100% | C | 78 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.ChainNorms` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.Moduli` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.NormOfChain` | 24 | 96% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Determinant.Chain.SquareLaw` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.TriangleLifts` | 50 | 100% | C | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.TriangleNorms` | 31 | 97% | C | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Determinant.Exchange.ConeImage` | 22 | 100% | C | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.EquivariantDifference` | 12 | 100% | C | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.ExplicitMatching` | 34 | 100% | C | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.LargeTriple` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.MatchingPartners` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.NegativeIndices` | 14 | 100% | C | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.OneSquare` | 39 | 100% | C | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.RealVectors` | 37 | 100% | C | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.RemovingPlanes` | 21 | 100% | C | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.StableSpacesStandardData` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.TheoremForPartners` | 26 | 100% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.VanishingDescends` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Norms.AdjointThetaLift` | 55 | 100% | C | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Norms.VectorKernel` | 9 | 100% | C | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Twist.FitTwists` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Twist.LongForms` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.DeterminantProducts` | 7 | 100% | C | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ExchangeData` | 66 | 98% | C | 65 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `OneLift.ComparisonOperator.FirstFactors` | 21 | 100% | C | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluedForms` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluedLattices` | 52 | 100% | C | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluingMaps` | 69 | 100% | C | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.LineCoordinates` | 40 | 100% | C | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.OneExchange` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ProductsSpan` | 25 | 100% | C | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ThetaKernelEstimates` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ThreeExchanges` | 43 | 100% | C | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.FalseLifts.BottomOfTower` | 101 | 100% | C | 101 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.FalseLifts.HyperbolicPlaneStep` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.FalseLifts.PeriodsOfFalseLifts` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.AlgebraicPartIntegrality` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.AlgebraicPartSize` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CentralAction` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CharacterLift` | 41 | 100% | C | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CharacterLiftNorm` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.PeriodAtOne` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.TwistedRatio` | 23 | 100% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.TwistedValueHeights` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.LiftVolumeHeight` | 34 | 100% | C | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.TestedForms` | 35 | 100% | C | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Reduction.Data.AdmissibleData` | 83 | 63% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 30 | 52 |
| `Reduction.Data.Existence` | 74 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 74 |
| `Reduction.Data.FieldsAndPlaces` | 65 | 92% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 | 60 |
| `Reduction.Data.LevelAndTwists` | 51 | 90% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 46 |  |
| `Reduction.Data.Magnitudes` | 90 | 52% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 47 | 40 |
| `Reduction.Data.Sizes` | 12 | 42% | 共有 | 2 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 1 |  | 5 |  |
| `Reduction.IntegralTargetForms` | 6 | 67% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  | 4 |  |
| `Reduction.Lattices.Colength` | 13 | 77% | New.Data.exists_err_gaugeLe_compositeLift |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Reduction.Lattices.Heights` | 16 | 81% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Reduction.Lattices.TwistedLattice` | 47 | 57% | 共有 | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  | 27 |  |
| `Reduction.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Reduction.OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `Reduction.PrimeSums` | 22 | 59% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 | 13 |
| `Reduction.ShortAndEnough` | 29 | 41% | A |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  | 12 |  |
| `Reduction.Zeros.Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `Reduction.Zeros.PrimeError` | 23 | 87% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  | 1 | 20 |
| `Reduction.Zeros.PrimeNumberTheorem` | 11 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |
| `Spanning.Bessel.Average` | 18 | 94% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `Spanning.Bessel.Basic` | 103 | 85% | 共有 |  |  |  | 2 | 7 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  | 88 |  |
| `Spanning.Bessel.CutTailBound` | 23 | 100% | ベッセルの系 |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.FillingData` | 21 | 67% | ベッセルの系 |  |  |  |  |  | 14 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Bessel.GramSection` | 55 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.LargeFunction` | 42 | 83% | ベッセルの系 |  |  |  |  |  | 35 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Bessel.MeanValue` | 35 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.OpenCellBound` | 39 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.OpenCellPairing` | 10 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.Orthonormality` | 6 | 50% | ベッセルの系 |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Bessel.SchurBound` | 10 | 100% | ベッセルの系 |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.SobolevBound` | 25 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.BesselVector` | 38 | 79% | 共有 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  | 30 |  |
| `Spanning.Frames.Correlations` | 56 | 96% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 54 |  |
| `Spanning.Frames.Densities` | 33 | 97% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 32 |  |
| `Spanning.Frames.Depth` | 43 | 56% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  | 2 |  |  |  | 24 |  |
| `Spanning.Frames.FiberMeasures` | 19 | 100% | B |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.FiniteDepth` | 12 | 42% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.Frames.FiniteShells` | 22 | 41% | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Frames.FixedLines` | 35 | 86% | B |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.Frames.Gains` | 21 | 38% | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 | 8 |  |  | 7 |  |
| `Spanning.Frames.Lengths` | 65 | 98% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 64 |  |
| `Spanning.Frames.Levels` | 71 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |  |
| `Spanning.Frames.OneFrame` | 27 | 52% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  | 10 |  |
| `Spanning.Frames.QuadricPlancherel` | 10 | 80% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  | 8 |  |
| `Spanning.Frames.QuadricVolumes` | 21 | 52% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  | 11 |  |
| `Spanning.Frames.RealBandLimits` | 26 | 100% | ベッセルの系 |  |  |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.RealPlaceGauge` | 68 | 100% | ベッセルの系 |  |  |  |  |  | 68 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.RealShells` | 33 | 100% | ベッセルの系 |  |  |  |  |  | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.Shells` | 12 | 83% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.Frames.StandardLevel` | 48 | 71% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `Spanning.Frames.TopCorrelation` | 31 | 100% | B |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.TopFloor` | 27 | 100% | B |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.TwoGauges` | 11 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `Spanning.MainTerm.BadTypes` | 6 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.EnergyEstimate` | 15 | 100% | B |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.FillingLevel` | 29 | 38% | 共有 |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `Spanning.MainTerm.FiniteSieveSystem` | 9 | 100% | B |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.Frequencies` | 17 | 100% | B |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.GlobalSieve` | 64 | 97% | B |  |  |  | 62 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.MainTerm.GlobalToLocal` | 40 | 92% | B |  |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.MainTerm.KloostermanSum` | 12 | 100% | B |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.SiegelTopBound` | 26 | 100% | B |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.SieveSystem` | 23 | 83% | B |  |  |  | 19 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Multiplicities.EqualMultiplicities` | 17 | 71% | C | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  | 1 |  |
| `Spanning.Multiplicities.HeckeEigensystems` | 42 | 52% | C | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  | 15 |  |
| `Spanning.RemainingTerms.BorderedDeterminant` | 48 | 88% | 共有 |  |  |  |  | 2 |  | 1 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 42 |  |
| `Spanning.RemainingTerms.Box` | 17 | 88% | 共有 |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `Spanning.RemainingTerms.ColumnLattice` | 12 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Count` | 14 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Cut` | 30 | 50% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 1 |  |
| `Spanning.RemainingTerms.Data` | 16 | 88% | 共有 |  |  |  |  | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `Spanning.RemainingTerms.Discriminants` | 45 | 56% | 共有 |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 25 |  |
| `Spanning.RemainingTerms.FrameCount` | 31 | 97% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Spanning.RemainingTerms.FrameParts` | 36 | 89% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.RemainingTerms.FramesOverLattice` | 24 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Gain` | 33 | 52% | New.Filling.pairDiscriminant_sq_le |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  | 6 |  |
| `Spanning.RemainingTerms.LatticesOfCorank` | 30 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.LinkLattice` | 31 | 39% | New.Filling.exists_lifts_linkDiscSq_le |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 8 |  |
| `Spanning.RemainingTerms.LinkVectors` | 18 | 89% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 1 |  |
| `Spanning.RemainingTerms.OneRealPlace` | 69 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.OrbitSize` | 15 | 67% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.RemainingTerms.OrthogonalLifts` | 24 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `Spanning.RemainingTerms.SchurOrbit` | 35 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.SchurTest` | 15 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.SiegelLemma` | 34 | 41% | 共有 |  |  |  |  |  |  | 12 |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `Spanning.RemainingTerms.Size` | 23 | 57% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  | 1 | 13 |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.RemainingTerms.Sum` | 26 | 35% | 共有 |  |  |  |  | 1 |  | 8 |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `Spanning.SecondMoment.FewTranslates` | 33 | 61% | 共有 |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| `Spanning.SecondMoment.PositiveType` | 8 | 100% | B |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.SecondMoment.SpanningTheorem` | 22 | 36% | 共有 | 1 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Spanning.Unfolding.AmplitudeSums` | 37 | 97% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 36 |  |
| `Spanning.Unfolding.BesselFormula` | 24 | 100% | New.Data.exists_poincareAt_eq_poincareMap_comp |  |  |  |  |  |  |  |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Unfolding.BesselLevelStructure` | 62 | 98% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 61 |  |
| `Spanning.Unfolding.Climbing` | 65 | 60% | 共有 |  |  |  | 10 |  |  |  |  |  |  | 13 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 39 |  |
| `Spanning.Unfolding.CutoffIntegral` | 38 | 89% | New.Filling.lintegral_classCutoff_eq_unipotentCovolume |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.FillingAdmissible` | 26 | 88% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Unfolding.FrameMass` | 20 | 100% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Unfolding.Link` | 72 | 93% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  | 67 |  |
| `Spanning.Unfolding.MomentBounds` | 16 | 88% | B |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.Unfolding.Moments` | 40 | 52% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `Spanning.Unfolding.Packing` | 16 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 15 |  |
| `Spanning.Unfolding.PoincareSeries` | 63 | 78% | 共有 |  |  |  |  |  |  |  |  |  | 12 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 49 |  |
| `Spanning.Unfolding.ReducedGroups` | 23 | 74% | New.Filling.card_reducedImage_besselU |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.ReducedPoints` | 16 | 50% | 共有 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |  |  |  | 8 |  |
| `Spanning.Unfolding.SeriesPeriod` | 35 | 89% | New.Data.exists_poincareAt_eq_poincareMap_comp |  |  |  |  |  |  |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.Setup` | 145 | 94% | 共有 |  |  |  | 3 | 2 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 137 |  |
| `Spanning.Unfolding.SquareExpansion` | 38 | 47% | 共有 |  |  |  | 5 |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `Spanning.Unfolding.TermStructure` | 72 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  | 43 |  |
| `Spanning.Unfolding.Terms` | 57 | 88% | 共有 |  |  |  |  | 5 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 50 |  |
| `UpperBound.Divisibility.ChainDatumExpansion` | 23 | 70% | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ChainValuation` | 12 | 58% | New.Data.exists_err_gaugeLe_compositeLift |  | 7 | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Divisibility.ColengthAtLevel` | 9 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.HeckeEdges` | 48 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.JetExponent` | 28 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 16 | 69% | New.Data.exists_err_gaugeLe_compositeLift |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Divisibility.MarkOperator` | 13 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.MarkedPrimes` | 51 | 98% | New.Data.exists_err_gaugeLe_compositeLift |  | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.SetupAtLevel` | 19 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ValuationAtLevel` | 19 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ValuationAtNonSplitPrimes` | 33 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.AveragingMap` | 26 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.DefectCount` | 34 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.Depth` | 34 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.Edges` | 34 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.ElementaryDivisorTheorem` | 70 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 70 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.FrobeniusFactors` | 41 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.InvariantAverage` | 69 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.PieriCone` | 20 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.RootLemma` | 98 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 98 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.TwistingData` | 51 | 100% | New.Data.exists_err_gaugeLe_compositeLift |  | 51 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Kernels.DefiniteKernelSize` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Kernels.JetConjugatesAndBounds` | 36 | 53% | New.Parameters.norm_jet_le_of_isVacuumCombination | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  | 19 |  |  |  |  | 1 |  |  |  |  |  |  |  | 2 | 13 |  |
| `UpperBound.Kernels.ThetaLiftGauge` | 22 | 45% | C | 10 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `UpperBound.Objects.AuxiliaryPair` | 88 | 93% | C | 82 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `UpperBound.Objects.CharactersAtLevel` | 6 | 67% | シーソー恒等式 |  | 1 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Objects.Columns` | 86 | 67% | 共有 |  | 23 | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  | 2 |  | 2 |  |  |  |  |  |  |  |  | 58 |  |
| `UpperBound.Objects.InsertBlock` | 40 | 92% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `UpperBound.Objects.LabelsAndIndexTypes` | 41 | 80% | 共有 | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 33 |  |
| `UpperBound.Objects.LiftChains` | 42 | 88% | 共有 | 3 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `UpperBound.Objects.LiftLawsModuloN` | 79 | 85% | New.Data.exists_err_gaugeLe_compositeLift |  | 67 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `UpperBound.Objects.Parameters` | 65 | 68% | 共有 | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 44 |  |
| `UpperBound.Objects.PoincareMap` | 14 | 64% | 共有 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `UpperBound.Objects.RowChain` | 28 | 96% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `UpperBound.Objects.Rows` | 57 | 70% | 共有 | 15 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 40 |  |
| `UpperBound.Objects.Weights` | 61 | 89% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  | 54 |  |
| `UpperBound.Seesaw.AdmissibleCombinations` | 50 | 88% | 共有 |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 44 |  |
| `UpperBound.Seesaw.AdmissibleEvaluation` | 32 | 100% | シーソー恒等式 |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.Cut` | 26 | 100% | シーソー恒等式 |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 78 | 99% | シーソー恒等式 |  |  | 77 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Seesaw.Frequency` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.GluedLevel` | 4 | 100% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.GoodDatum` | 22 | 100% | シーソー恒等式 |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.IntegralAsCosetSum` | 13 | 100% | シーソー恒等式 |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.LevelIdeles` | 6 | 83% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Seesaw.NeighbourLattice` | 89 | 100% | シーソー恒等式 |  |  | 89 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.NeighbourVacuum` | 14 | 100% | シーソー恒等式 |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.Sandwich` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 23 | 100% | シーソー恒等式 |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.StandardLines` | 26 | 100% | シーソー恒等式 |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.UnfoldingStages` | 43 | 100% | シーソー恒等式 |  |  | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ArchimedeanSize` | 19 | 79% | A |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Size.ClassCount` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `UpperBound.Size.Estimates` | 19 | 53% | 共有 | 2 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  | 10 |  |
| `UpperBound.Size.ShortColumns` | 62 | 77% | 共有 |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  | 48 |  |

ファイル 304。純度 100% のファイル 186、80% 以上 236、50% 未満 16。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | C | New.Data.exists_err_gaugeLe_compositeLift | シーソー恒等式 | B | New.Filling.enorm_amplitudeSum_mul_le | ベッセルの系 | New.Filling.sum_termSize_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Parameters.exists_hasNormalForm | New.Data.exists_poincareAt_eq_poincareMap_comp | New.Filling.nonempty_linkSplitting | New.DiscreteSeries.IsSteep.exists_isStationary | New.Data.instIsAdmissibleEFilling | New.Filling.sqrt_secondMoment_compl_besselS_le | New.Floors.Gauge.lintegral_le_of_shells | A | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Filling.pairDiscriminant_sq_le | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Filling.exists_lifts_linkDiscSq_le | New.Parameters.exists_isTightFrame_coprime | New.Filling.exists_isFillingData | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.norm_jet_jetSeries_le_one | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | New.Filling.card_reducedImage_besselU | A | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | New.Parameters.exists_isJetConjugation | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Spanning` | 2970 | 35 |  |  | 398 | 339 | 220 | 178 |  |  | 68 | 66 |  | 48 | 48 | 42 |  | 37 | 34 | 30 |  | 23 |  | 19 |  |  | 18 |  | 17 |  | 15 | 12 | 12 | 11 | 10 | 10 | 9 |  | 1271 |  |
| `UpperBound` | 1983 | 162 | 828 | 417 |  |  |  |  |  |  |  |  |  |  |  |  | 34 | 1 |  |  |  |  |  |  | 19 |  |  | 18 |  | 34 |  |  |  |  |  |  |  | 2 | 502 |  |
| `Congruences` | 1644 | 1644 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant` | 1027 | 1020 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `OneLift` | 751 | 750 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Derivatives` | 727 | 230 | 84 | 1 |  |  |  |  |  | 77 |  |  |  |  |  |  |  |  |  |  | 28 |  | 21 |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  | 8 | 160 | 100 |
| `Reduction` | 553 | 35 | 12 |  | 5 |  |  |  |  |  |  |  |  | 4 |  |  | 22 | 1 |  |  |  |  |  |  |  |  |  |  |  | 22 |  |  |  |  |  |  | 1 |  | 193 | 280 |
| `Appendix` | 296 | 11 |  |  |  |  | 2 |  | 177 |  |  |  | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 51 |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| C | 3887 | 144 | 8 | Congruences 1644、Determinant 1020、OneLift 750、Derivatives 230 |
| New.Data.exists_err_gaugeLe_compositeLift | 924 | 35 | 3 | UpperBound 828、Derivatives 84、Reduction 12 |
| シーソー恒等式 | 418 | 23 | 2 | UpperBound 417、Derivatives 1 |
| B | 403 | 31 | 2 | Spanning 398、Reduction 5 |
| New.Filling.enorm_amplitudeSum_mul_le | 339 | 19 | 1 | Spanning 339 |
| ベッセルの系 | 222 | 14 | 2 | Spanning 220、Appendix 2 |
| New.Filling.sum_termSize_mul_le | 178 | 14 | 1 | Spanning 178 |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 177 | 8 | 1 | Appendix 177 |
| New.Parameters.exists_hasNormalForm | 77 | 5 | 1 | Derivatives 77 |
| New.Data.exists_poincareAt_eq_poincareMap_comp | 68 | 4 | 1 | Spanning 68 |
| New.Filling.nonempty_linkSplitting | 66 | 7 | 1 | Spanning 66 |
| New.DiscreteSeries.IsSteep.exists_isStationary | 55 | 1 | 1 | Appendix 55 |
| New.Data.instIsAdmissibleEFilling | 52 | 7 | 2 | Spanning 48、Reduction 4 |
| New.Filling.sqrt_secondMoment_compl_besselS_le | 48 | 5 | 1 | Spanning 48 |
| New.Floors.Gauge.lintegral_le_of_shells | 42 | 5 | 1 | Spanning 42 |
| A | 40 | 10 | 2 | UpperBound 33、Reduction 7 |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | 39 | 6 | 3 | Spanning 37、Reduction 1、UpperBound 1 |
| New.Filling.lintegral_classCutoff_eq_unipotentCovolume | 34 | 1 | 1 | Spanning 34 |
| New.Filling.pairDiscriminant_sq_le | 30 | 2 | 1 | Spanning 30 |
| New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | 28 | 2 | 1 | Derivatives 28 |
| New.Filling.exists_lifts_linkDiscSq_le | 23 | 2 | 1 | Spanning 23 |
| New.Parameters.exists_isTightFrame_coprime | 21 | 1 | 1 | Derivatives 21 |
| New.Filling.exists_isFillingData | 19 | 2 | 1 | Spanning 19 |
| New.Parameters.norm_jet_le_of_isVacuumCombination | 19 | 1 | 1 | UpperBound 19 |
| New.Parameters.norm_jet_jetSeries_le_one | 18 | 4 | 1 | Derivatives 18 |
| New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | 18 | 3 | 1 | Spanning 18 |
| New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | 18 | 2 | 1 | UpperBound 18 |
| New.Filling.card_reducedImage_besselU | 17 | 1 | 1 | Spanning 17 |
| A | 16 | 4 | 2 | Reduction 15、UpperBound 1 |
| New.Floors.Gauge.lintegral_mul_invDepthWeight_le | 15 | 2 | 1 | Spanning 15 |
| New.Filling.isLatticeOfRank_and_pairDiscriminant_le | 12 | 4 | 1 | Spanning 12 |
| New.Filling.HasCellRank.finrank_linkedX₀_add_sub | 12 | 2 | 1 | Spanning 12 |
| New.Filling.isBoxPartitionOfUnity_reducedIndicator | 11 | 4 | 1 | Spanning 11 |
| New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | 10 | 3 | 1 | Spanning 10 |
| New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | 10 | 2 | 1 | Spanning 10 |
| New.Data.trace_heckeOnGood_eq | 10 | 3 | 2 | Spanning 9、Reduction 1 |
| New.Parameters.exists_isJetConjugation | 10 | 2 | 2 | Derivatives 8、UpperBound 2 |


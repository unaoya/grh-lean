# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### C：`New.Data.integral_forms_long`（4085）

- `New.Data.integral_forms_long` ［4085］ ｛Determinant.Twist.LongForms｝
  - `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` ［2886］ ｛Determinant.Twist.LongForms｝
    - `New.exists_isRegularFamily` ［1772］ ｛Congruences.FitTwistsExist｝
      - `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［1747］ ｛Congruences.FitTwistsExist｝
        - `New.Selmer.denominatorLe_clearingBound` → `New.Selmer.exists_operator_det_clearingBound` ［1063］ ｛Congruences.FirstOrder.DenominatorBound ×2｝
          - `New.Selmer.exists_operator_ellVal_le_liftValuationBound` ［1053］ ｛Congruences.FirstOrder.DenominatorBound｝
            - `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` ［1045］ ｛Congruences.FirstOrder.DenominatorBound｝
              - `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` ［988］ ｛Congruences.FirstOrder.DenominatorBound｝
                - `New.Selmer.exists_isCommonRibetElement_ellVal_le` → `New.Selmer.ribet_columns` ［716］ ｛Congruences.FirstOrder.DenominatorBound、Congruences.FirstOrder.RibetElement｝
                  - `New.Selmer.eventually_exists_inClass_sum_dualDefect_le` ［514］ ｛Congruences.FirstOrder.TraceRelations｝
                    - `New.Selmer.summand_defect_le_at_place` → `New.Selmer.normLength_dualDefect_le_of_isSummandClass` ［506］ ｛Congruences.LocalLoss.CrystallineDefect ×2｝
                      - `New.Selmer.normLength_dualDefect_le_of_crystallineSizes` ［160］ ｛Congruences.LocalLoss.CrystallineCocycles｝
                        - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows` ［62］ ｛Congruences.Lifting.CutExponentBounds｝
                          - `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap` → `New.Lift.KummerChart.PairingSide.exists_mem_pointsOver_ruleBound_le_of_isLongGap` → `New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty` → `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap` ［29］ ｛Congruences.Lifting.CutExponentBounds ×3、Congruences.Lifting.LongGap｝
                            - `New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap` ［14］ ｛Congruences.Lifting.LongGap｝
                              - `New.Lift.KummerChart.JumpLattice.exists_taylor_expansion_of_mem_stdOrdersPart` ［5］ ｛Congruences.Lifting.LongGap｝
                                - （小さい子 4、計 4 宣言）
                              - （小さい子 4、計 8 宣言）
                            - （小さい子 5、計 5 宣言）
                          - `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_next_le` → `New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_jumps_le` → `New.Lift.KummerChart.PairingSide.exists_p_pow_mul_z_pow_mem_liftIdeal_and_le` → `New.Lift.KummerChart.PairingSide.p_pow_mul_z_pow_div_mem_liftIdeal` → `New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_E_pow` → `New.Lift.KummerChart.exists_smul_frobE_eq_mul_and_zTau_mul_eq` ［14］ ｛Congruences.Lifting.CutExponentBounds ×2、Congruences.Lifting.CupProductBound ×4、Congruences.Lifting.ExponentLattices｝
                            - （小さい子 4、計 4 宣言）
                          - （小さい子 15、計 18 宣言）
                        - `New.Selmer.normLength_dualDefect_le_of_noMultipleNear` → `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le` → `New.Lift.KummerChart.dualDefect_le_of_few_low_weights` ［52］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds ×2｝
                          - `New.Lift.KummerChart.PairingSide.scaledCupLattice_spec` ［37］ ｛Congruences.Lifting.FewLowJumps｝
                            - `New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le` ［29］ ｛Congruences.Lifting.FewLowJumps ×2｝
                              - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le` ［16］ ｛Congruences.Lifting.FewLowJumps｝
                                - `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_le_sum_cost` → `New.Lift.KummerChart.PairingSide.relLength_deepConstants_raiseOrder_le` → `New.Lift.KummerChart.PairingSide.exists_sum_smul_sub_mem_deepElements` ［10］ ｛Congruences.Lifting.FewLowJumps ×4｝
                                  - （小さい子 1、計 4 宣言）
                                - （小さい子 3、計 5 宣言）
                              - `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup` ［5］ ｛Congruences.Lifting.HodgeExpansion｝
                                - （小さい子 3、計 4 宣言）
                              - （小さい子 4、計 6 宣言）
                            - （小さい子 5、計 7 宣言）
                          - （小さい子 8、計 8 宣言）
                        - `New.Selmer.LettersReadThick.hasCupExponent_of_le` → `New.Lift.KummerChart.hasCupExponent_sparse_thick` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick` ［10］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.CutExponentBounds｝
                          - （小さい子 6、計 6 宣言）
                        - `New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le` → `New.Lift.KummerChart.hasCupExponent_any_pattern` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern` ［8］ ｛Congruences.LocalLoss.CrystallineCocycles、Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.CutExponentBounds｝
                          - （小さい子 4、計 5 宣言）
                        - （小さい子 25、計 27 宣言）
                      - `New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` → `New.Lift.hasCupExponent_of_isTameType` ［44］ ｛Congruences.LocalLoss.CrystallineDefect、Congruences.Lifting.CupOrthogonalityBounds｝
                        - `New.Lift.TameChart.killsCokernel_of_isKilledBy` ［12］ ｛Congruences.Lifting.TameCharts｝
                          - `New.Lift.TameChart.aeval_tameMultiplier_pow_mul_mem_liftIdeal` ［7］ ｛Congruences.Lifting.TameCharts｝
                            - （小さい子 3、計 6 宣言）
                          - （小さい子 3、計 4 宣言）
                        - `New.Lift.exists_tameChart_e_eq_lcm` → `New.Lift.exists_tameChart` ［12］ ｛Congruences.Lifting.CupOrthogonalityBounds、Congruences.Lifting.TameCharts｝
                          - （小さい子 9、計 10 宣言）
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
                    - （小さい子 6、計 7 宣言）
                  - `New.Selmer.exists_isCommonRibetElement_addVal_le` ［117］ ｛Congruences.FirstOrder.RibetLemma｝
                    - `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det` ［25］ ｛Congruences.FirstOrder.RibetLemma｝
                      - `New.Selmer.exists_ribet_element_of_tied_rows` ［15］ ｛Congruences.FirstOrder.RibetMethod｝
                        - `New.Selmer.exists_ribet_polynomial` ［6］ ｛Congruences.FirstOrder.RibetMethod｝
                          - （小さい子 2、計 5 宣言）
                        - （小さい子 8、計 8 宣言）
                      - `New.Selmer.exists_mulVec_eq_add_mul_of_mem_tiedRows` → `New.Selmer.tieIdeal_le` ［8］ ｛Congruences.FirstOrder.RibetLemma、Congruences.FirstOrder.RibetMatrices｝
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 1、計 1 宣言）
                    - `New.Selmer.nonempty_characterRows` ［25］ ｛Congruences.FirstOrder.RibetMatrices｝
                      - `New.Selmer.exists_mem_fittingIdeal_character` ［6］ ｛Congruences.FirstOrder.RibetMatrices｝
                        - （小さい子 3、計 5 宣言）
                      - （小さい子 9、計 18 宣言）
                    - `New.Selmer.exists_tiedRows_addVal_det_le` ［6］ ｛Congruences.FirstOrder.RibetMatrices｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 50、計 60 宣言）
                  - `New.Selmer.mainLatticeSelmerBound_spec` ［18］ ｛Congruences.FirstOrder.RibetElement｝
                    - `New.Selmer.crystallineColength_le_sum_dualDefect` → `New.Selmer.relLength_ribetCocycles_le` → `New.Selmer.relLength_le_of_comesFromClass` ［11］ ｛Congruences.FirstOrder.TraceRelations、Congruences.LocalLoss.TateDualBound ×2｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 3、計 6 宣言）
                  - `New.Selmer.hasTriangleCost_of_isCharacterCocycle` → `New.Selmer.hasTriangleCost_tateTwist` ［8］ ｛Congruences.FirstOrder.TraceRelations、Congruences.FirstOrder.TateTwistCocycles｝
                    - （小さい子 5、計 6 宣言）
                  - `New.Selmer.eventually_exists_twistedLattice_and_block_lattices` ［7］ ｛Congruences.FirstOrder.RibetElement｝
                    - （小さい子 3、計 6 宣言）
                  - （小さい子 44、計 50 宣言）
                - `New.Selmer.exists_taylorWilesPlaces_hasRootChain` ［128］ ｛Congruences.FirstOrder.DenominatorBound｝
                  - `New.Selmer.exists_isPrimeTriangle` ［112］ ｛Congruences.FirstOrder.TrianglePrimes｝
                    - `New.Selmer.TriangleEntry.exists_forall_mayFollow` ［28］ ｛Congruences.FirstOrder.TrianglePrimes｝
                      - `New.Selmer.TriangleEntry.exists_mayFollow` ［22］ ｛Congruences.FirstOrder.TrianglePrimes｝
                        - `New.Selmer.exists_isKummerMap_notMem_span` → `New.Selmer.exists_card_lt_finrank_kummerReductions` ［9］ ｛Congruences.FirstOrder.TrianglePrimes、Congruences.FirstOrder.KummerMaps｝
                          - （小さい子 5、計 6 宣言）
                        - `New.Selmer.exists_separating_element` ［7］ ｛Congruences.FirstOrder.TrianglePrimes｝
                          - （小さい子 4、計 6 宣言）
                        - （小さい子 3、計 5 宣言）
                      - （小さい子 5、計 5 宣言）
                    - `New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow` ［14］ ｛Congruences.FirstOrder.TrianglePrimes｝
                      - `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` → `New.Selmer.IsKummerMap.sum_eq_zero` ［8］ ｛Congruences.FirstOrder.KummerMaps ×2｝
                        - （小さい子 3、計 4 宣言）
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 63、計 69 宣言）
                  - `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` ［14］ ｛Congruences.FirstOrder.DenominatorBound｝
                    - `New.Selmer.eventually_exists_hasRootChain` ［8］ ｛Congruences.FirstOrder.HeckeStrings｝
                      - （小さい子 5、計 7 宣言）
                    - （小さい子 4、計 5 宣言）
                  - （小さい子 1、計 1 宣言）
                - `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms` ［123］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                  - `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms` ［112］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                    - `New.Patching.BaseLevel.exists_deformed_norm_family` ［99］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                      - `New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob` ［77］ ｛Congruences.FirstOrder.AuxiliaryPrimeTie｝
                        - `New.Patching.TaylorWilesPlaces.LocalChoice.transfer_indLine` → `New.Patching.transfer_comp_firstEntry` → `New.Patching.transfer_firstEntry` ［7］ ｛Congruences.FirstOrder.TiedTraces、Congruences.FirstOrder.OnePrime ×2｝
                          - （小さい子 2、計 4 宣言）
                        - `New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace` ［5］ ｛Congruences.FirstOrder.TiedTraces｝
                          - （小さい子 2、計 4 宣言）
                        - （小さい子 53、計 64 宣言）
                      - `New.Patching.normFamilyCoefficients_spec` ［6］ ｛Congruences.FirstOrder.OnePrime｝
                        - （小さい子 4、計 5 宣言）
                      - （小さい子 11、計 15 宣言）
                    - （小さい子 10、計 12 宣言）
                  - （小さい子 9、計 10 宣言）
                - （小さい子 15、計 20 宣言）
              - `New.Selmer.baseLevelOfLabels_spec` ［25］ ｛Congruences.GaloisRepresentations.BaseLevelOfLabel｝
                - `New.Selmer.IsFormOfType.isRepOfType_normalisedRep` ［9］ ｛Congruences.GaloisRepresentations.BaseLevelOfLabel｝
                  - （小さい子 7、計 8 宣言）
                - （小さい子 12、計 15 宣言）
              - `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts` ［6］ ｛Congruences.FirstOrder.DenominatorBound｝
                - （小さい子 2、計 5 宣言）
              - （小さい子 21、計 25 宣言）
            - （小さい子 5、計 7 宣言）
          - （小さい子 6、計 8 宣言）
        - `New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` → `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` ［490］ ｛Congruences.FitTwistsExist、Congruences.Selmer.TwistingTheorem｝
          - `New.Selmer.exists_anticyclotomic_twist` ［338］ ｛Congruences.Selmer.GeneralTheorem｝
            - `New.Selmer.exists_twistPolynomials` ［263］ ｛Congruences.Selmer.Line｝
              - `New.Selmer.exists_isTiedPrimes_card_le_and_length_le` ［129］ ｛Congruences.Selmer.Descent｝
                - `New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le` ［110］ ｛Congruences.Selmer.Descent｝
                  - `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le` ［86］ ｛Congruences.Selmer.Descent｝
                    - `New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit` ［77］ ｛Congruences.Selmer.Descent｝
                      - `New.Selmer.SelmerDatum.length_dualSelmer_le` ［37］ ｛Congruences.Selmer.Mirror｝
                        - `New.Selmer.SelmerDatum.mirrorForm_eq_zero` ［19］ ｛Congruences.Selmer.Mirror｝
                          - `New.Selmer.SelmerDatum.mirrorForm_add_swap_eq_zero` → `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero` ［14］ ｛Congruences.Selmer.Mirror ×2｝
                            - `New.Selmer.SelmerDatum.dualSelmer_frob_add_conj_frob_eq_zero` ［5］ ｛Congruences.Selmer.Mirror｝
                              - （小さい子 4、計 4 宣言）
                            - （小さい子 5、計 7 宣言）
                          - （小さい子 4、計 4 宣言）
                        - `New.Selmer.SelmerDatum.span_image_sahGroup_eq_top` ［5］ ｛Congruences.Selmer.SelmerData｝
                          - （小さい子 2、計 4 宣言）
                        - （小さい子 11、計 12 宣言）
                      - `New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` → `New.Selmer.SelmerDatum.exists_sum_length_localCocycles_tied_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placeOver_le` → `New.Selmer.SelmerDatum.sum_length_localCocycles_placesDividing_le` ［12］ ｛Congruences.Selmer.Count ×4｝
                        - （小さい子 2、計 4 宣言）
                      - （小さい子 23、計 27 宣言）
                    - `New.Selmer.selmerAnnihilatingExponent_spec` ［6］ ｛Congruences.Selmer.Descent｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 2、計 2 宣言）
                  - `New.Selmer.exists_slope_totalTiedLength_lt` ［8］ ｛Congruences.Selmer.Descent｝
                    - （小さい子 6、計 7 宣言）
                  - `New.Selmer.IsTiedPrimes.insert_of_isNewAuxiliaryPrime` ［5］ ｛Congruences.Selmer.SelmerData｝
                    - （小さい子 4、計 4 宣言）
                  - （小さい子 10、計 10 宣言）
                - `New.Selmer.exists_isAuxPrimeDataAt` → `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots` ［8］ ｛Congruences.Selmer.AuxiliaryPrimes ×2｝
                  - （小さい子 5、計 5 宣言）
                - （小さい子 9、計 10 宣言）
              - `New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes` ［103］ ｛Congruences.Selmer.Line｝
                - `New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le` ［32］ ｛Congruences.Selmer.Line｝
                  - `New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd` ［27］ ｛Congruences.Selmer.Line｝
                    - `New.Selmer.exists_sharp_polynomial` ［22］ ｛Congruences.Selmer.OneSystem｝
                      - `New.Selmer.selmerAtPointMinors_spec` → `New.Selmer.selmerAtPointMatrix_spec` → `New.Selmer.selmerRelationMatrix_spec` ［9］ ｛Congruences.Selmer.OneSystem ×3｝
                        - （小さい子 3、計 4 宣言）
                      - （小さい子 9、計 12 宣言）
                    - （小さい子 3、計 4 宣言）
                  - （小さい子 3、計 4 宣言）
                - `New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le` ［30］ ｛Congruences.Selmer.StickelbergerLine｝
                  - `New.Selmer.StickelbergerSystem.ellVal_one_element_singleton_le` → `New.Selmer.ellVal_eulerFactor_le` → `New.Selmer.ellVal_one_sub_mul_one_sub_inv_le` ［8］ ｛Congruences.Selmer.StickelbergerLine ×3｝
                    - （小さい子 3、計 4 宣言）
                  - `New.Selmer.StickelbergerSystem.congruence_lineChar_element` ［7］ ｛Congruences.Selmer.StickelbergerLine｝
                    - （小さい子 4、計 6 宣言）
                  - （小さい子 13、計 14 宣言）
                - `New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine` → `New.Selmer.IsTiedPrimes.frob_sub_one_smul_eq` → `New.Selmer.sub_one_smul_eq_of_isAuxPrimeDataAt` → `New.Selmer.sub_one_smul_eq_of_tame` ［17］ ｛Congruences.Selmer.Untied ×5｝
                  - （小さい子 4、計 6 宣言）
                - `New.Selmer.SelmerDatum.twistedLengthLe_pointChar` ［5］ ｛Congruences.Selmer.Line｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 13、計 18 宣言）
              - （小さい子 30、計 30 宣言）
            - `New.Selmer.exists_rootsOfUnity_ellVal_eval_le` → `New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add` ［32］ ｛Congruences.Selmer.GeneralTheorem、Congruences.Selmer.RootsOfUnity｝
              - `New.Selmer.exists_ellVal_eval_piecewise_le_add` → `New.Selmer.exists_ellVal_eval_update_le_add` ［23］ ｛Congruences.Selmer.RootsOfUnity ×2｝
                - `New.Selmer.exists_rootOfUnity_atSparseRadius` ［12］ ｛Congruences.Selmer.RootsOfUnity｝
                  - `New.Selmer.sparseRadiusExponent_spec` ［5］ ｛Congruences.Selmer.RootsOfUnity｝
                    - （小さい子 1、計 4 宣言）
                  - （小さい子 4、計 6 宣言）
                - （小さい子 9、計 9 宣言）
              - （小さい子 5、計 6 宣言）
            - `New.Selmer.TwistPolynomials.isSmallTwist_twist` ［14］ ｛Congruences.Selmer.GeneralTheorem｝
              - （小さい子 7、計 13 宣言）
            - （小さい子 25、計 28 宣言）
          - `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` → `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` ［53］ ｛Congruences.Selmer.LValueSystems ×2｝
            - `New.Data.CriticalPair.criticalTwistMeasure_spec` ［28］ ｛Congruences.Selmer.ClassSums｝
              - `New.Data.CriticalPair.isTwistMeasure_detPeriodMeasure` ［14］ ｛Congruences.Selmer.ClassSums｝
                - `New.Data.CriticalPair.detPeriod_mul_upsilonU1_insert` → `New.Rows.detPeriod_insert` ［7］ ｛Congruences.Selmer.ClassSums、OneLift.HeckeValues.PeriodAtOne｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 4、計 6 宣言）
              - `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` ［12］ ｛Congruences.Selmer.ClassSums｝
                - `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` ［7］ ｛OneLift.HeckeValues.AlgebraicPartIntegrality｝
                  - （小さい子 5、計 6 宣言）
                - （小さい子 1、計 4 宣言）
              - （小さい子 1、計 1 宣言）
            - （小さい子 14、計 21 宣言）
          - `New.Selmer.exists_selmerData_isTorsionLevel` → `New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum` ［24］ ｛Congruences.Selmer.TwistingTheorem、Congruences.Selmer.MainSummands｝
            - `New.Selmer.IsMainSummandLike.normLength_congruenceTerm_le` → `New.Selmer.congruenceTerm_le` ［7］ ｛Congruences.Selmer.MainSummands、Congruences.Selmer.SelmerData｝
              - （小さい子 4、計 4 宣言）
            - `New.Selmer.IsMainSummandLike.normLength_placeTerms_add_firstPrimeTerms_le` ［6］ ｛Congruences.Selmer.MainSummands｝
              - （小さい子 4、計 5 宣言）
            - （小さい子 5、計 9 宣言）
          - （小さい子 67、計 72 宣言）
        - `New.Selmer.mainSummandRep_spec` → `New.Selmer.IsRepOfType.isMainSummandLike_twistByChar` → `New.Selmer.IsRepOfType.isMainSummandLike` ［27］ ｛Congruences.GaloisRepresentations.RowsFromEigensystems ×2、Congruences.GaloisRepresentations.RowsAndColumnsFromLabels｝
          - `New.Selmer.IsLiftSetting.commonRootExponent_spec` → `New.Selmer.IsLiftSetting.commonRootExponent_primitive_spec` ［7］ ｛Congruences.GaloisRepresentations.RowsAndColumnsFromLabels ×2｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 13、計 14 宣言）
        - `New.Selmer.DenominatorLe.norm_inner_starProjection_le` → `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［10］ ｛OneLift.HeckeValues.CentralAction ×3｝
          - （小さい子 5、計 6 宣言）
        - `New.Selmer.exists_isMainSummand_descentPair` ［8］ ｛Congruences.GaloisRepresentations.RowsFromEigensystems｝
          - （小さい子 3、計 7 宣言）
        - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForms_inf_eigenPart_eq_bot_of_eq_bot` ［7］ ｛Congruences.FitTwistsExist ×2、Spanning.Multiplicities.EqualMultiplicities｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 119、計 141 宣言）
      - `New.Selmer.sum_clearingBound_add_padicValNat_le` ［9］ ｛Congruences.FitTwistsExist｝
        - （小さい子 3、計 8 宣言）
      - （小さい子 14、計 15 宣言）
    - `New.Data.heightLe_liftDeterminant_ratio` ［866］ ｛OneLift.LiftVolumeHeight｝
      - `New.Data.heightLe_inv_heckeValueProd_div` ［315］ ｛OneLift.HeckeValues.TwistedValueHeights｝
        - `New.Data.heightLe_inv_ratio` ［303］ ｛OneLift.HeckeValues.TwistedValueHeights｝
          - `New.Data.exists_isTestForm_le_norm_inner_trivialLift` ［271］ ｛OneLift.HeckeValues.TwistedValueHeights｝
            - `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` ［222］ ｛Derivatives.Sharpness.BoundAttained｝
              - `New.Data.leastValLE_twelve` ［174］ ｛Derivatives.Sharpness.Cases｝
                - `New.CMLattice.leastValLE_six_of_isCouplingFamily` ［43］ ｛Derivatives.Sharpness.Couplings｝
                  - `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily` ［38］ ｛Derivatives.Sharpness.Couplings｝
                    - `New.IsCouplingFamily.norm_coeff_pairExponent` ［26］ ｛Derivatives.Sharpness.Couplings｝
                      - `New.IsCouplingFamily.norm_coeff_powerDegree` → `New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` ［15］ ｛Derivatives.Sharpness.Couplings ×2｝
                        - `New.residue_coeff_pderiv_couplingSum_eq` ［6］ ｛Derivatives.Divisibility.NormalForm｝
                          - （小さい子 2、計 5 宣言）
                        - （小さい子 5、計 6 宣言）
                      - `New.exists_jet_prod_copySubst_couplingSubst` ［8］ ｛Derivatives.Sharpness.Couplings｝
                        - （小さい子 4、計 7 宣言）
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
                - `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one` ［6］ ｛Derivatives.Sharpness.LeastValuation｝
                  - （小さい子 5、計 5 宣言）
                - `New.CMLattice.leastValLE_of_copySubst` ［5］ ｛Derivatives.Sharpness.LeastValuation｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 41、計 45 宣言）
              - `New.Data.levelFrame_spec` ［17］ ｛Derivatives.Vacuum.ShortVectors｝
                - `New.Data.shortPairedOrbit_spec` → `New.Data.le_b_of_eq_dualResolutionFactor` ［9］ ｛Derivatives.Vacuum.ShortVectors ×2｝
                  - （小さい子 4、計 7 宣言）
                - `New.Parameters.unitLinearVector_spec` ［5］ ｛Derivatives.Vacuum.ShortVectors｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 2、計 2 宣言）
              - `New.Data.exists_le_norm_coeff_indicatorDatum` ［9］ ｛Derivatives.Sharpness.BoundAttained｝
                - （小さい子 7、計 8 宣言）
              - （小さい子 20、計 21 宣言）
            - `New.Data.monomialKernelTestForm_spec` ［22］ ｛OneLift.HeckeValues.TwistedValueHeights｝
              - `New.Data.isTestForm_trivialLiftClassSum_pointForm` ［7］ ｛OneLift.HeckeValues.TwistedValueHeights｝
                - （小さい子 3、計 6 宣言）
              - `New.Data.inner_pointForm_kernelForm` ［7］ ｛OneLift.HeckeValues.TwistedValueHeights｝
                - （小さい子 3、計 6 宣言）
              - （小さい子 5、計 7 宣言）
            - （小さい子 22、計 26 宣言）
          - `New.Data.heightLe_norm_trivialLift_sq` → `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` ［17］ ｛OneLift.HeckeValues.AlgebraicPartSize ×2｝
            - `New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` → `New.LValueData.map_trivialLift` ［9］ ｛OneLift.HeckeValues.AlgebraicPartSize、OneLift.HeckeValues.CharacterLift｝
              - （小さい子 4、計 5 宣言）
            - （小さい子 4、計 4 宣言）
          - （小さい子 13、計 14 宣言）
        - （小さい子 8、計 11 宣言）
      - `New.Data.isComparisonOperator_comparisonOp` ［232］ ｛OneLift.LiftVolumeHeight｝
        - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` ［89］ ｛OneLift.ComparisonOperator.GluingMaps、OneLift.ComparisonOperator.ProductsSpan｝
          - `New.Data.exists_choiceFn_approx` ［39］ ｛OneLift.ComparisonOperator.ProductsSpan｝
            - `New.Data.averagedKernelDatum_error_le` → `New.Rows.averagedKernelDatum_spec` ［14］ ｛OneLift.ComparisonOperator.ProductsSpan、OneLift.ComparisonOperator.ThetaKernelEstimates｝
              - （小さい子 5、計 9 宣言）
            - （小さい子 18、計 24 宣言）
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
        - `New.Data.comparisonOp_mem_integralForms` → `New.Rows.glue_mem_integralForms` ［7］ ｛OneLift.LiftVolumeHeight、OneLift.ComparisonOperator.GluingMaps｝
          - （小さい子 2、計 5 宣言）
        - `New.Data.coe_adjoint_singleLift` ［5］ ｛Determinant.Norms.AdjointThetaLift｝
          - （小さい子 2、計 4 宣言）
        - `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` ［5］ ｛OneLift.ComparisonOperator.ThreeExchanges｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 52、計 61 宣言）
      - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` → `New.Rows.descentsVanish_hyperbolicSum` ［118］ ｛OneLift.FalseLifts.PeriodsOfFalseLifts ×4｝
        - `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［96］ ｛OneLift.FalseLifts.BottomOfTower｝
          - `New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［36］ ｛OneLift.FalseLifts.BottomOfTower｝
            - `New.DescentPair.eq_smul_translatedBlockFn` → `New.DescentPair.exists_leftMul_eq_of_translatedBlockFn_ne_zero` ［9］ ｛OneLift.FalseLifts.BottomOfTower ×2｝
              - （小さい子 7、計 7 宣言）
            - （小さい子 18、計 26 宣言）
          - `New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［30］ ｛OneLift.FalseLifts.BottomOfTower｝
            - `New.DescentPair.exists_leftMul_eq_and_blockAction_eq` ［10］ ｛OneLift.FalseLifts.BottomOfTower｝
              - （小さい子 9、計 9 宣言）
            - `New.DescentPair.sum_blockAction_eq_zero` ［7］ ｛OneLift.FalseLifts.BottomOfTower｝
              - （小さい子 4、計 6 宣言）
            - `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio` ［5］ ｛OneLift.FalseLifts.BottomOfTower｝
              - （小さい子 4、計 4 宣言）
            - （小さい子 7、計 7 宣言）
          - （小さい子 26、計 29 宣言）
        - `New.SiegelWeil.descentsVanish_add_planes` ［15］ ｛OneLift.FalseLifts.HyperbolicPlaneStep｝
          - `New.SiegelWeil.DescentsVanish.bddAbove_lift` → `New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le` ［7］ ｛OneLift.FalseLifts.HyperbolicPlaneStep ×2｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 3、計 7 宣言）
        - （小さい子 1、計 1 宣言）
      - `New.Data.exists_isIntegralAndSmall_leftSideSeries` ［30］ ｛OneLift.ComparisonOperator.FirstFactors｝
        - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛OneLift.ComparisonOperator.FirstFactors｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 18、計 22 宣言）
      - `New.Data.hasWeightNormSqLeIf_stackedDetProd` ［16］ ｛OneLift.ComparisonOperator.LineCoordinates｝
        - `New.Data.hasWeightNormSqLeIf_stackedDet` ［9］ ｛OneLift.ComparisonOperator.LineCoordinates｝
          - （小さい子 5、計 8 宣言）
        - `New.HasWeightNormSqLeIf.prod` ［6］ ｛OneLift.ComparisonOperator.LineCoordinates｝
          - （小さい子 5、計 5 宣言）
      - `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` → `New.Data.normSqAt_starProjection_range_goodLift_le` → `New.DescentPair.normSqAt_starProjection_le` ［16］ ｛OneLift.LiftVolumeHeight ×2、OneLift.TestedForms｝
        - （小さい子 5、計 7 宣言）
      - `New.Rows.DividedSplitting.exists_isGlued` ［13］ ｛OneLift.ComparisonOperator.GluedLattices｝
        - （小さい子 10、計 12 宣言）
      - `New.Rows.splittingV` ［6］ ｛OneLift.ComparisonOperator.GluingMaps｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 108、計 119 宣言）
    - `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel` → `New.Rows.exists_stdClassSum_eq_mul_integral_modKernel` → `New.Rows.standardMatchedPolynomial_classSum` ［21］ ｛Determinant.Exchange.ExplicitMatching ×3｝
      - `New.Rows.standardMatchedPolynomial_spec` ［12］ ｛Determinant.Exchange.ExplicitMatching｝
        - （小さい子 6、計 11 宣言）
      - （小さい子 4、計 4 宣言）
    - `New.LValueData.inner_trivialLift_self_eq_L` ［16］ ｛OneLift.HeckeValues.CharacterLiftNorm｝
      - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛OneLift.HeckeValues.CharacterLiftNorm｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Rows.modKernelScale_spec` ［11］ ｛UpperBound.Kernels.DefiniteKernelSize｝
      - `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` ［6］ ｛UpperBound.Kernels.DefiniteKernelSize｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 3、計 4 宣言）
    - `New.Data.CriticalPair.trivialLift_apply` → `New.Data.CriticalPair.smul_kernelForm_apply` → `New.DescentPair.blockDatum_eq_sum_modDatum` ［9］ ｛OneLift.HeckeValues.AlgebraicPartIntegrality ×2、UpperBound.Objects.AuxiliaryPair｝
      - （小さい子 4、計 6 宣言）
    - `New.Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one` ［6］ ｛OneLift.ComparisonOperator.ThreeExchanges｝
      - （小さい子 2、計 5 宣言）
    - `New.DescentPair.chosenGLRep` ［5］ ｛UpperBound.Objects.AuxiliaryPair｝
      - （小さい子 3、計 4 宣言）
    - `New.Data.heckeOperator` ［5］ ｛Spanning.Multiplicities.HeckeEigensystems｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 151、計 174 宣言）
  - `New.Data.exists_span_isAuxiliaryForm_eq_top` → `New.Data.exists_span_short_lifts_eq_top` ［475］ ｛Determinant.Twist.LongForms、Determinant.AuxiliaryForms.SpanningForms｝
    - `New.Data.exists_lowerChain_integral_and_weylNormSq_le` ［451］ ｛Determinant.AuxiliaryForms.SpanningForms｝
      - `New.Data.exists_dualPairing_eq_mul_lastPathPeriod` → `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod` ［311］ ｛Determinant.AuxiliaryForms.SpanningForms ×2｝
        - `New.Data.exists_transfersPeriods_first_last` ［153］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
          - `New.Data.exists_transfersPeriods_of_turn` ［123］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
            - `New.Data.exists_transfersPeriods_diagonal` ［31］ ｛Determinant.AuxiliaryForms.DiagonalTurns｝
              - （小さい子 24、計 30 宣言）
            - `New.Data.Corner.IsTurn.isPathDatum_turned` ［28］ ｛Determinant.AuxiliaryForms.Turns｝
              - `New.Data.Corner.IsTurn.turned_tupleAction` ［8］ ｛Determinant.AuxiliaryForms.Turns｝
                - （小さい子 7、計 7 宣言）
              - `New.Data.Corner.IsTurn.areMatched_columnFourier` ［5］ ｛Determinant.AuxiliaryForms.Turns｝
                - （小さい子 2、計 4 宣言）
              - （小さい子 10、計 14 宣言）
            - `New.Data.exists_transfersPeriods_off_diagonal` ［9］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 6、計 8 宣言）
            - `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower` ［6］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 4、計 5 宣言）
            - `New.Data.Corner.IsTurn.sum_eq_of_squareLaw` ［5］ ｛Determinant.AuxiliaryForms.Turns｝
              - （小さい子 4、計 4 宣言）
            - （小さい子 43、計 43 宣言）
          - `New.TwoGridPath.turn_induction` ［14］ ｛Determinant.AuxiliaryForms.GridPaths｝
            - （小さい子 9、計 13 宣言）
          - （小さい子 11、計 15 宣言）
        - `New.Data.exists_isFlatRestriction_range_eq_top` → `New.Data.exists_forall_diagonalPeriodForm_ne_zero` → `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms` ［67］ ｛Determinant.AuxiliaryForms.FirstPath ×2、Determinant.AuxiliaryForms.DeepLevelVanishing｝
          - `New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［41］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing ×2｝
            - `New.Exchange.norm_le_half_of_le_firstMinimum` ［31］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing｝
              - `New.Exchange.norm_realConv_translatedCoeff_le` ［25］ ｛Determinant.AuxiliaryForms.DeepLevelVanishing｝
                - `New.Exchange.norm_poincare_period_sub_le` ［20］ ｛Determinant.AuxiliaryForms.DeepLevelPoincarePeriod｝
                  - （小さい子 13、計 19 宣言）
                - （小さい子 4、計 4 宣言）
              - （小さい子 5、計 5 宣言）
            - （小さい子 5、計 8 宣言）
          - `New.DiscreteSeries.IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` ［13］ ｛Appendix.DiscreteSeries.PositionGroup｝
            - `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` ［8］ ｛Appendix.DiscreteSeries.PositionGroup｝
              - （小さい子 7、計 7 宣言）
            - （小さい子 4、計 4 宣言）
          - （小さい子 10、計 10 宣言）
        - `New.Data.IsFlatRestriction.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［14］ ｛Determinant.AuxiliaryForms.FirstPath、Determinant.AuxiliaryForms.GridFirstColumns｝
          - `New.Data.pairing_transposedChain_eq_sum` ［6］ ｛Determinant.AuxiliaryForms.GridFirstColumns｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 3、計 5 宣言）
        - `New.Data.isPathDatum_firstPathDatum` ［10］ ｛Determinant.AuxiliaryForms.GridFirstColumns｝
          - （小さい子 5、計 9 宣言）
        - （小さい子 54、計 64 宣言）
      - `New.Data.lastPathPeriodTermCount_spec` ［13］ ｛Determinant.AuxiliaryForms.LastPath｝
        - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛Determinant.AuxiliaryForms.LastPath｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 5、計 7 宣言）
      - `New.Data.gridParam_interlace` ［9］ ｛UpperBound.Objects.Parameters｝
        - （小さい子 8、計 8 宣言）
      - `New.Exchange.exists_isBranchingPairing` ［8］ ｛Determinant.AuxiliaryForms.LastPath｝
        - （小さい子 6、計 7 宣言）
      - `New.GridPath` ［7］ ｛Determinant.AuxiliaryForms.GridPaths｝
        - （小さい子 5、計 6 宣言）
      - `New.Data.lastPathPeriodDenominator_spec` → `New.Data.lastPathPairingDenominator_spec` ［7］ ｛Determinant.AuxiliaryForms.SpanningForms ×2｝
        - （小さい子 2、計 4 宣言）
      - `New.Data.norm_lastPathPeriod_le` ［6］ ｛Determinant.AuxiliaryForms.SpanningForms｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 87、計 89 宣言）
    - （小さい子 18、計 22 宣言）
  - `New.Exchange.exchange_identity` → `New.Exchange.exchange_theorem` ［227］ ｛Determinant.Exchange.TheoremForPartners ×2｝
    - `New.Exchange.exchange_of_matches` ［68］ ｛Determinant.Exchange.TheoremForPartners｝
      - `New.Exchange.exists_rowColExchangeIdentity_of_even_rank` ［57］ ｛Determinant.Exchange.TheoremForPartners｝
        - `New.Exchange.exists_rowColExchangeIdentity_sum` ［40］ ｛Determinant.Exchange.RealVectors｝
          - `New.Exchange.IsWittBump.isPeriodIdentity` ［11］ ｛Determinant.Exchange.RealVectors｝
            - （小さい子 7、計 10 宣言）
          - （小さい子 21、計 28 宣言）
        - `New.Exchange.exists_rowColExchangeIdentity_removing_planes` → `New.Exchange.exists_rowColExchangeIdentity_removing_plane` → `New.Exchange.removePlaneVector_spec` → `New.Exchange.RowColExchangeIdentity.of_planeConstantTerm_eq` ［13］ ｛Determinant.Exchange.RemovingPlanes ×4｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 3、計 3 宣言）
      - `New.Exchange.exists_mul_thetaSmall_adjointDatum_eq_mul_integral` ［5］ ｛Determinant.Exchange.TheoremForPartners｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 5、計 5 宣言）
    - `New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity` ［55］ ｛Determinant.Exchange.LargeTriple｝
      - `New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity` ［45］ ｛Determinant.Exchange.LargeTriple｝
        - `New.Exchange.centreCoeff_eq_zero_of_not_representedBy` → `New.Exchange.exists_isometry_fock_functional_eq_zero` ［17］ ｛Determinant.Exchange.NegativeIndices ×2｝
          - `New.Exchange.eq_zero_of_stabilizer_fixes_polyVector` → `New.Exchange.eval_eq_zero_of_rotation_fixed` ［8］ ｛Determinant.Exchange.NegativeIndices ×2｝
            - （小さい子 5、計 5 宣言）
          - （小さい子 4、計 4 宣言）
        - `New.Exchange.exists_integral_thetaTerm_eq_of_periods` ［13］ ｛Determinant.Exchange.LargeTriple｝
          - （小さい子 12、計 12 宣言）
        - `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero` ［5］ ｛Determinant.Exchange.LargeTriple｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 9、計 9 宣言）
      - `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched` ［8］ ｛Determinant.Exchange.StableSpacesStandardData｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Exchange.exists_equalRankThetaRatio_eq_const` ［42］ ｛Determinant.Exchange.TheoremForPartners｝
      - `New.Exchange.exists_thetaLarge_cone_eq_mul` ［23］ ｛Determinant.Exchange.ConeImage｝
        - `New.Exchange.exists_coneIntegrand_eq_smul` → `New.Exchange.exists_hasPosMellinTransform_mulVec_eq_smul` ［14］ ｛Determinant.Exchange.ConeImage ×2｝
          - `New.Exchange.hasPosMellinTransform_comp_conePoint` ［5］ ｛Determinant.Exchange.ConeImage｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 4、計 4 宣言）
        - （小さい子 8、計 8 宣言）
      - `New.Exchange.exists_equalRankThetaRatio_const_ne_zero` ［14］ ｛Determinant.Exchange.TheoremForPartners｝
        - `New.Exchange.exists_equalRankThetaRatio_ne_zero` ［9］ ｛Determinant.Exchange.TheoremForPartners｝
          - （小さい子 3、計 8 宣言）
        - （小さい子 1、計 4 宣言）
      - （小さい子 3、計 4 宣言）
    - `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul` ［17］ ｛Determinant.Exchange.EquivariantDifference｝
      - `New.Exchange.exists_linear_thetaLarge` ［7］ ｛Determinant.Exchange.EquivariantDifference｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 8、計 9 宣言）
    - `New.AreMatched.mem_sameSectionPairs` ［8］ ｛Determinant.Exchange.MatchingPartners｝
      - （小さい子 6、計 7 宣言）
    - （小さい子 29、計 35 宣言）
  - `New.Data.heightLe_chainDeterminant_one_div` ［96］ ｛Determinant.Twist.LongForms｝
    - `New.Data.exists_chainDeterminant_one_div_eq` → `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` → `New.Data.exists_div_chainDeterminant_one_eq` → `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［90］ ｛Determinant.Twist.LongForms、Determinant.Chain.NormOfChain ×3｝
      - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［33］ ｛Determinant.Chain.NormOfChain ×2｝
        - `New.Data.exists_inner_weightedChain_eq` → `New.Exchange.IsTriangle.exists_inner_weightedChain_eq` ［16］ ｛Determinant.Chain.NormOfChain、Determinant.Chain.TriangleNorms｝
          - （小さい子 8、計 14 宣言）
        - `New.Data.lastLevelIndexFactors_spec` ［7］ ｛Determinant.Chain.ChainNorms｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 6、計 6 宣言）
      - `New.Data.exists_hecke_eq_rallisOperator` ［20］ ｛Spanning.Multiplicities.EqualMultiplicities｝
        - `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` ［7］ ｛Spanning.Multiplicities.EqualMultiplicities｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 10、計 12 宣言）
      - `New.Data.exists_normDet_goodLift_sq_eq` ［14］ ｛Determinant.Chain.NormOfChain｝
        - `New.Data.exists_adjoint_singleLift_comp_eq` → `New.Data.exists_hasSum_inner_singleLift` ［8］ ｛Determinant.Norms.AdjointThetaLift ×2｝
          - （小さい子 3、計 6 宣言）
        - （小さい子 2、計 5 宣言）
      - （小さい子 12、計 15 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Data.exists_isTriangle` ［69］ ｛Determinant.Chain.ChainNorms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［30］ ｛Determinant.Chain.ChainNorms｝
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［11］ ｛Determinant.Chain.ChainNorms｝
        - （小さい子 6、計 10 宣言）
      - （小さい子 13、計 18 宣言）
    - （小さい子 28、計 38 宣言）
  - `New.Exchange.one_square_identity_of_isEdgeFamily` → `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` ［39］ ｛Determinant.Exchange.OneSquare ×2｝
    - `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul` ［22］ ｛Determinant.Exchange.OneSquare｝
      - `New.Exchange.exists_integral_upIntegrand_eq_mul_integral_lift` ［7］ ｛Determinant.Exchange.OneSquare｝
        - （小さい子 4、計 6 宣言）
      - `New.Exchange.integral_integral_sum_downIntegrand` ［5］ ｛Determinant.Exchange.OneSquare｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 9、計 9 宣言）
    - （小さい子 11、計 13 宣言）
  - `New.TwistedLattice.covolume_add_index_nonneg` ［19］ ｛Reduction.Lattices.TwistedLattice｝
    - `New.TwistedLattice.heightLe_pow_mul_det_gram` → `New.TwistedLattice.norm_pow_mul_det_gram_le` ［7］ ｛Reduction.Lattices.TwistedLattice ×2｝
      - （小さい子 3、計 5 宣言）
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
  - （小さい子 207、計 232 宣言）

### A：`New.Data.indexLe_normalizedPoincare`（985）

- `New.Data.indexLe_normalizedPoincare` ［985］ ｛Reduction.ShortAndEnough｝
  - `New.Data.indexLe_of_mem_image_normalizedPoincare` ［980］ ｛Reduction.ShortAndEnough｝
    - `New.Data.exists_colengthDvd_gaugeLe_divisibilityError` → `New.Data.exists_colengthDvd_gaugeLe_compositeLift` ［961］ ｛Reduction.ShortAndEnough、UpperBound.Divisibility.LocalDivisibility｝
      - `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［576］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.MarkOperator｝
        - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［533］ ｛UpperBound.Divisibility.HeckeEdges｝
          - `New.FrobeniusCycle.elementary_divisors` ［463］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
            - `New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction` ［420］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
              - `New.FrobeniusCycle.edgeConditionData_spec` ［272］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
                - `New.FrobeniusCycle.defectAverage_spec` ［98］ ｛UpperBound.ElementaryDivisors.AveragingMap｝
                  - `New.Average.invariantAverage_spec` ［25］ ｛UpperBound.ElementaryDivisors.InvariantAverage｝
                    - （小さい子 13、計 24 宣言）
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
                  - （小さい子 19、計 26 宣言）
                - `New.FrobeniusCycle.defect_nonpos_of_extreme_term` ［79］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                  - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le` ［66］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                    - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem` ［17］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                      - `New.FrobeniusCycle.RootAt.shiftCoeff_aeval_swapTransvection_X` ［5］ ｛UpperBound.ElementaryDivisors.RootLemma｝
                        - （小さい子 3、計 4 宣言）
                      - （小さい子 8、計 11 宣言）
                    - （小さい子 44、計 48 宣言）
                  - （小さい子 12、計 12 宣言）
                - `New.FrobeniusCycle.index_mul_finrank_defectConditions_le` ［62］ ｛UpperBound.ElementaryDivisors.DefectCount｝
                  - `New.FrobeniusCycle.defectSlabDegrees_spec` → `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le` ［27］ ｛UpperBound.ElementaryDivisors.DefectCount ×2｝
                    - `New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab` → `New.FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking` ［9］ ｛UpperBound.ElementaryDivisors.DefectCount ×2｝
                      - （小さい子 3、計 5 宣言）
                    - `New.FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos` ［6］ ｛UpperBound.ElementaryDivisors.DefectCount｝
                      - （小さい子 3、計 5 宣言）
                    - （小さい子 6、計 7 宣言）
                  - `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab` → `New.prod_mul_volume_real_inter_degreeSlab` → `New.volume_real_inter_degreeSlab_eq_signed_sum` ［20］ ｛UpperBound.ElementaryDivisors.DefectCount、UpperBound.ElementaryDivisors.PieriCone ×2｝
                    - （小さい子 7、計 12 宣言）
                  - （小さい子 12、計 14 宣言）
                - `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` → `New.FrobeniusCycle.pow_add_dvd_of_le_defect` ［9］ ｛UpperBound.ElementaryDivisors.Edges ×2｝
                  - （小さい子 3、計 5 宣言）
                - （小さい子 21、計 23 宣言）
              - `New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd` ［42］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
                - `New.FrobeniusCycle.sum_finrank_deepForms_le` ［35］ ｛UpperBound.ElementaryDivisors.Depth｝
                  - `New.FrobeniusCycle.exists_le_weight_of_mem_deepForms` ［30］ ｛UpperBound.ElementaryDivisors.Depth｝
                    - `New.FrobeniusCycle.exists_eval_entryFormValue_eq_dotProduct` → `New.FrobeniusCycle.mem_lowPowerForms` ［9］ ｛UpperBound.ElementaryDivisors.Depth ×2｝
                      - （小さい子 3、計 6 宣言）
                    - `New.FrobeniusCycle.specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow` ［5］ ｛UpperBound.ElementaryDivisors.Depth｝
                      - （小さい子 3、計 4 宣言）
                    - （小さい子 13、計 15 宣言）
                  - （小さい子 4、計 4 宣言）
                - （小さい子 3、計 6 宣言）
              - `New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span` ［17］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
                - `New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one` ［7］ ｛UpperBound.ElementaryDivisors.ElementaryDivisorTheorem｝
                  - （小さい子 3、計 6 宣言）
                - （小さい子 6、計 9 宣言）
              - （小さい子 78、計 88 宣言）
            - `New.Average.adjointWeight_spec` ［5］ ｛UpperBound.ElementaryDivisors.InvariantAverage｝
              - （小さい子 3、計 4 宣言）
            - （小さい子 33、計 37 宣言）
          - `New.Columns.HeckeEdges.heckeSplit_apply_rep` ［5］ ｛UpperBound.Divisibility.HeckeEdges｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 60、計 64 宣言）
        - `New.Data.IsMarked.markedFrobeniusCycle` ［7］ ｛UpperBound.Divisibility.MarkOperator｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 26、計 31 宣言）
      - `New.Data.gaugeLe_compositeLift_at_N` ［81］ ｛UpperBound.Divisibility.ValuationAtLevel｝
        - `New.Data.gluedDoubleLiftChainFactor_spec` ［50］ ｛UpperBound.Divisibility.ValuationAtLevel｝
          - `New.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［25］ ｛UpperBound.Objects.LiftLawsModuloN｝
            - （小さい子 15、計 24 宣言）
          - `New.Data.liftInPairs_gluedDoubleLiftDatum` → `New.IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` ［9］ ｛UpperBound.Divisibility.ValuationAtLevel、UpperBound.Objects.Columns｝
            - （小さい子 5、計 7 宣言）
          - （小さい子 11、計 15 宣言）
        - `New.Data.schrodingerOpAtN_directDatum_mem_raises` → `New.Data.schrodingerOpAt_directDatum_mem_raises` ［7］ ｛UpperBound.Divisibility.ValuationAtLevel ×2｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 18、計 23 宣言）
      - `New.Parameters.norm_jet_minorProd_le_of_charges` ［61］ ｛Derivatives.Divisibility.Count｝
        - `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` ［51］ ｛Derivatives.Divisibility.Count｝
          - `New.exists_newDirection_dvd` ［30］ ｛Derivatives.Divisibility.NullFrames｝
            - （小さい子 23、計 29 宣言）
          - （小さい子 12、計 20 宣言）
        - `New.mul_sum_deductionTerm_le` ［7］ ｛Derivatives.Divisibility.Count｝
          - （小さい子 6、計 6 宣言）
        - （小さい子 2、計 2 宣言）
      - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［60］ ｛UpperBound.Divisibility.LocalDivisibility ×2｝
        - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` ［47］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
          - `New.Data.IsWeakChainDatum.datumTransfer_spec` ［29］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
            - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` ［13］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
              - `New.Data.IsWeakChainDatum.chainTransferCoeff_spec` → `New.Data.IsWeakChainDatum.scaledLiftTransferCoeff_spec` ［7］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes ×2｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 5、計 5 宣言）
            - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` ［12］ ｛UpperBound.Divisibility.ValuationAtNonSplitPrimes｝
              - （小さい子 9、計 11 宣言）
            - （小さい子 3、計 3 宣言）
          - （小さい子 12、計 17 宣言）
        - （小さい子 7、計 9 宣言）
      - `New.Data.le_divisibilityBound` ［19］ ｛UpperBound.Divisibility.JetExponent｝
        - （小さい子 13、計 18 宣言）
      - `New.Data.upIntegralExponent_spec` → `New.Data.colengthDvd_comap_upOperator_pow` ［18］ ｛UpperBound.Divisibility.ColengthAtLevel ×2｝
        - `New.Data.upOperator_mem_integralFormsAt` → `New.Data.upOperator_mem_sourceForm` ［9］ ｛UpperBound.Divisibility.ColengthAtLevel、UpperBound.Divisibility.SetupAtLevel｝
          - （小さい子 5、計 7 宣言）
        - （小さい子 4、計 5 宣言）
      - `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` → `New.Data.mem_raises_neg_divisibilityBound` → `New.Parameters.mem_raises_predictedDivisibility` ［9］ ｛UpperBound.Divisibility.LocalDivisibility、UpperBound.Divisibility.ValuationAtNonSplitPrimes、UpperBound.Kernels.ThetaLiftGauge｝
        - （小さい子 2、計 5 宣言）
      - `New.IsSplitLevel.lastRowDatum_conj_diagNInv` ［7］ ｛UpperBound.Objects.LiftLawsModuloN｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 115、計 128 宣言）
    - `New.Data.normalizedPoincare_mem_integralVectors` ［5］ ｛Reduction.ShortAndEnough｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 11、計 13 宣言）
  - （小さい子 1、計 4 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（434）

- `New.Data.seesaw_identity` ［434］ ｛UpperBound.Seesaw.SeesawIdentity｝
  - `New.Data.exists_isAdmissibleCombination_seesawDatum` ［205］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.exists_isAdmissibleCombination_gluedVacuum` → `New.Data.exists_isAdmissibleCombination_evaluatedDatum` ［196］ ｛UpperBound.Seesaw.GoodDatum ×2｝
      - `New.Data.isAdmissibleEval_doubleLiftEvalY` ［173］ ｛UpperBound.Seesaw.GoodDatum｝
        - `New.Seesaw.isAdmissibleEval_finEval` ［138］ ｛UpperBound.Seesaw.AdmissibleEvaluation｝
          - `New.Seesaw.DoubleLiftData.exists_zeroTermFin_splitting_vacElem_eq_sum` ［23］ ｛UpperBound.Seesaw.AdmissibleEvaluation｝
            - （小さい子 8、計 22 宣言）
          - `New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep` ［17］ ｛UpperBound.Seesaw.NeighbourVacuum｝
            - `New.Seesaw.neighbourTranslationPhase_spec` ［5］ ｛UpperBound.Seesaw.NeighbourVacuum｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 9、計 11 宣言）
          - `New.Seesaw.DoubleLiftData.conjTranspose_iFin_mulVec_mem` → `New.Seesaw.DoubleLiftData.conjTranspose_latticeLift_mulVec_mem` → `New.Seesaw.DoubleLiftData.evalAt_neighbourLift_eq_zero` ［8］ ｛UpperBound.Seesaw.AdmissibleEvaluation ×3｝
            - （小さい子 1、計 4 宣言）
          - `New.Seesaw.DoubleLiftData.isIntMatrix_latticeLift` → `New.Seesaw.isNeighbourVector_col_neighbourMatrix` ［7］ ｛UpperBound.Seesaw.AdmissibleEvaluation、UpperBound.Seesaw.NeighbourLattice｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 67、計 82 宣言）
        - `New.Data.isScalingAtM_of_eq_one_or_eq` ［5］ ｛UpperBound.Seesaw.GoodDatum｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 27、計 29 宣言）
      - `New.Data.isAdmissibleCombination_arrowProduct_translatedPointDatumY` → `New.Data.isAdmissibleCombination_translatedPointDatumY` ［12］ ｛UpperBound.Seesaw.GoodDatum ×2｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Data.isAdmissibleCombination_cutSum` → `New.Data.isAdmissibleCombination_cutSumAt` ［7］ ｛UpperBound.Seesaw.Cut ×2｝
      - （小さい子 3、計 5 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.exists_lowerChainUpTo_poincareAt_eq` ［130］ ｛UpperBound.Seesaw.SeesawIdentity｝
    - `New.Data.exists_integral_mul_lowerChainUpTo_eq_cutSum` ［98］ ｛UpperBound.Seesaw.SeesawIdentity｝
      - `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` ［66］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - `New.Data.map_stringMapFin_latticePlus_gradingY` → `New.Grading.SpansLattice.map_stringMapFin_latticePlus` ［13］ ｛UpperBound.Seesaw.UnfoldingStages、UpperBound.Seesaw.StandardLines｝
          - （小さい子 5、計 8 宣言）
        - `New.Grading.smul_map_stringMapFin_latticePlus_le` ［11］ ｛UpperBound.Seesaw.Frequency｝
          - （小さい子 6、計 10 宣言）
        - `New.Data.unfoldStage_eq_zero_of_scalingGenerator` → `New.Data.doubleLiftChain_eq_zero_of_ramified` ［9］ ｛UpperBound.Seesaw.UnfoldingStages、UpperBound.Objects.CharactersAtLevel｝
          - （小さい子 1、計 4 宣言）
        - `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt` ［6］ ｛UpperBound.Seesaw.Sandwich｝
          - （小さい子 2、計 5 宣言）
        - `New.Grading.SpansLattice.mem_lattice_iff` ［6］ ｛UpperBound.Seesaw.StandardLines｝
          - （小さい子 2、計 5 宣言）
        - `New.Data.unfoldStage_eq_zero_of_latticeSplitsAt` ［5］ ｛UpperBound.Seesaw.UnfoldingStages｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 13、計 15 宣言）
      - `New.Data.integral_mul_liftY_poincareAt` → `New.Data.integral_mul_poincareAt` ［9］ ｛UpperBound.Seesaw.SeesawIdentity、UpperBound.Objects.PoincareMap｝
        - （小さい子 4、計 4 宣言）
      - `New.Grading.exists_integral_eq_sum_over_cut` ［7］ ｛UpperBound.Seesaw.IntegralAsCosetSum｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 14、計 15 宣言）
    - `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` ［19］ ｛UpperBound.Seesaw.UnfoldingStages｝
      - `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq` ［13］ ｛UpperBound.Seesaw.UnfoldingStages｝
        - `New.Seesaw.DoubleLiftData.zeroTerm_stackedStringMap_planes` ［7］ ｛UpperBound.Seesaw.UnfoldingStages｝
          - （小さい子 3、計 6 宣言）
        - （小さい子 5、計 5 宣言）
      - （小さい子 3、計 5 宣言）
    - （小さい子 11、計 12 宣言）
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［11］ ｛UpperBound.Seesaw.SeesawIdentity、UpperBound.Seesaw.Cut ×3｝
    - （小さい子 3、計 5 宣言）
  - `New.Seesaw.GradeZeroPart.splitting` ［6］ ｛UpperBound.Seesaw.EdgePairEvaluation｝
    - （小さい子 4、計 5 宣言）
  - `New.Data.exists_isStageCut` ［6］ ｛UpperBound.Seesaw.Cut｝
    - （小さい子 2、計 5 宣言）
  - `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` ［6］ ｛UpperBound.Seesaw.EdgePairEvaluation｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 69、計 69 宣言）

### B：`New.Data.enough_forms`（418）

- `New.Data.enough_forms` → `New.Data.exists_le_finrank_iSup_range_normalizedPoincare` ［418］ ｛Reduction.ShortAndEnough ×2｝
  - `New.Data.isSpread_goodPoincare` ［407］ ｛Spanning.SecondMoment.SpanningTheorem｝
    - `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` → `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` → `New.Filling.sum_secondMoment_le` ［400］ ｛Spanning.SecondMoment.SpanningTheorem ×2、Spanning.Unfolding.Moments、Spanning.Unfolding.MomentBounds｝
      - `New.Filling.secondMoment_fixer_isOpenElement_le` → `New.Filling.linkSecondMoment_isOpenElement_le` ［359］ ｛Spanning.Unfolding.MomentBounds、Spanning.MainTerm.EnergyEstimate｝
        - `New.Filling.sum_norm_sum_cosetAmplitude_sq_le` ［316］ ｛Spanning.MainTerm.EnergyEstimate｝
          - `New.Filling.sieve` ［96］ ｛Spanning.MainTerm.GlobalSieve｝
            - `New.Filling.densitySum_le` → `New.Filling.densitySum_succ_le_mul_densitySum_add` → `New.Filling.densitySum_succ_le` ［27］ ｛Spanning.MainTerm.GlobalSieve ×3｝
              - `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` ［17］ ｛Spanning.MainTerm.GlobalSieve｝
                - `New.Filling.integral_stdAddChar_mul_extendToAdeles` ［6］ ｛Spanning.MainTerm.GlobalSieve｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 10、計 10 宣言）
              - （小さい子 3、計 4 宣言）
            - `New.Filling.boundsDecay_prod` → `New.Filling.sum_frequencies_le` ［22］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - `New.sum_height_inv_cube_le` → `New.sum_weight_filter_denominator_eq_le` → `New.sum_coset_weight_le` ［15］ ｛Spanning.MainTerm.Frequencies ×3｝
                - （小さい子 5、計 8 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.Filling.sq_sum_globalWeight_le` → `New.Filling.sum_globalWeight_le` ［13］ ｛Spanning.MainTerm.GlobalSieve ×2｝
              - （小さい子 7、計 9 宣言）
            - （小さい子 30、計 33 宣言）
          - `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem` ［76］ ｛Spanning.MainTerm.FiniteSieveSystem｝
            - `New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le` ［41］ ｛Spanning.MainTerm.FiniteSieveSystem｝
              - `New.Filling.IsFillingData.exists_intermediateGroup_places` ［36］ ｛Spanning.Frames.FixedLines｝
                - `New.Filling.IsFillingData.onePlaceVectorFixer_spec` ［12］ ｛Spanning.Frames.FixedLines｝
                  - `New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq` ［5］ ｛Spanning.Frames.FixedLines｝
                    - （小さい子 4、計 4 宣言）
                  - （小さい子 5、計 6 宣言）
                - `New.Filling.IsFillingData.massIntegral_pi_mul_le` → `New.Filling.IsFillingData.exists_massIntegral_pi_eq` ［9］ ｛Spanning.Frames.FixedLines ×2｝
                  - （小さい子 4、計 7 宣言）
                - （小さい子 12、計 14 宣言）
              - （小さい子 2、計 4 宣言）
            - `New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity` ［14］ ｛Spanning.Frames.TopFloor｝
              - `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric` → `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral` ［7］ ｛Spanning.Frames.TopFloor、Spanning.Frames.TopCorrelation｝
                - （小さい子 3、計 5 宣言）
              - `New.Floors.HyperbolicBasis.integral_floorQuadricMeasure_top` → `New.Floors.HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart` ［6］ ｛Spanning.Frames.FiberMeasures ×2｝
                - （小さい子 4、計 4 宣言）
            - `New.Filling.IsFillingData.norm_floorForm_div_massRatio_le` → `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le` ［7］ ｛Spanning.MainTerm.FiniteSieveSystem、Spanning.Frames.FiniteShells｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 8、計 13 宣言）
          - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` ［60］ ｛Spanning.MainTerm.EnergyEstimate｝
            - `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` ［55］ ｛Spanning.MainTerm.SiegelTopBound｝
              - `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` ［29］ ｛Spanning.MainTerm.SiegelTopBound｝
                - `New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq` → `New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude` ［23］ ｛Spanning.MainTerm.SiegelTopBound、Spanning.MainTerm.GlobalToLocal｝
                  - `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply` ［7］ ｛Spanning.MainTerm.KloostermanSum｝
                    - （小さい子 3、計 6 宣言）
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
          - `New.Floors.IntegralPlace.IsLargeLatticeData.exists_step_function_eqOn_fiberPairing` ［13］ ｛Spanning.Frames.TopFloor｝
            - （小さい子 6、計 12 宣言）
          - `New.Filling.sieve_constant_le` ［6］ ｛Spanning.MainTerm.EnergyEstimate｝
            - （小さい子 4、計 5 宣言）
          - （小さい子 58、計 64 宣言）
        - `New.Filling.exists_amplitudeSum_eq_sum_cosetAmplitude` ［12］ ｛Spanning.MainTerm.GlobalToLocal｝
          - （小さい子 7、計 11 宣言）
        - （小さい子 22、計 27 宣言）
      - `New.Filling.sum_not_isOpenElement_le` → `New.Filling.sum_leadingMinor_eq_zero_le` → `New.card_mul_sum_det_eq_zero_le` ［12］ ｛Spanning.Unfolding.MomentBounds ×2、Spanning.SecondMoment.PositiveType｝
        - （小さい子 3、計 6 宣言）
      - `New.Filling.secondMoment_fixer_univ_le` ［8］ ｛Spanning.Unfolding.MomentBounds｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 13、計 13 宣言）
    - （小さい子 4、計 6 宣言）
  - （小さい子 4、計 8 宣言）

### New.Filling.enorm_amplitudeSum_mul_le：`New.Filling.enorm_amplitudeSum_mul_le`（348）

- `New.Filling.enorm_amplitudeSum_mul_le` → `New.Filling.enorm_amplitudeSum_le_tsum_termSize` → `New.Filling.enorm_amplitudeSum_le_orbitBound` ［348］ ｛Spanning.RemainingTerms.Sum、Spanning.RemainingTerms.Size ×2｝
  - `New.Filling.enorm_amplitudeSum_le_orbitBound_top` ［192］ ｛Spanning.RemainingTerms.Size｝
    - `New.Filling.enorm_integral_besselKernel_le` → `New.BesselSystem.enorm_integral_pairKernel_cut_le` → `New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le` ［174］ ｛Spanning.RemainingTerms.Size、Spanning.Bessel.OpenCellPairing ×2｝
      - `New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le` ［163］ ｛Spanning.Bessel.OpenCellPairing｝
        - `New.BesselSystem.exists_isOpenCellBound` ［151］ ｛Spanning.Bessel.OpenCellBound｝
          - `New.BesselSystem.exists_isKernelBound_gramSection` ［108］ ｛Spanning.Bessel.OpenCellBound｝
            - `New.BesselSystem.isL2Contraction_gramSection` ［83］ ｛Spanning.Bessel.OpenCellBound｝
              - `New.RealPlace.lintegral_gramSection_integral_le` ［77］ ｛Spanning.Bessel.SobolevBound｝
                - `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords` ［68］ ｛Spanning.Bessel.SobolevBound｝
                  - `New.RealPlace.lintegral_lintegral_gramSection_le` → `New.RealPlace.lintegral_gramSection_le` ［37］ ｛Spanning.Bessel.SobolevBound、Spanning.Bessel.MeanValue｝
                    - `New.RealPlace.leGramFibre_gramSectionMeasure` ［28］ ｛Spanning.Bessel.MeanValue｝
                      - `New.RealPlace.lintegral_eq_dualFrameOfGram_mul` → `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram` ［6］ ｛Spanning.Bessel.MeanValue ×2｝
                        - （小さい子 4、計 4 宣言）
                      - （小さい子 18、計 21 宣言）
                    - （小さい子 4、計 4 宣言）
                  - `New.RealPlace.HasDerivWords.gramSectionWordDeriv_spec` → `New.RealPlace.gramSectionMulLogDeriv_spec` → `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` → `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le` → `New.RealPlace.norm_sectionMatrix_le_pow` ［14］ ｛Spanning.Bessel.SobolevBound ×2、Spanning.Bessel.GramSection ×3｝
                    - （小さい子 5、計 5 宣言）
                  - （小さい子 13、計 16 宣言）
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
  - `New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le` ［145］ ｛Spanning.RemainingTerms.Size｝
    - `New.Filling.tsum_amplitudeMajorant_orbit_le` → `New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le` → `New.Filling.tsum_schurIntegral_le` ［125］ ｛Spanning.RemainingTerms.SchurOrbit ×3｝
      - `New.Filling.schurProductMajorant_spec` ［44］ ｛Spanning.RemainingTerms.SchurOrbit｝
        - `New.Filling.HasCellRank.schurLocalMajorant_spec` → `New.RealPlace.volumeRatioMajorant_spec` ［32］ ｛Spanning.RemainingTerms.SchurOrbit、Spanning.RemainingTerms.OneRealPlace｝
          - `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` → `New.RealPlace.IsNegativeBasis.volumeRatio_eq` ［12］ ｛Spanning.RemainingTerms.OneRealPlace ×2｝
            - （小さい子 6、計 7 宣言）
          - （小さい子 14、計 18 宣言）
        - （小さい子 8、計 11 宣言）
      - `New.Filling.exists_isAddFundamentalDomain_columnLattice` ［7］ ｛Spanning.RemainingTerms.ColumnLattice｝
        - （小さい子 5、計 6 宣言）
      - `New.Filling.lintegral_boxCutoff_le_of_average` ［7］ ｛Spanning.RemainingTerms.SchurTest｝
        - （小さい子 5、計 6 宣言）
      - `New.Filling.tsum_orbit_le_of_isLatticeTranslate` ［6］ ｛Spanning.RemainingTerms.SchurOrbit｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 47、計 54 宣言）
    - （小さい子 14、計 19 宣言）
  - （小さい子 7、計 7 宣言）

### ベッセルの系：`New.Data.exists_besselSystem`（238）

- `New.Data.exists_besselSystem` ［238］ ｛Spanning.Bessel.FillingData｝
  - `New.Floors.cutBesselLocalCorrelation_spec` ［129］ ｛Spanning.Frames.RealBandLimits｝
    - `New.Floors.RealPlaceSizes.gauge` ［24］ ｛Spanning.Frames.RealPlaceGauge｝
      - `New.Floors.RealPlaceSizes.exists_isCommonBound` ［17］ ｛Spanning.Frames.RealPlaceGauge｝
        - `New.Floors.exists_orthonormal_ker_lintegral_le` ［6］ ｛Spanning.Frames.RealPlaceGauge｝
          - （小さい子 5、計 5 宣言）
        - （小さい子 8、計 10 宣言）
      - （小さい子 5、計 6 宣言）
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
    - `New.Floors.IsCutBessel.formConst_mul_lintegral_le` ［13］ ｛Spanning.Frames.RealShells｝
      - `New.Floors.IsCutBessel.pairingNormSq_le` ［6］ ｛Spanning.Frames.RealShells｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Floors.IsCutBessel.norm_floorForm_le` ［7］ ｛Spanning.Frames.RealShells｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 29、計 34 宣言）
  - `New.normalizedBesselAverage_spec` ［22］ ｛Spanning.Bessel.CutTailBound｝
    - `New.besselAverageMajorant_spec` ［5］ ｛Spanning.Bessel.CutTailBound｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 12、計 16 宣言）
  - `New.DiscreteSeries.IsSteep.exists_stationary_point` ［20］ ｛Spanning.Bessel.LargeFunction｝
    - （小さい子 10、計 19 宣言）
  - `New.IsBesselFunction.hasSchurBound_of_convolve_eq` ［11］ ｛Spanning.Bessel.SchurBound｝
    - `New.derivativeKernel_spec` ［6］ ｛Spanning.Bessel.SchurBound｝
      - （小さい子 4、計 5 宣言）
    - （小さい子 4、計 4 宣言）
  - （小さい子 49、計 55 宣言）

### New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（192）

- `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` → `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` ［192］ ｛Appendix.DiscreteSeries.PositionGroup ×2｝
  - `New.DiscreteSeries.IsLaplaceDatum.laplace_method` ［166］ ｛Appendix.DiscreteSeries.Periods｝
    - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add` ［154］ ｛Appendix.DiscreteSeries.Periods ×3｝
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near` ［108］ ｛Appendix.DiscreteSeries.Periods｝
        - `New.DiscreteSeries.gaussianAmplitude_spec` ［99］ ｛Appendix.DiscreteSeries.GaussianShape｝
          - `New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp` → `New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp` → `New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp` ［66］ ｛Appendix.DiscreteSeries.GaussianShape ×2、Appendix.DiscreteSeries.OneMinor｝
            - `New.DiscreteSeries.det_one_add_proj_mul_eq_exp` ［42］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
              - `New.DiscreteSeries.norm_logMinorRemainder_le` ［16］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
                - （小さい子 10、計 15 宣言）
              - `New.DiscreteSeries.expMinorError_spec` ［16］ ｛Appendix.DiscreteSeries.MinorSecondOrder｝
                - （小さい子 10、計 15 宣言）
              - （小さい子 7、計 9 宣言）
            - `New.DiscreteSeries.norm_crossTraceSum_sub_le` ［5］ ｛Appendix.DiscreteSeries.OneMinor｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 7、計 12 宣言）
          - `New.DiscreteSeries.flenstedJensen_reducedExp` ［7］ ｛Appendix.DiscreteSeries.OneMinor｝
            - （小さい子 5、計 6 宣言）
          - `New.DiscreteSeries.norm_weightMinors_sq_le_exp` ［5］ ｛Appendix.DiscreteSeries.GaussianShape｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 19、計 20 宣言）
        - （小さい子 5、計 8 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le` ［32］ ｛Appendix.DiscreteSeries.Localization｝
        - `New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_onBlock_eq` ［12］ ｛Appendix.DiscreteSeries.Localization｝
          - （小さい子 9、計 11 宣言）
        - （小さい子 12、計 19 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_of_far` ［6］ ｛Appendix.DiscreteSeries.Periods｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 2、計 2 宣言）
    - （小さい子 10、計 11 宣言）
  - `New.DiscreteSeries.IsStationary.isLaplaceDatum` ［17］ ｛Appendix.DiscreteSeries.PositionGroup｝
    - （小さい子 11、計 16 宣言）
  - （小さい子 4、計 4 宣言）

### New.Filling.sum_termSize_mul_le：`New.Filling.sum_termSize_mul_le`（156）

- `New.Filling.sum_termSize_mul_le` ［156］ ｛Spanning.RemainingTerms.Sum｝
  - `New.Filling.sum_pairDiscriminant_inv_le` ［144］ ｛Spanning.RemainingTerms.Count｝
    - `New.Filling.sum_pairDiscriminant_inv_le_tsum` ［72］ ｛Spanning.RemainingTerms.Count｝
      - `New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le` ［60］ ｛Spanning.RemainingTerms.FramesOverLattice｝
        - `New.Filling.IsFrameSet` → `New.Filling.IsFrameSet.encard_le_of_le_termLattice` ［49］ ｛Spanning.RemainingTerms.FramesOverLattice ×2｝
          - `New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq` ［31］ ｛Spanning.RemainingTerms.FramesOverLattice｝
            - `New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq` ［16］ ｛Spanning.RemainingTerms.FramesOverLattice｝
              - `New.Filling.IsFrameSet.encard_range_sharedVectors_le` → `New.Filling.HasCellRank.norm_sharedVectors_le` ［10］ ｛Spanning.RemainingTerms.FramesOverLattice、Spanning.RemainingTerms.FrameCount｝
                - （小さい子 5、計 7 宣言）
              - （小さい子 3、計 5 宣言）
            - `New.Filling.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` ［7］ ｛Spanning.RemainingTerms.FrameParts｝
              - （小さい子 2、計 6 宣言）
            - （小さい子 5、計 7 宣言）
          - （小さい子 6、計 13 宣言）
        - （小さい子 8、計 10 宣言）
      - （小さい子 11、計 11 宣言）
    - `New.Filling.sum_discriminant_inv_le` ［63］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
      - `New.Filling.sum_tsum_discWeightIfRowVanishes_le` ［42］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
        - `New.Filling.tsum_index_saturatedLattice_le` → `New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le` → `New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le` ［18］ ｛Spanning.RemainingTerms.LatticesOfCorank、Spanning.RemainingTerms.Discriminants ×2｝
          - `New.Filling.submoduleZeta_pi_le` ［8］ ｛Spanning.RemainingTerms.Discriminants｝
            - （小さい子 4、計 7 宣言）
          - （小さい子 6、計 7 宣言）
        - `New.Filling.exists_sum_discWeightIfRowVanishes_le` → `New.Filling.exists_saturatedLattice_encard_rowVanishesModPiN_le` → `New.Filling.encard_rowVanishesModPiN_le` ［11］ ｛Spanning.RemainingTerms.LatticesOfCorank ×3｝
          - （小さい子 3、計 5 宣言）
        - `New.Filling.tsum_sublatticeDiscriminant_inv_le` → `New.Filling.exists_inv_sublatticeDiscriminant_pow_le_prod` → `New.Filling.siegel_lemma` ［11］ ｛Spanning.RemainingTerms.SiegelLemma ×3｝
          - （小さい子 7、計 7 宣言）
        - （小さい子 1、計 1 宣言）
      - `New.Filling.tsum_discriminant_inv_le_of_out_eq` ［6］ ｛Spanning.RemainingTerms.LatticesOfCorank｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 11、計 14 宣言）
    - （小さい子 8、計 8 宣言）
  - （小さい子 8、計 11 宣言）

### New.Parameters.exists_hasNormalForm：`New.Parameters.exists_hasNormalForm`（80）

- `New.Parameters.exists_hasNormalForm` ［80］ ｛Derivatives.FormalGroup.ThetaProducts｝
  - `New.CMLattice.exists_exponent_tsum` ［58］ ｛Derivatives.FormalGroup.Exponent｝
    - `New.CMLattice.exists_functional_equation_exponentSeries` → `New.CMLattice.exists_smul_rescale_negLogThetaPart_sub_rescale_eq` → `New.CMLattice.exists_smul_negLogThetaPart_sub_rescale_eq` → `New.CMLattice.exists_negLogTheta_frobenius_congruence` → `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul` → `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` ［18］ ｛Derivatives.FormalGroup.Exponent ×3、Derivatives.FormalGroup.FrobeniusCongruence ×3｝
      - （小さい子 2、計 5 宣言）
    - `New.CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert` → `New.CMLattice.norm_coeff_exponentSeries_eq_one` → `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one` → `New.CMLattice.norm_coeff_pow_taylorVia_translatedX_lt_one` ［13］ ｛Derivatives.FormalGroup.Exponent ×2、Derivatives.FormalGroup.FrobeniusCongruence ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 20、計 26 宣言）
  - `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` → `New.Parameters.dvd_pow_sub_sum_partner` ［7］ ｛Derivatives.FormalGroup.ThetaProducts ×2｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 12、計 14 宣言）

### New.Filling.nonempty_linkSplitting：`New.Filling.nonempty_linkSplitting`（72）

- `New.Filling.nonempty_linkSplitting` ［72］ ｛Spanning.RemainingTerms.Cut｝
  - `New.Filling.minorNorm_sq_le_linkDiscSq_mul` ［38］ ｛Spanning.RemainingTerms.Cut｝
    - `New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal` → `New.Filling.le_genIndex_det_of_le_meetNorm` → `New.Filling.meetNorm_le_genIndex_det` ［19］ ｛Spanning.RemainingTerms.Cut、Spanning.Unfolding.Climbing ×2｝
      - `New.Filling.reduceAboveM_det_eq_zero_of_meetsAt` → `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt` → `New.Filling.pairOccursInColumnsAt_succ_of_agree` → `New.Filling.vecMul_frameImage_dotProduct_cons_init_eq_of_agrees` ［10］ ｛Spanning.Unfolding.Climbing ×4｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.Filling.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le` → `New.Filling.HasCellRank.norm_det_gram_linkVectors` → `New.Filling.HasCellRank.det_gram_linkVectors_mul` ［8］ ｛Spanning.RemainingTerms.Cut、Spanning.RemainingTerms.LinkVectors ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 10、計 10 宣言）
  - `New.Filling.HasLevelLifts.discriminant_sq_le` ［10］ ｛Spanning.RemainingTerms.Cut｝
    - （小さい子 6、計 9 宣言）
  - `New.Filling.exists_hasLevelLifts_linkDiscSq_le` ［7］ ｛Spanning.RemainingTerms.LinkLattice｝
    - （小さい子 2、計 6 宣言）
  - （小さい子 14、計 16 宣言）

### New.Data.exists_poincareAt_eq_poincareMap_comp：`New.Data.exists_poincareAt_eq_poincareMap_comp`（72）

- `New.Data.exists_poincareAt_eq_poincareMap_comp` → `New.Filling.Fits.exists_integral_poincareSeries_eq_period` ［72］ ｛Spanning.Unfolding.SeriesPeriod ×2｝
  - `New.Filling.Fits.exists_dotProduct_besselFn_eq_integral` → `New.Filling.Fits.exists_besselFn_eq_integral` ［29］ ｛Spanning.Unfolding.SeriesPeriod、Spanning.Unfolding.BesselFormula｝
    - `New.Filling.Fits.besselRealEquiv` ［8］ ｛Spanning.Unfolding.BesselFormula｝
      - （小さい子 5、計 7 宣言）
    - （小さい子 12、計 18 宣言）
  - `New.Filling.Fits.exists_integral_besselMeasure_eq_sum` ［7］ ｛Spanning.Unfolding.SeriesPeriod｝
    - （小さい子 3、計 6 宣言）
  - （小さい子 26、計 34 宣言）

### New.DiscreteSeries.IsSteep.stationaryMatrices_spec：`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`（52）

- `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` ［52］ ｛Appendix.DiscreteSeries.StationaryPosition｝
  - `New.DiscreteSeries.IsSteep.isPosition` ［11］ ｛Appendix.DiscreteSeries.StationaryPosition｝
    - `New.DiscreteSeries.IsSteep.gram_positionIsometry_inr` ［6］ ｛Appendix.DiscreteSeries.StationaryPosition｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 4 宣言）
  - （小さい子 32、計 40 宣言）

### New.Data.instIsAdmissibleEFilling：`New.Data.instIsAdmissibleEFilling`（52）

- `New.Data.instIsAdmissibleEFilling` ［52］ ｛Spanning.Unfolding.FillingAdmissible｝
  - `New.Data.scaledSiegelConst_le` ［22］ ｛Spanning.Unfolding.FillingAdmissible｝
    - `New.Data.prod_frameMass_mul_openCellConst_eq` ［6］ ｛Spanning.Unfolding.FrameMass｝
      - （小さい子 5、計 5 宣言）
    - `New.Data.card_mul_card_classes_mul_prod_le` ［6］ ｛Spanning.Unfolding.FillingAdmissible｝
      - （小さい子 2、計 5 宣言）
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

### New.Floors.Gauge.lintegral_le_of_shells：`New.Floors.Gauge.lintegral_le_of_shells`（45）

- `New.Floors.Gauge.lintegral_le_of_shells` → `New.Floors.Gauge.IsShell.setLIntegral_le_inv_height` ［45］ ｛Spanning.Frames.Shells ×2｝
  - `New.Floors.Gauge.IsShell.setLIntegral_le` → `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq` ［36］ ｛Spanning.Frames.Shells、Spanning.Frames.OneFrame｝
    - `New.Floors.Gauge.lintegral_weightedSquareIntegral_le` → `New.Floors.Gauge.lintegral_weightedSquare_le` ［29］ ｛Spanning.Frames.OneFrame ×2｝
      - `New.Floors.Gauge.lintegral_depthWeight_le` → `New.Floors.Gauge.lintegral_depthWeight_succ_le` → `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le` ［10］ ｛Spanning.Frames.Depth ×3｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 12、計 16 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 3、計 5 宣言）

### New.Data.isNearIsometry_e₀_comp_scaledPoincare：`New.Data.isNearIsometry_e₀_comp_scaledPoincare`（43）

- `New.Data.isNearIsometry_e₀_comp_scaledPoincare` ［43］ ｛Spanning.SecondMoment.SpanningTheorem｝
  - `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` → `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` ［29］ ｛Spanning.Unfolding.Moments ×3｝
    - `New.Filling.re_sum_coeff_mul_trace_besselTranslate_le` ［17］ ｛Spanning.Unfolding.Moments｝
      - `New.Filling.sum_norm_reducedCharMean_sq_le` ［8］ ｛Spanning.Unfolding.Moments｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 6、計 8 宣言）
    - `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le` ［5］ ｛Spanning.Unfolding.Moments｝
      - （小さい子 2、計 4 宣言）
  - `New.Data.bad_types_rare` → `New.Data.re_coeff_one_sub_goodIdempotentAbove_le` → `New.re_coeff_one_sub_sum_tupleIdem_le` ［12］ ｛Spanning.SecondMoment.SpanningTheorem ×2、Spanning.MainTerm.BadTypes｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 1、計 1 宣言）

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

### New.Filling.lintegral_classCutoff_eq_unipotentCovolume：`New.Filling.lintegral_classCutoff_eq_unipotentCovolume`（35）

- `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` ［35］ ｛Spanning.Unfolding.CutoffIntegral｝
  - `New.Filling.exists_box_existsUnique_rowCoords_mem` ［27］ ｛Spanning.Unfolding.CutoffIntegral｝
    - （小さい子 21、計 26 宣言）
  - （小さい子 6、計 7 宣言）

### New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul：`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（33）

- `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` ［33］ ｛Derivatives.Vacuum.StandardDataProducts｝
  - `New.Parameters.exists_isVacuumExpansion` ［10］ ｛Derivatives.Vacuum.StandardDataProducts｝
    - （小さい子 6、計 9 宣言）
  - （小さい子 19、計 22 宣言）

### New.Filling.pairDiscriminant_sq_le：`New.Filling.pairDiscriminant_sq_le`（30）

- `New.Filling.pairDiscriminant_sq_le` → `New.Filling.torsionIndex_mul_discriminant_commonPart_le` ［30］ ｛Spanning.RemainingTerms.Gain ×2｝
  - `New.Filling.LinkSplitting.one_le_mul_linkDiscSq` ［21］ ｛Spanning.RemainingTerms.Gain｝
    - `New.Filling.one_le_mul_linkDiscSq` ［8］ ｛Spanning.RemainingTerms.Gain｝
      - （小さい子 7、計 7 宣言）
    - （小さい子 12、計 12 宣言）
  - （小さい子 4、計 4 宣言）

### New.Filling.exists_lifts_linkDiscSq_le：`New.Filling.exists_lifts_linkDiscSq_le`（23）

- `New.Filling.exists_lifts_linkDiscSq_le` ［23］ ｛Spanning.RemainingTerms.LinkLattice｝
  - `New.Filling.IsOrthogonalLift.linkDiscSq_mul_sq_eq` ［9］ ｛Spanning.RemainingTerms.LinkLattice｝
    - （小さい子 7、計 8 宣言）
  - `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex` ［5］ ｛Spanning.RemainingTerms.OrthogonalLifts｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 8、計 8 宣言）

### New.Filling.exists_isFillingData：`New.Filling.exists_isFillingData`（22）

- `New.Filling.exists_isFillingData` ［22］ ｛Spanning.MainTerm.FillingLevel｝
  - `New.Floors.IntegralPlace.exists_isLatticeData` ［12］ ｛Spanning.Frames.StandardLevel｝
    - `New.Floors.IntegralPlace.topFloorMeasure_spec` ［6］ ｛Spanning.Frames.StandardLevel｝
      - （小さい子 5、計 5 宣言）
    - （小さい子 5、計 5 宣言）
  - `New.Filling.exists_integralPlace` ［7］ ｛Spanning.MainTerm.FillingLevel｝
    - （小さい子 6、計 6 宣言）
  - （小さい子 2、計 2 宣言）

### New.Filling.card_reducedImage_besselU：`New.Filling.card_reducedImage_besselU`（22）

- `New.Filling.card_reducedImage_besselU` ［22］ ｛Spanning.Unfolding.ReducedGroups｝
  - `New.Filling.mem_reducedImage_besselU` ［16］ ｛Spanning.Unfolding.ReducedGroups｝
    - （小さい子 11、計 15 宣言）
  - （小さい子 4、計 5 宣言）

### New.Parameters.pairedOrbitLength_spec：`New.Parameters.pairedOrbitLength_spec`（20）

- `New.Parameters.pairedOrbitLength_spec` ［20］ ｛Derivatives.Vacuum.ShortVectors｝
  - `New.Parameters.pairedOrbitVector_spec` ［12］ ｛Derivatives.Vacuum.ShortVectors｝
    - `New.Parameters.isTightFrame_sumElim_inv_pow_orbit` ［6］ ｛Derivatives.Vacuum.ShortVectors｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 6、計 7 宣言）

### New.Parameters.norm_jet_le_of_isVacuumCombination：`New.Parameters.norm_jet_le_of_isVacuumCombination`（20）

- `New.Parameters.norm_jet_le_of_isVacuumCombination` → `New.Parameters.norm_jet_translate_le` ［20］ ｛UpperBound.Kernels.JetConjugatesAndBounds ×2｝
  - `New.Parameters.IsJetConjugation.norm_map_intVacuum_le` → `New.Parameters.norm_omega_vac_le` ［10］ ｛UpperBound.Kernels.JetConjugatesAndBounds ×2｝
    - （小さい子 4、計 6 宣言）
  - （小さい子 5、計 6 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le：`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`（19）

- `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` ［19］ ｛Spanning.Frames.FiniteShells｝
  - `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell` ［8］ ｛Spanning.Frames.FiniteShells｝
    - （小さい子 4、計 7 宣言）
  - `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio` ［6］ ｛Spanning.Frames.BesselVector｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 4、計 4 宣言）

### New.Parameters.norm_jet_jetSeries_le_one：`New.Parameters.norm_jet_jetSeries_le_one`（18）

- `New.Parameters.norm_jet_jetSeries_le_one` ［18］ ｛Derivatives.Vacuum.Divisibility｝
  - `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` ［12］ ｛Derivatives.Vacuum.JetIntegrality｝
    - `New.CMLattice.pderiv_mem_jetRing` ［5］ ｛Derivatives.Vacuum.JetIntegrality｝
      - （小さい子 4、計 4 宣言）
    - （小さい子 6、計 6 宣言）
  - （小さい子 4、計 5 宣言）

### New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq：`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`（18）

- `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` ［18］ ｛UpperBound.Divisibility.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛UpperBound.Divisibility.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 9、計 10 宣言）

### New.Floors.Gauge.lintegral_mul_invDepthWeight_le：`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`（15）

- `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_succ_le` → `New.Floors.Gauge.lintegral_depth_pow_section_le` ［15］ ｛Spanning.Frames.Depth ×4｝
  - （小さい子 10、計 11 宣言）

### New.Filling：`New.Filling`（13）

- `New.Filling` → `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq` ［13］ ｛Spanning.Unfolding.Setup、Spanning.RemainingTerms.FrameCount｝
  - （小さい子 9、計 9 宣言）

### New.Filling.HasCellRank.finrank_linkedX₀_add_sub：`New.Filling.HasCellRank.finrank_linkedX₀_add_sub`（12）

- `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` → `New.Filling.finrank_linkedX₀_add_one` ［12］ ｛Spanning.Unfolding.TermStructure ×2｝
  - （小さい子 5、計 10 宣言）

### New.Filling.isBoxPartitionOfUnity_reducedIndicator：`New.Filling.isBoxPartitionOfUnity_reducedIndicator`（12）

- `New.Filling.isBoxPartitionOfUnity_reducedIndicator` → `New.Filling.IsResidueDomain.isBoxPartitionOfUnity` → `New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` ［12］ ｛Spanning.Unfolding.Packing、Spanning.Unfolding.ReducedPoints ×2｝
  - （小さい子 6、計 9 宣言）

### New.Filling.isLatticeOfRank_and_pairDiscriminant_le：`New.Filling.isLatticeOfRank_and_pairDiscriminant_le`（12）

- `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` → `New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex` → `New.Filling.map_commonPart_le` → `New.Filling.sub_one_mulVec_mem_colSpan_isotropicFramePair` ［12］ ｛Spanning.RemainingTerms.Gain ×4｝
  - （小さい子 2、計 4 宣言）

### New.Parameters.exists_isJetConjugation：`New.Parameters.exists_isJetConjugation`（10）

- `New.Parameters.exists_isJetConjugation` → `New.Parameters.exists_isJetConjugate_translates` ［10］ ｛UpperBound.Kernels.JetConjugatesAndBounds、Derivatives.Vacuum.IntegralVacuum｝
  - （小さい子 5、計 7 宣言）

### New.Floors.Gauge.pivotL1Norm_sq_le_of_deep：`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`（10）

- `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` → `New.Floors.Gauge.lintegral_deepModulus_sq_le` ［10］ ｛Spanning.Frames.Gains ×2｝
  - （小さい子 3、計 5 宣言）

### New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads：`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`（10）

- `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` ［10］ ｛Spanning.Frames.Gains｝
  - （小さい子 4、計 9 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（10）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［10］ ｛Spanning.Multiplicities.EqualMultiplicities ×2｝
  - （小さい子 6、計 7 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | C | A | シーソー恒等式 | B | New.Filling.enorm_amplitudeSum_mul_le | ベッセルの系 | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Filling.sum_termSize_mul_le | New.Parameters.exists_hasNormalForm | New.Filling.nonempty_linkSplitting | New.Data.exists_poincareAt_eq_poincareMap_comp | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Data.instIsAdmissibleEFilling | New.Filling.sqrt_secondMoment_compl_besselS_le | New.Floors.Gauge.lintegral_le_of_shells | New.Data.isNearIsometry_e₀_comp_scaledPoincare | A | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Filling.pairDiscriminant_sq_le | New.Filling.exists_lifts_linkDiscSq_le | New.Filling.exists_isFillingData | New.Filling.card_reducedImage_besselU | New.Parameters.pairedOrbitLength_spec | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Parameters.norm_jet_jetSeries_le_one | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Parameters.exists_isJetConjugation | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Appendix.DiscreteSeries.GaussianShape` | 18 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.Localization` | 39 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.MinorSecondOrder` | 48 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.OneMinor` | 35 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Appendix.DiscreteSeries.Periods` | 22 | 95% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Appendix.DiscreteSeries.PositionGroup` | 33 | 39% | C | 13 |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `Appendix.DiscreteSeries.Positions` | 47 | 72% | 共有 |  |  |  |  |  | 2 | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `Appendix.DiscreteSeries.StationaryPosition` | 59 | 88% | New.DiscreteSeries.IsSteep.stationaryMatrices_spec |  |  |  |  |  |  |  |  |  |  |  | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `Appendix.DiscreteSeries.SteepParameters` | 19 | 58% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Congruences.FirstOrder.AuxiliaryPrimeTie` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.DenominatorBound` | 46 | 100% | C | 46 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.EvenClasses` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.FittingBlock` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.HeckeStrings` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.KummerMaps` | 73 | 100% | C | 73 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.OnePrime` | 67 | 100% | C | 67 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetElement` | 11 | 100% | C | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetLemma` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetMatrices` | 69 | 100% | C | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.RibetMethod` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TateTwistCocycles` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TiedTraces` | 43 | 100% | C | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TraceRelations` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FirstOrder.TrianglePrimes` | 38 | 100% | C | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.FitTwistsExist` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.AttachedRepresentations` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.BaseLevelOfLabel` | 23 | 100% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.RowsAndColumnsFromLabels` | 35 | 100% | C | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.RowsFromEigensystems` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.GaloisRepresentations.SelmerHypotheses` | 72 | 100% | C | 72 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CupOrthogonalityBounds` | 27 | 100% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CupProductBound` | 62 | 100% | C | 62 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.CutExponentBounds` | 50 | 100% | C | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.DeepPoints` | 12 | 100% | C | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.ExponentLattices` | 84 | 100% | C | 84 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.FewLowJumps` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.HodgeExpansion` | 30 | 100% | C | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.LongGap` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.SafeMoves` | 44 | 100% | C | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.SidePoints` | 57 | 100% | C | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Lifting.TameCharts` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.Basic` | 37 | 100% | C | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.CrystallineCocycles` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.CrystallineDefect` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.LocalLattices` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.LocalLoss.TateDualBound` | 9 | 100% | C | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.AuxiliaryPrimes` | 38 | 100% | C | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.ClassSums` | 21 | 100% | C | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Count` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Descent` | 26 | 100% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.GeneralTheorem` | 26 | 100% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.LValueSystems` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Line` | 42 | 100% | C | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.MainSummands` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Mirror` | 27 | 100% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.OneSystem` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.RootsOfUnity` | 30 | 100% | C | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.SelmerData` | 77 | 100% | C | 77 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.StickelbergerLine` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.StickelbergerSystems` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.TwistingTheorem` | 11 | 100% | C | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Congruences.Selmer.Untied` | 25 | 100% | C | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Divisibility.Count` | 40 | 100% | A |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Divisibility.NormalForm` | 29 | 48% | 共有 | 11 | 3 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `Derivatives.Divisibility.NullFrames` | 33 | 100% | A |  | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Field.ChosenPlaces` | 44 | 43% | 骨格より上 | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 | 19 |
| `Derivatives.Field.PrimeDecomposition` | 78 | 55% | 骨格より上 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 30 | 43 |
| `Derivatives.Field.WeilData` | 38 | 53% | 骨格より上 | 2 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 | 20 |
| `Derivatives.FormalGroup.Exponent` | 43 | 100% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.FormalGroup.FrobeniusCongruence` | 20 | 100% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.FormalGroup.Resolution` | 15 | 53% | 共有 |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Derivatives.FormalGroup.ThetaProducts` | 17 | 76% | New.Parameters.exists_hasNormalForm |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Derivatives.Sharpness.BoundAttained` | 14 | 100% | C | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.Cases` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.Couplings` | 34 | 100% | C | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.LeastValuation` | 38 | 100% | C | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Sharpness.NearPairs` | 45 | 96% | C | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Derivatives.Sharpness.OneCurve` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Vacuum.Divisibility` | 6 | 67% | A |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Derivatives.Vacuum.IntegralVacuum` | 47 | 70% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  | 33 | 2 |
| `Derivatives.Vacuum.JetIntegrality` | 18 | 61% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `Derivatives.Vacuum.Scale` | 4 | 50% | New.Parameters.norm_jet_jetSeries_le_one | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Derivatives.Vacuum.ShortVectors` | 70 | 37% | C | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `Derivatives.Vacuum.StandardDataProducts` | 31 | 100% | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Derivatives.Vacuum.TightFrames` | 51 | 94% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 48 | 2 |
| `Determinant.AuxiliaryForms.DeepLevelPoincarePeriod` | 27 | 89% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Determinant.AuxiliaryForms.DeepLevelVanishing` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.DiagonalTurns` | 34 | 100% | C | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.FirstPath` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.GridFirstColumns` | 39 | 100% | C | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.GridPaths` | 49 | 100% | C | 49 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.LastPath` | 58 | 100% | C | 58 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.PathData` | 85 | 100% | C | 85 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.RegularParameters` | 12 | 67% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Determinant.AuxiliaryForms.SpanningForms` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.AuxiliaryForms.Turns` | 79 | 100% | C | 79 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.ChainNorms` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.Moduli` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.NormOfChain` | 28 | 96% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Determinant.Chain.SquareLaw` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.TriangleLifts` | 54 | 100% | C | 54 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Chain.TriangleNorms` | 37 | 100% | C | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.ConeImage` | 24 | 100% | C | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.EquivariantDifference` | 12 | 100% | C | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.ExplicitMatching` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.LargeTriple` | 36 | 100% | C | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.MatchingPartners` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.NegativeIndices` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.OneSquare` | 39 | 100% | C | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.RealVectors` | 40 | 100% | C | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.RemovingPlanes` | 23 | 100% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.StableSpacesStandardData` | 19 | 100% | C | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.TheoremForPartners` | 27 | 100% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Exchange.VanishingDescends` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Norms.AdjointThetaLift` | 57 | 100% | C | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Norms.VectorKernel` | 9 | 100% | C | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Twist.FitTwists` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant.Twist.LongForms` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.DeterminantProducts` | 7 | 100% | C | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ExchangeData` | 68 | 91% | C | 62 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 5 |
| `OneLift.ComparisonOperator.FirstFactors` | 21 | 100% | C | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluedForms` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluedLattices` | 54 | 100% | C | 54 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.GluingMaps` | 69 | 100% | C | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.LineCoordinates` | 45 | 100% | C | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.OneExchange` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ProductsSpan` | 27 | 100% | C | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ThetaKernelEstimates` | 29 | 100% | C | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.ComparisonOperator.ThreeExchanges` | 40 | 98% | C | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `OneLift.FalseLifts.BottomOfTower` | 107 | 100% | C | 107 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.FalseLifts.HyperbolicPlaneStep` | 15 | 100% | C | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.FalseLifts.PeriodsOfFalseLifts` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.AlgebraicPartIntegrality` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.AlgebraicPartSize` | 18 | 100% | C | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CentralAction` | 16 | 100% | C | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CharacterLift` | 41 | 100% | C | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.CharacterLiftNorm` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.PeriodAtOne` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.TwistedRatio` | 28 | 100% | C | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.HeckeValues.TwistedValueHeights` | 33 | 100% | C | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.LiftVolumeHeight` | 34 | 100% | C | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `OneLift.TestedForms` | 37 | 100% | C | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Reduction.Data.AdmissibleData` | 83 | 82% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 | 68 |
| `Reduction.Data.Existence` | 108 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 108 |
| `Reduction.Data.FieldsAndPlaces` | 66 | 98% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 65 |
| `Reduction.Data.LevelAndTwists` | 51 | 73% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 | 9 |
| `Reduction.Data.Magnitudes` | 86 | 65% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 | 56 |
| `Reduction.Data.Sizes` | 12 | 42% | 共有 | 2 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 5 |  |
| `Reduction.IntegralTargetForms` | 6 | 67% | 共有 | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Reduction.Lattices.Colength` | 13 | 100% | A |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Reduction.Lattices.Heights` | 16 | 81% | C | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Reduction.Lattices.TwistedLattice` | 48 | 56% | 共有 | 15 | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `Reduction.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Reduction.OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `Reduction.PrimeSums` | 22 | 59% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 | 13 |
| `Reduction.ShortAndEnough` | 29 | 41% | A |  | 12 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `Reduction.Zeros.Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `Reduction.Zeros.PrimeError` | 23 | 87% | 骨格より上 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 20 |
| `Reduction.Zeros.PrimeNumberTheorem` | 11 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |
| `Spanning.Bessel.Average` | 18 | 94% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `Spanning.Bessel.Basic` | 103 | 85% | 共有 |  |  |  | 2 | 7 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  | 88 |  |
| `Spanning.Bessel.CutTailBound` | 28 | 100% | ベッセルの系 |  |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.FillingData` | 21 | 67% | ベッセルの系 |  |  |  |  |  | 14 |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Bessel.GramSection` | 55 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 55 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.LargeFunction` | 44 | 84% | ベッセルの系 |  |  |  |  |  | 37 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Bessel.MeanValue` | 35 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.OpenCellBound` | 39 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.OpenCellPairing` | 10 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.Orthonormality` | 7 | 57% | ベッセルの系 |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Bessel.SchurBound` | 12 | 100% | ベッセルの系 |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Bessel.SobolevBound` | 28 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.BesselVector` | 38 | 79% | 共有 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  | 30 |  |
| `Spanning.Frames.Correlations` | 56 | 96% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 54 |  |
| `Spanning.Frames.Densities` | 33 | 97% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 32 |  |
| `Spanning.Frames.Depth` | 43 | 56% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  | 2 |  |  | 24 |  |
| `Spanning.Frames.FiberMeasures` | 19 | 100% | B |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.FiniteDepth` | 15 | 40% | B |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.Frames.FiniteShells` | 22 | 41% | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `Spanning.Frames.FixedLines` | 40 | 88% | B |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.Frames.Gains` | 21 | 38% | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 | 8 |  | 7 |  |
| `Spanning.Frames.Lengths` | 66 | 98% | 共有 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 65 |  |
| `Spanning.Frames.Levels` | 71 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |  |
| `Spanning.Frames.OneFrame` | 30 | 57% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  | 10 |  |
| `Spanning.Frames.QuadricPlancherel` | 10 | 80% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  | 8 |  |
| `Spanning.Frames.QuadricVolumes` | 25 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  | 15 |  |
| `Spanning.Frames.RealBandLimits` | 27 | 100% | ベッセルの系 |  |  |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.RealPlaceGauge` | 71 | 100% | ベッセルの系 |  |  |  |  |  | 71 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.RealShells` | 35 | 100% | ベッセルの系 |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.Shells` | 12 | 83% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.Frames.StandardLevel` | 50 | 68% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `Spanning.Frames.TopCorrelation` | 32 | 100% | B |  |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.TopFloor` | 30 | 100% | B |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Frames.TwoGauges` | 11 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `Spanning.MainTerm.BadTypes` | 6 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.EnergyEstimate` | 17 | 100% | B |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.FillingLevel` | 34 | 44% | 共有 |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `Spanning.MainTerm.FiniteSieveSystem` | 9 | 100% | B |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.Frequencies` | 18 | 100% | B |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.GlobalSieve` | 64 | 97% | B |  |  |  | 62 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.MainTerm.GlobalToLocal` | 40 | 92% | B |  |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.MainTerm.KloostermanSum` | 13 | 100% | B |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.SiegelTopBound` | 26 | 100% | B |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.MainTerm.SieveSystem` | 23 | 83% | B |  |  |  | 19 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Multiplicities.EqualMultiplicities` | 28 | 82% | C | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 | 1 |  |
| `Spanning.Multiplicities.HeckeEigensystems` | 45 | 56% | C | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 | 15 |  |
| `Spanning.RemainingTerms.BorderedDeterminant` | 49 | 88% | 共有 |  |  |  |  | 2 |  |  | 1 |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 43 |  |
| `Spanning.RemainingTerms.Box` | 17 | 88% | 共有 |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `Spanning.RemainingTerms.ColumnLattice` | 13 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Count` | 15 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Cut` | 30 | 50% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 1 |  |
| `Spanning.RemainingTerms.Data` | 16 | 94% | 共有 |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `Spanning.RemainingTerms.Discriminants` | 48 | 56% | 共有 |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `Spanning.RemainingTerms.FrameCount` | 32 | 44% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  | 8 |  |
| `Spanning.RemainingTerms.FrameParts` | 39 | 79% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  | 6 |  |
| `Spanning.RemainingTerms.FramesOverLattice` | 17 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.Gain` | 33 | 52% | New.Filling.pairDiscriminant_sq_le |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  | 6 |  |
| `Spanning.RemainingTerms.LatticesOfCorank` | 30 | 100% | New.Filling.sum_termSize_mul_le |  |  |  |  |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.LinkLattice` | 31 | 39% | New.Filling.exists_lifts_linkDiscSq_le |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 8 |  |
| `Spanning.RemainingTerms.LinkVectors` | 19 | 89% | New.Filling.nonempty_linkSplitting |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 1 |  |
| `Spanning.RemainingTerms.OneRealPlace` | 72 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 72 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.OrbitSize` | 15 | 67% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.RemainingTerms.OrthogonalLifts` | 24 | 50% | 共有 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `Spanning.RemainingTerms.SchurOrbit` | 38 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.SchurTest` | 15 | 100% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.RemainingTerms.SiegelLemma` | 34 | 41% | 共有 |  |  |  |  |  |  |  | 12 |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `Spanning.RemainingTerms.Size` | 23 | 57% | New.Filling.enorm_amplitudeSum_mul_le |  |  |  | 1 | 13 |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Spanning.RemainingTerms.Sum` | 26 | 35% | 共有 |  |  |  |  | 1 |  |  | 8 |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `Spanning.SecondMoment.FewTranslates` | 33 | 61% | 共有 |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| `Spanning.SecondMoment.PositiveType` | 8 | 100% | B |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.SecondMoment.SpanningTheorem` | 22 | 36% | 共有 | 1 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `Spanning.Unfolding.AmplitudeSums` | 38 | 97% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `Spanning.Unfolding.BesselFormula` | 25 | 100% | New.Data.exists_poincareAt_eq_poincareMap_comp |  |  |  |  |  |  |  |  |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Unfolding.BesselLevelStructure` | 66 | 95% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 63 |  |
| `Spanning.Unfolding.Climbing` | 75 | 59% | 共有 |  |  |  | 10 |  |  |  |  |  | 18 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 44 |  |
| `Spanning.Unfolding.CutoffIntegral` | 39 | 90% | New.Filling.lintegral_classCutoff_eq_unipotentCovolume |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.FillingAdmissible` | 26 | 88% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `Spanning.Unfolding.FrameMass` | 20 | 100% | New.Data.instIsAdmissibleEFilling |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Spanning.Unfolding.Link` | 75 | 93% | 共有 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 70 |  |
| `Spanning.Unfolding.MomentBounds` | 16 | 88% | B |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `Spanning.Unfolding.Moments` | 42 | 55% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `Spanning.Unfolding.Packing` | 16 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  | 15 |  |
| `Spanning.Unfolding.PoincareSeries` | 62 | 77% | 共有 |  |  |  |  |  |  |  |  |  |  | 12 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 48 |  |
| `Spanning.Unfolding.ReducedGroups` | 28 | 79% | New.Filling.card_reducedImage_besselU |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.ReducedPoints` | 17 | 47% | New.Filling.isBoxPartitionOfUnity_reducedIndicator |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  | 8 |  |
| `Spanning.Unfolding.SeriesPeriod` | 38 | 89% | New.Data.exists_poincareAt_eq_poincareMap_comp |  |  |  |  |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Spanning.Unfolding.Setup` | 148 | 94% | 共有 |  |  |  | 3 | 2 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  | 1 |  |  |  |  |  | 139 |  |
| `Spanning.Unfolding.SquareExpansion` | 38 | 47% | 共有 |  |  |  | 5 |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `Spanning.Unfolding.TermStructure` | 72 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  | 43 |  |
| `Spanning.Unfolding.Terms` | 57 | 88% | 共有 |  |  |  |  | 5 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 50 |  |
| `UpperBound.Divisibility.ChainDatumExpansion` | 23 | 70% | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Divisibility.ChainValuation` | 13 | 62% | A |  | 8 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Divisibility.ColengthAtLevel` | 10 | 100% | A |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.HeckeEdges` | 48 | 100% | A |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.JetExponent` | 28 | 100% | A |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 15 | 100% | A |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.MarkOperator` | 17 | 100% | A |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.MarkedPrimes` | 54 | 98% | A |  | 53 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 53 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.SetupAtLevel` | 19 | 100% | A |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ValuationAtLevel` | 22 | 100% | A |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ValuationAtNonSplitPrimes` | 43 | 100% | A |  | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.AveragingMap` | 28 | 100% | A |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.DefectCount` | 37 | 100% | A |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.Depth` | 36 | 100% | A |  | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.Edges` | 35 | 100% | A |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.ElementaryDivisorTheorem` | 75 | 100% | A |  | 75 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 75 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.FrobeniusFactors` | 41 | 100% | A |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.InvariantAverage` | 71 | 100% | A |  | 71 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 71 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.PieriCone` | 23 | 100% | A |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.RootLemma` | 98 | 100% | A |  | 98 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 98 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.ElementaryDivisors.TwistingData` | 51 | 100% | A |  | 51 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 51 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Kernels.DefiniteKernelSize` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Kernels.JetConjugatesAndBounds` | 37 | 54% | New.Parameters.norm_jet_le_of_isVacuumCombination | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  | 2 |  |  |  | 13 |  |
| `UpperBound.Kernels.ThetaLiftGauge` | 22 | 45% | C | 10 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `UpperBound.Objects.AuxiliaryPair` | 88 | 93% | C | 82 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `UpperBound.Objects.CharactersAtLevel` | 6 | 67% | シーソー恒等式 |  | 1 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Objects.Columns` | 91 | 66% | 共有 |  | 27 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  | 60 | 1 |
| `UpperBound.Objects.InsertBlock` | 40 | 92% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `UpperBound.Objects.LabelsAndIndexTypes` | 39 | 64% | 共有 | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 25 | 7 |
| `UpperBound.Objects.LiftChains` | 43 | 88% | 共有 | 3 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 38 |  |
| `UpperBound.Objects.LiftLawsModuloN` | 79 | 86% | A |  | 68 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 68 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `UpperBound.Objects.Parameters` | 68 | 65% | 共有 | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 44 |  |
| `UpperBound.Objects.PoincareMap` | 14 | 64% | 共有 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `UpperBound.Objects.RowChain` | 28 | 96% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `UpperBound.Objects.Rows` | 57 | 70% | 共有 | 15 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 40 |  |
| `UpperBound.Objects.Weights` | 61 | 89% | 共有 |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 54 |  |
| `UpperBound.Seesaw.AdmissibleCombinations` | 50 | 88% | 共有 |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 44 |  |
| `UpperBound.Seesaw.AdmissibleEvaluation` | 32 | 100% | シーソー恒等式 |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.Cut` | 25 | 100% | シーソー恒等式 |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 79 | 99% | シーソー恒等式 |  |  | 78 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Seesaw.Frequency` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.GluedLevel` | 4 | 100% | シーソー恒等式 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.GoodDatum` | 24 | 100% | シーソー恒等式 |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.IntegralAsCosetSum` | 15 | 100% | シーソー恒等式 |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.LevelIdeles` | 6 | 83% | シーソー恒等式 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Seesaw.NeighbourLattice` | 91 | 100% | シーソー恒等式 |  |  | 91 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.NeighbourVacuum` | 20 | 100% | シーソー恒等式 |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.Sandwich` | 11 | 100% | シーソー恒等式 |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 23 | 100% | シーソー恒等式 |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.StandardLines` | 28 | 100% | シーソー恒等式 |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.UnfoldingStages` | 44 | 100% | シーソー恒等式 |  |  | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ArchimedeanSize` | 19 | 79% | A |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Size.ClassCount` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `UpperBound.Size.Estimates` | 20 | 70% | 共有 | 2 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `UpperBound.Size.ShortColumns` | 65 | 80% | 共有 |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 52 |  |

ファイル 304。純度 100% のファイル 187、80% 以上 238、50% 未満 18。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | C | A | シーソー恒等式 | B | New.Filling.enorm_amplitudeSum_mul_le | ベッセルの系 | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Filling.sum_termSize_mul_le | New.Parameters.exists_hasNormalForm | New.Filling.nonempty_linkSplitting | New.Data.exists_poincareAt_eq_poincareMap_comp | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Data.instIsAdmissibleEFilling | New.Filling.sqrt_secondMoment_compl_besselS_le | New.Floors.Gauge.lintegral_le_of_shells | New.Data.isNearIsometry_e₀_comp_scaledPoincare | A | New.Filling.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | New.Filling.pairDiscriminant_sq_le | New.Filling.exists_lifts_linkDiscSq_le | New.Filling.exists_isFillingData | New.Filling.card_reducedImage_besselU | New.Parameters.pairedOrbitLength_spec | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.Parameters.norm_jet_jetSeries_le_one | New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.Filling | New.Filling.HasCellRank.finrank_linkedX₀_add_sub | New.Filling.isBoxPartitionOfUnity_reducedIndicator | New.Filling.isLatticeOfRank_and_pairDiscriminant_le | New.Parameters.exists_isJetConjugation | New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | New.Data.trace_heckeOnGood_eq | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Spanning` | 3077 | 49 |  |  | 413 | 348 | 236 |  | 156 |  | 72 | 72 |  | 48 | 48 | 45 | 41 |  | 35 |  | 30 | 23 | 22 | 22 |  |  | 19 |  |  | 15 | 13 | 12 | 12 | 12 |  | 10 | 10 | 9 | 1305 |  |
| `UpperBound` | 2049 | 164 | 903 | 433 |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 903 |  |  |  |  |  |  |  | 20 |  |  | 18 |  |  |  |  |  | 2 |  |  |  | 500 | 8 |
| `Congruences` | 1722 | 1722 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Determinant` | 1091 | 1079 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `OneLift` | 787 | 780 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 6 |
| `Derivatives` | 771 | 242 | 85 | 1 |  |  |  |  |  | 80 |  |  |  |  |  |  |  | 85 |  | 33 |  |  |  |  | 20 |  |  | 18 |  |  |  |  |  |  | 8 |  |  |  | 198 | 86 |
| `Reduction` | 585 | 36 | 37 |  | 5 |  |  |  |  |  |  |  |  | 4 |  |  | 1 | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 141 | 360 |
| `Appendix` | 320 | 13 |  |  |  |  | 2 | 192 |  |  |  |  | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 61 |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| C | 4085 | 144 | 8 | Congruences 1722、Determinant 1079、OneLift 780、Derivatives 242 |
| A | 985 | 38 | 3 | UpperBound 870、Derivatives 85、Reduction 30 |
| シーソー恒等式 | 434 | 23 | 2 | UpperBound 433、Derivatives 1 |
| B | 418 | 31 | 2 | Spanning 413、Reduction 5 |
| New.Filling.enorm_amplitudeSum_mul_le | 348 | 18 | 1 | Spanning 348 |
| ベッセルの系 | 238 | 14 | 2 | Spanning 236、Appendix 2 |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 192 | 8 | 1 | Appendix 192 |
| New.Filling.sum_termSize_mul_le | 156 | 14 | 1 | Spanning 156 |
| New.Parameters.exists_hasNormalForm | 80 | 5 | 1 | Derivatives 80 |
| New.Filling.nonempty_linkSplitting | 72 | 7 | 1 | Spanning 72 |
| New.Data.exists_poincareAt_eq_poincareMap_comp | 72 | 4 | 1 | Spanning 72 |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 52 | 1 | 1 | Appendix 52 |
| New.Data.instIsAdmissibleEFilling | 52 | 7 | 2 | Spanning 48、Reduction 4 |
| New.Filling.sqrt_secondMoment_compl_besselS_le | 48 | 5 | 1 | Spanning 48 |
| New.Floors.Gauge.lintegral_le_of_shells | 45 | 5 | 1 | Spanning 45 |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | 43 | 7 | 3 | Spanning 41、Reduction 1、UpperBound 1 |
| A | 40 | 10 | 2 | UpperBound 33、Reduction 7 |
| New.Filling.lintegral_classCutoff_eq_unipotentCovolume | 35 | 1 | 1 | Spanning 35 |
| New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | 33 | 2 | 1 | Derivatives 33 |
| New.Filling.pairDiscriminant_sq_le | 30 | 2 | 1 | Spanning 30 |
| New.Filling.exists_lifts_linkDiscSq_le | 23 | 2 | 1 | Spanning 23 |
| New.Filling.exists_isFillingData | 22 | 2 | 1 | Spanning 22 |
| New.Filling.card_reducedImage_besselU | 22 | 1 | 1 | Spanning 22 |
| New.Parameters.pairedOrbitLength_spec | 20 | 1 | 1 | Derivatives 20 |
| New.Parameters.norm_jet_le_of_isVacuumCombination | 20 | 1 | 1 | UpperBound 20 |
| New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | 19 | 3 | 1 | Spanning 19 |
| New.Parameters.norm_jet_jetSeries_le_one | 18 | 4 | 1 | Derivatives 18 |
| New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq | 18 | 2 | 1 | UpperBound 18 |
| New.Floors.Gauge.lintegral_mul_invDepthWeight_le | 15 | 2 | 1 | Spanning 15 |
| New.Filling | 13 | 3 | 1 | Spanning 13 |
| New.Filling.HasCellRank.finrank_linkedX₀_add_sub | 12 | 2 | 1 | Spanning 12 |
| New.Filling.isBoxPartitionOfUnity_reducedIndicator | 12 | 4 | 1 | Spanning 12 |
| New.Filling.isLatticeOfRank_and_pairDiscriminant_le | 12 | 4 | 1 | Spanning 12 |
| New.Parameters.exists_isJetConjugation | 10 | 2 | 2 | Derivatives 8、UpperBound 2 |
| New.Floors.Gauge.pivotL1Norm_sq_le_of_deep | 10 | 3 | 1 | Spanning 10 |
| New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads | 10 | 2 | 1 | Spanning 10 |
| New.Data.trace_heckeOnGood_eq | 10 | 3 | 2 | Spanning 9、Reduction 1 |


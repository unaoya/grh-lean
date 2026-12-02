# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### New.Data.integral_forms_long_of_targetIndexNorm_le：`New.Data.integral_forms_long_of_targetIndexNorm_le`（4692）

- `New.Data.integral_forms_long_of_targetIndexNorm_le` ［4692］ ｛LowerBound.TheoremC｝
  - `New.exists_isRegularFamily` → `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` ［1971］ ｛LowerBound.RegularFamily、LowerBound.RegularFamily.TwistAtOnePrime｝
    - `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` ［1162］ ｛LowerBound.RegularFamily.DenominatorForLifts｝
      - `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` ［1144］ ｛LowerBound.RegularFamily.DenominatorForLifts｝
        - `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` ［527］ ｛GoodTwists.Denominators.RibetOperators｝
          - `New.Selmer.exists_isCommonRibetElement_ellVal_le` → `New.Selmer.ribet_columns` ［221］ ｛GoodTwists.Denominators.RibetOperators、GoodTwists.Denominators.RibetElement｝
            - `New.Selmer.exists_isCommonRibetElement_addVal_le` ［135］ ｛GoodTwists.Ribet.RibetLemma｝
              - `New.Selmer.nonempty_characterRows` ［33］ ｛GoodTwists.Ribet.RibetMatrices｝
                - `New.Selmer.exists_mem_fittingIdeal_character` → `New.Selmer.exists_mul_prod_X_mem_fittingIdeal` ［8］ ｛GoodTwists.Ribet.RibetMatrices、GoodTwists.Ribet.TriangleFitting｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 12、計 24 宣言）
              - `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det` ［28］ ｛GoodTwists.Ribet.RibetLemma｝
                - `New.Selmer.exists_ribet_element_of_tied_rows` ［16］ ｛GoodTwists.Ribet.RibetMethod｝
                  - `New.Selmer.exists_ribet_polynomial` ［6］ ｛GoodTwists.Ribet.RibetMethod｝
                    - （小さい子 2、計 5 宣言）
                  - （小さい子 8、計 9 宣言）
                - `New.Selmer.exists_mulVec_eq_add_mul_of_mem_tiedRows` → `New.Selmer.tieIdeal_le` ［9］ ｛GoodTwists.Ribet.RibetLemma、GoodTwists.Ribet.TiedRows｝
                  - （小さい子 4、計 4 宣言）
                - （小さい子 2、計 2 宣言）
              - `New.Selmer.exists_tiedRows_addVal_det_le` ［6］ ｛GoodTwists.Ribet.RibetMatrices｝
                - （小さい子 5、計 5 宣言）
              - （小さい子 57、計 67 宣言）
            - `New.Selmer.mainLatticeSelmerBound_spec` ［18］ ｛GoodTwists.Denominators.RibetElement｝
              - `New.Selmer.crystallineColength_le_sum_dualDefect` → `New.Selmer.relLength_ribetCocycles_le` → `New.Selmer.relLength_le_of_comesFromClass` ［11］ ｛GoodTwists.Denominators.TraceRelations、GoodTwists.LocalLoss.TateDualBound ×2｝
                - （小さい子 5、計 5 宣言）
              - （小さい子 3、計 6 宣言）
            - `New.Selmer.hasTriangleCost_of_isCharacterCocycle` → `New.Selmer.hasTriangleCost_tateTwist` ［9］ ｛GoodTwists.Denominators.TraceRelations、GoodTwists.PrimeTriangles.TateTwistCocycles｝
              - （小さい子 6、計 7 宣言）
            - `New.Selmer.eventually_exists_twistedLattice_and_block_lattices` ［6］ ｛GoodTwists.Denominators.RibetElement｝
              - （小さい子 2、計 5 宣言）
            - （小さい子 44、計 51 宣言）
          - `New.Selmer.exists_taylorWilesPlaces_hasRootChain` ［145］ ｛GoodTwists.Denominators.TaylorWilesPlaces｝
            - `New.Selmer.exists_isPrimeTriangle` → `New.Selmer.exists_isPrimeTriangle_on_testPoints` → `New.Selmer.exists_isPrimeTriangle_on_testPoints_exact` ［127］ ｛GoodTwists.PrimeTriangles.TrianglePrimes ×3｝
              - `New.Selmer.TriangleEntry.exists_forall_mayFollow` ［35］ ｛GoodTwists.PrimeTriangles.TrianglePrimes｝
                - `New.Selmer.TriangleEntry.exists_mayFollow` ［29］ ｛GoodTwists.PrimeTriangles.TrianglePrimes｝
                  - `New.Selmer.exists_isKummerMap_notMem_span` → `New.Selmer.exists_card_lt_finrank_kummerReductions` ［14］ ｛GoodTwists.PrimeTriangles.TrianglePrimes、GoodTwists.PrimeTriangles.KummerMaps｝
                    - （小さい子 8、計 11 宣言）
                  - `New.Selmer.exists_separating_element` → `_private.New.GoodTwists.PrimeTriangles.TrianglePrimes.0.New.Selmer.separatingConjugation_compl_spec` ［9］ ｛GoodTwists.PrimeTriangles.TrianglePrimes ×2｝
                    - （小さい子 1、計 4 宣言）
                  - （小さい子 3、計 5 宣言）
                - （小さい子 5、計 5 宣言）
              - `New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow` ［15］ ｛GoodTwists.PrimeTriangles.TrianglePrimes｝
                - `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` → `New.Selmer.IsKummerMap.sum_eq_zero` ［9］ ｛GoodTwists.PrimeTriangles.KummerMaps ×2｝
                  - （小さい子 3、計 5 宣言）
                - （小さい子 5、計 5 宣言）
              - （小さい子 64、計 73 宣言）
            - `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` ［17］ ｛GoodTwists.Denominators.TaylorWilesPlaces｝
              - `New.Selmer.eventually_exists_hasRootChain` → `New.Selmer.exists_rootChainIntegralFactor` ［10］ ｛GoodTwists.Denominators.HeckeStrings ×2｝
                - （小さい子 4、計 7 宣言）
              - （小さい子 4、計 6 宣言）
          - `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm` ［137］ ｛GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie｝
            - `New.Patching.BaseLevel.tiedTopCoefficient_spec` → `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm` ［124］ ｛GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie ×2｝
              - `New.Patching.BaseLevel.exists_deformed_norm_family_of_higman` ［108］ ｛GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily｝
                - `New.Patching.BaseLevel.deformedNormFamily_spec` ［68］ ｛GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily｝
                  - `New.Patching.BaseLevel.tameTraceDerivative_spec` ［49］ ｛GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily｝
                    - `New.Patching.TaylorWilesPlaces.LocalChoice.transfer_indLine` → `New.Patching.transfer_comp_firstEntry` → `New.Patching.transfer_firstEntry` ［7］ ｛GoodTwists.AuxiliaryHecke.TiedTraces、GoodTwists.AuxiliaryHecke.OnePrime ×2｝
                      - （小さい子 2、計 4 宣言）
                    - `New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace` ［5］ ｛GoodTwists.AuxiliaryHecke.TiedTraces｝
                      - （小さい子 2、計 4 宣言）
                    - （小さい子 28、計 36 宣言）
                  - （小さい子 10、計 18 宣言）
                - （小さい子 34、計 39 宣言）
              - （小さい子 10、計 12 宣言）
            - （小さい子 9、計 12 宣言）
          - `New.Selmer.exists_prod_sub_det_one_sub_eq_zero` ［5］ ｛GoodTwists.Denominators.RibetOperators｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 18、計 18 宣言）
        - `New.Selmer.summand_defect_le_at_place` ［527］ ｛LowerBound.RegularFamily.CrystallineDefectData｝
          - `New.Selmer.normLength_dualDefect_le_of_isSummandClass` ［503］ ｛GoodTwists.LiftRepresentations.CrystallineDefect｝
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
            - `New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` → `New.Lift.hasCupExponent_of_isTameType` ［45］ ｛GoodTwists.LiftRepresentations.CrystallineDefect、GoodTwists.Lifting.CupOrthogonalityBounds｝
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
            - `New.Lift.KummerChart.PairingSide.wittFst_kerWithOrders_spec` ［8］ ｛GoodTwists.Lifting.SidePoints｝
              - （小さい子 4、計 7 宣言）
            - `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_killsCokernel` → `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_jumps_nonpos` ［8］ ｛GoodTwists.Lifting.DeepPoints ×2｝
              - （小さい子 3、計 4 宣言）
            - `New.Lift.KummerChart.exists_isDepthStep` ［6］ ｛GoodTwists.Lifting.KisinOrders｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 170、計 199 宣言）
          - `New.Selmer.eventually_exists_lettersReadThick_of_admissibleData` ［10］ ｛LowerBound.RegularFamily.CrystallineDefectData｝
            - （小さい子 4、計 9 宣言）
          - （小さい子 13、計 13 宣言）
        - `New.Selmer.baseLevelOfLabels_spec` ［25］ ｛GoodTwists.LiftRepresentations.BaseLevelOfLabel｝
          - `New.Selmer.IsFormOfType.isRepOfType_normalisedRep` ［9］ ｛GoodTwists.LiftRepresentations.BaseLevelOfLabel｝
            - （小さい子 7、計 8 宣言）
          - （小さい子 12、計 15 宣言）
        - `New.Selmer.exists_linearMap_eq_smul_mem_integralForm` ［12］ ｛GoodTwists.Denominators.DenominatorBound｝
          - `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts` ［6］ ｛GoodTwists.Denominators.DenominatorBound｝
            - （小さい子 2、計 5 宣言）
          - （小さい子 5、計 5 宣言）
        - `New.Selmer.eventually_exists_inClass_sum_dualDefect_le` ［7］ ｛GoodTwists.Denominators.TraceRelations｝
          - （小さい子 5、計 6 宣言）
        - （小さい子 37、計 45 宣言）
      - `New.Selmer.exists_operator_ellVal_le_liftValuationBound` ［5］ ｛GoodTwists.Denominators.DenominatorBound｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 9、計 12 宣言）
    - `New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` → `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe` ［545］ ｛LowerBound.RegularFamily.Twisting.TwistingTheorem ×2｝
      - `New.Selmer.exists_anticyclotomic_twist` ［377］ ｛GoodTwists.Selmer.GeneralTheorem｝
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
        - （小さい子 28、計 32 宣言）
      - `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` → `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` ［65］ ｛LowerBound.RegularFamily.Twisting.LValueSystems ×2｝
        - `New.Data.CriticalPair.criticalTwistMeasure_spec` ［35］ ｛LowerBound.RegularFamily.Twisting.ClassSums｝
          - `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` → `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` ［19］ ｛LowerBound.RegularFamily.Twisting.ClassSums、ThetaLift.PairLifts.AlgebraicPartIntegrality｝
            - `New.Data.CriticalPair.integralAlgebraicPart_eq_sum` ［5］ ｛ThetaLift.PairLifts.AlgebraicPartIntegrality｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 7、計 9 宣言）
          - `New.Data.CriticalPair.isTwistMeasure_detPeriodMeasure` ［14］ ｛LowerBound.RegularFamily.Twisting.ClassSums｝
            - `New.Data.CriticalPair.detPeriod_mul_upsilonU1_insert` → `New.Rows.detPeriod_insert` ［7］ ｛LowerBound.RegularFamily.Twisting.ClassSums、GoodTwists.Periods.DeterminantKernel｝
              - （小さい子 2、計 5 宣言）
            - （小さい子 4、計 6 宣言）
          - （小さい子 1、計 1 宣言）
        - `New.Selmer.stickelbergerOfTwistMeasure` ［6］ ｛LowerBound.RegularFamily.Twisting.LValueSystems｝
          - （小さい子 2、計 5 宣言）
        - `New.Selmer.exists_groupRingEval_eq_of_isIntegralMeasure` ［5］ ｛LowerBound.RegularFamily.Twisting.LValueSystems｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 14、計 15 宣言）
      - `New.Selmer.exists_selmerData_isTorsionLevel` → `New.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum` ［29］ ｛LowerBound.RegularFamily.Twisting.TwistingTheorem、LowerBound.RegularFamily.Twisting.MainSummands｝
        - `New.Selmer.IsConjSelfDualWithInertiaBounds.normLength_congruenceTerm_le` → `New.Selmer.congruenceTerm_le` ［8］ ｛LowerBound.RegularFamily.Twisting.MainSummands、GoodTwists.Selmer.SelmerData｝
          - （小さい子 4、計 4 宣言）
        - `New.Selmer.IsConjSelfDualWithInertiaBounds.normLength_placeTerms_add_firstPrimeTerms_le` ［6］ ｛LowerBound.RegularFamily.Twisting.MainSummands｝
          - （小さい子 4、計 5 宣言）
        - （小さい子 6、計 13 宣言）
      - （小さい子 67、計 71 宣言）
    - `New.Selmer.mainSummandRep_spec` → `New.Selmer.IsRepOfType.isMainSummandLike_twistByChar` → `New.Selmer.IsRepOfType.isMainSummandLike` ［36］ ｛GoodTwists.LiftRepresentations.RowsFromEigensystems ×2、GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels｝
      - `New.Selmer.IsLiftSetting.commonRootExponent_spec` ［12］ ｛GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels｝
        - `New.Selmer.IsLiftSetting.commonRootExponent_primitive_spec` ［7］ ｛GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels｝
          - （小さい子 6、計 6 宣言）
        - （小さい子 4、計 4 宣言）
      - （小さい子 15、計 17 宣言）
    - `New.Selmer.exists_isMainSummand_descentPair` ［12］ ｛LowerBound.RegularFamily.MainSummands｝
      - `New.Selmer.isMainSummandWeights_descentPair` → `New.Selmer.isMainSummandWeights_of_piecewiseParameter` ［6］ ｛LowerBound.RegularFamily.MainSummands、GoodTwists.LiftRepresentations.JumpBounds｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 3、計 5 宣言）
    - `New.Selmer.denominatorLe_range_goodLift` → `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` → `New.Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` → `New.Data.finrank_goodForm_inf_eigenPart_eq` → `New.Data.exists_heckeProjection_coordinates` ［12］ ｛LowerBound.RegularFamily.ProjectionForLifts ×2、AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2、AutomorphicForm.FormSpaces.HeckeEigensystems｝
      - （小さい子 2、計 4 宣言）
    - `New.Selmer.DenominatorLe.norm_inner_starProjection_le` → `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` → `New.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv` ［10］ ｛ThetaLift.PairLifts.CentralAction ×3｝
      - （小さい子 5、計 6 宣言）
    - `New.Selmer.mainPairSummandRep_spec` ［5］ ｛LowerBound.RegularFamily.MainSummands｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 161、計 187 宣言）
  - `New.Exchange.exchange_identity` ［308］ ｛Exchange.ExchangeIdentity｝
    - `New.Exchange.exchange_of_matches` ［94］ ｛Exchange.PlaneDescent.StandardExchange｝
      - `New.Exchange.exists_standardExchangeAt_of_even_rank` ［85］ ｛Exchange.PlaneDescent.StandardExchange｝
        - `New.Exchange.IsWittBump.standardExchangeAt_spec` ［42］ ｛Exchange.TopOfTower.ArchimedeanData｝
          - `New.Exchange.IsWittBump.isPeriodIdentity` ［7］ ｛Exchange.TopOfTower.ArchimedeanData｝
            - （小さい子 6、計 6 宣言）
          - `New.Exchange.norm_sq_and_standardExchangeAt_of_periodIdentity` ［6］ ｛Exchange.TopOfTower.ParabolicThetaPeriods｝
            - （小さい子 2、計 5 宣言）
          - （小さい子 22、計 28 宣言）
        - `New.Exchange.exists_standardExchangeAt_removePlanes` → `New.Exchange.exists_standardExchangeAt_removePlane` → `New.Exchange.removePlaneVector_spec` → `New.Exchange.StandardExchangeAt.of_planeConstantTerm_eq` ［11］ ｛Exchange.PlaneDescent.RemovingPlanes ×4｝
          - （小さい子 1、計 4 宣言）
        - `New.Exchange.exists_contDiff_witt_and_bump` ［7］ ｛Exchange.TopOfTower.SmoothWittData｝
          - （小さい子 3、計 6 宣言）
        - （小さい子 24、計 24 宣言）
      - （小さい子 4、計 8 宣言）
    - `New.Exchange.standardExchangeAt_of_periodIdentity` ［61］ ｛Exchange.TopOfTower.ParabolicThetaPeriods｝
      - `New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity` ［49］ ｛Exchange.TopOfTower.ParabolicThetaPeriods｝
        - `_private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_zero_outsideRealClass` → `New.Exchange.centreCoeff_eq_zero_of_not_representedBy` ［22］ ｛Exchange.TopOfTower.ParabolicThetaPeriods、Exchange.TopOfTower.FourierVanishingOutsideNegativeCone｝
          - `New.Exchange.exists_isometry_fock_functional_eq_zero` ［15］ ｛Exchange.TopOfTower.FourierVanishingOutsideNegativeCone｝
            - `New.Exchange.eq_zero_of_stabilizer_fixes_polyVector` → `New.Exchange.eval_eq_zero_of_rotation_fixed` ［8］ ｛Exchange.TopOfTower.FourierVanishingOutsideNegativeCone ×2｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 5、計 6 宣言）
          - （小さい子 5、計 5 宣言）
        - `_private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_mul_at_selfDualGram` → `New.Exchange.exists_integral_thetaTerm_eq_of_periods` ［16］ ｛Exchange.TopOfTower.ParabolicThetaPeriods ×2｝
          - （小さい子 12、計 12 宣言）
        - `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero` ［5］ ｛Exchange.TopOfTower.ParabolicThetaTerms｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 5、計 5 宣言）
      - `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched` ［10］ ｛Exchange.MatchedFunctions.StableSpacesStandardData｝
        - `New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum` ［5］ ｛Exchange.MatchedFunctions.StableSpacesStandardData｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 4、計 4 宣言）
      - （小さい子 1、計 1 宣言）
    - `New.Exchange.exists_normalizedEqualRankPeriod_eq_const` ［48］ ｛Exchange.EqualRankPeriod.NormalizedPeriod｝
      - `New.Exchange.exists_cone_scaling_ramifiedThetaIntegral` ［28］ ｛Exchange.EqualRankPeriod.ConeImage｝
        - `New.Exchange.exists_hasPosMellinTransform_mulVec_eq_smul` ［10］ ｛Exchange.EqualRankPeriod.ConeImage｝
          - `New.Exchange.hasPosMellinTransform_comp_scaledIsotropicOrbitPoint` ［5］ ｛Exchange.EqualRankPeriod.ConeImage｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 4、計 4 宣言）
        - （小さい子 14、計 17 宣言）
      - `New.Exchange.exists_positive_normalizedEqualRankPeriod_const` ［16］ ｛Exchange.EqualRankPeriod.NormalizedPeriod｝
        - `New.Exchange.exists_normalizedEqualRankPeriod_ne_zero` ［10］ ｛Exchange.EqualRankPeriod.NormalizedPeriod｝
          - （小さい子 3、計 9 宣言）
        - （小さい子 2、計 5 宣言）
      - （小さい子 2、計 3 宣言）
    - `New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference` ［22］ ｛Exchange.MatchedFunctions.EquivariantDifference｝
      - `New.Exchange.exists_linear_ramifiedThetaIntegral` → `New.Exchange.sameSectionPairs.exists_linear_factor` ［9］ ｛Exchange.MatchedFunctions.EquivariantDifference、Exchange.MatchedFunctions.MatchingPartners｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 11、計 12 宣言）
    - `New.AreMatched.mem_sameSectionPairs` ［8］ ｛Exchange.MatchedFunctions.MatchingPartners｝
      - （小さい子 6、計 7 宣言）
    - `New.Exchange.matchedLocalReduction_spec` ［6］ ｛Exchange.ExchangeIdentity｝
      - （小さい子 5、計 5 宣言）
    - `New.Exchange.match_mem_of_stdColDatum` ［6］ ｛Exchange.MatchedFunctions.StableSpacesStandardData｝
      - （小さい子 3、計 5 宣言）
    - `New.Exchange.sameSectionPairs` ［5］ ｛Exchange.MatchedFunctions.MatchingPartners｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 49、計 57 宣言）
  - `New.Data.mainPairTestCoefficient_spec` ［303］ ｛LowerBound.HeckeValues.TestFormPairings｝
    - `New.Data.sharpnessVacuumScale_spec` ［258］ ｛JetEstimates.Sharpness.AdmissibleData｝
      - `New.Data.sharpnessVacuumScale_spec_of_degreeConditions` ［242］ ｛JetEstimates.Sharpness.AdmissibleData｝
        - `New.sharpnessVacuumScale_spec_of_tightFrame` ［158］ ｛JetEstimates.Sharpness.BoundAttained｝
          - `New.leastValLE_twelve_of_couplings` ［129］ ｛JetEstimates.Sharpness.GeneralCases｝
            - `New.CMLattice.leastValLE_six_of_isCouplingFamily` ［51］ ｛ThetaFunction.LeastValuation｝
              - `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily` ［46］ ｛ThetaFunction.LeastValuation.Couplings｝
                - `New.IsCouplingFamily.norm_coeff_pairExponent` ［29］ ｛ThetaFunction.LeastValuation.Couplings｝
                  - `New.IsCouplingFamily.norm_coeff_powerDegree` → `New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` ［15］ ｛ThetaFunction.LeastValuation.Couplings ×2｝
                    - `New.residue_coeff_pderiv_couplingSum_eq` ［6］ ｛ThetaFunction.General.CouplingNormalForm｝
                      - （小さい子 2、計 5 宣言）
                    - （小さい子 5、計 6 宣言）
                  - `New.copyDeriv_spec` ［7］ ｛ThetaFunction.LeastValuation.Couplings｝
                    - （小さい子 4、計 6 宣言）
                  - （小さい子 6、計 6 宣言）
                - （小さい子 12、計 16 宣言）
              - （小さい子 4、計 4 宣言）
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
          - `New.Data.partnerMinSum_le` ［7］ ｛NumberTheory.Size.NearPairs｝
            - （小さい子 5、計 6 宣言）
          - `New.Data.powerDegree_add_partnerDegree_le_of_isNearPair` ［5］ ｛JetEstimates.Sharpness.AdmissibleData｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 20、計 22 宣言）
        - `New.Data.levelFrame_spec` ［17］ ｛JetEstimates.Sharpness.LevelFrame｝
          - `New.Data.shortPairedOrbit_spec` → `New.Data.le_b_of_eq_dualResolutionFactor` ［9］ ｛JetEstimates.Sharpness.LevelFrame ×2｝
            - （小さい子 4、計 7 宣言）
          - `New.Parameters.unitLinearVector_spec` ［5］ ｛ThetaFunction.TightFrames.UnitLinearForm｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 2、計 2 宣言）
        - （小さい子 28、計 29 宣言）
      - `New.Data.IsDegreeInWeightInterval.toSharpnessDegreeConditions` → `New.Data.error_le_padicValNat_lossProduct` ［9］ ｛JetEstimates.Sharpness.AdmissibleData、NumberTheory.Size.NearPairs｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 6、計 6 宣言）
    - `New.Data.monomialKernelTestForm_spec` ［27］ ｛LowerBound.HeckeValues.TestFormPairings｝
      - `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` ［7］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 3、計 6 宣言）
      - `New.Data.inner_pointForm_kernelForm` ［7］ ｛LowerBound.HeckeValues.TestFormPairings｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 6、計 12 宣言）
    - `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le` → `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le_classBound` ［8］ ｛ThetaLift.PairLifts.AlgebraicPartJetBounds ×2｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.Data.isComparisonOperator_comparisonOp` ［297］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
    - `New.Rows.periodLift_injective` → `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` ［88］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.ProductsSpan｝
      - `New.Data.carrierCoefficientIntegral_spec` ［34］ ｛LowerBound.ComparisonOperators.ProductsSpan｝
        - `New.Data.averagedKernelDatum_error_le` → `New.Rows.averagedKernelDatum_spec` ［14］ ｛LowerBound.ComparisonOperators.ProductsSpan、LowerBound.ComparisonOperators.SparseThetaSums｝
          - （小さい子 5、計 9 宣言）
        - （小さい子 15、計 19 宣言）
      - `New.Data.integrable_mul_holMinorsPi` ［5］ ｛LowerBound.ComparisonOperators.ThetaKernelIsolation｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 37、計 46 宣言）
    - `New.Rows.isIntegralAndSmall_firstFactor` → `New.Data.leftSideSeriesScale_spec` ［24］ ｛LowerBound.ComparisonOperators.FirstFactorPairings、LowerBound.CarrierForms.FirstFactorBounds｝
      - `New.Data.weylGauge_modKernelBilin_stackedDetProdCoords_le_one` ［7］ ｛LowerBound.CarrierForms.FirstFactorKernelBounds｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 13、計 15 宣言）
    - `New.Rows.twistFactor_mul_inner_adjoint_glue` → `New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral` ［23］ ｛LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluingMap｝
      - `New.Rows.conj_normalizedDescent_glue` → `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm` → `New.Rows.DividedSplitting.normalizedDescent_productForm` ［12］ ｛LowerBound.ComparisonOperators.GluingMap、LowerBound.ComparisonGeometry.GluedForms ×2｝
        - （小さい子 4、計 8 宣言）
      - （小さい子 4、計 6 宣言）
    - `New.Data.isOrthogonalToFalseLifts_comparisonOp` → `New.Rows.isOrthogonalToFalseLifts_glue_periodLift` → `New.Rows.thetaKernelPairing_adjoint_glue_eq_zero` → `New.Rows.sum_slice_eq_zero_of_mem_falseLiftsAt` ［17］ ｛LowerBound.ComparisonOperators.OperatorHeight、LowerBound.ComparisonOperators.GluingMaps、LowerBound.ComparisonOperators.GluedFalseLiftPeriods ×2｝
      - `New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero` ［5］ ｛LowerBound.FalseLifts.PeriodVanishing｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 3、計 7 宣言）
    - `New.Data.hasWeightNormSqLeIf_stackedDetProd` ［16］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
      - `New.Data.hasWeightNormSqLeIf_stackedDet` ［9］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
        - （小さい子 5、計 8 宣言）
      - `New.HasWeightNormSqLeIf.prod` ［6］ ｛LowerBound.ComparisonGeometry.LineCoordinates｝
        - （小さい子 5、計 5 宣言）
    - `New.Data.normSqAt_comparisonOp_le` ［16］ ｛LowerBound.ComparisonOperators.OperatorHeight｝
      - `New.Rows.normSqAt_glue_le` ［6］ ｛LowerBound.ComparisonOperators.GluingMapBounds｝
        - （小さい子 3、計 5 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` → `New.Data.stdClassSum_thirdExchangeKernel_eq_productDatum` → `New.Exchange.stdClassSum_rowStabilizer_eq` ［12］ ｛LowerBound.CarrierForms.ClassSumExchanges ×2、Exchange.DefiniteSpace.CarrierClassSumIntegrals｝
      - （小さい子 3、計 6 宣言）
    - `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` ［9］ ｛LowerBound.CarrierForms.ClassSumExchanges｝
      - （小さい子 7、計 8 宣言）
    - `New.Data.comparisonOp_mem_integralForm` → `New.Rows.glue_mem_integralForm` ［7］ ｛LowerBound.ComparisonOperators.OperatorHeight、LowerBound.ComparisonOperators.GluingMapBounds｝
      - （小さい子 2、計 5 宣言）
    - `New.Data.coe_adjoint_singleLift` ［5］ ｛ThetaLift.SingleLifts.AdjointThetaLift｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 69、計 79 宣言）
  - `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` → `New.Data.span_short_lifts_eq_top` ［179］ ｛LowerBound.AuxiliaryFormSpanning、LowerBound.AuxiliaryForms.SpanningForms｝
    - `New.Data.lowerChain_integral_and_weylNormSq_le` ［68］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
      - `New.Data.dualPairing_eq_mul_lastPathPeriod` → `New.Data.integral_lowerChainUpTo_eq_lastPathPeriod` → `New.Data.IsFlatRestriction.integral_eq_firstPathPeriod` → `New.Data.diagonalPeriodForm_transposedChain_eq` ［17］ ｛LowerBound.AuxiliaryForms.SpanningForms ×2、LowerBound.AuxiliaryForms.FirstPath、LowerBound.AuxiliaryForms.GridFirstColumns｝
        - `New.Data.pairing_transposedChain_eq_sum` ［5］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 3、計 5 宣言）
      - `New.Data.lastPathPeriodTermCount_spec` ［13］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
        - `New.Data.IsPathDatum.sum_lastPathPairing_omega_invariant` ［5］ ｛LowerBound.AuxiliaryForms.LastPathClassSums｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 5、計 7 宣言）
      - `New.Data.lastPathPeriodDenominator_spec` ［7］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
        - （小さい子 3、計 6 宣言）
      - `New.Data.norm_lastPathPeriod_le` ［7］ ｛LowerBound.AuxiliaryForms.SpanningForms｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 21、計 23 宣言）
    - `New.Data.flatRestriction_range_eq_top` → `New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero` → `New.Data.gridRestrictionPoint_spec` ［66］ ｛LowerBound.AuxiliaryForms.FirstPath ×2、LowerBound.AuxiliaryForms.DeepLevelVanishing｝
      - `New.Exchange.peterssonRestrictPoint_spec` → `New.Exchange.eq_zero_of_petersson_translate_eq_zero` ［52］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction ×2｝
        - `New.Exchange.norm_le_half_of_le_firstMinimum` ［35］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
          - `New.Exchange.norm_realConv_translatedCoeff_le` ［29］ ｛LowerBound.AuxiliaryForms.DeepLevelRestriction｝
            - `New.Exchange.norm_poincare_period_sub_le` ［22］ ｛LowerBound.AuxiliaryForms.DeepLevelPeriods｝
              - （小さい子 15、計 21 宣言）
            - （小さい子 6、計 6 宣言）
          - （小さい子 4、計 5 宣言）
        - （小さい子 12、計 15 宣言）
      - `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` ［8］ ｛DiscreteSeries.StationaryPeriod｝
        - （小さい子 7、計 7 宣言）
      - （小さい子 2、計 2 宣言）
    - `New.Data.gridLevelForm_eq_map_transposedChain` ［5］ ｛LowerBound.AuxiliaryForms.FirstPath｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 30、計 37 宣言）
  - `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` → `New.Rows.stdClassSum_gramForm_eq_zero` → `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` ［141］ ｛LowerBound.FalseLifts.PeriodVanishing、LowerBound.FalseLifts.KernelPeriodVanishing ×2｝
    - `New.Rows.descentsVanish_hyperbolicSum` ［131］ ｛LowerBound.FalseLifts.DescentTowerVanishing｝
      - `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate` ［109］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
        - `New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio` ［41］ ｛LowerBound.FalseLifts.DescentKernelAverages｝
          - `New.DescentPair.eq_smul_translatedBlockFn` ［14］ ｛LowerBound.FalseLifts.DescentPointActions｝
            - `New.DescentPair.translatedBlockLevel_spec` ［6］ ｛LowerBound.FalseLifts.DescentPointActions｝
              - （小さい子 5、計 5 宣言）
            - （小さい子 6、計 7 宣言）
          - （小さい子 18、計 26 宣言）
        - `New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio` ［38］ ｛LowerBound.FalseLifts.InitialDescentVanishing｝
          - `New.exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio` ［11］ ｛LowerBound.FalseLifts.FiniteAdelicCosets｝
            - （小さい子 6、計 10 宣言）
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
      - （小さい子 2、計 2 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.exists_transfersPeriods_first_last` ［140］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
    - `New.Data.exists_transfersPeriods_of_turn` ［112］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.Data.Corner.IsTurn.isPathDatum_turned` ［35］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
        - `New.Data.Corner.IsTurn.turned_tupleAction` ［8］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
          - （小さい子 7、計 7 宣言）
        - `New.Data.Corner.IsTurn.areMatched_columnFourier` → `New.Exchange.areMatched_matchOf` ［8］ ｛LowerBound.AuxiliaryForms.TurnedPathData、Exchange.Squares.InvertibleCompletions｝
          - （小さい子 4、計 5 宣言）
        - （小さい子 14、計 18 宣言）
      - `New.Data.exists_transfersPeriods_diagonal` ［32］ ｛LowerBound.AuxiliaryForms.DiagonalTurnKernels｝
        - （小さい子 23、計 31 宣言）
      - `New.Data.exists_transfersPeriods_off_diagonal` ［8］ ｛LowerBound.AuxiliaryForms.TurnPeriodTransfer｝
        - （小さい子 5、計 7 宣言）
      - `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower` ［5］ ｛LowerBound.AuxiliaryForms.TurnPeriodTransfer｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.Corner.IsTurn.sum_eq_of_squareLaw` ［5］ ｛LowerBound.AuxiliaryForms.TurnedPathData｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 26、計 26 宣言）
    - `New.Data.firstLastPathDatum_spec` ［23］ ｛LowerBound.AuxiliaryForms.DiagonalTurns｝
      - `New.TwoGridPath.turn_induction` ［8］ ｛LowerBound.GridPaths.Paths｝
        - （小さい子 3、計 7 宣言）
      - （小さい子 10、計 14 宣言）
    - （小さい子 3、計 4 宣言）
  - `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` ［93］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant｝
    - `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` → `New.Data.exists_inner_chain_eq` ［34］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant ×2｝
      - `New.Data.exists_inner_weightedChain_eq` → `New.Exchange.IsTriangle.exists_inner_weightedChain_eq` ［16］ ｛LowerBound.ChainDeterminants.RallisProductDeterminant、LinearAlgebra.WeightedTriangleChains｝
        - （小さい子 8、計 14 宣言）
      - `New.Data.lastLevelIndexFactors_spec` ［7］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 4、計 6 宣言）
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
  - `New.Data.exists_isTriangle` ［74］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
    - `New.Data.exists_triangleTransposedLift_adjoint_comm` ［32］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
      - `New.Data.exists_triangleLift_triangleReversedLift_comm` ［11］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 6、計 10 宣言）
      - `New.Data.exists_inner_triangleReversedLift_eq` ［5］ ｛LowerBound.ChainDeterminants.ChainGramForms｝
        - （小さい子 3、計 4 宣言）
      - （小さい子 13、計 15 宣言）
    - （小さい子 31、計 41 宣言）
  - `New.Exchange.one_square_identity_of_isEdgeFamily` ［47］ ｛Exchange.Squares｝
    - `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` ［42］ ｛Exchange.Squares｝
      - `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul` ［28］ ｛Exchange.Squares｝
        - `New.Exchange.exists_integral_upIntegrand_eq_mul_integral_lift` ［8］ ｛Exchange.Squares.ComposedLifts｝
          - （小さい子 5、計 7 宣言）
        - `New.Exchange.integral_integral_sum_downIntegrand` ［5］ ｛Exchange.Squares.ComposedLifts｝
          - （小さい子 3、計 4 宣言）
        - （小さい子 14、計 14 宣言）
      - （小さい子 11、計 13 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale` ［32］ ｛Exchange.DefiniteClassSums｝
    - `New.Exchange.exists_twistedClassSum_comparison` → `New.Exchange.standardFrameDeterminantPoly_classSum` ［26］ ｛Exchange.DefiniteSpace.DeterminantKernels ×2｝
      - `New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval` ［18］ ｛Exchange.DefiniteSpace.DeterminantKernels｝
        - `New.Exchange.exists_stackedDetProd_eq_sum_unitary` ［9］ ｛Exchange.DefiniteSpace.DeterminantKernels｝
          - （小さい子 7、計 8 宣言）
        - `New.Exchange.determinantCircleCoefficient_spec` ［5］ ｛Exchange.DefiniteSpace.DeterminantKernels｝
          - （小さい子 1、計 4 宣言）
        - （小さい子 3、計 3 宣言）
      - （小さい子 5、計 5 宣言）
    - （小さい子 5、計 5 宣言）
  - `New.Rows.exists_gluingLattices` → `New.Rows.DividedSplitting.exists_isGlued` ［24］ ｛LowerBound.ComparisonOperators.GluingData、LowerBound.ComparisonGeometry.GluedLattices｝
    - `New.Rows.DividedSplitting.isGlued_gluedLatticeFromFactors` ［11］ ｛LowerBound.ComparisonGeometry.GluedLattices｝
      - （小さい子 7、計 10 宣言）
    - （小さい子 10、計 11 宣言）
  - `New.Data.norm_map_normalizedMainPairReciprocal_one_le` → `New.Data.norm_map_untwistedNormMultiplier_le` ［24］ ｛LowerBound.HeckeValues.MainPairReciprocal、LowerBound.HeckeValues.UntwistedPairNorm｝
    - `New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` → `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` ［18］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2｝
      - `New.Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` → `New.Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` → `New.LValueData.map_pairLift` ［11］ ｛ThetaLift.PairLifts.PairLiftConjugateNorm ×2、ThetaLift.PairLifts.PairLiftGaloisEquivariance｝
        - （小さい子 4、計 5 宣言）
      - （小さい子 5、計 5 宣言）
    - （小さい子 4、計 4 宣言）
  - `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` → `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` → `New.Data.normSqAt_starProjection_range_goodLift_le` ［21］ ｛LowerBound.SingleLiftVolumeReciprocal、LowerBound.ComparisonOperators.OperatorHeight ×2｝
    - `New.DescentPair.normSqAt_starProjection_le` ［8］ ｛ThetaLift.DescentPair.FalseLifts｝
      - （小さい子 5、計 7 宣言）
    - （小さい子 2、計 4 宣言）
  - `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` ［20］ ｛LowerBound.TheoremC｝
    - `New.Data.sum_regularProjectionLogBound_le` ［5］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 2、計 4 宣言）
    - `New.Data.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget` ［5］ ｛LowerBound.RegularFamily.LocalExponents｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 8、計 9 宣言）
  - `New.Rows.modKernelScale_spec` ［16］ ｛ThetaLift.Kernels.DefiniteKernelSize｝
    - `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` ［8］ ｛ThetaLift.Kernels.DefiniteKernelSize｝
      - （小さい子 4、計 7 宣言）
    - （小さい子 5、計 7 宣言）
  - `New.Data.isBranchingPairing_lastPathBranching` ［16］ ｛LowerBound.AuxiliaryForms.LastPathData｝
    - `New.Data.gridParam_interlace` ［8］ ｛YoungDiagram.GridInterlacing｝
      - （小さい子 7、計 7 宣言）
    - `New.Exchange.branchingPairingMatrix_spec` ［7］ ｛LowerBound.AuxiliaryForms.LastPathData｝
      - （小さい子 5、計 6 宣言）
  - `New.LValueData.inner_pairLift_self_eq_L` ［16］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
    - `New.LValueData.inner_thetaLift_constForm_self` ［6］ ｛ThetaLift.PairLifts.CharacterLiftNorm｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 9 宣言）
  - `New.TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq` → `New.TwistedLattice.nnnorm_padic_scaled_det_gram_le_minorNorm_mul` → `New.TwistedLattice.nnnorm_padic_det_gram_le_minorNorm_mul` → `New.nnnorm_padic_det_gram_le_coordinateMinorNorm_mul` ［14］ ｛ProductFormula.ProductFormula ×3、ProductFormula.CoordinateGram｝
    - （小さい子 5、計 8 宣言）
  - `New.Data.triangleFirstLiftRallis_spec` ［13］ ｛LowerBound.ChainDeterminants.FirstTriangleLift｝
    - （小さい子 6、計 12 宣言）
  - `New.Data.fitsParams_descentPair` → `New.Data.paramsCorrespond_descentPair` ［11］ ｛ThetaLift.SingleLifts.DescentPairOfData ×2｝
    - （小さい子 6、計 9 宣言）
  - `New.Data.exists_firstPathPeriodTransfer` → `New.Data.isProportional_lastPathPeriod` ［11］ ｛LowerBound.AuxiliaryForms.SpanningForms、LowerBound.AuxiliaryForms.LastPathPeriods｝
    - （小さい子 5、計 9 宣言）
  - `New.Data.isPathDatum_firstPathDatum` ［11］ ｛LowerBound.AuxiliaryForms.GridFirstColumns｝
    - （小さい子 5、計 10 宣言）
  - `New.DescentPair.isSharp_blockDatum` ［9］ ｛ThetaLift.DescentPair.ThetaLift｝
    - （小さい子 4、計 8 宣言）
  - `New.DescentPair.blockDatum_eq_sum_modDatum` ［7］ ｛ThetaLift.DescentPair.AuxiliaryPair｝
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
  - `New.Exchange.exists_mul_stdClassSum_modKernelStdSpace_eq_one` ［5］ ｛Exchange.DefiniteClassSums｝
    - （小さい子 2、計 4 宣言）
  - `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq` ［5］ ｛NumberTheory.LValues.TwistRatio.LValueRatios｝
    - （小さい子 2、計 4 宣言）
  - `New.DescentPair.chosenGLRep` ［5］ ｛ThetaLift.DescentPair.AuxiliaryPair｝
    - （小さい子 3、計 4 宣言）
  - `New.Data.norm_padic_normalizedLiftVolumeReciprocal_le` ［5］ ｛LowerBound.SingleLiftVolumeReciprocal｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 756、計 837 宣言）

### New.Data.exists_targetMinorCoordinates_projectedPoincare：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（1094）

- `New.Data.exists_targetMinorCoordinates_projectedPoincare` ［1094］ ｛UpperBound.ProjectedPoincareLocalBounds｝
  - `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` → `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` ［604］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation、UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
    - `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` ［563］ ｛AutomorphicForm.SourceForms.HeckeEdgeCoordinates｝
      - `New.FrobeniusCycle.elementary_divisors` ［491］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
        - `New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator` ［472］ ｛ElementaryDivisors.ElementaryDivisorTheorem｝
          - `New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction` ［439］ ｛ElementaryDivisors.Factorization.Colength｝
            - `New.FrobeniusCycle.exists_edgeConditionData` ［327］ ｛ElementaryDivisors.Factorization.EdgeConditions｝
              - `New.FrobeniusCycle.defectAverage_spec` ［106］ ｛ElementaryDivisors.Averaging.AveragingMap｝
                - `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies` → `New.FrobeniusCycle.abs_weight_div_sub_defect_le` ［29］ ｛ElementaryDivisors.Averaging.AveragingMap ×2｝
                  - `New.FrobeniusCycle.abs_defect_sub_copyWeight_le` ［19］ ｛ElementaryDivisors.Averaging.FrobeniusFactors｝
                    - `New.FrobeniusCycle.substitutionOperator_conj_mem_gaussFiltration` ［12］ ｛ElementaryDivisors.Averaging.FrobeniusFactors｝
                      - （小さい子 7、計 11 宣言）
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 5、計 8 宣言）
                - `New.Average.invariantAverage_spec` ［25］ ｛LinearAlgebra.LeviSchur.InvariantAverage｝
                  - （小さい子 13、計 24 宣言）
                - `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub` ［11］ ｛ElementaryDivisors.Averaging.AveragingMap｝
                  - （小さい子 7、計 10 宣言）
                - `New.FrobeniusCycle.substitutionOperator_map_eq_conj` → `New.FrobeniusCycle.substitutionLetterMatrix_map` ［7］ ｛ElementaryDivisors.Averaging.FrobeniusFactors ×2｝
                  - （小さい子 3、計 5 宣言）
                - `New.FrobeniusCycle.substitutionOperator_mem` ［5］ ｛ElementaryDivisors.Averaging.FrobeniusFactors｝
                  - （小さい子 3、計 4 宣言）
                - `New.FrobeniusCycle.partialAverage_empty` ［5］ ｛ElementaryDivisors.Averaging.AveragingMap｝
                  - （小さい子 1、計 4 宣言）
                - （小さい子 19、計 23 宣言）
              - `New.FrobeniusCycle.defect_nonpos_of_extreme_term` ［79］ ｛ElementaryDivisors.Pieri.RootLemma｝
                - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le` ［66］ ｛ElementaryDivisors.Pieri.RootLemma｝
                  - `New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem` ［17］ ｛ElementaryDivisors.Pieri.RootLemma｝
                    - `New.FrobeniusCycle.RootAt.shiftCoeff_aeval_swapTransvection_X` ［5］ ｛ElementaryDivisors.Pieri.RootLemma｝
                      - （小さい子 3、計 4 宣言）
                    - （小さい子 8、計 11 宣言）
                  - （小さい子 44、計 48 宣言）
                - （小さい子 12、計 12 宣言）
              - `New.FrobeniusCycle.index_mul_finrank_defectConditions_le` ［66］ ｛ElementaryDivisors.BoundedDefect.DefectCount｝
                - `New.FrobeniusCycle.exists_defectSlabDegrees` → `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le` ［31］ ｛ElementaryDivisors.BoundedDefect.DefectLatticePoints ×2｝
                  - `New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab` ［12］ ｛ElementaryDivisors.BoundedDefect.DefectLatticePoints｝
                    - （小さい子 6、計 11 宣言）
                  - `New.FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos` ［7］ ｛ElementaryDivisors.BoundedDefect.DefectLatticePoints｝
                    - （小さい子 4、計 6 宣言）
                  - （小さい子 6、計 7 宣言）
                - `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab` → `New.prod_mul_volume_real_inter_degreeSlab` → `New.volume_real_inter_degreeSlab_eq_signed_sum` ［22］ ｛ElementaryDivisors.BoundedDefect.DefectCount、LinearAlgebra.InterlacingGeometry.PieriCone ×2｝
                  - （小さい子 9、計 14 宣言）
                - （小さい子 10、計 12 宣言）
              - `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` → `New.FrobeniusCycle.pow_add_dvd_of_le_defect` ［9］ ｛ElementaryDivisors.Pieri.LargeDefectDivisibility ×2｝
                - （小さい子 3、計 5 宣言）
              - （小さい子 59、計 66 宣言）
            - `New.FrobeniusCycle.exists_basis_det_dvd` ［54］ ｛ElementaryDivisors.Factorization.EndDeterminants｝
              - `New.FrobeniusCycle.sum_finrank_deepForms_le` ［48］ ｛ElementaryDivisors.DeepForms.Dimension｝
                - `New.FrobeniusCycle.exists_monomialWeight_ge_of_mem_deepForms` ［41］ ｛ElementaryDivisors.DeepForms.Dimension｝
                  - `New.FrobeniusCycle.entryDotPolynomial_spec` ［7］ ｛ElementaryDivisors.DeepForms.Dimension｝
                    - （小さい子 4、計 6 宣言）
                  - `New.FrobeniusCycle.specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow` ［5］ ｛ElementaryDivisors.DeepForms.Dimension｝
                    - （小さい子 3、計 4 宣言）
                  - （小さい子 24、計 28 宣言）
                - （小さい子 6、計 6 宣言）
              - （小さい子 2、計 5 宣言）
            - `New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span` ［17］ ｛ElementaryDivisors.Factorization.NearInverse｝
              - `New.FrobeniusCycle.pow_dvd_pairingMap_mul_nearInverse_sub_smul_one` ［5］ ｛ElementaryDivisors.Factorization.NearInverse｝
                - （小さい子 2、計 4 宣言）
              - （小さい子 8、計 11 宣言）
            - （小さい子 33、計 40 宣言）
          - `New.Average.adjointWeight_spec` ［5］ ｛LinearAlgebra.LeviSchur.AdjointWeights｝
            - （小さい子 3、計 4 宣言）
          - （小さい子 24、計 27 宣言）
        - （小さい子 16、計 18 宣言）
      - `New.Columns.HeckeEdges.heckeSplit_apply_rep` ［8］ ｛ElementaryDivisors.General.HeckeEdges｝
        - （小さい子 4、計 7 宣言）
      - （小さい子 59、計 63 宣言）
    - `New.Data.IsMarked.markedFrobeniusCycle` ［7］ ｛NumberTheory.Fields.MarkedPlaces｝
      - （小さい子 4、計 6 宣言）
    - `New.Data.isLargeDegree_of_le_card` ［6］ ｛UpperBound.Divisibility.ExceptionalPrimes.MarkOperator｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 20、計 23 宣言）
  - `New.Data.localSourceModule_spec` ［313］ ｛UpperBound.Divisibility.LocalDivisibility｝
    - `New.Data.gaugeLe_compositeLift_at_N` ［91］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
      - `New.Data.gluedDoubleLiftChainFactor_spec` ［56］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime｝
        - `New.IsSplitLevel.compUpTo_gluedLift_eq_smul` ［31］ ｛ThetaLift.UpperRow.LiftLawsModuloN｝
          - `New.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator` → `New.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum` ［9］ ｛ThetaLift.UpperRow.LiftLawsModuloN ×2｝
            - （小さい子 7、計 7 宣言）
          - （小さい子 15、計 21 宣言）
        - `New.Data.liftInPairs_gluedDoubleLiftDatum` → `New.IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` ［9］ ｛ThetaLift.UpperRow.LiftsAtLevelPrime、ThetaLift.Chains.Gluing｝
          - （小さい子 5、計 7 宣言）
        - （小さい子 11、計 15 宣言）
      - `New.Data.gaugeLe_compositeLift_at_N_mul` ［19］ ｛UpperBound.Divisibility.LevelPrime.ValuationAtLevel｝
        - `New.Data.schrodingerOpAtN_directDatum_mem_raises` ［9］ ｛UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation｝
          - （小さい子 5、計 8 宣言）
        - （小さい子 4、計 9 宣言）
      - （小さい子 15、計 15 宣言）
    - `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` → `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` ［72］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation ×2｝
      - `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` ［58］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
        - `New.Data.IsWeakChainDatum.datumTransferProduct_spec` ［38］ ｛UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes｝
          - `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises` → `New.omega_ofSplitPlaces_mem_raises_of_neighbors` ［18］ ｛UpperBound.Divisibility.NeighborLiftValuation ×2｝
            - （小さい子 10、計 13 宣言）
          - `New.Data.IsWeakChainDatum.heckeTransferCoeff_spec` → `New.Data.heckeTransferCoeff_spec` → `New.Data.chainTransferCoeff_spec` → `New.Data.scaledLiftTransferCoeff_spec` ［10］ ｛ThetaLift.UpperRow.HeckeTransfer ×4｝
            - （小さい子 3、計 5 宣言）
          - （小さい子 8、計 9 宣言）
        - （小さい子 15、計 19 宣言）
      - （小さい子 6、計 9 宣言）
    - `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss` ［68］ ｛JetEstimates.Divisibility.VacuumJetBounds｝
      - `New.Parameters.norm_jet_minorProd_le_of_charges_factorialLoss` ［58］ ｛JetEstimates.Divisibility.MinorJetDivisibility｝
        - `New.exists_congruenceDirectionInputs` ［35］ ｛JetEstimates.Divisibility.NullFrames｝
          - `New.directionRowOperations_congruence_spec` ［14］ ｛JetEstimates.Divisibility.NullFrames｝
            - （小さい子 9、計 13 宣言）
          - （小さい子 18、計 20 宣言）
        - （小さい子 11、計 22 宣言）
      - （小さい子 5、計 9 宣言）
    - `New.Data.le_divisibilityBound` ［28］ ｛UpperBound.Divisibility.GainComparison｝
      - `New.le_divisibilityBound_for_diagrams` ［14］ ｛UpperBound.Divisibility.DiagramComparison｝
        - （小さい子 8、計 13 宣言）
      - `_private.New.UpperBound.Divisibility.GainComparison.0.New.Data.diagramComparisonLoss_le_loss_div` ［7］ ｛UpperBound.Divisibility.GainComparison｝
        - （小さい子 4、計 6 宣言）
      - （小さい子 5、計 6 宣言）
    - `New.Data.upIntegralExponent_spec` ［5］ ｛UpperBound.Divisibility.LevelPrime.ColengthAtLevel｝
      - （小さい子 1、計 4 宣言）
    - `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` ［5］ ｛UpperBound.Divisibility.RestrictedChainValuation｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 39、計 43 宣言）
  - `New.Data.exists_sourceColengthNorms` ［17］ ｛UpperBound.ProjectedPoincareLocalBounds｝
    - `New.Data.exists_exceptionalSourceCoordinates` ［8］ ｛UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates｝
      - （小さい子 3、計 7 宣言）
    - （小さい子 5、計 8 宣言）
  - `New.Data.targetIndexNorm_projectedPoincare_le` ［10］ ｛UpperBound.ProjectedPoincareMinors｝
    - （小さい子 4、計 9 宣言）
  - `New.Data.upOperator_mem_sourceForm` ［9］ ｛AutomorphicForm.SourceForms.LevelPrimeSourceForms｝
    - （小さい子 5、計 8 宣言）
  - （小さい子 120、計 140 宣言）

### New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le：`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（615）

- `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` → `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` ［615］ ｛MainInequality.Application.SecondMoment ×2｝
  - `New.BesselSeriesData.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` ［429］ ｛PoincareMap.SecondMoment｝
    - `New.BesselSeriesData.sum_secondMoment_le` ［423］ ｛PoincareMap.SecondMoment｝
      - `New.BesselSeriesData.secondMoment_fixer_openCell_le` → `New.BesselSeriesData.linkSecondMoment_openCell_le` ［391］ ｛PoincareMap.AmplitudeBlocks.FixerBounds、PoincareMap.MainTerm.OpenCellMoment｝
        - `New.BesselSeriesData.sum_norm_sum_cosetAmplitude_sq_le` ［345］ ｛PoincareMap.MainTerm.OpenCellMoment｝
          - `New.BesselSeriesData.re_sum_bandLimit_mul_sieveForm_le` ［103］ ｛PoincareMap.MainTerm.GlobalSieve｝
            - `New.BesselSeriesData.densitySum_le` → `New.BesselSeriesData.densitySum_succ_le_mul_densitySum_add` → `New.BesselSeriesData.densitySum_succ_le` ［27］ ｛PoincareMap.MainTerm.GlobalSieve ×3｝
              - `New.BesselSeriesData.sum_ratPoint_le_mul_add_integral_of_fourier_le` ［17］ ｛PoincareMap.MainTerm.AdelicPoisson｝
                - `New.BesselSeriesData.integral_stdAddChar_mul_extendToAdeles` ［6］ ｛PoincareMap.MainTerm.AdelicPoisson｝
                  - （小さい子 2、計 5 宣言）
                - （小さい子 10、計 10 宣言）
              - （小さい子 3、計 4 宣言）
            - `_private.New.PoincareMap.MainTerm.GlobalSieve.0.New.BesselSeriesData.boundsDecay_prod_of_frequencyScaleBound_le` → `New.BesselSeriesData.sum_frequencies_le` ［27］ ｛PoincareMap.MainTerm.GlobalSieve、PoincareMap.MainTerm.AdelicPoisson｝
              - `New.sum_height_inv_cube_le` → `New.sum_weight_filter_denominator_eq_le` ［19］ ｛NumberTheory.Fields.FrequencySums ×2｝
                - `New.sum_coset_weight_le` ［9］ ｛NumberTheory.Fields.FrequencySums｝
                  - （小さい子 5、計 8 宣言）
                - （小さい子 7、計 7 宣言）
              - （小さい子 4、計 5 宣言）
            - `New.BesselSeriesData.sq_sum_globalWeight_le` → `New.BesselSeriesData.sum_globalWeight_le` ［13］ ｛PoincareMap.MainTerm.GlobalSieve ×2｝
              - （小さい子 7、計 9 宣言）
            - （小さい子 32、計 35 宣言）
          - `New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` ［63］ ｛PoincareMap.MainTerm.SiegelStep.Gram｝
            - `New.BesselSeriesData.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` ［58］ ｛PoincareMap.MainTerm.SiegelStep｝
              - `New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` ［30］ ｛PoincareMap.MainTerm.SiegelStep｝
                - `New.BesselSeriesData.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_weightedOrbitalPairingSum` → `New.BesselSeriesData.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude` ［24］ ｛PoincareMap.MainTerm.SiegelStep、PoincareMap.MainTerm.Localization｝
                  - `New.Floors.IntegralPlace.IsLargeLatticeData.leftTranslateCorrelation_besselVector_apply` ［7］ ｛PoincareMap.LocalDensities.FinitePlaces.LastEntry.KloostermanSum｝
                    - （小さい子 3、計 6 宣言）
                  - `New.BesselSeriesData.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul` ［7］ ｛PoincareMap.MainTerm.Localization｝
                    - （小さい子 6、計 6 宣言）
                  - （小さい子 7、計 7 宣言）
                - （小さい子 2、計 5 宣言）
              - `New.BesselSeriesData.IsFillingData.siegel_sum_le_lintegral_sphere` ［16］ ｛PoincareMap.MainTerm.SiegelStep｝
                - `New.BesselSeriesData.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure` → `New.BesselSeriesData.normDensity_indicator_eq_mul` ［10］ ｛PoincareMap.MainTerm.SiegelStep ×2｝
                  - （小さい子 4、計 7 宣言）
                - （小さい子 5、計 5 宣言）
              - （小さい子 8、計 11 宣言）
            - （小さい子 2、計 4 宣言）
          - `New.BesselSeriesData.IsFillingData.sieveSystem_vectorFixerOnPlaces` ［45］ ｛PoincareMap.MainTerm.FiniteSieve.SieveSystem｝
            - `New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity` ［15］ ｛PoincareMap.LocalDensities.FinitePlaces.LastEntry.LastEntryDensity｝
              - `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric` → `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral` ［7］ ｛PoincareMap.LocalDensities.FinitePlaces.LastEntry.LastEntryDensity、PoincareMap.LocalDensities.FinitePlaces.LastEntry.ScaledOrbitalIntegrals｝
                - （小さい子 3、計 5 宣言）
              - `New.Floors.HyperbolicBasis.integral_floorQuadricMeasure_top` → `New.Floors.HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart` ［6］ ｛PoincareMap.LocalDensities.FinitePlaces.LastEntry.FiberMeasures ×2｝
                - （小さい子 4、計 4 宣言）
              - （小さい子 1、計 1 宣言）
            - `New.BesselSeriesData.IsFillingData.norm_floorForm_div_massRatio_le` → `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le` ［9］ ｛PoincareMap.MainTerm.FiniteSieve.SieveSystem、PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
              - （小さい子 2、計 6 宣言）
            - `New.BesselSeriesData.IsFillingData.norm_floorForm_div_le_vectorFixerOnPlaces` ［5］ ｛PoincareMap.MainTerm.FiniteSieve.SieveSystem｝
              - （小さい子 2、計 4 宣言）
            - （小さい子 12、計 15 宣言）
          - `New.BesselSeriesData.IsFillingData.vectorFixerOnPlaces_spec` ［29］ ｛PoincareMap.MainTerm.FiniteSieve.FixedLines｝
            - `New.BesselSeriesData.IsFillingData.onePlaceVectorFixer_spec` ［12］ ｛PoincareMap.MainTerm.FiniteSieve.FixedLines｝
              - `New.BesselSeriesData.IsFillingData.massIntegral_mul_le_of_relIndex_eq` ［5］ ｛PoincareMap.MainTerm.FiniteSieve.FixedLines｝
                - （小さい子 4、計 4 宣言）
              - （小さい子 5、計 6 宣言）
            - `New.BesselSeriesData.IsFillingData.massIntegral_pi_mul_le` → `New.BesselSeriesData.IsFillingData.massIntegral_pi_eq` ［10］ ｛PoincareMap.MainTerm.FiniteSieve.FixedLines ×2｝
              - （小さい子 4、計 7 宣言）
            - （小さい子 5、計 6 宣言）
          - `New.BesselSeriesData.sieve_constant_le` ［6］ ｛PoincareMap.MainTerm.Constants｝
            - （小さい子 4、計 5 宣言）
          - `New.Floors.IntegralPlace.IsLargeLatticeData.fiberPairingMultipliers_mem_nhds` ［6］ ｛PoincareMap.LocalDensities.FinitePlaces.LastEntry.LastEntryDensity｝
            - （小さい子 2、計 5 宣言）
          - （小さい子 77、計 92 宣言）
        - `New.BesselSeriesData.exists_amplitudeSum_eq_sum_cosetAmplitude` ［12］ ｛PoincareMap.MainTerm.BigCell｝
          - （小さい子 7、計 11 宣言）
        - `New.BesselSeriesData.HasNonzeroLeadingFrameMinorsAtSomePlace.leadingMinor_ne_zero` ［6］ ｛PoincareMap.MainTerm.BigCell｝
          - （小さい子 3、計 5 宣言）
        - （小さい子 22、計 24 宣言）
      - `New.BesselSeriesData.sum_outsideOpenCell_le` → `New.BesselSeriesData.sum_leadingMinor_eq_zero_le` → `New.card_mul_sum_det_eq_zero_le` ［12］ ｛PoincareMap.AmplitudeBlocks.ClosedReductions ×2、PoincareMap.Abstract.PositiveType｝
        - （小さい子 3、計 6 宣言）
      - `New.BesselSeriesData.secondMoment_fixer_univ_le` ［5］ ｛PoincareMap.AmplitudeBlocks.FixerBounds｝
        - （小さい子 2、計 4 宣言）
      - （小さい子 13、計 14 宣言）
    - （小さい子 5、計 5 宣言）
  - `New.Data.filling_hasBesselLocalBounds` → `New.Data.besselSystem_hasLocalBounds` ［146］ ｛BesselPoincare.LocalBesselSystems ×2｝
    - `New.Floors.cutBesselLocalCorrelation_spec` ［137］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
      - `New.Floors.RealPlaceSizes.gauge` ［27］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
        - `New.Floors.RealPlaceSizes.scaledInvKernelProjectionNormSq_spec` ［16］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
          - `New.Floors.kernelEigenFrame_lintegral_le` ［5］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
            - （小さい子 4、計 4 宣言）
          - （小さい子 8、計 10 宣言）
        - （小さい子 9、計 10 宣言）
      - `New.Floors.IsCutBessel.hasInverseVolumeLowerBound_of_notMem` ［19］ ｛PoincareMap.LocalDensities.RealPlace.RealShells｝
        - `New.Floors.RealPlaceSizes.stableProducts_eq` → `New.Floors.infDualInducedNormSqSum_lt_iff` ［9］ ｛PoincareMap.LocalDensities.RealPlace.DualLengths ×2｝
          - （小さい子 2、計 4 宣言）
        - （小さい子 9、計 9 宣言）
      - `New.Floors.IsCutBessel.norm_floorForm_zero_le` ［17］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
        - `New.Floors.IsCutBessel.setLIntegral_quotientPairing_sq_le` ［8］ ｛PoincareMap.LocalDensities.RealPlace.RealBandLimits｝
          - （小さい子 4、計 7 宣言）
        - （小さい子 8、計 8 宣言）
      - `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul` ［17］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge｝
        - `New.Floors.RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul` → `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar` → `New.Floors.lintegral_dualColumnGaussian_ascConv` ［10］ ｛PoincareMap.LocalDensities.RealPlace.RealPlaceGauge、PoincareMap.LocalDensities.RealPlace.HeisenbergHaar ×2｝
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
    - （小さい子 4、計 7 宣言）
  - `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` ［10］ ｛PoincareMap.LocalDensities.Places.FrameCorrelations｝
    - （小さい子 4、計 9 宣言）
  - （小さい子 22、計 26 宣言）

### シーソー恒等式：`New.Data.seesaw_identity`（482）

- `New.Data.seesaw_identity` ［482］ ｛UpperBound.Seesaw.SeesawIdentity｝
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
  - `New.Data.isInvariant_seesawDatum` → `New.Data.cutSum_comp_smul` → `New.Data.cutSumAt_smul` → `New.Data.smul_mem_cutPoints_iff` ［12］ ｛UpperBound.Seesaw.AdmissibleChainData、UpperBound.Seesaw.WeightedLevelClasses ×3｝
    - （小さい子 4、計 6 宣言）
  - `New.Data.exists_positiveStageCuts` → `New.Data.isIntegralBoundedOrbitCover_coverCut` → `New.Seesaw.coverCut_spec` ［11］ ｛UpperBound.Seesaw.WeightedLevelClasses ×2、AutomorphicForm.General.IntegralAsCosetSum｝
    - （小さい子 2、計 4 宣言）
  - `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 5、計 5 宣言）
  - `New.Seesaw.GradeZeroPart.splitting` ［6］ ｛ThetaLift.EdgePairs.Evaluation｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 132、計 147 宣言）

### New.BesselSeriesData.enorm_amplitudeSum_mul_le：`New.BesselSeriesData.enorm_amplitudeSum_mul_le`（373）

- `New.BesselSeriesData.enorm_amplitudeSum_mul_le` → `New.BesselSeriesData.enorm_amplitudeSum_le_tsum_orbitBoundAtMaxGauge` ［373］ ｛PoincareMap.RemainingTerms.Sum、PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
  - `New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound` ［366］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
    - `New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound_top` ［203］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
      - `New.BesselSeriesData.enorm_integral_besselKernel_le` → `New.BesselSystem.enorm_integral_pairKernel_cut_le` → `New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le` ［184］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize、PoincareMap.RealPlace.OpenCell.OpenCellPairing ×2｝
        - `New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le` ［171］ ｛PoincareMap.RealPlace.OpenCell.OpenCellPairing｝
          - `New.BesselSystem.openCellBound_spec` ［127］ ｛PoincareMap.RealPlace.OpenCell.OpenCellBound｝
            - `New.BesselSystem.gramKernelBound_spec` ［108］ ｛PoincareMap.RealPlace.OpenCell.OpenCellBound｝
              - `New.BesselSystem.isL2Contraction_gramSection` ［83］ ｛PoincareMap.RealPlace.OpenCell.OpenCellBound｝
                - `New.RealPlace.lintegral_gramSection_integral_le` ［77］ ｛PoincareMap.RealPlace.OpenCell.SobolevBound｝
                  - `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords` ［68］ ｛PoincareMap.RealPlace.OpenCell.SobolevBound｝
                    - `New.RealPlace.lintegral_lintegral_gramSection_le` → `New.RealPlace.lintegral_gramSection_le` ［37］ ｛PoincareMap.RealPlace.OpenCell.SobolevBound、PoincareMap.RealPlace.OpenCell.MeanValue｝
                      - `New.RealPlace.leGramFibre_gramSectionMeasure` ［28］ ｛PoincareMap.RealPlace.OpenCell.MeanValue｝
                        - `New.RealPlace.lintegral_eq_dualFrameOfGram_mul` → `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram` ［6］ ｛PoincareMap.RealPlace.OpenCell.MeanValue ×2｝
                          - （小さい子 4、計 4 宣言）
                        - （小さい子 18、計 21 宣言）
                      - （小さい子 4、計 4 宣言）
                    - `New.RealPlace.HasDerivWords.gramSectionWordDeriv_spec` → `New.RealPlace.gramSectionMulLogDeriv_spec` → `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` → `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le` → `New.RealPlace.norm_sectionMatrix_le_pow` ［14］ ｛PoincareMap.RealPlace.OpenCell.SobolevBound ×2、PoincareMap.RealPlace.OpenCell.GramSection ×3｝
                      - （小さい子 5、計 5 宣言）
                    - （小さい子 13、計 16 宣言）
                  - （小さい子 8、計 8 宣言）
                - （小さい子 4、計 5 宣言）
              - `New.norm_inv_mul_le_of_besselLength_le` ［5］ ｛PoincareMap.RealPlace.OpenCell.OpenCellBound｝
                - （小さい子 1、計 4 宣言）
              - （小さい子 17、計 19 宣言）
            - `New.RealPlace.gramSectionShift_spec` → `New.RealPlace.gramSectionTransport_spec` ［6］ ｛PoincareMap.RealPlace.OpenCell.OpenCellBound、PoincareMap.RealPlace.OpenCell.GramSection｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 11、計 12 宣言）
          - （小さい子 37、計 43 宣言）
        - （小さい子 6、計 7 宣言）
      - `New.BesselSeriesData.prod_pairingBoundSq_le` ［7］ ｛PoincareMap.RemainingTerms.Data.OrbitSize｝
        - （小さい子 3、計 6 宣言）
      - （小さい子 6、計 11 宣言）
    - `New.BesselSeriesData.enorm_amplitudeSum_le_of_termDiscNorm_le` ［152］ ｛PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize｝
      - `New.BesselSeriesData.tsum_amplitudeMajorant_orbit_le` → `New.BesselSeriesData.sq_tsum_amplitudeMajorant_doubleCoset_le` → `New.BesselSeriesData.tsum_schurIntegral_le` ［132］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit ×3｝
        - `New.BesselSeriesData.schurProductMajorant_spec` ［46］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit｝
          - `New.BesselSeriesData.HasCellRank.schurLocalMajorant_spec` → `New.BesselSeriesData.schurLocalMajorant_spec_of_mem_frameBox` → `New.RealPlace.volumeRatioMajorant_spec` ［34］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit ×2、PoincareMap.RemainingTerms.Schur.OneRealPlace｝
            - `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` → `New.RealPlace.IsNegativeBasis.volumeRatio_eq` ［13］ ｛PoincareMap.RemainingTerms.Schur.OneRealPlace ×2｝
              - （小さい子 6、計 8 宣言）
            - （小さい子 14、計 18 宣言）
          - （小さい子 8、計 11 宣言）
        - `New.BesselSeriesData.lintegral_boxCutoff_le_of_average` ［7］ ｛PoincareMap.RemainingTerms.Schur.SchurTest｝
          - （小さい子 5、計 6 宣言）
        - `New.BesselSeriesData.tsum_orbit_le_of_isLatticeTranslate` ［5］ ｛PoincareMap.RemainingTerms.Schur.SchurOrbit｝
          - （小さい子 4、計 4 宣言）
        - （小さい子 54、計 67 宣言）
      - （小さい子 14、計 19 宣言）
    - （小さい子 10、計 10 宣言）
  - （小さい子 2、計 5 宣言）

### New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le：`New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le`（200）

- `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le` ［200］ ｛PoincareMap.RemainingTerms.PairSizeBounds｝
  - `New.BesselSeriesData.sum_pairDiscriminant_inv_le` ［188］ ｛PoincareMap.RemainingTerms.Count.Count｝
    - `New.BesselSeriesData.sum_pairDiscriminant_inv_le_tsum` ［111］ ｛PoincareMap.RemainingTerms.Count.Count｝
      - `New.BesselSeriesData.encard_nearTermsWithBesselFactor_overLattice_le` ［98］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
        - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_le` ［92］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
          - `_private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_frameProducts_eq` ［81］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
            - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_le_termLattice` ［74］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
              - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_conjTranspose_mul_eq` ［55］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
                - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_framePartX₀_eq` ［34］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice｝
                  - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_sharedIsotropicCoords_eq` → `_private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.exists_frameImage_mul_eq_of_sub_mem` → `New.BesselSeriesData.exists_mem_classUnipotent₀_frameImage_mul_eq` ［20］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice ×2、PoincareMap.RemainingTerms.Count.FrameCount｝
                    - （小さい子 10、計 12 宣言）
                  - `New.BesselSeriesData.HasDistinctFrameOrbits.encard_range_sharedIsotropicCoords_le` → `New.BesselSeriesData.HasCellRank.norm_sharedIsotropicCoords_le` ［11］ ｛PoincareMap.RemainingTerms.Count.FramesOverLattice、PoincareMap.RemainingTerms.Count.FrameCount｝
                    - （小さい子 5、計 8 宣言）
                  - （小さい子 2、計 2 宣言）
                - `New.BesselSeriesData.HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem` ［7］ ｛PoincareMap.RemainingTerms.Count.FrameParts｝
                  - （小さい子 2、計 6 宣言）
                - （小さい子 11、計 13 宣言）
              - （小さい子 11、計 18 宣言）
            - （小さい子 6、計 6 宣言）
          - （小さい子 9、計 10 宣言）
        - （小さい子 4、計 5 宣言）
      - （小さい子 12、計 12 宣言）
    - `New.BesselSeriesData.sum_discriminant_inv_le` ［69］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
      - `New.BesselSeriesData.sum_tsum_discWeightIfRowVanishes_le` ［48］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
        - `New.BesselSeriesData.tsum_index_saturatedLattice_le` → `New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le` → `New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le` ［18］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank、PoincareMap.RemainingTerms.Data.Discriminants ×2｝
          - `New.Filling.submoduleZeta_pi_le` ［8］ ｛PoincareMap.RemainingTerms.Data.Discriminants｝
            - （小さい子 4、計 7 宣言）
          - （小さい子 6、計 7 宣言）
        - `New.BesselSeriesData.sum_discWeightIfRowVanishes_le_rationalSpan` → `New.BesselSeriesData.rationalSpan_encard_rowVanishesModPiN_le` → `New.BesselSeriesData.encard_rowVanishesModPiN_le` ［13］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank ×3｝
          - （小さい子 3、計 5 宣言）
        - `New.Filling.tsum_sublatticeDiscriminant_inv_le` → `New.Filling.exists_inv_sublatticeDiscriminant_pow_le_prod` → `New.Filling.siegel_lemma` ［13］ ｛PoincareMap.RemainingTerms.Data.SiegelLemma ×3｝
          - （小さい子 8、計 8 宣言）
        - （小さい子 3、計 3 宣言）
      - `New.BesselSeriesData.tsum_discriminant_inv_le_of_out_eq` ［6］ ｛PoincareMap.RemainingTerms.Count.LatticesOfCorank｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 11、計 14 宣言）
    - （小さい子 7、計 7 宣言）
  - （小さい子 8、計 11 宣言）

### New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（195）

- `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` → `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` ［195］ ｛DiscreteSeries.StationaryPeriod ×2｝
  - `New.DiscreteSeries.IsLaplaceDatum.laplace_method` ［168］ ｛DiscreteSeries.LaplaceMethod｝
    - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow` → `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add` ［156］ ｛DiscreteSeries.LaplaceMethod ×3｝
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near` ［108］ ｛DiscreteSeries.LaplaceMethod｝
        - `New.DiscreteSeries.gaussianAmplitude_spec` ［99］ ｛DiscreteSeries.Laplace.GaussianShape｝
          - `New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp` → `New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp` → `New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp` ［66］ ｛DiscreteSeries.Laplace.GaussianShape ×2、DiscreteSeries.Minors.NearIdentity｝
            - `New.DiscreteSeries.det_one_add_proj_mul_eq_exp` ［42］ ｛DiscreteSeries.Minors.SecondOrder｝
              - `New.DiscreteSeries.expMinorError_spec` ［16］ ｛DiscreteSeries.Minors.SecondOrder｝
                - （小さい子 10、計 15 宣言）
              - `New.DiscreteSeries.norm_logMinorRemainder_le` ［16］ ｛DiscreteSeries.Minors.SecondOrder｝
                - （小さい子 10、計 15 宣言）
              - （小さい子 7、計 9 宣言）
            - `New.DiscreteSeries.norm_crossTraceSum_sub_le` ［5］ ｛DiscreteSeries.Minors.NearIdentity｝
              - （小さい子 1、計 4 宣言）
            - （小さい子 7、計 12 宣言）
          - `New.DiscreteSeries.flenstedJensen_reducedExp` ［7］ ｛DiscreteSeries.Minors.NearIdentity｝
            - （小さい子 5、計 6 宣言）
          - `New.DiscreteSeries.norm_weightMinors_sq_le_exp` ［5］ ｛DiscreteSeries.Laplace.GaussianShape｝
            - （小さい子 1、計 4 宣言）
          - （小さい子 19、計 20 宣言）
        - （小さい子 5、計 8 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec` ［31］ ｛DiscreteSeries.Laplace.Localization｝
        - `New.DiscreteSeries.IsLaplaceDatum.blockTranslate_spec` ［12］ ｛DiscreteSeries.Laplace.Localization｝
          - （小さい子 9、計 11 宣言）
        - （小さい子 11、計 18 宣言）
      - `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_of_far` ［6］ ｛DiscreteSeries.LaplaceMethod｝
        - （小さい子 2、計 5 宣言）
      - （小さい子 5、計 5 宣言）
    - （小さい子 10、計 11 宣言）
  - `New.DiscreteSeries.IsStationary.isLaplaceDatum` ［14］ ｛DiscreteSeries.StationaryPeriod｝
    - （小さい子 8、計 13 宣言）
  - （小さい子 8、計 8 宣言）

### New.Data.hasAmplitudeBlocks_scaledPoincare：`New.Data.hasAmplitudeBlocks_scaledPoincare`（82）

- `New.Data.hasAmplitudeBlocks_scaledPoincare` ［82］ ｛BesselPoincare.AmplitudeBlocks｝
  - `New.Data.poincare_eq_poincareMap_comp` → `New.Data.poincareAt_besselPoint_besselForm` → `New.BesselSeriesData.MatchesGradedSpace.integral_poincareSeries_eq_period_of_average` ［46］ ｛BesselPoincare.Map ×2、PoincareMap.Map｝
    - `New.BesselSeriesData.MatchesGradedSpace.dotProduct_besselFn_eq_integral_of_average` → `New.BesselSeriesData.MatchesGradedSpace.besselFn_eq_integral_of_average` ［13］ ｛PoincareMap.Series.PeriodExpansion、PoincareMap.Series.BesselFormula｝
      - （小さい子 6、計 10 宣言）
    - `New.BesselSeriesData.MatchesGradedSpace.integral_besselMeasure_eq_sum` ［7］ ｛PoincareMap.Series.PeriodExpansion｝
      - （小さい子 3、計 6 宣言）
    - （小さい子 15、計 22 宣言）
  - `New.BesselSeriesData.MatchesGradedSpace.integral_mul_poincareSeries_eq_sum_classes` → `New.BesselSeriesData.MatchesGradedSpace.integral_mul_poincareSeries` ［9］ ｛PoincareMap.Series.PoincareSeries ×2｝
    - （小さい子 4、計 4 宣言）
  - `New.BesselSeriesData.MatchesGradedSpace.petersson_poincare` ［6］ ｛PoincareMap.Map｝
    - （小さい子 4、計 5 宣言）
  - `New.BesselSeriesData.MatchesGradedSpace.poincareBasisForm` → `New.BesselSeriesData.MatchesGradedSpace.poincareBasisSeries_spec` ［6］ ｛PoincareMap.Series.PoincareSeries ×2｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 12、計 14 宣言）

### New.BesselSeriesData.nonempty_linkComplementLattice：`New.BesselSeriesData.nonempty_linkComplementLattice`（74）

- `New.BesselSeriesData.nonempty_linkComplementLattice` ［74］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
  - `New.BesselSeriesData.normalizedLeadingMinorNorm_sq_le_linkDiscSq_mul` ［40］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
    - `New.BesselSeriesData.HasIntegralOrthogonalLinkLifts.le_genIndex_det_zRowBlockDiagonal` → `New.BesselSeriesData.le_genIndex_det_of_le_meetNorm` → `New.BesselSeriesData.meetNorm_le_genIndex_det` ［21］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice、PoincareMap.Terms.Contributing.FrameFixers ×2｝
      - `New.BesselSeriesData.reduceAboveM_det_eq_zero_of_meetsAt` → `New.BesselSeriesData.pairOccursInColumnsAt_top_of_shared` → `New.BesselSeriesData.pairOccursInColumnsAt_succ_of_agree` → `New.BesselSeriesData.vecMul_frameImage_dotProduct_cons_init_eq_of_agrees` ［12］ ｛PoincareMap.Terms.Contributing.FrameFixers ×4｝
        - （小さい子 6、計 8 宣言）
      - （小さい子 4、計 5 宣言）
    - `New.BesselSeriesData.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le` → `New.BesselSeriesData.HasCellRank.norm_det_gram_linkVectors` → `New.BesselSeriesData.HasCellRank.det_gram_linkVectors_mul` ［8］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice、PoincareMap.RemainingTerms.Links.LinkVectors ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 10、計 10 宣言）
  - `New.BesselSeriesData.HasLevelLifts.discriminant_sq_le` ［9］ ｛PoincareMap.RemainingTerms.Links.CommonLinkLattice｝
    - （小さい子 6、計 8 宣言）
  - `New.BesselSeriesData.exists_hasLevelLifts_linkDiscSq_le` ［7］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
    - （小さい子 2、計 6 宣言）
  - （小さい子 15、計 17 宣言）

### New.Data.besselSystem：`New.Data.besselSystem`（73）

- `New.Data.besselSystem` ［73］ ｛BesselPoincare.LocalBesselSystems｝
  - `New.Data.besselAveragePoint_spec` ［32］ ｛BesselPoincare.LocalBesselSystems｝
    - `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec` ［25］ ｛PoincareMap.RealPlace.LargeFunction｝
      - （小さい子 14、計 24 宣言）
    - （小さい子 4、計 6 宣言）
  - `New.normalizedBesselAverage_spec` ［23］ ｛PoincareMap.RealPlace.CutTailBound｝
    - `New.besselAverageMajorant_spec` ［5］ ｛PoincareMap.RealPlace.CutTailBound｝
      - （小さい子 3、計 4 宣言）
    - （小さい子 13、計 17 宣言）
  - `New.IsBesselFunction.hasSchurBound_of_convolve_eq` ［11］ ｛PoincareMap.RealPlace.SchurBound｝
    - `New.derivativeKernel_spec` ［6］ ｛PoincareMap.RealPlace.SchurBound｝
      - （小さい子 4、計 5 宣言）
    - （小さい子 4、計 4 宣言）
  - （小さい子 6、計 6 宣言）

### New.Data.instHasLevelAndSizeBoundsEFilling：`New.Data.instHasLevelAndSizeBoundsEFilling`（54）

- `New.Data.instHasLevelAndSizeBoundsEFilling` ［54］ ｛BesselPoincare.LevelAndVolume｝
  - `New.Data.scaledSiegelConst_le` ［23］ ｛BesselPoincare.LevelAndVolume｝
    - `New.Data.prod_frameMass_mul_openCellConst_eq` ［6］ ｛BesselPoincare.FrameMass｝
      - （小さい子 5、計 5 宣言）
    - `New.Data.card_mul_card_classes_mul_prod_le` ［6］ ｛BesselPoincare.LevelAndVolume｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 9、計 10 宣言）
  - `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` → `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` → `New.Data.log_filling_besselDegree_mem_Icc` ［11］ ｛BesselPoincare.LevelAndVolume ×3｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 14、計 19 宣言）

### New.Parameters.hasNormalForm_atRoot：`New.Parameters.hasNormalForm_atRoot`（52）

- `New.Parameters.hasNormalForm_atRoot` ［52］ ｛ThetaFunction.ThetaProducts.NormalForm｝
  - `New.CMLattice.exponentAtRoot_spec` ［20］ ｛ThetaFunction.CurveTheta.Exponent｝
    - `New.CMLattice.inertExponentTsum_spec` → `New.CMLattice.norm_coeff_exponentSeries_eq_one` → `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one` → `New.CMLattice.norm_coeff_pow_taylorVia_translatedX_lt_one` ［13］ ｛ThetaFunction.CurveTheta.Exponent ×2、ThetaFunction.CurveTheta.FrobeniusCongruence ×2｝
      - （小さい子 1、計 4 宣言）
    - （小さい子 4、計 6 宣言）
  - `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` → `New.Parameters.dvd_pow_sub_sum_partner` ［8］ ｛ThetaFunction.ThetaProducts.NormalForm ×2｝
    - （小さい子 2、計 5 宣言）
  - （小さい子 20、計 23 宣言）

### New.DiscreteSeries.IsSteep.stationaryMatrices_spec：`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`（52）

- `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` ［52］ ｛DiscreteSeries.Positions.Stationary｝
  - `New.DiscreteSeries.IsSteep.isPosition` ［11］ ｛DiscreteSeries.Positions.Stationary｝
    - `New.DiscreteSeries.IsSteep.gram_positionIsometry_inr` ［6］ ｛DiscreteSeries.Positions.Stationary｝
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

### New.Data.isNearIsometry_e₀_comp_scaledPoincare：`New.Data.isNearIsometry_e₀_comp_scaledPoincare`（39）

- `New.Data.isNearIsometry_e₀_comp_scaledPoincare` ［39］ ｛BesselPoincare.NearIsometry｝
  - `New.BesselSeriesData.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` → `New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` → `New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` ［34］ ｛PoincareMap.NearIsometry ×3｝
    - `New.BesselSeriesData.re_sum_coeff_mul_trace_besselTranslate_le` ［22］ ｛PoincareMap.AmplitudeBlocks.BesselTrace｝
      - `New.BesselSeriesData.sum_norm_reducedCharMean_sq_le` → `_private.New.PoincareMap.AmplitudeBlocks.BesselTrace.0.New.BesselSeriesData.sum_norm_reducedCharMean_sq_le_of_isFillingData` ［13］ ｛PoincareMap.AmplitudeBlocks.BesselTrace ×2｝
        - （小さい子 6、計 8 宣言）
      - （小さい子 6、計 8 宣言）
    - `New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le` ［5］ ｛PoincareMap.AmplitudeBlocks.Moments｝
      - （小さい子 2、計 4 宣言）
  - （小さい子 4、計 4 宣言）

### New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume：`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume`（38）

- `New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` ［38］ ｛PoincareMap.Terms.Cutoffs.CutoffIntegral｝
  - `New.BesselSeriesData.rowDomains_spec` ［21］ ｛PoincareMap.Terms.Cutoffs.CutoffIntegral｝
    - （小さい子 15、計 20 宣言）
  - （小さい子 15、計 16 宣言）

### New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul：`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（38）

- `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` ［38］ ｛ThetaFunction.JetNormalForm｝
  - `New.Parameters.exists_isVacuumExpansion` ［8］ ｛ThetaFunction.Bridge.StandardDataProducts｝
    - （小さい子 6、計 7 宣言）
  - （小さい子 23、計 29 宣言）

### _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt：`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt`（37）

- `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` ［37］ ｛PoincareMap.RemainingTerms.SquareExpansion｝
  - `New.BesselSeriesData.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq` ［17］ ｛PoincareMap.RemainingTerms.SquareExpansion｝
    - `New.BesselSeriesData.AvoidsScalarCosets.not_normOnePairOccursFrom_zero` → `New.BesselSeriesData.firstFrameDiagonalEntry_spec` ［10］ ｛PoincareMap.RemainingTerms.SquareExpansion ×2｝
      - （小さい子 5、計 7 宣言）
    - （小さい子 4、計 6 宣言）
  - `New.BesselSeriesData.secondMoment_remainingTerms_le` → `New.BesselSeriesData.enorm_amplitudeSum_sq_le` ［8］ ｛PoincareMap.RemainingTerms.Sum ×2｝
    - （小さい子 4、計 4 宣言）
  - `New.BesselSeriesData.isStable_remainingTerms` ［5］ ｛PoincareMap.Terms.Contributing.TermStructure｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 4、計 6 宣言）

### New.BesselSeriesData.exists_isFillingData：`New.BesselSeriesData.exists_isFillingData`（36）

- `New.BesselSeriesData.exists_isFillingData` ［36］ ｛PoincareMap.MainTerm.FillingLevel.FillingLevelData｝
  - `New.BesselSeriesData.exists_integralPlace` → `New.BesselSeriesData.integralPlaceOfSkewTrace` ［9］ ｛PoincareMap.MainTerm.FillingLevel.FillingLevelData ×2｝
    - （小さい子 6、計 6 宣言）
  - `New.Floors.IntegralPlace.topFloorMeasure_spec` ［6］ ｛PoincareMap.LocalDensities.FinitePlaces.StandardLevel.LatticePlaceData｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 13、計 20 宣言）

### New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top：`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`（35）

- `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` ［35］ ｛UpperBound.TheoremASpanning｝
  - `New.Data.normSqAt_projectedPoincare_le` ［29］ ｛UpperBound.ProjectedPoincareNorm｝
    - `New.Data.weylNormSq_compositeLift_le` → `New.Data.weylNormSq_restrictedChain_le` ［22］ ｛UpperBound.Size.CompositeLiftSize ×2｝
      - `New.Data.weylNormSq_chainCombination_le` ［5］ ｛UpperBound.Size.ChainSize｝
        - （小さい子 3、計 4 宣言）
      - `New.Data.sum_branchExponent` ［5］ ｛YoungDiagram.Weights.Weights｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 4、計 10 宣言）
    - `New.Data.normSqAt_lowerChainAtLevel_goodProjTranslate_le` ［5］ ｛ThetaLift.LowerRow.GoodProjectionLifts｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 1、計 1 宣言）
  - `New.Data.span_isShort_ramifiedSourceForm_eq_top` ［5］ ｛AutomorphicForm.SourceForms.RamifiedShortSpanning｝
    - （小さい子 3、計 4 宣言）

### New.BesselSeriesData.pairDiscriminant_sq_le：`New.BesselSeriesData.pairDiscriminant_sq_le`（30）

- `New.BesselSeriesData.pairDiscriminant_sq_le` → `New.BesselSeriesData.framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le` ［30］ ｛PoincareMap.RemainingTerms.Links.Gain ×2｝
  - `New.BesselSeriesData.LinkComplementLattice.one_le_mul_linkDiscSq` ［21］ ｛PoincareMap.RemainingTerms.Links.Gain｝
    - `New.BesselSeriesData.one_le_mul_linkDiscSq` ［8］ ｛PoincareMap.RemainingTerms.Links.Gain｝
      - （小さい子 7、計 7 宣言）
    - （小さい子 12、計 12 宣言）
  - （小さい子 4、計 4 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le：`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`（27）

- `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` ［27］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
  - `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell` ［13］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
    - `New.Floors.IntegralPlace.IsLargeLatticeData.hasInverseVolumeLowerBound_of_mem_idealShell` ［7］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteShells｝
      - （小さい子 4、計 6 宣言）
    - （小さい子 3、計 5 宣言）
  - `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio` ［6］ ｛PoincareMap.LocalDensities.FinitePlaces.BesselVector｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 7、計 7 宣言）

### New.BesselSeriesData.exists_lifts_linkDiscSq_le：`New.BesselSeriesData.exists_lifts_linkDiscSq_le`（26）

- `New.BesselSeriesData.exists_lifts_linkDiscSq_le` ［26］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
  - `New.BesselSeriesData.IsOrthogonalLift.linkDiscSq_mul_sq_eq` ［9］ ｛PoincareMap.RemainingTerms.Links.LinkLattice｝
    - （小さい子 7、計 8 宣言）
  - `New.BesselSeriesData.leadingIsotropicRowsIndex_mul_dvd_submoduleIndex` ［5］ ｛PoincareMap.RemainingTerms.Links.OrthogonalLifts｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 8、計 11 宣言）

### New.BesselSeriesData.card_reducedImage_besselU：`New.BesselSeriesData.card_reducedImage_besselU`（22）

- `New.BesselSeriesData.card_reducedImage_besselU` ［22］ ｛PoincareMap.Terms.Contributing.ReducedGroups｝
  - `New.BesselSeriesData.mem_reducedImage_besselU` ［16］ ｛PoincareMap.Terms.Contributing.ReducedGroups｝
    - （小さい子 11、計 15 宣言）
  - （小さい子 4、計 5 宣言）

### New.Parameters.norm_jet_le_of_isVacuumCombination：`New.Parameters.norm_jet_le_of_isVacuumCombination`（21）

- `New.Parameters.norm_jet_le_of_isVacuumCombination` → `New.Parameters.norm_jet_translate_le` ［21］ ｛JetEstimates.Size.GaloisJetBounds ×2｝
  - `New.Parameters.IsJetConjugation.norm_map_intVacuum_le` → `New.Parameters.IsJetConjugation.norm_map_intVacuum_le_packing` → `New.Parameters.norm_omega_vac_le_packing` ［12］ ｛ThetaFunction.GaloisConjugation ×2、ThetaFunction.Galois.JetConjugationData｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 5、計 6 宣言）

### New.Parameters.pairedOrbitLength_spec：`New.Parameters.pairedOrbitLength_spec`（20）

- `New.Parameters.pairedOrbitLength_spec` ［20］ ｛NumberTheory.Fields.CyclotomicFrames｝
  - `New.Parameters.pairedOrbitVector_spec` ［12］ ｛NumberTheory.Fields.CyclotomicFrames｝
    - `New.Parameters.isTightFrame_sumElim_inv_pow_orbit` ［6］ ｛NumberTheory.Fields.CyclotomicFrames｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 3、計 5 宣言）
  - （小さい子 6、計 7 宣言）

### New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq：`New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq`（17）

- `New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq` ［17］ ｛PoincareMap.Terms.Contributing.TermStructure｝
  - `New.BesselSeriesData.CharsAgree.add_finrank_commonIsotropic_eq` ［7］ ｛PoincareMap.Terms.Contributing.TermStructure｝
    - （小さい子 3、計 6 宣言）
  - `New.BesselSeriesData.CharsAgree.topFrameIndex_common` ［6］ ｛PoincareMap.Terms.Contributing.BesselCharacterAgreement｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 2、計 3 宣言）

### New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator：`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator`（17）

- `New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` → `New.BesselSeriesData.IsResidueDomain.isBoxPartitionOfUnity` → `New.BesselSeriesData.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` ［17］ ｛PoincareMap.Terms.Cutoffs.Packing、PoincareMap.Terms.Cutoffs.ReducedPoints ×2｝
  - `New.BesselSeriesData.exists_classUnipotent_frameMatrix_eq` ［6］ ｛PoincareMap.Terms.Cutoffs.ReducedPoints｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 5、計 8 宣言）

### New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq：`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`（16）

- `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` ［16］ ｛ThetaLift.UpperRow.ChainDatumExpansion｝
  - `New.Data.IsChainDatum.gluedTensor_eq_sum_translates` → `New.Data.gluedVacuum_eq_sum_translates` ［7］ ｛ThetaLift.UpperRow.ChainDatumExpansion ×2｝
    - （小さい子 3、計 4 宣言）
  - （小さい子 7、計 8 宣言）

### New.Data.le_finrank_ramifiedSourceForm：`New.Data.le_finrank_ramifiedSourceForm`（16）

- `New.Data.le_finrank_ramifiedSourceForm` → `New.Data.finrank_ker_ramifyingOp_le` ［16］ ｛AutomorphicForm.SourceForms.RamificationDimensions、AutomorphicForm.SourceForms.RamificationProjection｝
  - `New.Data.finrank_ker_ramifyingOp_le_sum` → `New.Data.finrank_ker_one_sub_scalingGenerator_eq` ［7］ ｛AutomorphicForm.SourceForms.RamificationProjection ×2｝
    - （小さい子 1、計 4 宣言）
  - （小さい子 6、計 7 宣言）

### New.Parameters.norm_jet_jetSeries_le_one：`New.Parameters.norm_jet_jetSeries_le_one`（16）

- `New.Parameters.norm_jet_jetSeries_le_one` → `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` ［16］ ｛JetEstimates.Divisibility.VacuumJetBounds、ThetaFunction.ThetaProducts.ProductJetIntegrality｝
  - `New.CMLattice.pderiv_mem_jetRing` ［5］ ｛ThetaFunction.ThetaProducts.JetRing｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 6、計 6 宣言）

### New.Floors.Gauge.lintegral_mul_invDepthWeight_le：`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`（15）

- `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_le` → `New.Floors.Gauge.lintegral_invDepthWeight_succ_le` → `New.Floors.Gauge.lintegral_invStableProductVolume_pow_section_le` ［15］ ｛PoincareMap.LocalDensities.Places.FrameDepth ×4｝
  - （小さい子 10、計 11 宣言）

### New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le：`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le`（14）

- `New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` → `New.BesselSeriesData.submoduleIndex_pairLattice_dvd_framePairSaturationIndex` → `New.BesselSeriesData.map_leftTermLatticeInCommonLink_le` → `New.BesselSeriesData.sub_one_mulVec_mem_colSpan_isotropicFramePair` → `New.BesselSeriesData.exists_sub_one_mul_eq_isotropicFramePair_mul_add` ［14］ ｛PoincareMap.RemainingTerms.Links.Gain ×5｝
  - （小さい子 2、計 4 宣言）

### New.Parameters.exists_isJetConjugation：`New.Parameters.exists_isJetConjugation`（13）

- `New.Parameters.exists_isJetConjugation` → `New.Parameters.exists_isJetConjugate_translates` ［13］ ｛ThetaFunction.GaloisConjugation、ThetaFunction.Galois.ConjugateTranslates｝
  - `New.Parameters.IsThetaProduct.isJetConjugate_translates_of_taylorVia` ［6］ ｛ThetaFunction.Galois.ConjugateTranslates｝
    - （小さい子 3、計 5 宣言）
  - （小さい子 3、計 4 宣言）

### New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts：`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts`（13）

- `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` → `New.Floors.IntegralPlace.IsLargeLatticeData.exists_stableProducts_eq_unit_mul_integers` ［13］ ｛PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth ×2｝
  - （小さい子 7、計 9 宣言）

### New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub：`New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub`（12）

- `New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub` → `New.BesselSeriesData.finrank_linkedX₀_add_one` ［12］ ｛PoincareMap.Terms.Contributing.TermStructure ×2｝
  - （小さい子 5、計 10 宣言）

### New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts：`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`（11）

- `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` ［11］ ｛PoincareMap.LocalDensities.Places.FrameDepth｝
  - `New.Floors.Gauge.hasMatrixSize_sub_one_of_forall_stableProducts` ［6］ ｛PoincareMap.LocalDensities.Places.FrameDepth｝
    - （小さい子 5、計 5 宣言）
  - （小さい子 3、計 4 宣言）

### New.Data.compositeLiftLogError_le_errorUnit：`New.Data.compositeLiftLogError_le_errorUnit`（11）

- `New.Data.compositeLiftLogError_le_errorUnit` ［11］ ｛UpperBound.Size.CompositeLiftSize｝
  - `New.Data.card_aPlaces_mul_excess_le` → `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` ［6］ ｛NumberTheory.Size.PrimeSumRemainder ×2｝
    - （小さい子 2、計 4 宣言）
  - （小さい子 3、計 4 宣言）

### New.Data.trace_heckeOnGood_eq：`New.Data.trace_heckeOnGood_eq`（11）

- `New.Data.trace_heckeOnGood_eq` → `New.Data.trace_mul_tupleIdem_eq` ［11］ ｛AutomorphicForm.FormSpaces.GoodFormMultiplicities ×2｝
  - （小さい子 7、計 8 宣言）

### New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt：`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`（11）

- `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` → `New.Seesaw.isUnimodular_gradedLatticeBasis_gram` ［11］ ｛AutomorphicForm.Spaces.GradedLiftSpaces、AutomorphicForm.Spaces.GradedLattices｝
  - （小さい子 9、計 9 宣言）

### New.CMLattice.negLogThetaFrobeniusQuotient_spec：`New.CMLattice.negLogThetaFrobeniusQuotient_spec`（11）

- `New.CMLattice.negLogThetaFrobeniusQuotient_spec` → `New.CMLattice.thetaFrobeniusRemainder_spec` → `New.CMLattice.norm_coeff_smul_negLogTheta_sub_rescale_le` ［11］ ｛ThetaFunction.CurveTheta.FrobeniusCongruence ×3｝
  - （小さい子 2、計 5 宣言）

### New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep：`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep`（10）

- `New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` → `New.Floors.Gauge.lintegral_deepModulus_sq_le` ［10］ ｛PoincareMap.LocalDensities.Places.FormMajorants ×2｝
  - （小さい子 3、計 5 宣言）

### New.exists_few_translates_finrank_map_ge：`New.exists_few_translates_finrank_map_ge`（10）

- `New.exists_few_translates_finrank_map_ge` ［10］ ｛LinearAlgebra.TheoremB｝
  - （小さい子 4、計 9 宣言）

### New.Parameters.instWeilDataE：`New.Parameters.instWeilDataE`（10）

- `New.Parameters.instWeilDataE` ［10］ ｛NumberTheory.Fields.WeilData｝
  - （小さい子 6、計 9 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | シーソー恒等式 | New.BesselSeriesData.enorm_amplitudeSum_mul_le | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Data.hasAmplitudeBlocks_scaledPoincare | New.BesselSeriesData.nonempty_linkComplementLattice | New.Data.besselSystem | New.Data.instHasLevelAndSizeBoundsEFilling | New.Parameters.hasNormalForm_atRoot | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Floors.Gauge.lintegral_le_of_shells | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt | New.BesselSeriesData.exists_isFillingData | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.BesselSeriesData.pairDiscriminant_sq_le | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.BesselSeriesData.exists_lifts_linkDiscSq_le | New.BesselSeriesData.card_reducedImage_besselU | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.pairedOrbitLength_spec | New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq | New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Parameters.norm_jet_jetSeries_le_one | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le | New.Parameters.exists_isJetConjugation | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub | New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | New.Data.compositeLiftLogError_le_errorUnit | New.Data.trace_heckeOnGood_eq | New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep | New.exists_few_translates_finrank_map_ge | New.Parameters.instWeilDataE | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AutomorphicForm.FormSpaces.ClassNumberBounds` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.GoodFormMultiplicities` | 10 | 50% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  | 1 |  |
| `AutomorphicForm.FormSpaces.GoodLevelDimension` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.GoodProjection` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.FormSpaces.GoodTypes` | 6 | 67% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.FormSpaces.HeckeAlgebra` | 24 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.HeckeEigensystems` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalForms` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.FormSpaces.PrincipalHeckeActions` | 9 | 56% | New.Data.trace_heckeOnGood_eq | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  | 3 |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelDimension` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.FormSpaces.PrincipalLevelTrace` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.CentralTranslation` | 6 | 67% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.ClassCount` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `AutomorphicForm.General.CyclicAverages` | 5 | 80% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.General.FreeLevelCoordinates` | 3 | 67% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.General.FreeLevelTrace` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.General.GaugeBounds` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.IntegralAsCosetSum` | 20 | 100% | シーソー恒等式 |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.LevelTrace` | 9 | 56% | シーソー恒等式 |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.General.LocalScalingUnits` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.General.ShortForms` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `AutomorphicForm.General.SphericalHeckeAction` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.General.SphericalHeckeAtSplitPlace` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.StandardLevelBlocks` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.General.TraceTupleIdempotent` | 1 | 100% | New.Data.trace_heckeOnGood_eq |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |
| `AutomorphicForm.General.UpOperator` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ChosenLevel` | 5 | 80% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.ChosenLevelPlaces` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.ExchangeModuli` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.FirstFactorModulus` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.GluedLevel` | 5 | 100% | シーソー恒等式 |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.Levels.SourceForms` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.Levels.SourceLevel` | 5 | 80% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `AutomorphicForm.Levels.SourceLevelMembership` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevelContainment` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.Levels.TwistLevels` | 13 | 54% | シーソー恒等式 | 1 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.PoincareMap` | 6 | 83% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.Integrality` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `AutomorphicForm.SourceForms.LevelPrimeColength` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.LevelPrimeSourceForms` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.MarkedHeckeOperators` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `AutomorphicForm.SourceForms.RamificationDimensions` | 2 | 50% | New.Data.le_finrank_ramifiedSourceForm |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `AutomorphicForm.SourceForms.RamificationProjection` | 34 | 71% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `AutomorphicForm.SourceForms.RamifiedShortSpanning` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.SourceForms.ScalingPrimitives` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `AutomorphicForm.Spaces.Forms` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `AutomorphicForm.Spaces.GradedLattices` | 23 | 52% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  | 12 |  |
| `AutomorphicForm.Spaces.GradedLiftSpaces` | 17 | 88% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  | 15 |  |
| `AutomorphicForm.Spaces.LiftTowerGrading` | 8 | 62% | シーソー恒等式 |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `AutomorphicForm.Spaces.StandardLines` | 31 | 100% | シーソー恒等式 |  |  |  | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `BesselPoincare.AmplitudeBlocks` | 8 | 75% | 共有 |  |  | 1 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `BesselPoincare.FrameMass` | 21 | 100% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  |  |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `BesselPoincare.GoodTypes` | 4 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `BesselPoincare.LevelAndVolume` | 26 | 88% | New.Data.instHasLevelAndSizeBoundsEFilling |  |  |  |  |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `BesselPoincare.LocalBesselSystems` | 28 | 54% | 共有 |  |  | 6 |  |  |  |  |  |  | 6 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `BesselPoincare.Map` | 8 | 62% | 共有 |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `BesselPoincare.NearIsometry` | 1 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Criterion` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `DiscreteSeries.Laplace.GaussianShape` | 18 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Laplace.Localization` | 41 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Laplace.Phase` | 13 | 85% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `DiscreteSeries.LaplaceMethod` | 22 | 95% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `DiscreteSeries.Minors.NearIdentity` | 35 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Minors.SecondOrder` | 48 | 100% | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective |  |  |  |  |  |  | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries.Positions.Stationary` | 59 | 88% | New.DiscreteSeries.IsSteep.stationaryMatrices_spec |  |  |  |  |  |  |  |  |  |  |  |  | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `DiscreteSeries.Positions.Traces` | 47 | 72% | 共有 |  |  |  |  |  |  | 11 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `DiscreteSeries.StationaryPeriod` | 34 | 35% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `ElementaryDivisors.Averaging.AveragingMap` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Averaging.FrobeniusFactors` | 40 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.BoundedDefect.DefectCount` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.BoundedDefect.DefectLatticePoints` | 21 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.DeepForms.Dimension` | 42 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.ElementaryDivisorTheorem` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Factorization.Colength` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Factorization.EdgeConditions` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Factorization.EndDeterminants` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Factorization.NearInverse` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.General.FlagCount` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.General.HeckeEdges` | 41 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.General.ParahoricCosets` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.General.RootSubgroups` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Pairing.Edges` | 26 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Pairing.OperatorFactorization` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Pieri.LargeDefectDivisibility` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Pieri.RootLemma` | 24 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Pieri.RootSubstitutions` | 56 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 56 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Setting.EdgeCoordinates` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Setting.EdgeHeckeOperator` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Setting.LargeDegreeBounds` | 21 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Setting.MeanDepthBound` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ElementaryDivisors.Setting.TwistingData` | 27 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DefiniteClassSums` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DefiniteSpace.CarrierClassSumIntegrals` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DefiniteSpace.ClassSumConjugation` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DefiniteSpace.DeterminantKernels` | 40 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.DefiniteSpace.ModifiedKernelDecay` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.EqualRankPeriod.ConeImage` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.EqualRankPeriod.NormalizedPeriod` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.EqualRankPeriod.VanishingDescends` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.ExchangeIdentity` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.MatchedFunctions.EquivariantDifference` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.MatchedFunctions.IntegralReduction` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.MatchedFunctions.MatchingPartners` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.MatchedFunctions.StableSpacesStandardData` | 24 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.PlaneDescent.RemovingPlanes` | 25 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.PlaneDescent.StandardExchange` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Setup` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Squares` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Squares.ComposedLifts` | 42 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Squares.InvertibleCompletions` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.Squares.SquareLaw` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.ArchimedeanData` | 40 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.FourierVanishingOutsideNegativeCone` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.ParabolicThetaPeriods` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.ParabolicThetaTerms` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.SmoothMatrixInverse` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Exchange.TopOfTower.SmoothWittData` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Auxiliary.PrimeSets` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.AuxiliaryHecke.OnePrime` | 69 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 69 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.AuxiliaryHecke.TiedTraces` | 48 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.DenominatorBound` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.DiagonalOperators` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.HeckeStrings` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.RibetElement` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.RibetOperators` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.TaylorWilesPlaces` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Denominators.TraceRelations` | 30 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.AttachedRepresentations` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.AuxiliaryInertia` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.BaseLevelOfLabel` | 26 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.CrystallineDefect` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.JumpBounds` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.LatticeMatrices` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.LevelAndWeights` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.LocalLattices` | 16 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.MainPairSummands` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.MainSummandWeights` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels` | 28 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.RowsFromEigensystems` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LiftRepresentations.SelmerHypotheses` | 66 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 66 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CupOrthogonalityBounds` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CupProductBound` | 38 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CutExponentBounds` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.CutLatticeBounds` | 38 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.DeepConstantBounds` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.DeepPoints` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.ExponentLattices` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.FewLowJumps` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.HodgeExpansion` | 34 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.KisinOrders` | 66 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 66 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.LongGap` | 22 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.SafeMoves` | 45 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.ScaledCupPairing` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.SidePoints` | 57 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 57 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Lifting.TameCharts` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.Basic` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.CrystallineCocycles` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.LocalLoss.TateDualBound` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Periods.DeterminantKernel` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.PrimeTriangles.EvenClasses` | 16 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.PrimeTriangles.KummerMaps` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.PrimeTriangles.MaximalRealGalois` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.PrimeTriangles.TateTwistCocycles` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.PrimeTriangles.TrianglePrimes` | 42 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.FittingBlock` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.RibetLemma` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.RibetMatrices` | 25 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.RibetMethod` | 22 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.TiedRows` | 47 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 47 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.TraceIdeals` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Ribet.TriangleFitting` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.AuxiliaryPrimes` | 42 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.AuxiliaryTwists` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Descent` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.DivisibleTwists` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.GeneralTheorem` | 30 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Line` | 48 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 48 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Mirror` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.OneSystem` | 42 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.RootsOfUnity` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.SelmerData` | 76 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 76 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.StickelbergerLine` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.StickelbergerSystems` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.TiedSelmerLengths` | 30 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `GoodTwists.Selmer.Untied` | 25 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.CongruenceCover` | 25 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.DeductionSum` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.MinorDirectionJets` | 14 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.MinorJetDivisibility` | 9 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.NullFrames` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.PredictedDivisibility` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.SchurEntryBounds` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Divisibility.VacuumJetBounds` | 3 | 33% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `JetEstimates.Sharpness.AdmissibleData` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.BoundAttained` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.GeneralCases` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.IndicatorValuations` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.LevelFrame` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.PowerSeriesCopies` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Sharpness.ResolutionForms` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `JetEstimates.Size.GaloisJetBounds` | 14 | 57% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `LinearAlgebra.AdjugateConjugation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.BlockMatrices` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.CommutingProjections` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `LinearAlgebra.CoordinateRestriction` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.FewTranslates` | 9 | 100% | New.exists_few_translates_finrank_map_ge |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |
| `LinearAlgebra.HilbertSchmidt` | 24 | 83% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| `LinearAlgebra.InterlacingGeometry.DegreeSlabEstimates` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.InterlacingGeometry.PieriCone` | 25 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.InterlacingGeometry.RootVectors` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.AdjointWeights` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.InvariantAverage` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LargeWeightTrace` | 12 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LeviSchurAlgebra` | 34 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.LocalPolynomialDensity` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.PolynomialConjugation` | 12 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.LeviSchur.TensorProductFunctionals` | 13 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.MinorNorm` | 25 | 52% | 共有 | 1 | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `LinearAlgebra.TheoremB` | 1 | 100% | New.exists_few_translates_finrank_map_ge |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |
| `LinearAlgebra.TraceEigenspaceProjection` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.TruncatedColength` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.ValuationMatrices` | 11 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LinearAlgebra.WeightedTriangleChains` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 71% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `LowerBound.AuxiliaryForms.DeepLevelDecay` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelPeriods` | 12 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelRestriction` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DeepLevelVanishing` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurnKernels` | 34 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.DiagonalTurns` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.FirstPath` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.GridFirstColumns` | 42 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 42 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathClassSums` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathData` | 54 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 54 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.LastPathPeriods` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.QuotientPeriods` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.RationalLineColumns` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.SpanningForms` | 40 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnPeriodTransfer` | 24 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.AuxiliaryForms.TurnedPathData` | 58 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 58 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.ClassSumExchanges` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.DeterminantKernelEquivariance` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorBounds` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.CarrierForms.FirstFactorKernelBounds` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.Chain.Moduli` | 31 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.BlockParabolicOrders` | 6 | 83% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ChainDeterminants.ChainGramForms` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.FirstTriangleLift` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisHeckeOperator` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.RallisProductDeterminant` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.SignReversedThetaLifts` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TargetLatticeVolume` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainDeterminants.TriangleLifts` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ChainVolumeReciprocal` | 10 | 90% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.ComparisonGeometry.ComparisonData` | 58 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 58 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedForms` | 13 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.GluedLattices` | 65 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 65 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonGeometry.LineCoordinates` | 45 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FirstFactorPairings` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.FockCoefficientDecay` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluedFalseLiftPeriods` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingData` | 24 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMap` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMapBounds` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.GluingMaps` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.OperatorHeight` | 38 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ProductsSpan` | 30 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.SparseThetaSums` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.ComparisonOperators.ThetaKernelIsolation` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentKernelAverages` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentPointActions` | 36 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 36 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.DescentTowerVanishing` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.FiniteAdelicCosets` | 33 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperbolicPlaneStep` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.HyperplaneSums` | 23 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.InitialDescentVanishing` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.KernelPeriodVanishing` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.FalseLifts.PeriodVanishing` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.PathData` | 98 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 98 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.GridPaths.Paths` | 50 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 50 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.HeckeValueFactors` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.MainPairReciprocal` | 7 | 86% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.HeckeValues.TestFormPairings` | 29 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.HeckeValues.UntwistedPairNorm` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.CrystallineDefectData` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.DenominatorForLifts` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.HighWeightPlaces` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LevelGroupOrders` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LiftSettings` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.LocalExponents` | 32 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.MainSummands` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.ProjectionForLifts` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RepresentationData` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.RibetBounds` | 5 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.SelmerHypothesesData` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Statement` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.TwistAtOnePrime` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.ClassSums` | 21 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.LValueSystems` | 19 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.MainSummands` | 17 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.RegularFamily.Twisting.TwistingTheorem` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 83% | New.Data.integral_forms_long_of_targetIndexNorm_le | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `LowerBound.TheoremC` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality.Application.PoincareSpanningInputs` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `MainInequality.Application.SecondMoment` | 3 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `MainInequality.MainInequality` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.AdelicMatrices` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.AdelicNorms` | 1 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.AdelicRepresentatives` | 7 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `NumberTheory.Fields.ChosenIdeles` | 11 | 64% | シーソー恒等式 |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.ChosenPlaces` | 45 | 89% | 共有 | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 40 |  |
| `NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal` | 3 | 67% | 共有 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders` | 17 | 88% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `NumberTheory.Fields.ChosenPlaces.CriticalPairRamification` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.CriticalPairs` | 27 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.CyclotomicDifferent` | 47 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 | 19 |
| `NumberTheory.Fields.CyclotomicFrames` | 64 | 45% | 共有 | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 29 |  |
| `NumberTheory.Fields.DataExistence.BehrendPlaces` | 15 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |
| `NumberTheory.Fields.DataExistence.DataScales` | 19 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |
| `NumberTheory.Fields.DataExistence.Existence` | 67 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |
| `NumberTheory.Fields.DataExistence.LevelRange` | 1 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| `NumberTheory.Fields.DataExistence.PrimeWindowNorms` | 24 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |
| `NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds` | 6 | 67% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.FieldSizes.JetSizeBound` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.FiniteImageTrace` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `NumberTheory.Fields.FrequencySums` | 23 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.FrobeniusCycleArithmetic` | 15 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.FrobeniusCycles` | 22 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.InfinitePlacePermutation` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Fields.IntegralMatrixScaling` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.IntegralVectorCounts` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.LevelPrimeCharacters` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.LevelPrimePlaces` | 8 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.LiftWeightsLevelsAndTwists` | 50 | 90% | 共有 | 3 |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 45 |  |
| `NumberTheory.Fields.MarkedPlaces` | 61 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 61 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.ModulusCardinality` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.PadicPlaces` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.PrimeDecomposition` | 36 | 83% | 共有 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 30 | 1 |
| `NumberTheory.Fields.PrimePartners` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Fields.QuadraticPrimeValuations` | 17 | 35% | New.Parameters.hasNormalForm_atRoot |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  | 5 |  |
| `NumberTheory.Fields.SplitLevel.EmbeddedMatrices` | 11 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.SplitLevel.MatrixReduction` | 20 | 55% | 共有 |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `NumberTheory.Fields.SplitLevel.ResidueData` | 38 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Fields.SplitLevel.Residues` | 17 | 71% | 共有 |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `NumberTheory.Fields.SplitLevel.ScalarFinAtPlace` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Fields.SplitLevel.SplitPrimeValuations` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Fields.SplitLevel.SquarefreeIdeles` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `NumberTheory.Fields.SplitPrimePlaces` | 9 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `NumberTheory.Fields.WeilData` | 29 | 55% | 共有 | 2 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 | 16 |  |
| `NumberTheory.LValues.TwistRatio.CriticalPairRatio` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.LValues.TwistRatio.HeckeValueNormRatios` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.LValues.TwistRatio.LValueRatios` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.LValues.TwistRatio.ModulusNormPowers` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.HomogeneousExponentPacking` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.LinearSubstitutionDegree` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MonomialDeterminants` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.MultiplicityCount` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.ShiftCoefficients` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Polynomials.WeightedPolynomialFiltrations` | 18 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.PrimeSums` | 2 | 50% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.PrimeValuationSums` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.ExceptionalPrimeBounds` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.FactorialValuation` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.LocalPrimeSums` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `NumberTheory.Size.NearPairs` | 41 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.PartnerWeightSums` | 5 | 80% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `NumberTheory.Size.PrimeLossBounds` | 33 | 55% | 共有 |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `NumberTheory.Size.PrimeSumBounds` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `NumberTheory.Size.PrimeSumRemainder` | 27 | 48% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  | 8 | 13 |
| `NumberTheory.Size.ValuationRingRowOperations` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Size.VonMangoldtSums` | 2 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |
| `NumberTheory.Twist.SpaceCharacters` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Twist.TrivialTwist` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `NumberTheory.Zeros.PrimeError` | 28 | 93% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  | 26 |
| `NumberTheory.Zeros.PrimeNumberTheorem` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `OneSidedBound` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `PoincareMap.Abstract.AdelicLatticeIndices` | 2 | 50% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.Abstract.CentralProjections` | 2 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.Abstract.PositiveType` | 9 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Abstract.SieveSystem` | 23 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.AmplitudeBlocks.BesselTrace` | 18 | 100% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.AmplitudeBlocks.ClosedReductions` | 3 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.AmplitudeBlocks.FixerBounds` | 9 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.AmplitudeBlocks.Moments` | 20 | 65% | 共有 |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `PoincareMap.Data.BesselLevelStructure` | 25 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 25 |  |
| `PoincareMap.Data.BesselLocalBounds` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Data.Box.BoxMeasurability` | 1 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Data.Box.UnfoldingBox` | 15 | 93% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |
| `PoincareMap.Data.FillingDataAndTerms` | 149 | 95% | 共有 |  |  | 3 |  | 2 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 141 |  |
| `PoincareMap.Data.IntegralBesselGroup` | 56 | 95% | 共有 |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 53 |  |
| `PoincareMap.LocalDensities.FinitePlaces.BesselVector` | 41 | 71% | 共有 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  | 29 |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth` | 26 | 35% | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.LocalDensities.FinitePlaces.FiniteShells` | 29 | 48% | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.LocalDensities.FinitePlaces.LastEntry.FiberMeasures` | 21 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.LastEntry.KloostermanSum` | 13 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.LastEntry.LastEntryDensity` | 40 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.LastEntry.ScaledOrbitalIntegrals` | 32 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.LastEntry.SemilocalModulus` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel` | 24 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `PoincareMap.LocalDensities.FinitePlaces.StandardLevel.LatticePlaceData` | 36 | 53% | New.BesselSeriesData.exists_isFillingData |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |
| `PoincareMap.LocalDensities.Places.Correlations` | 59 | 92% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  | 54 |  |
| `PoincareMap.LocalDensities.Places.Densities` | 33 | 61% | 共有 |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| `PoincareMap.LocalDensities.Places.FormMajorants` | 13 | 46% | 共有 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  | 6 |  |
| `PoincareMap.LocalDensities.Places.FrameCorrelations` | 8 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.Places.FrameDepth` | 45 | 40% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  | 6 |  |  |  |  | 2 |  |  | 18 |  |
| `PoincareMap.LocalDensities.Places.Lengths` | 66 | 94% | 共有 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  | 62 |  |
| `PoincareMap.LocalDensities.Places.OneFrame` | 32 | 56% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  | 11 |  |
| `PoincareMap.LocalDensities.Places.PlaceData` | 71 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 67 |  |
| `PoincareMap.LocalDensities.Places.QuadricPlancherel` | 10 | 80% | 共有 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `PoincareMap.LocalDensities.Places.QuadricVolumes` | 25 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.LocalDensities.Places.Shells` | 12 | 83% | New.Floors.Gauge.lintegral_le_of_shells |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.LocalDensities.Places.TwoGauges` | 11 | 73% | 共有 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `PoincareMap.LocalDensities.RealPlace.DualLengths` | 12 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.RealPlace.HeisenbergHaar` | 9 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.LocalDensities.RealPlace.RealBandLimits` | 27 | 93% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.LocalDensities.RealPlace.RealPlaceGauge` | 53 | 89% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 47 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.LocalDensities.RealPlace.RealShells` | 40 | 92% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.MainTerm.AdelicPoisson` | 22 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.BigCell` | 39 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.Constants` | 6 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.FillingLevel.FillingChosenPlaces` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.MainTerm.FillingLevel.FillingLevelComparison` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.MainTerm.FillingLevel.FillingLevelData` | 34 | 50% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `PoincareMap.MainTerm.FillingLevel.FillingLocalCharacter` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.MainTerm.FillingLevel.LocalFrequency` | 10 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.FiniteSieve.FixedLines` | 39 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.FiniteSieve.SieveSystem` | 9 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.GlobalSieve` | 43 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.Localization` | 13 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.OpenCellMoment` | 2 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.SiegelStep` | 18 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.MainTerm.SiegelStep.Gram` | 6 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Map` | 4 | 100% | New.Data.hasAmplitudeBlocks_scaledPoincare |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.NearIsometry` | 5 | 60% | New.Data.isNearIsometry_e₀_comp_scaledPoincare |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `PoincareMap.RealPlace.Average` | 18 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `PoincareMap.RealPlace.Basic.BesselBasic` | 93 | 85% | 共有 |  |  | 3 |  | 6 |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 79 |  |
| `PoincareMap.RealPlace.Basic.FrameDiscriminant` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RealPlace.Basic.FrameLattice` | 19 | 84% | 共有 |  |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.RealPlace.Basic.LocalBounds` | 1 | 100% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.CutTailBound` | 29 | 79% | New.Data.besselSystem |  |  | 1 |  |  |  |  |  |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.RealPlace.DiscreteSeriesKernel` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RealPlace.LargeFunction` | 52 | 54% | New.Data.besselSystem |  |  |  |  |  |  |  | 1 |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 23 |  |
| `PoincareMap.RealPlace.OpenCell.GramSection` | 59 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 59 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.OpenCell.MeanValue` | 35 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.OpenCell.OpenCellBound` | 45 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.OpenCell.OpenCellPairing` | 10 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.OpenCell.SobolevBound` | 28 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 28 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.Orthonormality` | 7 | 57% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `PoincareMap.RealPlace.SchurBound` | 12 | 92% | New.Data.besselSystem |  |  | 1 |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RealPlace.SchurCoordinates` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.RemainingTerms.Count.ColumnLattice` | 16 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.Count` | 14 | 100% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.FrameCount` | 35 | 97% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Count.FrameParts` | 42 | 90% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.RemainingTerms.Count.FramesOverLattice` | 27 | 100% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Count.LatticesOfCorank` | 30 | 100% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Data.Data` | 20 | 80% | 共有 |  |  |  |  | 3 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.RemainingTerms.Data.Discriminants` | 57 | 58% | 共有 |  |  |  |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 33 |  |
| `PoincareMap.RemainingTerms.Data.OrbitSize` | 16 | 62% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.RemainingTerms.Data.SiegelLemma` | 44 | 48% | 共有 |  |  |  |  |  | 15 |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |
| `PoincareMap.RemainingTerms.Links.CommonLinkLattice` | 30 | 50% | New.BesselSeriesData.nonempty_linkComplementLattice |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Links.Gain` | 35 | 49% | New.BesselSeriesData.pairDiscriminant_sq_le |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `PoincareMap.RemainingTerms.Links.LinkLattice` | 35 | 43% | New.BesselSeriesData.exists_lifts_linkDiscSq_le |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `PoincareMap.RemainingTerms.Links.LinkVectors` | 19 | 89% | New.BesselSeriesData.nonempty_linkComplementLattice |  |  |  |  |  |  |  |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.RemainingTerms.Links.OrthogonalLifts` | 27 | 56% | 共有 |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.RemainingTerms.PairSizeBounds` | 15 | 53% | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.RemainingTerms.Schur.FrameOrbit` | 19 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.FrameProjectionVolumes` | 26 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 26 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.OneRealPlace` | 49 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 49 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.SchurOrbit` | 20 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.SchurTest` | 15 | 100% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize` | 21 | 71% | New.BesselSeriesData.enorm_amplitudeSum_mul_le |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.RemainingTerms.SquareExpansion` | 40 | 52% | 共有 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 21 |  |
| `PoincareMap.RemainingTerms.Sum` | 12 | 50% | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.SecondMoment` | 5 | 80% | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `PoincareMap.Series.BesselFormula` | 26 | 62% | 共有 |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `PoincareMap.Series.PeriodExpansion` | 34 | 85% | New.Data.hasAmplitudeBlocks_scaledPoincare |  |  |  |  |  |  |  | 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `PoincareMap.Series.PoincareSeries` | 67 | 52% | 共有 |  |  |  |  |  |  |  | 30 |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |
| `PoincareMap.Terms.Cells.BorderedDeterminant` | 49 | 86% | 共有 |  |  |  |  | 2 | 2 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 42 |  |
| `PoincareMap.Terms.Cells.Link` | 76 | 93% | 共有 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  | 71 |  |
| `PoincareMap.Terms.Cells.Terms` | 62 | 85% | 共有 |  |  | 1 |  | 5 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 53 |  |
| `PoincareMap.Terms.Contributing.BesselCharacterAgreement` | 12 | 75% | New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `PoincareMap.Terms.Contributing.FrameFixers` | 35 | 43% | 共有 |  |  | 10 |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.Terms.Contributing.ReducedGroups` | 28 | 79% | New.BesselSeriesData.card_reducedImage_besselU |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  | 22 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.Terms.Contributing.ResidueLifts` | 27 | 63% | 共有 |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `PoincareMap.Terms.Contributing.TermStructure` | 73 | 59% | 共有 |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  | 43 |  |
| `PoincareMap.Terms.Cutoffs.AmplitudeSums` | 38 | 89% | 共有 |  |  |  |  | 1 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 34 |  |
| `PoincareMap.Terms.Cutoffs.CutoffIntegral` | 42 | 90% | New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `PoincareMap.Terms.Cutoffs.Packing` | 18 | 94% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 17 |  |
| `PoincareMap.Terms.Cutoffs.ReducedPoints` | 28 | 54% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `PoincareMap.Terms.Cutoffs.SecondMoment` | 6 | 83% | 共有 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ProductFormula.Colength` | 17 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ProductFormula.CoordinateGram` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ProductFormula.CoordinateMinors` | 11 | 55% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ProductFormula.PrimePadicIso` | 10 | 70% | 共有 | 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `ProductFormula.ProductFormula` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ProductFormula.RationalProductFormula` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ProductFormula.TwistedLattice.Basic` | 15 | 73% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |
| `ProductFormula.TwistedLattice.Covolume` | 7 | 57% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Setting.AdmissibleData` | 83 | 61% | 骨格より上 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 31 | 51 |
| `Setting.CMConstants.CMCurve` | 3 | 67% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 2 |
| `Setting.CMConstants.VacuumCMConstants` | 2 | 100% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |
| `Setting.CyclotomicPlaceOrder` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `Setting.FieldTower` | 39 | 95% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 37 |
| `Setting.FieldsAndPlaces` | 28 | 64% | 骨格より上 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 | 18 |
| `Setting.LiftIndices` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `Setting.Magnitudes` | 93 | 56% | 共有 | 1 |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 52 | 38 |
| `Setting.RegularFamilyBudget` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.ResidueCharacterOrder` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `Setting.ScaleAndTowerBounds` | 7 | 43% | 共有 | 1 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  | 3 |  |
| `ThetaFunction.Bridge.Scale` | 1 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Bridge.StandardDataProducts` | 35 | 100% | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.CurveTheta.Exponent` | 52 | 54% | 共有 |  |  |  |  |  |  |  |  |  |  |  | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 28 |  |
| `ThetaFunction.CurveTheta.FrobeniusCongruence` | 15 | 47% | New.Parameters.hasNormalForm_atRoot |  |  |  |  |  |  |  |  |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  | 3 |  |
| `ThetaFunction.CurveTheta.OneCurve` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Galois.ConjugateTranslates` | 9 | 100% | New.Parameters.exists_isJetConjugation |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.Galois.JetConjugationData` | 18 | 61% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 11 |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaFunction.GaloisConjugation` | 3 | 67% | New.Parameters.norm_jet_le_of_isVacuumCombination |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.CoefficientMaxima` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.Copies` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.General.CouplingNormalForm` | 33 | 55% | 共有 | 11 | 3 |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `ThetaFunction.General.JetRescaling` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.General.LinearSubstitution` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaFunction.IntegralVacuum` | 5 | 60% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.JetNormalForm` | 3 | 67% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.JetScale.Periods` | 18 | 89% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 16 |  |
| `ThetaFunction.JetScale.VacuumRoot` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `ThetaFunction.LeastValuation` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.LeastValuation.CoefficientBounds` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.LeastValuation.Couplings` | 40 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.SpaceTheta.JetLines` | 9 | 89% | 共有 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `ThetaFunction.SpaceTheta.ResolutionProducts` | 18 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `ThetaFunction.SpaceTheta.ScaledVacuumDatum` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.SpaceTheta.StandardDataStability` | 8 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |
| `ThetaFunction.SpaceTheta.VacuumCombinations` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.SpaceTheta.VacuumData` | 40 | 90% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  | 36 |  |
| `ThetaFunction.SpaceTheta.VacuumLattice` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaFunction.ThetaProducts.JetRing` | 9 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.ThetaProducts.NormalForm` | 14 | 71% | New.Parameters.hasNormalForm_atRoot |  |  |  |  |  |  |  |  |  |  |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaFunction.ThetaProducts.ProductJetIntegrality` | 2 | 100% | New.Parameters.norm_jet_jetSeries_le_one |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction.ThetaProducts.Resolution` | 20 | 60% | 共有 | 2 |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `ThetaFunction.TightFrames.UnitLinearForm` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.AdmissibleTranslateCombinations` | 41 | 66% | 共有 |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `ThetaLift.Chains.BlockNumbers` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Chains.FlipScale` | 2 | 100% | シーソー恒等式 |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.Gluing` | 14 | 57% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.Chains.LiftChains` | 17 | 88% | 共有 | 1 |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `ThetaLift.Chains.ScaledLiftPairing` | 1 | 100% | シーソー恒等式 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Chains.VacuumDatumCombinations` | 7 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.AuxiliaryPair` | 90 | 98% | New.Data.integral_forms_long_of_targetIndexNorm_le | 88 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.DescentPair.ChosenGLRep` | 4 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.DescentPairSplitPlaces` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.FalseLifts` | 20 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.LiftPairings` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.PointForms` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.ProjectionDenominators` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.RallisOperator` | 8 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.ThetaLift` | 32 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 32 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.DescentPair.VectorKernel` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.AdmissibleEvaluation` | 34 | 100% | シーソー恒等式 |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.BesselConstantTerms` | 12 | 100% | シーソー恒等式 |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.CompositeThetaIntegral` | 3 | 100% | シーソー恒等式 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.Evaluation` | 80 | 100% | シーソー恒等式 |  |  |  | 80 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.FiniteZeroTermLattice` | 8 | 100% | シーソー恒等式 |  |  |  | 8 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourLattice` | 91 | 100% | シーソー恒等式 |  |  |  | 91 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.NeighbourVacuum` | 20 | 100% | シーソー恒等式 |  |  |  | 20 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.EdgePairs.ZeroTermLatticeMaps` | 12 | 100% | シーソー恒等式 |  |  |  | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelScale` | 11 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DefiniteKernelSize` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.DiagonalWeight` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.KernelConjugateGrowth` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.Kernels.KernelGauge` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.SchurJetGauge` | 4 | 50% | 共有 | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.Kernels.StandardKernelTranslation` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.LowerRow.BlockResidueLevel` | 4 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `ThetaLift.LowerRow.GoodProjectionLifts` | 8 | 62% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.InclusionPointDatum` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `ThetaLift.LowerRow.RowChain` | 32 | 75% | 共有 | 1 |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 24 |  |
| `ThetaLift.LowerRow.RowChainLift` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.LowerRow.RowLiftData` | 13 | 54% | 共有 | 1 |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `ThetaLift.LowerRow.TargetLattice` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `ThetaLift.PairLifts.AlgebraicPart` | 15 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartIntegrality` | 18 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 18 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.AlgebraicPartJetBounds` | 9 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CentralAction` | 16 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CharacterLiftNorm` | 30 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 30 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.CriticalCharacterPairLift` | 40 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 40 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.MonomialWeylCoefficients` | 6 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.NormalizedPairLiftExpansion` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftConjugateNorm` | 14 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.PairLiftGaloisEquivariance` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.PairLifts.TameCharacterMeasures` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.AdjointThetaLift` | 25 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ChainGoodLifts` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.DescentPairOfData` | 13 | 92% | New.Data.integral_forms_long_of_targetIndexNorm_le | 12 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.SingleLifts.LiftHeckePolynomials` | 2 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.ParamWOrdering` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.SingleLifts.TwistGoodLifts` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainConjugateNorm` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ChainDatumExpansion` | 25 | 56% | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 14 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `ThetaLift.UpperRow.ChainValuation` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.ColumnLiftData` | 40 | 92% | 共有 |  | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `ThetaLift.UpperRow.FinalRestriction` | 3 | 100% | シーソー恒等式 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.FlipScaleOfData` | 1 | 100% | シーソー恒等式 |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.HeckeTransfer` | 23 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.LiftLawsModuloN` | 26 | 96% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.LiftsAtLevelPrime` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.RamifiedLiftVanishing` | 5 | 80% | シーソー恒等式 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `ThetaLift.UpperRow.RankTwistSpaceCharacter` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaLift.UpperRow.TranslationSupport` | 4 | 50% | シーソー恒等式 |  | 1 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.Divisibility.DiagramComparison` | 16 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes` | 10 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.GainComparison` | 6 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ColengthAtLevel` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation` | 5 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LevelPrime.ValuationAtLevel` | 4 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.LocalDivisibility` | 3 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.NeighborLiftValuation` | 19 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 19 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.RestrictedChainValuation` | 5 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.SourceMinorCoordinates` | 6 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Divisibility.StandardLiftValuation` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.GainExponentBounds` | 2 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincare` | 5 | 80% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.ProjectedPoincareIndex` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareLocalBounds` | 3 | 67% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `UpperBound.ProjectedPoincareMinors` | 7 | 71% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.ProjectedPoincareNorm` | 5 | 60% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `UpperBound.Seesaw.AdmissibleChainData` | 16 | 100% | シーソー恒等式 |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.EdgePairEvaluation` | 18 | 89% | シーソー恒等式 |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.Sandwich` | 11 | 100% | シーソー恒等式 |  |  |  | 11 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.SeesawIdentity` | 9 | 78% | シーソー恒等式 |  |  |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `UpperBound.Seesaw.UnfoldingStageEvaluation` | 19 | 79% | シーソー恒等式 |  |  |  | 15 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |
| `UpperBound.Seesaw.UnfoldingStages` | 3 | 100% | シーソー恒等式 |  |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Seesaw.WeightedLevelClasses` | 27 | 100% | シーソー恒等式 |  |  |  | 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `UpperBound.Size.ChainSize` | 8 | 38% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |  |  |  |  |  | 3 |  |
| `UpperBound.Size.CompositeLiftSize` | 10 | 40% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  | 4 |  |
| `UpperBound.TheoremASpanning` | 1 | 100% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.FiniteGL.BadTypeCoefficients` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.FiniteGL.Labels` | 10 | 50% | 共有 | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.General.Arithmetic` | 3 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.BlockIndex` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.General.Blocks` | 2 | 50% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.ColumnCounts` | 6 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 6 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DeterminantProducts.StackedDeterminant` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DeterminantProducts.Substitutions` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution` | 10 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 10 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.ProductsOfMinors` | 2 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.General.RegularParameters.WeightsOfRegularParameters` | 14 | 71% | 共有 | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.General.Signs` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.GridCentres` | 15 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 15 |  |
| `YoungDiagram.GridInterlacing` | 9 | 67% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.GridNodes` | 25 | 52% | New.Data.integral_forms_long_of_targetIndexNorm_le | 13 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 12 |  |
| `YoungDiagram.Indices.IndexCounts` | 3 | 67% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.LabelsAndIndexTypes` | 1 | 100% | New.Data.integral_forms_long_of_targetIndexNorm_le | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Indices.LiftRanks` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Indices.RowIndices` | 10 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  |
| `YoungDiagram.Indices.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.MarkedDiagramCounts` | 1 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Parameters` | 12 | 75% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.Parameters.CentreSystem` | 40 | 92% | 共有 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 37 |  |
| `YoungDiagram.Parameters.GridBlocks` | 4 | 50% | New.Data.integral_forms_long_of_targetIndexNorm_le | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |
| `YoungDiagram.RowSize` | 13 | 69% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| `YoungDiagram.SteepNumbering` | 5 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `YoungDiagram.SteepParameters` | 6 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `YoungDiagram.TargetParameter` | 3 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 |  |
| `YoungDiagram.TruncatedDiagramCounts` | 7 | 100% | New.Data.exists_targetMinorCoordinates_projectedPoincare |  | 7 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `YoungDiagram.Weights.SourceDiagramBoxes` | 1 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| `YoungDiagram.Weights.WeightColumns` | 19 | 95% | 共有 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |
| `YoungDiagram.Weights.WeightParameters` | 30 | 100% | 共有 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 30 |  |
| `YoungDiagram.Weights.Weights` | 6 | 67% | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 |  |

ファイル 684。純度 100% のファイル 505、80% 以上 566、50% 未満 17。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | New.Data.integral_forms_long_of_targetIndexNorm_le | New.Data.exists_targetMinorCoordinates_projectedPoincare | New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | シーソー恒等式 | New.BesselSeriesData.enorm_amplitudeSum_mul_le | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | New.Data.hasAmplitudeBlocks_scaledPoincare | New.BesselSeriesData.nonempty_linkComplementLattice | New.Data.besselSystem | New.Data.instHasLevelAndSizeBoundsEFilling | New.Parameters.hasNormalForm_atRoot | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | New.Floors.Gauge.lintegral_le_of_shells | New.Data.isNearIsometry_e₀_comp_scaledPoincare | New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume | New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt | New.BesselSeriesData.exists_isFillingData | New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | New.BesselSeriesData.pairDiscriminant_sq_le | New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | New.BesselSeriesData.exists_lifts_linkDiscSq_le | New.BesselSeriesData.card_reducedImage_besselU | New.Parameters.norm_jet_le_of_isVacuumCombination | New.Parameters.pairedOrbitLength_spec | New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq | New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator | New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | New.Data.le_finrank_ramifiedSourceForm | New.Parameters.norm_jet_jetSeries_le_one | New.Floors.Gauge.lintegral_mul_invDepthWeight_le | New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le | New.Parameters.exists_isJetConjugation | New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub | New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | New.Data.compositeLiftLogError_le_errorUnit | New.Data.trace_heckeOnGood_eq | New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | New.CMLattice.negLogThetaFrobeniusQuotient_spec | New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep | New.exists_few_translates_finrank_map_ge | New.Parameters.instWeilDataE | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `PoincareMap` | 3089 |  |  | 581 |  | 373 | 200 |  | 78 | 74 | 65 | 5 |  |  | 47 | 30 | 38 |  | 37 | 36 |  | 30 | 27 | 26 | 22 |  |  | 17 | 17 |  |  |  | 15 | 14 |  | 13 | 12 | 11 |  |  |  |  | 10 |  |  | 1311 |  |
| `GoodTwists` | 1783 | 1783 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `LowerBound` | 1506 | 1500 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 6 |  |
| `NumberTheory` | 979 | 133 | 242 | 23 | 9 |  |  |  |  |  |  | 2 | 6 |  |  |  |  |  |  |  | 3 |  |  |  |  |  | 20 |  |  |  |  | 1 |  |  |  |  |  |  | 6 |  |  | 6 |  |  | 10 | 322 | 196 |
| `ThetaLift` | 978 | 422 | 83 |  | 301 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 148 |  |
| `Exchange` | 462 | 462 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `ThetaFunction` | 432 | 131 | 5 |  |  |  |  |  |  |  |  |  | 46 |  |  |  |  | 38 |  |  | 1 |  |  |  |  | 13 |  |  |  |  |  | 14 |  |  | 13 |  |  |  |  |  |  | 5 |  |  |  | 166 |  |
| `AutomorphicForm` | 391 | 60 | 51 | 1 | 77 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  | 16 |  |  |  |  |  |  |  |  | 10 | 11 |  |  |  |  | 160 |  |
| `ElementaryDivisors` | 358 |  | 358 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `DiscreteSeries` | 317 | 12 |  |  |  |  |  | 195 |  |  | 2 |  |  | 52 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 56 |  |
| `YoungDiagram` | 279 | 51 | 17 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 202 |  |
| `Setting` | 262 | 3 | 3 |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  | 105 | 148 |
| `UpperBound` | 235 |  | 97 |  | 95 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |  |  |  |  |  | 29 |  |
| `LinearAlgebra` | 230 | 35 | 146 |  |  |  |  |  |  |  |  |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 10 |  | 35 |  |
| `JetEstimates` | 160 | 76 | 68 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 8 |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  | 7 |  |
| `BesselPoincare` | 96 |  |  | 7 |  |  |  |  | 4 |  | 6 | 45 |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 29 |  |
| `ProductFormula` | 75 | 24 | 24 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 27 |  |
| `OneSidedBound` | 9 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |
| `MainInequality` | 8 |  |  | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 5 |  |
| `Criterion` | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| New.Data.integral_forms_long_of_targetIndexNorm_le | 4692 | 291 | 13 | GoodTwists 1783、LowerBound 1500、Exchange 462、ThetaLift 422 |
| New.Data.exists_targetMinorCoordinates_projectedPoincare | 1094 | 117 | 11 | ElementaryDivisors 358、NumberTheory 242、LinearAlgebra 146、UpperBound 97 |
| New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le | 615 | 55 | 5 | PoincareMap 581、NumberTheory 23、BesselPoincare 7、MainInequality 3 |
| シーソー恒等式 | 482 | 39 | 4 | ThetaLift 301、UpperBound 95、AutomorphicForm 77、NumberTheory 9 |
| New.BesselSeriesData.enorm_amplitudeSum_mul_le | 373 | 24 | 1 | PoincareMap 373 |
| New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | 200 | 14 | 1 | PoincareMap 200 |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 195 | 8 | 1 | DiscreteSeries 195 |
| New.Data.hasAmplitudeBlocks_scaledPoincare | 82 | 9 | 2 | PoincareMap 78、BesselPoincare 4 |
| New.BesselSeriesData.nonempty_linkComplementLattice | 74 | 8 | 1 | PoincareMap 74 |
| New.Data.besselSystem | 73 | 6 | 3 | PoincareMap 65、BesselPoincare 6、DiscreteSeries 2 |
| New.Data.instHasLevelAndSizeBoundsEFilling | 54 | 8 | 4 | BesselPoincare 45、PoincareMap 5、NumberTheory 2、Setting 2 |
| New.Parameters.hasNormalForm_atRoot | 52 | 6 | 2 | ThetaFunction 46、NumberTheory 6 |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 52 | 1 | 1 | DiscreteSeries 52 |
| New.Floors.Gauge.lintegral_le_of_shells | 47 | 5 | 1 | PoincareMap 47 |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | 39 | 8 | 3 | PoincareMap 30、BesselPoincare 5、LinearAlgebra 4 |
| New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume | 38 | 1 | 1 | PoincareMap 38 |
| New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul | 38 | 3 | 1 | ThetaFunction 38 |
| _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt | 37 | 6 | 1 | PoincareMap 37 |
| New.BesselSeriesData.exists_isFillingData | 36 | 2 | 1 | PoincareMap 36 |
| New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top | 35 | 14 | 6 | YoungDiagram 9、UpperBound 9、ThetaLift 8、AutomorphicForm 5 |
| New.BesselSeriesData.pairDiscriminant_sq_le | 30 | 2 | 1 | PoincareMap 30 |
| New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le | 27 | 3 | 1 | PoincareMap 27 |
| New.BesselSeriesData.exists_lifts_linkDiscSq_le | 26 | 2 | 1 | PoincareMap 26 |
| New.BesselSeriesData.card_reducedImage_besselU | 22 | 1 | 1 | PoincareMap 22 |
| New.Parameters.norm_jet_le_of_isVacuumCombination | 21 | 3 | 2 | ThetaFunction 13、JetEstimates 8 |
| New.Parameters.pairedOrbitLength_spec | 20 | 1 | 1 | NumberTheory 20 |
| New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq | 17 | 2 | 1 | PoincareMap 17 |
| New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator | 17 | 4 | 1 | PoincareMap 17 |
| New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq | 16 | 2 | 1 | ThetaLift 16 |
| New.Data.le_finrank_ramifiedSourceForm | 16 | 4 | 1 | AutomorphicForm 16 |
| New.Parameters.norm_jet_jetSeries_le_one | 16 | 6 | 3 | ThetaFunction 14、JetEstimates 1、NumberTheory 1 |
| New.Floors.Gauge.lintegral_mul_invDepthWeight_le | 15 | 2 | 1 | PoincareMap 15 |
| New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le | 14 | 4 | 1 | PoincareMap 14 |
| New.Parameters.exists_isJetConjugation | 13 | 4 | 1 | ThetaFunction 13 |
| New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts | 13 | 2 | 1 | PoincareMap 13 |
| New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub | 12 | 2 | 1 | PoincareMap 12 |
| New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts | 11 | 3 | 1 | PoincareMap 11 |
| New.Data.compositeLiftLogError_le_errorUnit | 11 | 5 | 2 | NumberTheory 6、UpperBound 5 |
| New.Data.trace_heckeOnGood_eq | 11 | 4 | 2 | AutomorphicForm 10、Setting 1 |
| New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt | 11 | 2 | 1 | AutomorphicForm 11 |
| New.CMLattice.negLogThetaFrobeniusQuotient_spec | 11 | 2 | 2 | NumberTheory 6、ThetaFunction 5 |
| New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep | 10 | 3 | 1 | PoincareMap 10 |
| New.exists_few_translates_finrank_map_ge | 10 | 2 | 1 | LinearAlgebra 10 |
| New.Parameters.instWeilDataE | 10 | 1 | 1 | NumberTheory 10 |


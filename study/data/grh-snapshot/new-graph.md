# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：26656。うち New（と Main・Statements）：10639
- New → New の辺：108765。New → Lib の辺：136169
- 輪（2 つ以上のノードの強連結成分）：43
    - 17 ノード：`New.Exchange.IntegralFrame`、`New.Exchange.IntegralFrame.BlockRelations`、`New.Exchange.IntegralFrame.BlockRelations.dualK_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.dualL_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_dualK` …
    - 13 ノード：`New.Heisenberg.IsVacuum`、`New.Heisenberg.IsVacuum.Model`、`New.Heisenberg.IsVacuum.apply_neg`、`New.Heisenberg.IsVacuum.apply_zero`、`New.Heisenberg.IsVacuum.conj_apply`、`New.Heisenberg.IsVacuum.cont` …
    - 8 ノード：`New.GridPath`、`New.GridPath.brecOn.go`、`New.GridPath.ctorElim`、`New.GridPath.ctorElimType`、`New.GridPath.ctorIdx`、`New.GridPath.down.elim` …
    - 7 ノード：`New.DiscreteModule`、`New.DiscreteModule.V`、`New.DiscreteModule.addCommGroup`、`New.DiscreteModule.continuous`、`New.DiscreteModule.moduleR`、`New.DiscreteModule.topologicalSpace` …
    - 7 ノード：`New.LineBundle`、`New.LineBundle.cover`、`New.LineBundle.opens`、`New.LineBundle.regular`、`New.LineBundle.transition`、`New.LineBundle.transition_self` …
    - 5 ノード：`New.Space`、`New.Space.J`、`New.Space.gram_point`、`New.Space.map_J`、`New.Space.x`
    - 5 ノード：`New.IsPadicAt`、`New.IsPadicAt.comap_eq`、`New.IsPadicAt.continuous`、`New.IsPadicAt.map_algebraMap`、`New.IsPadicAt.valRingBelow_eq`
    - 4 ノード：`New.ValuativeArc`、`New.ValuativeArc.genericPt`、`New.ValuativeArc.genericPt_eq`、`New.ValuativeArc.toAlgebra`
    - 4 ノード：`New.Lift.DiagTensor`、`New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat`、`New.Lift.DiagTensor.instModule`、`New.Lift.instAddCommGroupDiagTensor`
    - 4 ノード：`New.exists_mem_besselU_frameMatrix_eq_one_add_row`、`_private.Lib.DiscreteSeries.Bessel.Basic.0.New.exists_mem_besselU_frameMatrix_eq_one_add_row._sparseCasesOn_1_1.else_eq`、`_private.Lib.DiscreteSeries.Bessel.Basic.0.New.exists_mem_besselU_frameMatrix_eq_one_add_row.match_1_1.congr_eq_3`、`_private.Lib.DiscreteSeries.Bessel.Basic.0.New.exists_mem_besselU_frameMatrix_eq_one_add_row.match_1_1.splitter`

## 1. New のフォルダの間の辺

行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。

順向きの辺 22113、逆向きの辺 20997（48.7%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| Determinant | 1130 | 55 |
| OneLift | 813 | 51 |
| Reduction | 592 | 41 |
| Spanning | 3122 | 28 |
| UpperBound | 2110 | 28 |
| Congruences | 1757 | 28 |
| Derivatives | 790 | 23 |
| Appendix | 323 | 3 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | Determinant | OneLift | Reduction | Spanning | UpperBound | Congruences | Derivatives | Appendix | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Determinant** |  | 67 | 5550 | 15 | 3248 | 2 | 350 | 6 |  |
| **OneLift** | 195 |  | 5744 | 4 | 3852 | 4 | 584 |  |  |
| **Reduction** | 9 |  |  | 24 | 444 |  | 25 |  | 2 |
| **Spanning** | 17 |  | 2079 |  | 1165 |  | 93 | 35 |  |
| **UpperBound** | 1 | 4 | 9712 | 5 |  |  | 603 |  |  |
| **Congruences** | 83 | 111 | 4080 | 16 | 1121 |  | 296 |  |  |
| **Derivatives** |  |  | 3551 |  | 13 |  |  |  |  |
| **Appendix** |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- Congruences、Derivatives、Determinant、OneLift、Reduction、Spanning、UpperBound

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 1 | Congruences、Derivatives、Determinant、OneLift、Reduction、Spanning、UpperBound |
| 0 | Appendix、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 419 |
| 1 | 394 |
| 2 | 332 |
| 3 | 307 |
| 4 | 337 |
| 5 | 299 |
| 6 | 242 |
| 7 | 217 |
| 8 | 208 |
| 9 | 178 |
| 10 | 129 |
| 11 | 103 |
| 12 | 87 |
| 13 | 99 |
| 14 | 112 |
| 15 | 98 |
| 16 | 111 |
| 17 | 107 |
| 18 | 91 |
| 19 | 106 |
| 20 | 123 |
| 21 | 118 |
| 22 | 140 |
| 23 | 157 |
| 24 | 111 |
| 25 | 101 |
| 26 | 111 |
| 27 | 161 |
| 28 | 182 |
| 29 | 149 |
| 30 | 135 |
| 31 | 140 |
| 32 | 103 |
| 33 | 88 |
| 34 | 86 |
| 35 | 94 |
| 36 | 76 |
| 37 | 75 |
| 38 | 90 |
| 39 | 105 |
| 40 | 140 |
| 41 | 135 |
| 42 | 152 |
| 43 | 134 |
| 44 | 123 |
| 45 | 123 |
| 46 | 132 |
| 47 | 138 |
| 48 | 162 |
| 49 | 174 |
| 50 | 155 |
| 51 | 206 |
| 52 | 196 |
| 53 | 172 |
| 54 | 149 |
| 55 | 136 |
| 56 | 107 |
| 57 | 78 |
| 58 | 69 |
| 59 | 82 |
| 60 | 70 |
| 61 | 91 |
| 62 | 103 |
| 63 | 102 |
| 64 | 80 |
| 65 | 62 |
| 66 | 37 |
| 67 | 29 |
| 68 | 25 |
| 69 | 30 |
| 70 | 22 |
| 71 | 23 |
| 72 | 40 |
| 73 | 79 |
| 74 | 84 |
| 75 | 73 |
| 76 | 63 |
| 77 | 55 |
| 78 | 51 |
| 79 | 54 |
| 80 | 48 |
| 81 | 41 |
| 82 | 40 |
| 83 | 32 |
| 84 | 22 |
| 85 | 12 |
| 86 | 8 |
| 87 | 7 |
| 88 | 9 |
| 89 | 9 |
| 90 | 8 |
| 91 | 10 |
| 92 | 12 |
| 93 | 11 |
| 94 | 10 |
| 95 | 8 |
| 96 | 10 |
| 97 | 9 |
| 98 | 7 |
| 99 | 6 |
| 100 | 8 |
| 101 | 9 |
| 102 | 8 |
| 103 | 6 |
| 104 | 4 |
| 105 | 7 |
| 106 | 3 |
| 107 | 4 |
| 108 | 4 |
| 109 | 2 |
| 110 | 1 |
| 111 | 1 |
| 112 | 1 |
| 113 | 1 |
| 114 | 1 |
| 115 | 1 |
| 116 | 1 |
| 117 | 1 |

高さの上位（New）：

- 117：`New.grh`（New.Reduction.OneSidedBound）
- 116：`New.eventually_primeRemainder_le_rpow`（New.Reduction.OneSidedBound）
- 115：`New.eventually_primeRemainder_natCast_le`（New.Reduction.OneSidedBound）
- 114：`New.Data.primeRemainder_le`（New.Reduction.OneSidedBound）
- 113：`New.star_inequality`（New.Reduction.MainInequality）
- 112：`New.Data.integral_forms_long`（New.Determinant.Twist.LongForms）
- 111：`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`（New.Determinant.Twist.LongForms）
- 110：`New.Data.heightLe_liftDeterminant_ratio`（New.OneLift.LiftVolumeHeight）
- 109：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.Determinant.Twist.LongForms）
- 109：`New.Data.isComparisonOperator_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 108：`New.Data.inner_goodLift_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 108：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 108：`New.Data.exists_span_short_lifts_eq_top`（New.Determinant.AuxiliaryForms.SpanningForms）
- 108：`New.Data.heckeValueProd_div_eq`（New.OneLift.LiftVolumeHeight）
- 107：`New.Data.adjoint_glue_goodLift`（New.OneLift.LiftVolumeHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [10639]  (Reduction.OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [10617]  (Reduction.OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [10601]  (Reduction.OneSidedBound)
      New.Data.primeRemainder_le  [10372]  (Reduction.OneSidedBound)
        New.star_inequality  [10301]  (Reduction.MainInequality)
          New.Data.integral_forms_long  [4193]  (Determinant.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [2958]  (Determinant.Twist.LongForms)
              New.exists_isRegularFamily  [1798]  (Congruences.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1782]  (Congruences.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1075]  (Congruences.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1074]  (Congruences.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1065]  (Congruences.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForms  [1057]  (Congruences.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms  [1000]  (Congruences.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [727]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [726]  (Congruences.FirstOrder.RibetElement)
                                New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [525]  (Congruences.FirstOrder.TraceRelations)
                                  New.Selmer.summand_defect_le_at_place  [517]  (Congruences.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_isSummandClass  [513]  (Congruences.LocalLoss.CrystallineDefect)
                                      New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [165]  (Congruences.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [66]  (Congruences.Lifting.CutExponentBounds)
                                          New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [30]  (Congruences.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap  [27]  (Congruences.Lifting.CutExponentBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [24]  (Congruences.Lifting.CutExponentBounds)
                                                New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [21]  (Congruences.Lifting.LongGap)
                                                  New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap  [15]  (Congruences.Lifting.LongGap)
                                          New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut  [17]  (Congruences.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_next_le  [16]  (Congruences.Lifting.CutExponentBounds)
                                        New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [52]  (Congruences.LocalLoss.CrystallineCocycles)
                                          New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [49]  (Congruences.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [46]  (Congruences.Lifting.CupOrthogonalityBounds)
                                              New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [37]  (Congruences.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [29]  (Congruences.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [28]  (Congruences.Lifting.FewLowJumps)
                                                    New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (Congruences.Lifting.FewLowJumps)
                                      New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [46]  (Congruences.LocalLoss.CrystallineDefect)
                                        New.Lift.hasCupExponent_of_isTameType  [44]  (Congruences.Lifting.CupOrthogonalityBounds)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [34]  (Congruences.Lifting.SafeMoves)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [22]  (Congruences.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (Congruences.Lifting.SidePoints)
                                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (Congruences.Lifting.SidePoints)
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [117]  (Congruences.FirstOrder.RibetLemma)
                                  New.Selmer.nonempty_characterRows  [25]  (Congruences.FirstOrder.RibetMatrices)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [25]  (Congruences.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (Congruences.FirstOrder.RibetMethod)
                                New.Selmer.mainLatticeSelmerBound_spec  [18]  (Congruences.FirstOrder.RibetElement)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [129]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [113]  (Congruences.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [28]  (Congruences.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [22]  (Congruences.FirstOrder.TrianglePrimes)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms  [123]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms  [112]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family  [99]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [77]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                          New.Selmer.baseLevelOfLabels_spec  [25]  (Congruences.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [493]  (Congruences.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [491]  (Congruences.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [341]  (Congruences.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [263]  (Congruences.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_card_le_and_length_le  [128]  (Congruences.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [109]  (Congruences.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [85]  (Congruences.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [76]  (Congruences.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (Congruences.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (Congruences.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [104]  (Congruences.Selmer.Line)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [32]  (Congruences.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [27]  (Congruences.Selmer.Line)
                                New.Selmer.exists_sharp_polynomial  [22]  (Congruences.Selmer.OneSystem)
                            New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [31]  (Congruences.Selmer.StickelbergerLine)
                            New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [17]  (Congruences.Selmer.Untied)
                              New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [16]  (Congruences.Selmer.Untied)
                        New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [32]  (Congruences.Selmer.GeneralTheorem)
                          New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add  [30]  (Congruences.Selmer.RootsOfUnity)
                            New.Selmer.exists_ellVal_eval_piecewise_le_add  [23]  (Congruences.Selmer.RootsOfUnity)
                              New.Selmer.exists_ellVal_eval_update_le_add  [22]  (Congruences.Selmer.RootsOfUnity)
                        New.Selmer.TwistPolynomials.isSmallTwist_twist  [15]  (Congruences.Selmer.GeneralTheorem)
                      New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [52]  (Congruences.Selmer.LValueSystems)
                        New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [49]  (Congruences.Selmer.LValueSystems)
                          New.Data.CriticalPair.criticalTwistMeasure_spec  [27]  (Congruences.Selmer.ClassSums)
                      New.Selmer.exists_selmerData_isTorsionLevel  [24]  (Congruences.Selmer.TwistingTheorem)
                        New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [23]  (Congruences.Selmer.MainSummands)
                  New.Selmer.mainSummandRep_spec  [27]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [23]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [22]  (Congruences.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [897]  (OneLift.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [319]  (OneLift.HeckeValues.TwistedValueHeights)
                  New.Data.heightLe_inv_ratio  [307]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.exists_isTestForm_le_norm_inner_trivialLift  [275]  (OneLift.HeckeValues.TwistedValueHeights)
                      New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff  [226]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [178]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [47]  (Derivatives.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [42]  (Derivatives.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [30]  (Derivatives.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (Derivatives.Sharpness.Couplings)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (Derivatives.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_of_unit_coefficients  [21]  (Derivatives.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_limit  [19]  (Derivatives.Sharpness.OneCurve)
                        New.Data.levelFrame_spec  [17]  (Derivatives.Vacuum.ShortVectors)
                      New.Data.monomialKernelTestForm_spec  [22]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.heightLe_norm_trivialLift_sq  [17]  (OneLift.HeckeValues.AlgebraicPartSize)
                New.Data.isComparisonOperator_comparisonOp  [293]  (OneLift.LiftVolumeHeight)
                  New.Rows.periodLift_injective  [89]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [86]  (OneLift.ComparisonOperator.ProductsSpan)
                      New.Data.exists_choiceFn_approx  [39]  (OneLift.ComparisonOperator.ProductsSpan)
                  New.Data.leftSideSeriesScale_spec  [28]  (OneLift.ComparisonOperator.FirstFactors)
                  New.Rows.twistFactor_mul_inner_adjoint_glue  [21]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.isOrthogonalToFalseLifts_comparisonOp  [17]  (OneLift.LiftVolumeHeight)
                    New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [16]  (OneLift.ComparisonOperator.GluingMaps)
                      New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [15]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.hasWeightNormSqLeIf_stackedDetProd  [16]  (OneLift.ComparisonOperator.LineCoordinates)
                  New.Data.normSqAt_comparisonOp_le  [16]  (OneLift.LiftVolumeHeight)
                New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [127]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                  New.Rows.stdClassSum_gramForm_eq_zero  [126]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                    New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [125]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                      New.Rows.descentsVanish_hyperbolicSum  [120]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                        New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [103]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [41]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [32]  (OneLift.FalseLifts.BottomOfTower)
                        New.SiegelWeil.descentsVanish_add_planes  [15]  (OneLift.FalseLifts.HyperbolicPlaneStep)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [16]  (OneLift.LiftVolumeHeight)
              New.Rows.exists_mul_stdClassSum_eq_integral_modKernel  [26]  (Determinant.Exchange.ExplicitMatching)
                New.Rows.exists_stdClassSum_eq_mul_integral_modKernel  [25]  (Determinant.Exchange.ExplicitMatching)
                  New.Rows.standardMatchedPolynomial_classSum  [22]  (Determinant.Exchange.ExplicitMatching)
                    New.Rows.standardMatchedPolynomial_spec  [16]  (Determinant.Exchange.ExplicitMatching)
              New.LValueData.inner_trivialLift_self_eq_L  [16]  (OneLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [485]  (Determinant.Twist.LongForms)
              New.Data.exists_span_short_lifts_eq_top  [484]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.exists_lowerChain_integral_and_weylNormSq_le  [359]  (Determinant.AuxiliaryForms.SpanningForms)
                  New.Data.exists_dualPairing_eq_mul_lastPathPeriod  [223]  (Determinant.AuxiliaryForms.SpanningForms)
                    New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod  [221]  (Determinant.AuxiliaryForms.SpanningForms)
                      New.Data.exists_transfersPeriods_first_last  [156]  (Determinant.AuxiliaryForms.DiagonalTurns)
                        New.Data.exists_transfersPeriods_of_turn  [125]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.exists_transfersPeriods_diagonal  [33]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.Corner.IsTurn.isPathDatum_turned  [28]  (Determinant.AuxiliaryForms.Turns)
                New.Data.flatRestriction_range_eq_top  [63]  (Determinant.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [62]  (Determinant.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [61]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [42]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [41]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [32]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.norm_realConv_translatedCoeff_le  [26]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.norm_poincare_period_sub_le  [21]  (Determinant.AuxiliaryForms.DeepLevelPoincarePeriod)
            New.Exchange.exchange_identity  [244]  (Determinant.Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [243]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [80]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_rowColExchangeIdentity_of_even_rank  [70]  (Determinant.Exchange.TheoremForPartners)
                    New.Exchange.exists_rowColExchangeIdentity_sum  [50]  (Determinant.Exchange.RealVectors)
                      New.Exchange.IsWittBump.isPeriodIdentity  [16]  (Determinant.Exchange.RealVectors)
                New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity  [55]  (Determinant.Exchange.LargeTriple)
                  New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity  [45]  (Determinant.Exchange.LargeTriple)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [17]  (Determinant.Exchange.NegativeIndices)
                New.Exchange.exists_equalRankThetaRatio_eq_const  [43]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_thetaLarge_cone_eq_mul  [24]  (Determinant.Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [15]  (Determinant.Exchange.ConeImage)
                New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul  [17]  (Determinant.Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [97]  (Determinant.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [91]  (Determinant.Twist.LongForms)
                New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq  [90]  (Determinant.Chain.NormOfChain)
                  New.Data.exists_div_chainDeterminant_one_eq  [86]  (Determinant.Chain.NormOfChain)
                    New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [84]  (Determinant.Chain.NormOfChain)
                      New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [34]  (Determinant.Chain.NormOfChain)
                        New.Data.exists_inner_chain_eq  [31]  (Determinant.Chain.NormOfChain)
                          New.Data.exists_inner_weightedChain_eq  [16]  (Determinant.Chain.NormOfChain)
                            New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (Determinant.Chain.TriangleNorms)
            New.Data.exists_isTriangle  [70]  (Determinant.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [31]  (Determinant.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [41]  (Determinant.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [38]  (Determinant.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [24]  (Determinant.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [19]  (Reduction.Lattices.TwistedLattice)
            New.Data.exists_hasSum_inner_triangleFirstLift  [15]  (Determinant.Chain.TriangleLifts)
          New.Data.indexLe_normalizedPoincare  [949]  (Reduction.ShortAndEnough)
            New.Data.indexLe_of_mem_image_normalizedPoincare  [944]  (Reduction.ShortAndEnough)
              New.Data.localRamifiedSourceModule_spec  [927]  (Reduction.ShortAndEnough)
                New.Data.localSourceModule_spec  [926]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [592]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [588]  (UpperBound.Divisibility.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [549]  (UpperBound.Divisibility.HeckeEdges)
                        New.FrobeniusCycle.elementary_divisors  [479]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction  [436]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.edgeConditionData_spec  [284]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.defectAverage_spec  [104]  (UpperBound.ElementaryDivisors.AveragingMap)
                                New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [30]  (UpperBound.ElementaryDivisors.AveragingMap)
                                  New.FrobeniusCycle.abs_weight_div_sub_defect_le  [29]  (UpperBound.ElementaryDivisors.AveragingMap)
                                    New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [16]  (UpperBound.ElementaryDivisors.FrobeniusFactors)
                                New.Average.invariantAverage_spec  [25]  (UpperBound.ElementaryDivisors.InvariantAverage)
                              New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (UpperBound.ElementaryDivisors.RootLemma)
                                New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (UpperBound.ElementaryDivisors.RootLemma)
                                  New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (UpperBound.ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [68]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.defectSlabDegrees_spec  [33]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [29]  (UpperBound.ElementaryDivisors.DefectCount)
                                    New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab  [15]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [20]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.prod_mul_volume_real_inter_degreeSlab  [17]  (UpperBound.ElementaryDivisors.PieriCone)
                            New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [46]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.sum_finrank_deepForms_le  [39]  (UpperBound.ElementaryDivisors.Depth)
                                New.FrobeniusCycle.exists_le_weight_of_mem_deepForms  [34]  (UpperBound.ElementaryDivisors.Depth)
                            New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                  New.Data.gaugeLe_compositeLift_at_N  [81]  (UpperBound.Divisibility.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [50]  (UpperBound.Divisibility.ValuationAtLevel)
                      New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [25]  (UpperBound.Objects.LiftLawsModuloN)
                  New.Parameters.norm_jet_minorProd_le_of_charges  [61]  (Derivatives.Divisibility.Count)
                    New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [51]  (Derivatives.Divisibility.Count)
                      New.exists_newDirection_dvd  [30]  (Derivatives.Divisibility.NullFrames)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [61]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [58]  (UpperBound.Divisibility.LocalDivisibility)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [48]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransfer_spec  [29]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                  New.Data.upIntegralExponent_spec  [20]  (UpperBound.Divisibility.ColengthAtLevel)
                    New.Data.colengthDvd_comap_upOperator_pow  [17]  (UpperBound.Divisibility.ColengthAtLevel)
                  New.Data.le_divisibilityBound  [19]  (UpperBound.Divisibility.JetExponent)
          New.Data.seesaw_identity  [457]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.gluedVacuumScale_seesawDatum_spec  [168]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.gluedVacuumScale_spec  [159]  (UpperBound.Seesaw.GoodDatum)
                New.Data.evaluatedDatumScale_spec  [155]  (UpperBound.Seesaw.GoodDatum)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [138]  (UpperBound.Seesaw.GoodDatum)
                    New.Seesaw.isAdmissibleEval_finEval  [117]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.exists_zeroTermFin_splitting_vacElem_eq_sum  [25]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (UpperBound.Seesaw.NeighbourVacuum)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [139]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.lowerChainCutScale_spec  [101]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [69]  (UpperBound.Seesaw.UnfoldingStages)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [19]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.enough_forms  [426]  (Reduction.ShortAndEnough)
            New.Data.exists_le_finrank_iSup_range_normalizedPoincare  [424]  (Reduction.ShortAndEnough)
              New.Data.isSpread_goodPoincare  [415]  (Spanning.SecondMoment.SpanningTheorem)
                New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [408]  (Spanning.SecondMoment.SpanningTheorem)
                  New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [405]  (Spanning.SecondMoment.SpanningTheorem)
                    New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [404]  (Spanning.Unfolding.Moments)
                      New.Filling.sum_secondMoment_le  [401]  (Spanning.Unfolding.MomentBounds)
                        New.Filling.secondMoment_fixer_isOpenElement_le  [367]  (Spanning.Unfolding.MomentBounds)
                          New.Filling.linkSecondMoment_isOpenElement_le  [364]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [324]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.sieve  [100]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieve)
                                    New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieve)
                                      New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.boundsDecay_prod  [26]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.sum_frequencies_le  [25]  (Spanning.MainTerm.GlobalSieve)
                                    New.sum_height_inv_cube_le  [19]  (Spanning.MainTerm.Frequencies)
                                      New.sum_weight_filter_denominator_eq_le  [17]  (Spanning.MainTerm.Frequencies)
                              New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem  [78]  (Spanning.MainTerm.FiniteSieveSystem)
                                New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le  [41]  (Spanning.MainTerm.FiniteSieveSystem)
                                  New.Filling.IsFillingData.exists_intermediateGroup_places  [36]  (Spanning.Frames.FixedLines)
                              New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [60]  (Spanning.MainTerm.EnergyEstimate)
                                New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [55]  (Spanning.MainTerm.SiegelTopBound)
                                  New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [29]  (Spanning.MainTerm.SiegelTopBound)
                                    New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [23]  (Spanning.MainTerm.SiegelTopBound)
                                      New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [21]  (Spanning.MainTerm.GlobalToLocal)
                                  New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (Spanning.MainTerm.SiegelTopBound)
                              New.Floors.IntegralPlace.IsLargeLatticeData.exists_step_function_eqOn_fiberPairing  [15]  (Spanning.Frames.TopFloor)
          New.Filling.enorm_amplitudeSum_mul_le  [348]  (Spanning.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [347]  (Spanning.RemainingTerms.Size)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [345]  (Spanning.RemainingTerms.Size)
                New.Filling.enorm_amplitudeSum_le_orbitBound_top  [192]  (Spanning.RemainingTerms.Size)
                  New.Filling.enorm_integral_besselKernel_le  [174]  (Spanning.RemainingTerms.Size)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [171]  (Spanning.Bessel.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [169]  (Spanning.Bessel.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [163]  (Spanning.Bessel.OpenCellPairing)
                          New.BesselSystem.exists_isOpenCellBound  [151]  (Spanning.Bessel.OpenCellBound)
                            New.BesselSystem.exists_isKernelBound_gramSection  [108]  (Spanning.Bessel.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [83]  (Spanning.Bessel.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [77]  (Spanning.Bessel.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [68]  (Spanning.Bessel.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [37]  (Spanning.Bessel.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [33]  (Spanning.Bessel.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [28]  (Spanning.Bessel.MeanValue)
                New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le  [145]  (Spanning.RemainingTerms.Size)
                  New.Filling.tsum_amplitudeMajorant_orbit_le  [125]  (Spanning.RemainingTerms.SchurOrbit)
                    New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le  [122]  (Spanning.RemainingTerms.SchurOrbit)
                      New.Filling.tsum_schurIntegral_le  [119]  (Spanning.RemainingTerms.SchurOrbit)
                        New.Filling.schurProductMajorant_spec  [44]  (Spanning.RemainingTerms.SchurOrbit)
                          New.Filling.HasCellRank.schurLocalMajorant_spec  [32]  (Spanning.RemainingTerms.SchurOrbit)
                            New.RealPlace.volumeRatioMajorant_spec  [31]  (Spanning.RemainingTerms.OneRealPlace)
          New.Data.exists_besselSystem  [244]  (Spanning.Bessel.FillingData)
            New.Floors.cutBesselLocalCorrelation_spec  [134]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [24]  (Spanning.Frames.RealPlaceGauge)
                New.Floors.RealPlaceSizes.exists_isCommonBound  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [19]  (Spanning.Frames.RealShells)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (Spanning.Frames.RealBandLimits)
            New.normalizedBesselAverage_spec  [23]  (Spanning.Bessel.CutTailBound)
            New.DiscreteSeries.IsSteep.exists_stationary_point  [20]  (Spanning.Bessel.LargeFunction)
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [195]  (Appendix.DiscreteSeries.PositionGroup)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [191]  (Appendix.DiscreteSeries.PositionGroup)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [168]  (Appendix.DiscreteSeries.Periods)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [156]  (Appendix.DiscreteSeries.Periods)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [153]  (Appendix.DiscreteSeries.Periods)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [151]  (Appendix.DiscreteSeries.Periods)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [108]  (Appendix.DiscreteSeries.Periods)
                        New.DiscreteSeries.gaussianAmplitude_spec  [99]  (Appendix.DiscreteSeries.GaussianShape)
                          New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp  [66]  (Appendix.DiscreteSeries.GaussianShape)
                            New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp  [62]  (Appendix.DiscreteSeries.GaussianShape)
                              New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp  [60]  (Appendix.DiscreteSeries.OneMinor)
                                New.DiscreteSeries.det_one_add_proj_mul_eq_exp  [42]  (Appendix.DiscreteSeries.MinorSecondOrder)
                                  New.DiscreteSeries.expMinorError_spec  [16]  (Appendix.DiscreteSeries.MinorSecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (Appendix.DiscreteSeries.MinorSecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec  [31]  (Appendix.DiscreteSeries.Localization)
          New.Filling.sum_termSize_mul_le  [186]  (Spanning.RemainingTerms.Sum)
            New.Filling.sum_pairDiscriminant_inv_le  [174]  (Spanning.RemainingTerms.Count)
              New.Filling.sum_pairDiscriminant_inv_le_tsum  [102]  (Spanning.RemainingTerms.Count)
                New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le  [90]  (Spanning.RemainingTerms.FramesOverLattice)
                  New.Filling.IsFrameSet.encard_le  [84]  (Spanning.RemainingTerms.FramesOverLattice)
                    _private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq  [74]  (Spanning.RemainingTerms.FramesOverLattice)
                      New.Filling.IsFrameSet.encard_le_of_le_termLattice  [67]  (Spanning.RemainingTerms.FramesOverLattice)
                        New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [51]  (Spanning.RemainingTerms.FramesOverLattice)
                          New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq  [30]  (Spanning.RemainingTerms.FramesOverLattice)
                            New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq  [17]  (Spanning.RemainingTerms.FramesOverLattice)
              New.Filling.sum_discriminant_inv_le  [63]  (Spanning.RemainingTerms.LatticesOfCorank)
                New.Filling.sum_tsum_discWeightIfRowVanishes_le  [42]  (Spanning.RemainingTerms.LatticesOfCorank)
                  New.Filling.tsum_index_saturatedLattice_le  [18]  (Spanning.RemainingTerms.LatticesOfCorank)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [17]  (Spanning.RemainingTerms.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [16]  (Spanning.RemainingTerms.Discriminants)
          New.Parameters.exists_hasNormalForm  [88]  (Derivatives.FormalGroup.ThetaProducts)
            New.CMLattice.exists_exponent_tsum  [66]  (Derivatives.FormalGroup.Exponent)
              New.CMLattice.exists_functional_equation_exponentSeries  [23]  (Derivatives.FormalGroup.Exponent)
                New.CMLattice.exists_smul_rescale_negLogThetaPart_sub_rescale_eq  [21]  (Derivatives.FormalGroup.Exponent)
                  New.CMLattice.exists_smul_negLogThetaPart_sub_rescale_eq  [20]  (Derivatives.FormalGroup.Exponent)
          New.Data.exists_poincareAt_eq_poincareMap_comp  [72]  (Spanning.Unfolding.SeriesPeriod)
            New.Filling.Fits.exists_integral_poincareSeries_eq_period  [71]  (Spanning.Unfolding.SeriesPeriod)
              New.Filling.Fits.exists_dotProduct_besselFn_eq_integral  [29]  (Spanning.Unfolding.SeriesPeriod)
                New.Filling.Fits.exists_besselFn_eq_integral  [27]  (Spanning.Unfolding.BesselFormula)
          New.Filling.nonempty_linkSplitting  [72]  (Spanning.RemainingTerms.Cut)
            New.Filling.minorNorm_sq_le_linkDiscSq_mul  [38]  (Spanning.RemainingTerms.Cut)
              New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal  [19]  (Spanning.RemainingTerms.Cut)
                New.Filling.le_genIndex_det_of_le_meetNorm  [18]  (Spanning.Unfolding.Climbing)
                  New.Filling.meetNorm_le_genIndex_det  [16]  (Spanning.Unfolding.Climbing)
          New.Data.instIsAdmissibleEFilling  [52]  (Spanning.Unfolding.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [22]  (Spanning.Unfolding.FillingAdmissible)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (Appendix.DiscreteSeries.StationaryPosition)
          New.Filling.sqrt_secondMoment_compl_besselS_le  [48]  (Spanning.Unfolding.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (Spanning.Unfolding.SquareExpansion)
          New.Floors.Gauge.lintegral_le_of_shells  [47]  (Spanning.Frames.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [44]  (Spanning.Frames.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [38]  (Spanning.Frames.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [37]  (Spanning.Frames.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [31]  (Spanning.Frames.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [29]  (Spanning.Frames.OneFrame)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [43]  (Spanning.SecondMoment.SpanningTheorem)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [29]  (Spanning.Unfolding.Moments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [25]  (Spanning.Unfolding.Moments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [23]  (Spanning.Unfolding.Moments)
                  New.Filling.re_sum_coeff_mul_trace_besselTranslate_le  [17]  (Spanning.Unfolding.Moments)
          New.Data.span_short_integralRamified_eq_top  [40]  (Reduction.ShortAndEnough)
            New.Data.weylNormSq_compositeLift_le  [31]  (UpperBound.Size.ArchimedeanSize)
              New.Data.weylNormSq_restrictedChain_le  [30]  (UpperBound.Size.ArchimedeanSize)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [35]  (Spanning.Unfolding.CutoffIntegral)
            New.Filling.exists_box_existsUnique_rowCoords_mem  [27]  (Spanning.Unfolding.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [33]  (Derivatives.Vacuum.StandardDataProducts)
          New.Filling.pairDiscriminant_sq_le  [30]  (Spanning.RemainingTerms.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (Spanning.RemainingTerms.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (Spanning.RemainingTerms.Gain)
          New.Filling.exists_lifts_linkDiscSq_le  [23]  (Spanning.RemainingTerms.LinkLattice)
          New.Filling.card_reducedImage_besselU  [22]  (Spanning.Unfolding.ReducedGroups)
            New.Filling.mem_reducedImage_besselU  [16]  (Spanning.Unfolding.ReducedGroups)
          New.Filling.exists_isFillingData  [22]  (Spanning.MainTerm.FillingLevel)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [20]  (UpperBound.Kernels.JetConjugatesAndBounds)
            New.Parameters.norm_jet_translate_le  [17]  (UpperBound.Kernels.JetConjugatesAndBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (Derivatives.Vacuum.ShortVectors)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [19]  (Spanning.Frames.FiniteShells)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (Derivatives.Vacuum.Divisibility)
          New.Data.IsChainDatum.expandedChainDatum_spec  [16]  (UpperBound.Divisibility.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (Spanning.Frames.Depth)
      New.eventually_exists_data_scales  [114]  (Reduction.OneSidedBound)
        New.eventually_exists_data  [113]  (Reduction.Data.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [37]  (Reduction.Data.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (Reduction.Data.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (Reduction.Data.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 10301（自身を含む）のうち、宣言 10 以上の枝 37 本に属するもの 7872、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2428。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 4193 | Congruences 1757、Determinant 1116、OneLift 812、Derivatives 246、UpperBound 164 |
| `New.Data.indexLe_normalizedPoincare` | 949 | UpperBound 837、Derivatives 82、Reduction 30 |
| `New.Data.seesaw_identity` | 457 | UpperBound 456、Derivatives 1 |
| `New.Data.enough_forms` | 426 | Spanning 421、Reduction 5 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 348 | Spanning 348 |
| `New.Data.exists_besselSystem` | 244 | Spanning 242、Appendix 2 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | Appendix 195 |
| `New.Filling.sum_termSize_mul_le` | 186 | Spanning 186 |
| `New.Parameters.exists_hasNormalForm` | 88 | Derivatives 88 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` | 72 | Spanning 72 |
| `New.Filling.nonempty_linkSplitting` | 72 | Spanning 72 |
| `New.Data.instIsAdmissibleEFilling` | 52 | Spanning 48、Reduction 4 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | Appendix 52 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | Spanning 47 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 43 | Spanning 41、UpperBound 1、Reduction 1 |
| `New.Data.span_short_integralRamified_eq_top` | 40 | UpperBound 33、Reduction 7 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 35 | Spanning 35 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 33 | Derivatives 33 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | Spanning 30 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 23 | Spanning 23 |
| `New.Filling.card_reducedImage_besselU` | 22 | Spanning 22 |
| `New.Filling.exists_isFillingData` | 22 | Spanning 22 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 20 | UpperBound 20 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | Derivatives 20 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 19 | Spanning 19 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | Derivatives 18 |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 16 | UpperBound 16 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | Spanning 15 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 12 | Spanning 12 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 12 | Spanning 12 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | Spanning 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | Spanning 11 |
| `New.Data.trace_heckeOnGood_eq` | 10 | Spanning 9、Reduction 1 |
| `New.Parameters.exists_isJetConjugation` | 10 | Derivatives 8、UpperBound 2 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | Spanning 10 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | Spanning 10 |
| （共有） | 2026 | Spanning 1097、UpperBound 481、Derivatives 200、Reduction 180、Appendix 56、Determinant 11 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3197 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data` | inductive | 2699 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2338 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.towerExp` | def | 2060 | New.Reduction.Data.AdmissibleData |
| `New.Data.E` | def | 1951 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1485 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instNumberFieldE` | thm | 1434 | New.Reduction.Data.AdmissibleData |
| `New.Filling` | inductive | 1339 | New.Spanning.Unfolding.Setup |
| `New.Data.instIsCMFieldE` | thm | 1008 | New.Reduction.Data.AdmissibleData |
| `New.Data.m` | def | 813 | New.Reduction.Data.AdmissibleData |
| `New.Data.Φ` | def | 775 | New.Reduction.Data.AdmissibleData |
| `New.Data.t` | def | 765 | New.Reduction.Data.AdmissibleData |
| `New.Filling.G` | def | 690 | New.Spanning.Unfolding.Setup |
| `New.Data.RowIndex` | def | 671 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Data.instFintypeRowIndex` | def | 651 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.E` | def | 632 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 603 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.instWeilDataE` | def | 587 | New.Derivatives.Field.WeilData |
| `New.Parameters.d` | def | 544 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.n` | def | 509 | New.Reduction.Data.AdmissibleData |
| `New.DescentPair.toLevelPlaces` | def | 494 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Filling.Classes` | def | 474 | New.Spanning.Unfolding.Setup |
| `New.Floors.PlaceData` | inductive | 463 | New.Spanning.Frames.Levels |
| `New.Filling.ratMiddle` | def | 441 | New.Spanning.Unfolding.Setup |
| `New.DescentPair` | inductive | 439 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Data.InitIndex` | def | 379 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.q₀` | def | 377 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.Twist.toTameChar` | def | 371 | New.Reduction.Data.LevelAndTwists |
| `New.Data.MFoldTwist` | inductive | 366 | New.Reduction.Data.LevelAndTwists |
| `New.Filling.GFin` | def | 360 | New.Spanning.Unfolding.Setup |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 131 | 22 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_isTestForm_le_norm_inner_trivialLift` | 120 | 91 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.gridRestrictionPoint_spec` | 112 | 34 | New.Determinant.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.exists_besselSystem` | 111 | 59 | New.Spanning.Bessel.FillingData |
| `New.Data.leftSideSeriesScale_spec` | 108 | 58 | New.OneLift.ComparisonOperator.FirstFactors |
| `New.Data.isTestForm_trivialLiftClassSum_pointForm` | 106 | 121 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 105 | 57 | New.Congruences.FitTwistsExist |
| `New.Data.heightLe_norm_trivialLift_sq` | 104 | 17 | New.OneLift.HeckeValues.AlgebraicPartSize |
| `New.Data.heightLe_liftDeterminant_ratio` | 101 | 13 | New.OneLift.LiftVolumeHeight |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.norm_lastPathPeriod_le` | 100 | 35 | New.Determinant.AuxiliaryForms.SpanningForms |
| `New.Data.filling` | 99 | 29 | New.Spanning.Bessel.FillingData |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 99 | 30 | New.UpperBound.Divisibility.ChainDatumExpansion |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 98 | 22 | New.OneLift.ComparisonOperator.GluingMaps |
| `New.Data.localSourceModule_spec` | 96 | 24 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.weylNormSq_restrictedChain_le` | 95 | 33 | New.UpperBound.Size.ArchimedeanSize |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 92 | 65 | New.OneLift.ComparisonOperator.ProductsSpan |
| `New.Data.instIsAdmissibleEFilling` | 91 | 37 | New.Spanning.Unfolding.FillingAdmissible |
| `New.Selmer.ribet_columns` | 91 | 53 | New.Congruences.FirstOrder.RibetElement |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 91 | 94 | New.OneLift.ComparisonOperator.ThreeExchanges |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4788（Lib の閉包 16017 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 973 |
| `Lib.General` | 895 |
| `Lib.Adelic` | 847 |
| `Lib.DiscreteSeries` | 480 |
| `Lib.PadicHodge` | 433 |
| `Lib.ClassField` | 427 |
| `Lib.GLn` | 168 |
| `Lib.SiegelWeil` | 159 |
| `Lib.GaloisRep` | 157 |
| `Lib.CM` | 153 |
| `Lib.LocalGL` | 43 |
| `Lib.Shimura` | 27 |
| `Lib.Analytic` | 16 |
| `Lib.Cohomology` | 4 |
| `Lib.Cyclotomic` | 3 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


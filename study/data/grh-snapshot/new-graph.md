# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：27148。うち New（と Main・Statements）：10738
- New → New の辺：109506。New → Lib の辺：137130
- 輪（2 つ以上のノードの強連結成分）：45
    - 17 ノード：`New.Exchange.IntegralFrame`、`New.Exchange.IntegralFrame.BlockRelations`、`New.Exchange.IntegralFrame.BlockRelations.dualK_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.dualL_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_dualK` …
    - 13 ノード：`New.Heisenberg.IsVacuum`、`New.Heisenberg.IsVacuum.Model`、`New.Heisenberg.IsVacuum.apply_neg`、`New.Heisenberg.IsVacuum.apply_zero`、`New.Heisenberg.IsVacuum.conj_apply`、`New.Heisenberg.IsVacuum.cont` …
    - 8 ノード：`New.GridPath`、`New.GridPath.brecOn.go`、`New.GridPath.ctorElim`、`New.GridPath.ctorElimType`、`New.GridPath.ctorIdx`、`New.GridPath.down.elim` …
    - 7 ノード：`New.DiscreteModule`、`New.DiscreteModule.V`、`New.DiscreteModule.addCommGroup`、`New.DiscreteModule.continuous`、`New.DiscreteModule.moduleR`、`New.DiscreteModule.topologicalSpace` …
    - 7 ノード：`New.LineBundle`、`New.LineBundle.cover`、`New.LineBundle.opens`、`New.LineBundle.regular`、`New.LineBundle.transition`、`New.LineBundle.transition_self` …
    - 5 ノード：`New.Space`、`New.Space.J`、`New.Space.gram_point`、`New.Space.map_J`、`New.Space.x`
    - 5 ノード：`New.IsPadicAt`、`New.IsPadicAt.comap_eq`、`New.IsPadicAt.continuous`、`New.IsPadicAt.map_algebraMap`、`New.IsPadicAt.valRingBelow_eq`
    - 4 ノード：`New.ValuativeArc`、`New.ValuativeArc.genericPt`、`New.ValuativeArc.genericPt_eq`、`New.ValuativeArc.toAlgebra`
    - 4 ノード：`New.Lift.DiagTensor`、`New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat`、`New.Lift.DiagTensor.instModule`、`New.Lift.instAddCommGroupDiagTensor`
    - 3 ノード：`New.Gf`、`New.Gf.atPlace`、`New.instGroupGf`

## 1. New のフォルダの間の辺

行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。

順向きの辺 26341、逆向きの辺 20274（43.5%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| Determinant | 1151 | 55 |
| OneLift | 814 | 51 |
| Reduction | 591 | 41 |
| Congruences | 1769 | 31 |
| UpperBound | 1722 | 31 |
| Derivatives | 637 | 29 |
| Spanning | 3141 | 28 |
| Foundation | 588 | 26 |
| Appendix | 323 | 3 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | Determinant | OneLift | Reduction | Congruences | UpperBound | Derivatives | Spanning | Foundation | Appendix | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Determinant** |  | 67 | 5667 | 2 | 485 | 11 | 15 | 3207 | 6 |  |
| **OneLift** | 195 |  | 5775 |  | 453 | 46 | 4 | 3954 |  |  |
| **Reduction** | 11 |  |  |  | 169 | 3 | 24 | 209 |  | 2 |
| **Congruences** | 83 | 111 | 4050 |  | 80 |  | 16 | 1335 |  |  |
| **UpperBound** | 1 |  | 8330 |  |  | 156 | 5 | 3455 |  |  |
| **Derivatives** |  |  | 2296 |  | 12 |  |  | 218 |  |  |
| **Spanning** | 17 |  | 2082 |  | 322 |  |  | 938 | 39 |  |
| **Foundation** |  |  | 2763 |  |  | 1 |  |  |  |  |
| **Appendix** |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- Congruences、Derivatives、Determinant、Foundation、OneLift、Reduction、Spanning、UpperBound

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 1 | Congruences、Derivatives、Determinant、Foundation、OneLift、Reduction、Spanning、UpperBound |
| 0 | Appendix、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 428 |
| 1 | 400 |
| 2 | 338 |
| 3 | 312 |
| 4 | 338 |
| 5 | 302 |
| 6 | 241 |
| 7 | 218 |
| 8 | 211 |
| 9 | 175 |
| 10 | 126 |
| 11 | 101 |
| 12 | 85 |
| 13 | 93 |
| 14 | 107 |
| 15 | 98 |
| 16 | 101 |
| 17 | 82 |
| 18 | 75 |
| 19 | 100 |
| 20 | 108 |
| 21 | 109 |
| 22 | 101 |
| 23 | 120 |
| 24 | 129 |
| 25 | 128 |
| 26 | 108 |
| 27 | 110 |
| 28 | 159 |
| 29 | 170 |
| 30 | 147 |
| 31 | 164 |
| 32 | 162 |
| 33 | 121 |
| 34 | 94 |
| 35 | 67 |
| 36 | 89 |
| 37 | 79 |
| 38 | 96 |
| 39 | 97 |
| 40 | 122 |
| 41 | 149 |
| 42 | 165 |
| 43 | 160 |
| 44 | 143 |
| 45 | 136 |
| 46 | 143 |
| 47 | 142 |
| 48 | 159 |
| 49 | 171 |
| 50 | 163 |
| 51 | 172 |
| 52 | 206 |
| 53 | 161 |
| 54 | 139 |
| 55 | 153 |
| 56 | 115 |
| 57 | 95 |
| 58 | 77 |
| 59 | 88 |
| 60 | 73 |
| 61 | 99 |
| 62 | 94 |
| 63 | 108 |
| 64 | 81 |
| 65 | 58 |
| 66 | 33 |
| 67 | 27 |
| 68 | 24 |
| 69 | 25 |
| 70 | 31 |
| 71 | 29 |
| 72 | 29 |
| 73 | 55 |
| 74 | 71 |
| 75 | 82 |
| 76 | 69 |
| 77 | 60 |
| 78 | 52 |
| 79 | 51 |
| 80 | 55 |
| 81 | 51 |
| 82 | 41 |
| 83 | 40 |
| 84 | 32 |
| 85 | 22 |
| 86 | 12 |
| 87 | 8 |
| 88 | 7 |
| 89 | 9 |
| 90 | 8 |
| 91 | 8 |
| 92 | 10 |
| 93 | 12 |
| 94 | 11 |
| 95 | 10 |
| 96 | 8 |
| 97 | 10 |
| 98 | 9 |
| 99 | 7 |
| 100 | 6 |
| 101 | 8 |
| 102 | 9 |
| 103 | 8 |
| 104 | 6 |
| 105 | 4 |
| 106 | 7 |
| 107 | 3 |
| 108 | 4 |
| 109 | 4 |
| 110 | 2 |
| 111 | 1 |
| 112 | 1 |
| 113 | 1 |
| 114 | 1 |
| 115 | 1 |
| 116 | 1 |
| 117 | 1 |
| 118 | 1 |

高さの上位（New）：

- 118：`New.grh`（New.Reduction.OneSidedBound）
- 117：`New.eventually_primeRemainder_le_rpow`（New.Reduction.OneSidedBound）
- 116：`New.eventually_primeRemainder_natCast_le`（New.Reduction.OneSidedBound）
- 115：`New.Data.primeRemainder_le`（New.Reduction.OneSidedBound）
- 114：`New.star_inequality`（New.Reduction.MainInequality）
- 113：`New.Data.integral_forms_long`（New.Determinant.Twist.LongForms）
- 112：`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`（New.Determinant.Twist.LongForms）
- 111：`New.Data.heightLe_liftDeterminant_ratio`（New.OneLift.LiftVolumeHeight）
- 110：`New.Data.isComparisonOperator_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 110：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.Determinant.Twist.LongForms）
- 109：`New.Data.heckeValueProd_div_eq`（New.OneLift.LiftVolumeHeight）
- 109：`New.Data.inner_goodLift_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 109：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 109：`New.Data.exists_span_short_lifts_eq_top`（New.Determinant.AuxiliaryForms.SpanningForms）
- 108：`New.Data.exists_lowerChain_integral_and_weylNormSq_le`（New.Determinant.AuxiliaryForms.SpanningForms）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [10738]  (Reduction.OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [10716]  (Reduction.OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [10700]  (Reduction.OneSidedBound)
      New.Data.primeRemainder_le  [10466]  (Reduction.OneSidedBound)
        New.star_inequality  [10395]  (Reduction.MainInequality)
          New.Data.integral_forms_long  [4226]  (Determinant.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [2977]  (Determinant.Twist.LongForms)
              New.exists_isRegularFamily  [1812]  (Congruences.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1796]  (Congruences.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1084]  (Congruences.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1083]  (Congruences.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1074]  (Congruences.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForms  [1066]  (Congruences.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms  [1009]  (Congruences.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [734]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [733]  (Congruences.FirstOrder.RibetElement)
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
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [124]  (Congruences.FirstOrder.RibetLemma)
                                  New.Selmer.nonempty_characterRows  [27]  (Congruences.FirstOrder.RibetMatrices)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [25]  (Congruences.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (Congruences.FirstOrder.RibetMethod)
                                New.Selmer.mainLatticeSelmerBound_spec  [18]  (Congruences.FirstOrder.RibetElement)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [129]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [113]  (Congruences.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [28]  (Congruences.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [22]  (Congruences.FirstOrder.TrianglePrimes)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms  [125]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms  [114]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family  [101]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [79]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                          New.Selmer.baseLevelOfLabels_spec  [25]  (Congruences.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [499]  (Congruences.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [497]  (Congruences.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [347]  (Congruences.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [269]  (Congruences.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_card_le_and_length_le  [128]  (Congruences.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [109]  (Congruences.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [85]  (Congruences.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [76]  (Congruences.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (Congruences.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (Congruences.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [110]  (Congruences.Selmer.Line)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [38]  (Congruences.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [33]  (Congruences.Selmer.Line)
                                New.Selmer.exists_sharp_polynomial  [28]  (Congruences.Selmer.OneSystem)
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
                  New.Selmer.mainSummandRep_spec  [26]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [21]  (Congruences.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [901]  (OneLift.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [320]  (OneLift.HeckeValues.TwistedValueHeights)
                  New.Data.heightLe_inv_ratio  [308]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.exists_isTestForm_le_norm_inner_trivialLift  [276]  (OneLift.HeckeValues.TwistedValueHeights)
                      New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff  [227]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [179]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [47]  (Derivatives.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [42]  (Derivatives.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [30]  (Derivatives.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (Derivatives.Sharpness.Couplings)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (Derivatives.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_of_unit_coefficients  [22]  (Derivatives.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_bound  [18]  (Derivatives.Sharpness.OneCurve)
                        New.Data.levelFrame_spec  [17]  (Derivatives.Vacuum.ShortVectors)
                      New.Data.monomialKernelTestForm_spec  [22]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.heightLe_norm_trivialLift_sq  [17]  (OneLift.HeckeValues.AlgebraicPartSize)
                New.Data.isComparisonOperator_comparisonOp  [296]  (OneLift.LiftVolumeHeight)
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
              New.Rows.exists_mul_stdClassSum_eq_integral_modKernel  [27]  (Determinant.Exchange.ExplicitMatching)
                New.Rows.exists_stdClassSum_eq_mul_integral_modKernel  [26]  (Determinant.Exchange.ExplicitMatching)
                  New.Rows.standardMatchedPolynomial_classSum  [23]  (Determinant.Exchange.ExplicitMatching)
                    New.Rows.standardMatchedPolynomial_spec  [17]  (Determinant.Exchange.ExplicitMatching)
              New.LValueData.inner_trivialLift_self_eq_L  [16]  (OneLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [492]  (Determinant.Twist.LongForms)
              New.Data.exists_span_short_lifts_eq_top  [491]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.exists_lowerChain_integral_and_weylNormSq_le  [366]  (Determinant.AuxiliaryForms.SpanningForms)
                  New.Data.exists_dualPairing_eq_mul_lastPathPeriod  [230]  (Determinant.AuxiliaryForms.SpanningForms)
                    New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod  [228]  (Determinant.AuxiliaryForms.SpanningForms)
                      New.Data.exists_transfersPeriods_first_last  [159]  (Determinant.AuxiliaryForms.DiagonalTurns)
                        New.Data.exists_transfersPeriods_of_turn  [128]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.exists_transfersPeriods_diagonal  [36]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.Corner.IsTurn.isPathDatum_turned  [28]  (Determinant.AuxiliaryForms.Turns)
                New.Data.flatRestriction_range_eq_top  [63]  (Determinant.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [62]  (Determinant.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [61]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [42]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [41]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [32]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.norm_realConv_translatedCoeff_le  [26]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.norm_poincare_period_sub_le  [21]  (Determinant.AuxiliaryForms.DeepLevelPoincarePeriod)
            New.Exchange.exchange_identity  [249]  (Determinant.Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [248]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [82]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_rowColExchangeIdentity_of_even_rank  [72]  (Determinant.Exchange.TheoremForPartners)
                    New.Exchange.exists_rowColExchangeIdentity_sum  [52]  (Determinant.Exchange.RealVectors)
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
            New.Exchange.one_square_identity_of_isEdgeFamily  [43]  (Determinant.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [40]  (Determinant.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [26]  (Determinant.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [19]  (Reduction.Lattices.TwistedLattice)
            New.Data.exists_hasSum_inner_triangleFirstLift  [15]  (Determinant.Chain.TriangleLifts)
          New.Data.indexLe_normalizedPoincare  [967]  (Reduction.ShortAndEnough)
            New.Data.indexLe_of_mem_image_normalizedPoincare  [962]  (Reduction.ShortAndEnough)
              New.Data.localRamifiedSourceModule_spec  [945]  (Reduction.ShortAndEnough)
                New.Data.localSourceModule_spec  [944]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [602]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [598]  (UpperBound.Divisibility.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [559]  (UpperBound.Divisibility.HeckeEdges)
                        New.FrobeniusCycle.elementary_divisors  [483]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction  [440]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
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
                            New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [50]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.sum_finrank_deepForms_le  [43]  (UpperBound.ElementaryDivisors.Depth)
                                New.FrobeniusCycle.le_deepFormMaxWeight_of_mem_deepForms  [36]  (UpperBound.ElementaryDivisors.Depth)
                            New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                  New.Data.gaugeLe_compositeLift_at_N  [84]  (UpperBound.Divisibility.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [53]  (UpperBound.Divisibility.ValuationAtLevel)
                      New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [28]  (Foundation.Objects.LiftLawsModuloN)
                  New.Parameters.norm_jet_minorProd_le_of_charges  [66]  (Derivatives.Divisibility.Count)
                    New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [56]  (Derivatives.Divisibility.Count)
                      New.exists_congruenceDirectionInputs  [18]  (Derivatives.Divisibility.NullFrames)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [61]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [58]  (UpperBound.Divisibility.LocalDivisibility)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [48]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransfer_spec  [29]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                  New.Data.upIntegralExponent_spec  [20]  (UpperBound.Divisibility.ColengthAtLevel)
                    New.Data.colengthDvd_comap_upOperator_pow  [17]  (UpperBound.Divisibility.ColengthAtLevel)
                  New.Data.le_divisibilityBound  [19]  (UpperBound.Divisibility.JetExponent)
          New.Data.seesaw_identity  [479]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.gluedVacuumScale_seesawDatum_spec  [171]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.gluedVacuumScale_spec  [162]  (UpperBound.Seesaw.GoodDatum)
                New.Data.evaluatedDatumScale_spec  [158]  (UpperBound.Seesaw.GoodDatum)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [141]  (UpperBound.Seesaw.GoodDatum)
                    New.Seesaw.isAdmissibleEval_finEval  [120]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec  [28]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (UpperBound.Seesaw.NeighbourVacuum)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [140]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.lowerChainCutScale_spec  [101]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [69]  (UpperBound.Seesaw.UnfoldingStages)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [20]  (UpperBound.Seesaw.UnfoldingStages)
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
          New.Data.exists_besselSystem  [253]  (Spanning.Bessel.FillingData)
            New.Floors.cutBesselLocalCorrelation_spec  [134]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [24]  (Spanning.Frames.RealPlaceGauge)
                New.Floors.RealPlaceSizes.exists_isCommonBound  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [19]  (Spanning.Frames.RealShells)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (Spanning.Frames.RealPlaceGauge)
            New.DiscreteSeries.IsSteep.exists_stationary_point  [25]  (Spanning.Bessel.LargeFunction)
            New.normalizedBesselAverage_spec  [23]  (Spanning.Bessel.CutTailBound)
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
          New.Parameters.exists_hasNormalForm  [91]  (Derivatives.FormalGroup.ThetaProducts)
            New.CMLattice.exists_exponent_tsum  [69]  (Derivatives.FormalGroup.Exponent)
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
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [34]  (Derivatives.Vacuum.StandardDataProducts)
          New.Filling.pairDiscriminant_sq_le  [30]  (Spanning.RemainingTerms.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (Spanning.RemainingTerms.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (Spanning.RemainingTerms.Gain)
          New.Filling.exists_lifts_linkDiscSq_le  [23]  (Spanning.RemainingTerms.LinkLattice)
          New.Filling.exists_isFillingData  [22]  (Spanning.MainTerm.FillingLevel)
          New.Filling.card_reducedImage_besselU  [22]  (Spanning.Unfolding.ReducedGroups)
            New.Filling.mem_reducedImage_besselU  [16]  (Spanning.Unfolding.ReducedGroups)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [21]  (UpperBound.Kernels.JetConjugatesAndBounds)
            New.Parameters.norm_jet_translate_le  [18]  (UpperBound.Kernels.JetConjugatesAndBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (Derivatives.Vacuum.ShortVectors)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [19]  (Spanning.Frames.FiniteShells)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (Derivatives.Vacuum.Divisibility)
          New.Data.IsChainDatum.expandedChainDatum_spec  [16]  (UpperBound.Divisibility.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (Spanning.Frames.Depth)
      New.eventually_exists_data_scales  [119]  (Reduction.OneSidedBound)
        New.eventually_exists_data  [118]  (Reduction.Data.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [42]  (Reduction.Data.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (Reduction.Data.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (Reduction.Data.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 10395（自身を含む）のうち、宣言 10 以上の枝 37 本に属するもの 7960、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2434。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 4226 | Congruences 1769、Determinant 1132、OneLift 814、Derivatives 231、Foundation 136 |
| `New.Data.indexLe_normalizedPoincare` | 967 | UpperBound 783、Derivatives 85、Foundation 69、Reduction 29、Determinant 1 |
| `New.Data.seesaw_identity` | 479 | UpperBound 477、Foundation 2 |
| `New.Data.enough_forms` | 426 | Spanning 421、Reduction 5 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 348 | Spanning 348 |
| `New.Data.exists_besselSystem` | 253 | Spanning 251、Appendix 2 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | Appendix 195 |
| `New.Filling.sum_termSize_mul_le` | 186 | Spanning 186 |
| `New.Parameters.exists_hasNormalForm` | 91 | Derivatives 91 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` | 72 | Spanning 72 |
| `New.Filling.nonempty_linkSplitting` | 72 | Spanning 72 |
| `New.Data.instIsAdmissibleEFilling` | 52 | Spanning 48、Reduction 4 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | Appendix 52 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | Spanning 47 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 43 | Spanning 41、Foundation 1、Reduction 1 |
| `New.Data.span_short_integralRamified_eq_top` | 40 | UpperBound 27、Reduction 7、Foundation 6 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 35 | Spanning 35 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 34 | Derivatives 34 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | Spanning 30 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 23 | Spanning 23 |
| `New.Filling.exists_isFillingData` | 22 | Spanning 22 |
| `New.Filling.card_reducedImage_besselU` | 22 | Spanning 22 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 21 | UpperBound 21 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | Derivatives 20 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 19 | Spanning 19 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | Derivatives 18 |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 16 | UpperBound 16 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | Spanning 15 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 13 | Spanning 13 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 12 | Spanning 12 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | Spanning 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | Spanning 11 |
| `New.Parameters.exists_isJetConjugation` | 10 | Derivatives 8、UpperBound 2 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | Spanning 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | Spanning 9、Reduction 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | Spanning 10 |
| （共有） | 2033 | Spanning 1103、UpperBound 285、Foundation 281、Reduction 178、Derivatives 116、Appendix 56 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3219 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data` | inductive | 2723 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2351 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.towerExp` | def | 2076 | New.Reduction.Data.AdmissibleData |
| `New.Data.E` | def | 1966 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1495 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instNumberFieldE` | thm | 1441 | New.Reduction.Data.AdmissibleData |
| `New.Filling` | inductive | 1342 | New.Spanning.Unfolding.Setup |
| `New.Data.instIsCMFieldE` | thm | 1014 | New.Reduction.Data.AdmissibleData |
| `New.Data.m` | def | 819 | New.Reduction.Data.AdmissibleData |
| `New.Data.Φ` | def | 782 | New.Reduction.Data.AdmissibleData |
| `New.Data.t` | def | 778 | New.Reduction.Data.AdmissibleData |
| `New.Filling.G` | def | 693 | New.Spanning.Unfolding.Setup |
| `New.Data.RowIndex` | def | 681 | New.Foundation.Objects.LabelsAndIndexTypes |
| `New.Data.instFintypeRowIndex` | def | 660 | New.Foundation.Objects.LabelsAndIndexTypes |
| `New.Parameters.E` | def | 628 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 612 | New.Foundation.Objects.LabelsAndIndexTypes |
| `New.Parameters.instWeilDataE` | def | 591 | New.Foundation.Fields.WeilData |
| `New.Parameters.d` | def | 543 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.n` | def | 523 | New.Reduction.Data.AdmissibleData |
| `New.DescentPair.toLevelPlaces` | def | 494 | New.Foundation.Objects.AuxiliaryPair |
| `New.Filling.Classes` | def | 474 | New.Spanning.Unfolding.Setup |
| `New.Floors.PlaceData` | inductive | 463 | New.Spanning.Frames.Levels |
| `New.Filling.ratMiddle` | def | 444 | New.Spanning.Unfolding.Setup |
| `New.DescentPair` | inductive | 439 | New.Foundation.Objects.AuxiliaryPair |
| `New.Data.InitIndex` | def | 393 | New.Foundation.Objects.LabelsAndIndexTypes |
| `New.Parameters.q₀` | def | 376 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.Twist.toTameChar` | def | 371 | New.Reduction.Data.LevelAndTwists |
| `New.Data.MFoldTwist` | inductive | 367 | New.Reduction.Data.LevelAndTwists |
| `New.Filling.GFin` | def | 361 | New.Spanning.Unfolding.Setup |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 131 | 22 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_isTestForm_le_norm_inner_trivialLift` | 120 | 91 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_besselSystem` | 115 | 60 | New.Spanning.Bessel.FillingData |
| `New.Data.gridRestrictionPoint_spec` | 112 | 34 | New.Determinant.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.leftSideSeriesScale_spec` | 108 | 58 | New.OneLift.ComparisonOperator.FirstFactors |
| `New.Data.isTestForm_trivialLiftClassSum_pointForm` | 106 | 122 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 105 | 57 | New.Congruences.FitTwistsExist |
| `New.Data.heightLe_norm_trivialLift_sq` | 104 | 17 | New.OneLift.HeckeValues.AlgebraicPartSize |
| `New.Data.heightLe_liftDeterminant_ratio` | 101 | 13 | New.OneLift.LiftVolumeHeight |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.norm_lastPathPeriod_le` | 100 | 35 | New.Determinant.AuxiliaryForms.SpanningForms |
| `New.Data.filling` | 100 | 29 | New.Spanning.Bessel.FillingData |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 99 | 30 | New.UpperBound.Divisibility.ChainDatumExpansion |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 98 | 22 | New.OneLift.ComparisonOperator.GluingMaps |
| `New.Data.localSourceModule_spec` | 96 | 24 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.weylNormSq_restrictedChain_le` | 95 | 33 | New.UpperBound.Size.ArchimedeanSize |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 92 | 65 | New.OneLift.ComparisonOperator.ProductsSpan |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 91 | 94 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.instIsAdmissibleEFilling` | 91 | 37 | New.Spanning.Unfolding.FillingAdmissible |
| `New.Selmer.ribet_columns` | 91 | 53 | New.Congruences.FirstOrder.RibetElement |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4888（Lib の閉包 16410 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 993 |
| `Lib.General` | 924 |
| `Lib.Adelic` | 860 |
| `Lib.DiscreteSeries` | 491 |
| `Lib.ClassField` | 439 |
| `Lib.PadicHodge` | 429 |
| `Lib.GLn` | 172 |
| `Lib.CM` | 167 |
| `Lib.SiegelWeil` | 159 |
| `Lib.GaloisRep` | 158 |
| `Lib.LocalGL` | 43 |
| `Lib.Shimura` | 26 |
| `Lib.Analytic` | 16 |
| `Lib.Cohomology` | 5 |
| `Lib.Cyclotomic` | 3 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


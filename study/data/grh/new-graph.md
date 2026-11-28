# New の依存グラフの構造：`study/data/grh/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：25678。うち New（と Main・Statements）：9953
- New → New の辺：103519。New → Lib の辺：132059
- 輪（2 つ以上のノードの強連結成分）：33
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

順向きの辺 21302、逆向きの辺 19969（48.4%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| Determinant | 1027 | 81 |
| OneLift | 751 | 79 |
| Reduction | 553 | 75 |
| Spanning | 2970 | 28 |
| UpperBound | 1983 | 28 |
| Congruences | 1644 | 28 |
| Derivatives | 727 | 28 |
| Appendix | 296 | 3 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | Determinant | OneLift | Reduction | Spanning | UpperBound | Congruences | Derivatives | Appendix | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Determinant** |  | 62 | 5271 | 15 | 3100 | 1 | 343 | 3 |  |
| **OneLift** | 186 |  | 5583 | 4 | 3739 | 4 | 560 |  |  |
| **Reduction** | 9 |  |  | 24 | 502 |  | 22 |  | 2 |
| **Spanning** | 11 |  | 1886 |  | 1071 |  | 91 | 32 |  |
| **UpperBound** | 1 | 4 | 9384 | 5 |  |  | 594 |  |  |
| **Congruences** | 77 | 96 | 3853 | 16 | 1062 |  | 279 |  |  |
| **Derivatives** |  |  | 3366 |  | 13 |  |  |  |  |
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
| 0 | 377 |
| 1 | 359 |
| 2 | 290 |
| 3 | 275 |
| 4 | 324 |
| 5 | 272 |
| 6 | 218 |
| 7 | 208 |
| 8 | 196 |
| 9 | 174 |
| 10 | 108 |
| 11 | 94 |
| 12 | 84 |
| 13 | 99 |
| 14 | 102 |
| 15 | 89 |
| 16 | 100 |
| 17 | 93 |
| 18 | 85 |
| 19 | 99 |
| 20 | 113 |
| 21 | 108 |
| 22 | 131 |
| 23 | 150 |
| 24 | 104 |
| 25 | 93 |
| 26 | 108 |
| 27 | 155 |
| 28 | 177 |
| 29 | 146 |
| 30 | 126 |
| 31 | 130 |
| 32 | 93 |
| 33 | 88 |
| 34 | 87 |
| 35 | 83 |
| 36 | 60 |
| 37 | 61 |
| 38 | 82 |
| 39 | 96 |
| 40 | 109 |
| 41 | 106 |
| 42 | 96 |
| 43 | 71 |
| 44 | 51 |
| 45 | 44 |
| 46 | 37 |
| 47 | 45 |
| 48 | 51 |
| 49 | 37 |
| 50 | 30 |
| 51 | 46 |
| 52 | 47 |
| 53 | 45 |
| 54 | 43 |
| 55 | 36 |
| 56 | 27 |
| 57 | 26 |
| 58 | 25 |
| 59 | 21 |
| 60 | 20 |
| 61 | 17 |
| 62 | 25 |
| 63 | 24 |
| 64 | 21 |
| 65 | 22 |
| 66 | 18 |
| 67 | 16 |
| 68 | 19 |
| 69 | 12 |
| 70 | 14 |
| 71 | 12 |
| 72 | 33 |
| 73 | 49 |
| 74 | 75 |
| 75 | 95 |
| 76 | 98 |
| 77 | 95 |
| 78 | 89 |
| 79 | 116 |
| 80 | 122 |
| 81 | 128 |
| 82 | 140 |
| 83 | 142 |
| 84 | 160 |
| 85 | 160 |
| 86 | 124 |
| 87 | 89 |
| 88 | 101 |
| 89 | 81 |
| 90 | 52 |
| 91 | 47 |
| 92 | 69 |
| 93 | 82 |
| 94 | 105 |
| 95 | 97 |
| 96 | 93 |
| 97 | 78 |
| 98 | 61 |
| 99 | 41 |
| 100 | 37 |
| 101 | 32 |
| 102 | 35 |
| 103 | 22 |
| 104 | 17 |
| 105 | 16 |
| 106 | 15 |
| 107 | 15 |
| 108 | 20 |
| 109 | 14 |
| 110 | 15 |
| 111 | 7 |
| 112 | 8 |
| 113 | 8 |
| 114 | 3 |
| 115 | 2 |
| 116 | 3 |
| 117 | 3 |
| 118 | 1 |
| 119 | 1 |
| 120 | 1 |
| 121 | 1 |
| 122 | 1 |
| 123 | 1 |
| 124 | 1 |
| 125 | 1 |
| 126 | 1 |

高さの上位（New）：

- 126：`New.grh`（New.Reduction.OneSidedBound）
- 125：`New.eventually_primeRemainder_le_rpow`（New.Reduction.OneSidedBound）
- 124：`New.eventually_primeRemainder_natCast_le`（New.Reduction.OneSidedBound）
- 123：`New.Data.primeRemainder_le`（New.Reduction.OneSidedBound）
- 122：`New.star_inequality`（New.Reduction.MainInequality）
- 121：`New.Data.integral_forms_long`（New.Determinant.Twist.LongForms）
- 120：`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`（New.Determinant.Twist.LongForms）
- 119：`New.Data.heightLe_liftDeterminant_ratio`（New.OneLift.LiftVolumeHeight）
- 118：`New.Data.isComparisonOperator_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 117：`New.Data.inner_goodLift_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 117：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 117：`New.Data.enough_forms`（New.Reduction.ShortAndEnough）
- 116：`New.Data.heckeValueProd_div_eq`（New.OneLift.LiftVolumeHeight）
- 116：`New.Data.exists_le_finrank_iSup_range_normalizedPoincare`（New.Reduction.ShortAndEnough）
- 116：`New.Data.adjoint_glue_goodLift`（New.OneLift.LiftVolumeHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [9953]  (Reduction.OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [9931]  (Reduction.OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [9915]  (Reduction.OneSidedBound)
      New.Data.primeRemainder_le  [9641]  (Reduction.OneSidedBound)
        New.star_inequality  [9571]  (Reduction.MainInequality)
          New.Data.integral_forms_long  [3887]  (Determinant.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [2761]  (Determinant.Twist.LongForms)
              New.exists_isRegularFamily  [1693]  (Congruences.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1668]  (Congruences.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1023]  (Congruences.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1022]  (Congruences.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1013]  (Congruences.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForms  [1005]  (Congruences.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms  [949]  (Congruences.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [698]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [697]  (Congruences.FirstOrder.RibetElement)
                                New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [508]  (Congruences.FirstOrder.TraceRelations)
                                  New.Selmer.summand_defect_le_at_place  [501]  (Congruences.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_isSummandClass  [499]  (Congruences.LocalLoss.CrystallineDefect)
                                      New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [158]  (Congruences.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [61]  (Congruences.Lifting.CutExponentBounds)
                                          New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [28]  (Congruences.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.exists_mem_pointsOver_ruleBound_le_of_isLongGap  [25]  (Congruences.Lifting.CutExponentBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [22]  (Congruences.Lifting.CutExponentBounds)
                                                New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [19]  (Congruences.Lifting.LongGap)
                                        New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [51]  (Congruences.LocalLoss.CrystallineCocycles)
                                          New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [48]  (Congruences.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [45]  (Congruences.Lifting.CupOrthogonalityBounds)
                                              New.Lift.KummerChart.PairingSide.exists_relLength_le_and_isScaledCupCoboundary  [40]  (Congruences.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [29]  (Congruences.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [28]  (Congruences.Lifting.FewLowJumps)
                                                    New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (Congruences.Lifting.FewLowJumps)
                                      New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [41]  (Congruences.LocalLoss.CrystallineDefect)
                                        New.Lift.hasCupExponent_of_isTameType  [39]  (Congruences.Lifting.CupOrthogonalityBounds)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [34]  (Congruences.Lifting.SafeMoves)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [22]  (Congruences.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (Congruences.Lifting.SidePoints)
                                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (Congruences.Lifting.SidePoints)
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [113]  (Congruences.FirstOrder.RibetLemma)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [25]  (Congruences.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (Congruences.FirstOrder.RibetMethod)
                                  New.Selmer.nonempty_characterRows  [24]  (Congruences.FirstOrder.RibetMatrices)
                                New.Selmer.exists_length_le_loss_add_crystallineSelmerLength  [15]  (Congruences.FirstOrder.RibetElement)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [120]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [108]  (Congruences.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [25]  (Congruences.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [19]  (Congruences.FirstOrder.TrianglePrimes)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms  [112]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms  [101]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family  [91]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [73]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                          New.Selmer.exists_baseLevel  [28]  (Congruences.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [461]  (Congruences.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [459]  (Congruences.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [314]  (Congruences.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [242]  (Congruences.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_card_le_and_length_le  [120]  (Congruences.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [104]  (Congruences.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [80]  (Congruences.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [76]  (Congruences.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (Congruences.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.exists_linearMap_apply_eq_dualSelmer_conj  [22]  (Congruences.Selmer.Mirror)
                                      New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (Congruences.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [91]  (Congruences.Selmer.Line)
                            New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [27]  (Congruences.Selmer.StickelbergerLine)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [24]  (Congruences.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [19]  (Congruences.Selmer.Line)
                            New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [16]  (Congruences.Selmer.Untied)
                              New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [15]  (Congruences.Selmer.Untied)
                        New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [30]  (Congruences.Selmer.GeneralTheorem)
                          New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add  [28]  (Congruences.Selmer.RootsOfUnity)
                            New.Selmer.exists_ellVal_eval_piecewise_le_add  [21]  (Congruences.Selmer.RootsOfUnity)
                              New.Selmer.exists_ellVal_eval_update_le_add  [20]  (Congruences.Selmer.RootsOfUnity)
                      New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [52]  (Congruences.Selmer.LValueSystems)
                        New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [49]  (Congruences.Selmer.LValueSystems)
                          New.Data.CriticalPair.exists_isTwistMeasure  [28]  (Congruences.Selmer.ClassSums)
                            New.Data.CriticalPair.exists_isTwistMeasure_of_z_eq_one  [16]  (Congruences.Selmer.ClassSums)
                      New.Selmer.exists_selmerData_isTorsionLevel  [24]  (Congruences.Selmer.TwistingTheorem)
                        New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [23]  (Congruences.Selmer.MainSummands)
                  New.Selmer.exists_isMainSummand_of_isRepOfType  [26]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [21]  (Congruences.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [829]  (OneLift.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [287]  (OneLift.HeckeValues.TwistedValueHeights)
                  New.Data.heightLe_inv_ratio  [281]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.exists_isTestForm_le_norm_inner_trivialLift  [254]  (OneLift.HeckeValues.TwistedValueHeights)
                      New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff  [210]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [171]  (Derivatives.Sharpness.Cases)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (Derivatives.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [42]  (Derivatives.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [37]  (Derivatives.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [25]  (Derivatives.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (Derivatives.Sharpness.Couplings)
                          New.CMLattice.leastValLE_of_unit_coefficients  [21]  (Derivatives.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_limit  [19]  (Derivatives.Sharpness.OneCurve)
                        New.Data.exists_isTightFrame  [16]  (Derivatives.Vacuum.ShortVectors)
                      New.Data.exists_isTestForm_inner_kernelForm_eq  [30]  (OneLift.HeckeValues.TwistedValueHeights)
                New.Data.isComparisonOperator_comparisonOp  [233]  (OneLift.LiftVolumeHeight)
                  New.Rows.periodLift_injective  [86]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [83]  (OneLift.ComparisonOperator.ProductsSpan)
                      New.Data.exists_choiceFn_approx  [36]  (OneLift.ComparisonOperator.ProductsSpan)
                  New.Rows.twistFactor_mul_inner_adjoint_glue  [21]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.normSqAt_comparisonOp_le  [16]  (OneLift.LiftVolumeHeight)
                  New.Data.isOrthogonalToFalseLifts_comparisonOp  [15]  (OneLift.LiftVolumeHeight)
                New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [112]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                  New.Rows.stdClassSum_gramForm_eq_zero  [111]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                    New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [110]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                      New.Rows.descentsVanish_hyperbolicSum  [107]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                        New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [90]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [33]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [29]  (OneLift.FalseLifts.BottomOfTower)
                        New.SiegelWeil.descentsVanish_add_planes  [15]  (OneLift.FalseLifts.HyperbolicPlaneStep)
                New.Data.exists_isIntegralAndSmall_leftSideSeries  [28]  (OneLift.ComparisonOperator.FirstFactors)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [15]  (OneLift.LiftVolumeHeight)
              New.Rows.exists_mul_stdClassSum_eq_integral_modKernel  [19]  (Determinant.Exchange.ExplicitMatching)
                New.Rows.exists_stdClassSum_eq_mul_integral_modKernel  [18]  (Determinant.Exchange.ExplicitMatching)
                  New.Rows.exists_stdClassSum_eq_of_exchange  [17]  (Determinant.Exchange.ExplicitMatching)
              New.LValueData.inner_trivialLift_self_eq_L  [16]  (OneLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [452]  (Determinant.Twist.LongForms)
              New.Data.exists_span_short_lifts_eq_top  [451]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.exists_lowerChain_integral_and_weylNormSq_le  [428]  (Determinant.AuxiliaryForms.SpanningForms)
                  New.Data.exists_dualPairing_eq_mul_lastPathPeriod  [297]  (Determinant.AuxiliaryForms.SpanningForms)
                    New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod  [295]  (Determinant.AuxiliaryForms.SpanningForms)
                      New.Data.exists_transfersPeriods_first_last  [144]  (Determinant.AuxiliaryForms.DiagonalTurns)
                        New.Data.exists_transfersPeriods_of_turn  [120]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.exists_transfersPeriods_diagonal  [30]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.Corner.IsTurn.exists_isPathDatum  [29]  (Determinant.AuxiliaryForms.Turns)
                      New.Data.exists_isPathDatum_first  [119]  (Determinant.AuxiliaryForms.FirstPath)
                        New.Data.exists_isFlatRestriction_range_eq_top  [71]  (Determinant.AuxiliaryForms.FirstPath)
                          New.Data.exists_forall_diagonalPeriodForm_ne_zero  [63]  (Determinant.AuxiliaryForms.FirstPath)
                            New.Data.exists_eq_zero_of_orthogonal_gridLevelForms  [62]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero  [40]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                New.Exchange.eq_zero_of_petersson_translate_eq_zero  [39]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                  New.Exchange.norm_le_half_of_le_firstMinimum  [30]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                    New.Exchange.norm_realConv_translatedCoeff_le  [24]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                      New.Exchange.norm_poincare_period_sub_le  [19]  (Determinant.AuxiliaryForms.DeepLevelPoincarePeriod)
                        New.Data.exists_isPathDatum_integral_eq  [38]  (Determinant.AuxiliaryForms.FirstPath)
                          New.Data.exists_isPathDatum_diagonalPeriodForm_eq  [36]  (Determinant.AuxiliaryForms.GridFirstColumns)
            New.Exchange.exchange_identity  [214]  (Determinant.Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [213]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [62]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_rowColExchangeIdentity_of_even_rank  [52]  (Determinant.Exchange.TheoremForPartners)
                    New.Exchange.exists_rowColExchangeIdentity_sum  [37]  (Determinant.Exchange.RealVectors)
                New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity  [50]  (Determinant.Exchange.LargeTriple)
                  New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity  [40]  (Determinant.Exchange.LargeTriple)
                New.Exchange.exists_equalRankThetaRatio_eq_const  [40]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_thetaLarge_cone_eq_mul  [21]  (Determinant.Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [16]  (Determinant.Exchange.ConeImage)
                New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul  [17]  (Determinant.Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [72]  (Determinant.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [66]  (Determinant.Twist.LongForms)
                New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq  [65]  (Determinant.Chain.NormOfChain)
                  New.Data.exists_div_chainDeterminant_one_eq  [61]  (Determinant.Chain.NormOfChain)
                    New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [59]  (Determinant.Chain.NormOfChain)
                      New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [24]  (Determinant.Chain.NormOfChain)
                        New.Data.exists_inner_chain_eq  [21]  (Determinant.Chain.NormOfChain)
            New.Data.exists_isTriangle  [60]  (Determinant.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [25]  (Determinant.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [39]  (Determinant.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [36]  (Determinant.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [22]  (Determinant.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [18]  (Reduction.Lattices.TwistedLattice)
            New.Data.exists_hasSum_inner_triangleFirstLift  [15]  (Determinant.Chain.TriangleLifts)
          New.Data.exists_err_gaugeLe_compositeLift  [924]  (UpperBound.Divisibility.LocalDivisibility)
            New.Data.exists_colengthDvd_gaugeLe_compositeLift  [917]  (UpperBound.Divisibility.LocalDivisibility)
              New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [554]  (UpperBound.Divisibility.LocalDivisibility)
                New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [550]  (UpperBound.Divisibility.MarkOperator)
                  New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [515]  (UpperBound.Divisibility.HeckeEdges)
                    New.FrobeniusCycle.elementary_divisors  [445]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                      New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction  [404]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                        New.FrobeniusCycle.exists_isEdgeCondition  [304]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.exists_average_mem_defectConditions_and_dvd_sub  [132]  (UpperBound.ElementaryDivisors.AveragingMap)
                            New.Average.exists_isAverage  [50]  (UpperBound.ElementaryDivisors.InvariantAverage)
                            New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [24]  (UpperBound.ElementaryDivisors.AveragingMap)
                              New.FrobeniusCycle.abs_weight_div_sub_defect_le  [23]  (UpperBound.ElementaryDivisors.AveragingMap)
                                New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [16]  (UpperBound.ElementaryDivisors.FrobeniusFactors)
                          New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (UpperBound.ElementaryDivisors.RootLemma)
                            New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (UpperBound.ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (UpperBound.ElementaryDivisors.RootLemma)
                          New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [56]  (UpperBound.ElementaryDivisors.DefectCount)
                            New.FrobeniusCycle.exists_finrank_defectConditions_le_volume  [26]  (UpperBound.ElementaryDivisors.DefectCount)
                              New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [23]  (UpperBound.ElementaryDivisors.DefectCount)
                            New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [17]  (UpperBound.ElementaryDivisors.DefectCount)
                        New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [40]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.sum_finrank_deepForms_le  [33]  (UpperBound.ElementaryDivisors.Depth)
                            New.FrobeniusCycle.exists_le_weight_of_mem_deepForms  [28]  (UpperBound.ElementaryDivisors.Depth)
                        New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
              New.Data.gaugeLe_compositeLift_at_N  [76]  (UpperBound.Divisibility.ValuationAtLevel)
                New.Data.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain  [51]  (UpperBound.Divisibility.ValuationAtLevel)
                  New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [25]  (UpperBound.Objects.LiftLawsModuloN)
              New.Parameters.norm_jet_minorProd_le_of_charges  [60]  (Derivatives.Divisibility.Count)
                New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [50]  (Derivatives.Divisibility.Count)
                  New.exists_newDirection_dvd  [29]  (Derivatives.Divisibility.NullFrames)
              New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [50]  (UpperBound.Divisibility.LocalDivisibility)
                New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [47]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [37]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                    New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator  [36]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
              New.Data.le_divisibilityBound  [19]  (UpperBound.Divisibility.JetExponent)
              New.Data.exists_colengthDvd_upIntegralForms_pow  [19]  (UpperBound.Divisibility.ColengthAtLevel)
                New.Data.colengthDvd_comap_upOperator_pow  [15]  (UpperBound.Divisibility.ColengthAtLevel)
          New.Data.seesaw_identity  [418]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.exists_isAdmissibleCombination_seesawDatum  [194]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.exists_isAdmissibleCombination_gluedVacuum  [185]  (UpperBound.Seesaw.GoodDatum)
                New.Data.exists_isAdmissibleCombination_evaluatedDatum  [181]  (UpperBound.Seesaw.GoodDatum)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [164]  (UpperBound.Seesaw.GoodDatum)
                    New.Seesaw.isAdmissibleEval_finEval  [129]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.exists_zeroTermFin_splitting_vacElem_eq_sum  [21]  (UpperBound.Seesaw.AdmissibleEvaluation)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [127]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.exists_integral_mul_lowerChainUpTo_eq_cutSum  [96]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [64]  (UpperBound.Seesaw.UnfoldingStages)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [17]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.enough_forms  [403]  (Reduction.ShortAndEnough)
            New.Data.exists_le_finrank_iSup_range_normalizedPoincare  [401]  (Reduction.ShortAndEnough)
              New.Data.isSpread_goodPoincare  [392]  (Spanning.SecondMoment.SpanningTheorem)
                New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [385]  (Spanning.SecondMoment.SpanningTheorem)
                  New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [382]  (Spanning.SecondMoment.SpanningTheorem)
                    New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [381]  (Spanning.Unfolding.Moments)
                      New.Filling.sum_secondMoment_le  [378]  (Spanning.Unfolding.MomentBounds)
                        New.Filling.secondMoment_fixer_isOpenElement_le  [344]  (Spanning.Unfolding.MomentBounds)
                          New.Filling.linkSecondMoment_isOpenElement_le  [341]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [303]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.sieve  [95]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieve)
                                    New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieve)
                                      New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.boundsDecay_prod  [21]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.sum_frequencies_le  [20]  (Spanning.MainTerm.GlobalSieve)
                              New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem  [68]  (Spanning.MainTerm.FiniteSieveSystem)
                                New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le  [36]  (Spanning.MainTerm.FiniteSieveSystem)
                                  New.Filling.IsFillingData.exists_intermediateGroup_places  [31]  (Spanning.Frames.FixedLines)
                              New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [59]  (Spanning.MainTerm.EnergyEstimate)
                                New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [54]  (Spanning.MainTerm.SiegelTopBound)
                                  New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [28]  (Spanning.MainTerm.SiegelTopBound)
                                    New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [22]  (Spanning.MainTerm.SiegelTopBound)
                                      New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [20]  (Spanning.MainTerm.GlobalToLocal)
                                  New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (Spanning.MainTerm.SiegelTopBound)
          New.Filling.enorm_amplitudeSum_mul_le  [339]  (Spanning.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [338]  (Spanning.RemainingTerms.Size)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [335]  (Spanning.RemainingTerms.Size)
                New.Filling.enorm_amplitudeSum_le_orbitBound_top  [189]  (Spanning.RemainingTerms.Size)
                  New.Filling.enorm_integral_besselKernel_le  [171]  (Spanning.RemainingTerms.Size)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [168]  (Spanning.Bessel.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [166]  (Spanning.Bessel.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [160]  (Spanning.Bessel.OpenCellPairing)
                          New.BesselSystem.exists_isOpenCellBound  [148]  (Spanning.Bessel.OpenCellBound)
                            New.BesselSystem.exists_isKernelBound_gramSection  [105]  (Spanning.Bessel.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [80]  (Spanning.Bessel.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [74]  (Spanning.Bessel.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [65]  (Spanning.Bessel.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [37]  (Spanning.Bessel.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [33]  (Spanning.Bessel.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [28]  (Spanning.Bessel.MeanValue)
                New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le  [138]  (Spanning.RemainingTerms.Size)
                  New.Filling.tsum_amplitudeMajorant_orbit_le  [118]  (Spanning.RemainingTerms.SchurOrbit)
                    New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le  [115]  (Spanning.RemainingTerms.SchurOrbit)
                      New.Filling.tsum_schurIntegral_le  [112]  (Spanning.RemainingTerms.SchurOrbit)
                        New.Filling.exists_tsum_schurWeight_le  [57]  (Spanning.RemainingTerms.SchurOrbit)
                          New.Filling.HasCellRank.exists_majorant_lintegral_le_kernelBound  [45]  (Spanning.RemainingTerms.SchurOrbit)
                            New.RealPlace.exists_majorant_volumeRatio_inv_pow  [43]  (Spanning.RemainingTerms.OneRealPlace)
          New.Data.exists_besselSystem  [222]  (Spanning.Bessel.FillingData)
            New.Floors.exists_hasLocalBounds_of_isCutBessel  [131]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [21]  (Spanning.Frames.RealPlaceGauge)
                New.Floors.RealPlaceSizes.exists_isCommonBound  [16]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [16]  (Spanning.Frames.RealShells)
            New.exists_isCutPair_besselAverage  [19]  (Spanning.Bessel.CutTailBound)
            New.DiscreteSeries.IsSteep.exists_stationary_point  [18]  (Spanning.Bessel.LargeFunction)
          New.Filling.sum_termSize_mul_le  [178]  (Spanning.RemainingTerms.Sum)
            New.Filling.sum_pairDiscriminant_inv_le  [166]  (Spanning.RemainingTerms.Count)
              New.Filling.sum_pairDiscriminant_inv_le_tsum  [96]  (Spanning.RemainingTerms.Count)
                New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le  [84]  (Spanning.RemainingTerms.FramesOverLattice)
                  New.Filling.IsFrameSet.encard_le  [80]  (Spanning.RemainingTerms.FramesOverLattice)
                    _private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq  [70]  (Spanning.RemainingTerms.FramesOverLattice)
                      New.Filling.IsFrameSet.encard_le_of_le_termLattice  [63]  (Spanning.RemainingTerms.FramesOverLattice)
                        New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [48]  (Spanning.RemainingTerms.FramesOverLattice)
                          New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq  [29]  (Spanning.RemainingTerms.FramesOverLattice)
                            New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq  [17]  (Spanning.RemainingTerms.FramesOverLattice)
              New.Filling.sum_discriminant_inv_le  [62]  (Spanning.RemainingTerms.LatticesOfCorank)
                New.Filling.sum_tsum_discWeightIfRowVanishes_le  [41]  (Spanning.RemainingTerms.LatticesOfCorank)
                  New.Filling.tsum_index_saturatedLattice_le  [17]  (Spanning.RemainingTerms.LatticesOfCorank)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [16]  (Spanning.RemainingTerms.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [15]  (Spanning.RemainingTerms.Discriminants)
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [177]  (Appendix.DiscreteSeries.PositionGroup)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [173]  (Appendix.DiscreteSeries.PositionGroup)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [154]  (Appendix.DiscreteSeries.Periods)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [142]  (Appendix.DiscreteSeries.Periods)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [139]  (Appendix.DiscreteSeries.Periods)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [137]  (Appendix.DiscreteSeries.Periods)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [96]  (Appendix.DiscreteSeries.Periods)
                        New.DiscreteSeries.exists_norm_dsCoeff_div_cexp_sub_le  [89]  (Appendix.DiscreteSeries.GaussianShape)
                          New.DiscreteSeries.exists_weightMinors_neg_paramAddRho_eq_cexp  [64]  (Appendix.DiscreteSeries.GaussianShape)
                            New.DiscreteSeries.exists_weightMinors_conj_reducedExp_eq_cexp  [60]  (Appendix.DiscreteSeries.GaussianShape)
                              New.DiscreteSeries.exists_principalMinor_conj_reducedExp_eq_cexp  [58]  (Appendix.DiscreteSeries.OneMinor)
                                New.DiscreteSeries.exists_det_one_add_proj_mul_eq_exp  [38]  (Appendix.DiscreteSeries.MinorSecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (Appendix.DiscreteSeries.MinorSecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le  [32]  (Appendix.DiscreteSeries.Localization)
          New.Parameters.exists_hasNormalForm  [77]  (Derivatives.FormalGroup.ThetaProducts)
            New.CMLattice.exists_exponent_tsum  [54]  (Derivatives.FormalGroup.Exponent)
              New.CMLattice.exists_functional_equation_exponentSeries  [17]  (Derivatives.FormalGroup.Exponent)
                New.CMLattice.exists_smul_rescale_negLogThetaPart_sub_rescale_eq  [15]  (Derivatives.FormalGroup.Exponent)
          New.Data.exists_poincareAt_eq_poincareMap_comp  [68]  (Spanning.Unfolding.SeriesPeriod)
            New.Filling.Fits.exists_integral_poincareSeries_eq_period  [67]  (Spanning.Unfolding.SeriesPeriod)
              New.Filling.Fits.exists_dotProduct_besselFn_eq_integral  [28]  (Spanning.Unfolding.SeriesPeriod)
                New.Filling.Fits.exists_besselFn_eq_integral  [26]  (Spanning.Unfolding.BesselFormula)
          New.Filling.nonempty_linkSplitting  [66]  (Spanning.RemainingTerms.Cut)
            New.Filling.minorNorm_sq_le_linkDiscSq_mul  [32]  (Spanning.RemainingTerms.Cut)
          New.DiscreteSeries.IsSteep.exists_isStationary  [55]  (Appendix.DiscreteSeries.StationaryPosition)
          New.Data.instIsAdmissibleEFilling  [52]  (Spanning.Unfolding.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [22]  (Spanning.Unfolding.FillingAdmissible)
          New.Filling.sqrt_secondMoment_compl_besselS_le  [48]  (Spanning.Unfolding.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (Spanning.Unfolding.SquareExpansion)
          New.Floors.Gauge.lintegral_le_of_shells  [42]  (Spanning.Frames.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [39]  (Spanning.Frames.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [33]  (Spanning.Frames.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [32]  (Spanning.Frames.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [26]  (Spanning.Frames.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [24]  (Spanning.Frames.OneFrame)
          New.Data.span_short_integralRamified_eq_top  [40]  (Reduction.ShortAndEnough)
            New.Data.weylNormSq_compositeLift_le  [31]  (UpperBound.Size.ArchimedeanSize)
              New.Data.weylNormSq_restrictedChain_le  [30]  (UpperBound.Size.ArchimedeanSize)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [39]  (Spanning.SecondMoment.SpanningTheorem)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [25]  (Spanning.Unfolding.Moments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [21]  (Spanning.Unfolding.Moments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [19]  (Spanning.Unfolding.Moments)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [34]  (Spanning.Unfolding.CutoffIntegral)
            New.Filling.exists_box_existsUnique_rowCoords_mem  [26]  (Spanning.Unfolding.CutoffIntegral)
          New.Filling.pairDiscriminant_sq_le  [30]  (Spanning.RemainingTerms.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (Spanning.RemainingTerms.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (Spanning.RemainingTerms.Gain)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [28]  (Derivatives.Vacuum.StandardDataProducts)
          New.Filling.exists_lifts_linkDiscSq_le  [23]  (Spanning.RemainingTerms.LinkLattice)
          New.Parameters.exists_isTightFrame_coprime  [21]  (Derivatives.Vacuum.ShortVectors)
          New.Filling.exists_isFillingData  [19]  (Spanning.MainTerm.FillingLevel)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [19]  (UpperBound.Kernels.JetConjugatesAndBounds)
            New.Parameters.norm_jet_translate_le  [16]  (UpperBound.Kernels.JetConjugatesAndBounds)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (Derivatives.Vacuum.Divisibility)
          New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq  [18]  (UpperBound.Divisibility.ChainDatumExpansion)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [18]  (Spanning.Frames.FiniteShells)
          New.Filling.card_reducedImage_besselU  [17]  (Spanning.Unfolding.ReducedGroups)
          New.Data.indexLe_normalizedPoincare  [16]  (Reduction.ShortAndEnough)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (Spanning.Frames.Depth)
      New.eventually_exists_data_scales  [76]  (Reduction.OneSidedBound)
        New.eventually_exists_data  [75]  (Reduction.Data.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [27]  (Reduction.Data.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [17]  (Reduction.Data.Existence)
            New.Parameters.IsAdmissibleData.exists_hasFields  [16]  (Reduction.Data.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 9571（自身を含む）のうち、宣言 10 以上の枝 37 本に属するもの 7386、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2184。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 3887 | Congruences 1644、Determinant 1020、OneLift 750、Derivatives 230、UpperBound 162 |
| `New.Data.exists_err_gaugeLe_compositeLift` | 924 | UpperBound 828、Derivatives 84、Reduction 12 |
| `New.Data.seesaw_identity` | 418 | UpperBound 417、Derivatives 1 |
| `New.Data.enough_forms` | 403 | Spanning 398、Reduction 5 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 339 | Spanning 339 |
| `New.Data.exists_besselSystem` | 222 | Spanning 220、Appendix 2 |
| `New.Filling.sum_termSize_mul_le` | 178 | Spanning 178 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 177 | Appendix 177 |
| `New.Parameters.exists_hasNormalForm` | 77 | Derivatives 77 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` | 68 | Spanning 68 |
| `New.Filling.nonempty_linkSplitting` | 66 | Spanning 66 |
| `New.DiscreteSeries.IsSteep.exists_isStationary` | 55 | Appendix 55 |
| `New.Data.instIsAdmissibleEFilling` | 52 | Spanning 48、Reduction 4 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 42 | Spanning 42 |
| `New.Data.span_short_integralRamified_eq_top` | 40 | UpperBound 33、Reduction 7 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 39 | Spanning 37、UpperBound 1、Reduction 1 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 34 | Spanning 34 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | Spanning 30 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 28 | Derivatives 28 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 23 | Spanning 23 |
| `New.Parameters.exists_isTightFrame_coprime` | 21 | Derivatives 21 |
| `New.Filling.exists_isFillingData` | 19 | Spanning 19 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 19 | UpperBound 19 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | Derivatives 18 |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` | 18 | UpperBound 18 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 18 | Spanning 18 |
| `New.Filling.card_reducedImage_besselU` | 17 | Spanning 17 |
| `New.Data.indexLe_normalizedPoincare` | 16 | Reduction 15、UpperBound 1 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | Spanning 15 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | Spanning 12 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 12 | Spanning 12 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 11 | Spanning 11 |
| `New.Parameters.exists_isJetConjugation` | 10 | Derivatives 8、UpperBound 2 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | Spanning 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | Spanning 9、Reduction 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | Spanning 10 |
| （共有） | 1831 | Spanning 1063、UpperBound 412、Reduction 176、Derivatives 129、Appendix 45、Determinant 5 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 2985 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data` | inductive | 2541 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2204 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.towerExp` | def | 1941 | New.Reduction.Data.AdmissibleData |
| `New.Data.E` | def | 1841 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1424 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instNumberFieldE` | thm | 1361 | New.Reduction.Data.AdmissibleData |
| `New.Filling` | inductive | 1285 | New.Spanning.Unfolding.Setup |
| `New.Data.instIsCMFieldE` | thm | 959 | New.Reduction.Data.AdmissibleData |
| `New.Data.m` | def | 774 | New.Reduction.Data.AdmissibleData |
| `New.Data.Φ` | def | 744 | New.Reduction.Data.AdmissibleData |
| `New.Data.t` | def | 732 | New.Reduction.Data.AdmissibleData |
| `New.Filling.G` | def | 673 | New.Spanning.Unfolding.Setup |
| `New.Data.RowIndex` | def | 636 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Data.instFintypeRowIndex` | def | 616 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.E` | def | 609 | New.Reduction.Data.FieldsAndPlaces |
| `New.Parameters.instWeilDataE` | def | 574 | New.Derivatives.Field.WeilData |
| `New.Data.instDecidableEqRowIndex` | def | 572 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.d` | def | 539 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.n` | def | 492 | New.Reduction.Data.AdmissibleData |
| `New.Filling.Classes` | def | 466 | New.Spanning.Unfolding.Setup |
| `New.DescentPair.toLevelPlaces` | def | 462 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Floors.PlaceData` | inductive | 443 | New.Spanning.Frames.Levels |
| `New.Filling.ratMiddle` | def | 434 | New.Spanning.Unfolding.Setup |
| `New.DescentPair` | inductive | 401 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Parameters.q₀` | def | 368 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.InitIndex` | def | 362 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Data.Twist.toTameChar` | def | 361 | New.Reduction.Data.LevelAndTwists |
| `New.Data.MFoldTwist` | inductive | 351 | New.Reduction.Data.LevelAndTwists |
| `New.Filling.GFin` | def | 349 | New.Spanning.Unfolding.Setup |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 129 | 22 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_isTestForm_le_norm_inner_trivialLift` | 117 | 91 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms` | 108 | 34 | New.Determinant.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.exists_besselSystem` | 107 | 59 | New.Spanning.Bessel.FillingData |
| `New.Data.isTestForm_trivialLiftClassSum_pointForm` | 105 | 121 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 104 | 57 | New.Congruences.FitTwistsExist |
| `New.Data.exists_isIntegralAndSmall_leftSideSeries` | 103 | 58 | New.OneLift.ComparisonOperator.FirstFactors |
| `New.Data.heightLe_norm_trivialLift_sq` | 102 | 17 | New.OneLift.HeckeValues.AlgebraicPartSize |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.heightLe_liftDeterminant_ratio` | 99 | 13 | New.OneLift.LiftVolumeHeight |
| `New.Data.norm_lastPathPeriod_le` | 99 | 35 | New.Determinant.AuxiliaryForms.SpanningForms |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 98 | 22 | New.OneLift.ComparisonOperator.GluingMaps |
| `New.Data.filling` | 98 | 29 | New.Spanning.Bessel.FillingData |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` | 96 | 30 | New.UpperBound.Divisibility.ChainDatumExpansion |
| `New.Data.weylNormSq_restrictedChain_le` | 95 | 33 | New.UpperBound.Size.ArchimedeanSize |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 92 | 94 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 92 | 65 | New.OneLift.ComparisonOperator.ProductsSpan |
| `New.Data.exists_colengthDvd_gaugeLe_compositeLift` | 90 | 24 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.span_short_integralRamified_eq_top` | 90 | 31 | New.Reduction.ShortAndEnough |
| `New.Selmer.ribet_columns` | 89 | 53 | New.Congruences.FirstOrder.RibetElement |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4751（Lib の閉包 15725 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 954 |
| `Lib.Adelic` | 833 |
| `Lib.General` | 822 |
| `Lib.DiscreteSeries` | 500 |
| `Lib.PadicHodge` | 442 |
| `Lib.ClassField` | 415 |
| `Lib.GLn` | 177 |
| `Lib.GaloisRep` | 170 |
| `Lib.SiegelWeil` | 167 |
| `Lib.CM` | 156 |
| `Lib.LocalGL` | 47 |
| `Lib.Shimura` | 39 |
| `Lib.Analytic` | 16 |
| `Lib.Cohomology` | 4 |
| `Lib.Cyclotomic` | 4 |
| `Lib.PadicComparison` | 2 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


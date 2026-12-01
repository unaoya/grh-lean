# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：27825。うち New（と Main・Statements）：11184
- New → New の辺：113261。New → Lib の辺：139239
- 輪（2 つ以上のノードの強連結成分）：48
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

順向きの辺 23874、逆向きの辺 25112（51.3%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| Determinant | 1243 | 56 |
| OneLift | 869 | 51 |
| Reduction | 517 | 40 |
| Congruences | 1839 | 33 |
| Foundation | 686 | 32 |
| UpperBound | 1808 | 30 |
| Spanning | 3221 | 28 |
| Derivatives | 682 | 28 |
| Appendix | 317 | 3 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | Determinant | OneLift | Reduction | Congruences | Foundation | UpperBound | Spanning | Derivatives | Appendix | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Determinant** |  | 39 | 5261 | 2 | 4824 | 605 |  | 11 | 2 |  |
| **OneLift** | 135 |  | 4852 |  | 5152 | 465 | 1 | 48 |  |  |
| **Reduction** | 11 |  |  |  | 241 | 204 | 26 | 2 |  | 2 |
| **Congruences** | 57 | 104 | 3692 |  | 1836 | 80 | 1 |  |  |  |
| **Foundation** |  |  | 3588 |  |  |  |  | 2 |  |  |
| **UpperBound** | 1 |  | 8249 |  | 4168 |  |  | 156 |  |  |
| **Spanning** | 11 |  | 1621 |  | 593 | 222 |  | 14 | 48 |  |
| **Derivatives** |  |  | 2380 |  | 234 | 12 |  |  |  |  |
| **Appendix** |  |  |  |  | 34 |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- Appendix、Congruences、Derivatives、Determinant、Foundation、OneLift、Reduction、Spanning、UpperBound

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 1 | Appendix、Congruences、Derivatives、Determinant、Foundation、OneLift、Reduction、Spanning、UpperBound |
| 0 | Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 446 |
| 1 | 418 |
| 2 | 357 |
| 3 | 339 |
| 4 | 352 |
| 5 | 314 |
| 6 | 253 |
| 7 | 218 |
| 8 | 215 |
| 9 | 182 |
| 10 | 133 |
| 11 | 115 |
| 12 | 100 |
| 13 | 106 |
| 14 | 113 |
| 15 | 100 |
| 16 | 101 |
| 17 | 85 |
| 18 | 75 |
| 19 | 96 |
| 20 | 109 |
| 21 | 106 |
| 22 | 98 |
| 23 | 119 |
| 24 | 125 |
| 25 | 129 |
| 26 | 106 |
| 27 | 108 |
| 28 | 161 |
| 29 | 165 |
| 30 | 143 |
| 31 | 170 |
| 32 | 152 |
| 33 | 131 |
| 34 | 104 |
| 35 | 66 |
| 36 | 80 |
| 37 | 78 |
| 38 | 101 |
| 39 | 107 |
| 40 | 133 |
| 41 | 121 |
| 42 | 161 |
| 43 | 178 |
| 44 | 151 |
| 45 | 149 |
| 46 | 143 |
| 47 | 144 |
| 48 | 155 |
| 49 | 170 |
| 50 | 172 |
| 51 | 178 |
| 52 | 169 |
| 53 | 178 |
| 54 | 151 |
| 55 | 151 |
| 56 | 138 |
| 57 | 96 |
| 58 | 86 |
| 59 | 90 |
| 60 | 78 |
| 61 | 83 |
| 62 | 78 |
| 63 | 93 |
| 64 | 69 |
| 65 | 71 |
| 66 | 65 |
| 67 | 67 |
| 68 | 51 |
| 69 | 50 |
| 70 | 47 |
| 71 | 51 |
| 72 | 52 |
| 73 | 72 |
| 74 | 82 |
| 75 | 88 |
| 76 | 75 |
| 77 | 72 |
| 78 | 54 |
| 79 | 53 |
| 80 | 56 |
| 81 | 53 |
| 82 | 44 |
| 83 | 42 |
| 84 | 35 |
| 85 | 23 |
| 86 | 13 |
| 87 | 8 |
| 88 | 9 |
| 89 | 11 |
| 90 | 9 |
| 91 | 10 |
| 92 | 10 |
| 93 | 13 |
| 94 | 9 |
| 95 | 5 |
| 96 | 4 |
| 97 | 7 |
| 98 | 7 |
| 99 | 6 |
| 100 | 5 |
| 101 | 9 |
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
- 111：`New.Data.heightLe_liftDeterminant_ratio`（New.OneLift.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.isComparisonOperator_comparisonOp`（New.OneLift.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.Determinant.Twist.LongForms）
- 109：`New.Data.heckeValueProd_div_eq`（New.OneLift.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.inner_goodLift_comparisonOp`（New.OneLift.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.span_short_lifts_eq_top`（New.Determinant.AuxiliaryForms.SpanningForms）
- 109：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.OneLift.ComparisonHeights.LiftVolumeHeight）
- 108：`New.Data.adjoint_glue_goodLift`（New.OneLift.ComparisonHeights.LiftVolumeHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [11184]  (Reduction.OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [11162]  (Reduction.OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [11146]  (Reduction.OneSidedBound)
      New.Data.primeRemainder_le  [10906]  (Reduction.OneSidedBound)
        New.star_inequality  [10835]  (Reduction.MainInequality)
          New.Data.integral_forms_long  [4407]  (Determinant.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [3095]  (Determinant.Twist.LongForms)
              New.exists_isRegularFamily  [1883]  (Congruences.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1867]  (Congruences.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1103]  (Congruences.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1102]  (Congruences.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1093]  (Congruences.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForm  [1085]  (Congruences.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm  [1028]  (Congruences.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [747]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [746]  (Congruences.FirstOrder.RibetElement)
                                New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [532]  (Congruences.FirstOrder.TraceRelations)
                                  New.Selmer.summand_defect_le_at_place  [524]  (Congruences.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_isSummandClass  [520]  (Congruences.LocalLoss.CrystallineDefect)
                                      New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [170]  (Congruences.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [65]  (Congruences.Lifting.CutExponentBounds)
                                          New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [31]  (Congruences.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap  [28]  (Congruences.Lifting.CutExponentBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [25]  (Congruences.Lifting.CutExponentBounds)
                                                New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [22]  (Congruences.Lifting.LongGap)
                                                  New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap  [16]  (Congruences.Lifting.LongGap)
                                          New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut  [15]  (Congruences.Lifting.CutExponentBounds)
                                        New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [58]  (Congruences.LocalLoss.CrystallineCocycles)
                                          New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [55]  (Congruences.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [52]  (Congruences.Lifting.CupOrthogonalityBounds)
                                              New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [43]  (Congruences.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [35]  (Congruences.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [34]  (Congruences.Lifting.FewLowJumps)
                                                    New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (Congruences.Lifting.FewLowJumps)
                                      New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [46]  (Congruences.LocalLoss.CrystallineDefect)
                                        New.Lift.hasCupExponent_of_isTameType  [44]  (Congruences.Lifting.CupOrthogonalityBounds)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [35]  (Congruences.Lifting.SafeMoves)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [22]  (Congruences.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (Congruences.Lifting.SidePoints)
                                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (Congruences.Lifting.SidePoints)
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [125]  (Congruences.FirstOrder.RibetLemma)
                                  New.Selmer.nonempty_characterRows  [27]  (Congruences.FirstOrder.RibetMatrices)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [26]  (Congruences.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (Congruences.FirstOrder.RibetMethod)
                                New.Selmer.mainLatticeSelmerBound_spec  [18]  (Congruences.FirstOrder.RibetElement)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [129]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [113]  (Congruences.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [28]  (Congruences.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [22]  (Congruences.FirstOrder.TrianglePrimes)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm  [126]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm  [114]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family_of_higman  [101]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [79]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                          New.Selmer.baseLevelOfLabels_spec  [25]  (Congruences.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [545]  (Congruences.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [543]  (Congruences.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [385]  (Congruences.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [293]  (Congruences.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_length_le_with_bound  [140]  (Congruences.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [118]  (Congruences.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [91]  (Congruences.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [82]  (Congruences.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (Congruences.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (Congruences.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [115]  (Congruences.Selmer.Line)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [40]  (Congruences.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [35]  (Congruences.Selmer.Line)
                                New.Selmer.exists_sharp_polynomial  [30]  (Congruences.Selmer.OneSystem)
                            New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [32]  (Congruences.Selmer.StickelbergerLine)
                            New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [17]  (Congruences.Selmer.Untied)
                              New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [16]  (Congruences.Selmer.Untied)
                        New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [45]  (Congruences.Selmer.GeneralTheorem)
                          New.Selmer.evaluationRootCutoff_spec_of_primitiveRoot  [30]  (Congruences.Selmer.RootsOfUnity)
                            New.Selmer.orderedEvaluationRoots_spec  [18]  (Congruences.Selmer.RootsOfUnity)
                              New.Selmer.evaluationUpdateRoot_spec  [17]  (Congruences.Selmer.RootsOfUnity)
                        New.Selmer.TwistPolynomials.isSmallTwist_twist  [16]  (Congruences.Selmer.GeneralTheorem)
                      New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [58]  (Congruences.Selmer.LValueSystems)
                        New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [55]  (Congruences.Selmer.LValueSystems)
                          New.Data.CriticalPair.criticalTwistMeasure_spec  [27]  (Congruences.Selmer.ClassSums)
                      New.Selmer.exists_selmerData_isTorsionLevel  [26]  (Congruences.Selmer.TwistingTheorem)
                        New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [25]  (Congruences.Selmer.MainSummands)
                  New.Selmer.mainSummandRep_spec  [26]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [21]  (Congruences.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [945]  (OneLift.ComparisonHeights.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [346]  (OneLift.HeckeValues.TwistedValueHeights)
                  New.Data.heightLe_inv_ratio  [334]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift  [297]  (OneLift.HeckeValues.TwistedValueHeights)
                      New.Data.sharpnessVacuumScale_spec  [242]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [184]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [51]  (Derivatives.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [46]  (Derivatives.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [29]  (Derivatives.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (Derivatives.Sharpness.Couplings)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (Derivatives.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_of_unit_coefficients  [26]  (Derivatives.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_bound  [19]  (Derivatives.Sharpness.OneCurve)
                        New.Data.exists_le_norm_coeff_indicatorDatum  [17]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.levelFrame_spec  [17]  (Derivatives.Vacuum.ShortVectors)
                      New.Data.monomialKernelTestForm_spec  [22]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.heightLe_norm_normalizedPairLift_sq  [23]  (OneLift.HeckeValues.LiftHeights)
                      New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize  [18]  (OneLift.HeckeValues.AlgebraicPartSizeCore)
                New.Data.isComparisonOperator_comparisonOp  [296]  (OneLift.ComparisonHeights.LiftVolumeHeight)
                  New.Rows.periodLift_injective  [89]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [86]  (OneLift.ComparisonOperator.ProductsSpan)
                      New.Data.exists_choiceFn_approx  [39]  (OneLift.ComparisonOperator.ProductsSpan)
                  New.Data.leftSideSeriesScale_spec  [28]  (OneLift.ComparisonOperator.FirstFactorsCore)
                  New.Rows.twistFactor_mul_inner_adjoint_glue  [21]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.isOrthogonalToFalseLifts_comparisonOp  [17]  (OneLift.ComparisonHeights.LiftVolumeHeight)
                    New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [16]  (OneLift.ComparisonOperator.GluingMaps)
                      New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [15]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.hasWeightNormSqLeIf_stackedDetProd  [16]  (OneLift.ComparisonOperator.LineCoordinates)
                  New.Data.normSqAt_comparisonOp_le  [16]  (OneLift.ComparisonHeights.LiftVolumeHeight)
                New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [135]  (OneLift.ComparisonOperator.PeriodsOfFalseLifts)
                  New.Rows.stdClassSum_gramForm_eq_zero  [134]  (OneLift.ComparisonOperator.PeriodsOfFalseLifts)
                    New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [133]  (OneLift.ComparisonOperator.PeriodsOfFalseLifts)
                      New.Rows.descentsVanish_hyperbolicSum  [128]  (OneLift.ComparisonOperator.PeriodsOfFalseLifts)
                        New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [107]  (OneLift.FalseLifts.BottomOfTowerCore)
                          New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [41]  (OneLift.FalseLifts.BottomOfTowerCore)
                          New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [36]  (OneLift.FalseLifts.BottomOfTowerCore)
                        New.SiegelWeil.descentsVanish_add_planes  [19]  (OneLift.FalseLifts.HyperbolicPlaneStep)
                New.Rows.DividedSplitting.exists_isGlued  [18]  (OneLift.ComparisonOperator.GluedLattices)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [16]  (OneLift.ComparisonHeights.LiftVolumeHeight)
              New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale  [29]  (OneLift.ComparisonOperator.ExplicitMatching)
                New.Exchange.exists_twistedClassSum_comparison  [25]  (OneLift.ComparisonOperator.ExplicitMatching)
                  New.Exchange.standardFrameDeterminantPoly_classSum  [23]  (OneLift.ComparisonOperator.ExplicitMatching)
                    New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval  [17]  (OneLift.ComparisonOperator.ExplicitMatching)
              New.LValueData.inner_pairLift_self_eq_L  [16]  (OneLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [522]  (Determinant.Twist.LongForms)
              New.Data.span_short_lifts_eq_top  [164]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [64]  (Determinant.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [17]  (Determinant.AuxiliaryForms.SpanningForms)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [15]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.flatRestriction_range_eq_top  [63]  (Determinant.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [62]  (Determinant.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [61]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [42]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [41]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [32]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.norm_realConv_translatedCoeff_le  [26]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.norm_poincare_period_sub_le  [21]  (Determinant.AuxiliaryForms.DeepLevelPeriods)
              New.Data.exists_transfersPeriods_first_last  [132]  (Determinant.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_of_turn  [107]  (Determinant.AuxiliaryForms.DiagonalTurns)
                  New.Data.exists_transfersPeriods_diagonal  [32]  (Determinant.AuxiliaryForms.DiagonalTurns)
                  New.Data.Corner.IsTurn.isPathDatum_turned  [30]  (Determinant.AuxiliaryForms.Turns)
                New.Data.firstLastPathDatum_spec  [21]  (Determinant.AuxiliaryForms.DiagonalTurns)
              New.Data.isBranchingPairing_lastPathBranching  [17]  (Determinant.AuxiliaryForms.LastPath)
            New.Exchange.exchange_identity  [281]  (Determinant.Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [276]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [86]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_standardExchangeAt_of_even_rank  [77]  (Determinant.Exchange.TheoremForPartners)
                    New.Exchange.exists_standardExchangeAt_sum_of_realSlice  [58]  (Determinant.Exchange.RealVectors)
                New.Exchange.standardExchangeAt_of_periodIdentity  [56]  (Determinant.Exchange.LargeTriple)
                  New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity  [45]  (Determinant.Exchange.LargeTriple)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [19]  (Determinant.Exchange.NegativeIndices)
                      New.Exchange.exists_isometry_fock_functional_eq_zero  [15]  (Determinant.Exchange.NegativeIndices)
                New.Exchange.exists_normalizedEqualRankPeriod_eq_const  [45]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_cone_scaling_ramifiedThetaIntegral  [24]  (Determinant.Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [15]  (Determinant.Exchange.ConeImage)
                  New.Exchange.exists_positive_normalizedEqualRankPeriod_const  [16]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference  [23]  (Determinant.Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [99]  (Determinant.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [93]  (Determinant.Twist.LongForms)
                New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq  [92]  (Determinant.Chain.NormOfChainCore)
                  New.Data.exists_div_chainDeterminant_one_eq  [88]  (Determinant.Chain.NormOfChainCore)
                    New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [86]  (Determinant.Chain.NormOfChainCore)
                      New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [34]  (Determinant.Chain.NormOfChainCore)
                        New.Data.exists_inner_chain_eq  [31]  (Determinant.Chain.NormOfChainCore)
                          New.Data.exists_inner_weightedChain_eq  [16]  (Determinant.Chain.NormOfChainCore)
                            New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (Determinant.Chain.TriangleNorms)
            New.Data.exists_isTriangle  [70]  (Determinant.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [31]  (Determinant.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [46]  (Determinant.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [43]  (Determinant.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [29]  (Determinant.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [19]  (Reduction.Lattices.TwistedLattice)
            New.Data.triangleFirstLiftRallis_spec  [15]  (Determinant.Chain.TriangleLifts)
          New.Data.indexLe_normalizedPoincare  [1005]  (Reduction.TheoremA)
            New.Data.indexLe_of_mem_image_normalizedPoincare  [1000]  (Reduction.TheoremA)
              New.Data.localRamifiedSourceModule_spec  [980]  (Reduction.RamifiedSources)
                New.Data.localSourceModule_spec  [979]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [633]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [629]  (UpperBound.Divisibility.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [590]  (UpperBound.Divisibility.HeckeEdges)
                        New.FrobeniusCycle.elementary_divisors  [509]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction  [456]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.edgeConditionData_spec  [294]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.defectAverage_spec  [110]  (UpperBound.ElementaryDivisors.AveragingMap)
                                New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [33]  (UpperBound.ElementaryDivisors.AveragingMap)
                                  New.FrobeniusCycle.abs_weight_div_sub_defect_le  [32]  (UpperBound.ElementaryDivisors.AveragingMap)
                                    New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [19]  (UpperBound.ElementaryDivisors.FrobeniusFactors)
                                New.Average.invariantAverage_spec  [25]  (UpperBound.ElementaryDivisors.InvariantAverage)
                              New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (UpperBound.ElementaryDivisors.RootLemma)
                                New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (UpperBound.ElementaryDivisors.RootLemma)
                                  New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (UpperBound.ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [72]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.defectSlabDegrees_spec  [35]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [31]  (UpperBound.ElementaryDivisors.DefectCount)
                                    New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab  [15]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [22]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.prod_mul_volume_real_inter_degreeSlab  [19]  (UpperBound.ElementaryDivisors.PieriCone)
                                    New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (UpperBound.ElementaryDivisors.PieriCone)
                            New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [55]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.sum_finrank_deepForms_le  [48]  (UpperBound.ElementaryDivisors.Depth)
                                New.FrobeniusCycle.le_deepFormMaxWeight_of_mem_deepForms  [41]  (UpperBound.ElementaryDivisors.Depth)
                            New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [18]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                  New.Data.gaugeLe_compositeLift_at_N  [84]  (UpperBound.Divisibility.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [53]  (UpperBound.Divisibility.ValuationAtLevel)
                      New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [28]  (Foundation.Objects.LiftLawsModuloNCore)
                  New.Parameters.norm_jet_minorProd_le_of_charges  [66]  (Derivatives.Divisibility.Count)
                    New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [56]  (Derivatives.Divisibility.Count)
                      New.exists_congruenceDirectionInputs  [18]  (Derivatives.Divisibility.NullFrames)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [63]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [60]  (UpperBound.Divisibility.LocalDivisibility)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [50]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransfer_spec  [31]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                  New.Data.upIntegralExponent_spec  [20]  (UpperBound.Divisibility.ColengthAtLevel)
                    New.Data.colengthDvd_comap_upOperator_pow  [17]  (UpperBound.Divisibility.ColengthAtLevel)
                  New.Data.le_divisibilityBound  [19]  (UpperBound.Divisibility.JetExponent)
          New.Data.seesaw_identity  [493]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.seesaw_identity_atCutScale  [189]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.gluedVacuumScale_seesawDatum_spec  [172]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.gluedVacuumScale_spec  [163]  (UpperBound.Seesaw.GoodDatum)
                  New.Data.evaluatedDatumScale_spec  [159]  (UpperBound.Seesaw.GoodDatum)
                    New.Data.isAdmissibleEval_doubleLiftEvalY  [142]  (UpperBound.Seesaw.GoodDatum)
                      New.Seesaw.isAdmissibleEval_finEval  [121]  (UpperBound.Seesaw.AdmissibleEvaluation)
                        New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec  [29]  (UpperBound.Seesaw.AdmissibleEvaluation)
                        New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (UpperBound.Seesaw.NeighbourVacuum)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [146]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.lowerChainCutScale_spec  [104]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [72]  (UpperBound.Seesaw.UnfoldingStages)
              _private.New.UpperBound.Seesaw.UnfoldingStages.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn  [16]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.exists_le_finrank_iSup_map_goodPoincare  [446]  (Reduction.EnoughForms)
            New.Data.isSpread_goodPoincare  [435]  (Spanning.SecondMoment.PoincareSpanning)
              New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [428]  (Spanning.SecondMoment.PoincareSpanning)
                New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [425]  (Spanning.SecondMoment.PoincareSpanning)
                  New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [424]  (Spanning.SecondMoment.SpanningMomentEstimates)
                    New.Filling.sum_secondMoment_le  [421]  (Spanning.SecondMoment.MomentBoundsSpanning)
                      New.Filling.secondMoment_fixer_isOpenElement_le  [387]  (Spanning.SecondMoment.MomentBoundsSpanning)
                        New.Filling.linkSecondMoment_isOpenElement_le  [384]  (Spanning.MainTerm.EnergyEstimate)
                          New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [342]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sieve  [99]  (Spanning.MainTerm.GlobalSieveEstimates)
                              New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieveEstimates)
                                New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieveEstimates)
                                  New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieveEstimates)
                                    New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieveEstimates)
                              New.Filling.boundsDecay_prod  [26]  (Spanning.MainTerm.GlobalSieveEstimates)
                                New.Filling.sum_frequencies_le  [25]  (Spanning.MainTerm.GlobalSieveEstimates)
                                  New.sum_height_inv_cube_le  [19]  (Spanning.MainTerm.Frequencies)
                                    New.sum_weight_filter_denominator_eq_le  [17]  (Spanning.MainTerm.Frequencies)
                            New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [66]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [61]  (Spanning.MainTerm.SiegelTopBound)
                                New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [30]  (Spanning.MainTerm.SiegelTopBound)
                                  New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [24]  (Spanning.MainTerm.SiegelTopBound)
                                    New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [22]  (Spanning.MainTerm.LocalizedAmplitude)
                                New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (Spanning.MainTerm.SiegelTopBound)
                            New.Filling.IsFillingData.sieveSystem_vectorFixerOnPlaces  [44]  (Spanning.MainTerm.FiniteSieveSystem)
                            New.Filling.IsFillingData.vectorFixerOnPlaces_spec  [29]  (Spanning.MainTerm.SieveFixedLines)
          New.Filling.enorm_amplitudeSum_mul_le  [368]  (Spanning.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [367]  (Spanning.RemainingTerms.Size)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [365]  (Spanning.RemainingTerms.Size)
                New.Filling.enorm_amplitudeSum_le_orbitBound_top  [204]  (Spanning.RemainingTerms.Size)
                  New.Filling.enorm_integral_besselKernel_le  [184]  (Spanning.RemainingTerms.Size)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [181]  (Spanning.Bessel.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [179]  (Spanning.Bessel.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [171]  (Spanning.Bessel.OpenCellPairing)
                          New.BesselSystem.openCellBound_spec  [127]  (Spanning.Bessel.OpenCellBound)
                            New.BesselSystem.gramKernelBound_spec  [108]  (Spanning.Bessel.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [83]  (Spanning.Bessel.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [77]  (Spanning.Bessel.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [68]  (Spanning.Bessel.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [37]  (Spanning.Bessel.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [33]  (Spanning.Bessel.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [28]  (Spanning.Bessel.MeanValue)
                New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le  [153]  (Spanning.RemainingTerms.Size)
                  New.Filling.tsum_amplitudeMajorant_orbit_le  [133]  (Spanning.RemainingTerms.SchurOrbit)
                    New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le  [130]  (Spanning.RemainingTerms.SchurOrbit)
                      New.Filling.tsum_schurIntegral_le  [127]  (Spanning.RemainingTerms.SchurOrbit)
                        New.Filling.schurProductMajorant_spec  [44]  (Spanning.RemainingTerms.SchurOrbit)
                          New.Filling.HasCellRank.schurLocalMajorant_spec  [32]  (Spanning.RemainingTerms.SchurOrbit)
                            New.RealPlace.volumeRatioMajorant_spec  [31]  (Spanning.RemainingTerms.OneRealPlace)
          New.Filling.sum_termSize_mul_le  [197]  (Spanning.RemainingTerms.Sum)
            New.Filling.sum_pairDiscriminant_inv_le  [185]  (Spanning.RemainingTerms.Count)
              New.Filling.sum_pairDiscriminant_inv_le_tsum  [108]  (Spanning.RemainingTerms.Count)
                New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le  [96]  (Spanning.RemainingTerms.FramesOverLattice)
                  New.Filling.IsFrameSet.encard_le  [90]  (Spanning.RemainingTerms.FramesOverLattice)
                    _private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq  [80]  (Spanning.RemainingTerms.FramesOverLattice)
                      New.Filling.IsFrameSet.encard_le_of_le_termLattice  [73]  (Spanning.RemainingTerms.FramesOverLattice)
                        New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [54]  (Spanning.RemainingTerms.FramesOverLattice)
                          New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq  [33]  (Spanning.RemainingTerms.FramesOverLattice)
                            New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq  [20]  (Spanning.RemainingTerms.FramesOverLattice)
                              _private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.exists_frameImage_mul_eq_of_sub_mem  [16]  (Spanning.RemainingTerms.FramesOverLattice)
              New.Filling.sum_discriminant_inv_le  [68]  (Spanning.RemainingTerms.LatticesOfCorank)
                New.Filling.sum_tsum_discWeightIfRowVanishes_le  [47]  (Spanning.RemainingTerms.LatticesOfCorank)
                  New.Filling.tsum_index_saturatedLattice_le  [18]  (Spanning.RemainingTerms.LatticesOfCorank)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [17]  (Spanning.RemainingTerms.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [16]  (Spanning.RemainingTerms.Discriminants)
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
          New.Data.besselSystem  [168]  (Spanning.Unfolding.FillingData)
            New.Floors.cutBesselLocalCorrelation_spec  [137]  (Spanning.Archimedean.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [27]  (Spanning.Archimedean.RealPlaceGauge)
                New.Floors.RealPlaceSizes.commonVectorBound_spec  [16]  (Spanning.Archimedean.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [19]  (Spanning.Archimedean.RealShells)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (Spanning.Archimedean.RealBandLimits)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (Spanning.Archimedean.RealPlaceGauge)
          New.Data.hasAmplitudeBlocks_scaledPoincare  [82]  (Spanning.SecondMoment.NearIsometry)
            New.Data.poincare_eq_poincareMap_comp  [46]  (Spanning.Unfolding.SeriesPeriod)
              New.Data.poincareAt_besselPoint_besselForm  [45]  (Spanning.Unfolding.SeriesPeriod)
                New.Filling.Fits.integral_poincareSeries_eq_period_of_average  [43]  (Spanning.Unfolding.SeriesPeriod)
          New.Filling.nonempty_linkSplitting  [74]  (Spanning.RemainingTerms.Cut)
            New.Filling.minorNorm_sq_le_linkDiscSq_mul  [40]  (Spanning.RemainingTerms.Cut)
              New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal  [21]  (Spanning.RemainingTerms.Cut)
                New.Filling.le_genIndex_det_of_le_meetNorm  [20]  (Spanning.Unfolding.Climbing)
                  New.Filling.meetNorm_le_genIndex_det  [18]  (Spanning.Unfolding.Climbing)
          New.Parameters.hasNormalForm_atRoot  [55]  (Derivatives.FormalGroup.ThetaProducts)
            New.CMLattice.exponentAtRoot_spec  [20]  (Derivatives.FormalGroup.Exponent)
          New.Data.instIsAdmissibleEFilling  [53]  (Spanning.Unfolding.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [22]  (Spanning.Unfolding.FillingAdmissible)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (Appendix.DiscreteSeries.StationaryPosition)
          New.Filling.sqrt_secondMoment_compl_besselS_le  [48]  (Spanning.RemainingTerms.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (Spanning.RemainingTerms.SquareExpansion)
          New.Floors.Gauge.lintegral_le_of_shells  [47]  (Spanning.Frames.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [44]  (Spanning.Frames.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [38]  (Spanning.Frames.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [37]  (Spanning.Frames.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [31]  (Spanning.Frames.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [29]  (Spanning.Frames.OneFrame)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [43]  (Spanning.SecondMoment.NearIsometry)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [29]  (Spanning.SecondMoment.AmplitudeMoments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [25]  (Spanning.SecondMoment.AmplitudeMoments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [23]  (Spanning.SecondMoment.AmplitudeMoments)
                  New.Filling.re_sum_coeff_mul_trace_besselTranslate_le  [17]  (Spanning.SecondMoment.AmplitudeMoments)
          New.Data.span_short_integralRamified_eq_top  [40]  (Reduction.TheoremA)
            New.Data.weylNormSq_compositeLift_le  [31]  (UpperBound.Divisibility.CompositeLiftSize)
              New.Data.weylNormSq_restrictedChain_le  [30]  (UpperBound.Divisibility.CompositeLiftSize)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [38]  (Spanning.Unfolding.CutoffIntegral)
            New.Filling.rowDomains_spec  [21]  (Spanning.Unfolding.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [36]  (Derivatives.Vacuum.StandardDataProducts)
          New.Data.besselAveragePoint_spec  [32]  (Spanning.Unfolding.FillingData)
            New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec  [25]  (Spanning.Bessel.LargeFunction)
          New.Filling.pairDiscriminant_sq_le  [30]  (Spanning.RemainingTerms.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (Spanning.RemainingTerms.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (Spanning.RemainingTerms.Gain)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [27]  (Spanning.Frames.FiniteShells)
          New.Filling.exists_lifts_linkDiscSq_le  [26]  (Spanning.RemainingTerms.LinkLattice)
          New.normalizedBesselAverage_spec  [23]  (Spanning.Bessel.CutTailBound)
          New.Filling.exists_isFillingData  [22]  (Spanning.MainTerm.FillingLevelData)
          New.Filling.card_reducedImage_besselU  [22]  (Spanning.Unfolding.ReducedGroups)
            New.Filling.mem_reducedImage_besselU  [16]  (Spanning.Unfolding.ReducedGroups)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [20]  (UpperBound.Kernels.JetConjugateBounds)
            New.Parameters.norm_jet_translate_le  [17]  (UpperBound.Kernels.JetConjugateBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (Derivatives.Vacuum.ShortVectors)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (Derivatives.Vacuum.Divisibility)
          New.Filling.isBoxPartitionOfUnity_reducedIndicator  [17]  (Spanning.Unfolding.Packing)
            New.Filling.IsResidueDomain.isBoxPartitionOfUnity  [16]  (Spanning.Unfolding.ReducedPoints)
              New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset  [15]  (Spanning.Unfolding.ReducedPoints)
          New.Data.IsChainDatum.expandedChainDatum_spec  [16]  (UpperBound.Divisibility.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (Spanning.Frames.Depth)
          New.Parameters.exists_isJetConjugation  [15]  (UpperBound.Kernels.JetConjugateBounds)
      New.eventually_exists_data_scales  [125]  (Reduction.OneSidedBound)
        New.eventually_exists_data  [124]  (Reduction.Data.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [48]  (Reduction.Data.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (Reduction.Data.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (Reduction.Data.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 10835（自身を含む）のうち、宣言 10 以上の枝 41 本に属するもの 8241、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2593。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 4407 | Congruences 1839、Determinant 1199、OneLift 869、Derivatives 250、Foundation 157 |
| `New.Data.indexLe_normalizedPoincare` | 1005 | UpperBound 818、Derivatives 86、Foundation 71、Reduction 29、Determinant 1 |
| `New.Data.seesaw_identity` | 493 | UpperBound 491、Foundation 2 |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | 446 | Spanning 442、Reduction 4 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 368 | Spanning 368 |
| `New.Filling.sum_termSize_mul_le` | 197 | Spanning 197 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | Appendix 195 |
| `New.Data.besselSystem` | 168 | Spanning 168 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | 82 | Spanning 82 |
| `New.Filling.nonempty_linkSplitting` | 74 | Spanning 74 |
| `New.Parameters.hasNormalForm_atRoot` | 55 | Derivatives 55 |
| `New.Data.instIsAdmissibleEFilling` | 53 | Spanning 49、Reduction 2、Foundation 2 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | Appendix 52 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | Spanning 47 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 43 | Spanning 41、Foundation 2 |
| `New.Data.span_short_integralRamified_eq_top` | 40 | UpperBound 27、Foundation 7、Reduction 6 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 38 | Spanning 38 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 36 | Derivatives 36 |
| `New.Data.besselAveragePoint_spec` | 32 | Spanning 30、Appendix 2 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | Spanning 30 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 27 | Spanning 27 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 26 | Spanning 26 |
| `New.normalizedBesselAverage_spec` | 23 | Spanning 23 |
| `New.Filling.exists_isFillingData` | 22 | Spanning 22 |
| `New.Filling.card_reducedImage_besselU` | 22 | Spanning 22 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 20 | UpperBound 20 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | Derivatives 20 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | Derivatives 18 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 17 | Spanning 17 |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 16 | UpperBound 16 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | Spanning 15 |
| `New.Parameters.exists_isJetConjugation` | 15 | Derivatives 10、UpperBound 5 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 14 | Spanning 14 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` | 13 | Spanning 13 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | Spanning 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | Spanning 11 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 11 | Derivatives 11 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | Spanning 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | Determinant 9、Foundation 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | Spanning 10 |
| （共有） | 2184 | Spanning 1175、Foundation 348、UpperBound 299、Derivatives 151、Reduction 131、Appendix 50 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3315 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data` | inductive | 2805 | New.Reduction.Data.AdmissibleDataCore |
| `New.Parameters.instFieldE` | def | 2416 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.towerExp` | def | 2131 | New.Reduction.Data.AdmissibleDataCore |
| `New.Data.E` | def | 2019 | New.Reduction.Data.AdmissibleDataCore |
| `New.Data.instNumberFieldE` | thm | 1530 | New.Reduction.Data.AdmissibleDataCore |
| `New.Parameters.instCMTypeE` | def | 1514 | New.Reduction.Data.FieldsAndPlaces |
| `New.Filling` | inductive | 1396 | New.Spanning.Unfolding.Setup |
| `New.Data.instIsCMFieldE` | thm | 1074 | New.Reduction.Data.AdmissibleDataCore |
| `New.Data.Φ` | def | 860 | New.Reduction.Data.AdmissibleDataCore |
| `New.Data.m` | def | 834 | New.Reduction.Data.AdmissibleDataCore |
| `New.Data.t` | def | 782 | New.Reduction.Data.AdmissibleDataCore |
| `New.Filling.G` | def | 710 | New.Spanning.Unfolding.Setup |
| `New.Data.RowIndex` | def | 695 | New.Foundation.Objects.LabelsAndIndexTypesCore |
| `New.Data.instFintypeRowIndex` | def | 676 | New.Foundation.Objects.LabelsAndIndexTypesCore |
| `New.Parameters.E` | def | 642 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 626 | New.Foundation.Objects.LabelsAndIndexTypesCore |
| `New.Parameters.instWeilDataE` | def | 608 | New.Foundation.Fields.WeilData |
| `New.Parameters.d` | def | 548 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.n` | def | 540 | New.Reduction.Data.AdmissibleDataCore |
| `New.DescentPair.toLevelPlaces` | def | 502 | New.Foundation.Objects.AuxiliaryPair |
| `New.Floors.PlaceData` | inductive | 491 | New.Spanning.Frames.Levels |
| `New.Filling.Classes` | def | 483 | New.Spanning.Unfolding.Setup |
| `New.Filling.ratMiddle` | def | 456 | New.Spanning.Unfolding.Setup |
| `New.DescentPair` | inductive | 447 | New.Foundation.Objects.AuxiliaryPair |
| `New.Data.InitIndex` | def | 408 | New.Foundation.Objects.LabelsAndIndexTypesCore |
| `New.Parameters.q₀` | def | 380 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.MFoldTwist` | inductive | 378 | New.Foundation.Fields.LevelAndTwists |
| `New.Data.Twist.toTameChar` | def | 373 | New.Foundation.Fields.LevelAndTwists |
| `New.Filling.GFin` | def | 370 | New.Spanning.Unfolding.Setup |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 132 | 22 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift` | 124 | 93 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.gridRestrictionPoint_spec` | 112 | 34 | New.Determinant.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.leftSideSeriesScale_spec` | 108 | 58 | New.OneLift.ComparisonOperator.FirstFactorsCore |
| `New.Data.heightLe_liftDeterminant_ratio` | 108 | 20 | New.OneLift.ComparisonHeights.LiftVolumeHeight |
| `New.Data.heightLe_norm_normalizedPairLift_sq` | 106 | 17 | New.OneLift.HeckeValues.LiftHeights |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 106 | 120 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 105 | 51 | New.Congruences.FitTwistsExist |
| `New.Data.norm_lastPathPeriod_le` | 101 | 34 | New.Determinant.AuxiliaryForms.SpanningForms |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 100 | 20 | New.UpperBound.Divisibility.ChainDatumExpansion |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.OneLift.ComparisonOperator.ThreeExchangesCore |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.OneLift.ComparisonOperator.GluingMaps |
| `New.Data.poincareAt_besselPoint_besselForm` | 97 | 56 | New.Spanning.Unfolding.SeriesPeriod |
| `New.star_inequality` | 96 | 16 | New.Reduction.MainInequality |
| `New.Data.weylNormSq_restrictedChain_le` | 95 | 26 | New.UpperBound.Divisibility.CompositeLiftSize |
| `New.Data.localSourceModule_spec` | 95 | 15 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 93 | 66 | New.OneLift.ComparisonOperator.ProductsSpan |
| `New.Data.integral_forms_long` | 93 | 21 | New.Determinant.Twist.LongForms |
| `New.Data.filling` | 93 | 28 | New.Spanning.Unfolding.FillingData |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 91 | 94 | New.OneLift.ComparisonOperator.ThreeExchangesCore |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4985（Lib の閉包 16641 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 1033 |
| `Lib.Adelic` | 916 |
| `Lib.General` | 914 |
| `Lib.DiscreteSeries` | 479 |
| `Lib.ClassField` | 470 |
| `Lib.PadicHodge` | 428 |
| `Lib.CM` | 171 |
| `Lib.SiegelWeil` | 168 |
| `Lib.GLn` | 168 |
| `Lib.GaloisRep` | 144 |
| `Lib.LocalGL` | 43 |
| `Lib.Shimura` | 25 |
| `Lib.Analytic` | 16 |
| `Lib.Cohomology` | 4 |
| `Lib.Cyclotomic` | 3 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


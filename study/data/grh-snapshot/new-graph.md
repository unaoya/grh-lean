# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：27820。うち New（と Main・Statements）：11178
- New → New の辺：113296。New → Lib の辺：139268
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

順向きの辺 41710、逆向きの辺 12689（23.3%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 1 | 114 |
| UpperBound | 135 | 71 |
| LowerBound | 1391 | 56 |
| AutomorphicForm | 308 | 52 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 258 | 48 |
| JetEstimates | 441 | 44 |
| ThetaLift | 849 | 43 |
| NumberTheory | 714 | 42 |
| Setting | 254 | 42 |
| GoodTwists | 1856 | 33 |
| Spanning | 376 | 31 |
| Exchange | 349 | 31 |
| ThetaFunction | 363 | 28 |
| PoincareMap | 3172 | 22 |
| Criterion | 1 | 14 |
| Lattice | 171 | 12 |
| ElementaryDivisors | 528 | 5 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | MainInequality | UpperBound | LowerBound | AutomorphicForm | OneSidedBound | YoungDiagram | JetEstimates | ThetaLift | NumberTheory | Setting | GoodTwists | Spanning | Exchange | ThetaFunction | PoincareMap | Criterion | Lattice | ElementaryDivisors | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 4 | 1 | 13 |  | 14 |  | 5 | 9 | 42 |  | 1 |  |  | 2 |  | 5 |  |  |
| **UpperBound** |  |  |  | 485 |  | 850 | 16 | 470 | 531 | 1931 |  |  |  | 8 | 16 |  | 51 | 5 |  |
| **LowerBound** |  |  |  | 666 |  | 2800 | 41 | 1982 | 2542 | 8437 | 42 |  | 67 | 26 | 3 |  | 87 |  |  |
| **AutomorphicForm** |  |  |  |  |  | 553 |  |  | 570 | 2205 |  |  |  |  |  |  | 54 | 30 |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  | 13 | 65 |  |  |  |  |  | 1 |  |  | 2 |
| **YoungDiagram** |  |  |  |  |  |  |  |  | 111 | 1716 |  |  |  |  |  |  |  |  |  |
| **JetEstimates** |  |  |  | 31 |  | 95 |  | 416 | 444 | 2379 |  |  |  | 305 |  |  |  |  |  |
| **ThetaLift** |  |  | 1 | 367 |  | 1118 |  |  | 1165 | 2771 |  |  |  | 29 |  |  | 66 |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  |  | 4856 |  |  |  |  |  |  |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **GoodTwists** |  |  |  | 93 |  | 82 | 12 | 997 | 961 | 3765 |  |  | 11 |  |  |  | 23 |  |  |
| **Spanning** |  |  |  | 63 |  | 89 |  |  | 21 | 190 |  |  |  | 1 | 2764 |  |  |  |  |
| **Exchange** |  |  |  |  |  |  | 5 |  |  |  |  |  |  |  |  |  |  |  |  |
| **ThetaFunction** |  |  |  |  |  |  |  |  | 188 | 1379 |  |  |  |  |  |  |  |  |  |
| **PoincareMap** |  |  |  | 177 |  | 436 |  | 1 | 121 | 1698 |  |  |  | 13 |  |  | 8 |  |  |
| **Criterion** |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |
| **Lattice** |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |
| **ElementaryDivisors** |  |  |  |  |  |  |  |  | 694 |  |  |  |  |  |  |  | 71 |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- Exchange、GoodTwists、JetEstimates、LowerBound、PoincareMap、ThetaLift

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 8 | OneSidedBound |
| 7 | MainInequality |
| 6 | Spanning、UpperBound |
| 5 | Exchange、GoodTwists、JetEstimates、LowerBound、PoincareMap、ThetaLift |
| 4 | AutomorphicForm |
| 3 | ElementaryDivisors |
| 2 | Criterion、Lattice、ThetaFunction、YoungDiagram |
| 1 | NumberTheory |
| 0 | Setting、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 447 |
| 1 | 419 |
| 2 | 357 |
| 3 | 339 |
| 4 | 352 |
| 5 | 314 |
| 6 | 253 |
| 7 | 219 |
| 8 | 216 |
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
| 20 | 108 |
| 21 | 105 |
| 22 | 98 |
| 23 | 119 |
| 24 | 125 |
| 25 | 130 |
| 26 | 105 |
| 27 | 107 |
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
| 39 | 108 |
| 40 | 134 |
| 41 | 123 |
| 42 | 163 |
| 43 | 177 |
| 44 | 150 |
| 45 | 147 |
| 46 | 144 |
| 47 | 144 |
| 48 | 152 |
| 49 | 172 |
| 50 | 174 |
| 51 | 175 |
| 52 | 168 |
| 53 | 178 |
| 54 | 150 |
| 55 | 149 |
| 56 | 136 |
| 57 | 97 |
| 58 | 88 |
| 59 | 90 |
| 60 | 78 |
| 61 | 83 |
| 62 | 81 |
| 63 | 94 |
| 64 | 71 |
| 65 | 77 |
| 66 | 69 |
| 67 | 70 |
| 68 | 51 |
| 69 | 50 |
| 70 | 46 |
| 71 | 49 |
| 72 | 49 |
| 73 | 70 |
| 74 | 78 |
| 75 | 81 |
| 76 | 73 |
| 77 | 65 |
| 78 | 54 |
| 79 | 53 |
| 80 | 58 |
| 81 | 53 |
| 82 | 46 |
| 83 | 40 |
| 84 | 34 |
| 85 | 23 |
| 86 | 13 |
| 87 | 8 |
| 88 | 9 |
| 89 | 10 |
| 90 | 9 |
| 91 | 9 |
| 92 | 11 |
| 93 | 13 |
| 94 | 11 |
| 95 | 6 |
| 96 | 5 |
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

- 118：`New.grh`（New.OneSidedBound）
- 117：`New.eventually_primeRemainder_le_rpow`（New.OneSidedBound）
- 116：`New.eventually_primeRemainder_natCast_le`（New.OneSidedBound）
- 115：`New.Data.primeRemainder_le`（New.OneSidedBound）
- 114：`New.star_inequality`（New.MainInequality）
- 113：`New.Data.integral_forms_long`（New.LowerBound.Twist.LongForms）
- 112：`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`（New.LowerBound.Twist.LongForms）
- 111：`New.Data.heightLe_liftDeterminant_ratio`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.isComparisonOperator_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.LowerBound.Twist.LongForms）
- 109：`New.Data.heckeValueProd_div_eq`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.inner_goodLift_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.span_short_lifts_eq_top`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 109：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 108：`New.Data.adjoint_glue_goodLift`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [11178]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [11156]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [11140]  (OneSidedBound)
      New.Data.primeRemainder_le  [10900]  (OneSidedBound)
        New.star_inequality  [10829]  (MainInequality)
          New.Data.integral_forms_long  [4408]  (LowerBound.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [3095]  (LowerBound.Twist.LongForms)
              New.exists_isRegularFamily  [1883]  (GoodTwists.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1867]  (GoodTwists.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1103]  (GoodTwists.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1102]  (GoodTwists.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1093]  (GoodTwists.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForm  [1085]  (GoodTwists.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm  [1028]  (GoodTwists.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [747]  (GoodTwists.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [746]  (GoodTwists.FirstOrder.RibetElement)
                                New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [532]  (GoodTwists.FirstOrder.TraceRelations)
                                  New.Selmer.summand_defect_le_at_place  [524]  (GoodTwists.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_isSummandClass  [520]  (GoodTwists.LocalLoss.CrystallineDefect)
                                      New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [170]  (GoodTwists.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [65]  (GoodTwists.Lifting.CutExponentBounds)
                                          New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [31]  (GoodTwists.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap  [28]  (GoodTwists.Lifting.CutExponentBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [25]  (GoodTwists.Lifting.CutExponentBounds)
                                                New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [22]  (GoodTwists.Lifting.LongGap)
                                                  New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap  [16]  (GoodTwists.Lifting.LongGap)
                                          New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut  [15]  (GoodTwists.Lifting.CutExponentBounds)
                                        New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [58]  (GoodTwists.LocalLoss.CrystallineCocycles)
                                          New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [55]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [52]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                              New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [43]  (GoodTwists.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [35]  (GoodTwists.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [34]  (GoodTwists.Lifting.FewLowJumps)
                                                    New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (GoodTwists.Lifting.FewLowJumps)
                                      New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [46]  (GoodTwists.LocalLoss.CrystallineDefect)
                                        New.Lift.hasCupExponent_of_isTameType  [44]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [35]  (GoodTwists.Lifting.SafeMoves)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [22]  (GoodTwists.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (GoodTwists.Lifting.SidePoints)
                                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (GoodTwists.Lifting.SidePoints)
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [125]  (GoodTwists.FirstOrder.RibetLemma)
                                  New.Selmer.nonempty_characterRows  [27]  (GoodTwists.FirstOrder.RibetMatrices)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [26]  (GoodTwists.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (GoodTwists.FirstOrder.RibetMethod)
                                New.Selmer.mainLatticeSelmerBound_spec  [18]  (GoodTwists.FirstOrder.RibetElement)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [129]  (GoodTwists.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [113]  (GoodTwists.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [28]  (GoodTwists.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [22]  (GoodTwists.FirstOrder.TrianglePrimes)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm  [126]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm  [114]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family_of_higman  [101]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [79]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                          New.Selmer.baseLevelOfLabels_spec  [25]  (GoodTwists.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [545]  (GoodTwists.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [543]  (GoodTwists.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [385]  (GoodTwists.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [293]  (GoodTwists.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_length_le_with_bound  [140]  (GoodTwists.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [118]  (GoodTwists.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [91]  (GoodTwists.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [82]  (GoodTwists.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (GoodTwists.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (GoodTwists.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [115]  (GoodTwists.Selmer.Line)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [40]  (GoodTwists.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [35]  (GoodTwists.Selmer.Line)
                                New.Selmer.exists_sharp_polynomial  [30]  (GoodTwists.Selmer.OneSystem)
                            New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [32]  (GoodTwists.Selmer.StickelbergerLine)
                            New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [17]  (GoodTwists.Selmer.Untied)
                              New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [16]  (GoodTwists.Selmer.Untied)
                        New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [45]  (GoodTwists.Selmer.GeneralTheorem)
                          New.Selmer.evaluationRootCutoff_spec_of_primitiveRoot  [30]  (GoodTwists.Selmer.RootsOfUnity)
                            New.Selmer.orderedEvaluationRoots_spec  [18]  (GoodTwists.Selmer.RootsOfUnity)
                              New.Selmer.evaluationUpdateRoot_spec  [17]  (GoodTwists.Selmer.RootsOfUnity)
                        New.Selmer.TwistPolynomials.isSmallTwist_twist  [16]  (GoodTwists.Selmer.GeneralTheorem)
                      New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [58]  (GoodTwists.Selmer.LValueSystems)
                        New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [55]  (GoodTwists.Selmer.LValueSystems)
                          New.Data.CriticalPair.criticalTwistMeasure_spec  [27]  (GoodTwists.Selmer.ClassSums)
                      New.Selmer.exists_selmerData_isTorsionLevel  [26]  (GoodTwists.Selmer.TwistingTheorem)
                        New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [25]  (GoodTwists.Selmer.MainSummands)
                  New.Selmer.mainSummandRep_spec  [26]  (GoodTwists.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (GoodTwists.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [21]  (GoodTwists.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [945]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [346]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                  New.Data.heightLe_inv_ratio  [334]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                    New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift  [297]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                      New.Data.sharpnessVacuumScale_spec  [242]  (JetEstimates.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [184]  (JetEstimates.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [51]  (JetEstimates.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [46]  (JetEstimates.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [29]  (JetEstimates.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (JetEstimates.Sharpness.Couplings)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (JetEstimates.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (JetEstimates.Sharpness.Cases)
                          New.CMLattice.leastValLE_of_unit_coefficients  [26]  (JetEstimates.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_bound  [19]  (JetEstimates.Sharpness.OneCurve)
                        New.Data.exists_le_norm_coeff_indicatorDatum  [17]  (JetEstimates.Sharpness.BoundAttained)
                        New.Data.levelFrame_spec  [17]  (ThetaFunction.Vacuum.ShortVectors)
                      New.Data.monomialKernelTestForm_spec  [22]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                    New.Data.heightLe_norm_normalizedPairLift_sq  [23]  (LowerBound.HeckeValues.LiftHeights)
                      New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize  [18]  (JetEstimates.HeckeValues.AlgebraicPartJetBounds)
                New.Data.isComparisonOperator_comparisonOp  [296]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
                  New.Rows.periodLift_injective  [89]  (LowerBound.ComparisonOperator.GluingMaps)
                    New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [86]  (LowerBound.ComparisonOperator.ProductsSpan)
                      New.Data.exists_choiceFn_approx  [39]  (LowerBound.ComparisonOperator.ProductsSpan)
                  New.Data.leftSideSeriesScale_spec  [28]  (LowerBound.ComparisonOperator.FirstFactorBounds)
                  New.Rows.twistFactor_mul_inner_adjoint_glue  [21]  (LowerBound.ComparisonOperator.GluingMaps)
                    New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (LowerBound.ComparisonOperator.GluingMaps)
                  New.Data.isOrthogonalToFalseLifts_comparisonOp  [17]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
                    New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [16]  (LowerBound.ComparisonOperator.GluingMaps)
                      New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [15]  (LowerBound.ComparisonOperator.GluingMaps)
                  New.Data.hasWeightNormSqLeIf_stackedDetProd  [16]  (LowerBound.ComparisonOperator.LineCoordinates)
                  New.Data.normSqAt_comparisonOp_le  [16]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
                New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [135]  (LowerBound.ComparisonOperator.PeriodsOfFalseLifts)
                  New.Rows.stdClassSum_gramForm_eq_zero  [134]  (LowerBound.ComparisonOperator.PeriodsOfFalseLifts)
                    New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [133]  (LowerBound.ComparisonOperator.PeriodsOfFalseLifts)
                      New.Rows.descentsVanish_hyperbolicSum  [128]  (LowerBound.ComparisonOperator.PeriodsOfFalseLifts)
                        New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [107]  (LowerBound.FalseLifts.InitialDescentVanishing)
                          New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [41]  (LowerBound.FalseLifts.InitialDescentVanishing)
                          New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [36]  (LowerBound.FalseLifts.InitialDescentVanishing)
                        New.SiegelWeil.descentsVanish_add_planes  [19]  (LowerBound.FalseLifts.HyperbolicPlaneStep)
                New.Rows.DividedSplitting.exists_isGlued  [18]  (LowerBound.ComparisonOperator.GluedLattices)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [16]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
              New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale  [29]  (Exchange.ExplicitMatching.DefiniteExchange)
                New.Exchange.exists_twistedClassSum_comparison  [25]  (Exchange.ExplicitMatching.DefiniteExchange)
                  New.Exchange.standardFrameDeterminantPoly_classSum  [23]  (Exchange.ExplicitMatching.DefiniteExchange)
                    New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval  [17]  (Exchange.ExplicitMatching.DefiniteExchange)
              New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [523]  (LowerBound.Twist.LongForms)
              New.Data.span_short_lifts_eq_top  [164]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [64]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.SpanningForms)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [15]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.flatRestriction_range_eq_top  [63]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [62]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [61]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [42]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [41]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [32]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.norm_realConv_translatedCoeff_le  [26]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.norm_poincare_period_sub_le  [21]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
              New.Data.exists_transfersPeriods_first_last  [132]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_of_turn  [107]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                  New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                  New.Data.Corner.IsTurn.isPathDatum_turned  [30]  (LowerBound.AuxiliaryForms.Turns)
                New.Data.firstLastPathDatum_spec  [21]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.isBranchingPairing_lastPathBranching  [17]  (LowerBound.AuxiliaryForms.LastPath)
            New.Exchange.exchange_identity  [281]  (Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [276]  (Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [86]  (Exchange.TheoremForPartners)
                  New.Exchange.exists_standardExchangeAt_of_even_rank  [77]  (Exchange.TheoremForPartners)
                    New.Exchange.exists_standardExchangeAt_sum_of_realSlice  [58]  (Exchange.RealVectors)
                New.Exchange.standardExchangeAt_of_periodIdentity  [56]  (Exchange.LargeTriple)
                  New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity  [45]  (Exchange.LargeTriple)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [19]  (Exchange.NegativeIndices)
                      New.Exchange.exists_isometry_fock_functional_eq_zero  [15]  (Exchange.NegativeIndices)
                New.Exchange.exists_normalizedEqualRankPeriod_eq_const  [45]  (Exchange.TheoremForPartners)
                  New.Exchange.exists_cone_scaling_ramifiedThetaIntegral  [24]  (Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [15]  (Exchange.ConeImage)
                  New.Exchange.exists_positive_normalizedEqualRankPeriod_const  [16]  (Exchange.TheoremForPartners)
                New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference  [23]  (Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [99]  (LowerBound.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [93]  (LowerBound.Twist.LongForms)
                New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq  [92]  (LowerBound.Chain.ChainDeterminant)
                  New.Data.exists_div_chainDeterminant_one_eq  [88]  (LowerBound.Chain.ChainDeterminant)
                    New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [86]  (LowerBound.Chain.ChainDeterminant)
                      New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [34]  (LowerBound.Chain.ChainDeterminant)
                        New.Data.exists_inner_chain_eq  [31]  (LowerBound.Chain.ChainDeterminant)
                          New.Data.exists_inner_weightedChain_eq  [16]  (LowerBound.Chain.ChainDeterminant)
                            New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (LowerBound.Chain.TriangleNorms)
            New.Data.exists_isTriangle  [70]  (LowerBound.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [31]  (LowerBound.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [46]  (LowerBound.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [43]  (LowerBound.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [29]  (LowerBound.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [19]  (Lattice.TwistedLattice)
            New.Data.triangleFirstLiftRallis_spec  [15]  (LowerBound.Chain.TriangleLifts)
          New.Data.indexLe_normalizedPoincare  [1059]  (UpperBound.NormalizedPoincare)
            New.Data.indexLe_of_mem_image_normalizedPoincare  [1054]  (UpperBound.NormalizedPoincare)
              New.Data.localSourceModule_spec  [975]  (UpperBound.Divisibility.LocalDivisibility)
                New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [631]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                  New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [627]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                    New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [590]  (AutomorphicForm.HeckeEdgeCoordinates)
                      New.FrobeniusCycle.elementary_divisors  [509]  (ElementaryDivisors.ElementaryDivisorTheorem)
                        New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction  [456]  (ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.edgeConditionData_spec  [294]  (ElementaryDivisors.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.defectAverage_spec  [110]  (ElementaryDivisors.AveragingMap)
                              New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [33]  (ElementaryDivisors.AveragingMap)
                                New.FrobeniusCycle.abs_weight_div_sub_defect_le  [32]  (ElementaryDivisors.AveragingMap)
                                  New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [19]  (ElementaryDivisors.FrobeniusFactors)
                              New.Average.invariantAverage_spec  [25]  (ElementaryDivisors.InvariantAverage)
                            New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (ElementaryDivisors.RootLemma)
                                New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (ElementaryDivisors.RootLemma)
                            New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [72]  (ElementaryDivisors.DefectCount)
                              New.FrobeniusCycle.defectSlabDegrees_spec  [35]  (ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [31]  (ElementaryDivisors.DefectCount)
                                  New.FrobeniusCycle.div_mem_defectCone_inter_degreeSlab  [15]  (ElementaryDivisors.DefectCount)
                              New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [22]  (ElementaryDivisors.DefectCount)
                                New.prod_mul_volume_real_inter_degreeSlab  [19]  (ElementaryDivisors.PieriCone)
                                  New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (ElementaryDivisors.PieriCone)
                          New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [55]  (ElementaryDivisors.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.sum_finrank_deepForms_le  [48]  (ElementaryDivisors.DeepForms)
                              New.FrobeniusCycle.le_deepFormMaxWeight_of_mem_deepForms  [41]  (ElementaryDivisors.DeepForms)
                          New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [18]  (ElementaryDivisors.ElementaryDivisorTheorem)
                New.Data.gaugeLe_compositeLift_at_N  [83]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                  New.Data.gluedDoubleLiftChainFactor_spec  [53]  (ThetaLift.Chain.LiftsAtLevelPrime)
                    New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [28]  (ThetaLift.LiftLawsModuloN)
                New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [66]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                  New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [62]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                    New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [52]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                      New.Data.IsWeakChainDatum.datumTransfer_spec  [32]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                        New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [15]  (JetEstimates.Divisibility.NeighborLiftValuation)
                New.Parameters.norm_jet_minorProd_le_of_charges  [66]  (JetEstimates.Divisibility.MinorJetDivisibility)
                  New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [56]  (JetEstimates.Divisibility.MinorJetDivisibility)
                    New.exists_congruenceDirectionInputs  [18]  (JetEstimates.Divisibility.NullFrames)
                New.Data.upIntegralExponent_spec  [17]  (UpperBound.Divisibility.LevelPrime.ColengthAtLevel)
                  New.Data.colengthDvd_comap_upOperator_pow  [16]  (AutomorphicForm.Levels.LevelPrimeColength)
                New.Data.le_divisibilityBound  [17]  (JetEstimates.Divisibility.JetExponent)
          New.Data.seesaw_identity  [483]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.gluedVacuumScale_seesawDatum_spec  [172]  (UpperBound.Seesaw.AdmissibleChainData)
              New.Data.gluedVacuumScale_spec  [163]  (UpperBound.Seesaw.AdmissibleChainData)
                New.Data.evaluatedDatumScale_spec  [159]  (UpperBound.Seesaw.AdmissibleChainData)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [142]  (UpperBound.Seesaw.AdmissibleChainData)
                    New.Seesaw.isAdmissibleEval_finEval  [121]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec  [29]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (ThetaLift.EdgePairs.NeighbourVacuum)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [143]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.lowerChainCutScale_spec  [101]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [70]  (UpperBound.Seesaw.UnfoldingStages)
              New.Data.exists_unfoldStage_eq_algFormCoeff  [24]  (UpperBound.Seesaw.UnfoldingStages)
                New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [22]  (UpperBound.Seesaw.UnfoldingStages)
                  _private.New.UpperBound.Seesaw.UnfoldingStages.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn  [16]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.exists_le_finrank_iSup_map_goodPoincare  [446]  (Spanning.EnoughForms)
            New.Data.isSpread_goodPoincare  [435]  (Spanning.SecondMoment.SpanningTheorem)
              New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [428]  (Spanning.SecondMoment.SpanningTheorem)
                New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [425]  (Spanning.SecondMoment.SpanningTheorem)
                  New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [424]  (Spanning.SecondMoment.MomentBounds.HilbertSchmidtBounds)
                    New.Filling.sum_secondMoment_le  [421]  (Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds)
                      New.Filling.secondMoment_fixer_isOpenElement_le  [387]  (Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds)
                        New.Filling.linkSecondMoment_isOpenElement_le  [384]  (Spanning.MainTerm.EnergyEstimate)
                          New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [342]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sieve  [99]  (Spanning.MainTerm.GlobalSieve)
                              New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieve)
                                    New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieve)
                              New.Filling.boundsDecay_prod  [26]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.sum_frequencies_le  [25]  (Spanning.MainTerm.GlobalSieve)
                                  New.sum_height_inv_cube_le  [19]  (Spanning.MainTerm.Frequencies)
                                    New.sum_weight_filter_denominator_eq_le  [17]  (Spanning.MainTerm.Frequencies)
                            New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [66]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [61]  (Spanning.MainTerm.SiegelTopBound)
                                New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [30]  (Spanning.MainTerm.SiegelTopBound)
                                  New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [24]  (Spanning.MainTerm.SiegelTopBound)
                                    New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [22]  (Spanning.MainTerm.GlobalToLocal)
                                New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (Spanning.MainTerm.SiegelTopBound)
                            New.Filling.IsFillingData.sieveSystem_vectorFixerOnPlaces  [44]  (Spanning.MainTerm.FiniteSieveSystem)
                            New.Filling.IsFillingData.vectorFixerOnPlaces_spec  [29]  (Spanning.MainTerm.FixedLines)
          New.Filling.enorm_amplitudeSum_mul_le  [368]  (PoincareMap.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [367]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [365]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                New.Filling.enorm_amplitudeSum_le_orbitBound_top  [204]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.Filling.enorm_integral_besselKernel_le  [184]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [181]  (PoincareMap.RemainingTerms.OpenCell.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [179]  (PoincareMap.RemainingTerms.OpenCell.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [171]  (PoincareMap.RemainingTerms.OpenCell.OpenCellPairing)
                          New.BesselSystem.openCellBound_spec  [127]  (PoincareMap.RemainingTerms.OpenCell.OpenCellBound)
                            New.BesselSystem.gramKernelBound_spec  [108]  (PoincareMap.RemainingTerms.OpenCell.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [83]  (PoincareMap.RemainingTerms.OpenCell.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [77]  (PoincareMap.RemainingTerms.OpenCell.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [68]  (PoincareMap.RemainingTerms.OpenCell.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [37]  (PoincareMap.RemainingTerms.OpenCell.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [33]  (PoincareMap.RemainingTerms.OpenCell.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [28]  (PoincareMap.RemainingTerms.OpenCell.MeanValue)
                New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le  [153]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.Filling.tsum_amplitudeMajorant_orbit_le  [133]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                    New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le  [130]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                      New.Filling.tsum_schurIntegral_le  [127]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                        New.Filling.schurProductMajorant_spec  [44]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                          New.Filling.HasCellRank.schurLocalMajorant_spec  [32]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                            New.RealPlace.volumeRatioMajorant_spec  [31]  (PoincareMap.RemainingTerms.Schur.OneRealPlace)
          New.Filling.sum_termSize_mul_le  [197]  (PoincareMap.RemainingTerms.Sum)
            New.Filling.sum_pairDiscriminant_inv_le  [185]  (PoincareMap.RemainingTerms.Count.Count)
              New.Filling.sum_pairDiscriminant_inv_le_tsum  [108]  (PoincareMap.RemainingTerms.Count.Count)
                New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le  [96]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                  New.Filling.IsFrameSet.encard_le  [90]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                    _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.Filling.IsFrameSet.encard_le_of_frameProducts_eq  [80]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                      New.Filling.IsFrameSet.encard_le_of_le_termLattice  [73]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                        New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [54]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                          New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq  [33]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                            New.Filling.IsFrameSet.encard_le_of_sharedVectors_eq  [20]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                              _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.Filling.exists_frameImage_mul_eq_of_sub_mem  [16]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
              New.Filling.sum_discriminant_inv_le  [68]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                New.Filling.sum_tsum_discWeightIfRowVanishes_le  [47]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                  New.Filling.tsum_index_saturatedLattice_le  [18]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [17]  (PoincareMap.RemainingTerms.Lattices.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [16]  (PoincareMap.RemainingTerms.Lattices.Discriminants)
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [195]  (PoincareMap.BesselFunctions.Periods.PositionGroup)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [191]  (PoincareMap.BesselFunctions.Periods.PositionGroup)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [168]  (PoincareMap.BesselFunctions.Periods.Periods)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [156]  (PoincareMap.BesselFunctions.Periods.Periods)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [153]  (PoincareMap.BesselFunctions.Periods.Periods)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [151]  (PoincareMap.BesselFunctions.Periods.Periods)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [108]  (PoincareMap.BesselFunctions.Periods.Periods)
                        New.DiscreteSeries.gaussianAmplitude_spec  [99]  (PoincareMap.BesselFunctions.Periods.GaussianShape)
                          New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp  [66]  (PoincareMap.BesselFunctions.Periods.GaussianShape)
                            New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp  [62]  (PoincareMap.BesselFunctions.Periods.GaussianShape)
                              New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp  [60]  (PoincareMap.BesselFunctions.Periods.OneMinor)
                                New.DiscreteSeries.det_one_add_proj_mul_eq_exp  [42]  (PoincareMap.BesselFunctions.Periods.MinorSecondOrder)
                                  New.DiscreteSeries.expMinorError_spec  [16]  (PoincareMap.BesselFunctions.Periods.MinorSecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (PoincareMap.BesselFunctions.Periods.MinorSecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec  [31]  (PoincareMap.BesselFunctions.Periods.Localization)
          New.Data.besselSystem  [168]  (PoincareMap.PoincareSeries.FillingData)
            New.Floors.cutBesselLocalCorrelation_spec  [137]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [27]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
                New.Floors.RealPlaceSizes.commonVectorBound_spec  [16]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [19]  (PoincareMap.LocalDensities.RealPlace.RealShells)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
          New.Data.hasAmplitudeBlocks_scaledPoincare  [82]  (PoincareMap.NearIsometry.SecondMomentNearIsometry)
            New.Data.poincare_eq_poincareMap_comp  [46]  (PoincareMap.PoincareSeries.SeriesPeriod)
              New.Data.poincareAt_besselPoint_besselForm  [45]  (PoincareMap.PoincareSeries.SeriesPeriod)
                New.Filling.Fits.integral_poincareSeries_eq_period_of_average  [43]  (PoincareMap.PoincareSeries.SeriesPeriod)
          New.Filling.nonempty_linkSplitting  [74]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
            New.Filling.minorNorm_sq_le_linkDiscSq_mul  [40]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
              New.Filling.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal  [21]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
                New.Filling.le_genIndex_det_of_le_meetNorm  [20]  (PoincareMap.Terms.Contributing.Climbing)
                  New.Filling.meetNorm_le_genIndex_det  [18]  (PoincareMap.Terms.Contributing.Climbing)
          New.Parameters.hasNormalForm_atRoot  [55]  (ThetaFunction.FormalGroup.ThetaProducts)
            New.CMLattice.exponentAtRoot_spec  [20]  (ThetaFunction.FormalGroup.Exponent)
          New.Data.instIsAdmissibleEFilling  [53]  (PoincareMap.PoincareSeries.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [22]  (PoincareMap.PoincareSeries.FillingAdmissible)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (PoincareMap.BesselFunctions.Periods.StationaryPosition)
          New.Data.span_short_integralRamified_eq_top  [49]  (UpperBound.NormalizedPoincare)
            New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [45]  (UpperBound.TheoremASpanning)
              New.Data.normSqAt_projectedPoincare_le  [39]  (UpperBound.ProjectedPoincareNorm)
                New.Data.weylNormSq_compositeLift_le  [32]  (UpperBound.Size.CompositeLiftSize)
                  New.Data.weylNormSq_restrictedChain_le  [31]  (UpperBound.Size.CompositeLiftSize)
          New.Filling.sqrt_secondMoment_compl_besselS_le  [48]  (PoincareMap.RemainingTerms.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (PoincareMap.RemainingTerms.SquareExpansion)
          New.Floors.Gauge.lintegral_le_of_shells  [47]  (PoincareMap.LocalDensities.Places.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [44]  (PoincareMap.LocalDensities.Places.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [38]  (PoincareMap.LocalDensities.Places.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [37]  (PoincareMap.LocalDensities.Places.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [31]  (PoincareMap.LocalDensities.Places.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [29]  (PoincareMap.LocalDensities.Places.OneFrame)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [43]  (PoincareMap.NearIsometry.SecondMomentNearIsometry)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [29]  (PoincareMap.SecondMoment.Moments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [25]  (PoincareMap.SecondMoment.Moments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [23]  (PoincareMap.SecondMoment.Moments)
                  New.Filling.re_sum_coeff_mul_trace_besselTranslate_le  [17]  (PoincareMap.SecondMoment.Moments)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [38]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
            New.Filling.rowDomains_spec  [21]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [36]  (ThetaFunction.Vacuum.StandardDataProducts)
          New.Data.besselAveragePoint_spec  [32]  (PoincareMap.PoincareSeries.FillingData)
            New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec  [25]  (PoincareMap.BesselFunctions.LargeFunction)
          New.Filling.pairDiscriminant_sq_le  [30]  (PoincareMap.RemainingTerms.Links.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (PoincareMap.RemainingTerms.Links.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (PoincareMap.RemainingTerms.Links.Gain)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [27]  (PoincareMap.LocalDensities.FinitePlaces.FiniteShells)
          New.Filling.exists_lifts_linkDiscSq_le  [26]  (PoincareMap.RemainingTerms.Links.LinkLattice)
          New.normalizedBesselAverage_spec  [23]  (PoincareMap.BesselFunctions.CutTailBound)
          New.Filling.exists_isFillingData  [22]  (PoincareMap.Terms.Setting.FillingLevel.FillingLevelData)
          New.Filling.card_reducedImage_besselU  [22]  (PoincareMap.Terms.Contributing.ReducedGroups)
            New.Filling.mem_reducedImage_besselU  [16]  (PoincareMap.Terms.Contributing.ReducedGroups)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [20]  (JetEstimates.Kernels.GaloisJetBounds)
            New.Parameters.norm_jet_translate_le  [17]  (JetEstimates.Kernels.GaloisJetBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (ThetaFunction.Vacuum.ShortVectors)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (JetEstimates.Vacuum.Divisibility)
          New.Filling.isBoxPartitionOfUnity_reducedIndicator  [17]  (PoincareMap.Terms.Cutoffs.Packing)
            New.Filling.IsResidueDomain.isBoxPartitionOfUnity  [16]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
              New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset  [15]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
          New.Data.IsChainDatum.expandedChainDatum_spec  [16]  (ThetaLift.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (PoincareMap.LocalDensities.Places.FrameDepth)
          New.Parameters.exists_isJetConjugation  [15]  (JetEstimates.Kernels.GaloisJetBounds)
      New.eventually_exists_data_scales  [125]  (OneSidedBound)
        New.eventually_exists_data  [124]  (NumberTheory.Fields.DataExistence.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [48]  (NumberTheory.Fields.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.Fields.DataExistence.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.Fields.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 10829（自身を含む）のうち、宣言 10 以上の枝 41 本に属するもの 8295、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2533。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 4408 | GoodTwists 1856、LowerBound 1390、Exchange 349、ThetaLift 322、JetEstimates 272 |
| `New.Data.indexLe_normalizedPoincare` | 1059 | ElementaryDivisors 528、NumberTheory 179、JetEstimates 108、AutomorphicForm 91、ThetaLift 77 |
| `New.Data.seesaw_identity` | 483 | ThetaLift 281、UpperBound 86、Lattice 68、AutomorphicForm 38、NumberTheory 9 |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | 446 | Spanning 376、PoincareMap 70 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 368 | PoincareMap 368 |
| `New.Filling.sum_termSize_mul_le` | 197 | PoincareMap 197 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | PoincareMap 195 |
| `New.Data.besselSystem` | 168 | PoincareMap 168 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | 82 | PoincareMap 82 |
| `New.Filling.nonempty_linkSplitting` | 74 | PoincareMap 74 |
| `New.Parameters.hasNormalForm_atRoot` | 55 | ThetaFunction 55 |
| `New.Data.instIsAdmissibleEFilling` | 53 | PoincareMap 49、Setting 2、NumberTheory 2 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | PoincareMap 52 |
| `New.Data.span_short_integralRamified_eq_top` | 49 | YoungDiagram 15、UpperBound 11、NumberTheory 11、ThetaLift 6、AutomorphicForm 5 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | PoincareMap 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | PoincareMap 47 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 43 | PoincareMap 41、Setting 2 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 38 | PoincareMap 38 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 36 | ThetaFunction 36 |
| `New.Data.besselAveragePoint_spec` | 32 | PoincareMap 32 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | PoincareMap 30 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 27 | PoincareMap 27 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 26 | PoincareMap 26 |
| `New.normalizedBesselAverage_spec` | 23 | PoincareMap 23 |
| `New.Filling.exists_isFillingData` | 22 | PoincareMap 22 |
| `New.Filling.card_reducedImage_besselU` | 22 | PoincareMap 22 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 20 | JetEstimates 20 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | ThetaFunction 20 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | JetEstimates 12、ThetaFunction 6 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 17 | PoincareMap 17 |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 16 | ThetaLift 16 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | PoincareMap 15 |
| `New.Parameters.exists_isJetConjugation` | 15 | ThetaFunction 10、JetEstimates 5 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 14 | PoincareMap 14 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` | 13 | PoincareMap 13 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | PoincareMap 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | PoincareMap 11 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 11 | ThetaFunction 11 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | PoincareMap 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | AutomorphicForm 9、Setting 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | PoincareMap 10 |
| （共有） | 2131 | PoincareMap 1230、NumberTheory 212、YoungDiagram 156、ThetaFunction 142、ThetaLift 133、AutomorphicForm 94 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3310 | New.Setting.FieldsAndPlaces |
| `New.Data` | inductive | 2800 | New.Setting.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2420 | New.Setting.FieldsAndPlaces |
| `New.Data.towerExp` | def | 2133 | New.Setting.AdmissibleData |
| `New.Data.E` | def | 2022 | New.Setting.AdmissibleData |
| `New.Data.instNumberFieldE` | thm | 1528 | New.Setting.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1516 | New.Setting.FieldsAndPlaces |
| `New.Filling` | inductive | 1396 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Data.instIsCMFieldE` | thm | 1074 | New.Setting.AdmissibleData |
| `New.Data.Φ` | def | 851 | New.Setting.AdmissibleData |
| `New.Data.m` | def | 838 | New.Setting.AdmissibleData |
| `New.Data.t` | def | 786 | New.Setting.AdmissibleData |
| `New.Filling.G` | def | 710 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Data.RowIndex` | def | 698 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Data.instFintypeRowIndex` | def | 679 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.E` | def | 643 | New.Setting.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 629 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.instWeilDataE` | def | 606 | New.NumberTheory.Fields.WeilData |
| `New.Parameters.d` | def | 551 | New.Setting.FieldsAndPlaces |
| `New.Data.n` | def | 544 | New.Setting.AdmissibleData |
| `New.DescentPair.toLevelPlaces` | def | 502 | New.ThetaLift.AuxiliaryPair |
| `New.Floors.PlaceData` | inductive | 491 | New.PoincareMap.LocalDensities.Places.PlaceData |
| `New.Filling.Classes` | def | 483 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Filling.ratMiddle` | def | 456 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.DescentPair` | inductive | 447 | New.ThetaLift.AuxiliaryPair |
| `New.Data.TameChar` | inductive | 408 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.Data.InitIndex` | def | 406 | New.Setting.LiftIndices |
| `New.Parameters.q₀` | def | 382 | New.Setting.FieldsAndPlaces |
| `New.Data.MFoldTwist` | inductive | 381 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.Filling.GFin` | def | 370 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 132 | 22 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift` | 124 | 93 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Data.gridRestrictionPoint_spec` | 112 | 34 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.leftSideSeriesScale_spec` | 108 | 58 | New.LowerBound.ComparisonOperator.FirstFactorBounds |
| `New.Data.heightLe_liftDeterminant_ratio` | 108 | 19 | New.LowerBound.ComparisonHeights.LiftVolumeHeight |
| `New.Data.heightLe_norm_normalizedPairLift_sq` | 106 | 17 | New.LowerBound.HeckeValues.LiftHeights |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 106 | 120 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 105 | 51 | New.GoodTwists.FitTwistsExist |
| `New.Data.localSourceModule_spec` | 104 | 15 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.norm_lastPathPeriod_le` | 101 | 34 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.LowerBound.ComparisonOperator.CarrierFormExchanges |
| `New.Data.IsChainDatum.expandedChainDatum_spec` | 99 | 20 | New.ThetaLift.ChainDatumExpansion |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.LowerBound.ComparisonOperator.GluingMaps |
| `New.Data.normSqAt_projectedPoincare_le` | 99 | 26 | New.UpperBound.ProjectedPoincareNorm |
| `New.Data.poincareAt_besselPoint_besselForm` | 97 | 56 | New.PoincareMap.PoincareSeries.SeriesPeriod |
| `New.star_inequality` | 96 | 15 | New.MainInequality |
| `New.Data.gaugeLe_compositeLift_at_N` | 94 | 25 | New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 93 | 66 | New.LowerBound.ComparisonOperator.ProductsSpan |
| `New.Data.integral_forms_long` | 93 | 20 | New.LowerBound.Twist.LongForms |
| `New.Data.filling` | 93 | 28 | New.PoincareMap.PoincareSeries.FillingData |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4988（Lib の閉包 16642 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 1033 |
| `Lib.Adelic` | 919 |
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


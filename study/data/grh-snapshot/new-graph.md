# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：27837。うち New（と Main・Statements）：11195
- New → New の辺：113057。New → Lib の辺：139767
- 輪（2 つ以上のノードの強連結成分）：47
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

順向きの辺 41174、逆向きの辺 13013（24.0%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 1 | 113 |
| UpperBound | 147 | 69 |
| LowerBound | 1393 | 55 |
| AutomorphicForm | 314 | 51 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 261 | 47 |
| JetEstimates | 182 | 45 |
| ThetaLift | 895 | 44 |
| NumberTheory | 780 | 43 |
| Setting | 261 | 42 |
| GoodTwists | 1862 | 34 |
| Spanning | 379 | 31 |
| Exchange | 352 | 31 |
| ThetaFunction | 514 | 29 |
| PoincareMap | 3178 | 22 |
| Criterion | 1 | 14 |
| Lattice | 188 | 10 |
| ElementaryDivisors | 476 | 5 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | MainInequality | UpperBound | LowerBound | AutomorphicForm | OneSidedBound | YoungDiagram | JetEstimates | ThetaLift | NumberTheory | Setting | GoodTwists | Spanning | Exchange | ThetaFunction | PoincareMap | Criterion | Lattice | ElementaryDivisors | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 15 | 6 | 17 |  | 14 |  | 5 | 15 | 51 | 1 | 1 |  |  | 2 |  | 8 |  |  |
| **UpperBound** |  |  |  | 480 |  | 862 | 15 | 474 | 527 | 2048 |  |  |  | 11 | 16 |  | 64 | 4 |  |
| **LowerBound** |  |  |  | 649 |  | 2780 | 16 | 1982 | 2516 | 8233 | 40 |  | 74 | 27 | 3 |  | 86 |  |  |
| **AutomorphicForm** |  |  |  |  |  | 554 |  |  | 571 | 2263 |  |  |  |  |  |  | 55 | 27 |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  | 13 | 65 |  |  |  |  |  | 1 |  |  | 2 |
| **YoungDiagram** |  |  |  |  |  |  |  |  | 111 | 1697 |  |  |  |  |  |  |  |  |  |
| **JetEstimates** |  |  |  | 23 |  | 119 |  | 207 | 351 | 1414 |  |  |  | 186 |  |  |  |  |  |
| **ThetaLift** |  |  | 1 | 387 |  | 1129 |  |  | 1293 | 3133 |  |  |  | 73 |  |  | 66 |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  |  | 5202 |  |  |  |  |  |  |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **GoodTwists** |  |  |  | 90 |  | 82 | 2 | 1020 | 948 | 3677 |  |  | 11 |  |  |  | 28 |  |  |
| **Spanning** |  |  |  | 54 |  | 75 |  |  | 20 | 166 |  |  |  | 1 | 2800 |  |  |  |  |
| **Exchange** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **ThetaFunction** |  |  |  |  |  |  |  |  | 234 | 1578 |  |  |  |  |  |  |  |  |  |
| **PoincareMap** |  |  |  | 177 |  | 443 |  | 1 | 124 | 1713 |  |  |  | 13 |  |  | 8 |  |  |
| **Criterion** |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |
| **Lattice** |  |  |  |  |  |  |  |  | 18 |  |  |  |  |  |  |  |  |  |  |
| **ElementaryDivisors** |  |  |  |  |  |  |  |  | 827 |  |  |  |  |  |  |  | 89 |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- GoodTwists、JetEstimates、LowerBound、PoincareMap、ThetaLift

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 8 | OneSidedBound |
| 7 | MainInequality |
| 6 | Spanning、UpperBound |
| 5 | GoodTwists、JetEstimates、LowerBound、PoincareMap、ThetaLift |
| 4 | AutomorphicForm |
| 3 | ElementaryDivisors |
| 2 | Criterion、Lattice、ThetaFunction、YoungDiagram |
| 1 | NumberTheory |
| 0 | Exchange、Setting、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 449 |
| 1 | 418 |
| 2 | 357 |
| 3 | 330 |
| 4 | 349 |
| 5 | 312 |
| 6 | 250 |
| 7 | 213 |
| 8 | 216 |
| 9 | 177 |
| 10 | 132 |
| 11 | 117 |
| 12 | 97 |
| 13 | 104 |
| 14 | 114 |
| 15 | 99 |
| 16 | 102 |
| 17 | 84 |
| 18 | 75 |
| 19 | 96 |
| 20 | 107 |
| 21 | 104 |
| 22 | 99 |
| 23 | 121 |
| 24 | 126 |
| 25 | 129 |
| 26 | 106 |
| 27 | 107 |
| 28 | 162 |
| 29 | 165 |
| 30 | 144 |
| 31 | 170 |
| 32 | 151 |
| 33 | 131 |
| 34 | 104 |
| 35 | 66 |
| 36 | 80 |
| 37 | 78 |
| 38 | 103 |
| 39 | 109 |
| 40 | 133 |
| 41 | 123 |
| 42 | 165 |
| 43 | 186 |
| 44 | 158 |
| 45 | 160 |
| 46 | 161 |
| 47 | 168 |
| 48 | 174 |
| 49 | 171 |
| 50 | 167 |
| 51 | 172 |
| 52 | 149 |
| 53 | 159 |
| 54 | 156 |
| 55 | 151 |
| 56 | 132 |
| 57 | 92 |
| 58 | 97 |
| 59 | 99 |
| 60 | 93 |
| 61 | 67 |
| 62 | 82 |
| 63 | 80 |
| 64 | 75 |
| 65 | 72 |
| 66 | 71 |
| 67 | 56 |
| 68 | 49 |
| 69 | 44 |
| 70 | 47 |
| 71 | 38 |
| 72 | 28 |
| 73 | 50 |
| 74 | 88 |
| 75 | 101 |
| 76 | 85 |
| 77 | 70 |
| 78 | 57 |
| 79 | 55 |
| 80 | 60 |
| 81 | 55 |
| 82 | 51 |
| 83 | 39 |
| 84 | 34 |
| 85 | 23 |
| 86 | 16 |
| 87 | 10 |
| 88 | 10 |
| 89 | 11 |
| 90 | 10 |
| 91 | 10 |
| 92 | 11 |
| 93 | 13 |
| 94 | 10 |
| 95 | 5 |
| 96 | 5 |
| 97 | 7 |
| 98 | 7 |
| 99 | 6 |
| 100 | 5 |
| 101 | 9 |
| 102 | 8 |
| 103 | 8 |
| 104 | 5 |
| 105 | 4 |
| 106 | 8 |
| 107 | 4 |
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

高さの上位（New）：

- 117：`New.grh`（New.OneSidedBound）
- 116：`New.eventually_primeRemainder_le_rpow`（New.OneSidedBound）
- 115：`New.eventually_primeRemainder_natCast_le`（New.OneSidedBound）
- 114：`New.Data.primeRemainder_le`（New.OneSidedBound）
- 113：`New.star_inequality`（New.MainInequality）
- 112：`New.Data.integral_forms_long_of_signedIndexAtLe`（New.LowerBound.Twist.LongForms）
- 111：`New.Data.heightLe_liftDeterminant_ratio`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.isComparisonOperator_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 110：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.LowerBound.Twist.LongForms）
- 109：`New.Data.heckeValueProd_div_eq`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.inner_goodLift_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 109：`New.Data.span_short_lifts_eq_top`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 109：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 108：`New.Data.adjoint_glue_goodLift`（New.LowerBound.ComparisonHeights.LiftVolumeHeight）
- 108：`New.Rows.norm_twistFactor_sq_eq`（New.LowerBound.ComparisonOperator.GluingMaps）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [11195]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [11173]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [11157]  (OneSidedBound)
      New.Data.primeRemainder_le  [10917]  (OneSidedBound)
        New.star_inequality  [10846]  (MainInequality)
          New.Data.integral_forms_long_of_signedIndexAtLe  [4406]  (LowerBound.Twist.LongForms)
            New.exists_isRegularFamily  [1888]  (GoodTwists.FitTwistsExist)
              New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1874]  (GoodTwists.FitTwistsExist)
                New.Selmer.denominatorLe_clearingBound  [1127]  (GoodTwists.FirstOrder.DenominatorBound)
                  New.Selmer.exists_operator_det_clearingBound  [1126]  (GoodTwists.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1118]  (GoodTwists.FirstOrder.DenominatorBound)
                      New.Selmer.exists_linearMap_eq_smul_mem_integralForm  [1109]  (GoodTwists.FirstOrder.DenominatorBound)
                        New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm  [1049]  (GoodTwists.FirstOrder.DenominatorBound)
                          New.Selmer.exists_isCommonRibetElement_ellVal_le  [747]  (GoodTwists.FirstOrder.DenominatorBound)
                            New.Selmer.ribet_columns  [746]  (GoodTwists.FirstOrder.RibetElement)
                              New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [531]  (GoodTwists.FirstOrder.TraceRelations)
                                New.Selmer.summand_defect_le_at_place  [523]  (GoodTwists.LocalLoss.CrystallineDefect)
                                  New.Selmer.normLength_dualDefect_le_of_isSummandClass  [521]  (GoodTwists.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [167]  (GoodTwists.LocalLoss.CrystallineCocycles)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [65]  (GoodTwists.Lifting.CutLatticeBounds)
                                        New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [31]  (GoodTwists.Lifting.CutLatticeBounds)
                                          New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap  [28]  (GoodTwists.Lifting.CutLatticeBounds)
                                            New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [25]  (GoodTwists.Lifting.CutLatticeBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [22]  (GoodTwists.Lifting.LongGap)
                                                New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap  [16]  (GoodTwists.Lifting.LongGap)
                                        New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut  [15]  (GoodTwists.Lifting.CutLatticeBounds)
                                      New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [56]  (GoodTwists.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [53]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                          New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [50]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [41]  (GoodTwists.Lifting.FewLowJumps)
                                              New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [33]  (GoodTwists.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [32]  (GoodTwists.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (GoodTwists.Lifting.FewLowJumps)
                                    New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [46]  (GoodTwists.LocalLoss.CrystallineDefect)
                                      New.Lift.hasCupExponent_of_isTameType  [44]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                    New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [37]  (GoodTwists.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [24]  (GoodTwists.Lifting.SafeMoves)
                                    New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (GoodTwists.Lifting.SidePoints)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (GoodTwists.Lifting.SidePoints)
                              New.Selmer.exists_isCommonRibetElement_addVal_le  [129]  (GoodTwists.FirstOrder.RibetLemma)
                                New.Selmer.nonempty_characterRows  [31]  (GoodTwists.FirstOrder.RibetMatrices)
                                New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [26]  (GoodTwists.FirstOrder.RibetLemma)
                                  New.Selmer.exists_ribet_element_of_tied_rows  [15]  (GoodTwists.FirstOrder.RibetMethod)
                              New.Selmer.mainLatticeSelmerBound_spec  [18]  (GoodTwists.FirstOrder.RibetElement)
                          New.Selmer.exists_taylorWilesPlaces_hasRootChain  [138]  (GoodTwists.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isPrimeTriangle  [119]  (GoodTwists.FirstOrder.TrianglePrimes)
                              New.Selmer.exists_isPrimeTriangle_on_testPoints  [118]  (GoodTwists.FirstOrder.TrianglePrimes)
                                New.Selmer.exists_isPrimeTriangle_on_testPoints_exact  [116]  (GoodTwists.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_forall_mayFollow  [28]  (GoodTwists.FirstOrder.TrianglePrimes)
                                    New.Selmer.TriangleEntry.exists_mayFollow  [22]  (GoodTwists.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow  [15]  (GoodTwists.FirstOrder.TrianglePrimes)
                            New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt  [17]  (GoodTwists.FirstOrder.DenominatorBound)
                          New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm  [133]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                            New.Patching.BaseLevel.tiedTopCoefficient_spec  [120]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm  [117]  (GoodTwists.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family_of_higman  [104]  (GoodTwists.FirstOrder.AuxiliaryNormFamily)
                                  New.Patching.BaseLevel.deformedNormFamily_spec  [64]  (GoodTwists.FirstOrder.AuxiliaryNormFamily)
                                    New.Patching.BaseLevel.tameTraceDerivative_spec  [47]  (GoodTwists.FirstOrder.AuxiliaryNormFamily)
                        New.Selmer.baseLevelOfLabels_spec  [25]  (GoodTwists.GaloisRepresentations.BaseLevelOfLabel)
                New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [536]  (GoodTwists.FitTwistsExist)
                  New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [534]  (GoodTwists.Selmer.TwistingTheorem)
                    New.Selmer.exists_anticyclotomic_twist  [375]  (GoodTwists.Selmer.GeneralTheorem)
                      New.Selmer.exists_twistPolynomials  [293]  (GoodTwists.Selmer.Line)
                        New.Selmer.exists_isTiedPrimes_length_le_with_bound  [139]  (GoodTwists.Selmer.Descent)
                          New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [117]  (GoodTwists.Selmer.Descent)
                            New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [90]  (GoodTwists.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [82]  (GoodTwists.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (GoodTwists.Selmer.Mirror)
                                  New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (GoodTwists.Selmer.Mirror)
                        New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [116]  (GoodTwists.Selmer.Line)
                          New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [41]  (GoodTwists.Selmer.Line)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [36]  (GoodTwists.Selmer.Line)
                              New.Selmer.exists_sharp_polynomial  [31]  (GoodTwists.Selmer.OneSystem)
                          New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [32]  (GoodTwists.Selmer.StickelbergerLine)
                          New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [17]  (GoodTwists.Selmer.Untied)
                            New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [16]  (GoodTwists.Selmer.Untied)
                      New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [35]  (GoodTwists.Selmer.GeneralTheorem)
                        New.Selmer.exists_evaluationRootCutoff  [33]  (GoodTwists.Selmer.RootsOfUnity)
                          New.Selmer.evaluationRoots_spec_of_primitiveRoot  [21]  (GoodTwists.Selmer.RootsOfUnity)
                            New.Selmer.exists_orderedEvaluationRoots  [20]  (GoodTwists.Selmer.RootsOfUnity)
                              New.Selmer.exists_updateCoordinate_le  [19]  (GoodTwists.Selmer.RootsOfUnity)
                      New.Selmer.TwistPolynomials.isSmallTwist_twist  [16]  (GoodTwists.Selmer.GeneralTheorem)
                    New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [59]  (GoodTwists.Selmer.LValueSystems)
                      New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [56]  (GoodTwists.Selmer.LValueSystems)
                        New.Data.CriticalPair.criticalTwistMeasure_spec  [27]  (GoodTwists.Selmer.ClassSums)
                    New.Selmer.exists_selmerData_isTorsionLevel  [26]  (GoodTwists.Selmer.TwistingTheorem)
                      New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [25]  (GoodTwists.Selmer.MainSummands)
                New.Selmer.mainSummandRep_spec  [26]  (GoodTwists.GaloisRepresentations.RowsFromEigensystems)
                  New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (GoodTwists.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike  [21]  (GoodTwists.GaloisRepresentations.RowsAndColumnsFromLabels)
            New.Data.heightLe_liftDeterminant_ratio  [949]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
              New.Data.heightLe_inv_heckeValueProd_div  [345]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                New.Data.heightLe_inv_ratio  [333]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                  New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift  [297]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                    New.Data.sharpnessVacuumScale_spec  [242]  (JetEstimates.Sharpness.BoundAttained)
                      New.Data.leastValLE_twelve  [184]  (JetEstimates.Sharpness.Cases)
                        New.CMLattice.leastValLE_six_of_isCouplingFamily  [51]  (ThetaFunction.FormalGroup.Couplings)
                          New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [46]  (ThetaFunction.FormalGroup.Couplings)
                            New.IsCouplingFamily.norm_coeff_pairExponent  [29]  (ThetaFunction.FormalGroup.Couplings)
                              New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (ThetaFunction.FormalGroup.Couplings)
                        New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (JetEstimates.Sharpness.Cases)
                          New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (JetEstimates.Sharpness.Cases)
                        New.CMLattice.leastValLE_of_unit_coefficients  [26]  (ThetaFunction.FormalGroup.LeastValuation)
                          New.CMLattice.katz_divisibility_bound  [19]  (ThetaFunction.FormalGroup.OneCurve)
                      New.Data.exists_le_norm_coeff_indicatorDatum  [17]  (JetEstimates.Sharpness.BoundAttained)
                      New.Data.levelFrame_spec  [17]  (ThetaFunction.Vacuum.ShortVectors)
                    New.Data.monomialKernelTestForm_spec  [22]  (LowerBound.HeckeValues.HeckeRatioHeightBounds)
                  New.Data.heightLe_norm_normalizedPairLift_sq  [22]  (LowerBound.HeckeValues.LiftHeights)
                    New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize  [17]  (ThetaLift.HeckeValues.PairLiftConjugateNorm)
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
              _private.New.LowerBound.ComparisonHeights.LiftVolumeHeight.0.New.Data.heightLe_det_liftCompression_div  [23]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [16]  (LowerBound.ComparisonHeights.LiftVolumeHeight)
              New.Rows.DividedSplitting.exists_isGlued  [18]  (LowerBound.ComparisonOperator.GluedLattices)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [525]  (LowerBound.Twist.LongForms)
              New.Data.span_short_lifts_eq_top  [164]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [64]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [16]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.flatRestriction_range_eq_top  [63]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [62]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [61]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [50]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [49]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [35]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.norm_realConv_translatedCoeff_le  [28]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.norm_poincare_period_sub_le  [21]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
              New.Data.exists_transfersPeriods_first_last  [132]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_of_turn  [107]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                  New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                  New.Data.Corner.IsTurn.isPathDatum_turned  [30]  (LowerBound.AuxiliaryForms.Turns)
                New.Data.firstLastPathDatum_spec  [21]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.isBranchingPairing_lastPathBranching  [17]  (LowerBound.AuxiliaryForms.LastPath)
            New.Exchange.exchange_identity  [282]  (Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [277]  (Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [87]  (Exchange.TheoremForPartners)
                  New.Exchange.exists_standardExchangeAt_of_even_rank  [78]  (Exchange.TheoremForPartners)
                    New.Exchange.exists_standardExchangeAt_sum_of_realSlice  [59]  (Exchange.RealVectors)
                New.Exchange.standardExchangeAt_of_periodIdentity  [56]  (Exchange.LargeTriple)
                  New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity  [45]  (Exchange.LargeTriple)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [19]  (Exchange.NegativeIndices)
                      New.Exchange.exists_isometry_fock_functional_eq_zero  [15]  (Exchange.NegativeIndices)
                New.Exchange.exists_normalizedEqualRankPeriod_eq_const  [45]  (Exchange.TheoremForPartners)
                  New.Exchange.exists_cone_scaling_ramifiedThetaIntegral  [24]  (Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [15]  (Exchange.ConeImage)
                  New.Exchange.exists_positive_normalizedEqualRankPeriod_const  [16]  (Exchange.TheoremForPartners)
                New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference  [23]  (Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [95]  (LowerBound.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [89]  (LowerBound.Twist.LongForms)
                New.Data.exists_div_chainDeterminant_one_eq  [88]  (LowerBound.Chain.ChainDeterminant)
                  New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [86]  (LowerBound.Chain.ChainDeterminant)
                    New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [34]  (LowerBound.Chain.ChainDeterminant)
                      New.Data.exists_inner_chain_eq  [31]  (LowerBound.Chain.ChainDeterminant)
                        New.Data.exists_inner_weightedChain_eq  [16]  (LowerBound.Chain.ChainDeterminant)
                          New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (LowerBound.Chain.TriangleNorms)
            New.Data.exists_isTriangle  [70]  (LowerBound.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [31]  (LowerBound.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [48]  (LowerBound.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [43]  (LowerBound.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [29]  (LowerBound.Exchange.OneSquare)
            New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale  [29]  (Exchange.ExplicitMatching.DefiniteExchange)
              New.Exchange.exists_twistedClassSum_comparison  [25]  (Exchange.ExplicitMatching.DefiniteExchange)
                New.Exchange.standardFrameDeterminantPoly_classSum  [23]  (Exchange.ExplicitMatching.DefiniteExchange)
                  New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval  [17]  (Exchange.ExplicitMatching.DefiniteExchange)
            New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.HeckeValues.CharacterLiftNorm)
            New.Data.triangleFirstLiftRallis_spec  [15]  (LowerBound.Chain.TriangleLifts)
            New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe  [15]  (Lattice.TwistedLattice)
          New.Data.localSourceModule_spec  [950]  (UpperBound.Divisibility.LocalDivisibility)
            New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [611]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
              New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [607]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [570]  (AutomorphicForm.HeckeEdgeCoordinates)
                  New.FrobeniusCycle.elementary_divisors  [491]  (ElementaryDivisors.ElementaryDivisorTheorem)
                    New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator  [472]  (ElementaryDivisors.ElementaryDivisorTheorem)
                      New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction  [439]  (ElementaryDivisors.ElementaryDivisorTheorem)
                        New.FrobeniusCycle.exists_edgeConditionData  [327]  (ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.defectAverage_spec  [106]  (ElementaryDivisors.AveragingMap)
                            New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [29]  (ElementaryDivisors.AveragingMap)
                              New.FrobeniusCycle.abs_weight_div_sub_defect_le  [28]  (ElementaryDivisors.AveragingMap)
                                New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [19]  (ElementaryDivisors.FrobeniusFactors)
                            New.Average.invariantAverage_spec  [25]  (ElementaryDivisors.InvariantAverage)
                          New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (ElementaryDivisors.RootLemma)
                            New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (ElementaryDivisors.RootLemma)
                          New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [66]  (ElementaryDivisors.DefectCount)
                            New.FrobeniusCycle.exists_defectSlabDegrees  [31]  (ElementaryDivisors.DefectLatticePoints)
                              New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [27]  (ElementaryDivisors.DefectLatticePoints)
                            New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [22]  (ElementaryDivisors.DefectCount)
                              New.prod_mul_volume_real_inter_degreeSlab  [19]  (ElementaryDivisors.PieriCone)
                                New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (ElementaryDivisors.PieriCone)
                        New.FrobeniusCycle.exists_basis_det_dvd  [54]  (ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.sum_finrank_deepForms_le  [48]  (ElementaryDivisors.DeepForms)
                            New.FrobeniusCycle.exists_monomialWeight_ge_of_mem_deepForms  [41]  (ElementaryDivisors.DeepForms)
                        New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (ElementaryDivisors.ElementaryDivisorTheorem)
            New.Data.gaugeLe_compositeLift_at_N  [84]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
              New.Data.gluedDoubleLiftChainFactor_spec  [53]  (ThetaLift.Chain.LiftsAtLevelPrime)
                New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [28]  (ThetaLift.LiftLawsModuloN)
            New.Parameters.norm_schurJet_jetSeries_le_of_charges  [69]  (JetEstimates.Vacuum.Divisibility)
              New.Parameters.norm_jet_minorProd_le_of_charges  [61]  (JetEstimates.Divisibility.MinorJetDivisibility)
                New.exists_congruenceDirectionInputs  [34]  (JetEstimates.Divisibility.NullFrames)
            New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [65]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
              New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [61]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [51]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                  New.Data.IsWeakChainDatum.datumTransfer_spec  [31]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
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
          New.Data.exists_le_finrank_iSup_map_goodPoincare  [452]  (Spanning.EnoughForms)
            New.Data.isSpread_goodPoincare  [443]  (Spanning.SecondMoment.SpanningTheorem)
              New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [436]  (Spanning.SecondMoment.SpanningTheorem)
                New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [433]  (Spanning.SecondMoment.SpanningTheorem)
                  New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [431]  (Spanning.SecondMoment.MomentBounds.HilbertSchmidtBounds)
                    New.Filling.sum_secondMoment_le  [428]  (Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds)
                      _private.New.Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds.0.New.Filling.sum_secondMoment_le_div  [426]  (Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds)
                        New.Filling.secondMoment_fixer_isOpenElement_le  [391]  (Spanning.SecondMoment.MomentBounds.AmplitudeSecondMomentBounds)
                          New.Filling.linkSecondMoment_isOpenElement_le  [388]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [346]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.sieve  [103]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieve)
                                    New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieve)
                                      New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieve)
                                _private.New.Spanning.MainTerm.GlobalSieve.0.New.Filling.boundsDecay_prod_of_frequencyScaleBound_le  [27]  (Spanning.MainTerm.GlobalSieve)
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
          New.Filling.enorm_amplitudeSum_mul_le  [369]  (PoincareMap.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [368]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [366]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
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
                New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le  [154]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.Filling.tsum_amplitudeMajorant_orbit_le  [134]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                    New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le  [131]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                      New.Filling.tsum_schurIntegral_le  [128]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                        New.Filling.schurProductMajorant_spec  [45]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                          New.Filling.HasCellRank.schurLocalMajorant_spec  [33]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                            New.Filling.schurLocalMajorant_spec_of_mem_frameBox  [32]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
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
          New.Data.instIsAdmissibleEFilling  [54]  (PoincareMap.PoincareSeries.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [23]  (PoincareMap.PoincareSeries.FillingAdmissible)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (PoincareMap.BesselFunctions.Periods.StationaryPosition)
          New.Floors.Gauge.lintegral_le_of_shells  [47]  (PoincareMap.LocalDensities.Places.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [44]  (PoincareMap.LocalDensities.Places.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [38]  (PoincareMap.LocalDensities.Places.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [37]  (PoincareMap.LocalDensities.Places.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [31]  (PoincareMap.LocalDensities.Places.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [29]  (PoincareMap.LocalDensities.Places.OneFrame)
          _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt  [45]  (PoincareMap.RemainingTerms.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (PoincareMap.RemainingTerms.SquareExpansion)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [43]  (PoincareMap.NearIsometry.SecondMomentNearIsometry)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [29]  (PoincareMap.SecondMoment.Moments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [25]  (PoincareMap.SecondMoment.Moments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [23]  (PoincareMap.SecondMoment.Moments)
                  New.Filling.re_sum_coeff_mul_trace_besselTranslate_le  [17]  (PoincareMap.SecondMoment.Moments)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [38]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
            New.Filling.rowDomains_spec  [21]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [36]  (ThetaFunction.Vacuum.StandardDataProducts)
          New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [34]  (UpperBound.TheoremASpanning)
            New.Data.normSqAt_projectedPoincare_le  [28]  (UpperBound.ProjectedPoincareNorm)
              New.Data.weylNormSq_compositeLift_le  [21]  (UpperBound.Size.CompositeLiftSize)
                New.Data.weylNormSq_restrictedChain_le  [20]  (UpperBound.Size.CompositeLiftSize)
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
          New.Parameters.pairedOrbitLength_spec  [20]  (ThetaFunction.Vacuum.ShortVectors)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [18]  (JetEstimates.Kernels.GaloisJetBounds)
            New.Parameters.norm_jet_translate_le  [16]  (JetEstimates.Kernels.GaloisJetBounds)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (JetEstimates.Vacuum.Divisibility)
          New.Filling.isBoxPartitionOfUnity_reducedIndicator  [17]  (PoincareMap.Terms.Cutoffs.Packing)
            New.Filling.IsResidueDomain.isBoxPartitionOfUnity  [16]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
              New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset  [15]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
          New.Data.signedIndexAtLe_projectedPoincare  [17]  (UpperBound.ProjectedPoincareIndex)
          New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq  [16]  (ThetaLift.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (PoincareMap.LocalDensities.Places.FrameDepth)
      New.eventually_exists_data_scales  [125]  (OneSidedBound)
        New.eventually_exists_data  [124]  (NumberTheory.Fields.DataExistence.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [48]  (NumberTheory.Fields.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.Fields.DataExistence.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.Fields.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 10846（自身を含む）のうち、宣言 10 以上の枝 43 本に属するもの 8195、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2650。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long_of_signedIndexAtLe` | 4406 | GoodTwists 1861、LowerBound 1387、ThetaLift 363、Exchange 352、ThetaFunction 151 |
| `New.Data.localSourceModule_spec` | 950 | ElementaryDivisors 476、NumberTheory 145、JetEstimates 88、ThetaLift 79、AutomorphicForm 79 |
| `New.Data.seesaw_identity` | 483 | ThetaLift 281、UpperBound 86、Lattice 68、AutomorphicForm 38、NumberTheory 9 |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | 452 | Spanning 379、PoincareMap 73 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 369 | PoincareMap 369 |
| `New.Filling.sum_termSize_mul_le` | 197 | PoincareMap 197 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | PoincareMap 195 |
| `New.Data.besselSystem` | 168 | PoincareMap 168 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | 82 | PoincareMap 82 |
| `New.Filling.nonempty_linkSplitting` | 74 | PoincareMap 74 |
| `New.Parameters.hasNormalForm_atRoot` | 55 | ThetaFunction 55 |
| `New.Data.instIsAdmissibleEFilling` | 54 | PoincareMap 50、Setting 2、NumberTheory 2 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | PoincareMap 52 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | PoincareMap 47 |
| `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt` | 45 | PoincareMap 45 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 43 | PoincareMap 41、Setting 2 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 38 | PoincareMap 38 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 36 | ThetaFunction 36 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 34 | UpperBound 9、ThetaLift 8、YoungDiagram 8、AutomorphicForm 5、NumberTheory 3 |
| `New.Data.besselAveragePoint_spec` | 32 | PoincareMap 32 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | PoincareMap 30 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 27 | PoincareMap 27 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 26 | PoincareMap 26 |
| `New.normalizedBesselAverage_spec` | 23 | PoincareMap 23 |
| `New.Filling.exists_isFillingData` | 22 | PoincareMap 22 |
| `New.Filling.card_reducedImage_besselU` | 22 | PoincareMap 22 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | ThetaFunction 20 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 18 | ThetaFunction 10、JetEstimates 8 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | ThetaFunction 15、JetEstimates 3 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 17 | PoincareMap 17 |
| `New.Data.signedIndexAtLe_projectedPoincare` | 17 | Lattice 11、UpperBound 4、ThetaLift 1、AutomorphicForm 1 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` | 16 | ThetaLift 16 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | PoincareMap 15 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 14 | PoincareMap 14 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` | 13 | PoincareMap 13 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | PoincareMap 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | PoincareMap 11 |
| `New.Parameters.exists_isJetConjugation` | 11 | ThetaFunction 11 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 11 | ThetaFunction 11 |
| `New.Data.compositeLiftLogError_le_errorUnit` | 10 | NumberTheory 6、UpperBound 4 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | PoincareMap 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | AutomorphicForm 9、Setting 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | PoincareMap 10 |
| （共有） | 2234 | PoincareMap 1232、NumberTheory 260、YoungDiagram 162、ThetaFunction 154、ThetaLift 135、AutomorphicForm 110 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3324 | New.Setting.FieldsAndPlaces |
| `New.Data` | inductive | 2822 | New.Setting.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2418 | New.Setting.FieldsAndPlaces |
| `New.Data.towerExp` | def | 2141 | New.Setting.AdmissibleData |
| `New.Data.E` | def | 2028 | New.Setting.AdmissibleData |
| `New.Data.instNumberFieldE` | thm | 1533 | New.Setting.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1514 | New.Setting.FieldsAndPlaces |
| `New.Filling` | inductive | 1405 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Data.instIsCMFieldE` | thm | 1077 | New.Setting.AdmissibleData |
| `New.Data.m` | def | 852 | New.Setting.AdmissibleData |
| `New.Data.Φ` | def | 851 | New.Setting.AdmissibleData |
| `New.Data.t` | def | 783 | New.Setting.AdmissibleData |
| `New.Filling.G` | def | 713 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Data.RowIndex` | def | 696 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Data.instFintypeRowIndex` | def | 677 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.E` | def | 637 | New.Setting.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 627 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.instWeilDataE` | def | 605 | New.NumberTheory.Fields.WeilData |
| `New.Data.n` | def | 558 | New.Setting.AdmissibleData |
| `New.Parameters.d` | def | 537 | New.Setting.FieldsAndPlaces |
| `New.DescentPair.toLevelPlaces` | def | 500 | New.ThetaLift.AuxiliaryPair |
| `New.Floors.PlaceData` | inductive | 491 | New.PoincareMap.LocalDensities.Places.PlaceData |
| `New.Filling.Classes` | def | 483 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Filling.ratMiddle` | def | 457 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.DescentPair` | inductive | 446 | New.ThetaLift.AuxiliaryPair |
| `New.Data.InitIndex` | def | 414 | New.Setting.LiftIndices |
| `New.Data.TameChar` | inductive | 412 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.Data.MFoldTwist` | inductive | 377 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.Filling.GFin` | def | 370 | New.PoincareMap.Terms.Setting.FillingDataAndTerms |
| `New.Parameters.q₀` | def | 369 | New.Setting.FieldsAndPlaces |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.star_inequality` | 135 | 15 | New.MainInequality |
| `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift` | 124 | 93 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Data.heightLe_inv_ratio` | 119 | 22 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Data.leftSideSeriesScale_spec` | 108 | 58 | New.LowerBound.ComparisonOperator.FirstFactorBounds |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 107 | 51 | New.GoodTwists.FitTwistsExist |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 106 | 120 | New.LowerBound.HeckeValues.HeckeRatioHeightBounds |
| `New.Data.localSourceModule_spec` | 105 | 15 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.gridRestrictionPoint_spec` | 104 | 34 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.norm_lastPathPeriod_le` | 101 | 34 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 100 | 46 | New.LowerBound.ComparisonOperator.CarrierFormExchanges |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.LowerBound.ComparisonOperator.GluingMaps |
| `New.Data.poincareAt_besselPoint_besselForm` | 97 | 56 | New.PoincareMap.PoincareSeries.SeriesPeriod |
| `New.Data.lastPathPeriodDenominator_spec` | 96 | 35 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Data.gaugeLe_compositeLift_at_N` | 94 | 25 | New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 93 | 66 | New.LowerBound.ComparisonOperator.ProductsSpan |
| `New.Data.filling` | 93 | 28 | New.PoincareMap.PoincareSeries.FillingData |
| `New.Selmer.ribet_columns` | 92 | 53 | New.GoodTwists.FirstOrder.RibetElement |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 91 | 94 | New.LowerBound.ComparisonOperator.CarrierFormExchanges |
| `New.Data.instIsAdmissibleEFilling` | 91 | 30 | New.PoincareMap.PoincareSeries.FillingAdmissible |
| `New.Data.sqrt_weylNormSq_lastPathKernel_le` | 89 | 34 | New.LowerBound.AuxiliaryForms.SpanningForms |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4987（Lib の閉包 16642 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 1033 |
| `Lib.Adelic` | 920 |
| `Lib.General` | 912 |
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


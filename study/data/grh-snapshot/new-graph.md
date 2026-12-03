# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：28453。うち New（と Main・Statements）：11804
- New → New の辺：116000。New → Lib の辺：145214
- 輪（2 つ以上のノードの強連結成分）：47
    - 18 ノード：`New.Exchange.IntegralFrame`、`New.Exchange.IntegralFrame.BlockRelations`、`New.Exchange.IntegralFrame.BlockRelations.dualK_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.dualL_mul_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_L`、`New.Exchange.IntegralFrame.BlockRelations.isIntMatrix_dualK` …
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

順向きの辺 42058、逆向きの辺 10922（20.6%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 8 | 72 |
| BesselPoincare | 94 | 65 |
| UpperBound | 235 | 64 |
| LowerBound | 1518 | 57 |
| AutomorphicForm | 404 | 51 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 329 | 46 |
| ThetaLift | 991 | 44 |
| Setting | 276 | 43 |
| ThetaFunction | 453 | 37 |
| PoincareMap | 3098 | 27 |
| NumberTheory | 960 | 27 |
| Exchange | 489 | 27 |
| GoodTwists | 1791 | 25 |
| Criterion | 1 | 14 |
| ProductFormula | 58 | 9 |
| JetEstimates | 159 | 8 |
| HeckeColength | 358 | 5 |
| DiscreteSeries | 323 | 3 |
| LinearAlgebra | 248 | 2 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | MainInequality | BesselPoincare | UpperBound | LowerBound | AutomorphicForm | OneSidedBound | YoungDiagram | ThetaLift | Setting | ThetaFunction | PoincareMap | NumberTheory | Exchange | GoodTwists | Criterion | ProductFormula | JetEstimates | HeckeColength | DiscreteSeries | LinearAlgebra | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 29 | 18 | 6 | 56 |  | 49 | 6 | 123 |  | 56 | 26 |  |  |  | 11 |  |  |  | 6 |  |
| **BesselPoincare** |  |  |  |  | 129 |  | 329 |  | 1555 |  | 481 | 93 |  |  |  |  |  |  | 2 | 1 |  |
| **UpperBound** |  |  |  |  | 627 |  | 1019 | 500 | 2739 | 30 |  | 704 |  |  |  | 147 | 22 | 4 |  | 38 |  |
| **LowerBound** |  |  |  |  | 875 |  | 2927 | 2533 | 10931 | 29 |  | 3290 | 134 | 536 |  | 73 | 12 |  | 5 | 25 |  |
| **AutomorphicForm** |  |  |  |  |  |  | 743 |  | 2679 |  |  | 675 |  |  |  | 8 |  | 55 |  | 10 |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  | 65 |  |  | 13 |  |  | 1 |  |  |  |  |  | 2 |
| **YoungDiagram** |  |  |  |  |  |  |  |  | 1825 |  |  | 22 |  |  |  |  |  |  | 1 |  |  |
| **ThetaLift** |  |  |  | 1 | 487 |  | 1079 |  | 3480 | 123 |  | 1471 |  |  |  | 15 | 15 |  |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  | 4 |  | 8 |  |  |  |  |  |  |  |  |  |
| **ThetaFunction** |  |  |  |  |  |  |  |  | 1069 |  |  | 264 |  |  |  |  |  |  |  |  |  |
| **PoincareMap** |  |  |  |  | 9 |  |  |  | 1 |  |  | 180 |  |  |  |  |  |  | 49 | 32 |  |
| **NumberTheory** |  |  |  |  |  |  |  |  | 5321 |  |  |  |  |  |  |  |  |  |  |  |  |
| **Exchange** |  |  |  |  |  |  | 24 |  |  |  |  | 4 |  |  |  |  |  |  |  |  |  |
| **GoodTwists** |  |  |  |  |  |  | 11 | 725 |  |  |  | 4 |  |  |  |  |  |  |  |  |  |
| **Criterion** |  |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |
| **ProductFormula** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 20 |  |
| **JetEstimates** |  |  |  |  |  |  | 48 |  | 771 | 170 |  | 162 |  |  |  |  |  |  |  |  |  |
| **HeckeColength** |  |  |  |  |  |  |  |  |  |  |  | 1033 |  |  |  |  |  |  |  | 122 |  |
| **DiscreteSeries** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **LinearAlgebra** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：2
- NumberTheory、Setting、ThetaFunction
- GoodTwists、LowerBound、ThetaLift

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 6 | OneSidedBound |
| 5 | MainInequality |
| 4 | BesselPoincare、UpperBound |
| 3 | GoodTwists、LowerBound、PoincareMap、ThetaLift |
| 2 | AutomorphicForm、Exchange、JetEstimates |
| 1 | Criterion、HeckeColength、ProductFormula、YoungDiagram |
| 0 | DiscreteSeries、LinearAlgebra、NumberTheory、Setting、Statements、ThetaFunction |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 497 |
| 1 | 476 |
| 2 | 395 |
| 3 | 365 |
| 4 | 387 |
| 5 | 350 |
| 6 | 282 |
| 7 | 231 |
| 8 | 232 |
| 9 | 194 |
| 10 | 148 |
| 11 | 121 |
| 12 | 97 |
| 13 | 104 |
| 14 | 120 |
| 15 | 113 |
| 16 | 104 |
| 17 | 88 |
| 18 | 80 |
| 19 | 101 |
| 20 | 116 |
| 21 | 112 |
| 22 | 102 |
| 23 | 136 |
| 24 | 132 |
| 25 | 156 |
| 26 | 113 |
| 27 | 120 |
| 28 | 172 |
| 29 | 166 |
| 30 | 167 |
| 31 | 192 |
| 32 | 178 |
| 33 | 154 |
| 34 | 108 |
| 35 | 77 |
| 36 | 86 |
| 37 | 85 |
| 38 | 103 |
| 39 | 117 |
| 40 | 141 |
| 41 | 127 |
| 42 | 162 |
| 43 | 181 |
| 44 | 153 |
| 45 | 151 |
| 46 | 142 |
| 47 | 156 |
| 48 | 143 |
| 49 | 150 |
| 50 | 146 |
| 51 | 167 |
| 52 | 149 |
| 53 | 125 |
| 54 | 130 |
| 55 | 109 |
| 56 | 92 |
| 57 | 137 |
| 58 | 118 |
| 59 | 113 |
| 60 | 85 |
| 61 | 93 |
| 62 | 105 |
| 63 | 107 |
| 64 | 94 |
| 65 | 93 |
| 66 | 80 |
| 67 | 67 |
| 68 | 62 |
| 69 | 50 |
| 70 | 38 |
| 71 | 32 |
| 72 | 27 |
| 73 | 37 |
| 74 | 38 |
| 75 | 43 |
| 76 | 44 |
| 77 | 70 |
| 78 | 81 |
| 79 | 74 |
| 80 | 61 |
| 81 | 50 |
| 82 | 50 |
| 83 | 57 |
| 84 | 49 |
| 85 | 55 |
| 86 | 41 |
| 87 | 33 |
| 88 | 26 |
| 89 | 21 |
| 90 | 15 |
| 91 | 15 |
| 92 | 14 |
| 93 | 11 |
| 94 | 11 |
| 95 | 10 |
| 96 | 7 |
| 97 | 7 |
| 98 | 5 |
| 99 | 4 |
| 100 | 6 |
| 101 | 7 |
| 102 | 5 |
| 103 | 5 |
| 104 | 8 |
| 105 | 7 |
| 106 | 8 |
| 107 | 6 |
| 108 | 3 |
| 109 | 4 |
| 110 | 2 |
| 111 | 3 |
| 112 | 2 |
| 113 | 1 |
| 114 | 1 |
| 115 | 1 |
| 116 | 1 |
| 117 | 1 |
| 118 | 1 |
| 119 | 1 |

高さの上位（New）：

- 119：`New.grh`（New.OneSidedBound）
- 118：`New.eventually_primeRemainder_le_rpow`（New.OneSidedBound）
- 117：`New.eventually_primeRemainder_natCast_le`（New.OneSidedBound）
- 116：`New.Data.primeRemainder_le`（New.OneSidedBound）
- 115：`New.star_inequality`（New.MainInequality.MainInequality）
- 114：`New.Data.integral_forms_long_of_targetIndexNorm_le`（New.LowerBound.TheoremC）
- 113：`New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer`（New.LowerBound.AuxiliaryFormSpanning）
- 112：`New.Data.span_short_lifts_eq_top`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 112：`New.Data.isComparisonOperator_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 111：`New.Data.inner_goodLift_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 111：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 111：`New.Data.lowerChain_integral_and_weylNormSq_le`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 110：`New.Data.adjoint_glue_goodLift`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 110：`New.Data.dualPairing_eq_mul_lastPathPeriod`（New.LowerBound.AuxiliaryForms.LowerChainPairings）
- 109：`New.Data.integral_lowerChainUpTo_eq_lastPathPeriod`（New.LowerBound.AuxiliaryForms.LowerChainPairings）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [11804]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [11778]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [11760]  (OneSidedBound)
      New.Data.primeRemainder_le  [11519]  (OneSidedBound)
        New.star_inequality  [11448]  (MainInequality.MainInequality)
          New.Data.integral_forms_long_of_targetIndexNorm_le  [4767]  (LowerBound.TheoremC)
            New.exists_isRegularFamily  [1980]  (LowerBound.RegularFamily)
              New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1979]  (LowerBound.RegularFamily.TwistAtOnePrime)
                New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData  [1167]  (LowerBound.RegularFamily.DenominatorForLifts)
                  New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData  [1149]  (LowerBound.RegularFamily.DenominatorForLifts)
                    New.Selmer.summand_defect_le_at_place  [532]  (LowerBound.RegularFamily.CrystallineDefectData)
                      New.Selmer.normLength_dualDefect_le_of_isSummandClass  [508]  (GoodTwists.LiftRepresentations.CrystallineDefect)
                        New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [165]  (GoodTwists.LocalLoss.CrystallineCocycles)
                          New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [65]  (GoodTwists.Lifting.CutLatticeBounds)
                            New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [31]  (GoodTwists.Lifting.CutLatticeBounds)
                              New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap  [28]  (GoodTwists.Lifting.CutLatticeBounds)
                                New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [25]  (GoodTwists.Lifting.CutLatticeBounds)
                                  New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [22]  (GoodTwists.Lifting.LongGap)
                                    New.Lift.KummerChart.PairingSide.exists_wittMap_sub_smul_constantAt_mem_of_long_gap  [16]  (GoodTwists.Lifting.LongGap)
                            New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut  [15]  (GoodTwists.Lifting.CutLatticeBounds)
                          New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [54]  (GoodTwists.LocalLoss.CrystallineCocycles)
                            New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [51]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                              New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [48]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                                New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [39]  (GoodTwists.Lifting.FewLowJumps)
                                  New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [32]  (GoodTwists.Lifting.FewLowJumps)
                                    New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [31]  (GoodTwists.Lifting.FewLowJumps)
                                      New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (GoodTwists.Lifting.FewLowJumps)
                        New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [45]  (GoodTwists.LiftRepresentations.CrystallineDefect)
                          New.Lift.hasCupExponent_of_isTameType  [44]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [37]  (GoodTwists.Lifting.SafeMoves)
                          New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [24]  (GoodTwists.Lifting.SafeMoves)
                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (GoodTwists.Lifting.SidePoints)
                          New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (GoodTwists.Lifting.SidePoints)
                    New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm  [527]  (GoodTwists.Denominators.RibetOperators)
                      New.Selmer.exists_isCommonRibetElement_ellVal_le  [221]  (GoodTwists.Denominators.RibetOperators)
                        New.Selmer.ribet_columns  [220]  (GoodTwists.Denominators.RibetElement)
                          New.Selmer.exists_isCommonRibetElement_addVal_le  [135]  (GoodTwists.Ribet.RibetLemma)
                            New.Selmer.nonempty_characterRows  [33]  (GoodTwists.Ribet.RibetMatrices)
                            New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [28]  (GoodTwists.Ribet.RibetLemma)
                              New.Selmer.exists_ribet_element_of_tied_rows  [16]  (GoodTwists.Ribet.RibetMethod)
                          New.Selmer.mainLatticeSelmerBound_spec  [18]  (GoodTwists.Denominators.RibetElement)
                      New.Selmer.exists_taylorWilesPlaces_hasRootChain  [145]  (GoodTwists.Denominators.TaylorWilesPlaces)
                        New.Selmer.exists_isPrimeTriangle  [127]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                          New.Selmer.exists_isPrimeTriangle_on_testPoints  [126]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                            New.Selmer.exists_isPrimeTriangle_on_testPoints_exact  [124]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                              New.Selmer.TriangleEntry.exists_forall_mayFollow  [35]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_mayFollow  [29]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                              New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow  [15]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                        New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt  [17]  (GoodTwists.Denominators.TaylorWilesPlaces)
                      New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm  [137]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                        New.Patching.BaseLevel.tiedTopCoefficient_spec  [124]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                          New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm  [121]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                            New.Patching.BaseLevel.exists_deformed_norm_family_of_higman  [108]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                              New.Patching.BaseLevel.deformedNormFamily_spec  [68]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                                New.Patching.BaseLevel.tameTraceDerivative_spec  [49]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                    New.Selmer.baseLevelOfLabels_spec  [25]  (GoodTwists.LiftRepresentations.BaseLevelOfLabel)
                New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [548]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                  New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [546]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                    New.Selmer.exists_anticyclotomic_twist  [380]  (GoodTwists.Selmer.GeneralTheorem)
                      New.Selmer.exists_twistPolynomials  [296]  (GoodTwists.Selmer.Line)
                        New.Selmer.exists_isTiedPrimes_length_le_with_bound  [142]  (GoodTwists.Selmer.Descent)
                          New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [117]  (GoodTwists.Selmer.Descent)
                            New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [90]  (GoodTwists.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [82]  (GoodTwists.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_dualSelmer_le  [36]  (GoodTwists.Selmer.Mirror)
                                  New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (GoodTwists.Selmer.Mirror)
                          New.Selmer.exists_isAuxPrimeDataAt  [15]  (GoodTwists.Selmer.AuxiliaryPrimes)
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
                    New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [65]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                      New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [62]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                        New.Data.CriticalPair.criticalTwistMeasure_spec  [35]  (LowerBound.RegularFamily.Twisting.ClassSums)
                          New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart  [19]  (LowerBound.RegularFamily.Twisting.ClassSums)
                            New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart  [15]  (ThetaLift.PairLifts.AlgebraicPartIntegrality)
                    New.Selmer.exists_selmerData_isTorsionLevel  [29]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                      New.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum  [28]  (LowerBound.RegularFamily.Twisting.MainSummands)
                New.Selmer.mainSummandRep_spec  [36]  (GoodTwists.LiftRepresentations.RowsFromEigensystems)
                  New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [32]  (GoodTwists.LiftRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike  [30]  (GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels)
            New.Exchange.exchange_identity  [331]  (Exchange.ExchangeIdentity)
              New.Exchange.exchange_of_matches  [99]  (Exchange.PlaneDescent.StandardExchange)
                New.Exchange.exists_standardExchangeAt_of_even_rank  [89]  (Exchange.PlaneDescent.StandardExchange)
                  New.Exchange.HasSmoothGramInverseAndFrameTransport.standardExchangeAt_spec  [45]  (Exchange.TopOfTower.ArchimedeanData)
              New.Exchange.standardExchangeAt_of_periodIdentity  [63]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity  [51]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                  _private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_zero_outsideRealClass  [24]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [23]  (Exchange.TopOfTower.FourierVanishingOutsideNegativeCone)
                      New.Exchange.exists_isometry_fock_functional_eq_zero  [17]  (Exchange.TopOfTower.FourierVanishingOutsideNegativeCone)
                  _private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_mul_at_selfDualGram  [16]  (Exchange.TopOfTower.ParabolicThetaPeriods)
              New.Exchange.exists_normalizedEqualRankPeriod_eq_const  [53]  (Exchange.EqualRankPeriod.NormalizedPeriod)
                New.Exchange.exists_cone_scaling_ramifiedThetaIntegral  [29]  (Exchange.EqualRankPeriod.ConeImage)
                New.Exchange.exists_positive_normalizedEqualRankPeriod_const  [20]  (Exchange.EqualRankPeriod.NormalizedPeriod)
              New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference  [24]  (Exchange.MatchedFunctions.EquivariantDifference)
            New.Data.isComparisonOperator_comparisonOp  [308]  (LowerBound.ComparisonOperators.OperatorHeight)
              New.Rows.periodLift_injective  [92]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing  [90]  (LowerBound.ComparisonOperators.ProductsSpan)
                  New.Data.carrierCoefficientIntegral_spec  [35]  (LowerBound.ComparisonOperators.ProductsSpan)
                    New.Data.averagedKernelDatum_error_le  [15]  (LowerBound.ComparisonOperators.ProductsSpan)
              New.Rows.isIntegralAndSmall_firstFactor  [27]  (LowerBound.ComparisonOperators.FirstFactorPairings)
                New.Data.leftSideSeriesScale_spec  [26]  (LowerBound.CarrierForms.FirstFactorBounds)
              New.Rows.twistFactor_mul_inner_adjoint_glue  [24]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [20]  (LowerBound.ComparisonOperators.GluingMap)
              New.Data.isOrthogonalToFalseLifts_comparisonOp  [17]  (LowerBound.ComparisonOperators.OperatorHeight)
                New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [16]  (LowerBound.ComparisonOperators.GluingMaps)
                  New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [15]  (LowerBound.ComparisonOperators.GluedFalseLiftPeriods)
              New.Data.hasWeightNormSqLeIf_stackedDetProd  [16]  (LowerBound.ComparisonGeometry.LineCoordinates)
              New.Data.normSqAt_comparisonOp_le  [16]  (LowerBound.ComparisonOperators.OperatorHeight)
            New.Data.mainPairTestCoefficient_spec  [304]  (LowerBound.HeckeValues.TestFormPairings)
              New.Data.sharpnessVacuumScale_spec  [258]  (JetEstimates.Sharpness.AdmissibleData)
                New.Data.sharpnessVacuumScale_spec_of_degreeConditions  [242]  (JetEstimates.Sharpness.AdmissibleData)
                  New.sharpnessVacuumScale_spec_of_tightFrame  [157]  (JetEstimates.Sharpness.BoundAttained)
                    New.leastValLE_twelve_of_couplings  [128]  (JetEstimates.Sharpness.GeneralCases)
                      New.CMLattice.leastValLE_six_of_isCouplingFamily  [50]  (ThetaFunction.LeastValuation)
                        New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [46]  (ThetaFunction.LeastValuation.Couplings)
                          New.IsCouplingFamily.norm_coeff_pairExponent  [29]  (ThetaFunction.LeastValuation.Couplings)
                            New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (ThetaFunction.LeastValuation.Couplings)
                      New.CMLattice.leastValLE_of_unit_coefficients  [26]  (ThetaFunction.LeastValuation)
                        New.CMLattice.katz_divisibility_bound  [18]  (ThetaFunction.CurveTheta.OneCurve)
                    New.exists_le_norm_coeff_indicatorDatum  [16]  (JetEstimates.Sharpness.IndicatorValuations)
                  New.Data.SharpnessDegreeConditions.hasSharpnessCouplings  [37]  (JetEstimates.Sharpness.AdmissibleData)
                    _private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings  [35]  (JetEstimates.Sharpness.AdmissibleData)
                  New.Data.levelFrame_spec  [18]  (JetEstimates.Sharpness.LevelFrame)
              New.Data.monomialKernelTestForm_spec  [27]  (LowerBound.HeckeValues.TestFormPairings)
            New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer  [183]  (LowerBound.AuxiliaryFormSpanning)
              New.Data.span_short_lifts_eq_top  [180]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [69]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [15]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                New.Data.transposedChainPeterssonMap_range_eq_top  [66]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [65]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [63]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [52]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [51]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [35]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                            New.Exchange.norm_realConv_translatedCoeff_le  [29]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                              New.Exchange.norm_poincare_period_sub_le  [22]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
            New.Data.exists_transfersPeriods_first_last  [143]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.exists_transfersPeriods_of_turn  [115]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.Corner.IsTurn.isPathDatum_turned  [37]  (LowerBound.AuxiliaryForms.TurnedPathData)
                New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurnKernels)
              New.Data.firstLastPathDatum_spec  [23]  (LowerBound.AuxiliaryForms.DiagonalTurns)
            New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [142]  (LowerBound.FalseLifts.PeriodVanishing)
              New.Rows.stdClassSum_gramForm_eq_zero  [138]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [137]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                  New.Rows.descentsVanish_hyperbolicSum  [132]  (LowerBound.FalseLifts.DescentTowerVanishing)
                    New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [110]  (LowerBound.FalseLifts.InitialDescentVanishing)
                      New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [42]  (LowerBound.FalseLifts.DescentKernelAverages)
                        New.DescentPair.eq_smul_translatedBlockFn  [15]  (LowerBound.FalseLifts.DescentPointActions)
                      New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [38]  (LowerBound.FalseLifts.InitialDescentVanishing)
                    New.SiegelWeil.descentsVanish_add_planes  [19]  (LowerBound.FalseLifts.HyperbolicPlaneStep)
            New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [94]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [35]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                New.Data.exists_inner_chain_eq  [32]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                  New.Data.exists_inner_weightedChain_eq  [16]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                    New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (LinearAlgebra.WeightedTriangleChains)
              New.Data.normDet_goodLift_sq_eq  [19]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm  [18]  (LowerBound.ChainDeterminants.RallisHeckeOperator)
            New.Data.exists_isTriangle  [73]  (LowerBound.ChainDeterminants.ChainGramForms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [32]  (LowerBound.ChainDeterminants.ChainGramForms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [48]  (Exchange.Squares)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [43]  (Exchange.Squares)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [29]  (Exchange.Squares)
            New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale  [33]  (Exchange.DefiniteClassSums)
              New.Exchange.exists_twistedClassSum_comparison  [27]  (Exchange.DefiniteSpace.DeterminantKernels)
                New.Exchange.standardFrameDeterminantPoly_classSum  [25]  (Exchange.DefiniteSpace.DeterminantKernels)
                  New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval  [19]  (Exchange.DefiniteSpace.DeterminantKernels)
            New.Rows.exists_gluingLattices  [28]  (LowerBound.ComparisonOperators.GluingData)
              New.Rows.DividedSplitting.exists_isGlued  [27]  (LowerBound.ComparisonGeometry.GluedLattices)
            New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le  [23]  (LowerBound.SingleLiftVolumeReciprocal)
              New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [19]  (LowerBound.ComparisonOperators.OperatorHeight)
                New.Data.normSqAt_starProjection_range_goodLift_le  [15]  (LowerBound.ComparisonOperators.OperatorHeight)
            New.Data.norm_map_normalizedMainPairReciprocal_one_le  [23]  (LowerBound.HeckeValues.MainPairReciprocal)
              New.Data.norm_map_untwistedNormMultiplier_le  [22]  (LowerBound.HeckeValues.UntwistedPairNorm)
                New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq  [17]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
                  _private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term  [16]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
            _private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le  [20]  (LowerBound.TheoremC)
            New.Data.isBranchingPairing_lastPathBranching  [20]  (LowerBound.AuxiliaryForms.LastPathData)
            New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.PairLifts.CharacterLiftNorm)
            New.Data.fitsParams_descentPair  [15]  (ThetaLift.SingleLifts.DescentPairOfData)
          New.Data.exists_targetMinorCoordinates_projectedPoincare  [1103]  (UpperBound.ProjectedPoincareLocalBounds)
            New.Data.exists_sourceColengthNorms  [663]  (UpperBound.ProjectedPoincareLocalBounds)
              New.Data.exists_localSourceModule_colengthNorm  [661]  (UpperBound.ProjectedPoincareLocalBounds)
                New.Data.exists_exceptionalSourceCoordinates  [613]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
                  New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [604]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [600]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [563]  (AutomorphicForm.SourceForms.HeckeEdgeCoordinates)
                        New.FrobeniusCycle.elementary_divisors  [491]  (HeckeColength.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator  [472]  (HeckeColength.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction  [439]  (HeckeColength.Factorization.Colength)
                              New.FrobeniusCycle.exists_edgeConditionData  [327]  (HeckeColength.Factorization.EdgeConditions)
                                New.FrobeniusCycle.defectAverage_spec  [106]  (HeckeColength.Averaging.AveragingMap)
                                  New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [29]  (HeckeColength.Averaging.AveragingMap)
                                    New.FrobeniusCycle.abs_weight_div_sub_defect_le  [28]  (HeckeColength.Averaging.AveragingMap)
                                      New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [19]  (HeckeColength.Averaging.FrobeniusFactors)
                                  New.Average.invariantAverage_spec  [25]  (LinearAlgebra.LeviSchur.InvariantAverage)
                                New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (HeckeColength.Pieri.RootLemma)
                                  New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (HeckeColength.Pieri.RootLemma)
                                    New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (HeckeColength.Pieri.RootLemma)
                                New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [66]  (HeckeColength.BoundedDefect.DefectCount)
                                  New.FrobeniusCycle.exists_defectSlabDegrees  [31]  (HeckeColength.BoundedDefect.DefectLatticePoints)
                                    New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [27]  (HeckeColength.BoundedDefect.DefectLatticePoints)
                                  New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [22]  (HeckeColength.BoundedDefect.DefectCount)
                                    New.prod_mul_volume_real_inter_degreeSlab  [19]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                                      New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                              New.FrobeniusCycle.exists_basis_det_dvd  [54]  (HeckeColength.Factorization.EndDeterminants)
                                New.FrobeniusCycle.sum_finrank_deepForms_le  [48]  (HeckeColength.DeepForms.Dimension)
                                  New.FrobeniusCycle.exists_monomialWeight_ge_of_mem_deepForms  [41]  (HeckeColength.DeepForms.Dimension)
                              New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (HeckeColength.Factorization.NearInverse)
                New.Data.exists_sourceCoordinates_at_levelPrime  [25]  (UpperBound.Divisibility.SourceMinorCoordinates)
            New.Data.targetIndexNorm_projectedPoincare_le  [323]  (UpperBound.ProjectedPoincareMinors)
              New.Data.zpow_smul_projectedPoincare_lift_mem_lattice  [317]  (UpperBound.ProjectedPoincareMinors)
                New.Data.localSourceModule_gauge  [311]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.gaugeLe_compositeLift_at_N  [95]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [60]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                      New.Data.doubleLiftChain_eq_smul_chain  [53]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                        New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [31]  (ThetaLift.UpperRow.LiftLawsModuloN)
                    New.Data.gaugeLe_compositeLift_at_N_mul  [19]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [72]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [68]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [58]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransferProduct_spec  [38]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                          New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [18]  (UpperBound.Divisibility.NeighborLiftValuation)
                  New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss  [68]  (JetEstimates.Divisibility.VacuumJetBounds)
                    New.Parameters.norm_jet_minorProd_le_of_charges_factorialLoss  [58]  (JetEstimates.Divisibility.MinorJetDivisibility)
                      New.exists_congruenceDirectionInputs  [35]  (JetEstimates.Divisibility.NullFrames)
                  New.Data.le_divisibilityBound  [28]  (UpperBound.Divisibility.GainComparison)
          New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [613]  (MainInequality.Application.SecondMoment)
            New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [610]  (MainInequality.Application.SecondMoment)
              New.BesselSeriesData.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [429]  (PoincareMap.SecondMoment)
                New.BesselSeriesData.sum_secondMoment_le  [423]  (PoincareMap.SecondMoment)
                  New.BesselSeriesData.secondMoment_frameStabilizer_openCell_le  [391]  (PoincareMap.AmplitudeBlocks.FixerBounds)
                    New.BesselSeriesData.linkSecondMoment_openCell_le  [388]  (PoincareMap.MainTerm.OpenCellMoment)
                      New.BesselSeriesData.sum_norm_sum_cosetAmplitude_sq_le  [345]  (PoincareMap.MainTerm.OpenCellMoment)
                        New.BesselSeriesData.re_sum_bandLimit_mul_sieveForm_le  [103]  (PoincareMap.MainTerm.GlobalSieve)
                          New.BesselSeriesData.densitySum_le  [27]  (PoincareMap.MainTerm.GlobalSieve)
                            New.BesselSeriesData.densitySum_succ_le_mul_densitySum_add  [26]  (PoincareMap.MainTerm.GlobalSieve)
                              New.BesselSeriesData.densitySum_succ_le  [22]  (PoincareMap.MainTerm.GlobalSieve)
                                New.BesselSeriesData.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (PoincareMap.MainTerm.AdelicPoisson)
                          _private.New.PoincareMap.MainTerm.GlobalSieve.0.New.BesselSeriesData.boundsDecay_prod_of_frequencyScaleBound_le  [27]  (PoincareMap.MainTerm.GlobalSieve)
                            New.BesselSeriesData.sum_frequencies_le  [25]  (PoincareMap.MainTerm.AdelicPoisson)
                              New.sum_height_inv_cube_le  [19]  (NumberTheory.General.FrequencySums)
                                New.sum_weight_filter_denominator_eq_le  [17]  (NumberTheory.General.FrequencySums)
                        New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [63]  (PoincareMap.MainTerm.SiegelStep.Gram)
                          New.BesselSeriesData.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [58]  (PoincareMap.MainTerm.SiegelStep)
                            New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [30]  (PoincareMap.MainTerm.SiegelStep)
                              New.BesselSeriesData.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_weightedOrbitalPairingSum  [24]  (PoincareMap.MainTerm.SiegelStep)
                                New.BesselSeriesData.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [22]  (PoincareMap.MainTerm.Localization)
                            New.BesselSeriesData.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (PoincareMap.MainTerm.SiegelStep)
                        New.BesselSeriesData.IsFillingData.sieveSystem_vectorFixerOnPlaces  [45]  (PoincareMap.MainTerm.FiniteSieve.SieveSystem)
                          New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity  [15]  (PoincareMap.LocalDensities.FinitePlaces.LastEntry.LastEntryDensity)
                        New.BesselSeriesData.IsFillingData.vectorFixerOnPlaces_spec  [29]  (PoincareMap.MainTerm.FiniteSieve.FixedLines)
              New.Data.filling_hasBesselLocalBounds  [144]  (BesselPoincare.LocalBesselSystems)
                New.Data.besselSystem_hasLocalBounds  [143]  (BesselPoincare.LocalBesselSystems)
                  New.Floors.cutBesselLocalCorrelation_spec  [135]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
                    New.Floors.RealPlaceSizes.gauge  [27]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
                      New.Floors.RealPlaceSizes.scaledInvKernelProjectionNormSq_spec  [16]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
                    New.Floors.IsCutBessel.hasInverseVolumeLowerBound_of_notMem  [17]  (PoincareMap.LocalDensities.RealPlace.RealShellDepth)
                    New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
                    New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
          New.Data.seesaw_identity  [486]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.gluedVacuumScale_seesawDatum_spec  [172]  (UpperBound.Seesaw.AdmissibleChainData)
              New.Data.gluedVacuumScale_spec  [163]  (UpperBound.Seesaw.AdmissibleChainData)
                New.Data.evaluatedDatumScale_spec  [159]  (UpperBound.Seesaw.AdmissibleChainData)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [142]  (UpperBound.Seesaw.AdmissibleChainData)
                    New.Seesaw.isAdmissibleEval_finEval  [120]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec  [29]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (ThetaLift.EdgePairs.NeighbourVacuum)
            New.Data.lowerChainCutScale_spec  [103]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [70]  (UpperBound.Seesaw.UnfoldingStages)
            New.Data.exists_unfoldStage_eq_algFormCoeff  [24]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [22]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
                _private.New.UpperBound.Seesaw.UnfoldingStageEvaluation.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn  [16]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
          New.BesselSeriesData.enorm_amplitudeSum_mul_le  [375]  (PoincareMap.RemainingTerms.Sum)
            New.BesselSeriesData.enorm_amplitudeSum_le_tsum_orbitBoundAtMaxGauge  [374]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
              New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound  [368]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound_top  [205]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.BesselSeriesData.enorm_integral_besselKernel_le  [186]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [183]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [181]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [173]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                          New.BesselSystem.openCellBound_spec  [127]  (PoincareMap.RealPlace.OpenCell.OpenCellBound)
                            New.BesselSystem.gramKernelBound_spec  [107]  (PoincareMap.RealPlace.OpenCell.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [81]  (PoincareMap.RealPlace.OpenCell.OpenCellKernelAveraging)
                                New.RealPlace.lintegral_gramSection_integral_le  [75]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [66]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [34]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [30]  (PoincareMap.RealPlace.OpenCell.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [27]  (PoincareMap.RealPlace.OpenCell.MeanValue)
                New.BesselSeriesData.enorm_amplitudeSum_le_of_termDiscNorm_le  [152]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.BesselSeriesData.tsum_amplitudeMajorant_orbit_le  [132]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                    New.BesselSeriesData.sq_tsum_amplitudeMajorant_doubleCoset_le  [129]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                      New.BesselSeriesData.tsum_schurIntegral_le  [126]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                        New.BesselSeriesData.schurProductMajorant_spec  [46]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                          New.BesselSeriesData.HasCellRank.schurLocalMajorant_spec  [34]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                            New.BesselSeriesData.schurLocalMajorant_spec_of_mem_frameBox  [33]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                              New.RealPlace.volumeRatioMajorant_spec  [32]  (PoincareMap.RemainingTerms.Schur.OneRealPlace)
          New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le  [200]  (PoincareMap.RemainingTerms.PairSizeBounds)
            New.BesselSeriesData.sum_pairDiscriminant_inv_le  [188]  (PoincareMap.RemainingTerms.Count.Count)
              New.BesselSeriesData.sum_pairDiscriminant_inv_le_tsum  [111]  (PoincareMap.RemainingTerms.Count.Count)
                New.BesselSeriesData.encard_nearTermsWithBesselFactor_overLattice_le  [98]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                  New.BesselSeriesData.HasDistinctFrameOrbits.encard_le  [92]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                    _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_frameProducts_eq  [81]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                      New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_le_termLattice  [75]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                        New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_conjTranspose_mul_eq  [56]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                          New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_framePartX₀_eq  [35]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                            New.BesselSeriesData.HasDistinctFrameOrbits.encard_le_of_sharedIsotropicCoords_eq  [20]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                              _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.exists_frameImage_mul_eq_of_sub_mem  [16]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
              New.BesselSeriesData.sum_discriminant_inv_le  [69]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                New.BesselSeriesData.sum_tsum_discWeightIfRowVanishes_le  [48]  (PoincareMap.RemainingTerms.Count.SaturatedLatticeSums)
                  New.BesselSeriesData.tsum_index_saturatedLattice_le  [18]  (PoincareMap.RemainingTerms.Count.SaturatedLatticeSums)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [17]  (PoincareMap.RemainingTerms.Data.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [16]  (PoincareMap.RemainingTerms.Data.Discriminants)
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [195]  (DiscreteSeries.StationaryPeriod)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [191]  (DiscreteSeries.StationaryPeriod)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [168]  (DiscreteSeries.LaplaceMethod)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [156]  (DiscreteSeries.LaplaceMethod)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [153]  (DiscreteSeries.LaplaceMethod)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [151]  (DiscreteSeries.LaplaceMethod)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [108]  (DiscreteSeries.LaplaceMethod)
                        New.DiscreteSeries.gaussianAmplitude_spec  [99]  (DiscreteSeries.Laplace.GaussianShape)
                          New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp  [66]  (DiscreteSeries.Laplace.GaussianShape)
                            New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp  [62]  (DiscreteSeries.Laplace.GaussianShape)
                              New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp  [60]  (DiscreteSeries.Minors.NearIdentity)
                                New.DiscreteSeries.det_one_add_proj_mul_eq_exp  [42]  (DiscreteSeries.Minors.SecondOrder)
                                  New.DiscreteSeries.expMinorError_spec  [16]  (DiscreteSeries.Minors.SecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (DiscreteSeries.Minors.SecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec  [31]  (DiscreteSeries.Laplace.Localization)
          New.Data.hasAmplitudeBlocks_scaledPoincare  [81]  (BesselPoincare.AmplitudeBlocks)
            New.Data.poincare_eq_poincareMap_comp  [46]  (BesselPoincare.Map)
              New.Data.poincareAt_besselPoint_besselForm  [45]  (BesselPoincare.Map)
                New.BesselSeriesData.MatchesGradedSpace.integral_poincareSeries_eq_period_of_average  [43]  (PoincareMap.Map)
          New.BesselSeriesData.nonempty_linkComplementLattice  [75]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
            New.BesselSeriesData.normalizedLeadingMinorNorm_sq_le_linkDiscSq_mul  [41]  (PoincareMap.RemainingTerms.Links.CongruenceLinkLifts)
              New.BesselSeriesData.HasIntegralOrthogonalLinkLifts.le_genIndex_det_zRowBlockDiagonal  [22]  (PoincareMap.RemainingTerms.Links.CongruenceLinkLifts)
                New.BesselSeriesData.le_genIndex_det_of_le_frameIntersectionPlaceNormProd  [21]  (PoincareMap.Terms.Contributing.FrameFixers)
                  New.BesselSeriesData.frameIntersectionPlaceNormProd_le_genIndex_det  [19]  (PoincareMap.Terms.Contributing.FrameFixers)
          New.Data.besselSystem  [73]  (BesselPoincare.LocalBesselSystems)
            New.Data.besselAveragePoint_spec  [32]  (BesselPoincare.LocalBesselSystems)
              New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec  [25]  (PoincareMap.RealPlace.StationaryBesselPoint)
            New.normalizedBesselAverage_spec  [23]  (PoincareMap.RealPlace.CutTailBound)
          New.Parameters.hasNormalForm_atRoot  [55]  (ThetaFunction.ThetaProducts.NormalForm)
            New.CMLattice.exponentAtRoot_spec  [20]  (ThetaFunction.CurveTheta.Exponent)
          New.Data.instHasLevelAndSizeBoundsEFilling  [54]  (BesselPoincare.LevelAndVolume)
            New.Data.scaledSiegelConst_le  [23]  (BesselPoincare.LevelAndVolume)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (DiscreteSeries.Positions.Stationary)
          New.Floors.Gauge.lintegral_le_of_shells  [49]  (PoincareMap.LocalDensities.Places.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [46]  (PoincareMap.LocalDensities.Places.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [40]  (PoincareMap.LocalDensities.Places.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [39]  (PoincareMap.LocalDensities.Places.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [33]  (PoincareMap.LocalDensities.Places.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [31]  (PoincareMap.LocalDensities.Places.OneFrame)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [39]  (BesselPoincare.NearIsometry)
            New.BesselSeriesData.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [34]  (PoincareMap.NearIsometry)
              New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [30]  (PoincareMap.NearIsometry)
                New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [28]  (PoincareMap.NearIsometry)
                  New.BesselSeriesData.re_sum_coeff_mul_trace_besselTranslate_le  [22]  (PoincareMap.AmplitudeBlocks.BesselTrace)
          New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume  [38]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
            New.BesselSeriesData.rowDomains_spec  [21]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [37]  (ThetaFunction.JetNormalForm)
          _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt  [37]  (PoincareMap.RemainingTerms.SquareExpansion)
            New.BesselSeriesData.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [17]  (PoincareMap.RemainingTerms.SquareExpansion)
          New.BesselSeriesData.exists_isFillingData  [36]  (PoincareMap.MainTerm.FillingLevel.FillingLevelData)
          New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [35]  (UpperBound.TheoremASpanning)
            New.Data.normSqAt_projectedPoincare_le  [29]  (UpperBound.ProjectedPoincareNorm)
              New.Data.weylNormSq_compositeLift_le  [22]  (UpperBound.Size.CompositeLiftSize)
                New.Data.weylNormSq_restrictedChain_le  [21]  (UpperBound.Size.CompositeLiftSize)
          New.BesselSeriesData.pairDiscriminant_sq_le  [30]  (PoincareMap.RemainingTerms.Links.Gain)
            New.BesselSeriesData.framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le  [26]  (PoincareMap.RemainingTerms.Links.LinkCongruenceBounds)
              New.BesselSeriesData.LinkComplementLattice.one_le_mul_linkDiscSq  [21]  (PoincareMap.RemainingTerms.Links.LinkCongruenceBounds)
          New.BesselSeriesData.exists_lifts_linkDiscSq_le  [28]  (PoincareMap.RemainingTerms.Links.LinkLatticeDiscriminant)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [27]  (PoincareMap.LocalDensities.FinitePlaces.FiniteDenominatorShells)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [21]  (JetEstimates.Size.GaloisJetBounds)
            New.Parameters.norm_jet_translate_le  [19]  (JetEstimates.Size.GaloisJetBounds)
          New.Parameters.norm_jet_jetSeries_le_one  [20]  (JetEstimates.Divisibility.VacuumJetBounds)
          New.BesselSeriesData.card_reducedImage_besselU  [20]  (PoincareMap.Terms.Contributing.ReducedGroups)
          New.Parameters.pairedOrbitLength_spec  [20]  (NumberTheory.Field.CyclotomicFrames)
          New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq  [17]  (PoincareMap.Terms.Contributing.TermStructure)
          New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator  [17]  (PoincareMap.Terms.Cutoffs.Packing)
            New.BesselSeriesData.IsResidueDomain.isBoxPartitionOfUnity  [16]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
              New.BesselSeriesData.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset  [15]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [16]  (PoincareMap.LocalDensities.Places.InverseDepthWeights)
            New.Floors.Gauge.lintegral_invDepthWeight_le  [15]  (PoincareMap.LocalDensities.Places.InverseDepthWeights)
          New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq  [16]  (ThetaLift.UpperRow.ChainDatumExpansion)
          New.Data.le_finrank_ramifiedSourceForm  [16]  (AutomorphicForm.SourceForms.RamificationDimensions)
      New.eventually_exists_data_scales  [127]  (OneSidedBound)
        New.eventually_exists_data  [126]  (NumberTheory.DataExistence.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [51]  (NumberTheory.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.DataExistence.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 11448（自身を含む）のうち、宣言 10 以上の枝 45 本に属するもの 8798、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2649。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 4767 | GoodTwists 1791、LowerBound 1512、Exchange 489、ThetaLift 425、NumberTheory 133 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` | 1103 | HeckeColength 358、NumberTheory 240、LinearAlgebra 164、UpperBound 97、ThetaLift 89 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | 613 | PoincareMap 579、NumberTheory 23、BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| `New.Data.seesaw_identity` | 486 | ThetaLift 302、UpperBound 95、AutomorphicForm 80、NumberTheory 9 |
| `New.BesselSeriesData.enorm_amplitudeSum_mul_le` | 375 | PoincareMap 375 |
| `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le` | 200 | PoincareMap 200 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | DiscreteSeries 195 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | 81 | PoincareMap 77、BesselPoincare 4 |
| `New.BesselSeriesData.nonempty_linkComplementLattice` | 75 | PoincareMap 75 |
| `New.Data.besselSystem` | 73 | PoincareMap 65、BesselPoincare 5、DiscreteSeries 2、YoungDiagram 1 |
| `New.Parameters.hasNormalForm_atRoot` | 55 | ThetaFunction 49、NumberTheory 6 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 54 | BesselPoincare 45、PoincareMap 5、Setting 4 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | DiscreteSeries 52 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 49 | PoincareMap 49 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 39 | PoincareMap 30、BesselPoincare 5、LinearAlgebra 4 |
| `New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` | 38 | PoincareMap 38 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 37 | ThetaFunction 37 |
| `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` | 37 | PoincareMap 37 |
| `New.BesselSeriesData.exists_isFillingData` | 36 | PoincareMap 36 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 35 | UpperBound 9、YoungDiagram 9、ThetaLift 8、AutomorphicForm 5、NumberTheory 3 |
| `New.BesselSeriesData.pairDiscriminant_sq_le` | 30 | PoincareMap 30 |
| `New.BesselSeriesData.exists_lifts_linkDiscSq_le` | 28 | PoincareMap 28 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 27 | PoincareMap 27 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 21 | ThetaFunction 13、JetEstimates 8 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 20 | ThetaFunction 18、JetEstimates 1、NumberTheory 1 |
| `New.BesselSeriesData.card_reducedImage_besselU` | 20 | PoincareMap 20 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | NumberTheory 20 |
| `New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` | 17 | PoincareMap 17 |
| `New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` | 17 | PoincareMap 17 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 16 | PoincareMap 16 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` | 16 | ThetaLift 16 |
| `New.Data.le_finrank_ramifiedSourceForm` | 16 | AutomorphicForm 16 |
| `New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` | 14 | PoincareMap 14 |
| `New.Parameters.exists_isJetConjugation` | 13 | ThetaFunction 13 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` | 13 | PoincareMap 13 |
| `New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` | 12 | PoincareMap 12 |
| `New.Data.trace_heckeOnGood_eq` | 12 | AutomorphicForm 11、Setting 1 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 12 | ThetaFunction 6、NumberTheory 6 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | PoincareMap 11 |
| `New.CMLattice.exponentCongruenceCoeff_spec` | 11 | ThetaFunction 11 |
| `New.Data.compositeLiftLogError_le_errorUnit` | 11 | NumberTheory 6、UpperBound 5 |
| `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | 11 | AutomorphicForm 11 |
| `New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` | 10 | PoincareMap 10 |
| `New.exists_few_translates_finrank_map_ge` | 10 | LinearAlgebra 10 |
| `New.Parameters.instWeilDataE` | 10 | NumberTheory 10 |
| （共有） | 2227 | PoincareMap 1118、NumberTheory 246、YoungDiagram 170、ThetaLift 136、ThetaFunction 131、AutomorphicForm 124 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3247 | New.Setting.Parameters.FieldTower |
| `New.Data` | inductive | 2654 | New.Setting.Data |
| `New.Parameters.instFieldE` | def | 2306 | New.Setting.Parameters.FieldTower |
| `New.Data.towerExp` | def | 1953 | New.Setting.Data |
| `New.Data.E` | def | 1840 | New.Setting.Data |
| `New.Parameters.instCMTypeE` | def | 1494 | New.Setting.Parameters.FieldsAndPlaces |
| `New.BesselSeriesData` | inductive | 1427 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.instNumberFieldE` | thm | 1413 | New.Setting.Data |
| `New.Data.instIsCMFieldE` | thm | 1000 | New.Setting.Data |
| `New.Data.m` | def | 887 | New.Setting.Data |
| `New.Data.Φ` | def | 842 | New.Setting.Data |
| `New.Data.t` | def | 806 | New.Setting.Data |
| `New.Data.RowIndex` | def | 733 | New.YoungDiagram.Indices.RowIndices |
| `New.BesselSeriesData.G` | def | 722 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.instFintypeRowIndex` | def | 707 | New.YoungDiagram.Indices.RowIndices |
| `New.Parameters.E` | def | 677 | New.Setting.Parameters.FieldTower |
| `New.Data.instDecidableEqRowIndex` | def | 657 | New.YoungDiagram.Indices.RowIndices |
| `New.Parameters.instWeilDataE` | def | 612 | New.NumberTheory.Field.WeilData |
| `New.Data.n` | def | 567 | New.Setting.Data |
| `New.Parameters.d` | def | 558 | New.Setting.Parameters.FieldTower |
| `New.DescentPair.toLevelPlaces` | def | 551 | New.ThetaLift.DescentPair.Basic |
| `New.Floors.PlaceData` | inductive | 498 | New.PoincareMap.LocalDensities.Places.LocalPlaceData |
| `New.BesselSeriesData.Classes` | def | 483 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.DescentPair` | inductive | 479 | New.ThetaLift.DescentPair.Basic |
| `New.BesselSeriesData.ratMiddle` | def | 460 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.TameChar` | inductive | 436 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.InitIndex` | def | 431 | New.Setting.Sizes.LiftIndices |
| `New.Data.MFoldTwist` | inductive | 389 | New.NumberTheory.Twists.TameCharacters |
| `New.Parameters.instNumberFieldE` | thm | 386 | New.Setting.Parameters.FieldTower |
| `New.DescentPair.columnCount` | def | 382 | New.ThetaLift.DescentPair.Basic |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 211 | 42 | New.LowerBound.TheoremC |
| `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 176 | 90 | New.LowerBound.RegularFamily.DenominatorForLifts |
| `New.star_inequality` | 174 | 51 | New.MainInequality.MainInequality |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 128 | 61 | New.LowerBound.RegularFamily.TwistAtOnePrime |
| `New.Data.mainPairTestCoefficient_spec` | 121 | 93 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.leftSideSeriesScale_spec` | 120 | 68 | New.LowerBound.CarrierForms.FirstFactorBounds |
| `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` | 111 | 70 | New.LowerBound.ComparisonOperators.ProductsSpan |
| `New.Data.seesaw_identity` | 108 | 56 | New.UpperBound.Seesaw.SeesawIdentity |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 107 | 120 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.gridRestrictionPoint_spec` | 104 | 34 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.norm_map_untwistedNormMultiplier_le` | 101 | 21 | New.LowerBound.HeckeValues.UntwistedPairNorm |
| `New.Data.norm_lastPathPeriod_le` | 101 | 35 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` | 100 | 43 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.LowerBound.ComparisonOperators.GluingMapBounds |
| `New.Selmer.exists_isMainSummand_descentPair` | 98 | 77 | New.LowerBound.RegularFamily.MainSummands |
| `New.Data.poincareAt_besselPoint_besselForm` | 97 | 57 | New.BesselPoincare.Map |
| `New.Data.lastPathPeriodDenominator_spec` | 96 | 36 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 94 | 94 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.filling` | 92 | 28 | New.BesselPoincare.LocalBesselSystems |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 91 | 30 | New.BesselPoincare.LevelAndVolume |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：5003（Lib の閉包 16649 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.General` | 1064 |
| `Lib.Weil` | 1012 |
| `Lib.Adelic` | 998 |
| `Lib.DiscreteSeries` | 500 |
| `Lib.PadicHodge` | 473 |
| `Lib.ClassField` | 358 |
| `Lib.CM` | 173 |
| `Lib.SiegelWeil` | 170 |
| `Lib.GaloisRep` | 153 |
| `Lib.GLn` | 39 |
| `Lib.LocalGL` | 27 |
| `Lib.Analytic` | 16 |
| `Lib.Shimura` | 12 |
| `Lib.Cyclotomic` | 3 |
| `Lib.Cohomology` | 2 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


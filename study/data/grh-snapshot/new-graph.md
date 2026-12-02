# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：28130。うち New（と Main・Statements）：11490
- New → New の辺：113479。New → Lib の辺：142283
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

順向きの辺 40241、逆向きの辺 11663（22.5%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 8 | 70 |
| BesselPoincare | 97 | 64 |
| UpperBound | 215 | 62 |
| LowerBound | 1466 | 56 |
| AutomorphicForm | 359 | 51 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 279 | 46 |
| ThetaLift | 960 | 45 |
| Setting | 262 | 42 |
| NumberTheory | 893 | 39 |
| ThetaFunction | 518 | 32 |
| Exchange | 458 | 28 |
| PoincareMap | 3075 | 27 |
| GoodTwists | 1767 | 25 |
| Criterion | 1 | 14 |
| JetEstimates | 160 | 8 |
| ProductFormula | 83 | 7 |
| ElementaryDivisors | 359 | 5 |
| DiscreteSeries | 317 | 3 |
| LinearAlgebra | 202 | 2 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | MainInequality | BesselPoincare | UpperBound | LowerBound | AutomorphicForm | OneSidedBound | YoungDiagram | ThetaLift | Setting | NumberTheory | ThetaFunction | Exchange | PoincareMap | GoodTwists | Criterion | JetEstimates | ProductFormula | ElementaryDivisors | DiscreteSeries | LinearAlgebra | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 29 | 18 | 6 | 48 |  | 57 | 5 | 122 | 26 |  |  | 56 |  |  |  | 8 |  |  | 6 |  |
| **BesselPoincare** |  |  |  |  | 117 |  | 319 | 1 | 1603 | 112 |  |  | 481 |  |  |  |  |  | 2 | 1 |  |
| **UpperBound** |  |  |  |  | 535 |  | 1007 | 508 | 2515 | 640 | 31 |  |  |  |  | 26 | 49 | 4 |  |  |  |
| **LowerBound** |  |  |  |  | 776 |  | 2910 | 2396 | 10323 | 3419 | 27 | 133 |  | 536 |  | 9 | 114 |  | 2 | 25 |  |
| **AutomorphicForm** |  |  |  |  |  |  | 728 |  | 2546 | 636 |  |  |  |  |  |  | 11 | 55 |  | 1 |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  | 65 | 13 |  |  |  |  | 1 |  |  |  |  |  | 2 |
| **YoungDiagram** |  |  |  |  |  |  |  |  | 1689 | 112 |  |  |  |  |  |  |  |  |  |  |  |
| **ThetaLift** |  |  |  | 1 | 439 |  | 1088 |  | 3585 | 1453 | 122 |  |  |  |  | 15 | 15 |  |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  | 5216 |  |  |  |  |  |  |  |  |  |  |  |  |
| **ThetaFunction** |  |  |  |  |  |  |  |  | 1511 | 249 |  |  |  |  |  |  |  |  |  |  |  |
| **Exchange** |  |  |  |  |  |  | 23 |  |  | 4 |  |  |  |  |  |  |  |  |  |  |  |
| **PoincareMap** |  |  |  |  | 10 |  | 3 |  | 1 | 179 |  |  |  |  |  |  |  |  | 46 | 32 |  |
| **GoodTwists** |  |  |  |  |  |  | 11 | 700 |  | 4 |  |  |  |  |  |  |  |  |  |  |  |
| **Criterion** |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |
| **JetEstimates** |  |  |  |  |  |  | 41 |  | 787 | 123 | 194 |  |  |  |  |  |  |  |  |  |  |
| **ProductFormula** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **ElementaryDivisors** |  |  |  |  |  |  |  |  |  | 1033 |  |  |  |  |  |  | 9 |  |  | 112 |  |
| **DiscreteSeries** |  |  |  |  |  |  | 34 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **LinearAlgebra** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- GoodTwists、LowerBound、ThetaLift

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 7 | OneSidedBound |
| 6 | MainInequality |
| 5 | BesselPoincare、UpperBound |
| 4 | GoodTwists、LowerBound、PoincareMap、ThetaLift |
| 3 | AutomorphicForm、DiscreteSeries、Exchange、JetEstimates |
| 2 | Criterion、ElementaryDivisors、ThetaFunction、YoungDiagram |
| 1 | NumberTheory |
| 0 | LinearAlgebra、ProductFormula、Setting、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 474 |
| 1 | 451 |
| 2 | 371 |
| 3 | 355 |
| 4 | 370 |
| 5 | 339 |
| 6 | 273 |
| 7 | 225 |
| 8 | 227 |
| 9 | 184 |
| 10 | 141 |
| 11 | 119 |
| 12 | 97 |
| 13 | 106 |
| 14 | 124 |
| 15 | 110 |
| 16 | 101 |
| 17 | 84 |
| 18 | 77 |
| 19 | 100 |
| 20 | 112 |
| 21 | 109 |
| 22 | 99 |
| 23 | 134 |
| 24 | 138 |
| 25 | 154 |
| 26 | 110 |
| 27 | 113 |
| 28 | 170 |
| 29 | 165 |
| 30 | 157 |
| 31 | 188 |
| 32 | 172 |
| 33 | 148 |
| 34 | 104 |
| 35 | 71 |
| 36 | 85 |
| 37 | 83 |
| 38 | 103 |
| 39 | 112 |
| 40 | 134 |
| 41 | 125 |
| 42 | 163 |
| 43 | 183 |
| 44 | 158 |
| 45 | 163 |
| 46 | 153 |
| 47 | 154 |
| 48 | 144 |
| 49 | 148 |
| 50 | 151 |
| 51 | 173 |
| 52 | 151 |
| 53 | 159 |
| 54 | 158 |
| 55 | 144 |
| 56 | 112 |
| 57 | 86 |
| 58 | 96 |
| 59 | 100 |
| 60 | 90 |
| 61 | 66 |
| 62 | 85 |
| 63 | 84 |
| 64 | 74 |
| 65 | 76 |
| 66 | 78 |
| 67 | 56 |
| 68 | 53 |
| 69 | 44 |
| 70 | 44 |
| 71 | 32 |
| 72 | 24 |
| 73 | 46 |
| 74 | 90 |
| 75 | 104 |
| 76 | 89 |
| 77 | 73 |
| 78 | 62 |
| 79 | 57 |
| 80 | 57 |
| 81 | 56 |
| 82 | 50 |
| 83 | 36 |
| 84 | 31 |
| 85 | 25 |
| 86 | 22 |
| 87 | 15 |
| 88 | 14 |
| 89 | 14 |
| 90 | 14 |
| 91 | 12 |
| 92 | 9 |
| 93 | 8 |
| 94 | 7 |
| 95 | 5 |
| 96 | 4 |
| 97 | 6 |
| 98 | 7 |
| 99 | 5 |
| 100 | 5 |
| 101 | 8 |
| 102 | 7 |
| 103 | 6 |
| 104 | 5 |
| 105 | 4 |
| 106 | 5 |
| 107 | 3 |
| 108 | 3 |
| 109 | 2 |
| 110 | 2 |
| 111 | 1 |
| 112 | 1 |
| 113 | 1 |
| 114 | 1 |
| 115 | 1 |
| 116 | 1 |

高さの上位（New）：

- 116：`New.grh`（New.OneSidedBound）
- 115：`New.eventually_primeRemainder_le_rpow`（New.OneSidedBound）
- 114：`New.eventually_primeRemainder_natCast_le`（New.OneSidedBound）
- 113：`New.Data.primeRemainder_le`（New.OneSidedBound）
- 112：`New.star_inequality`（New.MainInequality.MainInequality）
- 111：`New.Data.integral_forms_long_of_signedIndexAtLe`（New.LowerBound.TheoremC）
- 110：`New.Data.heightLe_liftDeterminant_ratio`（New.LowerBound.LiftDeterminantHeight）
- 110：`New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer`（New.LowerBound.AuxiliaryFormSpanning）
- 109：`New.Data.span_short_lifts_eq_top`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 109：`New.Data.isComparisonOperator_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 108：`New.Data.inner_goodLift_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 108：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 108：`New.Data.lowerChain_integral_and_weylNormSq_le`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 107：`New.Data.adjoint_glue_goodLift`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 107：`New.Data.heightLe_chainDeterminant_one_div`（New.LowerBound.ChainDeterminantHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [11490]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [11464]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [11446]  (OneSidedBound)
      New.Data.primeRemainder_le  [11205]  (OneSidedBound)
        New.star_inequality  [11134]  (MainInequality.MainInequality)
          New.Data.integral_forms_long_of_signedIndexAtLe  [4607]  (LowerBound.TheoremC)
            New.exists_isRegularFamily  [1951]  (LowerBound.RegularFamily)
              New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1950]  (LowerBound.RegularFamily.TwistAtOnePrime)
                New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData  [1151]  (LowerBound.RegularFamily.DenominatorForLifts)
                  New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData  [1133]  (LowerBound.RegularFamily.DenominatorForLifts)
                    New.Selmer.summand_defect_le_at_place  [527]  (LowerBound.RegularFamily.CrystallineDefectData)
                      New.Selmer.normLength_dualDefect_le_of_isSummandClass  [503]  (GoodTwists.LiftRepresentations.CrystallineDefect)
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
                        New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [45]  (GoodTwists.LiftRepresentations.CrystallineDefect)
                          New.Lift.hasCupExponent_of_isTameType  [44]  (GoodTwists.Lifting.CupOrthogonalityBounds)
                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [37]  (GoodTwists.Lifting.SafeMoves)
                          New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [24]  (GoodTwists.Lifting.SafeMoves)
                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (GoodTwists.Lifting.SidePoints)
                          New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (GoodTwists.Lifting.SidePoints)
                    New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm  [520]  (GoodTwists.Denominators.RibetOperators)
                      New.Selmer.exists_isCommonRibetElement_ellVal_le  [218]  (GoodTwists.Denominators.RibetOperators)
                        New.Selmer.ribet_columns  [217]  (GoodTwists.Denominators.RibetElement)
                          New.Selmer.exists_isCommonRibetElement_addVal_le  [135]  (GoodTwists.Ribet.RibetLemma)
                            New.Selmer.nonempty_characterRows  [33]  (GoodTwists.Ribet.RibetMatrices)
                            New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [28]  (GoodTwists.Ribet.RibetLemma)
                              New.Selmer.exists_ribet_element_of_tied_rows  [16]  (GoodTwists.Ribet.RibetMethod)
                          New.Selmer.mainLatticeSelmerBound_spec  [18]  (GoodTwists.Denominators.RibetElement)
                      New.Selmer.exists_taylorWilesPlaces_hasRootChain  [143]  (GoodTwists.Denominators.TaylorWilesPlaces)
                        New.Selmer.exists_isPrimeTriangle  [125]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                          New.Selmer.exists_isPrimeTriangle_on_testPoints  [124]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                            New.Selmer.exists_isPrimeTriangle_on_testPoints_exact  [122]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                              New.Selmer.TriangleEntry.exists_forall_mayFollow  [33]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_mayFollow  [27]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                              New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow  [15]  (GoodTwists.PrimeTriangles.TrianglePrimes)
                        New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt  [17]  (GoodTwists.Denominators.TaylorWilesPlaces)
                      New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm  [135]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                        New.Patching.BaseLevel.tiedTopCoefficient_spec  [122]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                          New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm  [119]  (GoodTwists.AuxiliaryHecke.AuxiliaryPrimeTie)
                            New.Patching.BaseLevel.exists_deformed_norm_family_of_higman  [106]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                              New.Patching.BaseLevel.deformedNormFamily_spec  [66]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                                New.Patching.BaseLevel.tameTraceDerivative_spec  [47]  (GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily)
                    New.Selmer.baseLevelOfLabels_spec  [25]  (GoodTwists.LiftRepresentations.BaseLevelOfLabel)
                New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [545]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                  New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [543]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                    New.Selmer.exists_anticyclotomic_twist  [377]  (GoodTwists.Selmer.GeneralTheorem)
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
                    New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [65]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                      New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [62]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                        New.Data.CriticalPair.criticalTwistMeasure_spec  [35]  (LowerBound.RegularFamily.Twisting.ClassSums)
                          New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart  [19]  (LowerBound.RegularFamily.Twisting.ClassSums)
                            New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart  [15]  (ThetaLift.PairLifts.AlgebraicPartIntegrality)
                    New.Selmer.exists_selmerData_isTorsionLevel  [29]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                      New.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum  [28]  (LowerBound.RegularFamily.Twisting.MainSummands)
                New.Selmer.mainSummandRep_spec  [35]  (GoodTwists.LiftRepresentations.RowsFromEigensystems)
                  New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [31]  (GoodTwists.LiftRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike  [29]  (GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels)
            New.Data.heightLe_liftDeterminant_ratio  [1003]  (LowerBound.LiftDeterminantHeight)
              New.Data.heightLe_inv_heckeValueProd_div  [374]  (LowerBound.HeckeValues.InverseRatioHeight)
                New.Data.heightLe_inv_ratio  [359]  (LowerBound.HeckeValues.InverseRatioHeight)
                  New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift  [321]  (LowerBound.HeckeValues.TestFormPairings)
                    New.Data.sharpnessVacuumScale_spec  [258]  (JetEstimates.Sharpness.AdmissibleData)
                      New.Data.sharpnessVacuumScale_spec_of_degreeConditions  [242]  (JetEstimates.Sharpness.AdmissibleData)
                        New.sharpnessVacuumScale_spec_of_tightFrame  [158]  (JetEstimates.Sharpness.BoundAttained)
                          New.leastValLE_twelve_of_couplings  [129]  (JetEstimates.Sharpness.GeneralCases)
                            New.CMLattice.leastValLE_six_of_isCouplingFamily  [51]  (ThetaFunction.LeastValuation)
                              New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [46]  (ThetaFunction.LeastValuation.Couplings)
                                New.IsCouplingFamily.norm_coeff_pairExponent  [29]  (ThetaFunction.LeastValuation.Couplings)
                                  New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (ThetaFunction.LeastValuation.Couplings)
                            New.CMLattice.leastValLE_of_unit_coefficients  [26]  (ThetaFunction.LeastValuation)
                              New.CMLattice.katz_divisibility_bound  [18]  (ThetaFunction.CurveTheta.OneCurve)
                          New.exists_le_norm_coeff_indicatorDatum  [16]  (JetEstimates.Sharpness.IndicatorValuations)
                        New.Data.SharpnessDegreeConditions.hasSharpnessCouplings  [37]  (JetEstimates.Sharpness.AdmissibleData)
                          _private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings  [35]  (JetEstimates.Sharpness.AdmissibleData)
                        New.Data.levelFrame_spec  [17]  (JetEstimates.Sharpness.LevelFrame)
                    New.Data.monomialKernelTestForm_spec  [27]  (LowerBound.HeckeValues.TestFormPairings)
                  New.Data.heightLe_norm_normalizedPairLift_sq  [23]  (LowerBound.HeckeValues.UntwistedLiftNormHeight)
                    New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize  [17]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
              New.Data.isComparisonOperator_comparisonOp  [297]  (LowerBound.ComparisonOperators.OperatorHeight)
                New.Rows.periodLift_injective  [88]  (LowerBound.ComparisonOperators.GluingMaps)
                  New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [86]  (LowerBound.ComparisonOperators.ProductsSpan)
                    New.Data.carrierCoefficientIntegral_spec  [34]  (LowerBound.ComparisonOperators.ProductsSpan)
                New.Rows.isIntegralAndSmall_firstFactor  [24]  (LowerBound.ComparisonOperators.FirstFactorPairings)
                  New.Data.leftSideSeriesScale_spec  [23]  (LowerBound.CarrierForms.FirstFactorBounds)
                New.Rows.twistFactor_mul_inner_adjoint_glue  [23]  (LowerBound.ComparisonOperators.GluingMaps)
                  New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (LowerBound.ComparisonOperators.GluingMap)
                New.Data.isOrthogonalToFalseLifts_comparisonOp  [17]  (LowerBound.ComparisonOperators.OperatorHeight)
                  New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [16]  (LowerBound.ComparisonOperators.GluingMaps)
                    New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [15]  (LowerBound.ComparisonOperators.GluedFalseLiftPeriods)
                New.Data.hasWeightNormSqLeIf_stackedDetProd  [16]  (LowerBound.ComparisonGeometry.LineCoordinates)
                New.Data.normSqAt_comparisonOp_le  [16]  (LowerBound.ComparisonOperators.OperatorHeight)
              New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [139]  (LowerBound.FalseLifts.PeriodVanishing)
                New.Rows.stdClassSum_gramForm_eq_zero  [135]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                  New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [134]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                    New.Rows.descentsVanish_hyperbolicSum  [129]  (LowerBound.FalseLifts.DescentTowerVanishing)
                      New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [107]  (LowerBound.FalseLifts.InitialDescentVanishing)
                        New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [41]  (LowerBound.FalseLifts.DescentKernelAverages)
                        New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [36]  (LowerBound.FalseLifts.InitialDescentVanishing)
                      New.SiegelWeil.descentsVanish_add_planes  [19]  (LowerBound.FalseLifts.HyperbolicPlaneStep)
              _private.New.LowerBound.LiftDeterminantHeight.0.New.Data.heightLe_det_liftCompression_div  [24]  (LowerBound.LiftDeterminantHeight)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [17]  (LowerBound.ComparisonOperators.OperatorHeight)
              New.Rows.exists_gluingLattices  [24]  (LowerBound.ComparisonOperators.GluingData)
                New.Rows.DividedSplitting.exists_isGlued  [23]  (LowerBound.ComparisonGeometry.GluedLattices)
            New.Exchange.exchange_identity  [304]  (Exchange.ExchangeIdentity)
              New.Exchange.exchange_of_matches  [94]  (Exchange.PlaneDescent.StandardExchange)
                New.Exchange.exists_standardExchangeAt_of_even_rank  [85]  (Exchange.PlaneDescent.StandardExchange)
                  New.Exchange.IsWittBump.standardExchangeAt_spec  [42]  (Exchange.TopOfTower.ArchimedeanData)
              New.Exchange.standardExchangeAt_of_periodIdentity  [59]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                New.Exchange.centreCoeff_eq_mul_of_isPeriodIdentity  [47]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                  _private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_zero_outsideRealClass  [20]  (Exchange.TopOfTower.ParabolicThetaPeriods)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [19]  (Exchange.TopOfTower.FourierVanishingOutsideNegativeCone)
                      New.Exchange.exists_isometry_fock_functional_eq_zero  [15]  (Exchange.TopOfTower.FourierVanishingOutsideNegativeCone)
                  _private.New.Exchange.TopOfTower.ParabolicThetaPeriods.0.New.Exchange.centreCoeff_eq_mul_at_selfDualGram  [16]  (Exchange.TopOfTower.ParabolicThetaPeriods)
              New.Exchange.exists_normalizedEqualRankPeriod_eq_const  [47]  (Exchange.EqualRankPeriod.NormalizedPeriod)
                New.Exchange.exists_cone_scaling_ramifiedThetaIntegral  [27]  (Exchange.EqualRankPeriod.ConeImage)
                New.Exchange.exists_positive_normalizedEqualRankPeriod_const  [16]  (Exchange.EqualRankPeriod.NormalizedPeriod)
              New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference  [21]  (Exchange.MatchedFunctions.EquivariantDifference)
            New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer  [177]  (LowerBound.AuxiliaryFormSpanning)
              New.Data.span_short_lifts_eq_top  [175]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.flatRestriction_range_eq_top  [66]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [65]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [63]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [52]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [51]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [35]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                            New.Exchange.norm_realConv_translatedCoeff_le  [29]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                              New.Exchange.norm_poincare_period_sub_le  [22]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
                New.Data.lowerChain_integral_and_weylNormSq_le  [66]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.SpanningForms)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [15]  (LowerBound.AuxiliaryForms.SpanningForms)
            New.Data.exists_transfersPeriods_first_last  [140]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.exists_transfersPeriods_of_turn  [112]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.Corner.IsTurn.isPathDatum_turned  [35]  (LowerBound.AuxiliaryForms.TurnedPathData)
                New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurnKernels)
              New.Data.firstLastPathDatum_spec  [23]  (LowerBound.AuxiliaryForms.DiagonalTurns)
            New.Data.heightLe_chainDeterminant_one_div  [96]  (LowerBound.ChainDeterminantHeight)
              New.Data.exists_chainDeterminant_one_div_eq  [90]  (LowerBound.ChainDeterminantHeight)
                New.Data.exists_div_chainDeterminant_one_eq  [89]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                  New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [87]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                    New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [34]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                      New.Data.exists_inner_chain_eq  [31]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                        New.Data.exists_inner_weightedChain_eq  [16]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                          New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (LinearAlgebra.WeightedTriangleChains)
                    New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm  [18]  (LowerBound.ChainDeterminants.RallisHeckeOperator)
            New.Data.exists_isTriangle  [74]  (LowerBound.ChainDeterminants.ChainGramForms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [32]  (LowerBound.ChainDeterminants.ChainGramForms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [47]  (Exchange.Squares)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [42]  (Exchange.Squares)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [28]  (Exchange.Squares)
            New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale  [32]  (Exchange.DefiniteClassSums)
              New.Exchange.exists_twistedClassSum_comparison  [26]  (Exchange.DefiniteSpace.DeterminantKernels)
                New.Exchange.standardFrameDeterminantPoly_classSum  [24]  (Exchange.DefiniteSpace.DeterminantKernels)
                  New.Exchange.standardFrameDeterminantPoly_circleMean_and_eval  [18]  (Exchange.DefiniteSpace.DeterminantKernels)
            New.Rows.modKernelScale_spec  [16]  (ThetaLift.Kernels.DefiniteKernelSize)
            New.Data.isBranchingPairing_lastPathBranching  [16]  (LowerBound.AuxiliaryForms.LastPathData)
            New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe  [16]  (ProductFormula.ProductFormula)
            New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.PairLifts.CharacterLiftNorm)
          New.Data.localSourceModule_spec  [979]  (UpperBound.Divisibility.LocalDivisibility)
            New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [611]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
              New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [607]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [570]  (AutomorphicForm.SourceForms.HeckeEdgeCoordinates)
                  New.FrobeniusCycle.elementary_divisors  [491]  (ElementaryDivisors.ElementaryDivisorTheorem)
                    New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator  [472]  (ElementaryDivisors.ElementaryDivisorTheorem)
                      New.FrobeniusCycle.colengthDvd_range_pairingMap_mul_edgeRestriction  [439]  (ElementaryDivisors.Factorization.Colength)
                        New.FrobeniusCycle.exists_edgeConditionData  [327]  (ElementaryDivisors.Factorization.EdgeConditions)
                          New.FrobeniusCycle.defectAverage_spec  [106]  (ElementaryDivisors.Averaging.AveragingMap)
                            New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [29]  (ElementaryDivisors.Averaging.AveragingMap)
                              New.FrobeniusCycle.abs_weight_div_sub_defect_le  [28]  (ElementaryDivisors.Averaging.AveragingMap)
                                New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [19]  (ElementaryDivisors.Averaging.FrobeniusFactors)
                            New.Average.invariantAverage_spec  [25]  (LinearAlgebra.LeviSchur.InvariantAverage)
                          New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (ElementaryDivisors.Pieri.RootLemma)
                            New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (ElementaryDivisors.Pieri.RootLemma)
                              New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (ElementaryDivisors.Pieri.RootLemma)
                          New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [66]  (ElementaryDivisors.BoundedDefect.DefectCount)
                            New.FrobeniusCycle.exists_defectSlabDegrees  [31]  (ElementaryDivisors.BoundedDefect.DefectLatticePoints)
                              New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [27]  (ElementaryDivisors.BoundedDefect.DefectLatticePoints)
                            New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [22]  (ElementaryDivisors.BoundedDefect.DefectCount)
                              New.prod_mul_volume_real_inter_degreeSlab  [19]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                                New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                        New.FrobeniusCycle.exists_basis_det_dvd  [54]  (ElementaryDivisors.Factorization.EndDeterminants)
                          New.FrobeniusCycle.sum_finrank_deepForms_le  [48]  (ElementaryDivisors.DeepForms.Dimension)
                            New.FrobeniusCycle.exists_monomialWeight_ge_of_mem_deepForms  [41]  (ElementaryDivisors.DeepForms.Dimension)
                        New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (ElementaryDivisors.Factorization.NearInverse)
            New.Data.gaugeLe_compositeLift_at_N  [89]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
              New.Data.gluedDoubleLiftChainFactor_spec  [53]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [28]  (ThetaLift.UpperRow.LiftLawsModuloN)
              New.Data.gaugeLe_compositeLift_at_N_mul  [20]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
            New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [70]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
              New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [66]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [56]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                  New.Data.IsWeakChainDatum.datumTransferProduct_spec  [36]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                    New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [18]  (UpperBound.Divisibility.NeighborLiftValuation)
            New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss  [68]  (JetEstimates.Divisibility.VacuumJetBounds)
              New.Parameters.norm_jet_minorProd_le_of_charges_factorialLoss  [58]  (JetEstimates.Divisibility.MinorJetDivisibility)
                New.exists_congruenceDirectionInputs  [35]  (JetEstimates.Divisibility.NullFrames)
            New.Data.le_divisibilityBound  [28]  (UpperBound.Divisibility.GainComparison)
            New.Data.upIntegralExponent_spec  [17]  (UpperBound.Divisibility.LevelPrime.ColengthAtLevel)
              New.Data.colengthDvd_comap_upOperator_pow  [16]  (AutomorphicForm.SourceForms.LevelPrimeColength)
          New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [613]  (MainInequality.Application.SecondMoment)
            New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [610]  (MainInequality.Application.SecondMoment)
              New.BesselSeriesData.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [427]  (PoincareMap.SecondMoment)
                New.BesselSeriesData.sum_secondMoment_le  [421]  (PoincareMap.SecondMoment)
                  New.BesselSeriesData.secondMoment_fixer_isOpenElement_le  [389]  (PoincareMap.AmplitudeBlocks.FixerBounds)
                    New.BesselSeriesData.linkSecondMoment_isOpenElement_le  [386]  (PoincareMap.MainTerm.OpenCellMoment)
                      New.BesselSeriesData.sum_norm_sum_cosetAmplitude_sq_le  [344]  (PoincareMap.MainTerm.OpenCellMoment)
                        New.BesselSeriesData.re_sum_bandLimit_mul_sieveForm_le  [103]  (PoincareMap.MainTerm.GlobalSieve)
                          New.BesselSeriesData.densitySum_le  [27]  (PoincareMap.MainTerm.GlobalSieve)
                            New.BesselSeriesData.densitySum_succ_le_mul_densitySum_add  [26]  (PoincareMap.MainTerm.GlobalSieve)
                              New.BesselSeriesData.densitySum_succ_le  [22]  (PoincareMap.MainTerm.GlobalSieve)
                                New.BesselSeriesData.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (PoincareMap.MainTerm.AdelicPoisson)
                          _private.New.PoincareMap.MainTerm.GlobalSieve.0.New.BesselSeriesData.boundsDecay_prod_of_frequencyScaleBound_le  [27]  (PoincareMap.MainTerm.GlobalSieve)
                            New.BesselSeriesData.sum_frequencies_le  [25]  (PoincareMap.MainTerm.AdelicPoisson)
                              New.sum_height_inv_cube_le  [19]  (NumberTheory.Fields.FrequencySums)
                                New.sum_weight_filter_denominator_eq_le  [17]  (NumberTheory.Fields.FrequencySums)
                        New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [66]  (PoincareMap.MainTerm.SiegelStep.Gram)
                          New.BesselSeriesData.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [61]  (PoincareMap.MainTerm.SiegelStep)
                            New.BesselSeriesData.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [30]  (PoincareMap.MainTerm.SiegelStep)
                              New.BesselSeriesData.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [24]  (PoincareMap.MainTerm.SiegelStep)
                                New.BesselSeriesData.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [22]  (PoincareMap.MainTerm.Localization)
                            New.BesselSeriesData.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (PoincareMap.MainTerm.SiegelStep)
                        New.BesselSeriesData.IsFillingData.sieveSystem_vectorFixerOnPlaces  [44]  (PoincareMap.MainTerm.FiniteSieve.SieveSystem)
                        New.BesselSeriesData.IsFillingData.vectorFixerOnPlaces_spec  [29]  (PoincareMap.MainTerm.FiniteSieve.FixedLines)
              New.Data.filling_hasBesselLocalBounds  [146]  (BesselPoincare.LocalBesselSystems)
                New.Data.besselSystem_hasLocalBounds  [145]  (BesselPoincare.LocalBesselSystems)
                  New.Floors.cutBesselLocalCorrelation_spec  [137]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
                    New.Floors.RealPlaceSizes.gauge  [27]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
                      New.Floors.RealPlaceSizes.commonVectorBound_spec  [16]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
                    New.Floors.IsCutBessel.hasDeepVector_of_notMem  [19]  (PoincareMap.LocalDensities.RealPlace.RealShells)
                    New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (PoincareMap.LocalDensities.RealPlace.RealBandLimits)
                    New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (PoincareMap.LocalDensities.RealPlace.RealPlaceGauge)
          New.Data.seesaw_identity  [482]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.gluedVacuumScale_seesawDatum_spec  [172]  (UpperBound.Seesaw.AdmissibleChainData)
              New.Data.gluedVacuumScale_spec  [163]  (UpperBound.Seesaw.AdmissibleChainData)
                New.Data.evaluatedDatumScale_spec  [159]  (UpperBound.Seesaw.AdmissibleChainData)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [142]  (UpperBound.Seesaw.AdmissibleChainData)
                    New.Seesaw.isAdmissibleEval_finEval  [120]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.vacuumProjectionScale_spec  [29]  (ThetaLift.EdgePairs.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (ThetaLift.EdgePairs.NeighbourVacuum)
            New.Data.lowerChainCutScale_spec  [102]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [70]  (UpperBound.Seesaw.UnfoldingStages)
            New.Data.exists_unfoldStage_eq_algFormCoeff  [24]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [22]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
                _private.New.UpperBound.Seesaw.UnfoldingStageEvaluation.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn  [16]  (UpperBound.Seesaw.UnfoldingStageEvaluation)
          New.BesselSeriesData.enorm_amplitudeSum_mul_le  [373]  (PoincareMap.RemainingTerms.Sum)
            New.BesselSeriesData.enorm_amplitudeSum_le_tsum_termSize  [372]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
              New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound  [366]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound_top  [203]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.BesselSeriesData.enorm_integral_besselKernel_le  [184]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [181]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [179]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [171]  (PoincareMap.RealPlace.OpenCell.OpenCellPairing)
                          New.BesselSystem.openCellBound_spec  [127]  (PoincareMap.RealPlace.OpenCell.OpenCellBound)
                            New.BesselSystem.gramKernelBound_spec  [108]  (PoincareMap.RealPlace.OpenCell.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [83]  (PoincareMap.RealPlace.OpenCell.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [77]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [68]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                    New.RealPlace.lintegral_lintegral_gramSection_le  [37]  (PoincareMap.RealPlace.OpenCell.SobolevBound)
                                      New.RealPlace.lintegral_gramSection_le  [33]  (PoincareMap.RealPlace.OpenCell.MeanValue)
                                        New.RealPlace.leGramFibre_gramSectionMeasure  [28]  (PoincareMap.RealPlace.OpenCell.MeanValue)
                New.BesselSeriesData.enorm_amplitudeSum_le_of_termDiscNorm_le  [152]  (PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize)
                  New.BesselSeriesData.tsum_amplitudeMajorant_orbit_le  [132]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                    New.BesselSeriesData.sq_tsum_amplitudeMajorant_doubleCoset_le  [129]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                      New.BesselSeriesData.tsum_schurIntegral_le  [126]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                        New.BesselSeriesData.schurProductMajorant_spec  [46]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                          New.BesselSeriesData.HasCellRank.schurLocalMajorant_spec  [34]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                            New.BesselSeriesData.schurLocalMajorant_spec_of_mem_frameBox  [33]  (PoincareMap.RemainingTerms.Schur.SchurOrbit)
                              New.RealPlace.volumeRatioMajorant_spec  [32]  (PoincareMap.RemainingTerms.Schur.OneRealPlace)
          New.BesselSeriesData.sum_termSize_mul_le  [198]  (PoincareMap.RemainingTerms.PairSizeBounds)
            New.BesselSeriesData.sum_pairDiscriminant_inv_le  [186]  (PoincareMap.RemainingTerms.Count.Count)
              New.BesselSeriesData.sum_pairDiscriminant_inv_le_tsum  [108]  (PoincareMap.RemainingTerms.Count.Count)
                New.BesselSeriesData.encard_setOf_isNearTermAt_and_le_termLattice_le  [96]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                  New.BesselSeriesData.IsFrameSet.encard_le  [90]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                    _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.IsFrameSet.encard_le_of_frameProducts_eq  [80]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                      New.BesselSeriesData.IsFrameSet.encard_le_of_le_termLattice  [73]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                        New.BesselSeriesData.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [54]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                          New.BesselSeriesData.IsFrameSet.encard_le_of_framePartX₀_eq  [33]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                            New.BesselSeriesData.IsFrameSet.encard_le_of_sharedVectors_eq  [20]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
                              _private.New.PoincareMap.RemainingTerms.Count.FramesOverLattice.0.New.BesselSeriesData.exists_frameImage_mul_eq_of_sub_mem  [16]  (PoincareMap.RemainingTerms.Count.FramesOverLattice)
              New.BesselSeriesData.sum_discriminant_inv_le  [69]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                New.BesselSeriesData.sum_tsum_discWeightIfRowVanishes_le  [48]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
                  New.BesselSeriesData.tsum_index_saturatedLattice_le  [18]  (PoincareMap.RemainingTerms.Count.LatticesOfCorank)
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
          New.Data.hasAmplitudeBlocks_scaledPoincare  [82]  (BesselPoincare.AmplitudeBlocks)
            New.Data.poincare_eq_poincareMap_comp  [46]  (BesselPoincare.Map)
              New.Data.poincareAt_besselPoint_besselForm  [45]  (BesselPoincare.Map)
                New.BesselSeriesData.MatchesGradedSpace.integral_poincareSeries_eq_period_of_average  [43]  (PoincareMap.Map)
          New.BesselSeriesData.nonempty_linkSplitting  [74]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
            New.BesselSeriesData.minorNorm_sq_le_linkDiscSq_mul  [40]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
              New.BesselSeriesData.HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal  [21]  (PoincareMap.RemainingTerms.Links.CommonLinkLattice)
                New.BesselSeriesData.le_genIndex_det_of_le_meetNorm  [20]  (PoincareMap.Terms.Contributing.FrameFixers)
                  New.BesselSeriesData.meetNorm_le_genIndex_det  [18]  (PoincareMap.Terms.Contributing.FrameFixers)
          New.Data.besselSystem  [73]  (BesselPoincare.LocalBesselSystems)
            New.Data.besselAveragePoint_spec  [32]  (BesselPoincare.LocalBesselSystems)
              New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec  [25]  (PoincareMap.RealPlace.LargeFunction)
            New.normalizedBesselAverage_spec  [23]  (PoincareMap.RealPlace.CutTailBound)
          New.Data.instHasLevelAndSizeBoundsEFilling  [54]  (BesselPoincare.LevelAndVolume)
            New.Data.scaledSiegelConst_le  [23]  (BesselPoincare.LevelAndVolume)
          New.Parameters.hasNormalForm_atRoot  [52]  (ThetaFunction.ThetaProducts.NormalForm)
            New.CMLattice.exponentAtRoot_spec  [20]  (ThetaFunction.CurveTheta.Exponent)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (DiscreteSeries.Positions.Stationary)
          New.Floors.Gauge.lintegral_le_of_shells  [47]  (PoincareMap.LocalDensities.Places.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [44]  (PoincareMap.LocalDensities.Places.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [38]  (PoincareMap.LocalDensities.Places.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [37]  (PoincareMap.LocalDensities.Places.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [31]  (PoincareMap.LocalDensities.Places.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [29]  (PoincareMap.LocalDensities.Places.OneFrame)
          New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume  [38]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
            New.BesselSeriesData.rowDomains_spec  [21]  (PoincareMap.Terms.Cutoffs.CutoffIntegral)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [38]  (ThetaFunction.JetNormalForm)
          _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt  [37]  (PoincareMap.RemainingTerms.SquareExpansion)
            New.BesselSeriesData.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [17]  (PoincareMap.RemainingTerms.SquareExpansion)
          New.BesselSeriesData.exists_isFillingData  [36]  (PoincareMap.MainTerm.FillingLevel.FillingLevelData)
          New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [35]  (UpperBound.TheoremASpanning)
            New.Data.normSqAt_projectedPoincare_le  [29]  (UpperBound.ProjectedPoincareNorm)
              New.Data.weylNormSq_compositeLift_le  [22]  (UpperBound.Size.CompositeLiftSize)
                New.Data.weylNormSq_restrictedChain_le  [21]  (UpperBound.Size.CompositeLiftSize)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [34]  (BesselPoincare.NearIsometry)
            New.BesselSeriesData.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [29]  (PoincareMap.NearIsometry)
              New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [25]  (PoincareMap.NearIsometry)
                New.BesselSeriesData.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [23]  (PoincareMap.NearIsometry)
                  New.BesselSeriesData.re_sum_coeff_mul_trace_besselTranslate_le  [17]  (PoincareMap.AmplitudeBlocks.BesselTrace)
          New.BesselSeriesData.pairDiscriminant_sq_le  [30]  (PoincareMap.RemainingTerms.Links.Gain)
            New.BesselSeriesData.torsionIndex_mul_discriminant_commonPart_le  [26]  (PoincareMap.RemainingTerms.Links.Gain)
              New.BesselSeriesData.LinkSplitting.one_le_mul_linkDiscSq  [21]  (PoincareMap.RemainingTerms.Links.Gain)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [27]  (PoincareMap.LocalDensities.FinitePlaces.FiniteShells)
          New.BesselSeriesData.exists_lifts_linkDiscSq_le  [26]  (PoincareMap.RemainingTerms.Links.LinkLattice)
          New.BesselSeriesData.card_reducedImage_besselU  [22]  (PoincareMap.Terms.Contributing.ReducedGroups)
            New.BesselSeriesData.mem_reducedImage_besselU  [16]  (PoincareMap.Terms.Contributing.ReducedGroups)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [21]  (JetEstimates.Size.GaloisJetBounds)
            New.Parameters.norm_jet_translate_le  [19]  (JetEstimates.Size.GaloisJetBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (ThetaFunction.TightFrames.ShortVectors)
          New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq  [17]  (PoincareMap.Terms.Contributing.TermStructure)
          New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator  [17]  (PoincareMap.Terms.Cutoffs.Packing)
            New.BesselSeriesData.IsResidueDomain.isBoxPartitionOfUnity  [16]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
              New.BesselSeriesData.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset  [15]  (PoincareMap.Terms.Cutoffs.ReducedPoints)
          New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq  [16]  (ThetaLift.UpperRow.ChainDatumExpansion)
          New.Parameters.norm_jet_jetSeries_le_one  [16]  (JetEstimates.Divisibility.VacuumJetBounds)
          New.Data.signedIndexAtLe_projectedPoincare  [16]  (UpperBound.ProjectedPoincareIndex)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (PoincareMap.LocalDensities.Places.FrameDepth)
      New.eventually_exists_data_scales  [127]  (OneSidedBound)
        New.eventually_exists_data  [126]  (NumberTheory.Fields.DataExistence.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [51]  (NumberTheory.Fields.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.Fields.DataExistence.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.Fields.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 11134（自身を含む）のうち、宣言 10 以上の枝 44 本に属するもの 8477、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2656。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long_of_signedIndexAtLe` | 4607 | GoodTwists 1767、LowerBound 1460、Exchange 458、ThetaLift 412、ThetaFunction 146 |
| `New.Data.localSourceModule_spec` | 979 | ElementaryDivisors 359、NumberTheory 188、LinearAlgebra 133、ThetaLift 80、UpperBound 75 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | 613 | PoincareMap 579、NumberTheory 23、BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| `New.Data.seesaw_identity` | 482 | ThetaLift 300、UpperBound 96、AutomorphicForm 77、NumberTheory 9 |
| `New.BesselSeriesData.enorm_amplitudeSum_mul_le` | 373 | PoincareMap 373 |
| `New.BesselSeriesData.sum_termSize_mul_le` | 198 | PoincareMap 198 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 195 | DiscreteSeries 195 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | 82 | PoincareMap 78、BesselPoincare 4 |
| `New.BesselSeriesData.nonempty_linkSplitting` | 74 | PoincareMap 74 |
| `New.Data.besselSystem` | 73 | PoincareMap 65、BesselPoincare 6、DiscreteSeries 2 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 54 | BesselPoincare 45、PoincareMap 5、Setting 2、NumberTheory 2 |
| `New.Parameters.hasNormalForm_atRoot` | 52 | ThetaFunction 52 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | DiscreteSeries 52 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 47 | PoincareMap 47 |
| `New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` | 38 | PoincareMap 38 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 38 | ThetaFunction 38 |
| `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` | 37 | PoincareMap 37 |
| `New.BesselSeriesData.exists_isFillingData` | 36 | PoincareMap 36 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 35 | UpperBound 9、YoungDiagram 9、ThetaLift 8、AutomorphicForm 5、NumberTheory 3 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 34 | PoincareMap 25、BesselPoincare 5、LinearAlgebra 4 |
| `New.BesselSeriesData.pairDiscriminant_sq_le` | 30 | PoincareMap 30 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 27 | PoincareMap 27 |
| `New.BesselSeriesData.exists_lifts_linkDiscSq_le` | 26 | PoincareMap 26 |
| `New.BesselSeriesData.card_reducedImage_besselU` | 22 | PoincareMap 22 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 21 | ThetaFunction 13、JetEstimates 8 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | ThetaFunction 20 |
| `New.BesselSeriesData.CharsAgree.hasCellRank_of_add_finrank_eq` | 17 | PoincareMap 17 |
| `New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` | 17 | PoincareMap 17 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` | 16 | ThetaLift 16 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 16 | ThetaFunction 14、JetEstimates 1、NumberTheory 1 |
| `New.Data.signedIndexAtLe_projectedPoincare` | 16 | ProductFormula 9、UpperBound 5、ThetaLift 1、AutomorphicForm 1 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | PoincareMap 15 |
| `New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` | 14 | PoincareMap 14 |
| `New.Parameters.exists_isJetConjugation` | 13 | ThetaFunction 13 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` | 13 | PoincareMap 13 |
| `New.BesselSeriesData.HasCellRank.finrank_linkedX₀_add_sub` | 12 | PoincareMap 12 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` | 11 | PoincareMap 11 |
| `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | 11 | AutomorphicForm 11 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 11 | ThetaFunction 11 |
| `New.exists_few_translates_finrank_map_ge` | 10 | LinearAlgebra 10 |
| `New.Data.compositeLiftLogError_le_errorUnit` | 10 | NumberTheory 6、UpperBound 4 |
| `New.Data.trace_heckeOnGood_eq` | 10 | AutomorphicForm 9、Setting 1 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | PoincareMap 10 |
| `New.Parameters.instWeilDataE` | 10 | NumberTheory 10 |
| （共有） | 2245 | PoincareMap 1111、NumberTheory 273、YoungDiagram 162、ThetaFunction 158、AutomorphicForm 131、ThetaLift 131 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3179 | New.Setting.FieldTower |
| `New.Data` | inductive | 2590 | New.Setting.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2259 | New.Setting.FieldTower |
| `New.Data.towerExp` | def | 1910 | New.Setting.AdmissibleData |
| `New.Data.E` | def | 1797 | New.Setting.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1461 | New.Setting.FieldsAndPlaces |
| `New.BesselSeriesData` | inductive | 1411 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.instNumberFieldE` | thm | 1390 | New.Setting.AdmissibleData |
| `New.Data.instIsCMFieldE` | thm | 991 | New.Setting.AdmissibleData |
| `New.Data.m` | def | 866 | New.Setting.AdmissibleData |
| `New.Data.Φ` | def | 822 | New.Setting.AdmissibleData |
| `New.Data.t` | def | 782 | New.Setting.AdmissibleData |
| `New.BesselSeriesData.G` | def | 717 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.RowIndex` | def | 710 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Data.instFintypeRowIndex` | def | 688 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.E` | def | 671 | New.Setting.FieldTower |
| `New.Data.instDecidableEqRowIndex` | def | 640 | New.YoungDiagram.LiftIndicesAndLabels |
| `New.Parameters.instWeilDataE` | def | 607 | New.NumberTheory.Fields.WeilData |
| `New.Parameters.d` | def | 554 | New.Setting.FieldTower |
| `New.Data.n` | def | 553 | New.Setting.AdmissibleData |
| `New.DescentPair.toLevelPlaces` | def | 523 | New.ThetaLift.DescentPair.AuxiliaryPair |
| `New.Floors.PlaceData` | inductive | 491 | New.PoincareMap.LocalDensities.Places.PlaceData |
| `New.BesselSeriesData.Classes` | def | 481 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.DescentPair` | inductive | 460 | New.ThetaLift.DescentPair.AuxiliaryPair |
| `New.BesselSeriesData.ratMiddle` | def | 459 | New.PoincareMap.Data.FillingDataAndTerms |
| `New.Data.TameChar` | inductive | 432 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.Data.InitIndex` | def | 414 | New.Setting.LiftIndices |
| `New.Parameters.instNumberFieldE` | thm | 381 | New.Setting.FieldTower |
| `New.Data.MFoldTwist` | inductive | 380 | New.NumberTheory.Fields.LiftWeightsLevelsAndTwists |
| `New.BesselSeriesData.GFin` | def | 372 | New.PoincareMap.Data.FillingDataAndTerms |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 176 | 90 | New.LowerBound.RegularFamily.DenominatorForLifts |
| `New.star_inequality` | 169 | 37 | New.MainInequality.MainInequality |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 128 | 61 | New.LowerBound.RegularFamily.TwistAtOnePrime |
| `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift` | 125 | 93 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.leftSideSeriesScale_spec` | 120 | 68 | New.LowerBound.CarrierForms.FirstFactorBounds |
| `New.Data.heightLe_inv_ratio` | 117 | 22 | New.LowerBound.HeckeValues.InverseRatioHeight |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 110 | 70 | New.LowerBound.ComparisonOperators.ProductsSpan |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 107 | 120 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.seesaw_identity` | 107 | 55 | New.UpperBound.Seesaw.SeesawIdentity |
| `New.Data.localSourceModule_spec` | 105 | 15 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.gridRestrictionPoint_spec` | 104 | 34 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.heightLe_liftDeterminant_ratio` | 102 | 20 | New.LowerBound.LiftDeterminantHeight |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 101 | 46 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.norm_lastPathPeriod_le` | 101 | 34 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.LowerBound.ComparisonOperators.GluingMapBounds |
| `New.Selmer.exists_isMainSummand_descentPair` | 98 | 77 | New.LowerBound.RegularFamily.MainSummands |
| `New.Data.poincareAt_besselPoint_besselForm` | 97 | 56 | New.BesselPoincare.Map |
| `New.Data.lastPathPeriodDenominator_spec` | 96 | 35 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 94 | 94 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.filling` | 92 | 28 | New.BesselPoincare.LocalBesselSystems |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4983（Lib の閉包 16640 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 1033 |
| `Lib.Adelic` | 919 |
| `Lib.General` | 909 |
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


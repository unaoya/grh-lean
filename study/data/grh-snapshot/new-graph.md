# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：25688。うち New（と Main・Statements）：10155
- New → New の辺：104714。New → Lib の辺：132943
- 輪（2 つ以上のノードの強連結成分）：62
    - 126 ノード：`New.Data`、`New.Data.E`、`New.Data.HasLogBound`、`New.Data.HasLogBound.of_mem_Icc`、`New.Data.HasLogBound.out`、`New.Data.HasLogBound.pos` …
    - 120 ノード：`New.Cohomology.char_eq_zero_of_cyclicClass_eq_zero`、`New.Cohomology.classOfInvariant`、`New.Cohomology.isClassOfInvariant_classOfInvariant_of_exists`、`New.Cohomology.resH2_classOfInvariant`、`New.DiscreteModule.cyclicClass_corestrictH0`、`New.DiscreteModule.resH2_cyclicClass_eq_zero` …
    - 108 ノード：`New.Filling`、`New.Filling.BesselCoord`、`New.Filling.Classes`、`New.Filling.G`、`New.Filling.GFin`、`New.Filling.IsAdmissible` …
    - 54 ノード：`New.Grading`、`New.Grading.J_inv_eq_gradedGram`、`New.Grading.N_ne_zero_and_star_eq`、`New.Grading.Survives`、`New.Grading.adeleMatrix_besselProj`、`New.Grading.besselFin` …
    - 49 ノード：`New.Space.Splitting`、`New.Space.Splitting.card_eq`、`New.Space.Splitting.conjTranspose_coord`、`New.Space.Splitting.conjTranspose_iAdelic_mul_stdForm_mul`、`New.Space.Splitting.conjTranspose_iCoord`、`New.Space.Splitting.conjTranspose_kAdelic_mul_stdForm_mul` …
    - 48 ノード：`New.Lift.Chart`、`New.Lift.Chart.E`、`New.Lift.Chart.S`、`New.Lift.Chart.adicBasis`、`New.Lift.Chart.ainfToBPlus_mem_bicommutant`、`New.Lift.Chart.associated_E_xi` …
    - 38 ノード：`New.Lift.KummerChart.JumpLattice`、`New.Lift.KummerChart.JumpLattice.Ambient`、`New.Lift.KummerChart.JumpLattice.Functional`、`New.Lift.KummerChart.JumpLattice.Hom`、`New.Lift.KummerChart.JumpLattice.Hom.wittMap`、`New.Lift.KummerChart.JumpLattice.ainfLattice` …
    - 35 ノード：`New.Modulus`、`New.Modulus.IsGenerator`、`New.Modulus.IsGenerator.apply_of_notMem`、`New.Modulus.IsGenerator.mem`、`New.Modulus.IsGenerator.reduction_eq_zero_iff`、`New.Modulus.ResidueRing` …
    - 34 ノード：`New.Variety.ResiduePlace`、`New.Variety.ResiduePlace.PlaceField`、`New.Variety.ResiduePlace.ValuativeLift`、`New.Variety.ResiduePlace.ValuativeLift.absolutely_flat`、`New.Variety.ResiduePlace.ValuativeLift.isAlgClosed_residueField`、`New.Variety.ResiduePlace.ValuativeLift.isProperOver` …
    - 30 ノード：`New.Variety.PadicTest`、`New.Variety.PadicTest.Cell`、`New.Variety.PadicTest.Index`、`New.Variety.PadicTest.ProdRing`、`New.Variety.PadicTest.TiltRing`、`New.Variety.PadicTest.algFunctor` …

## 1. New のフォルダの間の辺

行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。

順向きの辺 20450、逆向きの辺 21117（50.8%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| OneLift | 775 | 65 |
| Determinant | 1047 | 59 |
| Reduction | 575 | 46 |
| UpperBound | 2018 | 44 |
| Congruences | 1674 | 43 |
| Spanning | 3014 | 33 |
| Derivatives | 735 | 24 |
| Appendix | 315 | 3 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | OneLift | Determinant | Reduction | UpperBound | Congruences | Spanning | Derivatives | Appendix | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **OneLift** |  | 186 | 5633 | 3766 | 4 | 4 | 559 |  |  |
| **Determinant** | 62 |  | 5305 | 3113 | 1 | 15 | 344 | 3 |  |
| **Reduction** | 5 | 9 |  | 435 |  | 24 | 25 |  | 2 |
| **UpperBound** | 4 |  | 9409 |  |  | 5 | 594 |  |  |
| **Congruences** | 99 | 79 | 3883 | 1077 |  | 16 | 288 |  |  |
| **Spanning** |  | 16 | 1972 | 1109 |  |  | 93 | 35 |  |
| **Derivatives** |  |  | 3380 | 13 |  |  |  |  |  |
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
| 0 | 386 |
| 1 | 378 |
| 2 | 307 |
| 3 | 290 |
| 4 | 328 |
| 5 | 281 |
| 6 | 222 |
| 7 | 208 |
| 8 | 197 |
| 9 | 174 |
| 10 | 113 |
| 11 | 94 |
| 12 | 83 |
| 13 | 99 |
| 14 | 106 |
| 15 | 91 |
| 16 | 99 |
| 17 | 96 |
| 18 | 90 |
| 19 | 100 |
| 20 | 108 |
| 21 | 79 |
| 22 | 68 |
| 23 | 71 |
| 24 | 55 |
| 25 | 64 |
| 26 | 57 |
| 27 | 56 |
| 28 | 47 |
| 29 | 35 |
| 30 | 16 |
| 31 | 20 |
| 32 | 11 |
| 33 | 16 |
| 34 | 10 |
| 35 | 4 |
| 36 | 6 |
| 37 | 10 |
| 38 | 33 |
| 39 | 36 |
| 40 | 30 |
| 41 | 57 |
| 42 | 90 |
| 43 | 120 |
| 44 | 120 |
| 45 | 79 |
| 46 | 183 |
| 47 | 196 |
| 48 | 192 |
| 49 | 213 |
| 50 | 176 |
| 51 | 155 |
| 52 | 165 |
| 53 | 242 |
| 54 | 293 |
| 55 | 263 |
| 56 | 254 |
| 57 | 187 |
| 58 | 152 |
| 59 | 126 |
| 60 | 112 |
| 61 | 112 |
| 62 | 99 |
| 63 | 86 |
| 64 | 58 |
| 65 | 64 |
| 66 | 83 |
| 67 | 97 |
| 68 | 116 |
| 69 | 94 |
| 70 | 88 |
| 71 | 74 |
| 72 | 91 |
| 73 | 85 |
| 74 | 66 |
| 75 | 67 |
| 76 | 95 |
| 77 | 106 |
| 78 | 83 |
| 79 | 73 |
| 80 | 58 |
| 81 | 49 |
| 82 | 58 |
| 83 | 44 |
| 84 | 41 |
| 85 | 36 |
| 86 | 33 |
| 87 | 20 |
| 88 | 21 |
| 89 | 16 |
| 90 | 16 |
| 91 | 11 |
| 92 | 10 |
| 93 | 9 |
| 94 | 11 |
| 95 | 12 |
| 96 | 11 |
| 97 | 10 |
| 98 | 8 |
| 99 | 10 |
| 100 | 9 |
| 101 | 7 |
| 102 | 6 |
| 103 | 8 |
| 104 | 9 |
| 105 | 8 |
| 106 | 6 |
| 107 | 4 |
| 108 | 6 |
| 109 | 3 |
| 110 | 4 |
| 111 | 4 |
| 112 | 2 |
| 113 | 2 |
| 114 | 1 |
| 115 | 1 |
| 116 | 1 |
| 117 | 1 |
| 118 | 1 |
| 119 | 1 |
| 120 | 1 |

高さの上位（New）：

- 120：`New.grh`（New.Reduction.OneSidedBound）
- 119：`New.eventually_primeRemainder_le_rpow`（New.Reduction.OneSidedBound）
- 118：`New.eventually_primeRemainder_natCast_le`（New.Reduction.OneSidedBound）
- 117：`New.Data.primeRemainder_le`（New.Reduction.OneSidedBound）
- 116：`New.star_inequality`（New.Reduction.MainInequality）
- 115：`New.Data.integral_forms_long`（New.Determinant.Twist.LongForms）
- 114：`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`（New.Determinant.Twist.LongForms）
- 113：`New.Data.exists_span_isAuxiliaryForm_eq_top`（New.Determinant.Twist.LongForms）
- 113：`New.Data.heightLe_liftDeterminant_ratio`（New.OneLift.LiftVolumeHeight）
- 112：`New.Data.exists_span_short_lifts_eq_top`（New.Determinant.AuxiliaryForms.SpanningForms）
- 112：`New.Data.isComparisonOperator_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 111：`New.Data.exists_lowerChain_integral_and_weylNormSq_le`（New.Determinant.AuxiliaryForms.SpanningForms）
- 111：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.OneLift.LiftVolumeHeight）
- 111：`New.Data.heckeValueProd_div_eq`（New.OneLift.LiftVolumeHeight）
- 111：`New.Data.inner_goodLift_comparisonOp`（New.OneLift.LiftVolumeHeight）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [10155]  (Reduction.OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [10133]  (Reduction.OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [10117]  (Reduction.OneSidedBound)
      New.Data.primeRemainder_le  [9754]  (Reduction.OneSidedBound)
        New.star_inequality  [9707]  (Reduction.MainInequality)
          New.Data.integral_forms_long  [3966]  (Determinant.Twist.LongForms)
            New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div  [2815]  (Determinant.Twist.LongForms)
              New.exists_isRegularFamily  [1723]  (Congruences.FitTwistsExist)
                New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [1698]  (Congruences.FitTwistsExist)
                  New.Selmer.denominatorLe_clearingBound  [1042]  (Congruences.FirstOrder.DenominatorBound)
                    New.Selmer.exists_operator_det_clearingBound  [1041]  (Congruences.FirstOrder.DenominatorBound)
                      New.Selmer.exists_operator_ellVal_le_liftValuationBound  [1032]  (Congruences.FirstOrder.DenominatorBound)
                        New.Selmer.exists_linearMap_eq_smul_mem_integralForms  [1024]  (Congruences.FirstOrder.DenominatorBound)
                          New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms  [967]  (Congruences.FirstOrder.DenominatorBound)
                            New.Selmer.exists_isCommonRibetElement_ellVal_le  [704]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.ribet_columns  [703]  (Congruences.FirstOrder.RibetElement)
                                New.Selmer.eventually_exists_inClass_sum_dualDefect_le  [511]  (Congruences.FirstOrder.TraceRelations)
                                  New.Selmer.summand_defect_le_at_place  [504]  (Congruences.LocalLoss.CrystallineDefect)
                                    New.Selmer.normLength_dualDefect_le_of_isSummandClass  [502]  (Congruences.LocalLoss.CrystallineDefect)
                                      New.Selmer.normLength_dualDefect_le_of_crystallineSizes  [159]  (Congruences.LocalLoss.CrystallineCocycles)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows  [61]  (Congruences.Lifting.CutExponentBounds)
                                          New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap  [28]  (Congruences.Lifting.CutExponentBounds)
                                            New.Lift.KummerChart.PairingSide.exists_mem_pointsOver_ruleBound_le_of_isLongGap  [25]  (Congruences.Lifting.CutExponentBounds)
                                              New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty  [22]  (Congruences.Lifting.CutExponentBounds)
                                                New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap  [19]  (Congruences.Lifting.LongGap)
                                        New.Selmer.normLength_dualDefect_le_of_noMultipleNear  [52]  (Congruences.LocalLoss.CrystallineCocycles)
                                          New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le  [49]  (Congruences.Lifting.CupOrthogonalityBounds)
                                            New.Lift.KummerChart.dualDefect_le_of_few_low_weights  [46]  (Congruences.Lifting.CupOrthogonalityBounds)
                                              New.Lift.KummerChart.PairingSide.scaledCupLattice_spec  [37]  (Congruences.Lifting.FewLowJumps)
                                                New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le  [29]  (Congruences.Lifting.FewLowJumps)
                                                  New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le  [28]  (Congruences.Lifting.FewLowJumps)
                                                    New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le  [16]  (Congruences.Lifting.FewLowJumps)
                                      New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType  [43]  (Congruences.LocalLoss.CrystallineDefect)
                                        New.Lift.hasCupExponent_of_isTameType  [41]  (Congruences.Lifting.CupOrthogonalityBounds)
                                      New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops  [34]  (Congruences.Lifting.SafeMoves)
                                        New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_isSafePath  [22]  (Congruences.Lifting.SafeMoves)
                                      New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements  [18]  (Congruences.Lifting.SidePoints)
                                        New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_hodgeFil_succ  [15]  (Congruences.Lifting.SidePoints)
                                New.Selmer.exists_isCommonRibetElement_addVal_le  [116]  (Congruences.FirstOrder.RibetLemma)
                                  New.Selmer.exists_traceIdeal_multiplier_eq_sum_det  [25]  (Congruences.FirstOrder.RibetLemma)
                                    New.Selmer.exists_ribet_element_of_tied_rows  [15]  (Congruences.FirstOrder.RibetMethod)
                                  New.Selmer.nonempty_characterRows  [25]  (Congruences.FirstOrder.RibetMatrices)
                                New.Selmer.exists_length_le_loss_add_crystallineSelmerLength  [15]  (Congruences.FirstOrder.RibetElement)
                            New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms  [123]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                              New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms  [112]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                New.Patching.BaseLevel.exists_deformed_norm_family  [99]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                                  New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob  [77]  (Congruences.FirstOrder.AuxiliaryPrimeTie)
                            New.Selmer.exists_taylorWilesPlaces_hasRootChain  [121]  (Congruences.FirstOrder.DenominatorBound)
                              New.Selmer.exists_isPrimeTriangle  [109]  (Congruences.FirstOrder.TrianglePrimes)
                                New.Selmer.TriangleEntry.exists_forall_mayFollow  [26]  (Congruences.FirstOrder.TrianglePrimes)
                                  New.Selmer.TriangleEntry.exists_mayFollow  [20]  (Congruences.FirstOrder.TrianglePrimes)
                          New.Selmer.baseLevelOfLabels_spec  [25]  (Congruences.GaloisRepresentations.BaseLevelOfLabel)
                  New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [472]  (Congruences.FitTwistsExist)
                    New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [470]  (Congruences.Selmer.TwistingTheorem)
                      New.Selmer.exists_anticyclotomic_twist  [322]  (Congruences.Selmer.GeneralTheorem)
                        New.Selmer.exists_twistPolynomials  [249]  (Congruences.Selmer.Line)
                          New.Selmer.exists_isTiedPrimes_card_le_and_length_le  [123]  (Congruences.Selmer.Descent)
                            New.Selmer.exists_isTiedPrimes_length_tiedSelmer_le  [105]  (Congruences.Selmer.Descent)
                              New.Selmer.SelmerDatum.length_tiedSelmer_pow_le  [81]  (Congruences.Selmer.Descent)
                                New.Selmer.SelmerDatum.length_tiedSelmer_le_of_isUnit  [77]  (Congruences.Selmer.Descent)
                                  New.Selmer.SelmerDatum.length_dualSelmer_le  [37]  (Congruences.Selmer.Mirror)
                                    New.Selmer.SelmerDatum.mirrorForm_eq_zero  [19]  (Congruences.Selmer.Mirror)
                          New.Selmer.nonempty_twistPolynomials_of_isTiedPrimes  [95]  (Congruences.Selmer.Line)
                            New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le  [30]  (Congruences.Selmer.StickelbergerLine)
                            New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le  [24]  (Congruences.Selmer.Line)
                              New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd  [19]  (Congruences.Selmer.Line)
                            New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker  [17]  (Congruences.Selmer.Untied)
                              New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine  [16]  (Congruences.Selmer.Untied)
                        New.Selmer.exists_rootsOfUnity_ellVal_eval_le  [30]  (Congruences.Selmer.GeneralTheorem)
                          New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add  [28]  (Congruences.Selmer.RootsOfUnity)
                            New.Selmer.exists_ellVal_eval_piecewise_le_add  [21]  (Congruences.Selmer.RootsOfUnity)
                              New.Selmer.exists_ellVal_eval_update_le_add  [20]  (Congruences.Selmer.RootsOfUnity)
                      New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [51]  (Congruences.Selmer.LValueSystems)
                        New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [48]  (Congruences.Selmer.LValueSystems)
                          New.Data.CriticalPair.criticalTwistMeasure_spec  [26]  (Congruences.Selmer.ClassSums)
                      New.Selmer.exists_selmerData_isTorsionLevel  [24]  (Congruences.Selmer.TwistingTheorem)
                        New.Selmer.IsMainSummandLike.eventually_exists_selmerDatum  [23]  (Congruences.Selmer.MainSummands)
                  New.Selmer.exists_isMainSummand_of_isRepOfType  [26]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                    New.Selmer.IsRepOfType.isMainSummandLike_twistByChar  [22]  (Congruences.GaloisRepresentations.RowsFromEigensystems)
                      New.Selmer.IsRepOfType.isMainSummandLike  [21]  (Congruences.GaloisRepresentations.RowsAndColumnsFromLabels)
              New.Data.heightLe_liftDeterminant_ratio  [847]  (OneLift.LiftVolumeHeight)
                New.Data.heightLe_inv_heckeValueProd_div  [300]  (OneLift.HeckeValues.TwistedValueHeights)
                  New.Data.heightLe_inv_ratio  [288]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.exists_isTestForm_le_norm_inner_trivialLift  [257]  (OneLift.HeckeValues.TwistedValueHeights)
                      New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff  [211]  (Derivatives.Sharpness.BoundAttained)
                        New.Data.leastValLE_twelve  [172]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_six_of_isCouplingFamily  [43]  (Derivatives.Sharpness.Couplings)
                            New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily  [38]  (Derivatives.Sharpness.Couplings)
                              New.IsCouplingFamily.norm_coeff_pairExponent  [26]  (Derivatives.Sharpness.Couplings)
                                New.IsCouplingFamily.norm_coeff_powerDegree  [15]  (Derivatives.Sharpness.Couplings)
                          New.Data.leastValLE_twelve_localPrimeSumTotal_of_le  [42]  (Derivatives.Sharpness.Cases)
                            New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add  [16]  (Derivatives.Sharpness.Cases)
                          New.CMLattice.leastValLE_of_unit_coefficients  [21]  (Derivatives.Sharpness.LeastValuation)
                            New.CMLattice.katz_divisibility_limit  [19]  (Derivatives.Sharpness.OneCurve)
                        New.Data.exists_isTightFrame  [16]  (Derivatives.Vacuum.ShortVectors)
                      New.Data.exists_isTestForm_inner_kernelForm_eq  [32]  (OneLift.HeckeValues.TwistedValueHeights)
                    New.Data.heightLe_norm_trivialLift_sq  [18]  (OneLift.HeckeValues.AlgebraicPartSize)
                      New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize  [15]  (OneLift.HeckeValues.AlgebraicPartSize)
                New.Data.isComparisonOperator_comparisonOp  [232]  (OneLift.LiftVolumeHeight)
                  New.Rows.periodLift_injective  [89]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing  [86]  (OneLift.ComparisonOperator.ProductsSpan)
                      New.Data.exists_choiceFn_approx  [39]  (OneLift.ComparisonOperator.ProductsSpan)
                  New.Rows.twistFactor_mul_inner_adjoint_glue  [21]  (OneLift.ComparisonOperator.GluingMaps)
                    New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [19]  (OneLift.ComparisonOperator.GluingMaps)
                  New.Data.normSqAt_comparisonOp_le  [16]  (OneLift.LiftVolumeHeight)
                  New.Data.isOrthogonalToFalseLifts_comparisonOp  [15]  (OneLift.LiftVolumeHeight)
                New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [116]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                  New.Rows.stdClassSum_gramForm_eq_zero  [115]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                    New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [114]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                      New.Rows.descentsVanish_hyperbolicSum  [111]  (OneLift.FalseLifts.PeriodsOfFalseLifts)
                        New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [94]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [36]  (OneLift.FalseLifts.BottomOfTower)
                          New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [30]  (OneLift.FalseLifts.BottomOfTower)
                        New.SiegelWeil.descentsVanish_add_planes  [15]  (OneLift.FalseLifts.HyperbolicPlaneStep)
                New.Data.exists_isIntegralAndSmall_leftSideSeries  [30]  (OneLift.ComparisonOperator.FirstFactors)
                New.Data.IsComparisonOperator.norm_map_det_liftCompression_le  [16]  (OneLift.LiftVolumeHeight)
              New.Rows.exists_mul_stdClassSum_eq_integral_modKernel  [21]  (Determinant.Exchange.ExplicitMatching)
                New.Rows.exists_stdClassSum_eq_mul_integral_modKernel  [20]  (Determinant.Exchange.ExplicitMatching)
                  New.Rows.standardMatchedPolynomial_classSum  [17]  (Determinant.Exchange.ExplicitMatching)
              New.LValueData.inner_trivialLift_self_eq_L  [16]  (OneLift.HeckeValues.CharacterLiftNorm)
            New.Data.exists_span_isAuxiliaryForm_eq_top  [459]  (Determinant.Twist.LongForms)
              New.Data.exists_span_short_lifts_eq_top  [458]  (Determinant.AuxiliaryForms.SpanningForms)
                New.Data.exists_lowerChain_integral_and_weylNormSq_le  [435]  (Determinant.AuxiliaryForms.SpanningForms)
                  New.Data.exists_dualPairing_eq_mul_lastPathPeriod  [299]  (Determinant.AuxiliaryForms.SpanningForms)
                    New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod  [297]  (Determinant.AuxiliaryForms.SpanningForms)
                      New.Data.exists_transfersPeriods_first_last  [144]  (Determinant.AuxiliaryForms.DiagonalTurns)
                        New.Data.exists_transfersPeriods_of_turn  [121]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.exists_transfersPeriods_diagonal  [30]  (Determinant.AuxiliaryForms.DiagonalTurns)
                          New.Data.Corner.IsTurn.isPathDatum_turned  [28]  (Determinant.AuxiliaryForms.Turns)
                      New.Data.exists_isFlatRestriction_range_eq_top  [64]  (Determinant.AuxiliaryForms.FirstPath)
                        New.Data.exists_forall_diagonalPeriodForm_ne_zero  [63]  (Determinant.AuxiliaryForms.FirstPath)
                          New.Data.exists_eq_zero_of_orthogonal_gridLevelForms  [62]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                            New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero  [40]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                              New.Exchange.eq_zero_of_petersson_translate_eq_zero  [39]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                New.Exchange.norm_le_half_of_le_firstMinimum  [30]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                  New.Exchange.norm_realConv_translatedCoeff_le  [24]  (Determinant.AuxiliaryForms.DeepLevelVanishing)
                                    New.Exchange.norm_poincare_period_sub_le  [19]  (Determinant.AuxiliaryForms.DeepLevelPoincarePeriod)
            New.Exchange.exchange_identity  [219]  (Determinant.Exchange.TheoremForPartners)
              New.Exchange.exchange_theorem  [218]  (Determinant.Exchange.TheoremForPartners)
                New.Exchange.exchange_of_matches  [63]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_rowColExchangeIdentity_of_even_rank  [52]  (Determinant.Exchange.TheoremForPartners)
                    New.Exchange.exists_rowColExchangeIdentity_sum  [37]  (Determinant.Exchange.RealVectors)
                New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity  [55]  (Determinant.Exchange.LargeTriple)
                  New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity  [45]  (Determinant.Exchange.LargeTriple)
                    New.Exchange.centreCoeff_eq_zero_of_not_representedBy  [17]  (Determinant.Exchange.NegativeIndices)
                New.Exchange.exists_equalRankThetaRatio_eq_const  [40]  (Determinant.Exchange.TheoremForPartners)
                  New.Exchange.exists_thetaLarge_cone_eq_mul  [21]  (Determinant.Exchange.ConeImage)
                    New.Exchange.exists_coneIntegrand_eq_smul  [16]  (Determinant.Exchange.ConeImage)
                New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul  [17]  (Determinant.Exchange.EquivariantDifference)
            New.Data.heightLe_chainDeterminant_one_div  [84]  (Determinant.Twist.LongForms)
              New.Data.exists_chainDeterminant_one_div_eq  [78]  (Determinant.Twist.LongForms)
                New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq  [77]  (Determinant.Chain.NormOfChain)
                  New.Data.exists_div_chainDeterminant_one_eq  [73]  (Determinant.Chain.NormOfChain)
                    New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [71]  (Determinant.Chain.NormOfChain)
                      New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [27]  (Determinant.Chain.NormOfChain)
                        New.Data.exists_inner_chain_eq  [24]  (Determinant.Chain.NormOfChain)
                      New.Data.exists_hecke_eq_rallisOperator  [18]  (Spanning.Multiplicities.EqualMultiplicities)
                        New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm  [17]  (Spanning.Multiplicities.EqualMultiplicities)
            New.Data.exists_isTriangle  [62]  (Determinant.Chain.ChainNorms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [26]  (Determinant.Chain.ChainNorms)
            New.Exchange.one_square_identity_of_isEdgeFamily  [39]  (Determinant.Exchange.OneSquare)
              New.Exchange.equivariant_and_exists_sum_eq_of_areMatched  [36]  (Determinant.Exchange.OneSquare)
                New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul  [22]  (Determinant.Exchange.OneSquare)
            New.TwistedLattice.covolume_add_index_nonneg  [19]  (Reduction.Lattices.TwistedLattice)
            New.Data.exists_hasSum_inner_triangleFirstLift  [15]  (Determinant.Chain.TriangleLifts)
          New.Data.indexLe_normalizedPoincare  [967]  (Reduction.ShortAndEnough)
            New.Data.indexLe_of_mem_image_normalizedPoincare  [962]  (Reduction.ShortAndEnough)
              New.Data.exists_colengthDvd_gaugeLe_divisibilityError  [943]  (Reduction.ShortAndEnough)
                New.Data.exists_colengthDvd_gaugeLe_compositeLift  [942]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow  [572]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [568]  (UpperBound.Divisibility.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [532]  (UpperBound.Divisibility.HeckeEdges)
                        New.FrobeniusCycle.elementary_divisors  [462]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                          New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction  [419]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                            New.FrobeniusCycle.edgeConditionData_spec  [272]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.defectAverage_spec  [98]  (UpperBound.ElementaryDivisors.AveragingMap)
                                New.Average.invariantAverage_spec  [25]  (UpperBound.ElementaryDivisors.InvariantAverage)
                                New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies  [24]  (UpperBound.ElementaryDivisors.AveragingMap)
                                  New.FrobeniusCycle.abs_weight_div_sub_defect_le  [23]  (UpperBound.ElementaryDivisors.AveragingMap)
                                    New.FrobeniusCycle.abs_defect_sub_copyWeight_le  [16]  (UpperBound.ElementaryDivisors.FrobeniusFactors)
                              New.FrobeniusCycle.defect_nonpos_of_extreme_term  [79]  (UpperBound.ElementaryDivisors.RootLemma)
                                New.FrobeniusCycle.RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le  [66]  (UpperBound.ElementaryDivisors.RootLemma)
                                  New.FrobeniusCycle.RootAt.HasBoundedIncrements.shiftCoeff_aeval_mem  [17]  (UpperBound.ElementaryDivisors.RootLemma)
                              New.FrobeniusCycle.index_mul_finrank_defectConditions_le  [62]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.defectSlabDegrees_spec  [27]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.FrobeniusCycle.finrank_defectConditions_mul_pow_le  [23]  (UpperBound.ElementaryDivisors.DefectCount)
                                New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab  [20]  (UpperBound.ElementaryDivisors.DefectCount)
                                  New.prod_mul_volume_real_inter_degreeSlab  [17]  (UpperBound.ElementaryDivisors.PieriCone)
                            New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd  [41]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                              New.FrobeniusCycle.sum_finrank_deepForms_le  [34]  (UpperBound.ElementaryDivisors.Depth)
                                New.FrobeniusCycle.exists_le_weight_of_mem_deepForms  [29]  (UpperBound.ElementaryDivisors.Depth)
                            New.FrobeniusCycle.IsEdgeCondition.exists_finset_smul_top_le_range_sup_span  [17]  (UpperBound.ElementaryDivisors.ElementaryDivisorTheorem)
                  New.Data.gaugeLe_compositeLift_at_N  [79]  (UpperBound.Divisibility.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [50]  (UpperBound.Divisibility.ValuationAtLevel)
                      New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [25]  (UpperBound.Objects.LiftLawsModuloN)
                  New.Parameters.norm_jet_minorProd_le_of_charges  [61]  (Derivatives.Divisibility.Count)
                    New.Parameters.norm_jet_minorProd_le_of_isChargeExponent  [51]  (Derivatives.Divisibility.Count)
                      New.exists_newDirection_dvd  [30]  (Derivatives.Divisibility.NullFrames)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [51]  (UpperBound.Divisibility.LocalDivisibility)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [48]  (UpperBound.Divisibility.LocalDivisibility)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [38]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator  [37]  (UpperBound.Divisibility.ValuationAtNonSplitPrimes)
                  New.Data.le_divisibilityBound  [19]  (UpperBound.Divisibility.JetExponent)
                  New.Data.upIntegralExponent_spec  [18]  (UpperBound.Divisibility.ColengthAtLevel)
                    New.Data.colengthDvd_comap_upOperator_pow  [15]  (UpperBound.Divisibility.ColengthAtLevel)
          New.Data.seesaw_identity  [425]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.exists_isAdmissibleCombination_seesawDatum  [202]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.exists_isAdmissibleCombination_gluedVacuum  [193]  (UpperBound.Seesaw.GoodDatum)
                New.Data.exists_isAdmissibleCombination_evaluatedDatum  [189]  (UpperBound.Seesaw.GoodDatum)
                  New.Data.isAdmissibleEval_doubleLiftEvalY  [170]  (UpperBound.Seesaw.GoodDatum)
                    New.Seesaw.isAdmissibleEval_finEval  [135]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.DoubleLiftData.exists_zeroTermFin_splitting_vacElem_eq_sum  [23]  (UpperBound.Seesaw.AdmissibleEvaluation)
                      New.Seesaw.isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep  [17]  (UpperBound.Seesaw.NeighbourVacuum)
            New.Data.exists_lowerChainUpTo_poincareAt_eq  [126]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.exists_integral_mul_lowerChainUpTo_eq_cutSum  [96]  (UpperBound.Seesaw.SeesawIdentity)
                New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [64]  (UpperBound.Seesaw.UnfoldingStages)
              New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn  [17]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.enough_forms  [407]  (Reduction.ShortAndEnough)
            New.Data.exists_le_finrank_iSup_range_normalizedPoincare  [405]  (Reduction.ShortAndEnough)
              New.Data.isSpread_goodPoincare  [396]  (Spanning.SecondMoment.SpanningTheorem)
                New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [389]  (Spanning.SecondMoment.SpanningTheorem)
                  New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [386]  (Spanning.SecondMoment.SpanningTheorem)
                    New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le  [385]  (Spanning.Unfolding.Moments)
                      New.Filling.sum_secondMoment_le  [382]  (Spanning.Unfolding.MomentBounds)
                        New.Filling.secondMoment_fixer_isOpenElement_le  [348]  (Spanning.Unfolding.MomentBounds)
                          New.Filling.linkSecondMoment_isOpenElement_le  [345]  (Spanning.MainTerm.EnergyEstimate)
                            New.Filling.sum_norm_sum_cosetAmplitude_sq_le  [307]  (Spanning.MainTerm.EnergyEstimate)
                              New.Filling.sieve  [95]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.densitySum_le  [27]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.densitySum_succ_le_mul_densitySum_add  [26]  (Spanning.MainTerm.GlobalSieve)
                                    New.Filling.densitySum_succ_le  [22]  (Spanning.MainTerm.GlobalSieve)
                                      New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le  [17]  (Spanning.MainTerm.GlobalSieve)
                                New.Filling.boundsDecay_prod  [21]  (Spanning.MainTerm.GlobalSieve)
                                  New.Filling.sum_frequencies_le  [20]  (Spanning.MainTerm.GlobalSieve)
                              New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem  [71]  (Spanning.MainTerm.FiniteSieveSystem)
                                New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le  [37]  (Spanning.MainTerm.FiniteSieveSystem)
                                  New.Filling.IsFillingData.exists_intermediateGroup_places  [32]  (Spanning.Frames.FixedLines)
                              New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le  [59]  (Spanning.MainTerm.EnergyEstimate)
                                New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity  [54]  (Spanning.MainTerm.SiegelTopBound)
                                  New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing  [28]  (Spanning.MainTerm.SiegelTopBound)
                                    New.Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq  [22]  (Spanning.MainTerm.SiegelTopBound)
                                      New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude  [20]  (Spanning.MainTerm.GlobalToLocal)
                                  New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere  [16]  (Spanning.MainTerm.SiegelTopBound)
          New.Filling.enorm_amplitudeSum_mul_le  [339]  (Spanning.RemainingTerms.Sum)
            New.Filling.enorm_amplitudeSum_le_tsum_termSize  [338]  (Spanning.RemainingTerms.Size)
              New.Filling.enorm_amplitudeSum_le_orbitBound  [336]  (Spanning.RemainingTerms.Size)
                New.Filling.enorm_amplitudeSum_le_orbitBound_top  [190]  (Spanning.RemainingTerms.Size)
                  New.Filling.enorm_integral_besselKernel_le  [172]  (Spanning.RemainingTerms.Size)
                    New.BesselSystem.enorm_integral_pairKernel_cut_le  [169]  (Spanning.Bessel.OpenCellPairing)
                      New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le  [167]  (Spanning.Bessel.OpenCellPairing)
                        New.BesselSystem.exists_isCompact_enorm_integral_piKernel_le  [161]  (Spanning.Bessel.OpenCellPairing)
                          New.BesselSystem.exists_isOpenCellBound  [149]  (Spanning.Bessel.OpenCellBound)
                            New.BesselSystem.exists_isKernelBound_gramSection  [106]  (Spanning.Bessel.OpenCellBound)
                              New.BesselSystem.isL2Contraction_gramSection  [81]  (Spanning.Bessel.OpenCellBound)
                                New.RealPlace.lintegral_gramSection_integral_le  [75]  (Spanning.Bessel.SobolevBound)
                                  New.RealPlace.lintegral_gramSection_le_of_hasDerivWords  [66]  (Spanning.Bessel.SobolevBound)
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
          New.Data.exists_besselSystem  [229]  (Spanning.Bessel.FillingData)
            New.Floors.cutBesselLocalCorrelation_spec  [127]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.gauge  [24]  (Spanning.Frames.RealPlaceGauge)
                New.Floors.RealPlaceSizes.exists_isCommonBound  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.norm_floorForm_zero_le  [17]  (Spanning.Frames.RealBandLimits)
              New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul  [17]  (Spanning.Frames.RealPlaceGauge)
              New.Floors.IsCutBessel.hasDeepVector_of_notMem  [16]  (Spanning.Frames.RealShells)
            New.DiscreteSeries.IsSteep.exists_stationary_point  [20]  (Spanning.Bessel.LargeFunction)
            New.exists_isCutPair_besselAverage  [19]  (Spanning.Bessel.CutTailBound)
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [189]  (Appendix.DiscreteSeries.PositionGroup)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [185]  (Appendix.DiscreteSeries.PositionGroup)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [163]  (Appendix.DiscreteSeries.Periods)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [151]  (Appendix.DiscreteSeries.Periods)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [148]  (Appendix.DiscreteSeries.Periods)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [146]  (Appendix.DiscreteSeries.Periods)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [105]  (Appendix.DiscreteSeries.Periods)
                        New.DiscreteSeries.gaussianAmplitude_spec  [96]  (Appendix.DiscreteSeries.GaussianShape)
                          New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp  [63]  (Appendix.DiscreteSeries.GaussianShape)
                            New.DiscreteSeries.weightMinors_conj_reducedExp_eq_cexp  [59]  (Appendix.DiscreteSeries.GaussianShape)
                              New.DiscreteSeries.principalMinor_conj_reducedExp_eq_cexp  [57]  (Appendix.DiscreteSeries.OneMinor)
                                New.DiscreteSeries.det_one_add_proj_mul_eq_exp  [39]  (Appendix.DiscreteSeries.MinorSecondOrder)
                                  New.DiscreteSeries.exists_expMinor_eq_cexp  [18]  (Appendix.DiscreteSeries.MinorSecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (Appendix.DiscreteSeries.MinorSecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le  [32]  (Appendix.DiscreteSeries.Localization)
              New.DiscreteSeries.IsStationary.isLaplaceDatum  [17]  (Appendix.DiscreteSeries.PositionGroup)
          New.Filling.sum_termSize_mul_le  [153]  (Spanning.RemainingTerms.Sum)
            New.Filling.sum_pairDiscriminant_inv_le  [141]  (Spanning.RemainingTerms.Count)
              New.Filling.sum_pairDiscriminant_inv_le_tsum  [70]  (Spanning.RemainingTerms.Count)
                New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le  [58]  (Spanning.RemainingTerms.FramesOverLattice)
                  New.Filling.IsFrameSet  [47]  (Spanning.RemainingTerms.FramesOverLattice)
                    New.Filling.IsFrameSet.encard_le_of_le_termLattice  [43]  (Spanning.RemainingTerms.FramesOverLattice)
                      New.Filling.IsFrameSet.encard_le_of_conjTranspose_mul_eq  [30]  (Spanning.RemainingTerms.FramesOverLattice)
                        New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq  [15]  (Spanning.RemainingTerms.FramesOverLattice)
              New.Filling.sum_discriminant_inv_le  [63]  (Spanning.RemainingTerms.LatticesOfCorank)
                New.Filling.sum_tsum_discWeightIfRowVanishes_le  [42]  (Spanning.RemainingTerms.LatticesOfCorank)
                  New.Filling.tsum_index_saturatedLattice_le  [18]  (Spanning.RemainingTerms.LatticesOfCorank)
                    New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le  [17]  (Spanning.RemainingTerms.Discriminants)
                      New.Filling.tsum_submoduleIndex_colLattice_inv_pow_le  [16]  (Spanning.RemainingTerms.Discriminants)
          New.Parameters.exists_hasNormalForm  [80]  (Derivatives.FormalGroup.ThetaProducts)
            New.CMLattice.exists_exponent_tsum  [58]  (Derivatives.FormalGroup.Exponent)
              New.CMLattice.exists_functional_equation_exponentSeries  [18]  (Derivatives.FormalGroup.Exponent)
                New.CMLattice.exists_smul_rescale_negLogThetaPart_sub_rescale_eq  [16]  (Derivatives.FormalGroup.Exponent)
                  New.CMLattice.exists_smul_negLogThetaPart_sub_rescale_eq  [15]  (Derivatives.FormalGroup.Exponent)
          New.Data.exists_poincareAt_eq_poincareMap_comp  [71]  (Spanning.Unfolding.SeriesPeriod)
            New.Filling.Fits.exists_integral_poincareSeries_eq_period  [70]  (Spanning.Unfolding.SeriesPeriod)
              New.Filling.Fits.exists_dotProduct_besselFn_eq_integral  [29]  (Spanning.Unfolding.SeriesPeriod)
                New.Filling.Fits.exists_besselFn_eq_integral  [27]  (Spanning.Unfolding.BesselFormula)
          New.Filling.nonempty_linkSplitting  [67]  (Spanning.RemainingTerms.Cut)
            New.Filling.minorNorm_sq_le_linkDiscSq_mul  [33]  (Spanning.RemainingTerms.Cut)
          New.Data.instIsAdmissibleEFilling  [52]  (Spanning.Unfolding.FillingAdmissible)
            New.Data.scaledSiegelConst_le  [22]  (Spanning.Unfolding.FillingAdmissible)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [52]  (Appendix.DiscreteSeries.StationaryPosition)
          New.Filling.sqrt_secondMoment_compl_besselS_le  [48]  (Spanning.Unfolding.SquareExpansion)
            New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq  [25]  (Spanning.Unfolding.SquareExpansion)
          New.Floors.Gauge.lintegral_le_of_shells  [42]  (Spanning.Frames.Shells)
            New.Floors.Gauge.IsShell.setLIntegral_le_inv_height  [39]  (Spanning.Frames.Shells)
              New.Floors.Gauge.IsShell.setLIntegral_le  [33]  (Spanning.Frames.Shells)
                New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq  [32]  (Spanning.Frames.OneFrame)
                  New.Floors.Gauge.lintegral_weightedSquareIntegral_le  [26]  (Spanning.Frames.OneFrame)
                    New.Floors.Gauge.lintegral_weightedSquare_le  [24]  (Spanning.Frames.OneFrame)
          New.Data.isNearIsometry_e₀_comp_scaledPoincare  [41]  (Spanning.SecondMoment.SpanningTheorem)
            New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp  [27]  (Spanning.Unfolding.Moments)
              New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le  [23]  (Spanning.Unfolding.Moments)
                New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le  [21]  (Spanning.Unfolding.Moments)
                  New.Filling.re_sum_coeff_mul_trace_besselTranslate_le  [15]  (Spanning.Unfolding.Moments)
          New.Data.span_short_integralRamified_eq_top  [40]  (Reduction.ShortAndEnough)
            New.Data.weylNormSq_compositeLift_le  [31]  (UpperBound.Size.ArchimedeanSize)
              New.Data.weylNormSq_restrictedChain_le  [30]  (UpperBound.Size.ArchimedeanSize)
          New.Filling.lintegral_classCutoff_eq_unipotentCovolume  [35]  (Spanning.Unfolding.CutoffIntegral)
            New.Filling.exists_box_existsUnique_rowCoords_mem  [27]  (Spanning.Unfolding.CutoffIntegral)
          New.Filling.pairDiscriminant_sq_le  [30]  (Spanning.RemainingTerms.Gain)
            New.Filling.torsionIndex_mul_discriminant_commonPart_le  [26]  (Spanning.RemainingTerms.Gain)
              New.Filling.LinkSplitting.one_le_mul_linkDiscSq  [21]  (Spanning.RemainingTerms.Gain)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [29]  (Derivatives.Vacuum.StandardDataProducts)
          New.Filling.exists_lifts_linkDiscSq_le  [23]  (Spanning.RemainingTerms.LinkLattice)
          New.Filling.exists_isFillingData  [22]  (Spanning.MainTerm.FillingLevel)
          New.Parameters.exists_isTightFrame_coprime  [21]  (Derivatives.Vacuum.ShortVectors)
          New.Filling.card_reducedImage_besselU  [19]  (Spanning.Unfolding.ReducedGroups)
          New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le  [19]  (Spanning.Frames.FiniteShells)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [19]  (UpperBound.Kernels.JetConjugatesAndBounds)
            New.Parameters.norm_jet_translate_le  [16]  (UpperBound.Kernels.JetConjugatesAndBounds)
          New.Parameters.norm_jet_jetSeries_le_one  [18]  (Derivatives.Vacuum.Divisibility)
          New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq  [18]  (UpperBound.Divisibility.ChainDatumExpansion)
          New.Floors.Gauge.lintegral_mul_invDepthWeight_le  [15]  (Spanning.Frames.Depth)
      New.eventually_exists_data_scales  [101]  (Reduction.OneSidedBound)
        New.eventually_exists_data  [100]  (Reduction.Data.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (Reduction.Data.Existence)
            New.Parameters.IsAdmissibleData.toData  [28]  (Reduction.Data.Existence)
          New.Parameters.IsLargeScale.exists_isAdmissibleData  [27]  (Reduction.Data.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 9707（自身を含む）のうち、宣言 10 以上の枝 37 本に属するもの 7524、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）2182。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long` | 3966 | Congruences 1674、Determinant 1035、OneLift 768、Derivatives 231、UpperBound 165 |
| `New.Data.indexLe_normalizedPoincare` | 967 | UpperBound 852、Derivatives 85、Reduction 30 |
| `New.Data.seesaw_identity` | 425 | UpperBound 424、Derivatives 1 |
| `New.Data.enough_forms` | 407 | Spanning 402、Reduction 5 |
| `New.Filling.enorm_amplitudeSum_mul_le` | 339 | Spanning 339 |
| `New.Data.exists_besselSystem` | 229 | Spanning 227、Appendix 2 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 189 | Appendix 189 |
| `New.Filling.sum_termSize_mul_le` | 153 | Spanning 153 |
| `New.Parameters.exists_hasNormalForm` | 80 | Derivatives 80 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` | 71 | Spanning 71 |
| `New.Filling.nonempty_linkSplitting` | 67 | Spanning 67 |
| `New.Data.instIsAdmissibleEFilling` | 52 | Spanning 48、Reduction 4 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 52 | Appendix 52 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | 48 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` | 42 | Spanning 42 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | 41 | Spanning 39、UpperBound 1、Reduction 1 |
| `New.Data.span_short_integralRamified_eq_top` | 40 | UpperBound 33、Reduction 7 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` | 35 | Spanning 35 |
| `New.Filling.pairDiscriminant_sq_le` | 30 | Spanning 30 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 29 | Derivatives 29 |
| `New.Filling.exists_lifts_linkDiscSq_le` | 23 | Spanning 23 |
| `New.Filling.exists_isFillingData` | 22 | Spanning 22 |
| `New.Parameters.exists_isTightFrame_coprime` | 21 | Derivatives 21 |
| `New.Filling.card_reducedImage_besselU` | 19 | Spanning 19 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | 19 | Spanning 19 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 19 | UpperBound 19 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 18 | Derivatives 18 |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` | 18 | UpperBound 18 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` | 15 | Spanning 15 |
| `New.Filling` | 13 | Spanning 13 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | 12 | Spanning 12 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` | 12 | Spanning 12 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` | 11 | Spanning 11 |
| `New.Parameters.exists_isJetConjugation` | 10 | Derivatives 8、UpperBound 2 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | Spanning 10 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` | 10 | Spanning 10 |
| `New.Data.trace_heckeOnGood_eq` | 10 | Spanning 9、Reduction 1 |
| （共有） | 1819 | Spanning 1085、UpperBound 403、Derivatives 134、Reduction 130、Appendix 55、Determinant 11 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3047 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data` | inductive | 2580 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instFieldE` | def | 2223 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.towerExp` | def | 1959 | New.Reduction.Data.AdmissibleData |
| `New.Data.E` | def | 1858 | New.Reduction.Data.AdmissibleData |
| `New.Parameters.instCMTypeE` | def | 1428 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instNumberFieldE` | thm | 1387 | New.Reduction.Data.AdmissibleData |
| `New.Filling` | inductive | 1291 | New.Spanning.Unfolding.Setup |
| `New.Data.instIsCMFieldE` | thm | 972 | New.Reduction.Data.AdmissibleData |
| `New.Data.m` | def | 782 | New.Reduction.Data.AdmissibleData |
| `New.Data.Φ` | def | 754 | New.Reduction.Data.AdmissibleData |
| `New.Data.t` | def | 737 | New.Reduction.Data.AdmissibleData |
| `New.Filling.G` | def | 672 | New.Spanning.Unfolding.Setup |
| `New.Data.RowIndex` | def | 646 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Data.instFintypeRowIndex` | def | 625 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.E` | def | 612 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.instDecidableEqRowIndex` | def | 579 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Parameters.instWeilDataE` | def | 574 | New.Derivatives.Field.WeilData |
| `New.Parameters.d` | def | 536 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.n` | def | 492 | New.Reduction.Data.AdmissibleData |
| `New.DescentPair.toLevelPlaces` | def | 467 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Filling.Classes` | def | 464 | New.Spanning.Unfolding.Setup |
| `New.Floors.PlaceData` | inductive | 448 | New.Spanning.Frames.Levels |
| `New.Filling.ratMiddle` | def | 432 | New.Spanning.Unfolding.Setup |
| `New.DescentPair` | inductive | 408 | New.UpperBound.Objects.AuxiliaryPair |
| `New.Parameters.q₀` | def | 369 | New.Reduction.Data.FieldsAndPlaces |
| `New.Data.InitIndex` | def | 361 | New.UpperBound.Objects.LabelsAndIndexTypes |
| `New.Data.MFoldTwist` | inductive | 353 | New.Reduction.Data.LevelAndTwists |
| `New.Data.Twist.toTameChar` | def | 353 | New.Reduction.Data.LevelAndTwists |
| `New.Data.TameChar` | inductive | 352 | New.Reduction.Data.LevelAndTwists |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.heightLe_inv_ratio` | 129 | 22 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_isTestForm_le_norm_inner_trivialLift` | 117 | 91 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms` | 109 | 34 | New.Determinant.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.exists_besselSystem` | 109 | 59 | New.Spanning.Bessel.FillingData |
| `New.Data.exists_isIntegralAndSmall_leftSideSeries` | 106 | 58 | New.OneLift.ComparisonOperator.FirstFactors |
| `New.Data.isTestForm_trivialLiftClassSum_pointForm` | 105 | 121 | New.OneLift.HeckeValues.TwistedValueHeights |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 104 | 57 | New.Congruences.FitTwistsExist |
| `New.Data.heightLe_norm_trivialLift_sq` | 102 | 17 | New.OneLift.HeckeValues.AlgebraicPartSize |
| `New.Data.norm_lastPathPeriod_le` | 100 | 35 | New.Determinant.AuxiliaryForms.SpanningForms |
| `New.Data.heightLe_liftDeterminant_ratio` | 99 | 13 | New.OneLift.LiftVolumeHeight |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 98 | 22 | New.OneLift.ComparisonOperator.GluingMaps |
| `New.Data.filling` | 98 | 29 | New.Spanning.Bessel.FillingData |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | 97 | 46 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` | 96 | 30 | New.UpperBound.Divisibility.ChainDatumExpansion |
| `New.Data.weylNormSq_restrictedChain_le` | 95 | 33 | New.UpperBound.Size.ArchimedeanSize |
| `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing` | 92 | 65 | New.OneLift.ComparisonOperator.ProductsSpan |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 91 | 94 | New.OneLift.ComparisonOperator.ThreeExchanges |
| `New.Data.exists_colengthDvd_gaugeLe_compositeLift` | 91 | 24 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.span_short_integralRamified_eq_top` | 90 | 31 | New.Reduction.ShortAndEnough |
| `New.Selmer.ribet_columns` | 89 | 53 | New.Congruences.FirstOrder.RibetElement |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4750（Lib の閉包 15533 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 954 |
| `Lib.Adelic` | 834 |
| `Lib.General` | 822 |
| `Lib.DiscreteSeries` | 500 |
| `Lib.PadicHodge` | 442 |
| `Lib.ClassField` | 414 |
| `Lib.GLn` | 177 |
| `Lib.GaloisRep` | 170 |
| `Lib.SiegelWeil` | 167 |
| `Lib.CM` | 156 |
| `Lib.LocalGL` | 47 |
| `Lib.Shimura` | 38 |
| `Lib.Analytic` | 16 |
| `Lib.Cohomology` | 4 |
| `Lib.Cyclotomic` | 4 |
| `Lib.PadicComparison` | 2 |
| `Lib.Speed` | 2 |
| `Lib.Base` | 1 |


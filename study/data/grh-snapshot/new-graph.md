# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：28575。うち New（と Main・Statements）：6022
- New → New の辺：76524。New → Lib の辺：55567
- 輪（2 つ以上のノードの強連結成分）：46
    - 18 ノード：`Exchange.IntegralFrame`、`Exchange.IntegralFrame.BlockRelations`、`Exchange.IntegralFrame.BlockRelations.dualK_mul_L`、`Exchange.IntegralFrame.BlockRelations.dualL_mul_L`、`Exchange.IntegralFrame.BlockRelations.isIntMatrix_L`、`Exchange.IntegralFrame.BlockRelations.isIntMatrix_dualK` …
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

順向きの辺 40772、逆向きの辺 9114（18.3%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 8 | 72 |
| BesselPoincare | 94 | 65 |
| LowerBound | 1547 | 57 |
| UpperBound | 269 | 57 |
| AutomorphicForm | 404 | 51 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 318 | 46 |
| ThetaLift | 993 | 44 |
| Setting | 276 | 43 |
| ThetaFunction | 457 | 37 |
| NumberTheory | 927 | 28 |
| Criterion | 1 | 14 |
| JetEstimates | 159 | 8 |
| DiscreteSeries | 336 | 3 |
| LinearAlgebra | 222 | 2 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | MainInequality | BesselPoincare | LowerBound | UpperBound | AutomorphicForm | OneSidedBound | YoungDiagram | ThetaLift | Setting | ThetaFunction | NumberTheory | Criterion | JetEstimates | DiscreteSeries | LinearAlgebra | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 29 | 6 | 21 | 56 |  | 49 | 6 | 123 |  | 23 |  |  |  | 6 |  |
| **BesselPoincare** |  |  |  |  | 129 |  | 324 |  | 1554 |  | 93 |  |  | 2 | 1 |  |
| **LowerBound** |  |  |  |  | 894 |  | 3010 | 2568 | 11134 | 29 | 3315 |  | 12 | 5 | 26 |  |
| **UpperBound** |  |  |  |  | 627 |  | 1027 | 500 | 3046 | 30 | 793 |  | 22 |  | 12 |  |
| **AutomorphicForm** |  |  |  |  |  |  | 730 |  | 2679 |  | 661 |  |  |  | 10 |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  | 65 |  | 13 | 1 |  |  |  | 2 |
| **YoungDiagram** |  |  |  |  |  |  |  |  | 1773 |  | 4 |  |  | 1 |  |  |
| **ThetaLift** |  |  |  |  | 489 |  | 1097 |  | 3472 | 123 | 1472 |  | 15 |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  | 4 | 8 |  |  |  |  |  |
| **ThetaFunction** |  |  |  |  |  |  |  |  | 1080 |  | 267 |  |  |  |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  | 5296 |  |  |  |  |  |  |  |
| **Criterion** |  |  |  |  |  |  |  |  |  |  | 2 |  |  |  |  |  |
| **JetEstimates** |  |  |  |  |  |  | 48 |  | 769 | 170 | 162 |  |  |  |  |  |
| **DiscreteSeries** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **LinearAlgebra** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- NumberTheory、Setting、ThetaFunction

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 6 | OneSidedBound |
| 5 | MainInequality |
| 4 | LowerBound、UpperBound |
| 3 | BesselPoincare、ThetaLift |
| 2 | AutomorphicForm、JetEstimates |
| 1 | Criterion、YoungDiagram |
| 0 | DiscreteSeries、LinearAlgebra、NumberTheory、Setting、Statements、ThetaFunction |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 272 |
| 1 | 268 |
| 2 | 230 |
| 3 | 174 |
| 4 | 164 |
| 5 | 126 |
| 6 | 102 |
| 7 | 63 |
| 8 | 64 |
| 9 | 48 |
| 10 | 31 |
| 11 | 19 |
| 12 | 19 |
| 13 | 24 |
| 14 | 32 |
| 15 | 27 |
| 16 | 14 |
| 17 | 17 |
| 18 | 22 |
| 19 | 35 |
| 20 | 46 |
| 21 | 50 |
| 22 | 62 |
| 23 | 72 |
| 24 | 61 |
| 25 | 65 |
| 26 | 66 |
| 27 | 67 |
| 28 | 74 |
| 29 | 61 |
| 30 | 44 |
| 31 | 39 |
| 32 | 25 |
| 33 | 23 |
| 34 | 16 |
| 35 | 13 |
| 36 | 20 |
| 37 | 22 |
| 38 | 36 |
| 39 | 40 |
| 40 | 52 |
| 41 | 42 |
| 42 | 74 |
| 43 | 83 |
| 44 | 88 |
| 45 | 96 |
| 46 | 102 |
| 47 | 114 |
| 48 | 97 |
| 49 | 110 |
| 50 | 116 |
| 51 | 132 |
| 52 | 125 |
| 53 | 102 |
| 54 | 111 |
| 55 | 87 |
| 56 | 66 |
| 57 | 99 |
| 58 | 84 |
| 59 | 86 |
| 60 | 61 |
| 61 | 59 |
| 62 | 77 |
| 63 | 86 |
| 64 | 78 |
| 65 | 83 |
| 66 | 70 |
| 67 | 60 |
| 68 | 51 |
| 69 | 41 |
| 70 | 26 |
| 71 | 20 |
| 72 | 12 |
| 73 | 20 |
| 74 | 28 |
| 75 | 33 |
| 76 | 28 |
| 77 | 48 |
| 78 | 63 |
| 79 | 62 |
| 80 | 46 |
| 81 | 42 |
| 82 | 38 |
| 83 | 51 |
| 84 | 45 |
| 85 | 50 |
| 86 | 33 |
| 87 | 30 |
| 88 | 24 |
| 89 | 19 |
| 90 | 13 |
| 91 | 14 |
| 92 | 10 |
| 93 | 6 |
| 94 | 5 |
| 95 | 2 |
| 98 | 1 |
| 100 | 5 |
| 101 | 6 |
| 102 | 4 |
| 103 | 4 |
| 104 | 7 |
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
New.grh  [6022]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [5996]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [5978]  (OneSidedBound)
      New.Data.primeRemainder_le  [5737]  (OneSidedBound)
        New.star_inequality  [5666]  (MainInequality.MainInequality)
          New.Data.integral_forms_long_of_targetIndexNorm_le  [2492]  (LowerBound.TheoremC)
            New.Data.isComparisonOperator_comparisonOp  [308]  (LowerBound.ComparisonOperators.OperatorHeight)
              New.Rows.periodLift_injective  [96]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing  [93]  (LowerBound.ComparisonOperators.ProductsSpan)
                  New.Data.carrierCoefficientIntegral_spec  [35]  (LowerBound.ComparisonOperators.ProductsSpan)
                    New.Data.averagedKernelDatum_error_le  [15]  (LowerBound.ComparisonOperators.ProductsSpan)
              New.Rows.isIntegralAndSmall_firstFactor  [27]  (LowerBound.ComparisonOperators.FirstFactorPairings)
                New.Data.leftSideSeriesScale_spec  [26]  (LowerBound.CarrierForms.FirstFactorBounds)
              New.Rows.twistFactor_mul_inner_adjoint_glue  [24]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [20]  (LowerBound.ComparisonOperators.GluingMap)
              New.Data.isOrthogonalToFalseLifts_comparisonOp  [19]  (LowerBound.ComparisonOperators.OperatorHeight)
                New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [18]  (LowerBound.ComparisonOperators.GluingMaps)
                  New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [17]  (LowerBound.ComparisonOperators.GluedFalseLiftPeriods)
              New.Data.hasWeightNormSqLeIf_stackedDetProd  [17]  (LowerBound.ComparisonGeometry.LineCoordinates)
              New.Data.normSqAt_comparisonOp_le  [16]  (LowerBound.ComparisonOperators.OperatorHeight)
            New.Data.mainPairTestCoefficient_spec  [306]  (LowerBound.HeckeValues.TestFormPairings)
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
              New.Data.monomialKernelTestForm_spec  [29]  (LowerBound.HeckeValues.TestFormPairings)
            New.exists_isRegularFamily  [187]  (LowerBound.RegularFamily)
              New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [186]  (LowerBound.RegularFamily.TwistAtOnePrime)
                New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le  [82]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                  New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe  [80]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                    New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le  [53]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                      New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq  [51]  (LowerBound.RegularFamily.Twisting.LValueSystems)
                        New.Data.CriticalPair.criticalTwistMeasure_spec  [27]  (LowerBound.RegularFamily.Twisting.ClassSums)
                          New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart  [19]  (LowerBound.RegularFamily.Twisting.ClassSums)
                            New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart  [15]  (ThetaLift.PairLifts.AlgebraicPartIntegrality)
                    New.Selmer.exists_selmerData_isTorsionLevel  [19]  (LowerBound.RegularFamily.Twisting.TwistingTheorem)
                      GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum  [18]  (LowerBound.RegularFamily.Twisting.MainSummands)
                New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData  [34]  (LowerBound.RegularFamily.DenominatorForLifts)
                  New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData  [27]  (LowerBound.RegularFamily.DenominatorForLifts)
            New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer  [186]  (LowerBound.AuxiliaryFormSpanning)
              New.Data.span_short_lifts_eq_top  [183]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [71]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [19]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                      New.Data.HasPeterssonDiagonalPeriodFormula.integral_eq_firstPathPeriod  [15]  (LowerBound.AuxiliaryForms.FirstPath)
                New.Data.transposedChainPeterssonMap_range_eq_top  [67]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [66]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [64]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [52]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [51]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [35]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                            New.Exchange.norm_realConv_translatedCoeff_le  [29]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                              New.Exchange.norm_poincare_period_sub_le  [22]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
            New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [142]  (LowerBound.FalseLifts.PeriodVanishing)
              New.Rows.stdClassSum_gramForm_eq_zero  [138]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [137]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                  New.Rows.descentsVanish_hyperbolicSum  [132]  (LowerBound.FalseLifts.DescentTowerVanishing)
                    New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [110]  (LowerBound.FalseLifts.InitialDescentVanishing)
                      New.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [42]  (LowerBound.FalseLifts.DescentKernelAverages)
                        New.DescentPair.eq_smul_translatedBlockFn  [15]  (LowerBound.FalseLifts.DescentPointActions)
                      New.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [38]  (LowerBound.FalseLifts.InitialDescentVanishing)
                    New.SiegelWeil.descentsVanish_add_planes  [19]  (LowerBound.FalseLifts.HyperbolicPlaneStep)
            New.Data.exists_transfersPeriods_first_last  [127]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.exists_transfersPeriods_of_turn  [99]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurnKernels)
                New.Data.Corner.IsTurn.isPathDatum_turned  [22]  (LowerBound.AuxiliaryForms.TurnedPathData)
              New.Data.firstLastPathDatum_spec  [23]  (LowerBound.AuxiliaryForms.DiagonalTurns)
            New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [96]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [37]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                New.Data.exists_inner_chain_eq  [34]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                  New.Data.exists_inner_weightedChain_eq  [16]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                    New.Exchange.IsTriangle.exists_inner_weightedChain_eq  [15]  (LinearAlgebra.WeightedTriangleChains)
              New.Data.normDet_goodLift_sq_eq  [19]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm  [18]  (LowerBound.ChainDeterminants.RallisHeckeOperator)
            New.Data.exists_isTriangle  [60]  (LowerBound.ChainDeterminants.ChainGramForms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [27]  (LowerBound.ChainDeterminants.ChainGramForms)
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
          New.Data.exists_targetMinorCoordinates_projectedPoincare  [618]  (UpperBound.ProjectedPoincareLocalBounds)
            New.Data.targetIndexNorm_projectedPoincare_le  [281]  (UpperBound.ProjectedPoincareMinors)
              New.Data.zpow_smul_projectedPoincare_lift_mem_lattice  [279]  (UpperBound.ProjectedPoincareMinors)
                New.Data.localSourceModule_gauge  [273]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.gaugeLe_compositeLift_at_N  [92]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [59]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                      New.Data.doubleLiftChain_eq_smul_chain  [53]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                        New.IsSplitLevel.compUpTo_gluedLift_eq_smul  [31]  (ThetaLift.UpperRow.LiftLawsModuloN)
                    New.Data.gaugeLe_compositeLift_at_N_mul  [19]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [68]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [64]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [58]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransferProduct_spec  [38]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                          New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [18]  (UpperBound.Divisibility.NeighborLiftValuation)
                  New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss  [68]  (JetEstimates.Divisibility.VacuumJetBounds)
                    New.Parameters.norm_jet_minorProd_le_of_charges_factorialLoss  [58]  (JetEstimates.Divisibility.MinorJetDivisibility)
                      New.exists_congruenceDirectionInputs  [35]  (JetEstimates.Divisibility.NullFrames)
                  New.Data.le_divisibilityBound_sub_liftDiagramLoss  [19]  (UpperBound.Divisibility.GainComparison)
            New.Data.exists_sourceColengthNorms  [264]  (UpperBound.ProjectedPoincareLocalBounds)
              New.Data.exists_localSourceModule_colengthNorm  [262]  (UpperBound.ProjectedPoincareLocalBounds)
                New.Data.exists_exceptionalSourceCoordinates  [217]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
                  _private.New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates.0.New.Data.IsMarked.exists_truncatedColengthMatrix_pow  [211]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [208]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                      New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle  [183]  (AutomorphicForm.SourceForms.HeckeEdgeCoordinates)
                        New.Average.invariantAverage_spec  [25]  (LinearAlgebra.LeviSchur.InvariantAverage)
                        New.prod_mul_volume_real_inter_degreeSlab  [19]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                          New.volume_real_inter_degreeSlab_eq_signed_sum  [15]  (LinearAlgebra.InterlacingGeometry.PieriCone)
                New.Data.exists_sourceCoordinates_at_levelPrime  [24]  (UpperBound.Divisibility.SourceMinorCoordinates)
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
          New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective  [202]  (DiscreteSeries.StationaryPeriod)
            New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le  [197]  (DiscreteSeries.StationaryPeriod)
              New.DiscreteSeries.IsLaplaceDatum.laplace_method  [172]  (DiscreteSeries.LaplaceMethod)
                New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add  [159]  (DiscreteSeries.LaplaceMethod)
                  New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add_mul_pow  [155]  (DiscreteSeries.LaplaceMethod)
                    New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add  [153]  (DiscreteSeries.LaplaceMethod)
                      New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near  [109]  (DiscreteSeries.LaplaceMethod)
                        New.DiscreteSeries.gaussianAmplitude_spec  [99]  (DiscreteSeries.Laplace.GaussianShape)
                          New.DiscreteSeries.weightMinors_neg_paramAddRho_eq_cexp  [66]  (DiscreteSeries.Laplace.GaussianShape)
                            New.DiscreteSeries.weightMinors_conj_triangularCorrectedExp_eq_cexp  [62]  (DiscreteSeries.Laplace.GaussianShape)
                              New.DiscreteSeries.principalMinor_conj_triangularCorrectedExp_eq_cexp  [60]  (DiscreteSeries.Minors.NearIdentity)
                                New.DiscreteSeries.det_one_add_proj_mul_eq_exp  [42]  (DiscreteSeries.Minors.SecondOrder)
                                  New.DiscreteSeries.expMinorError_spec  [16]  (DiscreteSeries.Minors.SecondOrder)
                                  New.DiscreteSeries.norm_logMinorRemainder_le  [16]  (DiscreteSeries.Minors.SecondOrder)
                      New.DiscreteSeries.IsLaplaceDatum.polarTranslate_spec  [32]  (DiscreteSeries.Laplace.Localization)
              New.DiscreteSeries.IsStationary.isLaplaceDatum  [16]  (DiscreteSeries.StationaryPeriod)
          New.Parameters.hasNormalForm_atRoot  [58]  (ThetaFunction.ThetaProducts.NormalForm)
            New.CMLattice.exponentAtRoot_spec  [20]  (ThetaFunction.CurveTheta.Exponent)
          New.DiscreteSeries.IsSteep.stationaryMatrices_spec  [53]  (DiscreteSeries.Positions.Stationary)
          New.Data.instHasLevelAndSizeBoundsEFilling  [50]  (BesselPoincare.LevelAndVolume)
            New.Data.scaledSiegelConst_le  [23]  (BesselPoincare.LevelAndVolume)
          New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [37]  (UpperBound.TheoremASpanning)
            New.Data.normSqAt_projectedPoincare_le  [31]  (UpperBound.ProjectedPoincareNorm)
              New.Data.weylNormSq_compositeLift_le  [24]  (UpperBound.Size.CompositeLiftSize)
                New.Data.weylNormSq_restrictedChain_le  [23]  (UpperBound.Size.CompositeLiftSize)
          New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul  [37]  (ThetaFunction.JetNormalForm)
          New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le  [34]  (MainInequality.Application.SecondMoment)
            New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le  [31]  (MainInequality.Application.SecondMoment)
              New.sum_height_inv_cube_le  [19]  (NumberTheory.General.FrequencySums)
                New.sum_weight_filter_denominator_eq_le  [17]  (NumberTheory.General.FrequencySums)
          New.Data.sum_allowedLoss_mul_log_le  [26]  (UpperBound.Divisibility.PrimeLossTotals)
          New.Parameters.norm_jet_le_of_isVacuumCombination  [21]  (JetEstimates.Size.GaloisJetBounds)
            New.Parameters.norm_jet_translate_le  [19]  (JetEstimates.Size.GaloisJetBounds)
          New.Parameters.norm_jet_jetSeries_le_one  [20]  (JetEstimates.Divisibility.VacuumJetBounds)
          New.Parameters.pairedOrbitLength_spec  [20]  (NumberTheory.Field.CyclotomicFrames)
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

`New.star_inequality` が支配する New の宣言 5666（自身を含む）のうち、宣言 10 以上の枝 24 本に属するもの 4277、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）1388。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 2492 | LowerBound 1542、ThetaLift 430、NumberTheory 132、ThetaFunction 131、JetEstimates 76 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` | 618 | NumberTheory 160、LinearAlgebra 150、UpperBound 95、ThetaLift 88、JetEstimates 60 |
| `New.Data.seesaw_identity` | 486 | ThetaLift 302、UpperBound 95、AutomorphicForm 80、NumberTheory 9 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` | 202 | DiscreteSeries 202 |
| `New.Parameters.hasNormalForm_atRoot` | 58 | ThetaFunction 52、NumberTheory 6 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` | 53 | DiscreteSeries 53 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 50 | BesselPoincare 45、Setting 5 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 37 | YoungDiagram 11、UpperBound 9、ThetaLift 8、AutomorphicForm 5、NumberTheory 3 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | 37 | ThetaFunction 37 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | 34 | NumberTheory 23、BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| `New.Data.sum_allowedLoss_mul_log_le` | 26 | UpperBound 17、NumberTheory 5、JetEstimates 2、YoungDiagram 2 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` | 21 | ThetaFunction 13、JetEstimates 8 |
| `New.Parameters.norm_jet_jetSeries_le_one` | 20 | ThetaFunction 18、JetEstimates 1、NumberTheory 1 |
| `New.Parameters.pairedOrbitLength_spec` | 20 | NumberTheory 20 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` | 16 | ThetaLift 16 |
| `New.Data.le_finrank_ramifiedSourceForm` | 16 | AutomorphicForm 16 |
| `New.Parameters.exists_isJetConjugation` | 13 | ThetaFunction 13 |
| `New.Data.trace_heckeOnGood_eq` | 12 | AutomorphicForm 11、Setting 1 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` | 12 | ThetaFunction 6、NumberTheory 6 |
| `New.CMLattice.exponentCongruenceCoeff_spec` | 11 | ThetaFunction 11 |
| `New.exists_few_translates_finrank_map_ge` | 11 | LinearAlgebra 11 |
| `New.Data.compositeLiftLogError_le_errorUnit` | 11 | NumberTheory 6、UpperBound 5 |
| `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | 11 | AutomorphicForm 11 |
| `New.Parameters.instWeilDataE` | 10 | NumberTheory 10 |
| （共有） | 1136 | NumberTheory 283、YoungDiagram 175、ThetaLift 135、ThetaFunction 131、AutomorphicForm 124、Setting 112 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Parameters` | inductive | 3314 | New.Setting.Parameters.FieldTower |
| `New.Data` | inductive | 2720 | New.Setting.Data |
| `New.Parameters.instFieldE` | def | 2344 | New.Setting.Parameters.FieldTower |
| `New.Data.towerExp` | def | 1993 | New.Setting.Data |
| `New.Data.E` | def | 1877 | New.Setting.Data |
| `New.Parameters.instCMTypeE` | def | 1516 | New.Setting.Parameters.FieldsAndPlaces |
| `New.Data.instNumberFieldE` | thm | 1439 | New.Setting.Data |
| `New.Data.instIsCMFieldE` | thm | 1015 | New.Setting.Data |
| `New.Data.m` | def | 909 | New.Setting.Data |
| `New.Data.Φ` | def | 856 | New.Setting.Data |
| `New.Data.t` | def | 817 | New.Setting.Data |
| `New.Data.RowIndex` | def | 746 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instFintypeRowIndex` | def | 720 | New.YoungDiagram.Indices.RowIndices |
| `New.Parameters.E` | def | 677 | New.Setting.Parameters.FieldTower |
| `New.Data.instDecidableEqRowIndex` | def | 669 | New.YoungDiagram.Indices.RowIndices |
| `New.Parameters.instWeilDataE` | def | 617 | New.NumberTheory.Field.WeilData |
| `New.Data.n` | def | 572 | New.Setting.Data |
| `New.Parameters.d` | def | 569 | New.Setting.Parameters.FieldTower |
| `New.DescentPair.toLevelPlaces` | def | 449 | New.ThetaLift.DescentPair.Basic |
| `New.Data.TameChar` | inductive | 439 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.InitIndex` | def | 430 | New.Setting.Sizes.LiftIndices |
| `New.Data.MFoldTwist` | inductive | 401 | New.NumberTheory.Twists.TameCharacters |
| `New.Parameters.instNumberFieldE` | thm | 386 | New.Setting.Parameters.FieldTower |
| `New.Parameters.q₀` | def | 367 | New.Setting.Parameters.FieldTower |
| `New.Data.LiftIndex` | def | 359 | New.Setting.Sizes.LiftIndices |
| `New.Data.r` | def | 357 | New.Setting.Data |
| `New.Data.X` | def | 355 | New.Setting.Sizes.LiftIndices |
| `New.DescentPair` | inductive | 353 | New.ThetaLift.DescentPair.Basic |
| `New.DescentPair.incl` | def | 342 | New.ThetaLift.DescentPair.Basic |
| `New.instFintypeBlockIndex` | def | 329 | New.YoungDiagram.General.BlockIndex |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 192 | 61 | New.LowerBound.TheoremC |
| `New.star_inequality` | 147 | 78 | New.MainInequality.MainInequality |
| `New.Data.mainPairTestCoefficient_spec` | 121 | 93 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 120 | 146 | New.LowerBound.RegularFamily.DenominatorForLifts |
| `New.Data.leftSideSeriesScale_spec` | 119 | 68 | New.LowerBound.CarrierForms.FirstFactorBounds |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 116 | 73 | New.LowerBound.RegularFamily.TwistAtOnePrime |
| `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` | 111 | 70 | New.LowerBound.ComparisonOperators.ProductsSpan |
| `New.Data.seesaw_identity` | 108 | 57 | New.UpperBound.Seesaw.SeesawIdentity |
| `New.Data.isTestForm_normalizedPairLiftClassSum_pointForm` | 107 | 120 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.gridRestrictionPoint_spec` | 104 | 34 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.norm_map_untwistedNormMultiplier_le` | 101 | 21 | New.LowerBound.HeckeValues.UntwistedPairNorm |
| `New.Data.norm_lastPathPeriod_le` | 101 | 35 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 99 | 22 | New.LowerBound.ComparisonOperators.GluingMapBounds |
| `New.Data.lastPathPeriodDenominator_spec` | 96 | 36 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` | 96 | 47 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.filling` | 91 | 29 | New.BesselPoincare.LocalBesselSystems |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 89 | 96 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.sqrt_weylNormSq_lastPathKernel_le` | 89 | 35 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Data.localSourceModule_colengthDvd_at_levelPrime` | 89 | 13 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.localSourceModule_gauge` | 88 | 15 | New.UpperBound.Divisibility.LocalDivisibility |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：3258（Lib の閉包 22553 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 775 |
| `Lib.Adelic` | 703 |
| `Lib.General` | 622 |
| `KeyTheorems.GoodTwists` | 185 |
| `Lib.CM` | 173 |
| `KeyTheorems.PoincareMap` | 152 |
| `Lib.ClassField` | 148 |
| `Lib.DiscreteSeries` | 135 |
| `NumberTheory.ProductFormula` | 56 |
| `KeyTheorems.HeckeColength` | 51 |
| `KeyTheorems.Exchange` | 45 |
| `Lib.GaloisRep` | 45 |
| `Lib.GLn` | 38 |
| `Representations.FiniteGL` | 31 |
| `Lib.SiegelWeil` | 30 |
| `Lib.PadicHodge` | 26 |
| `Lib.LocalGL` | 16 |
| `Lib.Analytic` | 15 |
| `Lib.Shimura` | 11 |
| `Lib.Cyclotomic` | 1 |


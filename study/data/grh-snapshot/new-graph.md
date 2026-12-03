# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：28586。うち New（と Main・Statements）：3572
- New → New の辺：49841。New → Lib の辺：51076
- 輪（2 つ以上のノードの強連結成分）：46
    - 18 ノード：`Exchange.IntegralFrame`、`Exchange.IntegralFrame.BlockRelations`、`Exchange.IntegralFrame.BlockRelations.dualK_mul_L`、`Exchange.IntegralFrame.BlockRelations.dualL_mul_L`、`Exchange.IntegralFrame.BlockRelations.isIntMatrix_L`、`Exchange.IntegralFrame.BlockRelations.isIntMatrix_dualK` …
    - 13 ノード：`Weil.Heisenberg.IsVacuum`、`Weil.Heisenberg.IsVacuum.Model`、`Weil.Heisenberg.IsVacuum.apply_neg`、`Weil.Heisenberg.IsVacuum.apply_zero`、`Weil.Heisenberg.IsVacuum.conj_apply`、`Weil.Heisenberg.IsVacuum.cont` …
    - 8 ノード：`New.GridPath`、`New.GridPath.brecOn.go`、`New.GridPath.ctorElim`、`New.GridPath.ctorElimType`、`New.GridPath.ctorIdx`、`New.GridPath.down.elim` …
    - 7 ノード：`ClassField.DiscreteModule`、`ClassField.DiscreteModule.V`、`ClassField.DiscreteModule.addCommGroup`、`ClassField.DiscreteModule.continuous`、`ClassField.DiscreteModule.moduleR`、`ClassField.DiscreteModule.topologicalSpace` …
    - 7 ノード：`Existence.LineBundle`、`Existence.LineBundle.cover`、`Existence.LineBundle.opens`、`Existence.LineBundle.regular`、`Existence.LineBundle.transition`、`Existence.LineBundle.transition_self` …
    - 5 ノード：`UnitaryGroups.Space`、`UnitaryGroups.Space.J`、`UnitaryGroups.Space.gram_point`、`UnitaryGroups.Space.map_J`、`UnitaryGroups.Space.x`
    - 5 ノード：`NumberFields.IsPadicAt`、`NumberFields.IsPadicAt.comap_eq`、`NumberFields.IsPadicAt.continuous`、`NumberFields.IsPadicAt.map_algebraMap`、`NumberFields.IsPadicAt.valRingBelow_eq`
    - 4 ノード：`Existence.ValuativeArc`、`Existence.ValuativeArc.genericPt`、`Existence.ValuativeArc.genericPt_eq`、`Existence.ValuativeArc.toAlgebra`
    - 4 ノード：`PadicHodge.Lift.DiagTensor`、`PadicHodge.Lift.DiagTensor.instIsScalarTowerOfWittCFlat`、`PadicHodge.Lift.DiagTensor.instModule`、`PadicHodge.Lift.instAddCommGroupDiagTensor`
    - 3 ノード：`UnitaryGroups.Gf`、`UnitaryGroups.Gf.atPlace`、`UnitaryGroups.instGroupGf`

## 1. New のフォルダの間の辺

行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。

順向きの辺 32946、逆向きの辺 873（2.6%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 8 | 72 |
| ThetaLift | 450 | 67 |
| BesselPoincare | 94 | 65 |
| LowerBound | 1548 | 57 |
| UpperBound | 269 | 57 |
| AutomorphicForm | 253 | 54 |
| OneSidedBound | 9 | 51 |
| JetEstimates | 30 | 49 |
| YoungDiagram | 220 | 48 |
| NumberTheory | 478 | 47 |
| Setting | 209 | 43 |
| Criterion | 1 | 14 |
| Statements | 2 | 1 |
| LinearAlgebra | 1 | 0 |

| 使う側 \ 使われる側 | MainInequality | ThetaLift | BesselPoincare | LowerBound | UpperBound | AutomorphicForm | OneSidedBound | JetEstimates | YoungDiagram | NumberTheory | Setting | Criterion | Statements | LinearAlgebra |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 6 | 29 | 6 | 21 | 56 |  |  | 44 | 22 | 99 |  |  |  |
| **ThetaLift** |  |  |  |  |  | 452 |  |  | 851 | 919 | 2339 |  |  |  |
| **BesselPoincare** |  |  |  |  |  | 123 |  |  | 317 | 60 | 1254 |  |  |  |
| **LowerBound** |  | 548 |  |  |  | 873 |  | 8 | 2732 | 2993 | 8096 |  |  |  |
| **UpperBound** |  | 324 |  |  |  | 587 |  |  | 725 | 651 | 2255 |  |  |  |
| **AutomorphicForm** |  |  |  |  |  |  |  |  | 642 | 434 | 1987 |  |  |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  |  | 5 | 39 | 1 | 2 |  |
| **JetEstimates** |  |  |  |  |  |  |  |  |  | 50 | 309 |  |  |  |
| **YoungDiagram** |  |  |  |  |  |  |  |  |  | 4 | 1518 |  |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  |  |  | 2437 |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Criterion** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **LinearAlgebra** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：0

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 7 | OneSidedBound |
| 6 | MainInequality |
| 5 | LowerBound、UpperBound |
| 4 | BesselPoincare、ThetaLift |
| 3 | AutomorphicForm |
| 2 | JetEstimates、YoungDiagram |
| 1 | NumberTheory |
| 0 | Criterion、LinearAlgebra、Setting、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 72 |
| 1 | 67 |
| 2 | 50 |
| 3 | 38 |
| 4 | 37 |
| 5 | 28 |
| 6 | 15 |
| 7 | 7 |
| 8 | 15 |
| 9 | 12 |
| 10 | 6 |
| 11 | 2 |
| 12 | 3 |
| 13 | 2 |
| 14 | 6 |
| 15 | 4 |
| 16 | 4 |
| 17 | 5 |
| 18 | 4 |
| 19 | 2 |
| 20 | 10 |
| 21 | 10 |
| 22 | 16 |
| 23 | 17 |
| 24 | 23 |
| 25 | 27 |
| 26 | 26 |
| 27 | 22 |
| 28 | 23 |
| 29 | 24 |
| 30 | 22 |
| 31 | 20 |
| 32 | 9 |
| 33 | 11 |
| 34 | 6 |
| 35 | 6 |
| 36 | 8 |
| 37 | 5 |
| 38 | 9 |
| 39 | 6 |
| 40 | 34 |
| 41 | 33 |
| 42 | 63 |
| 43 | 71 |
| 44 | 78 |
| 45 | 83 |
| 46 | 93 |
| 47 | 104 |
| 48 | 92 |
| 49 | 106 |
| 50 | 109 |
| 51 | 128 |
| 52 | 120 |
| 53 | 98 |
| 54 | 100 |
| 55 | 81 |
| 56 | 59 |
| 57 | 65 |
| 58 | 61 |
| 59 | 68 |
| 60 | 48 |
| 61 | 44 |
| 62 | 55 |
| 63 | 66 |
| 64 | 60 |
| 65 | 74 |
| 66 | 63 |
| 67 | 54 |
| 68 | 47 |
| 69 | 39 |
| 70 | 23 |
| 71 | 13 |
| 72 | 5 |
| 73 | 14 |
| 74 | 15 |
| 75 | 18 |
| 76 | 18 |
| 77 | 34 |
| 78 | 54 |
| 79 | 52 |
| 80 | 35 |
| 81 | 29 |
| 82 | 31 |
| 83 | 46 |
| 84 | 41 |
| 85 | 47 |
| 86 | 31 |
| 87 | 29 |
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
- 112：`New.Data.isComparisonOperator_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 112：`New.Data.span_short_lifts_eq_top`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 111：`New.Data.isOrthogonalToFalseLifts_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 111：`New.Data.inner_goodLift_comparisonOp`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 111：`New.Data.lowerChain_integral_and_weylNormSq_le`（New.LowerBound.AuxiliaryForms.SpanningForms）
- 110：`New.Data.dualPairing_eq_mul_lastPathPeriod`（New.LowerBound.AuxiliaryForms.LowerChainPairings）
- 110：`New.Data.adjoint_glue_goodLift`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 109：`New.Rows.twistFactor_ne_zero`（New.LowerBound.ComparisonOperators.GluingMaps）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [3572]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [3568]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [3564]  (OneSidedBound)
      New.Data.primeRemainder_le  [3394]  (OneSidedBound)
        New.star_inequality  [3331]  (MainInequality.MainInequality)
          New.Data.integral_forms_long_of_targetIndexNorm_le  [2001]  (LowerBound.TheoremC)
            New.Data.isComparisonOperator_comparisonOp  [300]  (LowerBound.ComparisonOperators.OperatorHeight)
              New.Rows.periodLift_injective  [93]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing  [90]  (LowerBound.ComparisonOperators.ProductsSpan)
                  New.Data.carrierCoefficientIntegral_spec  [33]  (LowerBound.ComparisonOperators.ProductsSpan)
              New.Rows.isIntegralAndSmall_firstFactor  [27]  (LowerBound.ComparisonOperators.FirstFactorPairings)
                New.Data.leftSideSeriesScale_spec  [26]  (LowerBound.CarrierForms.FirstFactorBounds)
              New.Rows.twistFactor_mul_inner_adjoint_glue  [24]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Rows.inner_adjoint_glue_goodLift_eq_sum_integral  [20]  (LowerBound.ComparisonOperators.GluingMap)
              New.Data.isOrthogonalToFalseLifts_comparisonOp  [19]  (LowerBound.ComparisonOperators.OperatorHeight)
                New.Rows.isOrthogonalToFalseLifts_glue_periodLift  [18]  (LowerBound.ComparisonOperators.GluingMaps)
                  New.Rows.thetaKernelPairing_adjoint_glue_eq_zero  [17]  (LowerBound.ComparisonOperators.GluedFalseLiftPeriods)
              New.Data.hasWeightNormSqLeIf_stackedDetProd  [17]  (LowerBound.ComparisonGeometry.LineCoordinates)
              New.Data.normSqAt_comparisonOp_le  [16]  (LowerBound.ComparisonOperators.OperatorHeight)
            New.exists_isRegularFamily  [184]  (LowerBound.RegularFamily)
              New.Selmer.exists_mFoldTwist_hasDenominatorsLe  [183]  (LowerBound.RegularFamily.TwistAtOnePrime)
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
            New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer  [172]  (LowerBound.AuxiliaryFormSpanning)
              New.Data.span_short_lifts_eq_top  [169]  (LowerBound.AuxiliaryForms.SpanningForms)
                New.Data.lowerChain_integral_and_weylNormSq_le  [68]  (LowerBound.AuxiliaryForms.SpanningForms)
                  New.Data.dualPairing_eq_mul_lastPathPeriod  [19]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                    New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                      New.Data.HasPeterssonDiagonalPeriodFormula.integral_eq_firstPathPeriod  [15]  (LowerBound.AuxiliaryForms.FirstPath)
                New.Data.transposedChainPeterssonMap_range_eq_top  [58]  (LowerBound.AuxiliaryForms.FirstPath)
                  New.Data.eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero  [57]  (LowerBound.AuxiliaryForms.FirstPath)
                    New.Data.gridRestrictionPoint_spec  [55]  (LowerBound.AuxiliaryForms.DeepLevelVanishing)
                      New.Exchange.peterssonRestrictPoint_spec  [52]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                        New.Exchange.eq_zero_of_petersson_translate_eq_zero  [51]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                          New.Exchange.norm_le_half_of_le_firstMinimum  [35]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                            New.Exchange.norm_realConv_translatedCoeff_le  [29]  (LowerBound.AuxiliaryForms.DeepLevelRestriction)
                              New.Exchange.norm_poincare_period_sub_le  [22]  (LowerBound.AuxiliaryForms.DeepLevelPeriods)
            New.Rows.stdClassSum_gramForm_kernelVector_eq_zero  [142]  (LowerBound.FalseLifts.PeriodVanishing)
              New.Rows.stdClassSum_gramForm_eq_zero  [138]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero  [137]  (LowerBound.FalseLifts.KernelPeriodVanishing)
                  New.Rows.descentsVanish_hyperbolicSum  [132]  (LowerBound.FalseLifts.DescentTowerVanishing)
                    ThetaLift.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate  [110]  (LowerBound.FalseLifts.InitialDescentVanishing)
                      ThetaLift.DescentPair.eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio  [42]  (LowerBound.FalseLifts.DescentKernelAverages)
                        ThetaLift.DescentPair.eq_smul_translatedBlockFn  [15]  (LowerBound.FalseLifts.DescentPointActions)
                      ThetaLift.DescentPair.descentPairing_eq_zero_of_not_hasIntegralBlockRatio  [38]  (LowerBound.FalseLifts.InitialDescentVanishing)
                    New.SiegelWeil.descentsVanish_add_planes  [19]  (LowerBound.FalseLifts.HyperbolicPlaneStep)
            New.Data.exists_transfersPeriods_first_last  [126]  (LowerBound.AuxiliaryForms.DiagonalTurns)
              New.Data.exists_transfersPeriods_of_turn  [99]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_diagonal  [32]  (LowerBound.AuxiliaryForms.DiagonalTurnKernels)
                New.Data.Corner.IsTurn.isPathDatum_turned  [22]  (LowerBound.AuxiliaryForms.TurnedPathData)
              New.Data.firstLastPathDatum_spec  [23]  (LowerBound.AuxiliaryForms.DiagonalTurns)
            New.Data.mainPairTestCoefficient_spec  [103]  (LowerBound.HeckeValues.TestFormPairings)
              New.Data.sharpnessVacuumScale_spec  [65]  (JetEstimates.Sharpness.AdmissibleData)
                New.Data.sharpnessVacuumScale_spec_of_degreeConditions  [49]  (JetEstimates.Sharpness.AdmissibleData)
                  New.Data.SharpnessDegreeConditions.hasSharpnessCouplings  [36]  (JetEstimates.Sharpness.AdmissibleData)
                    _private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings  [34]  (JetEstimates.Sharpness.AdmissibleData)
              New.Data.monomialKernelTestForm_spec  [19]  (LowerBound.HeckeValues.TestFormPairings)
            New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant  [69]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct  [22]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
                New.Data.exists_inner_chain_eq  [19]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm  [18]  (LowerBound.ChainDeterminants.RallisHeckeOperator)
            New.Data.exists_isTriangle  [57]  (LowerBound.ChainDeterminants.ChainGramForms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [26]  (LowerBound.ChainDeterminants.ChainGramForms)
            New.Rows.exists_gluingLattices  [28]  (LowerBound.ComparisonOperators.GluingData)
              New.Rows.DividedSplitting.exists_isGlued  [27]  (LowerBound.ComparisonGeometry.GluedLattices)
            New.Data.norm_map_normalizedMainPairReciprocal_one_le  [23]  (LowerBound.HeckeValues.MainPairReciprocal)
              New.Data.norm_map_untwistedNormMultiplier_le  [22]  (LowerBound.HeckeValues.UntwistedPairNorm)
                New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq  [17]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
                  _private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term  [16]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
            _private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le  [20]  (LowerBound.TheoremC)
            New.Data.isBranchingPairing_lastPathBranching  [17]  (LowerBound.AuxiliaryForms.LastPathData)
            New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.PairLifts.CharacterLiftNorm)
          New.Data.exists_targetMinorCoordinates_projectedPoincare  [267]  (UpperBound.ProjectedPoincareLocalBounds)
            New.Data.targetIndexNorm_projectedPoincare_le  [166]  (UpperBound.ProjectedPoincareMinors)
              New.Data.zpow_smul_projectedPoincare_lift_mem_lattice  [164]  (UpperBound.ProjectedPoincareMinors)
                New.Data.localSourceModule_gauge  [161]  (UpperBound.Divisibility.LocalDivisibility)
                  New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark  [67]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                    New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark  [64]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                      New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow  [58]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                        New.Data.IsWeakChainDatum.datumTransferProduct_spec  [38]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                          New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [18]  (UpperBound.Divisibility.NeighborLiftValuation)
                  New.Data.gaugeLe_compositeLift_at_N  [60]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                    New.Data.gluedDoubleLiftChainFactor_spec  [38]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                      New.Data.doubleLiftChain_eq_smul_chain  [33]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                        AutomorphicForm.IsSplitLevel.compUpTo_gluedLift_eq_smul  [24]  (ThetaLift.UpperRow.LiftLawsModuloN)
                    New.Data.gaugeLe_compositeLift_at_N_mul  [16]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                  New.Data.le_divisibilityBound_sub_liftDiagramLoss  [16]  (UpperBound.Divisibility.GainComparison)
            New.Data.exists_sourceColengthNorms  [72]  (UpperBound.ProjectedPoincareLocalBounds)
              New.Data.exists_localSourceModule_colengthNorm  [70]  (UpperBound.ProjectedPoincareLocalBounds)
                New.Data.exists_exceptionalSourceCoordinates  [42]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
                  _private.New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates.0.New.Data.IsMarked.exists_truncatedColengthMatrix_pow  [36]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
                    New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [34]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
                New.Data.exists_sourceCoordinates_at_levelPrime  [17]  (UpperBound.Divisibility.SourceMinorCoordinates)
          New.Data.seesaw_identity  [147]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.lowerChainCutScale_spec  [45]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [25]  (UpperBound.Seesaw.UnfoldingStages)
            New.Data.gluedVacuumScale_seesawDatum_spec  [19]  (UpperBound.Seesaw.AdmissibleChainData)
          New.Data.instHasLevelAndSizeBoundsEFilling  [50]  (BesselPoincare.LevelAndVolume)
            New.Data.scaledSiegelConst_le  [23]  (BesselPoincare.LevelAndVolume)
          New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top  [34]  (UpperBound.TheoremASpanning)
            New.Data.normSqAt_projectedPoincare_le  [28]  (UpperBound.ProjectedPoincareNorm)
              New.Data.weylNormSq_compositeLift_le  [21]  (UpperBound.Size.CompositeLiftSize)
                New.Data.weylNormSq_restrictedChain_le  [20]  (UpperBound.Size.CompositeLiftSize)
          New.Data.sum_allowedLoss_mul_log_le  [24]  (UpperBound.Divisibility.PrimeLossTotals)
      New.eventually_exists_data_scales  [126]  (OneSidedBound)
        New.eventually_exists_data  [125]  (NumberTheory.DataExistence.Existence)
          CyclotomicTower.Parameters.IsLargeScale.exists_isAdmissibleData  [50]  (NumberTheory.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.DataExistence.Existence)
            CyclotomicTower.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 3331（自身を含む）のうち、宣言 10 以上の枝 10 本に属するもの 2569、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）761。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 2001 | LowerBound 1543、ThetaLift 232、NumberTheory 96、AutomorphicForm 52、YoungDiagram 45 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` | 267 | UpperBound 95、ThetaLift 78、NumberTheory 52、AutomorphicForm 37、Setting 2 |
| `New.Data.seesaw_identity` | 147 | UpperBound 95、ThetaLift 24、AutomorphicForm 20、NumberTheory 8 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 50 | BesselPoincare 45、Setting 5 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 34 | YoungDiagram 10、UpperBound 9、ThetaLift 7、AutomorphicForm 5、NumberTheory 3 |
| `New.Data.sum_allowedLoss_mul_log_le` | 24 | UpperBound 17、NumberTheory 5、YoungDiagram 2 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` | 14 | ThetaLift 14 |
| `New.Data.le_finrank_ramifiedSourceForm` | 11 | AutomorphicForm 11 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | 11 | BesselPoincare 7、MainInequality 3、AutomorphicForm 1 |
| `New.Data.trace_heckeOnGood_eq` | 10 | AutomorphicForm 9、Setting 1 |
| （共有） | 634 | NumberTheory 141、YoungDiagram 120、AutomorphicForm 102、Setting 102、ThetaLift 84、UpperBound 46 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Data` | inductive | 2707 | New.Setting.Data |
| `New.Data.towerExp` | def | 1980 | New.Setting.Data |
| `New.Data.E` | def | 1866 | New.Setting.Data |
| `New.Data.instNumberFieldE` | thm | 1427 | New.Setting.Data |
| `New.Data.instIsCMFieldE` | thm | 1008 | New.Setting.Data |
| `New.Data.m` | def | 909 | New.Setting.Data |
| `New.Data.Φ` | def | 847 | New.Setting.Data |
| `New.Data.t` | def | 817 | New.Setting.Data |
| `New.Data.RowIndex` | def | 746 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instFintypeRowIndex` | def | 720 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instDecidableEqRowIndex` | def | 669 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.n` | def | 572 | New.Setting.Data |
| `New.Data.TameChar` | inductive | 441 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.InitIndex` | def | 430 | New.Setting.Sizes.LiftIndices |
| `New.Data.MFoldTwist` | inductive | 402 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.LiftIndex` | def | 359 | New.Setting.Sizes.LiftIndices |
| `New.Data.r` | def | 357 | New.Setting.Data |
| `New.Data.X` | def | 355 | New.Setting.Sizes.LiftIndices |
| `New.Data.k` | def | 327 | New.Setting.Data |
| `New.Data.instFintypeGridIndex` | def | 317 | New.YoungDiagram.Grids.GridNodes |
| `New.Data.N` | def | 313 | New.Setting.Data |
| `New.Data.Twist.toTameChar` | def | 310 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.Y` | def | 305 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.GridIndex` | def | 287 | New.YoungDiagram.Grids.GridNodes |
| `New.Data.logB` | def | 282 | New.Setting.Data |
| `New.Data.ϱ` | def | 272 | New.Setting.Sizes.LiftIndices |
| `New.Data.paramW` | def | 267 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instDecidableEqGridIndex` | def | 264 | New.YoungDiagram.Grids.GridNodes |
| `New.Data.columnCount` | def | 264 | New.YoungDiagram.Weights.WeightColumns |
| `New.Data.logX` | def | 256 | New.Setting.Data |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` | 172 | 81 | New.LowerBound.TheoremC |
| `New.star_inequality` | 136 | 89 | New.MainInequality.MainInequality |
| `New.Data.leftSideSeriesScale_spec` | 107 | 80 | New.LowerBound.CarrierForms.FirstFactorBounds |
| `New.Data.mainPairTestCoefficient_spec` | 100 | 114 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 97 | 92 | New.LowerBound.RegularFamily.TwistAtOnePrime |
| `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` | 95 | 86 | New.LowerBound.ComparisonOperators.ProductsSpan |
| `New.Data.norm_lastPathPeriod_le` | 94 | 42 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 94 | 172 | New.LowerBound.RegularFamily.DenominatorForLifts |
| `New.Data.seesaw_identity` | 94 | 71 | New.UpperBound.Seesaw.SeesawIdentity |
| `New.Data.gridRestrictionPoint_spec` | 90 | 48 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` | 89 | 54 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 88 | 33 | New.LowerBound.ComparisonOperators.GluingMapBounds |
| `New.Data.lastPathPeriodDenominator_spec` | 83 | 49 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Data.localSourceModule_gauge` | 78 | 25 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.norm_map_untwistedNormMultiplier_le` | 78 | 44 | New.LowerBound.HeckeValues.UntwistedPairNorm |
| `New.Data.localSourceModule_colengthDvd_at_levelPrime` | 77 | 25 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.stdClassSum_thirdExchangeKernel_productDatum` | 77 | 108 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.lowerChain_integral_and_weylNormSq_le` | 76 | 41 | New.LowerBound.AuxiliaryForms.SpanningForms |
| `New.Data.exists_transfersPeriods_diagonal` | 74 | 18 | New.LowerBound.AuxiliaryForms.DiagonalTurnKernels |
| `New.Data.isComparisonOperator_comparisonOp` | 73 | 47 | New.LowerBound.ComparisonOperators.OperatorHeight |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：3144（Lib の閉包 25014 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `AutomorphicTheory.Weil` | 391 |
| `AutomorphicTheory.ThetaLift` | 375 |
| `AutomorphicTheory.AutomorphicForm` | 366 |
| `NumberTheory.NumberFields` | 334 |
| `Representations.UnitaryGroups` | 296 |
| `Foundations.LinearAlgebra` | 197 |
| `KeyTheorems.GoodTwists` | 185 |
| `KeyTheorems.PoincareMap` | 152 |
| `NumberTheory.CyclotomicTower` | 117 |
| `AutomorphicTheory.ThetaFunction` | 109 |
| `Representations.SchurModule` | 107 |
| `Representations.DiscreteSeries` | 101 |
| `NumberTheory.ClassField` | 91 |
| `NumberTheory.ProductFormula` | 56 |
| `KeyTheorems.HeckeColength` | 51 |
| `KeyTheorems.Exchange` | 45 |
| `Foundations.Analysis` | 44 |
| `GaloisRepresentations.PadicHodge` | 39 |
| `GaloisRepresentations.Selmer` | 35 |
| `Representations.FiniteGL` | 31 |
| `Foundations.PowerSeries` | 16 |
| `GaloisRepresentations.Existence` | 4 |
| `Lib.Analytic` | 2 |


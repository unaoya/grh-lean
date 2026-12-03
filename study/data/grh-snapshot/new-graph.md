# New の依存グラフの構造：`study/data/grh-snapshot/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：28624。うち New（と Main・Statements）：2691
- New → New の辺：40299。New → Lib の辺：39342
- 輪（2 つ以上のノードの強連結成分）：45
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

順向きの辺 27440、逆向きの辺 1048（3.7%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| MainInequality | 11 | 68 |
| ThetaLift | 390 | 67 |
| BesselPoincare | 37 | 65 |
| LowerBound | 964 | 62 |
| AutomorphicForm | 235 | 54 |
| JetEstimates | 7 | 53 |
| UpperBound | 133 | 52 |
| OneSidedBound | 9 | 51 |
| YoungDiagram | 214 | 48 |
| NumberTheory | 478 | 47 |
| Setting | 209 | 43 |
| Criterion | 1 | 14 |
| Statements | 2 | 1 |
| LinearAlgebra | 1 | 0 |

| 使う側 \ 使われる側 | MainInequality | ThetaLift | BesselPoincare | LowerBound | AutomorphicForm | JetEstimates | UpperBound | OneSidedBound | YoungDiagram | NumberTheory | Setting | Criterion | Statements | LinearAlgebra |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **MainInequality** |  | 12 | 31 | 26 | 79 |  | 18 |  | 56 | 32 | 126 |  |  |  |
| **ThetaLift** |  |  |  |  | 345 |  |  |  | 663 | 856 | 1933 |  |  |  |
| **BesselPoincare** |  |  |  |  | 88 |  |  |  | 224 | 49 | 772 |  |  |  |
| **LowerBound** |  | 501 |  |  | 762 | 1 |  |  | 2434 | 2902 | 7124 |  |  |  |
| **AutomorphicForm** |  |  |  |  |  |  |  |  | 607 | 438 | 1847 |  |  |  |
| **JetEstimates** |  |  |  |  |  |  |  |  |  | 36 | 152 |  |  |  |
| **UpperBound** |  | 222 |  |  | 324 |  |  |  | 313 | 462 | 1119 |  |  |  |
| **OneSidedBound** | 1 |  |  |  |  |  |  |  |  | 5 | 39 | 1 | 2 |  |
| **YoungDiagram** |  |  |  |  |  |  |  |  |  |  | 1449 |  |  |  |
| **NumberTheory** |  |  |  |  |  |  |  |  |  |  | 2437 |  |  |  |
| **Setting** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Criterion** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **LinearAlgebra** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：0

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 6 | OneSidedBound |
| 5 | MainInequality |
| 4 | LowerBound、UpperBound |
| 3 | BesselPoincare、ThetaLift |
| 2 | AutomorphicForm、JetEstimates |
| 1 | NumberTheory、YoungDiagram |
| 0 | Criterion、LinearAlgebra、Setting、Statements |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 67 |
| 1 | 53 |
| 2 | 28 |
| 3 | 16 |
| 4 | 26 |
| 5 | 26 |
| 6 | 11 |
| 7 | 3 |
| 8 | 7 |
| 9 | 4 |
| 10 | 3 |
| 12 | 2 |
| 13 | 1 |
| 14 | 4 |
| 15 | 1 |
| 17 | 2 |
| 18 | 4 |
| 19 | 2 |
| 20 | 5 |
| 21 | 6 |
| 22 | 13 |
| 23 | 5 |
| 24 | 4 |
| 25 | 13 |
| 26 | 10 |
| 27 | 7 |
| 28 | 5 |
| 29 | 5 |
| 30 | 6 |
| 31 | 12 |
| 32 | 5 |
| 33 | 8 |
| 34 | 4 |
| 35 | 2 |
| 36 | 2 |
| 37 | 2 |
| 38 | 4 |
| 39 | 5 |
| 40 | 33 |
| 41 | 31 |
| 42 | 57 |
| 43 | 63 |
| 44 | 71 |
| 45 | 76 |
| 46 | 84 |
| 47 | 95 |
| 48 | 90 |
| 49 | 91 |
| 50 | 94 |
| 51 | 105 |
| 52 | 99 |
| 53 | 78 |
| 54 | 68 |
| 55 | 54 |
| 56 | 37 |
| 57 | 51 |
| 58 | 49 |
| 59 | 57 |
| 60 | 38 |
| 61 | 34 |
| 62 | 36 |
| 63 | 44 |
| 64 | 39 |
| 65 | 44 |
| 66 | 45 |
| 67 | 37 |
| 68 | 31 |
| 69 | 26 |
| 70 | 21 |
| 71 | 10 |
| 72 | 5 |
| 73 | 12 |
| 74 | 11 |
| 75 | 15 |
| 76 | 12 |
| 77 | 26 |
| 78 | 43 |
| 79 | 40 |
| 80 | 32 |
| 81 | 24 |
| 82 | 23 |
| 83 | 32 |
| 84 | 30 |
| 85 | 25 |
| 86 | 25 |
| 87 | 25 |
| 88 | 18 |
| 89 | 13 |
| 90 | 13 |
| 91 | 14 |
| 92 | 11 |
| 93 | 6 |
| 94 | 3 |
| 95 | 3 |
| 96 | 1 |
| 98 | 1 |
| 100 | 5 |
| 101 | 5 |
| 102 | 4 |
| 103 | 4 |
| 104 | 3 |
| 105 | 7 |
| 106 | 7 |
| 107 | 4 |
| 108 | 3 |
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
| 119 | 1 |

高さの上位（New）：

- 119：`New.grh`（New.OneSidedBound）
- 118：`New.eventually_primeRemainder_le_rpow`（New.OneSidedBound）
- 117：`New.eventually_primeRemainder_natCast_le`（New.OneSidedBound）
- 116：`New.Data.primeRemainder_le`（New.OneSidedBound）
- 115：`New.star_inequality`（New.MainInequality.MainInequality）
- 114：`New.Data.mul_totalRemainder_le_of_short_target_family`（New.MainInequality.Application.VolumeProductFormula）
- 113：`New.Data.exists_spanningAuxiliaryForms_at_goodTwists`（New.LowerBound.TheoremC）
- 112：`New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer`（New.LowerBound.AuxiliaryFormSpanning）
- 111：`New.Data.dualPairing_eq_mul_lastPathPeriod`（New.LowerBound.AuxiliaryForms.LowerChainPairings）
- 110：`New.Data.exists_normalizedChainVolume_at_goodTwists`（New.LowerBound.TheoremC）
- 110：`New.Data.integral_lowerChainUpTo_eq_lastPathPeriod`（New.LowerBound.AuxiliaryForms.LowerChainPairings）
- 109：`New.Data.comparisonOp_pairing`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 109：`New.Data.transposedChainPeterssonMap_spec`（New.LowerBound.AuxiliaryForms.FirstPath）
- 109：`New.Data.comparisonOp_isOrthogonalToFalseLifts`（New.LowerBound.ComparisonOperators.OperatorHeight）
- 109：`New.exists_isRegularFamily`（New.LowerBound.RegularFamily）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [2691]  (OneSidedBound)
  New.eventually_primeRemainder_le_rpow  [2687]  (OneSidedBound)
    New.eventually_primeRemainder_natCast_le  [2683]  (OneSidedBound)
      New.Data.primeRemainder_le  [2513]  (OneSidedBound)
        New.star_inequality  [2450]  (MainInequality.MainInequality)
          New.Data.mul_totalRemainder_le_of_short_target_family  [1390]  (MainInequality.Application.VolumeProductFormula)
            New.Data.exists_normalizedChainVolume_at_goodTwists  [528]  (LowerBound.TheoremC)
              New.Rows.periodLift_injective  [80]  (LowerBound.ComparisonOperators.GluingMaps)
                New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing  [77]  (LowerBound.ComparisonOperators.ProductsSpan)
                  New.Data.carrierCoefficientIntegral_spec  [20]  (LowerBound.ComparisonOperators.ProductsSpan)
              New.Data.mainPairTestCoefficient_spec  [78]  (LowerBound.HeckeValues.TestFormPairings)
                New.Data.sharpnessVacuumScale_spec  [47]  (JetEstimates.Sharpness.AdmissibleData)
                  New.Data.sharpnessVacuumScale_spec_of_degreeConditions  [36]  (JetEstimates.Sharpness.AdmissibleData)
                    New.Data.hasSharpnessCouplings_of_degreeConditions  [35]  (JetEstimates.Sharpness.AdmissibleData)
                      _private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings  [34]  (JetEstimates.Sharpness.AdmissibleData)
                New.Data.monomialKernelTestForm_spec  [15]  (LowerBound.HeckeValues.TestFormPairings)
              New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero  [38]  (LowerBound.ChainDeterminants.RallisProductDeterminant)
              New.Rows.isIntegralAndSmall_firstFactor  [27]  (LowerBound.ComparisonOperators.FirstFactorPairings)
                New.Data.leftSideSeriesScale_spec  [26]  (LowerBound.CarrierForms.FirstFactorBounds)
              New.Data.norm_map_chainVolumeReciprocalAtVacuumPoint_one_le  [27]  (LowerBound.ChainVolumeBounds)
                New.Data.norm_map_normalizedMainPairReciprocal_one_le  [24]  (LowerBound.HeckeValues.MainPairReciprocal)
                  New.Data.norm_map_untwistedNormMultiplier_le  [23]  (LowerBound.HeckeValues.UntwistedPairNorm)
                    New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq  [17]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
                      _private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term  [16]  (ThetaLift.PairLifts.PairLiftConjugateNorm)
            New.Data.exists_spanningAuxiliaryForms_at_goodTwists  [290]  (LowerBound.TheoremC)
              New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer  [84]  (LowerBound.AuxiliaryFormSpanning)
                New.Data.dualPairing_eq_mul_lastPathPeriod  [17]  (LowerBound.AuxiliaryForms.LowerChainPairings)
                  New.Data.integral_lowerChainUpTo_eq_lastPathPeriod  [15]  (LowerBound.AuxiliaryForms.LowerChainPairings)
              New.Data.exists_transfersPeriods_of_turn  [49]  (LowerBound.AuxiliaryForms.DiagonalTurns)
                New.Data.exists_transfersPeriods_diagonal  [34]  (LowerBound.AuxiliaryForms.DiagonalTurnKernels)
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
            New.Data.exists_isTriangle  [41]  (LowerBound.ChainDeterminants.ChainGramForms)
              New.Data.exists_triangleTransposedLift_adjoint_comm  [19]  (LowerBound.ChainDeterminants.ChainGramForms)
            New.Data.chainReciprocalLogBound_add_sum_le  [21]  (LowerBound.ChainVolumeBounds)
            New.LValueData.inner_pairLift_self_eq_L  [16]  (ThetaLift.PairLifts.CharacterLiftNorm)
          New.Data.exists_targetMinorCoordinates_projectedPoincare  [222]  (UpperBound.ProjectedPoincareLocalBounds)
            New.Data.localSourceModule_gauge  [140]  (UpperBound.Divisibility.LocalDivisibility)
              New.Data.gaugeLe_terminalChain_at_N  [57]  (UpperBound.Divisibility.LevelPrime.ValuationAtLevel)
                New.Data.gluedDoubleLiftChainFactor_spec  [38]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                  New.Data.doubleLiftChain_eq_smul_chain  [33]  (ThetaLift.UpperRow.LiftsAtLevelPrime)
                    AutomorphicForm.IsSplitLevel.compUpTo_gluedLift_eq_smul  [24]  (ThetaLift.UpperRow.LiftLawsModuloN)
              New.Data.IsWeakChainDatum.gaugeLe_chain_on_fullMarkModule  [57]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                New.Data.IsWeakChainDatum.gaugeLe_chain_of_isFullMark  [55]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation)
                  New.Data.IsWeakChainDatum.gaugeLe_chain_scaledHeckeOperator_pow  [49]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                    New.Data.IsWeakChainDatum.datumTransferProduct_spec  [33]  (UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes)
                      New.Data.IsMarked.ω_ofSplitPlaces_mem_raises  [17]  (UpperBound.Divisibility.NeighborLiftValuation)
              New.Data.le_divisibilityBound_sub_liftDiagramLoss  [15]  (UpperBound.Divisibility.GainComparison)
            New.Data.exists_exceptionalSourceCoordinates  [38]  (UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates)
              New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator  [32]  (UpperBound.Divisibility.ExceptionalPrimes.MarkOperator)
          New.Data.seesaw_identity  [91]  (UpperBound.Seesaw.SeesawIdentity)
            New.Data.lowerChainCutScale_spec  [31]  (UpperBound.Seesaw.SeesawIdentity)
              New.Data.hasLatticeBounds_of_unfoldStage_ne_zero  [23]  (UpperBound.Seesaw.UnfoldingStages)
          New.Data.instHasLevelAndSizeBoundsEFilling  [16]  (BesselPoincare.LevelAndVolume)
          New.Data.sum_allowedLoss_mul_log_le  [15]  (UpperBound.Divisibility.PrimeLossTotals)
      New.eventually_exists_data_scales  [126]  (OneSidedBound)
        New.eventually_exists_data  [125]  (NumberTheory.DataExistence.Existence)
          CyclotomicTower.Parameters.IsLargeScale.exists_isAdmissibleData  [50]  (NumberTheory.DataExistence.Existence)
          New.eventually_exists_data_of_isAdmissibleData  [37]  (NumberTheory.DataExistence.Existence)
            CyclotomicTower.Parameters.IsAdmissibleData.toData  [28]  (NumberTheory.DataExistence.Existence)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `New.star_inequality` の枝の中身

`New.star_inequality` が支配する New の宣言 2450（自身を含む）のうち、宣言 10 以上の枝 8 本に属するもの 1767、それ以外（小さい枝と、`New.star_inequality` が直接支配する共有の宣言）682。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `New.Data.mul_totalRemainder_le_of_short_target_family` | 1390 | LowerBound 959、ThetaLift 219、NumberTheory 105、AutomorphicForm 50、YoungDiagram 44 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` | 222 | ThetaLift 71、UpperBound 57、NumberTheory 53、AutomorphicForm 36、Setting 2 |
| `New.Data.seesaw_identity` | 91 | UpperBound 41、ThetaLift 23、AutomorphicForm 19、NumberTheory 8 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` | 16 | BesselPoincare 11、Setting 5 |
| `New.Data.sum_allowedLoss_mul_log_le` | 15 | UpperBound 8、NumberTheory 5、YoungDiagram 2 |
| `New.Data.le_finrank_ramifiedSourceForm` | 13 | AutomorphicForm 13 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 10 | YoungDiagram 5、NumberTheory 3、UpperBound 1、ThetaLift 1 |
| `New.Data.trace_heckeOnGood_eq` | 10 | AutomorphicForm 9、Setting 1 |
| （共有） | 570 | NumberTheory 136、YoungDiagram 120、Setting 102、AutomorphicForm 92、ThetaLift 66、UpperBound 27 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `New.Data` | inductive | 2185 | New.Setting.Data |
| `New.Data.towerExp` | def | 1603 | New.Setting.Data |
| `New.Data.E` | def | 1504 | New.Setting.Data |
| `New.Data.instNumberFieldE` | thm | 1108 | New.Setting.Data |
| `New.Data.m` | def | 778 | New.Setting.Data |
| `New.Data.instIsCMFieldE` | thm | 756 | New.Setting.Data |
| `New.Data.Φ` | def | 682 | New.Setting.Data |
| `New.Data.t` | def | 680 | New.Setting.Data |
| `New.Data.RowIndex` | def | 591 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instFintypeRowIndex` | def | 561 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.instDecidableEqRowIndex` | def | 518 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.n` | def | 458 | New.Setting.Data |
| `New.Data.TameChar` | inductive | 340 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.r` | def | 336 | New.Setting.Data |
| `New.Data.LiftIndex` | def | 329 | New.Setting.Sizes.LiftIndices |
| `New.Data.InitIndex` | def | 318 | New.Setting.Sizes.LiftIndices |
| `New.Data.Twist.toTameChar` | def | 298 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.k` | def | 284 | New.Setting.Data |
| `New.Data.MFoldTwist` | inductive | 265 | New.NumberTheory.Twists.TameCharacters |
| `New.Data.GridIndex` | def | 254 | New.YoungDiagram.Grids.GridNodes |
| `New.Data.X` | def | 246 | New.Setting.Sizes.LiftIndices |
| `New.Data.logB` | def | 244 | New.Setting.Data |
| `New.Data.instFintypeGridIndex` | def | 241 | New.YoungDiagram.Grids.GridNodes |
| `New.Data.N` | def | 232 | New.Setting.Data |
| `New.Data.logX` | def | 230 | New.Setting.Data |
| `New.Data.liftWeight` | def | 216 | New.Setting.Data |
| `New.Data.paramW` | def | 207 | New.YoungDiagram.Indices.RowIndices |
| `New.Data.CriticalPair` | inductive | 205 | New.NumberTheory.Twists.CriticalPairs |
| `New.Data.columnCount` | def | 202 | New.YoungDiagram.Weights.WeightColumns |
| `New.Data.logX₁` | def | 201 | New.Setting.Data |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 176 | 130 | New.LowerBound.AuxiliaryFormSpanning |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 156 | 135 | New.UpperBound.TheoremASpanning |
| `New.star_inequality` | 139 | 100 | New.MainInequality.MainInequality |
| `New.Data.exists_normalizedChainVolume_at_goodTwists` | 111 | 69 | New.LowerBound.TheoremC |
| `New.Data.seesaw_identity` | 110 | 168 | New.UpperBound.Seesaw.SeesawIdentity |
| `New.Data.leftSideSeriesScale_spec` | 107 | 80 | New.LowerBound.CarrierForms.FirstFactorBounds |
| `New.Data.mainPairTestCoefficient_spec` | 98 | 120 | New.LowerBound.HeckeValues.TestFormPairings |
| `New.Data.norm_lastPathPeriod_le` | 97 | 67 | New.LowerBound.AuxiliaryForms.LastPathBounds |
| `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 97 | 92 | New.LowerBound.RegularFamily.TwistAtOnePrime |
| `New.Data.localSourceModule_gauge` | 96 | 48 | New.UpperBound.Divisibility.LocalDivisibility |
| `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing` | 95 | 86 | New.LowerBound.ComparisonOperators.ProductsSpan |
| `New.Data.gridRestrictionPoint_spec` | 94 | 50 | New.LowerBound.AuxiliaryForms.DeepLevelVanishing |
| `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 94 | 172 | New.LowerBound.RegularFamily.DenominatorForLifts |
| `New.Data.norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | 92 | 62 | New.LowerBound.ChainVolumeBounds |
| `New.Data.exists_sourceCoordinates_at_levelPrime` | 92 | 44 | New.UpperBound.Divisibility.SourceMinorCoordinates |
| `New.Data.exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod` | 89 | 54 | New.LowerBound.CarrierForms.ClassSumExchanges |
| `New.Data.compositeLiftLogError_le_errorUnit` | 88 | 29 | New.UpperBound.Size.CompositeLiftSize |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` | 87 | 77 | New.UpperBound.ProjectedPoincareLocalBounds |
| `New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` | 86 | 35 | New.LowerBound.ComparisonOperators.GluingMapBounds |
| `New.Data.lastPathPeriodDenominator_spec` | 83 | 79 | New.LowerBound.AuxiliaryForms.LastPathBounds |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：2998（Lib の閉包 25933 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `AutomorphicTheory.ThetaLift` | 566 |
| `AutomorphicTheory.AutomorphicForm` | 361 |
| `NumberTheory.NumberFields` | 306 |
| `AutomorphicTheory.Weil` | 226 |
| `Representations.UnitaryGroups` | 212 |
| `KeyTheorems.GoodTwists` | 185 |
| `Foundations.LinearAlgebra` | 182 |
| `KeyTheorems.PoincareMap` | 176 |
| `NumberTheory.CyclotomicTower` | 115 |
| `AutomorphicTheory.ThetaFunction` | 114 |
| `Representations.SchurModule` | 104 |
| `NumberTheory.ClassField` | 89 |
| `Representations.DiscreteSeries` | 88 |
| `KeyTheorems.HeckeColength` | 51 |
| `GaloisRepresentations.PadicHodge` | 40 |
| `KeyTheorems.Exchange` | 38 |
| `GaloisRepresentations.Selmer` | 34 |
| `NumberTheory.ProductFormula` | 32 |
| `Representations.FiniteGL` | 30 |
| `Foundations.Analysis` | 30 |
| `Foundations.PowerSeries` | 13 |
| `GaloisRepresentations.Existence` | 4 |
| `Lib.Analytic` | 2 |


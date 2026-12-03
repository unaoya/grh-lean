## grh-snapshot：上界での大きさの側（①）と整除性の側（③）

大きさの側：`weylNormSq_compositeLift_le`（UpperBound.Size.CompositeLiftSize:152）。整除性の側：`localSourceModule_gauge`（UpperBound.Divisibility.LocalDivisibility:104）。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。

|  | 宣言の数 |
|---|---:|
| 大きさの側 | 442 |
| 整除性の側 | 669 |
| 共有する道具 | 368 |
| 大きさの側だけ | 74 |
| 整除性の側だけ | 301 |

### 共有する道具

モジュール：`Setting.Data`（75）、`Setting.Sizes.Magnitudes`（75）、`ThetaLift.UpperRow.ColumnLiftData`（36）、`NumberTheory.Levels.LevelM.ChosenPlaces`（34）、`YoungDiagram.Weights.WeightParameters`（24）、`ThetaLift.UpperRow.ChainDatumExpansion`（20）、`YoungDiagram.Weights.WeightColumns`（18）、`YoungDiagram.General.TowerWeights`（11）、`NumberTheory.Twists.TameCharacters`（10）、`NumberTheory.Levels.LevelN.Size`（9）、`YoungDiagram.Indices.RowIndices`（7）、`NumberTheory.Twists.LiftCharacters`（5）

定義：`ChainTensor`、`ChainTensor.IsInvariant`、`ChosenPlace`、`CyclotomicTower.Parameters.IsSparse`、`CyclotomicTower.Parameters.logLevelMin`、`Data`、`E`、`FormX`、`GluingClasses`、`HasLogBound`、`HasLogLower`、`HasLogUpper`、`InitIndex`、`IsBranchingMap`、`IsChainDatum`、`IsChosen`、`IsWeakChainDatum`、`LevelFormX`、`M`、`N`、`RowBasisIndex`、`RowIndex`、`SourceForm`、`TameChar`、`TameChar.Q`、`TameChar.normQ`、`TameChar.pow`、`TameChar.tamePart`、`TameChar.toAutChar`、`Translations`、`X`、`Y`、`a`、`aPlaces`、`admissibleTranslations`、`b`、`bPlaces`、`basisNumber`、`borderU`、`branchExponent`、`branching`、`branchingColumnsAt`、`branchingLogNormSqBound`、`branchingWeightSumDiff`、`chainCombination`、`chainOfTensor`、`chiM`、`chiMLocal`、`chiMLocalRoot`、`chiZero`、`chosenLevel`、`chosenLevelPrimeIndex`、`chosenPlace`、`chosenResidueComplexRoot`、`chosenResidueDiscreteLog`、`chosenResidueGenerator`、`chosenResidueUnitChar`、`columnCount`、`columnsY`、`compositeLift`、`cyclotomicConductor`、`doubledColumnParameterAt`、`doubledRowParameterAt`、`expandedChainDatum`、`f`、`firstRowExcess`、`gain`、`gap`、`gluedDoubleLiftDatum`、`gluedTensor`、`gluedVacuum`、`gluingClassCoeffs`、`gluingTuple`、`halfGap`、`highestWeightEntry`、`homX`、`k`、`keptColumns`、`lastEntry`、`lastIndexEquiv`、`levelPrime`、`levelPrimeResidueEquiv`、`levelX`、`liftChar`、`liftDiagram`、`liftDiagramAt`、`liftKernel`、`liftTamePart`、`liftWeight`、`liftWeightAt`、`localPrimeSum`、`localPrimeSumTotal`、`logB`、`logLevelTarget`、`logX`、`logX₁`、`m`、`n`、`natB`、`natX`、`natX₁`、`offWeight`、`paramX`、`piM`、`piMBar`、`piN`、`placeOfInt`、`q₁`、`r`、`rankPowerIndex`、`reducedHalfGap`、`restrictToY`、`restrictToYOfEq`、`restrictedChain`、`rootDisc`、`rowBasisNumber`、`rowBasisShape`、`shape`、`shiftedWeight`、`shiftedWeightAt`、`smallNonsplitPrimes`、`sortedParamY`、`supportedTranslations`、`t`、`tallColumnBoxBound`、`targetParameter`、`targetParameterAt`、`towerExp`、`translateDatum`、`ungluedVacuum`、`untwistedLiftChar`、`vacuumTranslateTensorSum`、`weight`、`weightX`、`weightY`、`x`、`x₁`、`Φ`、`ϱ`

定理（8 行以上）：`CyclotomicTower.Parameters.logLevelMin_mem_Icc`、`HasLogBound.of_mem_Icc`、`IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`、`IsChainDatum.gluedTensor_eq_sum_translates`、`TameChar.M_mul_normQ_notMem_of_N_mem`、`_private.New.Setting.Sizes.Magnitudes.0.New.Data.m_le_r`、`_private.New.Setting.Sizes.Magnitudes.0.New.Data.mul_m_le_r_of_le_exp`、`add_mem_admissibleTranslations_mul_N`、`branchExponent_eq_sum_columns`、`card_gluingClasses_le`、`card_rowBasisIndex`、`card_rowIndex`、`cast_columnCount_n_succ`、`cast_weight`、`chainCombination_eq_sum`、`chiMLocal_apply_eq_one_of_pow_q₁_eq_one`、`chosenLevelPrimeIndex_spec`、`classAut_eq_bot_of_le_chosenLevel`、`classAut_eq_bot_of_le_levelOf_chosenPlace`、`classAut_eq_bot_of_sq_lt_levelPrime`、`doubledColumnParameterAt_block`、`exists_char_hasWeight`、`exists_chosenResidueNaturalGenerator`、`gain_eq_zero`、`gluedDoubleLiftDatum_translateDatum`、`gluedVacuum_eq_sum_translates`、`gluingClassCoeffs_spec`、`gluingTuple_mem_supportedTranslations`、`hasLogBound_add`、`hasLogBound_mul`、`hasLogBound_natCast`、`hasWeight_liftChar`、`heisenbergFinPart_translateDatum_of_disjoint`、`instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB`、`instHasLogBoundHPowRealNatHMulCast`、`instHasLogBoundHPowRealNatOfNatTowerExp`、`instHasLogBoundSqrtHDivRealOfNat`、`isBranchingMap_branching`、`isJointlyInvariant_of_vacuumTranslateTensorSum`、`isLiftWeight_columnCount`、`k_add_t_add_one_le_halfGap`、`keptColumns_le_columnCount`、`keptColumns_n_sub_one`、`lastEntry_eq`、`le_constantBound`、`liftDiagram_eq_sum_columnCount`、`liftDiagram_succ`、`liftDiagram_zero`、`logLevelTarget_mem_Icc`、`log_mul_div_two_pi_mem_Icc`、`m_eq_two_mul_varrho_add_two`、`not_isChosen_of_N_mem`、`paramX_block`、`piM_mul_star_eq_levelPrime_mul_coprime`、`posPart_div_sub_weight_eq_zero`、`prod_phi_zeta_pow_pow_liftWeight_zero_eq_one`、`q₁_dvd_weight`、`rootDiscr_mem_Icc`、`scale_inequalities`、`sortedParamY_sub_paramX`、`sum_columnCount_Ioo_succ`、`sum_log_div_card_mem_Icc`、`tallColumnBoxBound_spec`、`targetParameterAt_eq`、`targetParameter_eq`、`two_mul_targetParameter_of_lt`、`two_mul_weightX`、`untwistedLiftChar_hasWeight`、`weightX_eq`、`weightX_succ`、`weightY_eq_weightX_add`

### 片方だけ

大きさの側だけのモジュール：`YoungDiagram.Sizes.RowSize`（13）、`UpperBound.Size.CompositeLiftSize`（8）、`Setting.Sizes.Magnitudes`（7）、`NumberTheory.PrimeSums.PrimeSumRemainder`（6）、`Setting.Sizes.Field`（5）、`UpperBound.Size.ChainSize`（5）、`YoungDiagram.Weights.WeightParameters`（4）、`NumberTheory.Twists.TameCharacters`（4）

整除性の側だけのモジュール：`NumberTheory.Marked.MarkedPlaces`（43）、`ThetaLift.UpperRow.LiftLawsModuloN`（25）、`NumberTheory.PrimeSums.PrimeLossBounds`（25）、`ThetaLift.UpperRow.HeckeTransfer`（23）、`AutomorphicForm.SourceForms.RamificationProjection`（20）、`UpperBound.Divisibility.NeighborLiftValuation`（18）、`ThetaLift.UpperRow.LiftsAtLevelPrime`（15）、`UpperBound.Divisibility.DiagramComparison`（15）、`UpperBound.Divisibility.PrimeLossTotals`（11）、`UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes`（10）、`NumberTheory.Levels.LevelN.LevelPrimePlaces`（8）、`ThetaLift.UpperRow.ChainValuation`（7）

### 合流点と、根がどちらの側を使うか

合流点（両方の側に依存する New の宣言のうち極小のもの）：`star_inequality`（MainInequality.MainInequality:108）

| 根 | 宣言 | 大きさの側を使う | 整除性の側を使う |
|---|---:|---:|---:|
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | — |
| A(b) | `targetIndexNorm_projectedPoincare_le` | — | ○ |
| B | `MatrixAlgebra.exists_few_translates_finrank_map_ge` | — | — |

```mermaid
flowchart TD
  s0["A(a) 短い形式が張る<br/>span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  s1["A(b) 整数性と指数<br/>targetIndexNorm_projectedPoincare_le"]
  s2["正規化の因子 c_B の大きさ<br/>sum_gain_mul_log_sub_sum_gainExponent_mul_log_le"]
  s3["シーソー：下の鎖 = 合成持ち上げ<br/>exists_lowerChain_poincare_eq"]
  s4["合成持ち上げの大きさ<br/>weylNormSq_compositeLift_le"]
  s5["合成持ち上げの整除性<br/>localSourceModule_gauge"]
  s6["鎖を核の積の和に展開<br/>ThetaLift.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct"]
  s7["鎖のデータを平行移動の和に<br/>IsChainDatum.gluedTensor_eq_sum_translates"]
  s8["持ち上げ一本の大きさ<br/>translateDatum_mem_conjGrowth"]
  s9["衝突の勘定<br/>IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
  s10["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  s11["③′ 持ち上げ一本<br/>CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss"]
  s12["ヤング図形<br/>columnCount"]
  s0 --> s12
  s0 --> s3
  s0 --> s4
  s1 --> s12
  s1 --> s3
  s1 --> s5
  s2 --> s12
  s3 --> s12
  s4 --> s12
  s4 --> s6
  s4 --> s7
  s4 --> s8
  s5 --> s12
  s5 --> s6
  s5 --> s7
  s5 --> s9
  s7 --> s12
  s8 --> s10
  s8 --> s12
  s9 --> s11
  s9 --> s12
  s9 --> s6
```

図：主な宣言だけを残し、間を飛ばした依存（X → Y は、X からほかの節点を通らずに Y に届くこと）。


## grh-snapshot：上界での大きさの側（①）と整除性の側（③）

大きさの側：`weylNormSq_compositeLift_le`（UpperBound.Divisibility.CompositeLiftSize:104）。整除性の側：`localSourceModule_spec`（UpperBound.Divisibility.LocalDivisibility:425）。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。

|  | 宣言の数 |
|---|---:|
| 大きさの側 | 352 |
| 整除性の側 | 1346 |
| 共有する道具 | 280 |
| 大きさの側だけ | 72 |
| 整除性の側だけ | 1066 |

### 共有する道具

モジュール：`Foundation.Objects.Weights`（49）、`UpperBound.Objects.ColumnLiftData`（41）、`Foundation.Fields.ChosenPlaces`（33）、`Foundation.Fields.LevelAndTwists`（32）、`Foundation.Fields.PrimeDecomposition`（24）、`UpperBound.Divisibility.ChainDatumExpansion`（20）、`Foundation.Objects.LabelsAndIndexTypesCore`（13）、`Foundation.Objects.LiftChainsCore`（13）、`UpperBound.Objects.AdmissibleTranslateCombinations`（11）、`UpperBound.Objects.SplitLevelFacts`（7）、`Foundation.Fields.WeilData`（5）、`Foundation.Objects.Levels`（4）

定義：`BlockIndex`、`BlockIndex.equivSum`、`ChainTensor`、`ChainTensor.IsInvariant`、`ChosenPlace`、`FormX`、`GluingClasses`、`InitIndex`、`IsBranchingMap`、`IsChainDatum`、`IsChosen`、`IsJointlyInvariant`、`IsSplitLevel`、`IsWeakChainDatum`、`LevelFormX`、`RowIndex`、`Seesaw.IsAdmissibleCoeffs`、`Seesaw.IsAdmissibleCombination.bindCoeffs`、`Seesaw.doubleLiftGluing`、`Seesaw.integralAway`、`Seesaw.poleColumn`、`Seesaw.poleRow`、`Seesaw.translations`、`Seesaw.weightedTranslations`、`SourceForm`、`TameChar`、`TameChar.Q`、`TameChar.normQ`、`TameChar.pow`、`TameChar.tamePart`、`TameChar.toAutChar`、`Translations`、`Twist`、`Twist.toTameChar`、`X`、`Y`、`admissibleTranslations`、`borderU`、`branchExponent`、`branching`、`chain`、`chainChar`、`chainCombination`、`chainOfTensor`、`chiM`、`chiMLocal`、`chiMLocalRoot`、`chiZero`、`chosenEquiv`、`chosenLevel`、`chosenLevelPrimeIndex`、`chosenPlace`、`chosenResidueComplexRoot`、`chosenResidueDiscreteLog`、`chosenResidueGenerator`、`chosenResidueUnitChar`、`classPoints`、`columnCount`、`columnsY`、`compositeLift`、`expandedChainDatum`、`firstRowExcess`、`frobElem`、`gain`、`gluedDoubleLiftDatum`、`gluedTensor`、`gluedVacuum`、`gluingClassCoeffs`、`gluingTuple`、`homX`、`keptColumns`、`kernelProduct`、`lastEntry`、`lastIndexEquiv`、`levelX`、`liftChar`、`liftDiagram`、`liftKernel`、`liftTamePart`、`localPrimeSum`、`localPrimeSumTotal`、`logLevelTarget`、`paramX`、`piM`、`piNPlaces`、`plainTensor`、`primeOrbitGalois`、`primeOrbitPlace`、`residueFrobeniusExponent`、`residueOverN`、`restrictToY`、`restrictToYOfEq`、`restrictedChain`、`shape`、`smallNonsplitPrimes`、`sortedParamY`、`supportedTranslations`、`tallColumnBoxBound`、`targetParameter`、`tensorChainEvaluation`、`translateDatum`、`twiceBlockEntry`、`twoKernelAction`、`ungluedVacuum`、`untwistedLiftChar`、`weightX`、`weightY`、`ϱ`

定理（8 行以上）：`IsChainDatum.expandedChainDatum_spec`、`IsChainDatum.gluedTensor_eq_sum_translates`、`IsJointlyInvariant.sum_chain_eq_sum_kernelProduct`、`Seesaw.IsAdmissibleCombination.bindCoeffs_spec`、`Seesaw.IsAdmissibleCombination.singleCoeffs_spec`、`Seesaw.IsAdmissibleCombination.sumCoeffs_spec`、`TameChar.M_mul_normQ_notMem_of_N_mem`、`TensorChain.lift_kernelLift_map_omega`、`add_mem_admissibleTranslations_mul_N`、`apply_kernelProduct_le_prod_mul`、`branchExponent_eq_sum_columns`、`card_gluingClasses_le`、`card_piNPlaces`、`cast_columnCount_n_succ`、`chainCombination_eq_sum`、`chain_equivariant`、`chiMLocal_apply_eq_one_of_pow_q₁_eq_one`、`chosenLevelPrimeIndex_spec`、`classAut_eq_bot_of_le_chosenLevel`、`classAut_eq_bot_of_le_levelOf_chosenPlace`、`eq_of_smul_eq_or_smul_eq_star`、`exists_char_hasWeight`、`exists_chosenResidueNaturalGenerator`、`gain_eq_zero`、`gluedDoubleLiftDatum_translateDatum`、`gluedVacuum_eq_sum_translates`、`gluingClassCoeffs_spec`、`gluingTuple_mem_supportedTranslations`、`hasWeight_liftChar`、`heisenbergFinPart_translateDatum_of_disjoint`、`intValuation_natCast_eq_exp_neg_one`、`isBranchingMap_branching`、`isJointlyInvariant_of_plainTensor`、`isLiftWeight_columnCount`、`isSplitLevel_piNPlaces`、`keptColumns_le_columnCount`、`keptColumns_n_sub_one`、`kernelProduct_induction`、`lastEntry_eq`、`liftDiagram_eq_sum_columnCount`、`liftDiagram_succ`、`logLevelTarget_mem_Icc`、`map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow`、`map_galOfPlaceInt_zetaInt_inj`、`nonempty_infinitePlace_equiv_finPlace`、`not_isChosen_of_N_mem`、`paramX_block`、`piM_mul_star_eq_levelPrime_mul_coprime`、`posPart_div_sub_weight_eq_zero`、`primeOrbitGalois_spec`、`primeOrbitPlace_spec`、`prod_phi_zeta_pow_pow_liftWeight_zero_eq_one`、`q_eq_pow_orderOf_frobElem`、`residueFrobeniusExponent_spec`、`smul_eq_iff_exists_frobElem_pow`、`smul_eq_self_iff_eq_one`、`smul_ne_star`、`sortedParamY_sub_paramX`、`star_mem_iff_notMem`、`sum_classPoints_succ`、`sum_columnCount_Ioo_succ`、`tallColumnBoxBound_spec`、`targetParameter_eq`、`two_mul_targetParameter_of_lt`、`two_mul_weightX`、`untwistedLiftChar_hasWeight`、`weightX_eq`、`weightX_succ`、`weightY_eq_weightX_add`

### 片方だけ

大きさの側だけのモジュール：`UpperBound.Size.ArchimedeanBounds`（13）、`Foundation.Fields.PrimeDecomposition`（10）、`Foundation.Objects.Weights`（9）、`Foundation.Fields.ChosenPlaces`（5）、`UpperBound.Size.ClassCount`（5）、`Reduction.Zeros.PrimeError`（4）、`Foundation.Fields.FieldSizes`（4）、`UpperBound.Size.PrimeSums`（3）

整除性の側だけのモジュール：`UpperBound.ElementaryDivisors.RootLemma`（98）、`UpperBound.ElementaryDivisors.ElementaryDivisorTheorem`（77）、`UpperBound.ElementaryDivisors.InvariantAverage`（71）、`Foundation.Objects.LiftLawsModuloNCore`（66）、`UpperBound.Divisibility.HeckeEdges`（57）、`UpperBound.Divisibility.MarkedPrimeBounds`（56）、`UpperBound.ElementaryDivisors.TwistingData`（53）、`UpperBound.ElementaryDivisors.Depth`（49）、`UpperBound.ElementaryDivisors.FrobeniusFactors`（47）、`UpperBound.Divisibility.ValuationAtNonSplitPrimes`（46）、`UpperBound.ElementaryDivisors.DefectCount`（45）、`UpperBound.ElementaryDivisors.Edges`（43）

### 合流点と、根がどちらの側を使うか

合流点（両方の側に依存する New の宣言のうち極小のもの）：`star_inequality`（Reduction.MainInequality:87）

| 根 | 宣言 | 大きさの側を使う | 整除性の側を使う |
|---|---:|---:|---:|
| A(a) | `span_short_integralRamified_eq_top` | ○ | — |
| A(b) | `indexLe_normalizedPoincare` | — | ○ |
| B | `exists_le_finrank_iSup_map_goodPoincare` | — | — |

```mermaid
flowchart TD
  s0["A(a) 短い形式が張る<br/>span_short_integralRamified_eq_top"]
  s1["A(b) 整数性と指数<br/>indexLe_normalizedPoincare"]
  s2["正規化の因子 c_B の大きさ<br/>log_invGainFactor_le"]
  s3["シーソー：下の鎖 = 合成持ち上げ<br/>exists_lowerChain_poincare_eq"]
  s4["合成持ち上げの大きさ<br/>weylNormSq_compositeLift_le"]
  s5["合成持ち上げの整除性<br/>localSourceModule_spec"]
  s6["鎖を核の積の和に展開<br/>IsJointlyInvariant.sum_chain_eq_sum_kernelProduct"]
  s7["鎖のデータを平行移動の和に<br/>IsChainDatum.gluedTensor_eq_sum_translates"]
  s8["持ち上げ一本の大きさ<br/>sqrt_weylNormSq_jetMap_le"]
  s9["衝突の勘定<br/>IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
  s10["①<br/>sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  s11["③′ 持ち上げ一本<br/>mem_raises_predictedDivisibility"]
  s12["ヤング図形<br/>columnCount"]
  s0 --> s12
  s0 --> s2
  s0 --> s3
  s0 --> s4
  s1 --> s12
  s1 --> s3
  s1 --> s5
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


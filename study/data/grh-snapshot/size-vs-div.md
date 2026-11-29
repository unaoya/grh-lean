## grh-snapshot：上界での大きさの側（①）と整除性の側（③）

大きさの側：`weylNormSq_compositeLift_le`（UpperBound.Size.ArchimedeanSize:430）。整除性の側：`exists_colengthDvd_gaugeLe_compositeLift`（UpperBound.Divisibility.LocalDivisibility:403）。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。

|  | 宣言の数 |
|---|---:|
| 大きさの側 | 238 |
| 整除性の側 | 1152 |
| 共有する道具 | 187 |
| 大きさの側だけ | 51 |
| 整除性の側だけ | 965 |

### 共有する道具

モジュール：`UpperBound.Objects.Columns`（55）、`UpperBound.Objects.Weights`（49）、`UpperBound.Objects.LiftChains`（22）、`UpperBound.Divisibility.ChainDatumExpansion`（18）、`UpperBound.Objects.LabelsAndIndexTypes`（15）、`UpperBound.Seesaw.AdmissibleCombinations`（12）、`UpperBound.Size.Estimates`（4）、`UpperBound.Size.ShortColumns`（4）、`UpperBound.Objects.LiftLawsModuloN`（3）、`OneLift.ComparisonOperator.ExchangeData`（3）、`UpperBound.Divisibility.ChainValuation`（1）、`OneLift.ComparisonOperator.ThreeExchanges`（1）

定義：`BlockIndex`、`BlockIndex.equivSum`、`ChainTensor`、`ChainTensor.IsInvariant`、`FormX`、`GluingClasses`、`InitIndex`、`IsBranchingMap`、`IsChainDatum`、`IsJointlyInvariant`、`IsSplitLevel`、`IsWeakChainDatum`、`RowIndex`、`Seesaw.IsAdmissibleCoeffs`、`Seesaw.IsAdmissibleCombination`、`Seesaw.doubleLiftGluing`、`Seesaw.integralAway`、`Seesaw.poleColumn`、`Seesaw.poleRow`、`Seesaw.translations`、`Seesaw.weightedTranslations`、`SourceForm`、`Translations`、`X`、`Y`、`admissibleTranslations`、`borderU`、`branchExponent`、`branching`、`carrierChar`、`chain`、`chainCombination`、`chainOfTensor`、`chosenEquiv`、`chosenLevel`、`chosenPlace`、`classPoints`、`columnCount`、`columnsY`、`compositeLift`、`firstFactorCharExp`、`firstRowExcess`、`gain`、`gluedDoubleLiftDatum`、`gluedTensor`、`gluedVacuum`、`gluingTuple`、`homX`、`keptColumns`、`kernelProduct`、`lastEntry`、`lastIndexEquiv`、`levelX`、`liftDiagram`、`liftKernel`、`localPrimeSum`、`localPrimeSumTotal`、`mainPairPoint`、`paramX`、`piNPlaces`、`plainTensor`、`residueOverN`、`restrictToY`、`restrictToYOfEq`、`restrictedChain`、`shape`、`smallNonsplitPrimes`、`sortedParamY`、`supportedTranslations`、`tallColumnBoxBound`、`tensorChainEvaluation`、`translateDatum`、`twiceBlockEntry`、`twistedChiMPow`、`twoKernelAction`、`ungluedVacuum`、`weightX`、`weightY`、`ϱ`

定理（8 行以上）：`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`、`IsChainDatum.gluedTensor_eq_sum_translates`、`IsJointlyInvariant.sum_chain_eq_sum_kernelProduct`、`Seesaw.IsAdmissibleCombination.bind`、`Seesaw.IsAdmissibleCombination.of_sum`、`Seesaw.IsAdmissibleCombination.smul_single`、`TameChar.M_mul_normQ_notMem_of_N_mem`、`TensorChain.lift_kernelLift_map_omega`、`add_mem_admissibleTranslations_mul_N`、`apply_kernelProduct_le_prod_mul`、`branchExponent_eq_sum_columns`、`card_gluingClasses_le`、`card_piNPlaces`、`cast_columnCount_n_succ`、`chainCombination_eq_sum`、`chain_equivariant`、`classAut_eq_bot_of_le_chosenLevel`、`classAut_eq_bot_of_le_levelOf_chosenPlace`、`exists_isBranchingMap`、`gain_eq_zero`、`gluedDoubleLiftDatum_translateDatum`、`gluedVacuum_eq_sum_translates`、`gluingTuple_mem_supportedTranslations`、`heisenbergFinPart_translateDatum_of_disjoint`、`isAdmissibleCombination_sum_ungluedVacuum`、`isJointlyInvariant_of_plainTensor`、`isLiftWeight_columnCount`、`isSplitLevel_piNPlaces`、`keptColumns_le_columnCount`、`keptColumns_n_sub_one`、`kernelProduct_induction`、`lastEntry_eq`、`liftDiagram_eq_sum_columnCount`、`liftDiagram_succ`、`not_isChosen_of_N_mem`、`paramX_block`、`posPart_div_sub_weight_eq_zero`、`sortedParamY_sub_paramX`、`sum_classPoints_succ`、`sum_columnCount_Ioo_succ`、`tallColumnBoxBound_spec`、`two_mul_targetParameter_of_lt`、`two_mul_weightX`、`weightX_eq`、`weightX_succ`、`weightY_eq_weightX_add`

### 片方だけ

大きさの側だけのモジュール：`UpperBound.Size.ArchimedeanSize`（15）、`UpperBound.Size.Estimates`（9）、`UpperBound.Objects.Weights`（9）、`UpperBound.Size.ClassCount`（5）、`Reduction.PrimeSums`（4）、`Reduction.Zeros.PrimeError`（4）、`UpperBound.Objects.Columns`（2）、`UpperBound.Kernels.JetConjugatesAndBounds`（1）

整除性の側だけのモジュール：`UpperBound.ElementaryDivisors.RootLemma`（98）、`UpperBound.Objects.LiftLawsModuloN`（76）、`UpperBound.ElementaryDivisors.ElementaryDivisorTheorem`（75）、`UpperBound.ElementaryDivisors.InvariantAverage`（71）、`UpperBound.Divisibility.MarkedPrimes`（54）、`UpperBound.ElementaryDivisors.TwistingData`（51）、`UpperBound.Divisibility.HeckeEdges`（48）、`UpperBound.Divisibility.ValuationAtNonSplitPrimes`（43）、`UpperBound.ElementaryDivisors.FrobeniusFactors`（41）、`UpperBound.ElementaryDivisors.DefectCount`（37）、`UpperBound.ElementaryDivisors.Depth`（36）、`UpperBound.ElementaryDivisors.Edges`（35）

### 合流点と、根がどちらの側を使うか

合流点（両方の側に依存する New の宣言のうち極小のもの）：`star_inequality`（Reduction.MainInequality:86）

| 根 | 宣言 | 大きさの側を使う | 整除性の側を使う |
|---|---:|---:|---:|
| A(a) | `span_short_integralRamified_eq_top` | ○ | — |
| A(b) | `indexLe_normalizedPoincare` | — | ○ |
| B | `enough_forms` | — | — |

```mermaid
flowchart TD
  s0["A(a) 短い形式が張る<br/>span_short_integralRamified_eq_top"]
  s1["A(b) 整数性と指数<br/>indexLe_normalizedPoincare"]
  s2["正規化の因子 c_B の大きさ<br/>log_invGainFactor_le"]
  s3["シーソー：下の鎖 = 合成持ち上げ<br/>exists_lowerChain_poincare_eq"]
  s4["合成持ち上げの大きさ<br/>weylNormSq_compositeLift_le"]
  s5["合成持ち上げの整除性<br/>exists_colengthDvd_gaugeLe_compositeLift"]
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


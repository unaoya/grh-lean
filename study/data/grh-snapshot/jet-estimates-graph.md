## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.ThetaProducts.NormalForm:396）

閉包：New の宣言 192（定理 136、行数の合計 2036）、Lib の宣言 885、New のモジュール 14。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Field"]
    m0["CyclotomicDifferent（15）"]
    m1["PrimeDecomposition（7）"]
    m2["PrimePartners（1）"]
    m3["QuadraticPrimeValuations（17）"]
  end
  subgraph f1["Setting.Parameters"]
    m4["FieldTower（28）"]
    m5["FieldsAndPlaces（15）"]
  end
  subgraph f2["ThetaFunction.CMConstants"]
    m6["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.CurveTheta"]
    m7["Exponent（55）"]
    m8["FrobeniusCongruence（15）"]
  end
  subgraph f4["ThetaFunction.General"]
    m9["CouplingNormalForm（9）"]
    m10["DaggerForms（2）"]
    m11["LinearSubstitution（2）"]
  end
  subgraph f5["ThetaFunction.ThetaProducts"]
    m12[["⓪ NormalForm（14）"]]
    m13["Resolution（11）"]
  end
  m0 --> m5
  m1 --> m0
  m2 --> m5
  m5 --> m4
  m6 --> m4
  m7 --> m8
  m8 --> m3
  m12 --> m1
  m12 --> m2
  m12 --> m6
  m12 --> m7
  m12 --> m9
  m12 --> m11
  m12 --> m13
  m13 --> m10
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:200 | 34 | 87 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:815 | 47 | 86 |  |
| `norm_daggerForms_le_one` | ThetaFunction.ThetaProducts.NormalForm:191 | 8 | 29 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.General.CouplingNormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:361 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:68 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:255 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.ThetaProducts.NormalForm:334 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）

閉包：New の宣言 259（定理 188、行数の合計 2919）、Lib の宣言 3219、New のモジュール 22。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Size"]
    m0[["① GaloisJetBounds（14）"]]
  end
  subgraph f1["NumberTheory.Field"]
    m1["CyclotomicDifferent（42）"]
    m2["CyclotomicFrames（9）"]
    m3["FiniteImageTrace（5）"]
    m4["InfinitePlacePermutation（3）"]
    m5["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m6["AdelicRepresentatives（7）"]
  end
  subgraph f3["Setting"]
    m7["Data（1）"]
  end
  subgraph f4["Setting.Parameters"]
    m8["FieldTower（31）"]
    m9["FieldsAndPlaces（17）"]
  end
  subgraph f5["ThetaFunction"]
    m14["GaloisConjugation（3）"]
  end
  subgraph f6["ThetaFunction.CMConstants"]
    m10["CMCurve（3）"]
    m11["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.Galois"]
    m12["ConjugateTranslates（9）"]
    m13["JetConjugationData（18）"]
  end
  subgraph f8["ThetaFunction.General"]
    m15["LineRestriction（1）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m16["Periods（6）"]
    m17["VacuumRoot（3）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m18["JetLines（6）"]
    m19["ResolutionProducts（18）"]
    m20["VacuumCombinations（1）"]
    m21["VacuumData（35）"]
  end
  m0 --> m14
  m0 --> m20
  m1 --> m9
  m2 --> m3
  m3 --> m5
  m4 --> m9
  m5 --> m1
  m7 --> m11
  m9 --> m8
  m10 --> m8
  m11 --> m10
  m12 --> m4
  m12 --> m6
  m12 --> m21
  m13 --> m2
  m13 --> m4
  m13 --> m7
  m13 --> m16
  m13 --> m18
  m14 --> m12
  m14 --> m13
  m16 --> m10
  m16 --> m17
  m17 --> m5
  m18 --> m15
  m19 --> m3
  m19 --> m16
  m19 --> m18
  m20 --> m21
  m21 --> m2
  m21 --> m11
  m21 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 255 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:325）

閉包：New の宣言 489（定理 312、行数の合計 5255）、Lib の宣言 5479、New のモジュール 43。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["NumberTheory.Field"]
    m1["CyclotomicDifferent（44）"]
    m2["CyclotomicFrames（5）"]
    m3["FiniteImageTrace（5）"]
    m4["InfinitePlacePermutation（3）"]
    m5["PrimeDecomposition（17）"]
    m6["SplitPrimePlaces（2）"]
    m7["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m8["AdelicRepresentatives（7）"]
  end
  subgraph f3["NumberTheory.Levels.LevelM"]
    m9["ArchimedeanGeneratorNorm（1）"]
    m10["ChosenPlaceFamily（2）"]
    m11["ChosenPlaces（11）"]
    m12["ChosenResidueGroupOrders（3）"]
  end
  subgraph f4["NumberTheory.Twists"]
    m13["CriticalPairs（10）"]
    m14["TameCharacters（13）"]
    m15["TwistConductorPlaces（1）"]
  end
  subgraph f5["Setting"]
    m16["Data（26）"]
  end
  subgraph f6["Setting.Parameters"]
    m17["FieldTower（34）"]
    m18["FieldsAndPlaces（23）"]
  end
  subgraph f7["Setting.Sizes"]
    m19["Magnitudes（1）"]
  end
  subgraph f8["ThetaFunction"]
    m24["GaloisConjugation（1）"]
  end
  subgraph f9["ThetaFunction.CMConstants"]
    m20["CMCurve（3）"]
    m21["VacuumCMConstants（2）"]
  end
  subgraph f10["ThetaFunction.Galois"]
    m22["ConjugateTranslates（9）"]
    m23["JetConjugationData（6）"]
  end
  subgraph f11["ThetaFunction.General"]
    m25["LineRestriction（1）"]
  end
  subgraph f12["ThetaFunction.JetScale"]
    m26["Periods（6）"]
    m27["VacuumRoot（3）"]
  end
  subgraph f13["ThetaFunction.SpaceTheta"]
    m28["JetLines（6）"]
    m29["ResolutionProducts（18）"]
    m30["VacuumData（28）"]
  end
  subgraph f14["ThetaLift.DescentPair"]
    m31["Basic（26）"]
    m32["BlockMass（10）"]
    m33["FiniteDatum（4）"]
    m34["Harmonics（22）"]
    m35["LevelResidues（8）"]
    m36["NormalizedDescent（6）"]
    m37["ThetaLift（7）"]
    m38["VectorKernel（9）"]
  end
  subgraph f15["ThetaLift.PairLifts"]
    m39["CharacterLiftNorm（27）"]
    m40["CriticalCharacterPairLift（39）"]
    m41[["② PairLiftConjugateNorm（13）"]]
    m42["PairLiftGaloisEquivariance（1）"]
  end
  m0 --> m12
  m0 --> m15
  m1 --> m18
  m2 --> m3
  m3 --> m7
  m4 --> m18
  m5 --> m1
  m6 --> m5
  m7 --> m1
  m9 --> m16
  m10 --> m11
  m11 --> m6
  m11 --> m19
  m12 --> m10
  m13 --> m11
  m14 --> m16
  m15 --> m11
  m15 --> m14
  m16 --> m18
  m16 --> m21
  m18 --> m17
  m19 --> m16
  m20 --> m17
  m21 --> m20
  m22 --> m4
  m22 --> m8
  m22 --> m30
  m23 --> m4
  m23 --> m26
  m23 --> m28
  m24 --> m22
  m24 --> m23
  m26 --> m20
  m26 --> m27
  m27 --> m7
  m28 --> m25
  m29 --> m3
  m29 --> m26
  m29 --> m28
  m30 --> m2
  m30 --> m21
  m30 --> m29
  m31 --> m35
  m32 --> m33
  m33 --> m31
  m34 --> m31
  m36 --> m33
  m36 --> m34
  m37 --> m38
  m38 --> m36
  m39 --> m0
  m39 --> m13
  m39 --> m30
  m39 --> m32
  m39 --> m37
  m39 --> m40
  m40 --> m4
  m40 --> m26
  m40 --> m38
  m41 --> m9
  m41 --> m39
  m41 --> m42
  m42 --> m24
  m42 --> m40
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:279 | 45 | 488 |  |
| `instNumberFieldE` | Setting.Data:188 | 1 | 48 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 510（定理 347、行数の合計 5937）、Lib の宣言 3198、New のモジュール 41。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["CongruenceCover（25）"]
    m1["DeductionSum（6）"]
    m2["MinorDirectionJets（14）"]
    m3["MinorJetDivisibility（8）"]
    m4["NullFrames（4）"]
    m5["PredictedDivisibility（3）"]
    m6["SchurEntryBounds（4）"]
    m7[["③ VacuumJetBounds（2）"]]
  end
  subgraph f1["NumberTheory.Field"]
    m8["CyclotomicDifferent（27）"]
    m9["CyclotomicFrames（49）"]
    m10["FiniteImageTrace（5）"]
    m11["PrimeDecomposition（9）"]
    m12["PrimePartners（1）"]
    m13["QuadraticPrimeValuations（17）"]
    m14["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m15["AdelicRepresentatives（7）"]
    m16["FactorialValuation（1）"]
    m17["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting.Parameters"]
    m18["FieldTower（29）"]
    m19["FieldsAndPlaces（21）"]
  end
  subgraph f4["ThetaFunction"]
    m29["JetNormalForm（3）"]
  end
  subgraph f5["ThetaFunction.Bridge"]
    m20["StandardDataProducts（34）"]
  end
  subgraph f6["ThetaFunction.CMConstants"]
    m21["CMCurve（3）"]
    m22["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m23["Exponent（55）"]
    m24["FrobeniusCongruence（15）"]
  end
  subgraph f8["ThetaFunction.General"]
    m25["CouplingNormalForm（23）"]
    m26["DaggerForms（2）"]
    m27["LineRestriction（1）"]
    m28["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m30["Periods（12）"]
    m31["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m32["JetLines（6）"]
    m33["ResolutionProducts（18）"]
    m34["VacuumData（33）"]
    m35["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m36(["⓪ NormalForm（14）"])
    m37["Resolution（12）"]
  end
  subgraph f12["YoungDiagram.General"]
    m38["ColumnCounts（5）"]
    m39["DiagramWeightBounds（1）"]
    m40["ProductsOfMinors（2）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m16
  m2 --> m40
  m3 --> m1
  m3 --> m2
  m3 --> m36
  m4 --> m0
  m4 --> m17
  m5 --> m39
  m6 --> m40
  m7 --> m3
  m7 --> m6
  m7 --> m29
  m8 --> m19
  m9 --> m10
  m9 --> m11
  m10 --> m14
  m11 --> m8
  m12 --> m19
  m14 --> m8
  m19 --> m18
  m20 --> m35
  m20 --> m37
  m21 --> m18
  m22 --> m21
  m23 --> m24
  m24 --> m13
  m29 --> m20
  m29 --> m36
  m30 --> m11
  m30 --> m15
  m30 --> m21
  m30 --> m31
  m31 --> m14
  m32 --> m27
  m33 --> m10
  m33 --> m30
  m33 --> m32
  m34 --> m9
  m34 --> m22
  m34 --> m33
  m35 --> m34
  m36 --> m11
  m36 --> m12
  m36 --> m21
  m36 --> m23
  m36 --> m25
  m36 --> m28
  m36 --> m37
  m37 --> m26
  m39 --> m38
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 507 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.ThetaLift.Kernels.SchurJetGauge:190）

閉包：New の宣言 526（定理 361、行数の合計 6236）、Lib の宣言 3432、New のモジュール 46。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["CongruenceCover（25）"]
    m1["DeductionSum（6）"]
    m2["MinorDirectionJets（14）"]
    m3["MinorJetDivisibility（9）"]
    m4["NullFrames（4）"]
    m5["PredictedDivisibility（3）"]
    m6["SchurEntryBounds（4）"]
    m7["VacuumJetBounds（1）"]
  end
  subgraph f1["NumberTheory.Field"]
    m8["CyclotomicDifferent（27）"]
    m9["CyclotomicFrames（49）"]
    m10["FiniteImageTrace（5）"]
    m11["PrimeDecomposition（9）"]
    m12["PrimePartners（1）"]
    m13["QuadraticPrimeValuations（17）"]
    m14["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m15["AdelicRepresentatives（7）"]
    m16["FactorialValuation（1）"]
    m17["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting.Parameters"]
    m18["FieldTower（29）"]
    m19["FieldsAndPlaces（21）"]
  end
  subgraph f4["ThetaFunction"]
    m29["IntegralVacuum（1）"]
    m30["JetNormalForm（3）"]
  end
  subgraph f5["ThetaFunction.Bridge"]
    m20["StandardDataProducts（34）"]
  end
  subgraph f6["ThetaFunction.CMConstants"]
    m21["CMCurve（3）"]
    m22["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m23["Exponent（55）"]
    m24["FrobeniusCongruence（15）"]
  end
  subgraph f8["ThetaFunction.General"]
    m25["CouplingNormalForm（23）"]
    m26["DaggerForms（2）"]
    m27["LineRestriction（1）"]
    m28["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m31["Periods（12）"]
    m32["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m33["JetLines（6）"]
    m34["ResolutionProducts（18）"]
    m35["StandardDataStability（8）"]
    m36["VacuumData（33）"]
    m37["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m38(["⓪ NormalForm（14）"])
    m39["Resolution（12）"]
  end
  subgraph f12["ThetaLift.Kernels"]
    m40["DiagonalWeight（2）"]
    m41["KernelGauge（2）"]
    m42[["③′ SchurJetGauge（3）"]]
  end
  subgraph f13["YoungDiagram.General"]
    m43["ColumnCounts（5）"]
    m44["DiagramWeightBounds（1）"]
    m45["ProductsOfMinors（2）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m16
  m2 --> m45
  m3 --> m1
  m3 --> m2
  m3 --> m38
  m4 --> m0
  m4 --> m17
  m5 --> m44
  m6 --> m45
  m7 --> m3
  m7 --> m6
  m7 --> m30
  m8 --> m19
  m9 --> m10
  m9 --> m11
  m10 --> m14
  m11 --> m8
  m12 --> m19
  m14 --> m8
  m19 --> m18
  m20 --> m37
  m20 --> m39
  m21 --> m18
  m22 --> m21
  m23 --> m24
  m24 --> m13
  m29 --> m35
  m30 --> m20
  m30 --> m38
  m31 --> m11
  m31 --> m15
  m31 --> m21
  m31 --> m32
  m32 --> m14
  m33 --> m27
  m34 --> m10
  m34 --> m31
  m34 --> m33
  m35 --> m37
  m36 --> m9
  m36 --> m22
  m36 --> m34
  m37 --> m36
  m38 --> m11
  m38 --> m12
  m38 --> m21
  m38 --> m23
  m38 --> m25
  m38 --> m28
  m38 --> m39
  m39 --> m26
  m40 --> m18
  m41 --> m19
  m42 --> m7
  m42 --> m29
  m42 --> m40
  m42 --> m41
  m44 --> m43
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `mem_raises_predictedDivisibility_factorialLoss` | ThetaLift.Kernels.SchurJetGauge:168 | 21 | 522 |  |
| `Kernel.smul_mem_raises` | ThetaLift.Kernels.KernelGauge:43 | 19 | 25 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:342）

閉包：New の宣言 806（定理 586、行数の合計 8236）、Lib の宣言 3232、New のモジュール 50。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ AdmissibleData（21）"]]
    m1["BoundAttained（2）"]
    m2["GeneralCases（14）"]
    m3["IndicatorValuations（10）"]
    m4["LevelFrame（9）"]
    m5["PowerSeriesCopies（5）"]
    m6["ResolutionForms（15）"]
  end
  subgraph f1["NumberTheory.Field"]
    m7["CyclotomicDifferent（39）"]
    m8["CyclotomicFrames（64）"]
    m9["FiniteImageTrace（5）"]
    m10["PrimeDecomposition（10）"]
    m11["PrimePartners（1）"]
    m12["QuadraticPrimeValuations（17）"]
    m13["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m14["AdelicRepresentatives（4）"]
  end
  subgraph f3["NumberTheory.Levels.LevelM"]
    m15["ChosenPlaces（1）"]
  end
  subgraph f4["NumberTheory.Places"]
    m16["PlaceClasses（1）"]
  end
  subgraph f5["NumberTheory.PrimeSums"]
    m17["LocalPrimeSums（2）"]
    m18["NearPairs（41）"]
    m19["PartnerWeightSums（5）"]
  end
  subgraph f6["Setting"]
    m20["Data（57）"]
  end
  subgraph f7["Setting.Parameters"]
    m21["FieldTower（35）"]
    m22["FieldsAndPlaces（25）"]
  end
  subgraph f8["Setting.Sizes"]
    m23["Field（3）"]
    m24["Magnitudes（64）"]
    m25["ScaleAndTowerBounds（1）"]
    m26["Weights（3）"]
  end
  subgraph f9["ThetaFunction"]
    m38["IntegralVacuum（2）"]
    m41["LeastValuation（3）"]
  end
  subgraph f10["ThetaFunction.CMConstants"]
    m27["CMCurve（3）"]
    m28["VacuumCMConstants（2）"]
  end
  subgraph f11["ThetaFunction.CurveTheta"]
    m29["Exponent（55）"]
    m30["FrobeniusCongruence（15）"]
    m31["OneCurve（20）"]
  end
  subgraph f12["ThetaFunction.General"]
    m32["CoefficientMaxima（8）"]
    m33["Copies（20）"]
    m34["CouplingNormalForm（31）"]
    m35["DaggerForms（3）"]
    m36["LineRestriction（1）"]
    m37["LinearSubstitution（2）"]
  end
  subgraph f13["ThetaFunction.JetScale"]
    m39["Periods（17）"]
    m40["VacuumRoot（2）"]
  end
  subgraph f14["ThetaFunction.LeastValuation"]
    m42["CoefficientBounds（18）"]
    m43["Couplings（40）"]
  end
  subgraph f15["ThetaFunction.SpaceTheta"]
    m44["JetLines（5）"]
    m45["ResolutionProducts（18）"]
    m46["VacuumData（31）"]
  end
  subgraph f16["ThetaFunction.ThetaProducts"]
    m47(["⓪ NormalForm（14）"])
    m48["Resolution（15）"]
  end
  subgraph f17["ThetaFunction.TightFrames"]
    m49["UnitLinearForm（2）"]
  end
  m0 --> m1
  m0 --> m4
  m0 --> m15
  m0 --> m17
  m1 --> m2
  m1 --> m3
  m2 --> m6
  m2 --> m18
  m2 --> m19
  m3 --> m5
  m3 --> m6
  m3 --> m38
  m4 --> m23
  m4 --> m49
  m6 --> m41
  m6 --> m45
  m7 --> m22
  m8 --> m9
  m8 --> m10
  m9 --> m13
  m10 --> m7
  m11 --> m22
  m13 --> m7
  m15 --> m20
  m16 --> m20
  m17 --> m20
  m18 --> m10
  m18 --> m11
  m18 --> m16
  m18 --> m25
  m18 --> m26
  m20 --> m22
  m20 --> m28
  m22 --> m21
  m23 --> m7
  m23 --> m24
  m24 --> m20
  m25 --> m20
  m26 --> m24
  m27 --> m21
  m28 --> m27
  m29 --> m30
  m30 --> m12
  m31 --> m32
  m31 --> m37
  m38 --> m46
  m39 --> m9
  m39 --> m10
  m39 --> m14
  m39 --> m27
  m39 --> m35
  m39 --> m40
  m40 --> m13
  m41 --> m31
  m41 --> m43
  m42 --> m32
  m42 --> m33
  m42 --> m47
  m43 --> m42
  m44 --> m36
  m45 --> m39
  m45 --> m44
  m46 --> m8
  m46 --> m28
  m46 --> m45
  m47 --> m10
  m47 --> m11
  m47 --> m27
  m47 --> m29
  m47 --> m34
  m47 --> m37
  m47 --> m48
  m48 --> m35
  m49 --> m8
  m49 --> m39
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:307 | 34 | 789 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:39 | 7 | 147 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:271 | 35 | 133 |  |
| `instIsCMFieldE` | Setting.Data:188 | 1 | 50 |  |
| `instNumberFieldE` | Setting.Data:188 | 1 | 48 |  |


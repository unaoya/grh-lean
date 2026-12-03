## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.ThetaProducts.NormalForm:358）

閉包：New の宣言 198（定理 142、行数の合計 2069）、Lib の宣言 884、New のモジュール 15。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Field"]
    m0["CyclotomicDifferent（15）"]
    m1["PrimeDecomposition（7）"]
    m2["PrimePartners（1）"]
    m3["PrimeScaleNorm（2）"]
    m4["QuadraticPrimeValuations（17）"]
  end
  subgraph f1["Setting.Parameters"]
    m5["FieldTower（28）"]
    m6["FieldsAndPlaces（15）"]
  end
  subgraph f2["ThetaFunction.CMConstants"]
    m7["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.CurveTheta"]
    m8["Exponent（55）"]
    m9["FrobeniusCongruence（17）"]
  end
  subgraph f4["ThetaFunction.General"]
    m10["CouplingNormalForm（11）"]
    m11["DaggerForms（2）"]
    m12["LinearSubstitution（5）"]
  end
  subgraph f5["ThetaFunction.ThetaProducts"]
    m13[["⓪ NormalForm（11）"]]
    m14["Resolution（11）"]
  end
  m0 --> m6
  m1 --> m0
  m2 --> m6
  m6 --> m5
  m7 --> m5
  m8 --> m9
  m9 --> m4
  m13 --> m1
  m13 --> m2
  m13 --> m3
  m13 --> m7
  m13 --> m8
  m13 --> m10
  m13 --> m12
  m13 --> m14
  m14 --> m11
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:184 | 34 | 88 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:813 | 47 | 88 |  |
| `norm_daggerForms_le_one` | ThetaFunction.ThetaProducts.NormalForm:175 | 8 | 29 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:69 | 8 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.General.CouplingNormalForm:162 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:323 | 30 | 8 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:239 | 52 | 7 |  |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.ThetaProducts.NormalForm:296 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）

閉包：New の宣言 259（定理 188、行数の合計 2919）、Lib の宣言 3228、New のモジュール 24。別の評価は使わない。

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
    m16["QuadraticAutomorphisms（3）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m17["Periods（6）"]
    m18["VacuumRoot（3）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m19["CyclotomicThetaProduct（19）"]
    m20["JetLines（6）"]
    m21["ResolutionProducts（18）"]
    m22["VacuumCombinations（1）"]
    m23["VacuumData（13）"]
  end
  m0 --> m14
  m0 --> m16
  m0 --> m22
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
  m12 --> m19
  m13 --> m2
  m13 --> m4
  m13 --> m7
  m13 --> m17
  m13 --> m20
  m14 --> m12
  m14 --> m13
  m14 --> m23
  m16 --> m8
  m17 --> m10
  m17 --> m18
  m18 --> m5
  m19 --> m2
  m19 --> m21
  m20 --> m15
  m21 --> m3
  m21 --> m17
  m21 --> m20
  m22 --> m23
  m23 --> m11
  m23 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 255 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:325）

閉包：New の宣言 489（定理 312、行数の合計 5255）、Lib の宣言 5488、New のモジュール 46。別の評価は使わない。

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
    m28["CyclotomicThetaProduct（19）"]
    m29["JetLines（6）"]
    m30["ResolutionProducts（18）"]
    m31["VacuumData（9）"]
  end
  subgraph f14["ThetaLift.DescentPair"]
    m32["Basic（26）"]
    m33["BlockMass（10）"]
    m34["FiniteDatum（4）"]
    m35["Harmonics（22）"]
    m36["LevelResidues（8）"]
    m37["NormalizedDescent（6）"]
    m38["ThetaLift（7）"]
    m39["VectorKernel（9）"]
  end
  subgraph f15["ThetaLift.PairLifts"]
    m40["CharacterLiftNorm（15）"]
    m41["CharacterPairLift（33）"]
    m42["CriticalCharacterPairLift（6）"]
    m43[["② PairLiftConjugateNorm（13）"]]
    m44["PairLiftGaloisEquivariance（1）"]
    m45["PairLiftLocalFactors（12）"]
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
  m22 --> m28
  m23 --> m4
  m23 --> m26
  m23 --> m29
  m24 --> m22
  m24 --> m23
  m26 --> m20
  m26 --> m27
  m27 --> m7
  m28 --> m2
  m28 --> m30
  m29 --> m25
  m30 --> m3
  m30 --> m26
  m30 --> m29
  m31 --> m21
  m31 --> m28
  m32 --> m36
  m33 --> m34
  m34 --> m32
  m35 --> m32
  m37 --> m34
  m37 --> m35
  m38 --> m39
  m39 --> m37
  m40 --> m0
  m40 --> m13
  m40 --> m31
  m40 --> m38
  m40 --> m45
  m41 --> m39
  m42 --> m4
  m42 --> m26
  m42 --> m41
  m43 --> m9
  m43 --> m40
  m43 --> m44
  m44 --> m24
  m44 --> m42
  m45 --> m33
  m45 --> m41
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:279 | 45 | 488 |  |
| `instNumberFieldE` | Setting.Data:188 | 1 | 48 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 518（定理 355、行数の合計 5976）、Lib の宣言 3203、New のモジュール 43。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m13["PrimeScaleNorm（2）"]
    m14["QuadraticPrimeValuations（17）"]
    m15["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m16["AdelicRepresentatives（7）"]
    m17["FactorialValuation（1）"]
    m18["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting.Parameters"]
    m19["FieldTower（29）"]
    m20["FieldsAndPlaces（21）"]
  end
  subgraph f4["ThetaFunction"]
    m30["JetNormalForm（3）"]
  end
  subgraph f5["ThetaFunction.Bridge"]
    m21["StandardDataProducts（34）"]
  end
  subgraph f6["ThetaFunction.CMConstants"]
    m22["CMCurve（3）"]
    m23["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m24["Exponent（55）"]
    m25["FrobeniusCongruence（17）"]
  end
  subgraph f8["ThetaFunction.General"]
    m26["CouplingNormalForm（25）"]
    m27["DaggerForms（2）"]
    m28["LineRestriction（1）"]
    m29["LinearSubstitution（5）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m31["Periods（13）"]
    m32["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m33["CyclotomicThetaProduct（17）"]
    m34["JetLines（6）"]
    m35["ResolutionProducts（18）"]
    m36["VacuumData（14）"]
    m37["VacuumLattice（4）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m38(["⓪ NormalForm（11）"])
    m39["Resolution（12）"]
  end
  subgraph f12["YoungDiagram.General"]
    m40["ColumnCounts（5）"]
    m41["DiagramWeightBounds（1）"]
    m42["ProductsOfMinors（2）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m17
  m2 --> m42
  m3 --> m1
  m3 --> m2
  m3 --> m38
  m4 --> m0
  m4 --> m18
  m5 --> m41
  m6 --> m42
  m7 --> m3
  m7 --> m6
  m7 --> m30
  m8 --> m20
  m9 --> m10
  m9 --> m11
  m10 --> m15
  m11 --> m8
  m12 --> m20
  m15 --> m8
  m20 --> m19
  m21 --> m36
  m21 --> m39
  m22 --> m19
  m23 --> m22
  m24 --> m25
  m25 --> m14
  m30 --> m21
  m30 --> m38
  m31 --> m11
  m31 --> m16
  m31 --> m22
  m31 --> m32
  m32 --> m15
  m33 --> m9
  m33 --> m35
  m34 --> m28
  m35 --> m10
  m35 --> m31
  m35 --> m34
  m36 --> m23
  m36 --> m33
  m36 --> m37
  m37 --> m20
  m38 --> m11
  m38 --> m12
  m38 --> m13
  m38 --> m22
  m38 --> m24
  m38 --> m26
  m38 --> m29
  m38 --> m39
  m39 --> m27
  m41 --> m40
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 515 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility_factorialLoss`（New.ThetaLift.Kernels.SchurJetGauge:168）

閉包：New の宣言 530（定理 365、行数の合計 6207）、Lib の宣言 3440、New のモジュール 48。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["CongruenceCover（25）"]
    m1["DeductionSum（6）"]
    m2["MinorDirectionJets（12）"]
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
    m13["PrimeScaleNorm（2）"]
    m14["QuadraticPrimeValuations（17）"]
    m15["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m16["AdelicRepresentatives（7）"]
    m17["FactorialValuation（1）"]
    m18["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting.Parameters"]
    m19["FieldTower（29）"]
    m20["FieldsAndPlaces（21）"]
  end
  subgraph f4["ThetaFunction"]
    m30["IntegralVacuum（1）"]
    m31["JetNormalForm（3）"]
  end
  subgraph f5["ThetaFunction.Bridge"]
    m21["StandardDataProducts（34）"]
  end
  subgraph f6["ThetaFunction.CMConstants"]
    m22["CMCurve（3）"]
    m23["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m24["Exponent（55）"]
    m25["FrobeniusCongruence（17）"]
  end
  subgraph f8["ThetaFunction.General"]
    m26["CouplingNormalForm（25）"]
    m27["DaggerForms（2）"]
    m28["LineRestriction（1）"]
    m29["LinearSubstitution（5）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m32["Periods（13）"]
    m33["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m34["CyclotomicThetaProduct（17）"]
    m35["JetLines（6）"]
    m36["ResolutionProducts（18）"]
    m37["StandardDataStability（8）"]
    m38["VacuumData（14）"]
    m39["VacuumLattice（4）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m40(["⓪ NormalForm（11）"])
    m41["Resolution（12）"]
  end
  subgraph f12["ThetaLift.Kernels"]
    m42["DiagonalWeight（2）"]
    m43["KernelGauge（1）"]
    m44[["③′ SchurJetGauge（2）"]]
  end
  subgraph f13["YoungDiagram.General"]
    m45["ColumnCounts（5）"]
    m46["DiagramWeightBounds（1）"]
    m47["ProductsOfMinors（2）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m17
  m2 --> m47
  m3 --> m1
  m3 --> m2
  m3 --> m40
  m4 --> m0
  m4 --> m18
  m5 --> m46
  m6 --> m47
  m7 --> m3
  m7 --> m6
  m7 --> m31
  m8 --> m20
  m9 --> m10
  m9 --> m11
  m10 --> m15
  m11 --> m8
  m12 --> m20
  m15 --> m8
  m20 --> m19
  m21 --> m38
  m21 --> m41
  m22 --> m19
  m23 --> m22
  m24 --> m25
  m25 --> m14
  m30 --> m37
  m31 --> m21
  m31 --> m40
  m32 --> m11
  m32 --> m16
  m32 --> m22
  m32 --> m33
  m33 --> m15
  m34 --> m9
  m34 --> m36
  m35 --> m28
  m36 --> m10
  m36 --> m32
  m36 --> m35
  m37 --> m38
  m38 --> m23
  m38 --> m34
  m38 --> m39
  m39 --> m20
  m40 --> m11
  m40 --> m12
  m40 --> m13
  m40 --> m22
  m40 --> m24
  m40 --> m26
  m40 --> m29
  m40 --> m41
  m41 --> m27
  m42 --> m19
  m43 --> m20
  m44 --> m7
  m44 --> m30
  m44 --> m42
  m44 --> m43
  m46 --> m45
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 515 |  |
| `omega_mem_raises_of_schurJet_le` | ThetaLift.Kernels.SchurJetGauge:56 | 72 | 174 |  |
| `diagonalWeight_one` | ThetaLift.Kernels.DiagonalWeight:25 | 4 | 11 |  |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | 6 | 6 | ⓪ |
| `fillingCharge_zero` | JetEstimates.Divisibility.MinorJetDivisibility:159 | 2 | 2 |  |
| `eraseHeightOne_empty` | YoungDiagram.General.ColumnCounts:34 | 3 | 2 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:335）

閉包：New の宣言 812（定理 592、行数の合計 8259）、Lib の宣言 3237、New のモジュール 53。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m12["PrimeScaleNorm（2）"]
    m13["QuadraticPrimeValuations（17）"]
    m14["WeilData（25）"]
  end
  subgraph f2["NumberTheory.General"]
    m15["AdelicRepresentatives（4）"]
  end
  subgraph f3["NumberTheory.Levels.LevelM"]
    m16["ChosenPlaces（1）"]
  end
  subgraph f4["NumberTheory.Places"]
    m17["PlaceClasses（1）"]
  end
  subgraph f5["NumberTheory.PrimeSums"]
    m18["LocalPrimeSums（2）"]
    m19["NearPairs（41）"]
    m20["PartnerWeightSums（5）"]
  end
  subgraph f6["Setting"]
    m21["Data（57）"]
  end
  subgraph f7["Setting.Parameters"]
    m22["FieldTower（35）"]
    m23["FieldsAndPlaces（25）"]
  end
  subgraph f8["Setting.Sizes"]
    m24["Field（3）"]
    m25["Magnitudes（64）"]
    m26["ScaleAndTowerBounds（1）"]
    m27["Weights（3）"]
  end
  subgraph f9["ThetaFunction"]
    m40["IntegralVacuum（2）"]
    m43["LeastValuation（3）"]
  end
  subgraph f10["ThetaFunction.CMConstants"]
    m28["CMCurve（3）"]
    m29["VacuumCMConstants（2）"]
  end
  subgraph f11["ThetaFunction.CurveTheta"]
    m30["Exponent（55）"]
    m31["FrobeniusCongruence（17）"]
    m32["OneCurve（20）"]
  end
  subgraph f12["ThetaFunction.General"]
    m33["CoefficientMaxima（8）"]
    m34["Copies（20）"]
    m35["CouplingNormalForm（33）"]
    m36["DaggerForms（3）"]
    m37["LineRestriction（1）"]
    m38["LinearSubstitution（5）"]
    m39["QuadraticAutomorphisms（3）"]
  end
  subgraph f13["ThetaFunction.JetScale"]
    m41["Periods（18）"]
    m42["VacuumRoot（2）"]
  end
  subgraph f14["ThetaFunction.LeastValuation"]
    m44["CoefficientBounds（18）"]
    m45["Couplings（39）"]
  end
  subgraph f15["ThetaFunction.SpaceTheta"]
    m46["CyclotomicThetaProduct（17）"]
    m47["JetLines（5）"]
    m48["ResolutionProducts（18）"]
    m49["VacuumData（11）"]
  end
  subgraph f16["ThetaFunction.ThetaProducts"]
    m50(["⓪ NormalForm（11）"])
    m51["Resolution（15）"]
  end
  subgraph f17["ThetaFunction.TightFrames"]
    m52["UnitLinearForm（2）"]
  end
  m0 --> m1
  m0 --> m4
  m0 --> m16
  m0 --> m18
  m1 --> m2
  m1 --> m3
  m2 --> m6
  m2 --> m19
  m2 --> m20
  m3 --> m5
  m3 --> m6
  m3 --> m40
  m4 --> m24
  m4 --> m52
  m6 --> m43
  m6 --> m48
  m7 --> m23
  m8 --> m9
  m8 --> m10
  m9 --> m14
  m10 --> m7
  m11 --> m23
  m14 --> m7
  m16 --> m21
  m17 --> m21
  m18 --> m21
  m19 --> m10
  m19 --> m11
  m19 --> m17
  m19 --> m26
  m19 --> m27
  m21 --> m23
  m21 --> m29
  m23 --> m22
  m24 --> m7
  m24 --> m25
  m25 --> m21
  m26 --> m21
  m27 --> m25
  m28 --> m22
  m29 --> m28
  m30 --> m31
  m31 --> m13
  m32 --> m33
  m32 --> m38
  m39 --> m22
  m40 --> m39
  m40 --> m49
  m41 --> m9
  m41 --> m10
  m41 --> m15
  m41 --> m28
  m41 --> m36
  m41 --> m42
  m42 --> m14
  m43 --> m32
  m43 --> m45
  m44 --> m33
  m44 --> m34
  m44 --> m50
  m45 --> m44
  m46 --> m8
  m46 --> m48
  m47 --> m37
  m48 --> m41
  m48 --> m47
  m49 --> m29
  m49 --> m46
  m50 --> m10
  m50 --> m11
  m50 --> m12
  m50 --> m28
  m50 --> m30
  m50 --> m35
  m50 --> m38
  m50 --> m51
  m51 --> m36
  m52 --> m8
  m52 --> m41
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:300 | 34 | 795 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:39 | 7 | 147 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:264 | 35 | 133 |  |
| `instIsCMFieldE` | Setting.Data:188 | 1 | 50 |  |
| `instNumberFieldE` | Setting.Data:188 | 1 | 48 |  |


## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.ThetaProducts.NormalForm:396）

閉包：New の宣言 189（定理 133、行数の合計 2007）、Lib の宣言 885、New のモジュール 12。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Fields"]
    m0["CyclotomicDifferent（15）"]
    m1["PrimeDecomposition（7）"]
    m2["PrimePartners（1）"]
  end
  subgraph f1["Setting"]
    m4["FieldTower（28）"]
    m5["FieldsAndPlaces（15）"]
  end
  subgraph f2["Setting.CMConstants"]
    m3["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.CurveTheta"]
    m6["Exponent（61）"]
    m7["FrobeniusCongruence（23）"]
  end
  subgraph f4["ThetaFunction.General"]
    m8["CouplingNormalForm（9）"]
    m9["LinearSubstitution（2）"]
  end
  subgraph f5["ThetaFunction.ThetaProducts"]
    m10[["⓪ NormalForm（14）"]]
    m11["Resolution（13）"]
  end
  m0 --> m5
  m1 --> m0
  m2 --> m5
  m3 --> m4
  m5 --> m4
  m6 --> m7
  m10 --> m1
  m10 --> m2
  m10 --> m3
  m10 --> m6
  m10 --> m8
  m10 --> m9
  m10 --> m11
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:200 | 34 | 87 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:847 | 45 | 83 |  |
| `norm_daggerForms_le_one` | ThetaFunction.ThetaProducts.NormalForm:191 | 8 | 29 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.General.CouplingNormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:361 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:68 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:255 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.ThetaProducts.NormalForm:334 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）

閉包：New の宣言 258（定理 187、行数の合計 2898）、Lib の宣言 3220、New のモジュール 21。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Size"]
    m0[["① GaloisJetBounds（14）"]]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["AdelicRepresentatives（7）"]
    m2["CyclotomicDifferent（42）"]
    m3["InfinitePlacePermutation（3）"]
    m4["WeilData（25）"]
  end
  subgraph f2["Setting"]
    m5["AdmissibleData（1）"]
    m8["FieldTower（31）"]
    m9["FieldsAndPlaces（17）"]
  end
  subgraph f3["Setting.CMConstants"]
    m6["CMCurve（3）"]
    m7["VacuumCMConstants（2）"]
  end
  subgraph f4["ThetaFunction"]
    m12["GaloisConjugation（3）"]
  end
  subgraph f5["ThetaFunction.Galois"]
    m10["ConjugateTranslates（9）"]
    m11["JetConjugationData（18）"]
  end
  subgraph f6["ThetaFunction.JetScale"]
    m13["Periods（11）"]
    m14["VacuumRoot（3）"]
  end
  subgraph f7["ThetaFunction.SpaceTheta"]
    m15["JetLines（7）"]
    m16["ResolutionProducts（18）"]
    m17["VacuumCombinations（1）"]
    m18["VacuumData（34）"]
  end
  subgraph f8["ThetaFunction.TightFrames"]
    m19["Basic（5）"]
    m20["ShortVectors（4）"]
  end
  m0 --> m12
  m0 --> m17
  m2 --> m9
  m3 --> m9
  m4 --> m2
  m5 --> m7
  m6 --> m8
  m7 --> m6
  m9 --> m8
  m10 --> m1
  m10 --> m3
  m10 --> m18
  m11 --> m3
  m11 --> m5
  m11 --> m13
  m11 --> m15
  m11 --> m20
  m12 --> m10
  m12 --> m11
  m13 --> m6
  m13 --> m14
  m14 --> m4
  m16 --> m13
  m16 --> m15
  m17 --> m18
  m18 --> m7
  m18 --> m16
  m18 --> m19
  m19 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 254 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:277）

閉包：New の宣言 488（定理 311、行数の合計 5253）、Lib の宣言 5477、New のモジュール 36。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["AdelicRepresentatives（7）"]
    m2["ChosenPlaces（11）"]
    m7["CriticalPairs（11）"]
    m8["CyclotomicDifferent（44）"]
    m9["InfinitePlacePermutation（3）"]
    m10["LiftWeightsLevelsAndTwists（13）"]
    m11["PrimeDecomposition（17）"]
    m12["SplitPrimePlaces（2）"]
    m13["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Fields.ChosenPlaces"]
    m3["ArchimedeanGeneratorNorm（1）"]
    m4["ChosenPlaceFamily（2）"]
    m5["ChosenResidueGroupOrders（3）"]
    m6["TwistConductorPlaces（1）"]
  end
  subgraph f3["Setting"]
    m14["AdmissibleData（27）"]
    m17["FieldTower（34）"]
    m18["FieldsAndPlaces（23）"]
    m19["Magnitudes（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m15["CMCurve（3）"]
    m16["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m22["GaloisConjugation（1）"]
  end
  subgraph f6["ThetaFunction.Galois"]
    m20["ConjugateTranslates（9）"]
    m21["JetConjugationData（6）"]
  end
  subgraph f7["ThetaFunction.JetScale"]
    m23["Periods（11）"]
    m24["VacuumRoot（3）"]
  end
  subgraph f8["ThetaFunction.SpaceTheta"]
    m25["JetLines（7）"]
    m26["ResolutionProducts（18）"]
    m27["VacuumData（28）"]
  end
  subgraph f9["ThetaFunction.TightFrames"]
    m28["Basic（5）"]
  end
  subgraph f10["ThetaLift.DescentPair"]
    m29["AuxiliaryPair（67）"]
    m30["ThetaLift（17）"]
    m31["VectorKernel（9）"]
  end
  subgraph f11["ThetaLift.PairLifts"]
    m32["CharacterLiftNorm（25）"]
    m33["CriticalCharacterPairLift（39）"]
    m34[["② PairLiftConjugateNorm（11）"]]
    m35["PairLiftGaloisEquivariance（1）"]
  end
  m0 --> m5
  m0 --> m6
  m2 --> m12
  m2 --> m19
  m3 --> m14
  m4 --> m2
  m5 --> m4
  m6 --> m2
  m6 --> m10
  m7 --> m2
  m8 --> m18
  m9 --> m18
  m10 --> m14
  m11 --> m8
  m12 --> m11
  m13 --> m8
  m14 --> m16
  m14 --> m18
  m15 --> m17
  m16 --> m15
  m18 --> m17
  m19 --> m14
  m20 --> m1
  m20 --> m9
  m20 --> m27
  m21 --> m9
  m21 --> m23
  m21 --> m25
  m22 --> m20
  m22 --> m21
  m23 --> m15
  m23 --> m24
  m24 --> m13
  m26 --> m23
  m26 --> m25
  m27 --> m16
  m27 --> m26
  m27 --> m28
  m28 --> m23
  m30 --> m31
  m31 --> m29
  m32 --> m0
  m32 --> m7
  m32 --> m27
  m32 --> m30
  m32 --> m33
  m33 --> m9
  m33 --> m23
  m33 --> m31
  m34 --> m3
  m34 --> m32
  m34 --> m35
  m35 --> m22
  m35 --> m33
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:185 | 21 | 365 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | ThetaLift.PairLifts.PairLiftConjugateNorm:95 | 24 | 309 |  |
| `pairLiftLogConstant_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:226 | 50 | 255 |  |
| `vacuumScale_ne_zero` | ThetaFunction.SpaceTheta.VacuumData:464 | 2 | 161 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.InfinitePlacePermutation:36 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldTower:218 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 506（定理 343、行数の合計 5859）、Lib の宣言 3199、New のモジュール 37。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["CongruenceCover（25）"]
    m1["DeductionSum（6）"]
    m2["MinorDirectionJets（14）"]
    m3["MinorJetDivisibility（8）"]
    m4["NullFrames（4）"]
    m5["PredictedDivisibility（4）"]
    m6["SchurEntryBounds（4）"]
    m7[["③ VacuumJetBounds（2）"]]
  end
  subgraph f1["NumberTheory.Fields"]
    m8["AdelicRepresentatives（7）"]
    m9["CyclotomicDifferent（27）"]
    m10["PrimeDecomposition（9）"]
    m11["PrimePartners（1）"]
    m12["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m13["FactorialValuation（1）"]
    m14["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting"]
    m17["FieldTower（29）"]
    m18["FieldsAndPlaces（21）"]
  end
  subgraph f4["Setting.CMConstants"]
    m15["CMCurve（3）"]
    m16["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m24["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m19["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m20["Exponent（61）"]
    m21["FrobeniusCongruence（23）"]
  end
  subgraph f8["ThetaFunction.General"]
    m22["CouplingNormalForm（22）"]
    m23["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m25["Periods（17）"]
    m26["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m27["JetLines（7）"]
    m28["ResolutionProducts（18）"]
    m29["VacuumData（32）"]
    m30["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m31(["⓪ NormalForm（14）"])
    m32["Resolution（14）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m33["Basic（5）"]
    m34["ShortVectors（44）"]
  end
  subgraph f13["YoungDiagram"]
    m35["ProductsOfMinors（2）"]
    m36["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m13
  m2 --> m35
  m3 --> m1
  m3 --> m2
  m3 --> m31
  m4 --> m0
  m4 --> m14
  m5 --> m36
  m6 --> m35
  m7 --> m3
  m7 --> m6
  m7 --> m24
  m9 --> m18
  m10 --> m9
  m11 --> m18
  m12 --> m9
  m15 --> m17
  m16 --> m15
  m18 --> m17
  m19 --> m30
  m19 --> m32
  m19 --> m34
  m20 --> m21
  m24 --> m19
  m24 --> m31
  m25 --> m8
  m25 --> m10
  m25 --> m15
  m25 --> m26
  m26 --> m12
  m28 --> m25
  m28 --> m27
  m29 --> m16
  m29 --> m28
  m29 --> m33
  m30 --> m29
  m31 --> m10
  m31 --> m11
  m31 --> m15
  m31 --> m20
  m31 --> m22
  m31 --> m23
  m31 --> m32
  m33 --> m25
  m34 --> m33
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 503 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.ThetaLift.Kernels.SchurJetGauge:190）

閉包：New の宣言 522（定理 357、行数の合計 6158）、Lib の宣言 3432、New のモジュール 42。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["CongruenceCover（25）"]
    m1["DeductionSum（6）"]
    m2["MinorDirectionJets（14）"]
    m3["MinorJetDivisibility（9）"]
    m4["NullFrames（4）"]
    m5["PredictedDivisibility（4）"]
    m6["SchurEntryBounds（4）"]
    m7["VacuumJetBounds（1）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m8["AdelicRepresentatives（7）"]
    m9["CyclotomicDifferent（27）"]
    m10["PrimeDecomposition（9）"]
    m11["PrimePartners（1）"]
    m12["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m13["FactorialValuation（1）"]
    m14["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting"]
    m17["FieldTower（29）"]
    m18["FieldsAndPlaces（21）"]
  end
  subgraph f4["Setting.CMConstants"]
    m15["CMCurve（3）"]
    m16["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m24["IntegralVacuum（1）"]
    m25["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m19["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m20["Exponent（61）"]
    m21["FrobeniusCongruence（23）"]
  end
  subgraph f8["ThetaFunction.General"]
    m22["CouplingNormalForm（22）"]
    m23["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m26["Periods（17）"]
    m27["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m28["JetLines（7）"]
    m29["ResolutionProducts（18）"]
    m30["StandardDataStability（8）"]
    m31["VacuumData（32）"]
    m32["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m33(["⓪ NormalForm（14）"])
    m34["Resolution（14）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m35["Basic（5）"]
    m36["ShortVectors（44）"]
  end
  subgraph f13["ThetaLift.Kernels"]
    m37["DiagonalWeight（2）"]
    m38["KernelGauge（2）"]
    m39[["③′ SchurJetGauge（3）"]]
  end
  subgraph f14["YoungDiagram"]
    m40["ProductsOfMinors（2）"]
    m41["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m13
  m2 --> m40
  m3 --> m1
  m3 --> m2
  m3 --> m33
  m4 --> m0
  m4 --> m14
  m5 --> m41
  m6 --> m40
  m7 --> m3
  m7 --> m6
  m7 --> m25
  m9 --> m18
  m10 --> m9
  m11 --> m18
  m12 --> m9
  m15 --> m17
  m16 --> m15
  m18 --> m17
  m19 --> m32
  m19 --> m34
  m19 --> m36
  m20 --> m21
  m24 --> m30
  m25 --> m19
  m25 --> m33
  m26 --> m8
  m26 --> m10
  m26 --> m15
  m26 --> m27
  m27 --> m12
  m29 --> m26
  m29 --> m28
  m30 --> m32
  m31 --> m16
  m31 --> m29
  m31 --> m35
  m32 --> m31
  m33 --> m10
  m33 --> m11
  m33 --> m15
  m33 --> m20
  m33 --> m22
  m33 --> m23
  m33 --> m34
  m35 --> m26
  m36 --> m35
  m37 --> m17
  m38 --> m18
  m39 --> m7
  m39 --> m24
  m39 --> m37
  m39 --> m38
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `mem_raises_predictedDivisibility_factorialLoss` | ThetaLift.Kernels.SchurJetGauge:168 | 21 | 518 |  |
| `Kernel.smul_mem_raises` | ThetaLift.Kernels.KernelGauge:43 | 19 | 25 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:342）

閉包：New の宣言 800（定理 580、行数の合計 8163）、Lib の宣言 3233、New のモジュール 44。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
  subgraph f1["NumberTheory.Fields"]
    m7["AdelicRepresentatives（4）"]
    m8["ChosenPlaces（4）"]
    m9["CyclotomicDifferent（39）"]
    m10["LiftWeightsLevelsAndTwists（3）"]
    m11["PrimeDecomposition（10）"]
    m12["PrimePartners（2）"]
    m13["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m14["LocalPrimeSums（2）"]
    m15["NearPairs（41）"]
    m16["PartnerWeightSums（5）"]
  end
  subgraph f3["Setting"]
    m17["AdmissibleData（57）"]
    m20["FieldTower（35）"]
    m21["FieldsAndPlaces（25）"]
    m22["Magnitudes（64）"]
    m23["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m18["CMCurve（3）"]
    m19["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m31["IntegralVacuum（2）"]
    m34["LeastValuation（3）"]
  end
  subgraph f6["ThetaFunction.CurveTheta"]
    m24["Exponent（61）"]
    m25["FrobeniusCongruence（23）"]
    m26["OneCurve（20）"]
  end
  subgraph f7["ThetaFunction.General"]
    m27["CoefficientMaxima（8）"]
    m28["Copies（20）"]
    m29["CouplingNormalForm（30）"]
    m30["LinearSubstitution（2）"]
  end
  subgraph f8["ThetaFunction.JetScale"]
    m32["Periods（21）"]
    m33["VacuumRoot（2）"]
  end
  subgraph f9["ThetaFunction.LeastValuation"]
    m35["CoefficientBounds（18）"]
    m36["Couplings（40）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m37["JetLines（6）"]
    m38["ResolutionProducts（18）"]
    m39["VacuumData（31）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m40(["⓪ NormalForm（14）"])
    m41["Resolution（17）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m42["Basic（5）"]
    m43["ShortVectors（61）"]
  end
  m0 --> m1
  m0 --> m4
  m0 --> m14
  m1 --> m2
  m1 --> m3
  m2 --> m6
  m2 --> m15
  m2 --> m16
  m3 --> m5
  m3 --> m6
  m3 --> m31
  m4 --> m8
  m4 --> m43
  m6 --> m34
  m6 --> m38
  m8 --> m9
  m8 --> m22
  m9 --> m21
  m10 --> m22
  m11 --> m9
  m12 --> m17
  m13 --> m9
  m14 --> m17
  m15 --> m10
  m15 --> m11
  m15 --> m12
  m15 --> m23
  m17 --> m19
  m17 --> m21
  m18 --> m20
  m19 --> m18
  m21 --> m20
  m22 --> m17
  m23 --> m17
  m24 --> m25
  m26 --> m27
  m26 --> m30
  m31 --> m39
  m32 --> m7
  m32 --> m11
  m32 --> m18
  m32 --> m33
  m33 --> m13
  m34 --> m26
  m34 --> m36
  m35 --> m27
  m35 --> m28
  m35 --> m40
  m36 --> m35
  m38 --> m32
  m38 --> m37
  m39 --> m19
  m39 --> m38
  m39 --> m42
  m40 --> m11
  m40 --> m12
  m40 --> m24
  m40 --> m29
  m40 --> m30
  m40 --> m41
  m42 --> m32
  m43 --> m42
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:307 | 34 | 783 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:39 | 7 | 147 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:271 | 35 | 133 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |


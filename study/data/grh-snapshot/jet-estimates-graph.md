## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.FormalGroup.ThetaProducts:436）

閉包：New の宣言 189（定理 133、行数の合計 2007）、Lib の宣言 892、New のモジュール 11。別の評価は使わない。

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
  subgraph f3["ThetaFunction.FormalGroup"]
    m6["Exponent（61）"]
    m7["FrobeniusCongruence（23）"]
    m8["NormalForm（9）"]
    m9["Resolution（13）"]
    m10[["⓪ ThetaProducts（16）"]]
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
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.FormalGroup.ThetaProducts:240 | 34 | 87 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.FormalGroup.Exponent:847 | 45 | 83 |  |
| `norm_daggerForms_le_one` | ThetaFunction.FormalGroup.ThetaProducts:231 | 8 | 29 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.FormalGroup.NormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.FormalGroup.ThetaProducts:401 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:108 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.FormalGroup.ThetaProducts:295 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.FormalGroup.ThetaProducts:374 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）

閉包：New の宣言 254（定理 184、行数の合計 2840）、Lib の宣言 3220、New のモジュール 15。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Size"]
    m0[["① GaloisJetBounds（14）"]]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["CyclotomicDifferent（42）"]
    m2["InfinitePlacePermutation（3）"]
    m3["WeilData（28）"]
  end
  subgraph f2["Setting"]
    m4["AdmissibleData（1）"]
    m7["FieldTower（31）"]
    m8["FieldsAndPlaces（17）"]
  end
  subgraph f3["Setting.CMConstants"]
    m5["CMCurve（3）"]
    m6["VacuumCMConstants（2）"]
  end
  subgraph f4["ThetaFunction.Vacuum"]
    m9["AdelicRepresentatives（7）"]
    m10["GaloisConjugation（18）"]
    m11["IntegralVacuum（43）"]
    m12["ShortVectors（4）"]
    m13["TightFrames（40）"]
    m14["VacuumCombinations（1）"]
  end
  m0 --> m10
  m0 --> m14
  m1 --> m8
  m2 --> m8
  m3 --> m1
  m4 --> m6
  m5 --> m7
  m6 --> m5
  m8 --> m7
  m10 --> m4
  m10 --> m11
  m10 --> m12
  m11 --> m2
  m11 --> m6
  m11 --> m9
  m11 --> m13
  m13 --> m3
  m13 --> m5
  m14 --> m11
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 250 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.HeckeValues.PairLiftConjugateNorm:277）

閉包：New の宣言 487（定理 310、行数の合計 5242）、Lib の宣言 5477、New のモジュール 30。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["ChosenPlaces（11）"]
    m6["CriticalPairs（11）"]
    m7["CyclotomicDifferent（44）"]
    m8["InfinitePlacePermutation（3）"]
    m9["LiftWeightsLevelsAndTwists（13）"]
    m10["PrimeDecomposition（17）"]
    m11["SplitPrimePlaces（2）"]
    m12["WeilData（28）"]
  end
  subgraph f2["NumberTheory.Fields.ChosenPlaces"]
    m2["ArchimedeanGeneratorNorm（1）"]
    m3["ChosenPlaceFamily（2）"]
    m4["ChosenResidueGroupOrders（3）"]
    m5["TwistConductorPlaces（1）"]
  end
  subgraph f3["Setting"]
    m13["AdmissibleData（27）"]
    m16["FieldTower（34）"]
    m17["FieldsAndPlaces（23）"]
    m18["Magnitudes（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m14["CMCurve（3）"]
    m15["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.Vacuum"]
    m19["AdelicRepresentatives（7）"]
    m20["GaloisConjugation（7）"]
    m21["IntegralVacuum（37）"]
    m22["TightFrames（40）"]
  end
  subgraph f6["ThetaLift"]
    m23["AuxiliaryPair（67）"]
  end
  subgraph f7["ThetaLift.HeckeValues"]
    m24["CharacterLiftNorm（25）"]
    m25["CriticalCharacterPairLift（39）"]
    m26[["② PairLiftConjugateNorm（11）"]]
    m27["PairLiftGaloisEquivariance（1）"]
  end
  subgraph f8["ThetaLift.Norms"]
    m28["AdjointThetaLift（17）"]
    m29["VectorKernel（9）"]
  end
  m0 --> m4
  m0 --> m5
  m1 --> m11
  m1 --> m18
  m2 --> m13
  m3 --> m1
  m4 --> m3
  m5 --> m1
  m5 --> m9
  m6 --> m1
  m7 --> m17
  m8 --> m17
  m9 --> m13
  m10 --> m7
  m11 --> m10
  m12 --> m7
  m13 --> m15
  m13 --> m17
  m14 --> m16
  m15 --> m14
  m17 --> m16
  m18 --> m13
  m20 --> m21
  m21 --> m8
  m21 --> m15
  m21 --> m19
  m21 --> m22
  m22 --> m12
  m22 --> m14
  m24 --> m0
  m24 --> m6
  m24 --> m21
  m24 --> m25
  m24 --> m28
  m25 --> m8
  m25 --> m22
  m25 --> m29
  m26 --> m2
  m26 --> m24
  m26 --> m27
  m27 --> m20
  m27 --> m25
  m28 --> m29
  m29 --> m23
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.HeckeValues.PairLiftConjugateNorm:185 | 21 | 364 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | ThetaLift.HeckeValues.PairLiftConjugateNorm:95 | 24 | 308 |  |
| `pairLiftLogConstant_spec` | ThetaLift.HeckeValues.PairLiftConjugateNorm:226 | 50 | 255 |  |
| `vacuumScale_ne_zero` | ThetaFunction.Vacuum.IntegralVacuum:452 | 2 | 160 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.InfinitePlacePermutation:36 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldTower:218 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 505（定理 342、行数の合計 5848）、Lib の宣言 3206、New のモジュール 32。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m8["CyclotomicDifferent（27）"]
    m9["PrimeDecomposition（9）"]
    m10["PrimePartners（1）"]
    m11["WeilData（27）"]
  end
  subgraph f2["NumberTheory.Size"]
    m12["FactorialValuation（1）"]
    m13["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting"]
    m16["FieldTower（29）"]
    m17["FieldsAndPlaces（21）"]
  end
  subgraph f4["Setting.CMConstants"]
    m14["CMCurve（3）"]
    m15["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.FormalGroup"]
    m18["Exponent（61）"]
    m19["FrobeniusCongruence（23）"]
    m20["NormalForm（22）"]
    m21["Resolution（15）"]
    m22(["⓪ ThetaProducts（16）"])
  end
  subgraph f6["ThetaFunction.Vacuum"]
    m23["AdelicRepresentatives（7）"]
    m24["IntegralVacuum（31）"]
    m25["IntegralVacuumLattice（1）"]
    m26["ShortVectors（44）"]
    m27["StandardDataNormalForm（2）"]
    m28["StandardDataProducts（36）"]
    m29["TightFrames（46）"]
  end
  subgraph f7["YoungDiagram"]
    m30["ProductsOfMinors（2）"]
    m31["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m12
  m2 --> m30
  m3 --> m1
  m3 --> m2
  m3 --> m22
  m4 --> m0
  m4 --> m13
  m5 --> m31
  m6 --> m30
  m7 --> m3
  m7 --> m6
  m7 --> m27
  m8 --> m17
  m9 --> m8
  m10 --> m17
  m11 --> m8
  m14 --> m16
  m15 --> m14
  m17 --> m16
  m18 --> m19
  m22 --> m9
  m22 --> m10
  m22 --> m14
  m22 --> m18
  m22 --> m20
  m22 --> m21
  m24 --> m15
  m24 --> m29
  m25 --> m24
  m26 --> m29
  m27 --> m22
  m27 --> m28
  m28 --> m21
  m28 --> m25
  m28 --> m26
  m29 --> m9
  m29 --> m11
  m29 --> m14
  m29 --> m23
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 502 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.ThetaLift.Chain.SchurJetGauge:189）

閉包：New の宣言 521（定理 356、行数の合計 6147）、Lib の宣言 3439、New のモジュール 36。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm"]
    m0["DiagonalWeight（2）"]
  end
  subgraph f1["JetEstimates.Divisibility"]
    m1["CongruenceCover（25）"]
    m2["DeductionSum（6）"]
    m3["MinorDirectionJets（14）"]
    m4["MinorJetDivisibility（9）"]
    m5["NullFrames（4）"]
    m6["PredictedDivisibility（4）"]
    m7["SchurEntryBounds（4）"]
    m8["VacuumJetBounds（1）"]
  end
  subgraph f2["NumberTheory.Fields"]
    m9["CyclotomicDifferent（27）"]
    m10["PrimeDecomposition（9）"]
    m11["PrimePartners（1）"]
    m12["WeilData（27）"]
  end
  subgraph f3["NumberTheory.Size"]
    m13["FactorialValuation（1）"]
    m14["ValuationRingRowOperations（7）"]
  end
  subgraph f4["Setting"]
    m17["FieldTower（29）"]
    m18["FieldsAndPlaces（21）"]
  end
  subgraph f5["Setting.CMConstants"]
    m15["CMCurve（3）"]
    m16["VacuumCMConstants（2）"]
  end
  subgraph f6["ThetaFunction.FormalGroup"]
    m19["Exponent（61）"]
    m20["FrobeniusCongruence（23）"]
    m21["NormalForm（22）"]
    m22["Resolution（15）"]
    m23(["⓪ ThetaProducts（16）"])
  end
  subgraph f7["ThetaFunction.Vacuum"]
    m24["AdelicRepresentatives（7）"]
    m25["IntegralVacuum（31）"]
    m26["IntegralVacuumLattice（1）"]
    m27["ShortVectors（44）"]
    m28["StandardDataNormalForm（2）"]
    m29["StandardDataProducts（36）"]
    m30["StandardDataStability（9）"]
    m31["TightFrames（46）"]
  end
  subgraph f8["ThetaLift.Chain"]
    m32["KernelGauge（2）"]
    m33[["③′ SchurJetGauge（3）"]]
  end
  subgraph f9["YoungDiagram"]
    m34["ProductsOfMinors（2）"]
    m35["TruncatedDiagramCounts（5）"]
  end
  m0 --> m17
  m1 --> m6
  m2 --> m6
  m3 --> m5
  m3 --> m13
  m3 --> m34
  m4 --> m2
  m4 --> m3
  m4 --> m23
  m5 --> m1
  m5 --> m14
  m6 --> m35
  m7 --> m34
  m8 --> m4
  m8 --> m7
  m8 --> m28
  m9 --> m18
  m10 --> m9
  m11 --> m18
  m12 --> m9
  m15 --> m17
  m16 --> m15
  m18 --> m17
  m19 --> m20
  m23 --> m10
  m23 --> m11
  m23 --> m15
  m23 --> m19
  m23 --> m21
  m23 --> m22
  m25 --> m16
  m25 --> m31
  m26 --> m25
  m27 --> m31
  m28 --> m23
  m28 --> m29
  m29 --> m22
  m29 --> m26
  m29 --> m27
  m30 --> m26
  m31 --> m10
  m31 --> m12
  m31 --> m15
  m31 --> m24
  m32 --> m18
  m33 --> m0
  m33 --> m8
  m33 --> m30
  m33 --> m32
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `mem_raises_predictedDivisibility_factorialLoss` | ThetaLift.Chain.SchurJetGauge:167 | 21 | 517 |  |
| `Kernel.smul_mem_raises` | ThetaLift.Chain.KernelGauge:43 | 19 | 25 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.BoundAttained:193）

閉包：New の宣言 787（定理 578、行数の合計 8201）、Lib の宣言 3233、New のモジュール 32。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ BoundAttained（7）"]]
    m1["Cases（21）"]
    m2["IndicatorValuations（10）"]
    m3["PowerSeriesCopies（5）"]
    m4["ResolutionForms（17）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m5["ChosenPlaces（5）"]
    m6["CyclotomicDifferent（39）"]
    m7["LiftWeightsLevelsAndTwists（3）"]
    m8["PrimeDecomposition（10）"]
    m9["PrimePartners（2）"]
    m10["WeilData（27）"]
  end
  subgraph f2["NumberTheory.Size"]
    m11["LocalPrimeSums（3）"]
    m12["NearPairs（43）"]
  end
  subgraph f3["Setting"]
    m13["AdmissibleData（57）"]
    m16["FieldTower（35）"]
    m17["FieldsAndPlaces（25）"]
    m18["Magnitudes（64）"]
    m19["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m14["CMCurve（3）"]
    m15["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.FormalGroup"]
    m20["Couplings（41）"]
    m21["Exponent（61）"]
    m22["FrobeniusCongruence（23）"]
    m23["LeastValuation（40）"]
    m24["NormalForm（30）"]
    m25["OneCurve（28）"]
    m26["Resolution（13）"]
    m27(["⓪ ThetaProducts（16）"])
  end
  subgraph f6["ThetaFunction.Vacuum"]
    m28["AdelicRepresentatives（4）"]
    m29["IntegralVacuum（31）"]
    m30["ShortVectors（70）"]
    m31["TightFrames（51）"]
  end
  m0 --> m1
  m0 --> m2
  m0 --> m30
  m1 --> m4
  m1 --> m12
  m1 --> m20
  m2 --> m3
  m2 --> m4
  m2 --> m5
  m2 --> m29
  m4 --> m18
  m4 --> m23
  m4 --> m31
  m5 --> m6
  m5 --> m18
  m6 --> m17
  m7 --> m18
  m8 --> m6
  m9 --> m13
  m10 --> m6
  m11 --> m13
  m12 --> m7
  m12 --> m8
  m12 --> m9
  m12 --> m11
  m12 --> m19
  m13 --> m15
  m13 --> m17
  m14 --> m16
  m15 --> m14
  m17 --> m16
  m18 --> m13
  m19 --> m13
  m20 --> m23
  m21 --> m22
  m23 --> m25
  m25 --> m27
  m27 --> m8
  m27 --> m9
  m27 --> m21
  m27 --> m24
  m27 --> m26
  m29 --> m15
  m29 --> m31
  m30 --> m5
  m30 --> m31
  m31 --> m8
  m31 --> m10
  m31 --> m14
  m31 --> m28
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.BoundAttained:120 | 72 | 772 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.Cases:75 | 7 | 147 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.BoundAttained:84 | 35 | 133 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |


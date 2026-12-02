## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.ThetaProducts.NormalForm:396）

閉包：New の宣言 189（定理 133、行数の合計 2008）、Lib の宣言 885、New のモジュール 13。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Fields"]
    m0["CyclotomicDifferent（15）"]
    m1["PrimeDecomposition（7）"]
    m2["PrimePartners（1）"]
    m3["QuadraticPrimeValuations（17）"]
  end
  subgraph f1["Setting"]
    m5["FieldTower（28）"]
    m6["FieldsAndPlaces（15）"]
  end
  subgraph f2["Setting.CMConstants"]
    m4["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.CurveTheta"]
    m7["Exponent（52）"]
    m8["FrobeniusCongruence（15）"]
  end
  subgraph f4["ThetaFunction.General"]
    m9["CouplingNormalForm（9）"]
    m10["LinearSubstitution（2）"]
  end
  subgraph f5["ThetaFunction.ThetaProducts"]
    m11[["⓪ NormalForm（14）"]]
    m12["Resolution（13）"]
  end
  m0 --> m6
  m1 --> m0
  m2 --> m6
  m4 --> m5
  m6 --> m5
  m7 --> m8
  m8 --> m3
  m11 --> m1
  m11 --> m2
  m11 --> m4
  m11 --> m7
  m11 --> m9
  m11 --> m10
  m11 --> m12
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:200 | 34 | 87 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:784 | 45 | 83 |  |
| `norm_daggerForms_le_one` | ThetaFunction.ThetaProducts.NormalForm:191 | 8 | 29 |  |
| `instNumberFieldE` | Setting.FieldTower:166 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.General.CouplingNormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:361 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:68 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:255 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.ThetaProducts.NormalForm:334 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）

閉包：New の宣言 258（定理 187、行数の合計 2898）、Lib の宣言 3219、New のモジュール 21。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Size"]
    m0[["① GaloisJetBounds（14）"]]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["AdelicRepresentatives（7）"]
    m2["CyclotomicDifferent（42）"]
    m3["CyclotomicFrames（9）"]
    m4["FiniteImageTrace（5）"]
    m5["InfinitePlacePermutation（3）"]
    m6["WeilData（25）"]
  end
  subgraph f2["Setting"]
    m7["AdmissibleData（1）"]
    m10["FieldTower（31）"]
    m11["FieldsAndPlaces（17）"]
  end
  subgraph f3["Setting.CMConstants"]
    m8["CMCurve（3）"]
    m9["VacuumCMConstants（2）"]
  end
  subgraph f4["ThetaFunction"]
    m14["GaloisConjugation（3）"]
  end
  subgraph f5["ThetaFunction.Galois"]
    m12["ConjugateTranslates（9）"]
    m13["JetConjugationData（18）"]
  end
  subgraph f6["ThetaFunction.JetScale"]
    m15["Periods（6）"]
    m16["VacuumRoot（3）"]
  end
  subgraph f7["ThetaFunction.SpaceTheta"]
    m17["JetLines（7）"]
    m18["ResolutionProducts（18）"]
    m19["VacuumCombinations（1）"]
    m20["VacuumData（34）"]
  end
  m0 --> m14
  m0 --> m19
  m2 --> m11
  m3 --> m4
  m4 --> m6
  m5 --> m11
  m6 --> m2
  m7 --> m9
  m8 --> m10
  m9 --> m8
  m11 --> m10
  m12 --> m1
  m12 --> m5
  m12 --> m20
  m13 --> m3
  m13 --> m5
  m13 --> m7
  m13 --> m15
  m13 --> m17
  m14 --> m12
  m14 --> m13
  m15 --> m8
  m15 --> m16
  m16 --> m6
  m18 --> m4
  m18 --> m15
  m18 --> m17
  m19 --> m20
  m20 --> m3
  m20 --> m9
  m20 --> m18
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 254 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.FieldTower:166 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:277）

閉包：New の宣言 488（定理 311、行数の合計 5253）、Lib の宣言 5477、New のモジュール 37。別の評価は使わない。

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
    m9["CyclotomicFrames（5）"]
    m10["FiniteImageTrace（5）"]
    m11["InfinitePlacePermutation（3）"]
    m12["LiftWeightsLevelsAndTwists（13）"]
    m13["PrimeDecomposition（17）"]
    m14["SplitPrimePlaces（2）"]
    m15["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Fields.ChosenPlaces"]
    m3["ArchimedeanGeneratorNorm（1）"]
    m4["ChosenPlaceFamily（2）"]
    m5["ChosenResidueGroupOrders（3）"]
    m6["TwistConductorPlaces（1）"]
  end
  subgraph f3["Setting"]
    m16["AdmissibleData（27）"]
    m19["FieldTower（34）"]
    m20["FieldsAndPlaces（23）"]
    m21["Magnitudes（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m17["CMCurve（3）"]
    m18["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m24["GaloisConjugation（1）"]
  end
  subgraph f6["ThetaFunction.Galois"]
    m22["ConjugateTranslates（9）"]
    m23["JetConjugationData（6）"]
  end
  subgraph f7["ThetaFunction.JetScale"]
    m25["Periods（6）"]
    m26["VacuumRoot（3）"]
  end
  subgraph f8["ThetaFunction.SpaceTheta"]
    m27["JetLines（7）"]
    m28["ResolutionProducts（18）"]
    m29["VacuumData（28）"]
  end
  subgraph f9["ThetaLift.DescentPair"]
    m30["AuxiliaryPair（67）"]
    m31["ThetaLift（17）"]
    m32["VectorKernel（9）"]
  end
  subgraph f10["ThetaLift.PairLifts"]
    m33["CharacterLiftNorm（25）"]
    m34["CriticalCharacterPairLift（39）"]
    m35[["② PairLiftConjugateNorm（11）"]]
    m36["PairLiftGaloisEquivariance（1）"]
  end
  m0 --> m5
  m0 --> m6
  m2 --> m14
  m2 --> m21
  m3 --> m16
  m4 --> m2
  m5 --> m4
  m6 --> m2
  m6 --> m12
  m7 --> m2
  m8 --> m20
  m9 --> m10
  m10 --> m15
  m11 --> m20
  m12 --> m16
  m13 --> m8
  m14 --> m13
  m15 --> m8
  m16 --> m18
  m16 --> m20
  m17 --> m19
  m18 --> m17
  m20 --> m19
  m21 --> m16
  m22 --> m1
  m22 --> m11
  m22 --> m29
  m23 --> m11
  m23 --> m25
  m23 --> m27
  m24 --> m22
  m24 --> m23
  m25 --> m17
  m25 --> m26
  m26 --> m15
  m28 --> m10
  m28 --> m25
  m28 --> m27
  m29 --> m9
  m29 --> m18
  m29 --> m28
  m31 --> m32
  m32 --> m30
  m33 --> m0
  m33 --> m7
  m33 --> m29
  m33 --> m31
  m33 --> m34
  m34 --> m11
  m34 --> m25
  m34 --> m32
  m35 --> m3
  m35 --> m33
  m35 --> m36
  m36 --> m24
  m36 --> m34
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:185 | 21 | 365 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | ThetaLift.PairLifts.PairLiftConjugateNorm:95 | 24 | 309 |  |
| `pairLiftLogConstant_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:226 | 50 | 255 |  |
| `vacuumScale_ne_zero` | ThetaFunction.SpaceTheta.VacuumData:465 | 2 | 161 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.InfinitePlacePermutation:36 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldTower:220 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 506（定理 343、行数の合計 5860）、Lib の宣言 3198、New のモジュール 38。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m10["CyclotomicFrames（49）"]
    m11["FiniteImageTrace（5）"]
    m12["PrimeDecomposition（9）"]
    m13["PrimePartners（1）"]
    m14["QuadraticPrimeValuations（17）"]
    m15["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m16["FactorialValuation（1）"]
    m17["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting"]
    m20["FieldTower（29）"]
    m21["FieldsAndPlaces（21）"]
  end
  subgraph f4["Setting.CMConstants"]
    m18["CMCurve（3）"]
    m19["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m27["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m22["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m23["Exponent（52）"]
    m24["FrobeniusCongruence（15）"]
  end
  subgraph f8["ThetaFunction.General"]
    m25["CouplingNormalForm（22）"]
    m26["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m28["Periods（12）"]
    m29["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m30["JetLines（7）"]
    m31["ResolutionProducts（18）"]
    m32["VacuumData（32）"]
    m33["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m34(["⓪ NormalForm（14）"])
    m35["Resolution（14）"]
  end
  subgraph f12["YoungDiagram"]
    m36["ProductsOfMinors（2）"]
    m37["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m16
  m2 --> m36
  m3 --> m1
  m3 --> m2
  m3 --> m34
  m4 --> m0
  m4 --> m17
  m5 --> m37
  m6 --> m36
  m7 --> m3
  m7 --> m6
  m7 --> m27
  m9 --> m21
  m10 --> m11
  m10 --> m12
  m11 --> m15
  m12 --> m9
  m13 --> m21
  m15 --> m9
  m18 --> m20
  m19 --> m18
  m21 --> m20
  m22 --> m33
  m22 --> m35
  m23 --> m24
  m24 --> m14
  m27 --> m22
  m27 --> m34
  m28 --> m8
  m28 --> m12
  m28 --> m18
  m28 --> m29
  m29 --> m15
  m31 --> m11
  m31 --> m28
  m31 --> m30
  m32 --> m10
  m32 --> m19
  m32 --> m31
  m33 --> m32
  m34 --> m12
  m34 --> m13
  m34 --> m18
  m34 --> m23
  m34 --> m25
  m34 --> m26
  m34 --> m35
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 503 |  |
| `instNumberFieldE` | Setting.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.ThetaLift.Kernels.SchurJetGauge:190）

閉包：New の宣言 522（定理 357、行数の合計 6159）、Lib の宣言 3432、New のモジュール 43。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m10["CyclotomicFrames（49）"]
    m11["FiniteImageTrace（5）"]
    m12["PrimeDecomposition（9）"]
    m13["PrimePartners（1）"]
    m14["QuadraticPrimeValuations（17）"]
    m15["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m16["FactorialValuation（1）"]
    m17["ValuationRingRowOperations（7）"]
  end
  subgraph f3["Setting"]
    m20["FieldTower（29）"]
    m21["FieldsAndPlaces（21）"]
  end
  subgraph f4["Setting.CMConstants"]
    m18["CMCurve（3）"]
    m19["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m27["IntegralVacuum（1）"]
    m28["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m22["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m23["Exponent（52）"]
    m24["FrobeniusCongruence（15）"]
  end
  subgraph f8["ThetaFunction.General"]
    m25["CouplingNormalForm（22）"]
    m26["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m29["Periods（12）"]
    m30["VacuumRoot（2）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m31["JetLines（7）"]
    m32["ResolutionProducts（18）"]
    m33["StandardDataStability（8）"]
    m34["VacuumData（32）"]
    m35["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m36(["⓪ NormalForm（14）"])
    m37["Resolution（14）"]
  end
  subgraph f12["ThetaLift.Kernels"]
    m38["DiagonalWeight（2）"]
    m39["KernelGauge（2）"]
    m40[["③′ SchurJetGauge（3）"]]
  end
  subgraph f13["YoungDiagram"]
    m41["ProductsOfMinors（2）"]
    m42["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m16
  m2 --> m41
  m3 --> m1
  m3 --> m2
  m3 --> m36
  m4 --> m0
  m4 --> m17
  m5 --> m42
  m6 --> m41
  m7 --> m3
  m7 --> m6
  m7 --> m28
  m9 --> m21
  m10 --> m11
  m10 --> m12
  m11 --> m15
  m12 --> m9
  m13 --> m21
  m15 --> m9
  m18 --> m20
  m19 --> m18
  m21 --> m20
  m22 --> m35
  m22 --> m37
  m23 --> m24
  m24 --> m14
  m27 --> m33
  m28 --> m22
  m28 --> m36
  m29 --> m8
  m29 --> m12
  m29 --> m18
  m29 --> m30
  m30 --> m15
  m32 --> m11
  m32 --> m29
  m32 --> m31
  m33 --> m35
  m34 --> m10
  m34 --> m19
  m34 --> m32
  m35 --> m34
  m36 --> m12
  m36 --> m13
  m36 --> m18
  m36 --> m23
  m36 --> m25
  m36 --> m26
  m36 --> m37
  m38 --> m20
  m39 --> m21
  m40 --> m7
  m40 --> m27
  m40 --> m38
  m40 --> m39
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `mem_raises_predictedDivisibility_factorialLoss` | ThetaLift.Kernels.SchurJetGauge:168 | 21 | 518 |  |
| `Kernel.smul_mem_raises` | ThetaLift.Kernels.KernelGauge:43 | 19 | 25 |  |
| `instNumberFieldE` | Setting.FieldTower:166 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:342）

閉包：New の宣言 800（定理 580、行数の合計 8166）、Lib の宣言 3232、New のモジュール 46。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
    m10["CyclotomicFrames（64）"]
    m11["FiniteImageTrace（5）"]
    m12["LiftWeightsLevelsAndTwists（3）"]
    m13["PrimeDecomposition（10）"]
    m14["PrimePartners（2）"]
    m15["QuadraticPrimeValuations（17）"]
    m16["WeilData（25）"]
  end
  subgraph f2["NumberTheory.Size"]
    m17["LocalPrimeSums（2）"]
    m18["NearPairs（41）"]
    m19["PartnerWeightSums（5）"]
  end
  subgraph f3["Setting"]
    m20["AdmissibleData（57）"]
    m23["FieldTower（35）"]
    m24["FieldsAndPlaces（25）"]
    m25["Magnitudes（64）"]
    m26["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m21["CMCurve（3）"]
    m22["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m34["IntegralVacuum（2）"]
    m37["LeastValuation（3）"]
  end
  subgraph f6["ThetaFunction.CurveTheta"]
    m27["Exponent（52）"]
    m28["FrobeniusCongruence（15）"]
    m29["OneCurve（20）"]
  end
  subgraph f7["ThetaFunction.General"]
    m30["CoefficientMaxima（8）"]
    m31["Copies（20）"]
    m32["CouplingNormalForm（30）"]
    m33["LinearSubstitution（2）"]
  end
  subgraph f8["ThetaFunction.JetScale"]
    m35["Periods（16）"]
    m36["VacuumRoot（2）"]
  end
  subgraph f9["ThetaFunction.LeastValuation"]
    m38["CoefficientBounds（18）"]
    m39["Couplings（40）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m40["JetLines（6）"]
    m41["ResolutionProducts（18）"]
    m42["VacuumData（31）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m43(["⓪ NormalForm（14）"])
    m44["Resolution（17）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m45["UnitLinearForm（2）"]
  end
  m0 --> m1
  m0 --> m4
  m0 --> m17
  m1 --> m2
  m1 --> m3
  m2 --> m6
  m2 --> m18
  m2 --> m19
  m3 --> m5
  m3 --> m6
  m3 --> m34
  m4 --> m8
  m4 --> m45
  m6 --> m37
  m6 --> m41
  m8 --> m9
  m8 --> m25
  m9 --> m24
  m10 --> m11
  m10 --> m13
  m11 --> m16
  m12 --> m25
  m13 --> m9
  m14 --> m20
  m16 --> m9
  m17 --> m20
  m18 --> m12
  m18 --> m13
  m18 --> m14
  m18 --> m26
  m20 --> m22
  m20 --> m24
  m21 --> m23
  m22 --> m21
  m24 --> m23
  m25 --> m20
  m26 --> m20
  m27 --> m28
  m28 --> m15
  m29 --> m30
  m29 --> m33
  m34 --> m42
  m35 --> m7
  m35 --> m13
  m35 --> m21
  m35 --> m36
  m36 --> m16
  m37 --> m29
  m37 --> m39
  m38 --> m30
  m38 --> m31
  m38 --> m43
  m39 --> m38
  m41 --> m11
  m41 --> m35
  m41 --> m40
  m42 --> m10
  m42 --> m22
  m42 --> m41
  m43 --> m13
  m43 --> m14
  m43 --> m27
  m43 --> m32
  m43 --> m33
  m43 --> m44
  m45 --> m10
  m45 --> m35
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


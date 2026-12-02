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

閉包：New の宣言 254（定理 184、行数の合計 2840）、Lib の宣言 3220、New のモジュール 20。別の評価は使わない。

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
  subgraph f4["ThetaFunction"]
    m11["GaloisConjugation（2）"]
  end
  subgraph f5["ThetaFunction.Galois"]
    m9["ConjugateTranslates（9）"]
    m10["JetConjugationData（16）"]
  end
  subgraph f6["ThetaFunction.General"]
    m12["AdelicRepresentatives（7）"]
  end
  subgraph f7["ThetaFunction.JetScale"]
    m13["Periods（11）"]
  end
  subgraph f8["ThetaFunction.SpaceTheta"]
    m14["JetLines（7）"]
    m15["ResolutionProducts（18）"]
    m16["VacuumCombinations（1）"]
    m17["VacuumData（33）"]
  end
  subgraph f9["ThetaFunction.TightFrames"]
    m18["Basic（5）"]
    m19["ShortVectors（4）"]
  end
  m0 --> m11
  m0 --> m16
  m1 --> m8
  m2 --> m8
  m3 --> m1
  m4 --> m6
  m5 --> m7
  m6 --> m5
  m8 --> m7
  m9 --> m2
  m9 --> m12
  m9 --> m17
  m10 --> m2
  m10 --> m4
  m10 --> m13
  m10 --> m14
  m10 --> m19
  m11 --> m9
  m11 --> m10
  m13 --> m3
  m13 --> m5
  m15 --> m13
  m15 --> m14
  m16 --> m17
  m17 --> m6
  m17 --> m15
  m17 --> m18
  m18 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | 63 | 250 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | 38 | 27 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.HeckeValues.PairLiftConjugateNorm:277）

閉包：New の宣言 487（定理 310、行数の合計 5242）、Lib の宣言 5477、New のモジュール 35。別の評価は使わない。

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
  subgraph f5["ThetaFunction"]
    m21["GaloisConjugation（1）"]
  end
  subgraph f6["ThetaFunction.Galois"]
    m19["ConjugateTranslates（9）"]
    m20["JetConjugationData（6）"]
  end
  subgraph f7["ThetaFunction.General"]
    m22["AdelicRepresentatives（7）"]
  end
  subgraph f8["ThetaFunction.JetScale"]
    m23["Periods（11）"]
  end
  subgraph f9["ThetaFunction.SpaceTheta"]
    m24["JetLines（7）"]
    m25["ResolutionProducts（18）"]
    m26["VacuumData（27）"]
  end
  subgraph f10["ThetaFunction.TightFrames"]
    m27["Basic（5）"]
  end
  subgraph f11["ThetaLift"]
    m28["AuxiliaryPair（67）"]
  end
  subgraph f12["ThetaLift.HeckeValues"]
    m29["CharacterLiftNorm（25）"]
    m30["CriticalCharacterPairLift（39）"]
    m31[["② PairLiftConjugateNorm（11）"]]
    m32["PairLiftGaloisEquivariance（1）"]
  end
  subgraph f13["ThetaLift.Norms"]
    m33["AdjointThetaLift（17）"]
    m34["VectorKernel（9）"]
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
  m19 --> m8
  m19 --> m22
  m19 --> m26
  m20 --> m8
  m20 --> m23
  m20 --> m24
  m21 --> m19
  m21 --> m20
  m23 --> m12
  m23 --> m14
  m25 --> m23
  m25 --> m24
  m26 --> m15
  m26 --> m25
  m26 --> m27
  m27 --> m23
  m29 --> m0
  m29 --> m6
  m29 --> m26
  m29 --> m30
  m29 --> m33
  m30 --> m8
  m30 --> m23
  m30 --> m34
  m31 --> m2
  m31 --> m29
  m31 --> m32
  m32 --> m21
  m32 --> m30
  m33 --> m34
  m34 --> m28
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.HeckeValues.PairLiftConjugateNorm:185 | 21 | 364 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | ThetaLift.HeckeValues.PairLiftConjugateNorm:95 | 24 | 308 |  |
| `pairLiftLogConstant_spec` | ThetaLift.HeckeValues.PairLiftConjugateNorm:226 | 50 | 255 |  |
| `vacuumScale_ne_zero` | ThetaFunction.SpaceTheta.VacuumData:452 | 2 | 160 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.InfinitePlacePermutation:36 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldTower:218 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）

閉包：New の宣言 505（定理 342、行数の合計 5848）、Lib の宣言 3206、New のモジュール 36。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
  subgraph f5["ThetaFunction"]
    m24["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m18["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m19["Exponent（61）"]
    m20["FrobeniusCongruence（23）"]
  end
  subgraph f8["ThetaFunction.General"]
    m21["AdelicRepresentatives（7）"]
    m22["CouplingNormalForm（22）"]
    m23["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m25["Periods（17）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m26["JetLines（7）"]
    m27["ResolutionProducts（18）"]
    m28["VacuumData（31）"]
    m29["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m30(["⓪ NormalForm（14）"])
    m31["Resolution（14）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m32["Basic（5）"]
    m33["ShortVectors（44）"]
  end
  subgraph f13["YoungDiagram"]
    m34["ProductsOfMinors（2）"]
    m35["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m12
  m2 --> m34
  m3 --> m1
  m3 --> m2
  m3 --> m30
  m4 --> m0
  m4 --> m13
  m5 --> m35
  m6 --> m34
  m7 --> m3
  m7 --> m6
  m7 --> m24
  m8 --> m17
  m9 --> m8
  m10 --> m17
  m11 --> m8
  m14 --> m16
  m15 --> m14
  m17 --> m16
  m18 --> m29
  m18 --> m31
  m18 --> m33
  m19 --> m20
  m24 --> m18
  m24 --> m30
  m25 --> m9
  m25 --> m11
  m25 --> m14
  m25 --> m21
  m27 --> m25
  m27 --> m26
  m28 --> m15
  m28 --> m27
  m28 --> m32
  m29 --> m28
  m30 --> m9
  m30 --> m10
  m30 --> m14
  m30 --> m19
  m30 --> m22
  m30 --> m23
  m30 --> m31
  m32 --> m25
  m33 --> m32
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 44 | 502 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.ThetaLift.Kernels.SchurJetGauge:190）

閉包：New の宣言 521（定理 356、行数の合計 6147）、Lib の宣言 3439、New のモジュール 41。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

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
  subgraph f5["ThetaFunction"]
    m24["IntegralVacuum（1）"]
    m25["JetNormalForm（3）"]
  end
  subgraph f6["ThetaFunction.Bridge"]
    m18["StandardDataProducts（35）"]
  end
  subgraph f7["ThetaFunction.CurveTheta"]
    m19["Exponent（61）"]
    m20["FrobeniusCongruence（23）"]
  end
  subgraph f8["ThetaFunction.General"]
    m21["AdelicRepresentatives（7）"]
    m22["CouplingNormalForm（22）"]
    m23["LinearSubstitution（2）"]
  end
  subgraph f9["ThetaFunction.JetScale"]
    m26["Periods（17）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m27["JetLines（7）"]
    m28["ResolutionProducts（18）"]
    m29["StandardDataStability（8）"]
    m30["VacuumData（31）"]
    m31["VacuumLattice（1）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m32(["⓪ NormalForm（14）"])
    m33["Resolution（14）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m34["Basic（5）"]
    m35["ShortVectors（44）"]
  end
  subgraph f13["ThetaLift.Kernels"]
    m36["DiagonalWeight（2）"]
    m37["KernelGauge（2）"]
    m38[["③′ SchurJetGauge（3）"]]
  end
  subgraph f14["YoungDiagram"]
    m39["ProductsOfMinors（2）"]
    m40["TruncatedDiagramCounts（5）"]
  end
  m0 --> m5
  m1 --> m5
  m2 --> m4
  m2 --> m12
  m2 --> m39
  m3 --> m1
  m3 --> m2
  m3 --> m32
  m4 --> m0
  m4 --> m13
  m5 --> m40
  m6 --> m39
  m7 --> m3
  m7 --> m6
  m7 --> m25
  m8 --> m17
  m9 --> m8
  m10 --> m17
  m11 --> m8
  m14 --> m16
  m15 --> m14
  m17 --> m16
  m18 --> m31
  m18 --> m33
  m18 --> m35
  m19 --> m20
  m24 --> m29
  m25 --> m18
  m25 --> m32
  m26 --> m9
  m26 --> m11
  m26 --> m14
  m26 --> m21
  m28 --> m26
  m28 --> m27
  m29 --> m31
  m30 --> m15
  m30 --> m28
  m30 --> m34
  m31 --> m30
  m32 --> m9
  m32 --> m10
  m32 --> m14
  m32 --> m19
  m32 --> m22
  m32 --> m23
  m32 --> m33
  m34 --> m26
  m35 --> m34
  m36 --> m16
  m37 --> m17
  m38 --> m7
  m38 --> m24
  m38 --> m36
  m38 --> m37
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `mem_raises_predictedDivisibility_factorialLoss` | ThetaLift.Kernels.SchurJetGauge:168 | 21 | 517 |  |
| `Kernel.smul_mem_raises` | ThetaLift.Kernels.KernelGauge:43 | 19 | 25 |  |
| `instNumberFieldE` | Setting.FieldTower:164 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | 6 | 6 | ⓪ |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | 10 | 5 |  |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:342）

閉包：New の宣言 797（定理 577、行数の合計 8143）、Lib の宣言 3233、New のモジュール 42。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ AdmissibleData（21）"]]
    m1["BoundAttained（2）"]
    m2["GeneralCases（14）"]
    m3["IndicatorValuations（10）"]
    m4["PowerSeriesCopies（5）"]
    m5["ResolutionForms（17）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m6["ChosenPlaces（4）"]
    m7["CyclotomicDifferent（39）"]
    m8["LiftWeightsLevelsAndTwists（3）"]
    m9["PrimeDecomposition（10）"]
    m10["PrimePartners（2）"]
    m11["WeilData（27）"]
  end
  subgraph f2["NumberTheory.Size"]
    m12["LocalPrimeSums（2）"]
    m13["NearPairs（41）"]
    m14["PartnerWeightSums（5）"]
  end
  subgraph f3["Setting"]
    m15["AdmissibleData（57）"]
    m18["FieldTower（35）"]
    m19["FieldsAndPlaces（25）"]
    m20["Magnitudes（64）"]
    m21["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m16["CMCurve（3）"]
    m17["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction"]
    m30["IntegralVacuum（2）"]
    m32["LeastValuation（3）"]
  end
  subgraph f6["ThetaFunction.CurveTheta"]
    m22["Exponent（61）"]
    m23["FrobeniusCongruence（23）"]
    m24["OneCurve（20）"]
  end
  subgraph f7["ThetaFunction.General"]
    m25["AdelicRepresentatives（4）"]
    m26["CoefficientMaxima（8）"]
    m27["Copies（20）"]
    m28["CouplingNormalForm（30）"]
    m29["LinearSubstitution（2）"]
  end
  subgraph f8["ThetaFunction.JetScale"]
    m31["Periods（21）"]
  end
  subgraph f9["ThetaFunction.LeastValuation"]
    m33["CoefficientBounds（18）"]
    m34["Couplings（40）"]
  end
  subgraph f10["ThetaFunction.SpaceTheta"]
    m35["JetLines（6）"]
    m36["ResolutionProducts（18）"]
    m37["VacuumData（30）"]
  end
  subgraph f11["ThetaFunction.ThetaProducts"]
    m38(["⓪ NormalForm（14）"])
    m39["Resolution（13）"]
  end
  subgraph f12["ThetaFunction.TightFrames"]
    m40["Basic（5）"]
    m41["ShortVectors（70）"]
  end
  m0 --> m1
  m0 --> m12
  m0 --> m41
  m1 --> m2
  m1 --> m3
  m2 --> m5
  m2 --> m13
  m2 --> m14
  m3 --> m4
  m3 --> m5
  m3 --> m30
  m5 --> m32
  m5 --> m36
  m6 --> m7
  m6 --> m20
  m7 --> m19
  m8 --> m20
  m9 --> m7
  m10 --> m15
  m11 --> m7
  m12 --> m15
  m13 --> m8
  m13 --> m9
  m13 --> m10
  m13 --> m21
  m15 --> m17
  m15 --> m19
  m16 --> m18
  m17 --> m16
  m19 --> m18
  m20 --> m15
  m21 --> m15
  m22 --> m23
  m24 --> m26
  m24 --> m29
  m30 --> m37
  m31 --> m9
  m31 --> m11
  m31 --> m16
  m31 --> m25
  m32 --> m24
  m32 --> m34
  m33 --> m26
  m33 --> m27
  m33 --> m38
  m34 --> m33
  m36 --> m31
  m36 --> m35
  m37 --> m17
  m37 --> m36
  m37 --> m40
  m38 --> m9
  m38 --> m10
  m38 --> m22
  m38 --> m28
  m38 --> m29
  m38 --> m39
  m40 --> m31
  m41 --> m6
  m41 --> m40
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:307 | 34 | 780 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:39 | 7 | 147 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:271 | 35 | 133 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |


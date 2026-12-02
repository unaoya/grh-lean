## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.FormalGroup.ThetaProducts:443）

閉包：New の宣言 188（定理 132、行数の合計 1999）、Lib の宣言 892、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Fields"]
    m0["PrimeDecomposition（22）"]
  end
  subgraph f1["Setting"]
    m2["FieldsAndPlaces（43）"]
  end
  subgraph f2["Setting.CMConstants"]
    m1["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.FormalGroup"]
    m3["Exponent（61）"]
    m4["FrobeniusCongruence（23）"]
    m5["NormalForm（9）"]
    m6["Resolution（12）"]
    m7[["⓪ ThetaProducts（17）"]]
  end
  m0 --> m2
  m1 --> m2
  m3 --> m4
  m7 --> m0
  m7 --> m1
  m7 --> m3
  m7 --> m5
  m7 --> m6
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.FormalGroup.ThetaProducts:247 | 34 | 86 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.FormalGroup.Exponent:845 | 45 | 83 |  |
| `norm_daggerForms_le_one` | ThetaFunction.FormalGroup.ThetaProducts:238 | 8 | 29 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.FormalGroup.NormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.FormalGroup.ThetaProducts:408 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:115 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.FormalGroup.ThetaProducts:302 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.FormalGroup.ThetaProducts:381 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Kernels.GaloisJetBounds:882）

閉包：New の宣言 245（定理 174、行数の合計 2727）、Lib の宣言 3221、New のモジュール 11。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Kernels"]
    m0[["① GaloisJetBounds（35）"]]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["PrimeDecomposition（41）"]
    m2["WeilData（27）"]
  end
  subgraph f2["Setting"]
    m3["AdmissibleData（1）"]
    m6["FieldsAndPlaces（48）"]
  end
  subgraph f3["Setting.CMConstants"]
    m4["CMCurve（3）"]
    m5["VacuumCMConstants（2）"]
  end
  subgraph f4["ThetaFunction.Vacuum"]
    m7["AdelicRepresentatives（6）"]
    m8["IntegralVacuum（39）"]
    m9["ShortVectors（4）"]
    m10["TightFrames（39）"]
  end
  m0 --> m3
  m0 --> m8
  m0 --> m9
  m1 --> m6
  m2 --> m1
  m3 --> m5
  m4 --> m6
  m5 --> m4
  m8 --> m5
  m8 --> m7
  m8 --> m10
  m10 --> m2
  m10 --> m4
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Kernels.GaloisJetBounds:747 | 57 | 241 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Kernels.GaloisJetBounds:846 | 35 | 27 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:403）

閉包：New の宣言 476（定理 299、行数の合計 5141）、Lib の宣言 5477、New のモジュール 26。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["JetEstimates.HeckeValues"]
    m1[["② AlgebraicPartJetBounds（11）"]]
    m2["PairLiftGaloisEquivariance（1）"]
  end
  subgraph f2["JetEstimates.Kernels"]
    m3["GaloisJetBounds（9）"]
  end
  subgraph f3["NumberTheory.Fields"]
    m4["ChosenPlaces（11）"]
    m9["CriticalPairs（11）"]
    m10["LiftWeightsLevelsAndTwists（13）"]
    m11["PrimeDecomposition（60）"]
    m12["WeilData（29）"]
  end
  subgraph f4["NumberTheory.Fields.ChosenPlaces"]
    m5["ArchimedeanGeneratorNorm（1）"]
    m6["ChosenPlaceFamily（2）"]
    m7["ChosenResidueGroupOrders（3）"]
    m8["TwistConductorPlaces（1）"]
  end
  subgraph f5["Setting"]
    m13["AdmissibleData（27）"]
    m16["FieldsAndPlaces（57）"]
    m17["Magnitudes（1）"]
  end
  subgraph f6["Setting.CMConstants"]
    m14["CMCurve（3）"]
    m15["VacuumCMConstants（2）"]
  end
  subgraph f7["ThetaFunction.Vacuum"]
    m18["AdelicRepresentatives（6）"]
    m19["IntegralVacuum（33）"]
    m20["TightFrames（39）"]
  end
  subgraph f8["ThetaLift"]
    m21["AuxiliaryPair（67）"]
  end
  subgraph f9["ThetaLift.HeckeValues"]
    m22["CharacterLiftNorm（23）"]
    m23["CriticalCharacterPairLift（39）"]
  end
  subgraph f10["ThetaLift.Norms"]
    m24["AdjointThetaLift（17）"]
    m25["VectorKernel（9）"]
  end
  m0 --> m7
  m0 --> m8
  m1 --> m2
  m1 --> m5
  m1 --> m22
  m2 --> m3
  m2 --> m23
  m3 --> m19
  m4 --> m12
  m4 --> m17
  m5 --> m13
  m6 --> m4
  m7 --> m6
  m8 --> m4
  m8 --> m10
  m9 --> m4
  m10 --> m13
  m11 --> m16
  m12 --> m11
  m13 --> m15
  m14 --> m16
  m15 --> m14
  m17 --> m13
  m19 --> m15
  m19 --> m18
  m19 --> m20
  m20 --> m12
  m20 --> m14
  m22 --> m0
  m22 --> m9
  m22 --> m19
  m22 --> m23
  m22 --> m24
  m23 --> m20
  m23 --> m25
  m24 --> m25
  m25 --> m21
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:311 | 21 | 355 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:221 | 24 | 301 |  |
| `pairLiftLogConstant_spec` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:352 | 50 | 254 |  |
| `vacuumScale_ne_zero` | ThetaFunction.Vacuum.IntegralVacuum:450 | 2 | 155 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.PrimeDecomposition:59 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldsAndPlaces:253 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.JetEstimates.Vacuum.Divisibility:212）

閉包：New の宣言 490（定理 328、行数の合計 5698）、Lib の宣言 3136、New のモジュール 20。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["MinorJetDivisibility（31）"]
    m1["NullFrames（38）"]
  end
  subgraph f1["JetEstimates.Vacuum"]
    m2[["③ Divisibility（4）"]]
  end
  subgraph f2["NumberTheory.Fields"]
    m3["PrimeDecomposition（36）"]
    m4["WeilData（26）"]
  end
  subgraph f3["Setting"]
    m7["FieldsAndPlaces（50）"]
  end
  subgraph f4["Setting.CMConstants"]
    m5["CMCurve（3）"]
    m6["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.FormalGroup"]
    m8["Exponent（61）"]
    m9["FrobeniusCongruence（23）"]
    m10["NormalForm（22）"]
    m11["Resolution（14）"]
    m12(["⓪ ThetaProducts（17）"])
  end
  subgraph f6["ThetaFunction.Vacuum"]
    m13["AdelicRepresentatives（6）"]
    m14["IntegralVacuum（28）"]
    m15["IntegralVacuumLattice（1）"]
    m16["ShortVectors（44）"]
    m17["StandardDataProducts（34）"]
    m18["TightFrames（44）"]
  end
  subgraph f7["YoungDiagram"]
    m19["TruncatedDiagramCounts（6）"]
  end
  m0 --> m1
  m0 --> m12
  m0 --> m19
  m2 --> m0
  m2 --> m17
  m3 --> m7
  m4 --> m3
  m5 --> m7
  m6 --> m5
  m8 --> m9
  m12 --> m3
  m12 --> m5
  m12 --> m8
  m12 --> m10
  m12 --> m11
  m14 --> m6
  m14 --> m18
  m15 --> m14
  m16 --> m18
  m17 --> m11
  m17 --> m15
  m17 --> m16
  m18 --> m4
  m18 --> m5
  m18 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `hasNormalForm_jetSeries_atRoot` | JetEstimates.Vacuum.Divisibility:169 | 39 | 411 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | JetEstimates.Divisibility.MinorJetDivisibility:663 | 28 | 127 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 | ⓪ |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.JetEstimates.Kernels.ThetaLiftGauge:286）

閉包：New の宣言 510（定理 346、行数の合計 6125）、Lib の宣言 3449、New のモジュール 24。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`、③ `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["MinorJetDivisibility（34）"]
    m1["NullFrames（38）"]
  end
  subgraph f1["JetEstimates.Kernels"]
    m2[["③′ ThetaLiftGauge（7）"]]
  end
  subgraph f2["JetEstimates.Vacuum"]
    m3(["③ Divisibility（4）"])
    m4["IntegralJetsAndStandardData（6）"]
  end
  subgraph f3["NumberTheory.Fields"]
    m5["PrimeDecomposition（36）"]
    m6["WeilData（26）"]
  end
  subgraph f4["Setting"]
    m9["FieldsAndPlaces（50）"]
  end
  subgraph f5["Setting.CMConstants"]
    m7["CMCurve（3）"]
    m8["VacuumCMConstants（2）"]
  end
  subgraph f6["ThetaFunction.FormalGroup"]
    m10["Exponent（61）"]
    m11["FrobeniusCongruence（23）"]
    m12["NormalForm（22）"]
    m13["Resolution（14）"]
    m14(["⓪ ThetaProducts（17）"])
  end
  subgraph f7["ThetaFunction.Vacuum"]
    m15["AdelicRepresentatives（6）"]
    m16["IntegralVacuum（28）"]
    m17["IntegralVacuumLattice（1）"]
    m18["ShortVectors（44）"]
    m19["StandardDataProducts（34）"]
    m20["TightFrames（44）"]
  end
  subgraph f8["ThetaLift"]
    m21["AdmissibleTranslateCombinations（2）"]
  end
  subgraph f9["ThetaLift.Chain"]
    m22["KernelGauge（2）"]
  end
  subgraph f10["YoungDiagram"]
    m23["TruncatedDiagramCounts（6）"]
  end
  m0 --> m1
  m0 --> m14
  m0 --> m23
  m2 --> m3
  m2 --> m4
  m2 --> m22
  m3 --> m0
  m3 --> m19
  m4 --> m17
  m4 --> m21
  m5 --> m9
  m6 --> m5
  m7 --> m9
  m8 --> m7
  m10 --> m11
  m14 --> m5
  m14 --> m7
  m14 --> m10
  m14 --> m12
  m14 --> m13
  m16 --> m8
  m16 --> m20
  m17 --> m16
  m18 --> m20
  m19 --> m13
  m19 --> m17
  m19 --> m18
  m20 --> m6
  m20 --> m7
  m20 --> m15
  m22 --> m9
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_jetSeries_le` | JetEstimates.Vacuum.Divisibility:212 | 30 | 490 | ③ |
| `omega_mem_raises_of_jet_minorProd_le` | JetEstimates.Kernels.ThetaLiftGauge:205 | 40 | 174 |  |
| `diagonalWeight_one` | JetEstimates.Kernels.ThetaLiftGauge:94 | 4 | 11 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 | ⓪、③ |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.BoundAttained:440）

閉包：New の宣言 766（定理 561、行数の合計 8093）、Lib の宣言 3233、New のモジュール 27。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ BoundAttained（20）"]]
    m1["Cases（36）"]
    m2["Couplings（41）"]
    m3["LeastValuation（40）"]
    m4["NearPairs（44）"]
    m5["OneCurve（28）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m6["ChosenPlaces（5）"]
    m7["LiftWeightsLevelsAndTwists（3）"]
    m8["PrimeDecomposition（45）"]
    m9["WeilData（26）"]
  end
  subgraph f2["NumberTheory.Size"]
    m10["LocalPrimeSums（2）"]
    m11["PrimeLossBounds（1）"]
  end
  subgraph f3["Setting"]
    m12["AdmissibleData（57）"]
    m15["FieldsAndPlaces（60）"]
    m16["Magnitudes（60）"]
    m17["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m13["CMCurve（3）"]
    m14["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.FormalGroup"]
    m18["Exponent（61）"]
    m19["FrobeniusCongruence（23）"]
    m20["NormalForm（30）"]
    m21["Resolution（12）"]
    m22(["⓪ ThetaProducts（17）"])
  end
  subgraph f6["ThetaFunction.Vacuum"]
    m23["AdelicRepresentatives（4）"]
    m24["IntegralVacuum（28）"]
    m25["ShortVectors（70）"]
    m26["TightFrames（47）"]
  end
  m0 --> m1
  m0 --> m24
  m0 --> m25
  m1 --> m2
  m1 --> m4
  m1 --> m26
  m2 --> m3
  m3 --> m5
  m4 --> m7
  m4 --> m10
  m4 --> m11
  m4 --> m17
  m4 --> m22
  m5 --> m22
  m6 --> m8
  m6 --> m16
  m7 --> m16
  m8 --> m15
  m9 --> m8
  m10 --> m12
  m11 --> m12
  m12 --> m14
  m13 --> m15
  m14 --> m13
  m16 --> m12
  m17 --> m12
  m18 --> m19
  m22 --> m8
  m22 --> m13
  m22 --> m18
  m22 --> m20
  m22 --> m21
  m24 --> m14
  m24 --> m26
  m25 --> m6
  m25 --> m26
  m26 --> m9
  m26 --> m13
  m26 --> m23
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | JetEstimates.Sharpness.Cases:671 | 18 | 572 |  |
| `norm_map_mul_intVacuum_le` | JetEstimates.Sharpness.BoundAttained:386 | 45 | 275 |  |
| `levelFrame_spec` | ThetaFunction.Vacuum.ShortVectors:894 | 29 | 270 |  |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.BoundAttained:329 | 56 | 210 |  |
| `weight_add_x_pow_le_two_mul_b` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:77 | 4 | 102 |  |
| `lossProduct_ne_zero` | JetEstimates.Sharpness.NearPairs:274 | 1 | 53 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | JetEstimates.Sharpness.BoundAttained:123 | 7 | 1 |  |


## grh

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:856）

閉包：New の宣言 225（定理 173、行数の合計 2577）、Lib の宣言 2967、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["PrimeDecomposition（40）"]
    m1["WeilData（25）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m2["IntegralVacuum（36）"]
    m3["ShortVectors（2）"]
    m4["TightFrames（42）"]
  end
  subgraph f2["Reduction.Data"]
    m5["AdmissibleData（1）"]
    m6["FieldsAndPlaces（46）"]
  end
  subgraph f3["UpperBound.Kernels"]
    m7[["① JetConjugatesAndBounds（33）"]]
  end
  m0 --> m6
  m1 --> m0
  m2 --> m4
  m4 --> m1
  m5 --> m2
  m7 --> m3
  m7 --> m5
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:722 | 56 | 221 |  |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:820 | 35 | 27 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:196 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSize:330）

閉包：New の宣言 448（定理 296、行数の合計 4890）、Lib の宣言 5108、New のモジュール 20。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["ChosenPlaces（18）"]
    m1["PrimeDecomposition（59）"]
    m2["WeilData（27）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m3["IntegralVacuum（32）"]
    m4["TightFrames（42）"]
  end
  subgraph f2["Determinant.Norms"]
    m5["AdjointThetaLift（17）"]
    m6["VectorKernel（9）"]
  end
  subgraph f3["OneLift.HeckeValues"]
    m7[["② AlgebraicPartSize（5）"]]
    m8["CharacterLift（39）"]
    m9["CharacterLiftNorm（24）"]
  end
  subgraph f4["Reduction.Data"]
    m10["AdmissibleData（26）"]
    m11["FieldsAndPlaces（55）"]
    m12["LevelAndTwists（13）"]
    m13["Magnitudes（1）"]
  end
  subgraph f5["UpperBound.Kernels"]
    m14["JetConjugatesAndBounds（7）"]
  end
  subgraph f6["UpperBound.Objects"]
    m15["AuxiliaryPair（66）"]
    m16["LabelsAndIndexTypes（2）"]
    m17["LiftChains（3）"]
    m18["Rows（2）"]
  end
  subgraph f7["UpperBound.Size"]
    m19["Estimates（1）"]
  end
  m0 --> m13
  m1 --> m11
  m2 --> m1
  m3 --> m4
  m4 --> m2
  m5 --> m6
  m6 --> m15
  m7 --> m9
  m7 --> m19
  m8 --> m6
  m8 --> m14
  m9 --> m5
  m9 --> m8
  m9 --> m18
  m10 --> m3
  m12 --> m10
  m13 --> m10
  m14 --> m3
  m16 --> m0
  m17 --> m16
  m18 --> m12
  m18 --> m17
  m19 --> m10
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:212 | 66 | 341 |  |
| `exists_log_norm_inner_trivialLift_eq` | OneLift.HeckeValues.AlgebraicPartSize:279 | 50 | 300 |  |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:188 | 23 | 289 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:235 | 1 | 153 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:181 | 1 | 153 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:181 | 1 | 151 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:355 | 2 | 146 |  |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:449 | 4 | 15 |  |

### ③a 正規形（フロベニウス合同）：`exists_hasNormalForm`（New.Derivatives.FormalGroup.ThetaProducts:435）

閉包：New の宣言 161（定理 125、行数の合計 1847）、Lib の宣言 831、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（9）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["PrimeDecomposition（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m2["Exponent（40）"]
    m3["FrobeniusCongruence（20）"]
    m4["Resolution（9）"]
    m5[["③a ThetaProducts（17）"]]
  end
  subgraph f3["Derivatives.Vacuum"]
    m6["TightFrames（1）"]
  end
  subgraph f4["Reduction.Data"]
    m7["FieldsAndPlaces（43）"]
  end
  m1 --> m7
  m2 --> m3
  m5 --> m0
  m5 --> m1
  m5 --> m2
  m5 --> m4
  m5 --> m6
  m6 --> m7
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:239 | 34 | 83 |  |
| `CMLattice.exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:693 | 55 | 59 |  |
| `norm_daggerForms_le_one` | Derivatives.FormalGroup.ThetaProducts:230 | 8 | 29 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:196 | 1 | 9 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:400 | 30 | 8 |  |
| `HasNormalForm.of_dvd_sub` | Derivatives.Divisibility.NormalForm:140 | 25 | 8 |  |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:294 | 53 | 6 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:110 | 21 | 5 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:373 | 26 | 5 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:82 | 6 | 4 |  |

### ③b jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:198）

閉包：New の宣言 414（定理 312、行数の合計 5181）、Lib の宣言 2895、New のモジュール 16。証明の中で使う別の評価：③a `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（37）"]
    m1["NormalForm（18）"]
    m2["NullFrames（32）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（40）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["③a ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9[["③b Divisibility（3）"]]
    m10["IntegralVacuum（28）"]
    m11["JetIntegrality（1）"]
    m12["ShortVectors（30）"]
    m13["StandardDataProducts（26）"]
    m14["TightFrames（46）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（49）"]
  end
  m0 --> m2
  m0 --> m8
  m3 --> m15
  m4 --> m3
  m5 --> m6
  m8 --> m1
  m8 --> m5
  m8 --> m7
  m8 --> m14
  m9 --> m0
  m9 --> m13
  m10 --> m14
  m11 --> m10
  m12 --> m14
  m13 --> m7
  m13 --> m11
  m13 --> m12
  m14 --> m4
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:156 | 38 | 341 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:690 | 28 | 117 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:196 | 1 | 9 | ③a |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:82 | 6 | 4 | ③a |

### ③c 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.UpperBound.Kernels.ThetaLiftGauge:327）

閉包：New の宣言 434（定理 330、行数の合計 5606）、Lib の宣言 3198、New のモジュール 18。証明の中で使う別の評価：③a `exists_hasNormalForm`、③b `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（40）"]
    m1["NormalForm（18）"]
    m2["NullFrames（32）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（40）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["③a ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9(["③b Divisibility（3）"])
    m10["IntegralVacuum（28）"]
    m11["JetIntegrality（7）"]
    m12["ShortVectors（30）"]
    m13["StandardDataProducts（26）"]
    m14["TightFrames（46）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（49）"]
  end
  subgraph f5["UpperBound.Kernels"]
    m16[["③c ThetaLiftGauge（9）"]]
  end
  subgraph f6["UpperBound.Seesaw"]
    m17["AdmissibleCombinations（2）"]
  end
  m0 --> m2
  m0 --> m8
  m3 --> m15
  m4 --> m3
  m5 --> m6
  m8 --> m1
  m8 --> m5
  m8 --> m7
  m8 --> m14
  m9 --> m0
  m9 --> m13
  m10 --> m14
  m11 --> m10
  m11 --> m17
  m12 --> m14
  m13 --> m7
  m13 --> m11
  m13 --> m12
  m14 --> m4
  m16 --> m9
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:198 | 29 | 414 | ③b |
| `omega_mem_raises_of_jet_minorProd_le` | UpperBound.Kernels.ThetaLiftGauge:245 | 42 | 164 |  |
| `diagonalWeight_one` | UpperBound.Kernels.ThetaLiftGauge:134 | 4 | 11 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:196 | 1 | 9 | ③a、③b |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:82 | 6 | 4 | ③a、③b |

### ④ 付値 ≤ s_fin（鋭さ）：`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:371）

閉包：New の宣言 676（定理 541、行数の合計 7373）、Lib の宣言 2989、New のモジュール 23。証明の中で使う別の評価：③a `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（26）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["ChosenPlaces（4）"]
    m2["PrimeDecomposition（44）"]
    m3["WeilData（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m4["Exponent（40）"]
    m5["FrobeniusCongruence（20）"]
    m6["Resolution（9）"]
    m7(["③a ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Sharpness"]
    m8[["④ BoundAttained（14）"]]
    m9["Cases（36）"]
    m10["Couplings（33）"]
    m11["LeastValuation（36）"]
    m12["NearPairs（45）"]
    m13["OneCurve（20）"]
  end
  subgraph f4["Derivatives.Vacuum"]
    m14["IntegralVacuum（30）"]
    m15["ShortVectors（47）"]
    m16["TightFrames（48）"]
  end
  subgraph f5["Reduction.Data"]
    m17["AdmissibleData（56）"]
    m18["FieldsAndPlaces（59）"]
    m19["LevelAndTwists（3）"]
    m20["Magnitudes（64）"]
    m21["Sizes（1）"]
  end
  subgraph f6["UpperBound.Size"]
    m22["ShortColumns（2）"]
  end
  m1 --> m20
  m2 --> m18
  m3 --> m2
  m4 --> m5
  m7 --> m0
  m7 --> m4
  m7 --> m6
  m7 --> m16
  m8 --> m9
  m8 --> m15
  m9 --> m10
  m9 --> m12
  m10 --> m11
  m11 --> m13
  m12 --> m7
  m12 --> m19
  m12 --> m21
  m12 --> m22
  m13 --> m7
  m14 --> m16
  m15 --> m1
  m16 --> m3
  m17 --> m14
  m19 --> m20
  m20 --> m17
  m21 --> m17
  m22 --> m17
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:669 | 18 | 570 |  |
| `exists_isTightFrame` | Derivatives.Vacuum.ShortVectors:780 | 26 | 286 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:323 | 45 | 267 |  |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:72 | 4 | 206 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:272 | 50 | 187 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:237 | 1 | 156 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:235 | 1 | 153 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:181 | 1 | 153 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:181 | 1 | 151 |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:426 | 9 | 149 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:196 | 1 | 9 | ③a |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:118 | 7 | 1 |  |


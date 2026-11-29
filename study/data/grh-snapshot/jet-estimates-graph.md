## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`exists_hasNormalForm`（New.Derivatives.FormalGroup.ThetaProducts:439）

閉包：New の宣言 172（定理 128、行数の合計 1904）、Lib の宣言 831、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（9）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["PrimeDecomposition（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m2["Exponent（51）"]
    m3["FrobeniusCongruence（20）"]
    m4["Resolution（9）"]
    m5[["⓪ ThetaProducts（17）"]]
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
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:243 | 34 | 83 |  |
| `CMLattice.exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:766 | 54 | 70 |  |
| `norm_daggerForms_le_one` | Derivatives.FormalGroup.ThetaProducts:234 | 8 | 29 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | 30 | 8 |  |
| `HasNormalForm.of_dvd_sub` | Derivatives.Divisibility.NormalForm:143 | 25 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:114 | 21 | 7 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:377 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:865）

閉包：New の宣言 235（定理 173、行数の合計 2643）、Lib の宣言 2967、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["PrimeDecomposition（39）"]
    m1["WeilData（28）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m2["IntegralVacuum（39）"]
    m3["ShortVectors（4）"]
    m4["TightFrames（43）"]
  end
  subgraph f2["Reduction.Data"]
    m5["AdmissibleData（1）"]
    m6["FieldsAndPlaces（47）"]
  end
  subgraph f3["UpperBound.Kernels"]
    m7[["① JetConjugatesAndBounds（34）"]]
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
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:730 | 57 | 231 |  |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:829 | 35 | 27 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSize:362）

閉包：New の宣言 459（定理 295、行数の合計 4974）、Lib の宣言 5108、New のモジュール 20。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["ChosenPlaces（19）"]
    m1["PrimeDecomposition（58）"]
    m2["WeilData（30）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m3["IntegralVacuum（33）"]
    m4["TightFrames（43）"]
  end
  subgraph f2["Determinant.Norms"]
    m5["AdjointThetaLift（17）"]
    m6["VectorKernel（9）"]
  end
  subgraph f3["OneLift.HeckeValues"]
    m7[["② AlgebraicPartSize（9）"]]
    m8["CharacterLift（39）"]
    m9["CharacterLiftNorm（24）"]
  end
  subgraph f4["Reduction.Data"]
    m10["AdmissibleData（27）"]
    m11["FieldsAndPlaces（56）"]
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
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | 67 | 341 |  |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:200 | 23 | 297 |  |
| `trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:314 | 47 | 250 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:365 | 2 | 152 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:247 | 1 | 50 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 48 |  |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:472 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:202）

閉包：New の宣言 455（定理 319、行数の合計 5401）、Lib の宣言 2893、New のモジュール 16。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（37）"]
    m1["NormalForm（22）"]
    m2["NullFrames（33）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（25）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（51）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9[["③ Divisibility（3）"]]
    m10["IntegralVacuum（29）"]
    m11["JetIntegrality（1）"]
    m12["ShortVectors（44）"]
    m13["StandardDataProducts（31）"]
    m14["TightFrames（47）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（50）"]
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
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:160 | 38 | 381 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:694 | 28 | 122 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 | ⓪ |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.UpperBound.Kernels.ThetaLiftGauge:331）

閉包：New の宣言 475（定理 337、行数の合計 5826）、Lib の宣言 3196、New のモジュール 18。証明の中で使う別の評価：⓪ `exists_hasNormalForm`、③ `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（40）"]
    m1["NormalForm（22）"]
    m2["NullFrames（33）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（25）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（51）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9(["③ Divisibility（3）"])
    m10["IntegralVacuum（29）"]
    m11["JetIntegrality（7）"]
    m12["ShortVectors（44）"]
    m13["StandardDataProducts（31）"]
    m14["TightFrames（47）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（50）"]
  end
  subgraph f5["UpperBound.Kernels"]
    m16[["③′ ThetaLiftGauge（9）"]]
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
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:202 | 29 | 455 | ③ |
| `omega_mem_raises_of_jet_minorProd_le` | UpperBound.Kernels.ThetaLiftGauge:249 | 42 | 171 |  |
| `diagonalWeight_one` | UpperBound.Kernels.ThetaLiftGauge:138 | 4 | 11 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 | ⓪、③ |

### ④ 付値 ≤ s_fin（鋭さ）：`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:375）

閉包：New の宣言 726（定理 548、行数の合計 7690）、Lib の宣言 2987、New のモジュール 23。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（30）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["ChosenPlaces（5）"]
    m2["PrimeDecomposition（43）"]
    m3["WeilData（25）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m4["Exponent（51）"]
    m5["FrobeniusCongruence（20）"]
    m6["Resolution（9）"]
    m7(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Sharpness"]
    m8[["④ BoundAttained（14）"]]
    m9["Cases（36）"]
    m10["Couplings（38）"]
    m11["LeastValuation（38）"]
    m12["NearPairs（45）"]
    m13["OneCurve（20）"]
  end
  subgraph f4["Derivatives.Vacuum"]
    m14["IntegralVacuum（33）"]
    m15["ShortVectors（70）"]
    m16["TightFrames（49）"]
  end
  subgraph f5["Reduction.Data"]
    m17["AdmissibleData（57）"]
    m18["FieldsAndPlaces（60）"]
    m19["LevelAndTwists（3）"]
    m20["Magnitudes（60）"]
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
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:680 | 18 | 538 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:327 | 45 | 272 |  |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:890 | 29 | 268 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:276 | 50 | 194 |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:449 | 9 | 155 |  |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | 4 | 102 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 53 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:247 | 1 | 50 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 48 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | 7 | 1 |  |


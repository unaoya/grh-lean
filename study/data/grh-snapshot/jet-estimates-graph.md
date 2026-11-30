## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`exists_hasNormalForm`（New.Derivatives.FormalGroup.ThetaProducts:439）

閉包：New の宣言 175（定理 126、行数の合計 1932）、Lib の宣言 863、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（9）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m1["Exponent（51）"]
    m2["FrobeniusCongruence（23）"]
    m3["Resolution（9）"]
    m4[["⓪ ThetaProducts（17）"]]
  end
  subgraph f2["Derivatives.Vacuum"]
    m5["TightFrames（1）"]
  end
  subgraph f3["Foundation.Fields"]
    m6["PrimeDecomposition（22）"]
  end
  subgraph f4["Reduction.Data"]
    m7["FieldsAndPlaces（43）"]
  end
  m1 --> m2
  m4 --> m0
  m4 --> m1
  m4 --> m3
  m4 --> m5
  m4 --> m6
  m5 --> m7
  m6 --> m7
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:243 | 34 | 83 |  |
| `CMLattice.exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:779 | 55 | 73 |  |
| `norm_daggerForms_le_one` | Derivatives.FormalGroup.ThetaProducts:234 | 8 | 29 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | Derivatives.Divisibility.NormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:114 | 21 | 7 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:377 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:865）

閉包：New の宣言 235（定理 172、行数の合計 2655）、Lib の宣言 3157、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Vacuum"]
    m0["IntegralVacuum（38）"]
    m1["ShortVectors（4）"]
    m2["TightFrames（43）"]
  end
  subgraph f1["Foundation.Fields"]
    m3["PrimeDecomposition（41）"]
    m4["WeilData（26）"]
  end
  subgraph f2["Reduction.Data"]
    m5["AdmissibleData（1）"]
    m6["FieldsAndPlaces（48）"]
  end
  subgraph f3["UpperBound.Kernels"]
    m7[["① JetConjugatesAndBounds（34）"]]
  end
  m0 --> m2
  m2 --> m4
  m3 --> m6
  m4 --> m3
  m5 --> m0
  m7 --> m1
  m7 --> m5
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:730 | 57 | 231 |  |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:829 | 35 | 27 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSize:362）

閉包：New の宣言 458（定理 293、行数の合計 4972）、Lib の宣言 5392、New のモジュール 20。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Vacuum"]
    m0["IntegralVacuum（32）"]
    m1["TightFrames（43）"]
  end
  subgraph f1["Determinant.Norms"]
    m2["AdjointThetaLift（17）"]
    m3["VectorKernel（9）"]
  end
  subgraph f2["Foundation.Fields"]
    m4["ChosenPlaces（19）"]
    m5["PrimeDecomposition（60）"]
    m6["WeilData（28）"]
  end
  subgraph f3["Foundation.Objects"]
    m7["AuxiliaryPair（66）"]
    m8["LabelsAndIndexTypes（2）"]
    m9["LiftChains（3）"]
  end
  subgraph f4["OneLift.HeckeValues"]
    m10[["② AlgebraicPartSize（9）"]]
    m11["CharacterLift（39）"]
    m12["CharacterLiftNorm（24）"]
  end
  subgraph f5["Reduction.Data"]
    m13["AdmissibleData（27）"]
    m14["FieldsAndPlaces（57）"]
    m15["LevelAndTwists（13）"]
    m16["Magnitudes（1）"]
  end
  subgraph f6["UpperBound.Kernels"]
    m17["JetConjugatesAndBounds（6）"]
  end
  subgraph f7["UpperBound.Objects"]
    m18["Rows（2）"]
  end
  subgraph f8["UpperBound.Size"]
    m19["Estimates（1）"]
  end
  m0 --> m1
  m1 --> m6
  m2 --> m3
  m3 --> m7
  m4 --> m16
  m5 --> m14
  m6 --> m5
  m8 --> m4
  m9 --> m8
  m10 --> m12
  m10 --> m19
  m11 --> m3
  m11 --> m17
  m12 --> m2
  m12 --> m11
  m12 --> m18
  m13 --> m0
  m15 --> m13
  m16 --> m13
  m17 --> m0
  m18 --> m9
  m18 --> m15
  m19 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | 67 | 340 |  |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:200 | 23 | 299 |  |
| `trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:314 | 47 | 252 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:372 | 2 | 154 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:189 | 1 | 50 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:243 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:189 | 1 | 48 |  |
| `bigOmega_pos` | Reduction.Data.FieldsAndPlaces:253 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:202）

閉包：New の宣言 466（定理 318、行数の合計 5523）、Lib の宣言 3082、New のモジュール 16。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（37）"]
    m1["NormalForm（22）"]
    m2["NullFrames（38）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m3["Exponent（51）"]
    m4["FrobeniusCongruence（23）"]
    m5["Resolution（11）"]
    m6(["⓪ ThetaProducts（17）"])
  end
  subgraph f2["Derivatives.Vacuum"]
    m7[["③ Divisibility（3）"]]
    m8["IntegralVacuum（29）"]
    m9["JetIntegrality（1）"]
    m10["ShortVectors（44）"]
    m11["StandardDataProducts（32）"]
    m12["TightFrames（47）"]
  end
  subgraph f3["Foundation.Fields"]
    m13["PrimeDecomposition（36）"]
    m14["WeilData（25）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（50）"]
  end
  m0 --> m2
  m0 --> m6
  m3 --> m4
  m6 --> m1
  m6 --> m3
  m6 --> m5
  m6 --> m12
  m7 --> m0
  m7 --> m11
  m8 --> m12
  m9 --> m8
  m10 --> m12
  m11 --> m5
  m11 --> m9
  m11 --> m10
  m12 --> m14
  m13 --> m15
  m14 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:160 | 38 | 387 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:694 | 28 | 127 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 | ⓪ |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.UpperBound.Kernels.ThetaLiftGauge:331）

閉包：New の宣言 486（定理 336、行数の合計 5949）、Lib の宣言 3393、New のモジュール 18。証明の中で使う別の評価：⓪ `exists_hasNormalForm`、③ `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（40）"]
    m1["NormalForm（22）"]
    m2["NullFrames（38）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m3["Exponent（51）"]
    m4["FrobeniusCongruence（23）"]
    m5["Resolution（11）"]
    m6(["⓪ ThetaProducts（17）"])
  end
  subgraph f2["Derivatives.Vacuum"]
    m7(["③ Divisibility（3）"])
    m8["IntegralVacuum（29）"]
    m9["JetIntegrality（8）"]
    m10["ShortVectors（44）"]
    m11["StandardDataProducts（32）"]
    m12["TightFrames（47）"]
  end
  subgraph f3["Foundation.Fields"]
    m13["PrimeDecomposition（36）"]
    m14["WeilData（25）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（50）"]
  end
  subgraph f5["UpperBound.Kernels"]
    m16[["③′ ThetaLiftGauge（9）"]]
  end
  subgraph f6["UpperBound.Seesaw"]
    m17["AdmissibleCombinations（1）"]
  end
  m0 --> m2
  m0 --> m6
  m3 --> m4
  m6 --> m1
  m6 --> m3
  m6 --> m5
  m6 --> m12
  m7 --> m0
  m7 --> m11
  m8 --> m12
  m9 --> m8
  m10 --> m12
  m11 --> m5
  m11 --> m9
  m11 --> m10
  m12 --> m14
  m13 --> m15
  m14 --> m13
  m16 --> m7
  m16 --> m17
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:202 | 29 | 466 | ③ |
| `omega_mem_raises_of_jet_minorProd_le` | UpperBound.Kernels.ThetaLiftGauge:249 | 42 | 173 |  |
| `diagonalWeight_one` | UpperBound.Kernels.ThetaLiftGauge:138 | 4 | 11 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 | ⓪、③ |

### ④ 付値 ≤ s_fin（鋭さ）：`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:382）

閉包：New の宣言 732（定理 547、行数の合計 7792）、Lib の宣言 3184、New のモジュール 23。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（30）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m1["Exponent（51）"]
    m2["FrobeniusCongruence（23）"]
    m3["Resolution（9）"]
    m4(["⓪ ThetaProducts（17）"])
  end
  subgraph f2["Derivatives.Sharpness"]
    m5[["④ BoundAttained（14）"]]
    m6["Cases（36）"]
    m7["Couplings（38）"]
    m8["LeastValuation（38）"]
    m9["NearPairs（45）"]
    m10["OneCurve（21）"]
  end
  subgraph f3["Derivatives.Vacuum"]
    m11["IntegralVacuum（33）"]
    m12["ShortVectors（70）"]
    m13["TightFrames（49）"]
  end
  subgraph f4["Foundation.Fields"]
    m14["ChosenPlaces（5）"]
    m15["PrimeDecomposition（45）"]
    m16["WeilData（25）"]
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
  m1 --> m2
  m4 --> m0
  m4 --> m1
  m4 --> m3
  m4 --> m13
  m5 --> m6
  m5 --> m12
  m6 --> m7
  m6 --> m9
  m7 --> m8
  m8 --> m10
  m9 --> m4
  m9 --> m19
  m9 --> m21
  m9 --> m22
  m10 --> m4
  m11 --> m13
  m12 --> m14
  m13 --> m16
  m14 --> m20
  m15 --> m18
  m16 --> m15
  m17 --> m11
  m19 --> m20
  m20 --> m17
  m21 --> m17
  m22 --> m17
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:668 | 18 | 544 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:334 | 45 | 274 |  |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:890 | 29 | 270 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:283 | 50 | 196 |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:456 | 9 | 157 |  |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | 4 | 102 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 53 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:189 | 1 | 50 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:243 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:189 | 1 | 48 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | 7 | 1 |  |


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
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | 53 | 6 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:377 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:865）

閉包：New の宣言 235（定理 173、行数の合計 2643）、Lib の宣言 3034、New のモジュール 8。別の評価は使わない。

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

閉包：New の宣言 623（定理 399、行数の合計 6013）、Lib の宣言 5164、New のモジュール 27。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Appendix.DiscreteSeries"]
    m0["SteepParameters（1）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["ChosenPlaces（30）"]
    m2["PrimeDecomposition（58）"]
    m3["WeilData（30）"]
  end
  subgraph f2["Derivatives.Vacuum"]
    m4["IntegralVacuum（33）"]
    m5["TightFrames（43）"]
  end
  subgraph f3["Determinant.AuxiliaryForms"]
    m6["DeepLevelPoincarePeriod（3）"]
  end
  subgraph f4["Determinant.Norms"]
    m7["AdjointThetaLift（17）"]
    m8["VectorKernel（9）"]
  end
  subgraph f5["OneLift.ComparisonOperator"]
    m9["ExchangeData（3）"]
    m10["ThreeExchanges（1）"]
  end
  subgraph f6["OneLift.HeckeValues"]
    m11[["② AlgebraicPartSize（9）"]]
    m12["CharacterLift（39）"]
    m13["CharacterLiftNorm（24）"]
  end
  subgraph f7["Reduction.Data"]
    m14["AdmissibleData（61）"]
    m15["FieldsAndPlaces（58）"]
    m16["LevelAndTwists（21）"]
    m17["Magnitudes（56）"]
  end
  subgraph f8["UpperBound.Kernels"]
    m18["JetConjugatesAndBounds（7）"]
  end
  subgraph f9["UpperBound.Objects"]
    m19["AuxiliaryPair（66）"]
    m20["Columns（1）"]
    m21["InsertBlock（3）"]
    m22["LabelsAndIndexTypes（16）"]
    m23["LiftChains（3）"]
    m24["Parameters（28）"]
    m25["Rows（2）"]
  end
  subgraph f10["UpperBound.Size"]
    m26["Estimates（1）"]
  end
  m2 --> m15
  m3 --> m2
  m4 --> m5
  m5 --> m3
  m7 --> m8
  m8 --> m19
  m10 --> m14
  m11 --> m13
  m11 --> m26
  m12 --> m8
  m12 --> m18
  m13 --> m7
  m13 --> m12
  m13 --> m25
  m17 --> m14
  m18 --> m4
  m25 --> m23
  m26 --> m14
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | 67 | 505 |  |
| `trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:314 | 47 | 467 |  |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:200 | 23 | 463 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:247 | 1 | 319 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 318 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 318 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:365 | 2 | 152 |  |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:472 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:202）

閉包：New の宣言 455（定理 319、行数の合計 5401）、Lib の宣言 3043、New のモジュール 16。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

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

閉包：New の宣言 475（定理 337、行数の合計 5826）、Lib の宣言 3258、New のモジュール 18。証明の中で使う別の評価：⓪ `exists_hasNormalForm`、③ `norm_jet_minorProd_jetSeries_le`。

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

閉包：New の宣言 841（定理 610、行数の合計 8593）、Lib の宣言 3291、New のモジュール 31。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Appendix.DiscreteSeries"]
    m0["SteepParameters（1）"]
  end
  subgraph f1["Derivatives.Divisibility"]
    m1["NormalForm（30）"]
  end
  subgraph f2["Derivatives.Field"]
    m2["ChosenPlaces（22）"]
    m3["PrimeDecomposition（52）"]
    m4["WeilData（26）"]
  end
  subgraph f3["Derivatives.FormalGroup"]
    m5["Exponent（51）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（9）"]
    m8(["⓪ ThetaProducts（17）"])
  end
  subgraph f4["Derivatives.Sharpness"]
    m9[["④ BoundAttained（14）"]]
    m10["Cases（36）"]
    m11["Couplings（38）"]
    m12["LeastValuation（38）"]
    m13["NearPairs（45）"]
    m14["OneCurve（20）"]
  end
  subgraph f5["Derivatives.Vacuum"]
    m15["IntegralVacuum（33）"]
    m16["ShortVectors（70）"]
    m17["TightFrames（49）"]
  end
  subgraph f6["Determinant.AuxiliaryForms"]
    m18["DeepLevelPoincarePeriod（3）"]
  end
  subgraph f7["OneLift.ComparisonOperator"]
    m19["ExchangeData（3）"]
    m20["ThreeExchanges（1）"]
  end
  subgraph f8["Reduction.Data"]
    m21["AdmissibleData（64）"]
    m22["FieldsAndPlaces（62）"]
    m23["LevelAndTwists（16）"]
    m24["Magnitudes（72）"]
    m25["Sizes（1）"]
  end
  subgraph f9["UpperBound.Objects"]
    m26["Columns（1）"]
    m27["InsertBlock（3）"]
    m28["LabelsAndIndexTypes（14）"]
    m29["Parameters（28）"]
  end
  subgraph f10["UpperBound.Size"]
    m30["ShortColumns（2）"]
  end
  m3 --> m22
  m4 --> m3
  m5 --> m6
  m8 --> m1
  m8 --> m5
  m8 --> m7
  m8 --> m17
  m9 --> m10
  m9 --> m16
  m10 --> m11
  m10 --> m13
  m11 --> m12
  m12 --> m14
  m13 --> m8
  m13 --> m25
  m13 --> m30
  m14 --> m8
  m15 --> m17
  m17 --> m4
  m20 --> m21
  m24 --> m21
  m25 --> m21
  m30 --> m21
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:680 | 18 | 659 |  |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:890 | 29 | 442 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:327 | 45 | 413 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:276 | 50 | 402 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 321 |  |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | 4 | 320 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:247 | 1 | 319 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 318 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:193 | 1 | 318 |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:449 | 9 | 155 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | 7 | 1 |  |


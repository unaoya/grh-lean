## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`exists_hasNormalForm`（New.Derivatives.FormalGroup.ThetaProducts:439）

閉包：New の宣言 164（定理 126、行数の合計 1865）、Lib の宣言 831、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（9）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["PrimeDecomposition（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m2["Exponent（43）"]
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
| `CMLattice.exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:718 | 55 | 62 |  |
| `norm_daggerForms_le_one` | Derivatives.FormalGroup.ThetaProducts:234 | 8 | 29 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | Derivatives.Divisibility.NormalForm:144 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:114 | 21 | 7 |  |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | 53 | 6 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:377 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:860）

閉包：New の宣言 225（定理 171、行数の合計 2588）、Lib の宣言 3034、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["PrimeDecomposition（39）"]
    m1["WeilData（25）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m2["IntegralVacuum（37）"]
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
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:726 | 56 | 221 |  |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:824 | 35 | 27 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSize:362）

閉包：New の宣言 539（定理 351、行数の合計 5329）、Lib の宣言 5158、New のモジュール 23。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Field"]
    m0["ChosenPlaces（29）"]
    m1["PrimeDecomposition（58）"]
    m2["WeilData（27）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m3["IntegralVacuum（33）"]
    m4["TightFrames（42）"]
  end
  subgraph f2["Determinant.Norms"]
    m5["AdjointThetaLift（17）"]
    m6["VectorKernel（9）"]
  end
  subgraph f3["OneLift.ComparisonOperator"]
    m7["ExchangeData（3）"]
    m8["ThreeExchanges（1）"]
  end
  subgraph f4["OneLift.HeckeValues"]
    m9[["② AlgebraicPartSize（9）"]]
    m10["CharacterLift（39）"]
    m11["CharacterLiftNorm（24）"]
  end
  subgraph f5["Reduction.Data"]
    m12["AdmissibleData（53）"]
    m13["FieldsAndPlaces（57）"]
    m14["LevelAndTwists（15）"]
    m15["Magnitudes（40）"]
  end
  subgraph f6["UpperBound.Kernels"]
    m16["JetConjugatesAndBounds（7）"]
  end
  subgraph f7["UpperBound.Objects"]
    m17["AuxiliaryPair（66）"]
    m18["Columns（1）"]
    m19["LabelsAndIndexTypes（3）"]
    m20["LiftChains（3）"]
    m21["Rows（2）"]
  end
  subgraph f8["UpperBound.Size"]
    m22["Estimates（1）"]
  end
  m1 --> m13
  m2 --> m1
  m3 --> m4
  m4 --> m2
  m5 --> m6
  m6 --> m17
  m8 --> m12
  m9 --> m11
  m9 --> m22
  m10 --> m6
  m10 --> m16
  m11 --> m5
  m11 --> m10
  m11 --> m21
  m12 --> m7
  m12 --> m8
  m12 --> m18
  m15 --> m12
  m16 --> m3
  m21 --> m20
  m22 --> m12
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | 67 | 421 |  |
| `trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:314 | 47 | 383 |  |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:200 | 23 | 379 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:239 | 1 | 235 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:185 | 1 | 234 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:185 | 1 | 234 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:365 | 2 | 147 |  |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:459 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:202）

閉包：New の宣言 420（定理 313、行数の合計 5237）、Lib の宣言 3043、New のモジュール 16。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（37）"]
    m1["NormalForm（18）"]
    m2["NullFrames（33）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（43）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9[["③ Divisibility（3）"]]
    m10["IntegralVacuum（29）"]
    m11["JetIntegrality（1）"]
    m12["ShortVectors（30）"]
    m13["StandardDataProducts（27）"]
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
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:160 | 38 | 346 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:694 | 28 | 118 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 | ⓪ |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.UpperBound.Kernels.ThetaLiftGauge:331）

閉包：New の宣言 440（定理 331、行数の合計 5662）、Lib の宣言 3258、New のモジュール 18。証明の中で使う別の評価：⓪ `exists_hasNormalForm`、③ `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（40）"]
    m1["NormalForm（18）"]
    m2["NullFrames（33）"]
  end
  subgraph f1["Derivatives.Field"]
    m3["PrimeDecomposition（34）"]
    m4["WeilData（22）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m5["Exponent（43）"]
    m6["FrobeniusCongruence（20）"]
    m7["Resolution（11）"]
    m8(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Vacuum"]
    m9(["③ Divisibility（3）"])
    m10["IntegralVacuum（29）"]
    m11["JetIntegrality（7）"]
    m12["ShortVectors（30）"]
    m13["StandardDataProducts（27）"]
    m14["TightFrames（46）"]
  end
  subgraph f4["Reduction.Data"]
    m15["FieldsAndPlaces（49）"]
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
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:202 | 29 | 420 | ③ |
| `omega_mem_raises_of_jet_minorProd_le` | UpperBound.Kernels.ThetaLiftGauge:249 | 42 | 166 |  |
| `diagonalWeight_one` | UpperBound.Kernels.ThetaLiftGauge:138 | 4 | 11 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:86 | 6 | 6 | ⓪、③ |

### ④ 付値 ≤ s_fin（鋭さ）：`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:375）

閉包：New の宣言 730（定理 569、行数の合計 7755）、Lib の宣言 3275、New のモジュール 27。証明の中で使う別の評価：⓪ `exists_hasNormalForm`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["NormalForm（26）"]
  end
  subgraph f1["Derivatives.Field"]
    m1["ChosenPlaces（21）"]
    m2["PrimeDecomposition（52）"]
    m3["WeilData（23）"]
  end
  subgraph f2["Derivatives.FormalGroup"]
    m4["Exponent（43）"]
    m5["FrobeniusCongruence（20）"]
    m6["Resolution（9）"]
    m7(["⓪ ThetaProducts（17）"])
  end
  subgraph f3["Derivatives.Sharpness"]
    m8[["④ BoundAttained（14）"]]
    m9["Cases（36）"]
    m10["Couplings（34）"]
    m11["LeastValuation（36）"]
    m12["NearPairs（45）"]
    m13["OneCurve（20）"]
  end
  subgraph f4["Derivatives.Vacuum"]
    m14["IntegralVacuum（31）"]
    m15["ShortVectors（47）"]
    m16["TightFrames（48）"]
  end
  subgraph f5["OneLift.ComparisonOperator"]
    m17["ExchangeData（3）"]
    m18["ThreeExchanges（1）"]
  end
  subgraph f6["Reduction.Data"]
    m19["AdmissibleData（61）"]
    m20["FieldsAndPlaces（61）"]
    m21["LevelAndTwists（11）"]
    m22["Magnitudes（66）"]
    m23["Sizes（1）"]
  end
  subgraph f7["UpperBound.Objects"]
    m24["Columns（1）"]
    m25["LabelsAndIndexTypes（1）"]
  end
  subgraph f8["UpperBound.Size"]
    m26["ShortColumns（2）"]
  end
  m2 --> m20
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
  m12 --> m23
  m12 --> m26
  m13 --> m7
  m14 --> m16
  m16 --> m3
  m18 --> m19
  m19 --> m17
  m19 --> m18
  m19 --> m24
  m22 --> m19
  m23 --> m19
  m25 --> m19
  m26 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:680 | 18 | 573 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:327 | 45 | 342 |  |
| `exists_isTightFrame` | Derivatives.Vacuum.ShortVectors:784 | 26 | 338 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:276 | 50 | 317 |  |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | 4 | 251 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 238 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:239 | 1 | 235 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:185 | 1 | 234 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:185 | 1 | 234 |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:436 | 9 | 150 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:200 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | 7 | 1 |  |


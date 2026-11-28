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

## grh-compact

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ① 大きさ ≤ s_∞：`norm_jet_le_of_isAdmissibleComb`（New.Rows.MemberKernels:42）

閉包：New の宣言 107（定理 70、行数の合計 646）、Lib の宣言 2147、New のモジュール 12。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Curve"]
    m0["ConjugateGenerator（3）"]
    m1["ConjugatesOfJets（1）"]
    m2["FrameSections（7）"]
    m3["IntegralVacuum（7）"]
    m4["PeriodDefs（7）"]
    m5["TightFrameExists（3）"]
  end
  subgraph f1["Data"]
    m6["AdmissibleData（1）"]
    m7["Different（66）"]
    m8["WeilDataOfE（6）"]
  end
  subgraph f2["Rows"]
    m9[["① MemberKernels（2）"]]
  end
  subgraph f3["Seesaw"]
    m10["AdmissibleComb（1）"]
    m11["LatticeAndTorsionDefs（3）"]
  end
  m0 --> m2
  m1 --> m3
  m1 --> m6
  m2 --> m4
  m2 --> m5
  m3 --> m0
  m4 --> m8
  m5 --> m8
  m6 --> m0
  m8 --> m7
  m9 --> m1
  m9 --> m10
  m10 --> m11
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `exists_semilinear_isJetConjugate` | Curve.ConjugatesOfJets:157 | 69 | 101 |  |
| `norm_map_psi₀` | Curve.FrameSections:79 | 3 | 59 |  |
| `instNumberFieldE` | Data.Different:79 | 1 | 9 |  |
| `exists_algEquiv_norm_eq` | Rows.MemberKernels:37 | 4 | 6 |  |
| `IsAdmissibleCoeffs.size_le` | Seesaw.LatticeAndTorsionDefs:38 | 1 | 3 |  |

### ② 大きさ = s_∞（L 値）：`Pair.log_norm_map_norm_sq_trivialLift`（New.Exchange.AlgebraicPartConjugates:49）

閉包：New の宣言 333（定理 188、行数の合計 1385）、Lib の宣言 3094、New のモジュール 22。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Columns"]
    m0["SizeEstimates（1）"]
  end
  subgraph f1["Curve"]
    m1["ConjugateGenerator（3）"]
    m2["ConjugatesOfJets（1）"]
    m3["FrameSections（7）"]
    m4["IntegralVacuum（7）"]
    m5["PeriodDefs（7）"]
    m6["TightFrameExists（3）"]
  end
  subgraph f2["Data"]
    m7["AdmissibleData（42）"]
    m8["ChosenPlaceLevels（3）"]
    m9["Different（75）"]
    m10["Magnitudes（44）"]
    m11["Weights（2）"]
    m12["WeilDataOfE（18）"]
  end
  subgraph f3["Exchange"]
    m13[["② AlgebraicPartConjugates（2）"]]
    m14["AlgebraicPartDefs（30）"]
    m15["CharacterLiftNorm（3）"]
    m16["LValueRatio（4）"]
  end
  subgraph f4["Forms"]
    m17["AuxiliaryPair（8）"]
  end
  subgraph f5["Rows"]
    m18["StackedDeterminants（30）"]
  end
  subgraph f6["Seesaw"]
    m19["GradingsOfY（3）"]
    m20["IndexTypes（38）"]
  end
  subgraph f7["Trace"]
    m21["GoodIdempotent（2）"]
  end
  m0 --> m7
  m1 --> m3
  m2 --> m4
  m2 --> m7
  m3 --> m5
  m3 --> m6
  m4 --> m1
  m5 --> m12
  m6 --> m12
  m7 --> m1
  m8 --> m20
  m10 --> m7
  m11 --> m10
  m12 --> m9
  m13 --> m0
  m13 --> m2
  m13 --> m15
  m13 --> m16
  m14 --> m4
  m14 --> m17
  m14 --> m21
  m15 --> m14
  m15 --> m19
  m16 --> m20
  m17 --> m18
  m20 --> m11
  m21 --> m8
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `twist_one_spec` | Exchange.LValueRatio:42 | 2 | 187 |  |
| `LValueData.map_trivialLift` | Exchange.AlgebraicPartConjugates:8 | 40 | 148 |  |
| `norm_map_star_piG_sq` | Columns.SizeEstimates:50 | 2 | 98 |  |
| `instIsCMFieldE` | Data.AdmissibleData:62 | 1 | 98 |  |
| `instNeZeroNatGProd` | Data.AdmissibleData:124 | 1 | 98 |  |
| `instCharZeroE` | Data.AdmissibleData:62 | 1 | 97 |  |
| `instNumberFieldE` | Data.AdmissibleData:62 | 1 | 96 |  |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | 2 | 90 |  |
| `LValueData.inner_trivialLift_self_eq_L` | Exchange.CharacterLiftNorm:186 | 67 | 68 |  |
| `placePerm_spec` | Data.Different:226 | 6 | 26 |  |
| `LValueData.hookNumber_eq_prod_factorial` | Exchange.AlgebraicPartDefs:216 | 7 | 15 |  |
| `bigOmega_pos` | Curve.ConjugateGenerator:13 | 3 | 13 |  |
| `instIsTotallyComplexE` | Data.Different:114 | 1 | 12 |  |
| `instNumberFieldE` | Data.Different:79 | 1 | 9 |  |
| `LValueData.hasWeight` | Exchange.AlgebraicPartDefs:94 | 1 | 5 |  |
| `LValueData.unramified` | Exchange.AlgebraicPartDefs:96 | 1 | 4 |  |
| `instHeegD` | Data.Different:36 | 2 | 4 |  |
| `LValueData.one_lt_card` | Exchange.AlgebraicPartDefs:95 | 1 | 2 |  |

### ③a 正規形：`thetaProducts_normal_form`（New.Curve.ThetaProducts:79）

閉包：New の宣言 80（定理 52、行数の合計 539）、Lib の宣言 1077、New のモジュール 5。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Curve"]
    m0["FormalParameter（5）"]
    m1["PeriodDefs（1）"]
    m2[["③a ThetaProducts（5）"]]
  end
  subgraph f1["Data"]
    m3["Different（61）"]
    m4["WeilDataOfE（8）"]
  end
  m1 --> m3
  m2 --> m0
  m2 --> m1
  m2 --> m4
  m4 --> m3
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `exists_frame_rows_frob` | Curve.ThetaProducts:53 | 25 | 69 |  |
| `thirteen_le_of_chiK_ne_one` | Data.Different:60 | 2 | 12 |  |
| `instNumberFieldE` | Data.Different:79 | 1 | 9 |  |
| `instHeegD` | Data.Different:36 | 2 | 4 |  |
| `CMLattice.exists_formal_parameter` | Curve.FormalParameter:125 | 124 | 4 |  |
| `coeff_sum_frob_ne_zero_iff` | Curve.ThetaProducts:27 | 13 | 1 |  |
| `sum_pow_eq_zero_of_null` | Curve.ThetaProducts:16 | 10 | 1 |  |

### ③c 持ち上げ一本の付値 ≥ s_fin：`IsGoodDatum.mem_raises`（New.Columns.LocalStatement:103）

閉包：New の宣言 380（定理 232、行数の合計 1826）、Lib の宣言 2332、New のモジュール 27。証明の中で使う別の評価：③a `thetaProducts_normal_form`。

```mermaid
flowchart TD
  subgraph f0["Columns"]
    m0["ChainValuation（8）"]
    m1["ColumnDefs（8）"]
    m2["JetExponentBound（9）"]
    m3[["③c LocalStatement（2）"]]
  end
  subgraph f1["Core"]
    m4["ModuleIndex（2）"]
  end
  subgraph f2["Curve"]
    m5["ConjugateGenerator（1）"]
    m6["ConjugatesOfJets（7）"]
    m7["FormalParameter（5）"]
    m8["FrameSections（6）"]
    m9["IntegralVacuum（6）"]
    m10["JetDivisibility（2）"]
    m11["LiveSum（8）"]
    m12["PeriodDefs（7）"]
    m13(["③a ThetaProducts（5）"])
    m14["TightFrameExists（8）"]
  end
  subgraph f3["Data"]
    m15["AdmissibleData（51）"]
    m16["ChosenPlaceLevels（3）"]
    m17["Different（79）"]
    m18["Magnitudes（55）"]
    m19["Weights（2）"]
    m20["WeilDataOfE（25）"]
  end
  subgraph f4["Exchange"]
    m21["CrudeModularData（13）"]
    m22["LValueRatio（2）"]
  end
  subgraph f5["Seesaw"]
    m23["IndexTypes（50）"]
    m24["IntegralAway（2）"]
    m25["LatticeAndTorsionDefs（5）"]
    m26["NamesAtSplitLevel（9）"]
  end
  m0 --> m21
  m0 --> m25
  m1 --> m16
  m1 --> m26
  m2 --> m21
  m3 --> m0
  m3 --> m2
  m3 --> m6
  m3 --> m10
  m5 --> m8
  m6 --> m9
  m6 --> m13
  m6 --> m24
  m8 --> m14
  m9 --> m5
  m10 --> m4
  m10 --> m7
  m10 --> m11
  m11 --> m15
  m12 --> m20
  m13 --> m7
  m13 --> m12
  m14 --> m12
  m15 --> m5
  m16 --> m23
  m18 --> m15
  m19 --> m18
  m20 --> m17
  m21 --> m1
  m21 --> m9
  m21 --> m11
  m21 --> m22
  m22 --> m23
  m23 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `IsGoodDatum.translateDatum_mem_standardData` | Columns.ChainValuation:314 | 6 | 311 |  |
| `IsMarked.not_dvd_gProd_mul_N` | Columns.JetExponentBound:73 | 3 | 192 |  |
| `isLiftWeight_kappa` | Exchange.CrudeModularData:25 | 7 | 168 |  |
| `IsMarked.sum_inducedPlace_sub_star_eq_zero` | Columns.JetExponentBound:86 | 7 | 150 |  |
| `card_X` | Columns.ColumnDefs:64 | 1 | 139 |  |
| `k_pos` | Data.Magnitudes:197 | 1 | 134 |  |
| `inducedPlace_neg_pow_mul_of_odd` | Columns.JetExponentBound:49 | 5 | 119 |  |
| `IsMarked.valuation_p` | Columns.JetExponentBound:96 | 2 | 118 |  |
| `IsMarked.star_notMem` | Exchange.CrudeModularData:78 | 1 | 113 |  |
| `IsMarked.nonsplit` | Exchange.CrudeModularData:81 | 1 | 113 |  |
| `norm_jetSeries_le` | Curve.ConjugatesOfJets:52 | 33 | 103 |  |
| `mem_raises_of_jet_bound` | Curve.ConjugatesOfJets:118 | 16 | 100 |  |
| `instIsCMFieldE` | Data.AdmissibleData:62 | 1 | 98 |  |
| `r_add_six_le_t` | Data.Magnitudes:207 | 1 | 97 |  |
| `instNumberFieldE` | Data.AdmissibleData:62 | 1 | 96 |  |
| `norm_star_piG_le_one` | Columns.ChainValuation:337 | 2 | 95 |  |
| `thetaProducts_normal_form` | Curve.ThetaProducts:79 | 65 | 80 | ③a |
| `norm_iota_periodFactor_eq_one` | Curve.TightFrameExists:52 | 4 | 66 |  |
| `chiK_eq_one_of_dvd` | Data.Different:54 | 5 | 10 | ③a |
| `instNumberFieldE` | Data.Different:79 | 1 | 9 | ③a |
| `norm_schurJet_le` | Curve.JetDivisibility:58 | 54 | 6 |  |
| `instHeegD` | Data.Different:36 | 2 | 4 | ③a |

### ④ 付値 ≤ s_fin（鋭さ）：`depth_indicator_jet`（New.Rows.GluedFormTheta:27）

閉包：New の宣言 240（定理 164、行数の合計 1430）、Lib の宣言 2000、New のモジュール 18。証明の中で使う別の評価：③a `thetaProducts_normal_form`。

```mermaid
flowchart TD
  subgraph f0["Curve"]
    m0["ConjugateGenerator（1）"]
    m1["DepthPairs（6）"]
    m2["FormalParameter（5）"]
    m3["FrameSections（6）"]
    m4["IntegralVacuum（7）"]
    m5["KatzDivisibility（1）"]
    m6["LiveSum（3）"]
    m7["PeriodDefs（7）"]
    m8(["③a ThetaProducts（5）"])
    m9["TightFrameExists（9）"]
  end
  subgraph f1["Data"]
    m10["AdmissibleData（42）"]
    m11["Different（76）"]
    m12["Magnitudes（54）"]
    m13["Weights（4）"]
    m14["WeilDataOfE（10）"]
  end
  subgraph f2["Rows"]
    m15[["④ GluedFormTheta（1）"]]
    m16["MemberKernels（1）"]
  end
  subgraph f3["Seesaw"]
    m17["IndexTypes（2）"]
  end
  m0 --> m3
  m1 --> m6
  m1 --> m8
  m1 --> m13
  m3 --> m9
  m4 --> m0
  m5 --> m2
  m6 --> m10
  m7 --> m14
  m8 --> m2
  m8 --> m7
  m9 --> m7
  m10 --> m0
  m12 --> m10
  m13 --> m12
  m14 --> m11
  m15 --> m1
  m15 --> m4
  m15 --> m5
  m15 --> m16
  m15 --> m17
  m16 --> m11
  m17 --> m10
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `exists_isFrobPacking` | Curve.DepthPairs:31 | 62 | 184 |  |
| `nominalWeight_add_le` | Data.Weights:23 | 5 | 143 |  |
| `instHasLogBoundNominalWeightHAddRealLogBIteEqBoolTrueOfNatNegLogX₁` | Data.Weights:18 | 2 | 143 |  |
| `instHasLogBoundCastRealB₂HAddHSubLogBLogX₁LogXIteEqBoolTrueOfNat` | Data.Magnitudes:181 | 2 | 135 |  |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Data.Magnitudes:143 | 2 | 133 |  |
| `hasLogBound_f` | Data.Magnitudes:154 | 3 | 125 |  |
| `instHasLogBoundCastRealTowerDegSHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB` | Data.Magnitudes:151 | 2 | 121 |  |
| `instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul` | Data.Magnitudes:104 | 3 | 109 |  |
| `instHasLogBoundCastRealGProdHMulIteEqBoolTrueOfNatLogB` | Data.Magnitudes:165 | 1 | 107 |  |
| `instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | Data.Magnitudes:131 | 1 | 105 |  |
| `instHasLogUpperCLogLogB` | Data.Magnitudes:135 | 1 | 101 |  |
| `le_of_hasLogBound` | Data.Magnitudes:119 | 3 | 100 |  |
| `piG_ne_zero` | Seesaw.IndexTypes:50 | 1 | 99 |  |
| `instIsCMFieldE` | Data.AdmissibleData:62 | 1 | 98 |  |
| `instNeZeroNatGProd` | Data.AdmissibleData:124 | 1 | 98 |  |
| `instHasLogUpperInvRealNegOfHasLogLower` | Data.Magnitudes:68 | 1 | 97 |  |
| `instHasLogLowerInvRealNegOfHasLogUpper` | Data.Magnitudes:70 | 1 | 97 |  |
| `scale` | Data.AdmissibleData:29 | 1 | 97 |  |
| `norm_piG` | Data.AdmissibleData:43 | 1 | 96 |  |
| `instHasLogBoundOfNatRealIteEqBoolTrue` | Data.Magnitudes:56 | 2 | 96 |  |
| `instNumberFieldE` | Data.AdmissibleData:62 | 1 | 96 |  |
| `instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat` | Data.Magnitudes:84 | 1 | 96 |  |
| `instHasLogUpperAbsReal` | Data.Magnitudes:99 | 1 | 96 |  |
| `instHasLogBoundHDivRealHAddOfInv` | Data.Magnitudes:72 | 1 | 96 |  |
| `instHasLogUpperLogHMulRealOfHAddAbs` | Data.Magnitudes:188 | 1 | 96 |  |
| `instHasLogUpperLogHPowRealNatOfHMulCast` | Data.Magnitudes:190 | 1 | 96 |  |
| `g_modEq_one` | Data.AdmissibleData:39 | 1 | 96 |  |
| `instHasLogBoundOfNatReal` | Data.Magnitudes:59 | 1 | 95 |  |
| `instHasLogBoundCastRealHMulNat` | Data.Magnitudes:78 | 1 | 95 |  |
| `g_prime` | Data.AdmissibleData:38 | 1 | 95 |  |
| `hasLogBound_add` | Data.Magnitudes:65 | 2 | 95 |  |
| `hasLogBound_mul` | Data.Magnitudes:63 | 1 | 95 |  |
| `instHasLogBoundHPowRealNatHMulCast` | Data.Magnitudes:74 | 1 | 95 |  |
| `hasLogBound_natCast` | Data.Magnitudes:53 | 2 | 95 |  |
| `instHasLogBoundCastRealHPowNat` | Data.Magnitudes:82 | 1 | 95 |  |
| `instHasLogBoundExp` | Data.Magnitudes:61 | 1 | 95 |  |
| `exists_intVacuum_ne_zero` | Curve.IntegralVacuum:97 | 2 | 93 |  |
| `norm_intVacuum_le` | Curve.IntegralVacuum:74 | 7 | 92 |  |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | 2 | 90 |  |
| `c_ge` | Data.Magnitudes:21 | 2 | 90 |  |
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | 64 | 88 |  |
| `exists_hasLargeSplit_of_pairs` | Curve.DepthPairs:96 | 51 | 82 |  |
| `exists_isTightFrame` | Curve.TightFrameExists:87 | 62 | 71 |  |
| `norm_iota_periodFactor_eq_one` | Curve.TightFrameExists:52 | 4 | 66 |  |
| `norm_periodFactor_mul_conj_le_one` | Curve.TightFrameExists:45 | 4 | 66 |  |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | 44 | 65 |  |
| `norm_map_psi₀` | Curve.FrameSections:79 | 3 | 59 |  |
| `chiK_eq_one_of_dvd` | Data.Different:54 | 5 | 10 | ③a |
| `instNumberFieldE` | Data.Different:79 | 1 | 9 | ③a |
| `chiK_eq_one_of_modEq_one` | Data.WeilDataOfE:137 | 1 | 8 |  |
| `omega₀_mem_cmCurve_lattice` | Curve.FrameSections:75 | 3 | 8 |  |
| `latticeModule_cmCurve` | Curve.FrameSections:72 | 2 | 7 |  |
| `exists_algEquiv_norm_eq` | Rows.MemberKernels:37 | 4 | 6 |  |
| `CMLattice.katz_divisibility_limit` | Curve.KatzDivisibility:11 | 32 | 5 |  |
| `instHeegD` | Data.Different:36 | 2 | 4 | ③a |
| `instNeZeroNatN₀` | Data.Different:34 | 1 | 3 | ③a |


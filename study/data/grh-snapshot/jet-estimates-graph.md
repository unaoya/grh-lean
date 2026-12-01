## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.Derivatives.FormalGroup.ThetaProducts:443）

閉包：New の宣言 188（定理 132、行数の合計 1999）、Lib の宣言 892、New のモジュール 8。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.FormalGroup"]
    m0["CMCurve（1）"]
    m1["Exponent（61）"]
    m2["FrobeniusCongruence（23）"]
    m3["NormalForm（9）"]
    m4["Resolution（12）"]
    m5[["⓪ ThetaProducts（17）"]]
  end
  subgraph f1["Foundation.Fields"]
    m6["PrimeDecomposition（22）"]
  end
  subgraph f2["Reduction.Data"]
    m7["FieldsAndPlaces（43）"]
  end
  m0 --> m7
  m1 --> m2
  m5 --> m0
  m5 --> m1
  m5 --> m3
  m5 --> m4
  m5 --> m6
  m6 --> m7
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:247 | 34 | 86 |  |
| `CMLattice.exponentAtRoot_spec` | Derivatives.FormalGroup.Exponent:845 | 45 | 83 |  |
| `norm_daggerForms_le_one` | Derivatives.FormalGroup.ThetaProducts:238 | 8 | 29 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | Derivatives.FormalGroup.NormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:408 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:115 | 21 | 7 |  |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:302 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:381 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugateBounds:874）

閉包：New の宣言 245（定理 174、行数の合計 2727）、Lib の宣言 3221、New のモジュール 11。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.FormalGroup"]
    m0["CMCurve（3）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m1["AdelicRepresentatives（6）"]
    m2["CMConstants（2）"]
    m3["IntegralVacuumCore（39）"]
    m4["ShortVectors（4）"]
    m5["TightFrames（40）"]
  end
  subgraph f2["Foundation.Fields"]
    m6["PrimeDecomposition（41）"]
    m7["WeilData（26）"]
  end
  subgraph f3["Reduction.Data"]
    m8["AdmissibleDataCore（1）"]
    m9["FieldsAndPlaces（48）"]
  end
  subgraph f4["UpperBound.Kernels"]
    m10[["① JetConjugateBounds（35）"]]
  end
  m0 --> m9
  m2 --> m0
  m3 --> m1
  m3 --> m2
  m3 --> m5
  m5 --> m0
  m5 --> m7
  m6 --> m9
  m7 --> m6
  m8 --> m2
  m10 --> m3
  m10 --> m4
  m10 --> m8
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugateBounds:739 | 57 | 241 |  |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugateBounds:838 | 35 | 27 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSizeCore:402）

閉包：New の宣言 476（定理 299、行数の合計 5138）、Lib の宣言 5476、New のモジュール 26。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["Derivatives.FormalGroup"]
    m0["CMCurve（3）"]
  end
  subgraph f1["Derivatives.Vacuum"]
    m1["AdelicRepresentatives（6）"]
    m2["CMConstants（2）"]
    m3["IntegralVacuumCore（33）"]
    m4["TightFrames（40）"]
  end
  subgraph f2["Determinant.Norms"]
    m5["AdjointThetaLift（17）"]
    m6["VectorKernel（9）"]
  end
  subgraph f3["Foundation.Fields"]
    m7["ChosenPlaces（11）"]
    m8["CriticalPairs（11）"]
    m9["LevelAndTwists（13）"]
    m10["PrimeDecomposition（60）"]
    m11["WeilData（28）"]
  end
  subgraph f4["Foundation.Objects"]
    m12["AuxiliaryPair（67）"]
    m13["ChosenPlaces（2）"]
    m14["LiftChainChosenPlaces（3）"]
  end
  subgraph f5["OneLift.HeckeValues"]
    m15[["② AlgebraicPartSizeCore（11）"]]
    m16["CharacterLiftConjugation（1）"]
    m17["CharacterLiftCore（39）"]
    m18["CharacterLiftNorm（23）"]
  end
  subgraph f6["Reduction.Data"]
    m19["AdmissibleDataCore（27）"]
    m20["FieldsAndPlaces（57）"]
    m21["Magnitudes（1）"]
  end
  subgraph f7["UpperBound.Kernels"]
    m22["JetConjugateBounds（9）"]
  end
  subgraph f8["UpperBound.Objects"]
    m23["ChosenPlaces（1）"]
    m24["TwistLevels（1）"]
  end
  subgraph f9["UpperBound.Size"]
    m25["ChosenPlaces（1）"]
  end
  m0 --> m20
  m2 --> m0
  m3 --> m1
  m3 --> m2
  m3 --> m4
  m4 --> m0
  m4 --> m11
  m5 --> m6
  m6 --> m12
  m7 --> m11
  m7 --> m21
  m8 --> m7
  m9 --> m19
  m10 --> m20
  m11 --> m10
  m13 --> m7
  m14 --> m13
  m15 --> m16
  m15 --> m18
  m15 --> m25
  m16 --> m17
  m16 --> m22
  m17 --> m4
  m17 --> m6
  m18 --> m3
  m18 --> m5
  m18 --> m8
  m18 --> m17
  m18 --> m24
  m19 --> m2
  m21 --> m19
  m22 --> m3
  m23 --> m7
  m23 --> m9
  m24 --> m14
  m24 --> m23
  m25 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSizeCore:310 | 21 | 355 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSizeCore:220 | 24 | 301 |  |
| `pairLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSizeCore:351 | 50 | 254 |  |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuumCore:450 | 2 | 155 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleDataCore:188 | 1 | 50 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleDataCore:249 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleDataCore:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | Foundation.Fields.PrimeDecomposition:59 | 11 | 28 |  |
| `bigOmega_pos` | Reduction.Data.FieldsAndPlaces:253 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:211）

閉包：New の宣言 490（定理 328、行数の合計 5698）、Lib の宣言 3136、New のモジュール 19。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（37）"]
    m1["NullFrames（38）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m2["CMCurve（3）"]
    m3["Exponent（61）"]
    m4["FrobeniusCongruence（23）"]
    m5["NormalForm（22）"]
    m6["Resolution（14）"]
    m7(["⓪ ThetaProducts（17）"])
  end
  subgraph f2["Derivatives.Vacuum"]
    m8["AdelicRepresentatives（6）"]
    m9["CMConstants（2）"]
    m10[["③ Divisibility（4）"]]
    m11["IntegralVacuumCore（28）"]
    m12["IntegralVacuumLattice（1）"]
    m13["ShortVectors（44）"]
    m14["StandardDataProducts（34）"]
    m15["TightFrames（45）"]
  end
  subgraph f3["Foundation.Fields"]
    m16["PrimeDecomposition（36）"]
    m17["WeilData（25）"]
  end
  subgraph f4["Reduction.Data"]
    m18["FieldsAndPlaces（50）"]
  end
  m0 --> m1
  m0 --> m7
  m2 --> m18
  m3 --> m4
  m7 --> m2
  m7 --> m3
  m7 --> m5
  m7 --> m6
  m7 --> m16
  m9 --> m2
  m10 --> m0
  m10 --> m14
  m11 --> m9
  m11 --> m15
  m12 --> m11
  m13 --> m15
  m14 --> m6
  m14 --> m12
  m14 --> m13
  m15 --> m2
  m15 --> m8
  m15 --> m17
  m16 --> m18
  m17 --> m16
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `hasNormalForm_jetSeries_atRoot` | Derivatives.Vacuum.Divisibility:168 | 39 | 411 |  |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:695 | 28 | 127 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 | ⓪ |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.UpperBound.Kernels.ThetaLiftGauge:330）

閉包：New の宣言 510（定理 346、行数の合計 6125）、Lib の宣言 3449、New のモジュール 22。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`、③ `norm_jet_minorProd_jetSeries_le`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.Divisibility"]
    m0["Count（40）"]
    m1["NullFrames（38）"]
  end
  subgraph f1["Derivatives.FormalGroup"]
    m2["CMCurve（3）"]
    m3["Exponent（61）"]
    m4["FrobeniusCongruence（23）"]
    m5["NormalForm（22）"]
    m6["Resolution（14）"]
    m7(["⓪ ThetaProducts（17）"])
  end
  subgraph f2["Derivatives.Vacuum"]
    m8["AdelicRepresentatives（6）"]
    m9["CMConstants（2）"]
    m10(["③ Divisibility（4）"])
    m11["IntegralVacuumCore（28）"]
    m12["IntegralVacuumLattice（1）"]
    m13["JetIntegralityCore（7）"]
    m14["ShortVectors（44）"]
    m15["StandardDataProducts（34）"]
    m16["TightFrames（45）"]
  end
  subgraph f3["Foundation.Fields"]
    m17["PrimeDecomposition（36）"]
    m18["WeilData（25）"]
  end
  subgraph f4["Reduction.Data"]
    m19["FieldsAndPlaces（50）"]
  end
  subgraph f5["UpperBound.Kernels"]
    m20[["③′ ThetaLiftGauge（9）"]]
  end
  subgraph f6["UpperBound.Objects"]
    m21["AdmissibleTranslateCombinations（1）"]
  end
  m0 --> m1
  m0 --> m7
  m2 --> m19
  m3 --> m4
  m7 --> m2
  m7 --> m3
  m7 --> m5
  m7 --> m6
  m7 --> m17
  m9 --> m2
  m10 --> m0
  m10 --> m15
  m11 --> m9
  m11 --> m16
  m12 --> m11
  m13 --> m12
  m14 --> m16
  m15 --> m6
  m15 --> m12
  m15 --> m14
  m16 --> m2
  m16 --> m8
  m16 --> m18
  m17 --> m19
  m18 --> m17
  m20 --> m10
  m20 --> m13
  m20 --> m21
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:211 | 30 | 490 | ③ |
| `omega_mem_raises_of_jet_minorProd_le` | UpperBound.Kernels.ThetaLiftGauge:249 | 40 | 174 |  |
| `diagonalWeight_one` | UpperBound.Kernels.ThetaLiftGauge:138 | 4 | 11 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | 6 | 6 | ⓪、③ |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.Derivatives.Sharpness.BoundAttained:440）

閉包：New の宣言 766（定理 561、行数の合計 8093）、Lib の宣言 3233、New のモジュール 26。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["Derivatives.FormalGroup"]
    m0["CMCurve（3）"]
    m1["Exponent（61）"]
    m2["FrobeniusCongruence（23）"]
    m3["NormalForm（30）"]
    m4["Resolution（12）"]
    m5(["⓪ ThetaProducts（17）"])
  end
  subgraph f1["Derivatives.Sharpness"]
    m6[["④ BoundAttained（20）"]]
    m7["Cases（36）"]
    m8["Couplings（41）"]
    m9["LeastValuation（40）"]
    m10["NearPairs（45）"]
    m11["OneCurve（28）"]
  end
  subgraph f2["Derivatives.Vacuum"]
    m12["AdelicRepresentatives（4）"]
    m13["CMConstants（2）"]
    m14["IntegralVacuumCore（28）"]
    m15["ShortVectors（70）"]
    m16["TightFrames（48）"]
  end
  subgraph f3["Foundation.Fields"]
    m17["ChosenPlaces（5）"]
    m18["LevelAndTwists（3）"]
    m19["PrimeDecomposition（45）"]
    m20["SizesCore（1）"]
    m21["WeilData（25）"]
  end
  subgraph f4["Reduction.Data"]
    m22["AdmissibleDataCore（57）"]
    m23["FieldsAndPlaces（60）"]
    m24["Magnitudes（60）"]
  end
  subgraph f5["UpperBound.Size"]
    m25["PrimeSumData（2）"]
  end
  m0 --> m23
  m1 --> m2
  m5 --> m0
  m5 --> m1
  m5 --> m3
  m5 --> m4
  m5 --> m19
  m6 --> m7
  m6 --> m14
  m6 --> m15
  m7 --> m8
  m7 --> m10
  m7 --> m16
  m8 --> m9
  m9 --> m11
  m10 --> m5
  m10 --> m18
  m10 --> m20
  m10 --> m25
  m11 --> m5
  m13 --> m0
  m14 --> m13
  m14 --> m16
  m15 --> m16
  m15 --> m17
  m16 --> m0
  m16 --> m12
  m16 --> m21
  m17 --> m19
  m17 --> m24
  m18 --> m24
  m19 --> m23
  m20 --> m22
  m21 --> m19
  m22 --> m13
  m24 --> m22
  m25 --> m22
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:671 | 18 | 572 |  |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:386 | 45 | 275 |  |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:894 | 29 | 270 |  |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:329 | 56 | 210 |  |
| `weight_add_x_pow_le_two_mul_b` | Foundation.Fields.LevelAndTwists:76 | 4 | 102 |  |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 53 |  |
| `instIsCMFieldE` | Reduction.Data.AdmissibleDataCore:188 | 1 | 50 |  |
| `instNeZeroNatM` | Reduction.Data.AdmissibleDataCore:249 | 1 | 50 |  |
| `instNumberFieldE` | Reduction.Data.AdmissibleDataCore:188 | 1 | 48 |  |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:123 | 7 | 1 |  |


## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`hasNormalForm_atRoot`（New.ThetaFunction.FormalGroup.ThetaProducts:436）

閉包：New の宣言 188（定理 132、行数の合計 1999）、Lib の宣言 892、New のモジュール 9。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["NumberTheory.Fields"]
    m0["PrimeDecomposition（22）"]
    m1["PrimePartners（1）"]
  end
  subgraph f1["Setting"]
    m3["FieldsAndPlaces（43）"]
  end
  subgraph f2["Setting.CMConstants"]
    m2["CMCurve（1）"]
  end
  subgraph f3["ThetaFunction.FormalGroup"]
    m4["Exponent（61）"]
    m5["FrobeniusCongruence（23）"]
    m6["NormalForm（9）"]
    m7["Resolution（12）"]
    m8[["⓪ ThetaProducts（16）"]]
  end
  m0 --> m3
  m1 --> m3
  m2 --> m3
  m4 --> m5
  m8 --> m0
  m8 --> m1
  m8 --> m2
  m8 --> m4
  m8 --> m6
  m8 --> m7
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.FormalGroup.ThetaProducts:240 | 34 | 86 |  |
| `CMLattice.exponentAtRoot_spec` | ThetaFunction.FormalGroup.Exponent:845 | 45 | 83 |  |
| `norm_daggerForms_le_one` | ThetaFunction.FormalGroup.ThetaProducts:231 | 8 | 29 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 |  |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.FormalGroup.NormalForm:143 | 25 | 8 |  |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.FormalGroup.ThetaProducts:401 | 30 | 8 |  |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:108 | 21 | 7 |  |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 |  |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.FormalGroup.ThetaProducts:295 | 53 | 6 |  |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.FormalGroup.ThetaProducts:374 | 26 | 5 |  |

### ① 大きさ ≤ s_∞：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Kernels.GaloisJetBounds:316）

閉包：New の宣言 243（定理 175、行数の合計 2743）、Lib の宣言 3221、New のモジュール 13。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Kernels"]
    m0[["① GaloisJetBounds（14）"]]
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
    m8["GaloisConjugation（18）"]
    m9["IntegralVacuum（39）"]
    m10["ShortVectors（4）"]
    m11["TightFrames（39）"]
    m12["VacuumCombinations（1）"]
  end
  m0 --> m8
  m0 --> m12
  m1 --> m6
  m2 --> m1
  m3 --> m5
  m4 --> m6
  m5 --> m4
  m8 --> m3
  m8 --> m9
  m8 --> m10
  m9 --> m5
  m9 --> m7
  m9 --> m11
  m11 --> m2
  m11 --> m4
  m12 --> m9
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Kernels.GaloisJetBounds:176 | 62 | 239 |  |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Kernels.GaloisJetBounds:280 | 35 | 27 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 |  |

### ② 大きさ = s_∞（L 値）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.HeckeValues.PairLiftConjugateNorm:277）

閉包：New の宣言 474（定理 300、行数の合計 5147）、Lib の宣言 5477、New のモジュール 26。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m1["ChosenPlaces（11）"]
    m6["CriticalPairs（11）"]
    m7["LiftWeightsLevelsAndTwists（13）"]
    m8["PrimeDecomposition（60）"]
    m9["WeilData（29）"]
  end
  subgraph f2["NumberTheory.Fields.ChosenPlaces"]
    m2["ArchimedeanGeneratorNorm（1）"]
    m3["ChosenPlaceFamily（2）"]
    m4["ChosenResidueGroupOrders（3）"]
    m5["TwistConductorPlaces（1）"]
  end
  subgraph f3["Setting"]
    m10["AdmissibleData（27）"]
    m13["FieldsAndPlaces（57）"]
    m14["Magnitudes（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m11["CMCurve（3）"]
    m12["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.Vacuum"]
    m15["AdelicRepresentatives（6）"]
    m16["GaloisConjugation（7）"]
    m17["IntegralVacuum（33）"]
    m18["TightFrames（39）"]
  end
  subgraph f6["ThetaLift"]
    m19["AuxiliaryPair（67）"]
  end
  subgraph f7["ThetaLift.HeckeValues"]
    m20["CharacterLiftNorm（23）"]
    m21["CriticalCharacterPairLift（39）"]
    m22[["② PairLiftConjugateNorm（11）"]]
    m23["PairLiftGaloisEquivariance（1）"]
  end
  subgraph f8["ThetaLift.Norms"]
    m24["AdjointThetaLift（17）"]
    m25["VectorKernel（9）"]
  end
  m0 --> m4
  m0 --> m5
  m1 --> m9
  m1 --> m14
  m2 --> m10
  m3 --> m1
  m4 --> m3
  m5 --> m1
  m5 --> m7
  m6 --> m1
  m7 --> m10
  m8 --> m13
  m9 --> m8
  m10 --> m12
  m11 --> m13
  m12 --> m11
  m14 --> m10
  m16 --> m17
  m17 --> m12
  m17 --> m15
  m17 --> m18
  m18 --> m9
  m18 --> m11
  m20 --> m0
  m20 --> m6
  m20 --> m17
  m20 --> m21
  m20 --> m24
  m21 --> m18
  m21 --> m25
  m22 --> m2
  m22 --> m20
  m22 --> m23
  m23 --> m16
  m23 --> m21
  m24 --> m25
  m25 --> m19
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.HeckeValues.PairLiftConjugateNorm:185 | 21 | 353 |  |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | ThetaLift.HeckeValues.PairLiftConjugateNorm:95 | 24 | 301 |  |
| `pairLiftLogConstant_spec` | ThetaLift.HeckeValues.PairLiftConjugateNorm:226 | 50 | 254 |  |
| `vacuumScale_ne_zero` | ThetaFunction.Vacuum.IntegralVacuum:450 | 2 | 155 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.PrimeDecomposition:59 | 11 | 28 |  |
| `bigOmega_pos` | Setting.FieldsAndPlaces:253 | 4 | 16 |  |

### ③ jet の付値 ≥ s_fin：`norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Vacuum.Divisibility:140）

閉包：New の宣言 487（定理 327、行数の合計 5718）、Lib の宣言 3216、New のモジュール 26。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Divisibility"]
    m0["MinorJetDivisibility（25）"]
    m1["NullFrames（28）"]
    m2["PredictedDivisibility（4）"]
  end
  subgraph f1["JetEstimates.Vacuum"]
    m3[["③ Divisibility（1）"]]
  end
  subgraph f2["NumberTheory.Fields"]
    m4["PrimeDecomposition（36）"]
    m5["PrimePartners（1）"]
    m6["WeilData（26）"]
  end
  subgraph f3["NumberTheory.Size"]
    m7["FactorialValuation（1）"]
    m8["ValuationRingRowOperations（7）"]
  end
  subgraph f4["Setting"]
    m11["FieldsAndPlaces（50）"]
  end
  subgraph f5["Setting.CMConstants"]
    m9["CMCurve（3）"]
    m10["VacuumCMConstants（2）"]
  end
  subgraph f6["ThetaFunction.FormalGroup"]
    m12["Exponent（61）"]
    m13["FrobeniusCongruence（23）"]
    m14["NormalForm（22）"]
    m15["Resolution（14）"]
    m16(["⓪ ThetaProducts（16）"])
  end
  subgraph f7["ThetaFunction.Vacuum"]
    m17["AdelicRepresentatives（6）"]
    m18["IntegralVacuum（28）"]
    m19["IntegralVacuumLattice（1）"]
    m20["ShortVectors（44）"]
    m21["StandardDataNormalForm（2）"]
    m22["StandardDataProducts（34）"]
    m23["TightFrames（44）"]
  end
  subgraph f8["YoungDiagram"]
    m24["ProductsOfMinors（2）"]
    m25["TruncatedDiagramCounts（6）"]
  end
  m0 --> m1
  m0 --> m7
  m0 --> m16
  m0 --> m24
  m1 --> m2
  m1 --> m8
  m2 --> m25
  m3 --> m0
  m3 --> m21
  m4 --> m11
  m5 --> m11
  m6 --> m4
  m9 --> m11
  m10 --> m9
  m12 --> m13
  m16 --> m4
  m16 --> m5
  m16 --> m9
  m16 --> m12
  m16 --> m14
  m16 --> m15
  m18 --> m10
  m18 --> m23
  m19 --> m18
  m20 --> m23
  m21 --> m16
  m21 --> m22
  m22 --> m15
  m22 --> m19
  m22 --> m20
  m23 --> m6
  m23 --> m9
  m23 --> m17
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.Vacuum.StandardDataNormalForm:38 | 40 | 410 |  |
| `norm_jet_minorProd_le_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:462 | 86 | 122 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 | ⓪ |
| `mul_norm_schurJet_le_of_minorProd_bound` | JetEstimates.Divisibility.MinorJetDivisibility:600 | 30 | 4 |  |

### ③′ 持ち上げ一本の付値 ≥ s_fin：`mem_raises_predictedDivisibility`（New.JetEstimates.Kernels.ThetaLiftGauge:170）

閉包：New の宣言 502（定理 340、行数の合計 5996）、Lib の宣言 3449、New のモジュール 30。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`、③ `norm_schurJet_jetSeries_le_of_charges`。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm"]
    m0["DiagonalWeight（2）"]
  end
  subgraph f1["JetEstimates.Divisibility"]
    m1["MinorJetDivisibility（26）"]
    m2["NullFrames（28）"]
    m3["PredictedDivisibility（4）"]
  end
  subgraph f2["JetEstimates.Kernels"]
    m4[["③′ ThetaLiftGauge（2）"]]
  end
  subgraph f3["JetEstimates.Vacuum"]
    m5(["③ Divisibility（1）"])
  end
  subgraph f4["NumberTheory.Fields"]
    m6["PrimeDecomposition（36）"]
    m7["PrimePartners（1）"]
    m8["WeilData（26）"]
  end
  subgraph f5["NumberTheory.Size"]
    m9["FactorialValuation（1）"]
    m10["ValuationRingRowOperations（7）"]
  end
  subgraph f6["Setting"]
    m13["FieldsAndPlaces（50）"]
  end
  subgraph f7["Setting.CMConstants"]
    m11["CMCurve（3）"]
    m12["VacuumCMConstants（2）"]
  end
  subgraph f8["ThetaFunction.FormalGroup"]
    m14["Exponent（61）"]
    m15["FrobeniusCongruence（23）"]
    m16["NormalForm（22）"]
    m17["Resolution（14）"]
    m18(["⓪ ThetaProducts（16）"])
  end
  subgraph f9["ThetaFunction.Vacuum"]
    m19["AdelicRepresentatives（6）"]
    m20["IntegralVacuum（28）"]
    m21["IntegralVacuumLattice（1）"]
    m22["ShortVectors（44）"]
    m23["StandardDataNormalForm（2）"]
    m24["StandardDataProducts（34）"]
    m25["StandardDataStability（9）"]
    m26["TightFrames（44）"]
  end
  subgraph f10["ThetaLift.Chain"]
    m27["KernelGauge（1）"]
  end
  subgraph f11["YoungDiagram"]
    m28["ProductsOfMinors（2）"]
    m29["TruncatedDiagramCounts（6）"]
  end
  m0 --> m13
  m1 --> m2
  m1 --> m9
  m1 --> m18
  m1 --> m28
  m2 --> m3
  m2 --> m10
  m3 --> m29
  m4 --> m0
  m4 --> m5
  m4 --> m25
  m4 --> m27
  m5 --> m1
  m5 --> m23
  m6 --> m13
  m7 --> m13
  m8 --> m6
  m11 --> m13
  m12 --> m11
  m14 --> m15
  m18 --> m6
  m18 --> m7
  m18 --> m11
  m18 --> m14
  m18 --> m16
  m18 --> m17
  m20 --> m12
  m20 --> m26
  m21 --> m20
  m22 --> m26
  m23 --> m18
  m23 --> m24
  m24 --> m17
  m24 --> m21
  m24 --> m22
  m25 --> m21
  m26 --> m8
  m26 --> m11
  m26 --> m19
  m27 --> m13
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges` | JetEstimates.Vacuum.Divisibility:140 | 45 | 487 | ③ |
| `omega_mem_raises_of_schurJet_le` | JetEstimates.Kernels.ThetaLiftGauge:58 | 72 | 167 |  |
| `diagonalWeight_one` | AutomorphicForm.DiagonalWeight:32 | 4 | 11 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪、③ |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | 6 | 6 | ⓪、③ |
| `fillingCharge_zero` | JetEstimates.Divisibility.MinorJetDivisibility:287 | 2 | 2 |  |
| `eraseHeightOne_empty` | YoungDiagram.TruncatedDiagramCounts:42 | 3 | 2 | ③ |

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.BoundAttained:441）

閉包：New の宣言 766（定理 561、行数の合計 8092）、Lib の宣言 3233、New のモジュール 27。証明の中で使う別の評価：⓪ `hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ BoundAttained（20）"]]
    m1["Cases（36）"]
  end
  subgraph f1["NumberTheory.Fields"]
    m2["ChosenPlaces（5）"]
    m3["LiftWeightsLevelsAndTwists（3）"]
    m4["PrimeDecomposition（45）"]
    m5["PrimePartners（2）"]
    m6["WeilData（26）"]
  end
  subgraph f2["NumberTheory.Size"]
    m7["LocalPrimeSums（3）"]
    m8["NearPairs（43）"]
  end
  subgraph f3["Setting"]
    m9["AdmissibleData（57）"]
    m12["FieldsAndPlaces（60）"]
    m13["Magnitudes（60）"]
    m14["ScaleAndTowerBounds（1）"]
  end
  subgraph f4["Setting.CMConstants"]
    m10["CMCurve（3）"]
    m11["VacuumCMConstants（2）"]
  end
  subgraph f5["ThetaFunction.FormalGroup"]
    m15["Couplings（41）"]
    m16["Exponent（61）"]
    m17["FrobeniusCongruence（23）"]
    m18["LeastValuation（40）"]
    m19["NormalForm（30）"]
    m20["OneCurve（28）"]
    m21["Resolution（12）"]
    m22(["⓪ ThetaProducts（16）"])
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
  m1 --> m8
  m1 --> m15
  m1 --> m26
  m2 --> m4
  m2 --> m13
  m3 --> m13
  m4 --> m12
  m5 --> m9
  m6 --> m4
  m7 --> m9
  m8 --> m3
  m8 --> m4
  m8 --> m5
  m8 --> m7
  m8 --> m14
  m9 --> m11
  m10 --> m12
  m11 --> m10
  m13 --> m9
  m14 --> m9
  m15 --> m18
  m16 --> m17
  m18 --> m20
  m20 --> m22
  m22 --> m4
  m22 --> m5
  m22 --> m16
  m22 --> m19
  m22 --> m21
  m24 --> m11
  m24 --> m26
  m25 --> m2
  m25 --> m26
  m26 --> m6
  m26 --> m10
  m26 --> m23
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `leastValLE_twelve` | JetEstimates.Sharpness.Cases:671 | 18 | 572 |  |
| `norm_map_mul_intVacuum_le` | JetEstimates.Sharpness.BoundAttained:387 | 45 | 275 |  |
| `levelFrame_spec` | ThetaFunction.Vacuum.ShortVectors:894 | 29 | 270 |  |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.BoundAttained:330 | 56 | 210 |  |
| `weight_add_x_pow_le_two_mul_b` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:77 | 4 | 102 |  |
| `lossProduct_ne_zero` | NumberTheory.Size.NearPairs:214 | 1 | 53 |  |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | 1 | 50 |  |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | 1 | 50 |  |
| `instNumberFieldE` | Setting.AdmissibleData:188 | 1 | 48 |  |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | 1 | 9 | ⓪ |
| `norm_natCast_prod_eq_rpow_neg_sum` | JetEstimates.Sharpness.BoundAttained:124 | 7 | 1 |  |


## grh-snapshot

jet の評価の頂点：⓪ `hasNormalForm_atRoot`（準備：正規形（フロベニウス合同））、① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③ `norm_jet_minorProd_jetSeries_le`（jet の付値 ≥ s_fin）、③′ `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（付値 ≤ s_fin（鋭さ））

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

#### 評価どうしの依存

| 評価 | 証明の中で使う評価 |
|---|---:|
| ⓪ | — |
| ① | — |
| ② | — |
| ③ | ⓪ |
| ③′ | ⓪、③ |
| ④ | ⓪ |

### 上界（根：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`enough_forms`）

使う評価：⓪、①、③、③′（橋の段が直接使うのは ①、③′。⓪、③ は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 17（定理 17）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges` | New.Derivatives.Vacuum.Divisibility:243 | thm | 45 | ⓪ | 4 | indexLe_normalizedPoincare |
| `indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough:376 | thm | 10 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `indexLe_of_mem_image_normalizedPoincare` | New.Reduction.ShortAndEnough:343 | thm | 32 | ⓪③③′ | 15 | indexLe_normalizedPoincare |
| `localRamifiedSourceModule_spec` | New.Reduction.ShortAndEnough:75 | thm | 32 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough:247 | thm | 45 | ① | 18 | span_short_integralRamified_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Divisibility.CompositeLiftSize:104 | thm | 20 | ① | 3 | span_short_integralRamified_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Divisibility.CompositeLiftSize:25 | thm | 78 | ① | 32 | span_short_integralRamified_eq_top |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:373 | thm | 25 | ⓪③③′ | 8 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.LocalDivisibility:219 | thm | 25 | ⓪③③′ | 5 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.LocalDivisibility:184 | thm | 34 | ⓪③③′ | 11 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:245 | thm | 40 | ⓪ | 14 | indexLe_normalizedPoincare |
| `localSourceModule_spec` | New.UpperBound.Divisibility.LocalDivisibility:425 | thm | 80 | ⓪③③′ | 31 | indexLe_normalizedPoincare |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:313 | thm | 68 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.datumTransfer_spec` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:977 | thm | 117 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:1095 | thm | 56 | ⓪ | 8 | indexLe_normalizedPoincare |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:66 | thm | 13 | ⓪③③′ | 7 | indexLe_normalizedPoincare |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ArchimedeanSize:203 | thm | 42 | ① | 32 | span_short_integralRamified_eq_top |

```mermaid
flowchart TD
  subgraph g0["Derivatives.Vacuum"]
    n19["norm_schurJet_jetSeries_le_of_charges"]
  end
  subgraph g1["Reduction.ShortAndEnough"]
    n7[["indexLe_normalizedPoincare"]]
    n8["indexLe_of_mem_image_normalizedPoincare"]
    n9["localRamifiedSourceModule_spec"]
    n12[["span_short_integralRamified_eq_top"]]
  end
  subgraph g2["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.datumTransfer_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n10["localSourceModule_spec"]
    n11["mem_raises_neg_divisibilityBound"]
    n14["weylNormSq_compositeLift_le"]
    n15["weylNormSq_restrictedChain_le"]
  end
  subgraph g3["UpperBound.Size"]
    n13["sqrt_weylNormSq_jetMap_le"]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ hasNormalForm_atRoot"])
    n20(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n18(["③ norm_jet_minorProd_jetSeries_le"])
    n17(["③′ mem_raises_predictedDivisibility"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n19
  n2 --> n1
  n3 --> n4
  n4 --> n11
  n5 --> n6
  n6 --> n2
  n7 --> n8
  n8 --> n9
  n9 --> n10
  n10 --> n0
  n11 --> n17
  n12 --> n14
  n13 --> n20
  n14 --> n15
  n15 --> n13
  n17 --> n18
  n18 --> n16
  n19 -.->|"中の hasNormalForm_jetSeries_atRoot"| n18
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：⓪、①、②（橋の段が直接使うのは ⓪、①、②）。使わない評価：③、③′、④。橋の段の宣言 21（定理 21）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec` | New.Derivatives.Sharpness.BoundAttained:446 | thm | 80 | ⓪ | 10 |
| `hasNormalForm_resolutionForms_atRoot` | New.Derivatives.Sharpness.Cases:229 | thm | 34 | ⓪ | 9 |
| `leastValLE_six_of_isNearPair` | New.Derivatives.Sharpness.Cases:582 | thm | 28 | ⓪ | 8 |
| `leastValLE_twelve` | New.Derivatives.Sharpness.Cases:673 | thm | 18 | ⓪ | 10 |
| `leastValLE_twelve_localPrimeSumTotal_of_le` | New.Derivatives.Sharpness.Cases:611 | thm | 61 | ⓪ | 11 |
| `leastValLE_twelve_of_lt` | New.Derivatives.Sharpness.Cases:537 | thm | 39 | ⓪ | 12 |
| `lowerChain_integral_and_weylNormSq_le` | New.Determinant.AuxiliaryForms.SpanningForms:697 | thm | 88 | ① | 11 |
| `norm_lastPathPeriod_le` | New.Determinant.AuxiliaryForms.SpanningForms:347 | thm | 68 | ① | 32 |
| `span_short_lifts_eq_top` | New.Determinant.AuxiliaryForms.SpanningForms:813 | thm | 21 | ① | 12 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.Determinant.AuxiliaryForms.SpanningForms:313 | thm | 33 | ① | 36 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | New.Determinant.Twist.LongForms:140 | thm | 16 | ⓪①② | 5 |
| `exists_span_isAuxiliaryForm_eq_top` | New.Determinant.Twist.LongForms:57 | thm | 49 | ① | 17 |
| `integral_forms_long` | New.Determinant.Twist.LongForms:212 | thm | 41 | ⓪①② | 25 |
| `heightLe_liftDeterminant_ratio` | New.OneLift.ComparisonHeights.LiftVolumeHeight:766 | thm | 56 | ⓪①② | 34 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.OneLift.HeckeValues.AlgebraicPartSize:136 | thm | 28 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.OneLift.HeckeValues.AlgebraicPartSize:50 | thm | 32 | ① | 14 |
| `heightLe_norm_normalizedPairLift_sq` | New.OneLift.HeckeValues.AlgebraicPartSize:563 | thm | 65 | ② | 32 |
| `algebraicPartMean_spec` | New.OneLift.HeckeValues.TwistedValueHeights:702 | thm | 32 | ① | 4 |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | New.OneLift.HeckeValues.TwistedValueHeights:735 | thm | 164 | ⓪① | 32 |
| `heightLe_inv_heckeValueProd_div` | New.OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 37 | ⓪①② | 8 |
| `heightLe_inv_ratio` | New.OneLift.HeckeValues.TwistedValueHeights:900 | thm | 117 | ⓪①② | 46 |

```mermaid
flowchart TD
  subgraph g0["Derivatives.Sharpness"]
    n7["hasNormalForm_resolutionForms_atRoot"]
    n13["leastValLE_six_of_isNearPair"]
    n14["leastValLE_twelve"]
    n15["leastValLE_twelve_localPrimeSumTotal_of_le"]
    n16["leastValLE_twelve_of_lt"]
    n19["sharpnessVacuumScale_spec"]
  end
  subgraph g1["Determinant.AuxiliaryForms"]
    n17["lowerChain_integral_and_weylNormSq_le"]
    n18["norm_lastPathPeriod_le"]
    n20["span_short_lifts_eq_top"]
    n21["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["Determinant.Twist"]
    n4["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    n6["exists_span_isAuxiliaryForm_eq_top"]
    n12[["integral_forms_long"]]
  end
  subgraph g3["OneLift.ComparisonHeights"]
    n10["heightLe_liftDeterminant_ratio"]
  end
  subgraph g4["OneLift.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
    n3["algebraicPartMean_spec"]
    n5["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    n8["heightLe_inv_heckeValueProd_div"]
    n9["heightLe_inv_ratio"]
    n11["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph gj["jet の評価"]
    n22(["⓪ hasNormalForm_atRoot"])
    n23(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
  end
  n1 --> n2
  n2 --> n23
  n3 --> n1
  n4 --> n10
  n5 --> n3
  n5 --> n19
  n6 --> n20
  n7 --> n22
  n8 --> n9
  n9 --> n5
  n9 --> n11
  n10 --> n8
  n11 --> n0
  n12 --> n4
  n12 --> n6
  n13 --> n7
  n14 --> n15
  n14 --> n16
  n15 --> n13
  n16 --> n7
  n17 --> n18
  n18 --> n21
  n19 --> n14
  n20 --> n17
  n21 --> n23
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


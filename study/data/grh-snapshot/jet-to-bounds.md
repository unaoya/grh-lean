## grh-snapshot

jet の評価の頂点：⓪ `exists_hasNormalForm`（準備：正規形（フロベニウス合同））、① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③ `norm_jet_minorProd_jetSeries_le`（jet の付値 ≥ s_fin）、③′ `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（付値 ≤ s_fin（鋭さ））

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
| `norm_schurJet_jetSeries_le_of_charges` | New.Derivatives.Vacuum.Divisibility:232 | thm | 44 | ⓪ | 4 | indexLe_normalizedPoincare |
| `exists_colengthDvd_gaugeLe_divisibilityError` | New.Reduction.ShortAndEnough:69 | thm | 30 | ⓪③③′ | 1 | indexLe_normalizedPoincare |
| `indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough:385 | thm | 10 | ⓪③③′ | 1 | indexLe_normalizedPoincare |
| `indexLe_of_mem_image_normalizedPoincare` | New.Reduction.ShortAndEnough:353 | thm | 31 | ⓪③③′ | 13 | indexLe_normalizedPoincare |
| `span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough:257 | thm | 45 | ① | 18 | span_short_integralRamified_eq_top |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:376 | thm | 27 | ⓪③③′ | 7 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.LocalDivisibility:222 | thm | 25 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.LocalDivisibility:187 | thm | 34 | ⓪③③′ | 9 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:248 | thm | 40 | ⓪ | 12 | indexLe_normalizedPoincare |
| `exists_colengthDvd_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility:406 | thm | 79 | ⓪③③′ | 30 | indexLe_normalizedPoincare |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:296 | thm | 68 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:886 | thm | 106 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:993 | thm | 53 | ⓪ | 8 | indexLe_normalizedPoincare |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:66 | thm | 13 | ⓪③③′ | 7 | indexLe_normalizedPoincare |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ArchimedeanSize:221 | thm | 42 | ① | 32 | span_short_integralRamified_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.ArchimedeanSize:430 | thm | 22 | ① | 3 | span_short_integralRamified_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.ArchimedeanSize:351 | thm | 78 | ① | 32 | span_short_integralRamified_eq_top |

```mermaid
flowchart TD
  subgraph g0["Derivatives.Vacuum"]
    n19["norm_schurJet_jetSeries_le_of_charges"]
  end
  subgraph g1["Reduction.ShortAndEnough"]
    n8["exists_colengthDvd_gaugeLe_divisibilityError"]
    n9[["indexLe_normalizedPoincare"]]
    n10["indexLe_of_mem_image_normalizedPoincare"]
    n12[["span_short_integralRamified_eq_top"]]
  end
  subgraph g2["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n7["exists_colengthDvd_gaugeLe_compositeLift"]
    n11["mem_raises_neg_divisibilityBound"]
  end
  subgraph g3["UpperBound.Size"]
    n13["sqrt_weylNormSq_jetMap_le"]
    n14["weylNormSq_compositeLift_le"]
    n15["weylNormSq_restrictedChain_le"]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ exists_hasNormalForm"])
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
  n7 --> n0
  n8 --> n7
  n9 --> n10
  n10 --> n8
  n11 --> n17
  n12 --> n14
  n13 --> n20
  n14 --> n15
  n15 --> n13
  n17 --> n18
  n18 --> n16
  n19 -.->|"中の exists_hasNormalForm_jetSeries"| n18
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 15（定理 15）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `exists_lowerChain_integral_and_weylNormSq_le` | New.Determinant.AuxiliaryForms.SpanningForms:672 | thm | 78 | ① | 10 |
| `exists_span_short_lifts_eq_top` | New.Determinant.AuxiliaryForms.SpanningForms:778 | thm | 28 | ① | 11 |
| `norm_lastPathPeriod_le` | New.Determinant.AuxiliaryForms.SpanningForms:327 | thm | 68 | ① | 32 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.Determinant.AuxiliaryForms.SpanningForms:293 | thm | 33 | ① | 36 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | New.Determinant.Twist.LongForms:140 | thm | 16 | ⓪①②④ | 5 |
| `exists_span_isAuxiliaryForm_eq_top` | New.Determinant.Twist.LongForms:57 | thm | 49 | ① | 16 |
| `integral_forms_long` | New.Determinant.Twist.LongForms:212 | thm | 41 | ⓪①②④ | 25 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.OneLift.HeckeValues.AlgebraicPartSize:136 | thm | 28 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.OneLift.HeckeValues.AlgebraicPartSize:50 | thm | 32 | ① | 14 |
| `heightLe_norm_trivialLift_sq` | New.OneLift.HeckeValues.AlgebraicPartSize:496 | thm | 61 | ② | 32 |
| `exists_isTestForm_le_norm_inner_trivialLift` | New.OneLift.HeckeValues.TwistedValueHeights:697 | thm | 159 | ⓪①④ | 30 |
| `exists_root_prod_integralAlgebraicPart` | New.OneLift.HeckeValues.TwistedValueHeights:666 | thm | 30 | ① | 4 |
| `heightLe_inv_heckeValueProd_div` | New.OneLift.HeckeValues.TwistedValueHeights:1091 | thm | 37 | ⓪①②④ | 8 |
| `heightLe_inv_ratio` | New.OneLift.HeckeValues.TwistedValueHeights:857 | thm | 114 | ⓪①②④ | 45 |
| `heightLe_liftDeterminant_ratio` | New.OneLift.LiftVolumeHeight:727 | thm | 58 | ⓪①②④ | 34 |

```mermaid
flowchart TD
  subgraph g0["Determinant.AuxiliaryForms"]
    n5["exists_lowerChain_integral_and_weylNormSq_le"]
    n9["exists_span_short_lifts_eq_top"]
    n15["norm_lastPathPeriod_le"]
    n16["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g1["Determinant.Twist"]
    n3["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    n8["exists_span_isAuxiliaryForm_eq_top"]
    n14[["integral_forms_long"]]
  end
  subgraph g2["OneLift.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
    n4["exists_isTestForm_le_norm_inner_trivialLift"]
    n6["exists_root_prod_integralAlgebraicPart"]
    n10["heightLe_inv_heckeValueProd_div"]
    n11["heightLe_inv_ratio"]
    n13["heightLe_norm_trivialLift_sq"]
  end
  subgraph g3["OneLift.LiftVolumeHeight"]
    n12["heightLe_liftDeterminant_ratio"]
  end
  subgraph gj["jet の評価"]
    n17(["⓪ exists_hasNormalForm"])
    n18(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize"])
    n7(["④ exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"])
  end
  n1 --> n2
  n2 --> n18
  n3 --> n12
  n4 --> n6
  n4 --> n7
  n5 --> n15
  n6 --> n1
  n7 --> n17
  n8 --> n9
  n9 --> n5
  n10 --> n11
  n11 --> n4
  n11 --> n13
  n12 --> n10
  n13 --> n0
  n14 --> n3
  n14 --> n8
  n15 --> n16
  n16 --> n18
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


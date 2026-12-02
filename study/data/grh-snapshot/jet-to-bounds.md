## grh-snapshot

jet の評価の頂点：⓪ `hasNormalForm_atRoot`（準備：正規形（フロベニウス合同））、① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③ `norm_schurJet_jetSeries_le_of_charges`（jet の付値 ≥ s_fin）、③′ `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `sharpnessVacuumScale_spec`（付値 ≤ s_fin（鋭さ））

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

### 上界（根：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`exists_le_finrank_iSup_map_goodPoincare`）

使う評価：⓪、①、③、③′（橋の段が直接使うのは ①、③、③′。⓪ は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 23（定理 23）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.JetEstimates.Divisibility.NeighborLiftValuation:265 | thm | 68 | ⓪③ | 14 | indexLe_normalizedPoincare |
| `mem_raises_neg_divisibilityBound` | New.JetEstimates.Divisibility.StandardLiftValuation:26 | thm | 13 | ⓪③③′ | 7 | indexLe_normalizedPoincare |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:95 | thm | 25 | ⓪③③′ | 8 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:26 | thm | 35 | ⓪③ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.datumTransfer_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:154 | thm | 118 | ⓪③ | 15 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:273 | thm | 56 | ⓪③ | 8 | indexLe_normalizedPoincare |
| `localSourceModule_spec` | New.UpperBound.Divisibility.LocalDivisibility:109 | thm | 92 | ⓪③③′ | 38 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.RestrictedChainValuation:106 | thm | 22 | ⓪③③′ | 5 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.RestrictedChainValuation:77 | thm | 28 | ⓪③③′ | 11 | indexLe_normalizedPoincare |
| `span_short_integralRamified_eq_top` | New.UpperBound.NormalizedPoincare:123 | thm | 20 | ① | 3 | span_short_integralRamified_eq_top |
| `normSqAt_projectedPoincare_le` | New.UpperBound.ProjectedPoincareNorm:42 | thm | 36 | ① | 5 | span_short_integralRamified_eq_top |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ChainSize:52 | thm | 24 | ① | 26 | span_short_integralRamified_eq_top |
| `translateDatum_mem_conjGrowth` | New.UpperBound.Size.ChainSize:37 | thm | 14 | ① | 7 | span_short_integralRamified_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:77 | thm | 42 | ① | 11 | span_short_integralRamified_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:149 | thm | 20 | ① | 3 | span_short_integralRamified_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:93 | thm | 44 | ① | 23 | span_short_integralRamified_eq_top |
| `colengthDvd_comap_normalizedPoincare` | New.UpperBound.TheoremAIndex:108 | thm | 12 | ⓪③③′ | 4 | indexLe_normalizedPoincare |
| `indexAtLe_normalizedPoincare` | New.UpperBound.TheoremAIndex:131 | thm | 8 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `indexAtLe_normalizedPoincare_le_allowedLoss` | New.UpperBound.TheoremAIndex:180 | thm | 11 | ⓪③③′ | 4 | indexLe_normalizedPoincare |
| `indexAtLe_of_mem_image_normalizedPoincare` | New.UpperBound.TheoremAIndex:121 | thm | 9 | ⓪③③′ | 4 | indexLe_normalizedPoincare |
| `indexLe_normalizedPoincare` | New.UpperBound.TheoremAIndex:192 | thm | 19 | ⓪③③′ | 12 | indexLe_normalizedPoincare |
| `localSourceExponent_le_allowedLoss_mul_finrank` | New.UpperBound.TheoremAIndex:174 | thm | 5 | ⓪③③′ | 2 | indexLe_normalizedPoincare |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:24 | thm | 16 | ① | 3 | span_short_integralRamified_eq_top |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.Divisibility"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n14["mem_raises_neg_divisibilityBound"]
  end
  subgraph g1["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n2["IsWeakChainDatum.datumTransfer_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n13["localSourceModule_spec"]
  end
  subgraph g2["UpperBound.NormalizedPoincare"]
    n17[["span_short_integralRamified_eq_top"]]
  end
  subgraph g3["UpperBound.ProjectedPoincareNorm"]
    n15["normSqAt_projectedPoincare_le"]
  end
  subgraph g4["UpperBound.Size"]
    n18["sqrt_weylNormSq_jetMap_le"]
    n19["translateDatum_mem_conjGrowth"]
    n20["weylNormSq_chainCombination_le"]
    n21["weylNormSq_compositeLift_le"]
    n22["weylNormSq_restrictedChain_le"]
  end
  subgraph g5["UpperBound.TheoremAIndex"]
    n7["colengthDvd_comap_normalizedPoincare"]
    n8["indexAtLe_normalizedPoincare"]
    n9["indexAtLe_normalizedPoincare_le_allowedLoss"]
    n10["indexAtLe_of_mem_image_normalizedPoincare"]
    n11[["indexLe_normalizedPoincare"]]
    n12["localSourceExponent_le_allowedLoss_mul_finrank"]
  end
  subgraph g6["UpperBound.TheoremASpanning"]
    n16["span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  end
  subgraph gj["jet の評価"]
    n23(["⓪ hasNormalForm_atRoot"])
    n26(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n25(["③ norm_schurJet_jetSeries_le_of_charges"])
    n24(["③′ mem_raises_predictedDivisibility"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n25
  n2 --> n1
  n3 --> n4
  n4 --> n14
  n5 --> n6
  n6 --> n2
  n7 --> n13
  n8 --> n10
  n9 --> n8
  n9 --> n12
  n10 --> n7
  n11 --> n9
  n12 --> n13
  n13 --> n0
  n14 --> n24
  n15 --> n21
  n16 --> n15
  n17 --> n16
  n18 --> n19
  n19 --> n26
  n20 --> n18
  n21 --> n22
  n22 --> n20
  n24 --> n25
  n25 --> n23
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 16（定理 16）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:109 | thm | 29 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:23 | thm | 32 | ① | 14 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:728 | thm | 88 | ① | 11 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.SpanningForms:365 | thm | 68 | ① | 32 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:844 | thm | 21 | ① | 12 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.SpanningForms:330 | thm | 34 | ① | 36 |
| `heightLe_liftDeterminant_ratio` | New.LowerBound.ComparisonHeights.LiftVolumeHeight:784 | thm | 48 | ⓪①②④ | 33 |
| `algebraicPartMean_spec` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:733 | thm | 32 | ① | 4 |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:766 | thm | 164 | ⓪①④ | 32 |
| `heightLe_inv_heckeValueProd_div` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:1175 | thm | 37 | ⓪①②④ | 8 |
| `heightLe_inv_ratio` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:931 | thm | 125 | ⓪①②④ | 46 |
| `heightLe_norm_normalizedPairLift_sq` | New.LowerBound.HeckeValues.LiftHeights:91 | thm | 65 | ② | 32 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | New.LowerBound.Twist.LongForms:147 | thm | 16 | ⓪①②④ | 5 |
| `exists_span_isAuxiliaryForm_eq_top` | New.LowerBound.Twist.LongForms:64 | thm | 49 | ① | 17 |
| `integral_forms_long` | New.LowerBound.Twist.LongForms:266 | thm | 18 | ⓪①②④ | 1 |
| `integral_forms_long_of_signedIndexAtLe` | New.LowerBound.Twist.LongForms:221 | thm | 44 | ⓪①②④ | 22 |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n13["lowerChain_integral_and_weylNormSq_le"]
    n14["norm_lastPathPeriod_le"]
    n16["span_short_lifts_eq_top"]
    n17["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.ComparisonHeights"]
    n9["heightLe_liftDeterminant_ratio"]
  end
  subgraph g3["LowerBound.HeckeValues"]
    n3["algebraicPartMean_spec"]
    n5["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    n7["heightLe_inv_heckeValueProd_div"]
    n8["heightLe_inv_ratio"]
    n10["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph g4["LowerBound.Twist"]
    n4["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    n6["exists_span_isAuxiliaryForm_eq_top"]
    n11[["integral_forms_long"]]
    n12["integral_forms_long_of_signedIndexAtLe"]
  end
  subgraph gj["jet の評価"]
    n18(["⓪ hasNormalForm_atRoot"])
    n19(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
    n15(["④ sharpnessVacuumScale_spec"])
  end
  n1 --> n2
  n2 --> n19
  n3 --> n1
  n4 --> n9
  n5 --> n3
  n5 --> n15
  n6 --> n16
  n7 --> n8
  n8 --> n5
  n8 --> n10
  n9 --> n7
  n10 --> n0
  n11 --> n12
  n12 --> n4
  n12 --> n6
  n13 --> n14
  n14 --> n17
  n15 --> n18
  n16 --> n13
  n17 --> n19
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


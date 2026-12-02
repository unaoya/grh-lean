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

### 上界（根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`signedIndexAtLe_projectedPoincare`、`exists_le_finrank_iSup_map_goodPoincare`）

使う評価：⓪、①、③、③′（橋の段が直接使うのは ①、③、③′。⓪ は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 17（定理 17）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.JetEstimates.Divisibility.NeighborLiftValuation:265 | thm | 68 | ⓪③ | 14 | signedIndexAtLe_projectedPoincare |
| `mem_raises_neg_divisibilityBound` | New.JetEstimates.Divisibility.StandardLiftValuation:26 | thm | 13 | ⓪③③′ | 7 | signedIndexAtLe_projectedPoincare |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:95 | thm | 25 | ⓪③③′ | 8 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:26 | thm | 35 | ⓪③ | 14 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.datumTransfer_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:154 | thm | 118 | ⓪③ | 15 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:273 | thm | 56 | ⓪③ | 8 | signedIndexAtLe_projectedPoincare |
| `localSourceModule_spec` | New.UpperBound.Divisibility.LocalDivisibility:109 | thm | 92 | ⓪③③′ | 38 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.RestrictedChainValuation:106 | thm | 22 | ⓪③③′ | 5 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.RestrictedChainValuation:77 | thm | 28 | ⓪③③′ | 11 | signedIndexAtLe_projectedPoincare |
| `signedIndexAtLe_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex:97 | thm | 20 | ⓪③③′ | 6 | signedIndexAtLe_projectedPoincare |
| `_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex:83 | thm | 13 | ⓪③③′ | 4 | signedIndexAtLe_projectedPoincare |
| `normSqAt_projectedPoincare_le` | New.UpperBound.ProjectedPoincareNorm:42 | thm | 41 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `translateDatum_mem_conjGrowth` | New.UpperBound.Size.ChainSize:38 | thm | 14 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:63 | thm | 33 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:176 | thm | 12 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:128 | thm | 33 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:24 | thm | 20 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.Divisibility"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n8["mem_raises_neg_divisibilityBound"]
  end
  subgraph g1["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n2["IsWeakChainDatum.datumTransfer_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n7["localSourceModule_spec"]
  end
  subgraph g2["UpperBound.ProjectedPoincareIndex"]
    n10[["signedIndexAtLe_projectedPoincare"]]
    n20["_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare"]
  end
  subgraph g3["UpperBound.ProjectedPoincareNorm"]
    n9["normSqAt_projectedPoincare_le"]
  end
  subgraph g4["UpperBound.Size"]
    n12["translateDatum_mem_conjGrowth"]
    n13["weylNormSq_chainCombination_le"]
    n14["weylNormSq_compositeLift_le"]
    n15["weylNormSq_restrictedChain_le"]
  end
  subgraph g5["UpperBound.TheoremASpanning"]
    n11[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ hasNormalForm_atRoot"])
    n19(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n18(["③ norm_schurJet_jetSeries_le_of_charges"])
    n17(["③′ mem_raises_predictedDivisibility"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n18
  n2 --> n1
  n3 --> n4
  n4 --> n8
  n5 --> n6
  n6 --> n2
  n7 --> n0
  n8 --> n17
  n9 --> n14
  n10 --> n20
  n11 --> n9
  n12 --> n19
  n13 --> n12
  n14 --> n15
  n15 --> n13
  n17 --> n18
  n18 --> n16
  n20 --> n7
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long_of_signedIndexAtLe`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 14（定理 14）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:109 | thm | 29 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:23 | thm | 32 | ① | 14 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:712 | thm | 88 | ① | 11 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.SpanningForms:349 | thm | 68 | ① | 32 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:828 | thm | 21 | ① | 12 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.SpanningForms:314 | thm | 34 | ① | 36 |
| `heightLe_liftDeterminant_ratio` | New.LowerBound.ComparisonHeights.LiftVolumeHeight:791 | thm | 44 | ⓪①②④ | 16 |
| `algebraicPartMean_spec` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:719 | thm | 32 | ① | 4 |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:752 | thm | 164 | ⓪①④ | 32 |
| `heightLe_inv_heckeValueProd_div` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:1165 | thm | 37 | ⓪①②④ | 8 |
| `heightLe_inv_ratio` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:923 | thm | 123 | ⓪①②④ | 32 |
| `heightLe_norm_normalizedPairLift_sq` | New.LowerBound.HeckeValues.LiftHeights:90 | thm | 64 | ② | 17 |
| `exists_span_isAuxiliaryForm_eq_top` | New.LowerBound.Twist.LongForms:67 | thm | 46 | ① | 9 |
| `integral_forms_long_of_signedIndexAtLe` | New.LowerBound.Twist.LongForms:191 | thm | 49 | ⓪①②④ | 15 |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n11["lowerChain_integral_and_weylNormSq_le"]
    n12["norm_lastPathPeriod_le"]
    n14["span_short_lifts_eq_top"]
    n15["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.ComparisonHeights"]
    n8["heightLe_liftDeterminant_ratio"]
  end
  subgraph g3["LowerBound.HeckeValues"]
    n3["algebraicPartMean_spec"]
    n4["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    n6["heightLe_inv_heckeValueProd_div"]
    n7["heightLe_inv_ratio"]
    n9["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph g4["LowerBound.Twist"]
    n5["exists_span_isAuxiliaryForm_eq_top"]
    n10[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ hasNormalForm_atRoot"])
    n17(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
    n13(["④ sharpnessVacuumScale_spec"])
  end
  n1 --> n2
  n2 --> n17
  n3 --> n1
  n4 --> n3
  n4 --> n13
  n5 --> n14
  n6 --> n7
  n7 --> n4
  n7 --> n9
  n8 --> n6
  n9 --> n0
  n10 --> n5
  n10 --> n8
  n11 --> n12
  n12 --> n15
  n13 --> n16
  n14 --> n11
  n15 --> n17
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


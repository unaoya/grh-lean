## grh-snapshot

jet の評価の頂点：⓪ `hasNormalForm_atRoot`（準備：正規形（フロベニウス合同））、① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③ `norm_jet_minorProd_jetSeries_le`（jet の付値 ≥ s_fin）、③′ `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `sharpnessVacuumScale_spec`（付値 ≤ s_fin（鋭さ））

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

使う評価：⓪、①、③、③′（橋の段が直接使うのは ①、③′。⓪、③ は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 18（定理 18）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges` | New.JetEstimates.Vacuum.Divisibility:243 | thm | 45 | ⓪ | 4 | indexLe_normalizedPoincare |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:319 | thm | 68 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.datumTransfer_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:944 | thm | 117 | ⓪ | 14 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:1062 | thm | 56 | ⓪ | 8 | indexLe_normalizedPoincare |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:73 | thm | 13 | ⓪③③′ | 7 | indexLe_normalizedPoincare |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:320 | thm | 25 | ⓪③③′ | 8 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.LocalDivisibility:219 | thm | 25 | ⓪③③′ | 5 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.LocalDivisibility:184 | thm | 34 | ⓪③③′ | 11 | indexLe_normalizedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:245 | thm | 40 | ⓪ | 14 | indexLe_normalizedPoincare |
| `localSourceModule_spec` | New.UpperBound.Divisibility.LocalDivisibility:372 | thm | 79 | ⓪③③′ | 31 | indexLe_normalizedPoincare |
| `localRamifiedSourceModule_spec` | New.UpperBound.Divisibility.RamifiedSources:38 | thm | 32 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ChainSize:99 | thm | 42 | ① | 32 | span_short_integralRamified_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:211 | thm | 56 | ① | 12 | span_short_integralRamified_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:269 | thm | 20 | ① | 3 | span_short_integralRamified_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:224 | thm | 44 | ① | 22 | span_short_integralRamified_eq_top |
| `indexLe_normalizedPoincare` | New.UpperBound.TheoremAIndex:98 | thm | 10 | ⓪③③′ | 3 | indexLe_normalizedPoincare |
| `indexLe_of_mem_image_normalizedPoincare` | New.UpperBound.TheoremAIndex:65 | thm | 32 | ⓪③③′ | 15 | indexLe_normalizedPoincare |
| `span_short_integralRamified_eq_top` | New.UpperBound.TheoremASpanning:28 | thm | 45 | ① | 18 | span_short_integralRamified_eq_top |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.Vacuum"]
    n20["norm_schurJet_jetSeries_le_of_charges"]
  end
  subgraph g1["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.datumTransfer_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n9["localRamifiedSourceModule_spec"]
    n10["localSourceModule_spec"]
    n11["mem_raises_neg_divisibilityBound"]
  end
  subgraph g2["UpperBound.Size"]
    n13["sqrt_weylNormSq_jetMap_le"]
    n14["weylNormSq_chainCombination_le"]
    n15["weylNormSq_compositeLift_le"]
    n16["weylNormSq_restrictedChain_le"]
  end
  subgraph g3["UpperBound.TheoremAIndex"]
    n7[["indexLe_normalizedPoincare"]]
    n8["indexLe_of_mem_image_normalizedPoincare"]
  end
  subgraph g4["UpperBound.TheoremASpanning"]
    n12[["span_short_integralRamified_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n17(["⓪ hasNormalForm_atRoot"])
    n21(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n19(["③ norm_jet_minorProd_jetSeries_le"])
    n18(["③′ mem_raises_predictedDivisibility"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n20
  n2 --> n1
  n3 --> n4
  n4 --> n11
  n5 --> n6
  n6 --> n2
  n7 --> n8
  n8 --> n9
  n9 --> n10
  n10 --> n0
  n11 --> n18
  n12 --> n15
  n13 --> n21
  n14 --> n13
  n15 --> n16
  n16 --> n14
  n18 --> n19
  n19 --> n17
  n20 -.->|"中の hasNormalForm_jetSeries_atRoot"| n19
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 15（定理 15）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:108 | thm | 28 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.JetEstimates.HeckeValues.AlgebraicPartJetBounds:22 | thm | 32 | ① | 14 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:732 | thm | 88 | ① | 11 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.SpanningForms:369 | thm | 68 | ① | 32 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:848 | thm | 21 | ① | 12 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.SpanningForms:335 | thm | 33 | ① | 36 |
| `heightLe_liftDeterminant_ratio` | New.LowerBound.ComparisonHeights.LiftVolumeHeight:766 | thm | 56 | ⓪①②④ | 35 |
| `algebraicPartMean_spec` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:733 | thm | 32 | ① | 4 |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:766 | thm | 164 | ⓪①④ | 32 |
| `heightLe_inv_heckeValueProd_div` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:1167 | thm | 37 | ⓪①②④ | 8 |
| `heightLe_inv_ratio` | New.LowerBound.HeckeValues.HeckeRatioHeightBounds:931 | thm | 117 | ⓪①②④ | 46 |
| `heightLe_norm_normalizedPairLift_sq` | New.LowerBound.HeckeValues.LiftHeights:91 | thm | 65 | ② | 32 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | New.LowerBound.Twist.LongForms:159 | thm | 16 | ⓪①②④ | 5 |
| `exists_span_isAuxiliaryForm_eq_top` | New.LowerBound.Twist.LongForms:76 | thm | 49 | ① | 17 |
| `integral_forms_long` | New.LowerBound.Twist.LongForms:231 | thm | 41 | ⓪①②④ | 26 |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n12["lowerChain_integral_and_weylNormSq_le"]
    n13["norm_lastPathPeriod_le"]
    n15["span_short_lifts_eq_top"]
    n16["sqrt_weylNormSq_lastPathKernel_le"]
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
  end
  subgraph gj["jet の評価"]
    n17(["⓪ hasNormalForm_atRoot"])
    n18(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
    n14(["④ sharpnessVacuumScale_spec"])
  end
  n1 --> n2
  n2 --> n18
  n3 --> n1
  n4 --> n9
  n5 --> n3
  n5 --> n14
  n6 --> n15
  n7 --> n8
  n8 --> n5
  n8 --> n10
  n9 --> n7
  n10 --> n0
  n11 --> n4
  n11 --> n6
  n12 --> n13
  n13 --> n16
  n14 --> n17
  n15 --> n12
  n16 --> n18
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


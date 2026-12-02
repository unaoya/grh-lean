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
| ③′ | ⓪ |
| ④ | ⓪ |

### 上界（根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`signedIndexAtLe_projectedPoincare`、`exists_few_translates_finrank_map_ge`）

使う評価：⓪、①（橋の段が直接使うのは ⓪、①）。使わない評価：②、③、③′、④。橋の段の宣言 22（定理 22）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | New.JetEstimates.Divisibility.VacuumJetBounds:140 | thm | 44 | ⓪ | 5 | signedIndexAtLe_projectedPoincare |
| `hasNormalForm_jetSeries_atRoot` | New.ThetaFunction.JetNormalForm:116 | thm | 40 | ⓪ | 9 | signedIndexAtLe_projectedPoincare |
| `mem_raises_predictedDivisibility_factorialLoss` | New.ThetaLift.Kernels.SchurJetGauge:168 | thm | 21 | ⓪ | 6 | signedIndexAtLe_projectedPoincare |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:95 | thm | 25 | ⓪ | 8 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:26 | thm | 35 | ⓪ | 14 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.datumTransferProduct_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:166 | thm | 120 | ⓪ | 16 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:287 | thm | 56 | ⓪ | 8 | signedIndexAtLe_projectedPoincare |
| `localSourceModule_spec` | New.UpperBound.Divisibility.LocalDivisibility:111 | thm | 91 | ⓪ | 38 | signedIndexAtLe_projectedPoincare |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.NeighborLiftValuation:380 | thm | 76 | ⓪ | 18 | signedIndexAtLe_projectedPoincare |
| `omega_ofSplitPlaces_mem_raises_of_neighbors` | New.UpperBound.Divisibility.NeighborLiftValuation:283 | thm | 79 | ⓪ | 8 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.RestrictedChainValuation:106 | thm | 22 | ⓪ | 5 | signedIndexAtLe_projectedPoincare |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.RestrictedChainValuation:77 | thm | 28 | ⓪ | 11 | signedIndexAtLe_projectedPoincare |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.StandardLiftValuation:50 | thm | 13 | ⓪ | 6 | signedIndexAtLe_projectedPoincare |
| `mem_raises_neg_divisibilityBound_of_standardData` | New.UpperBound.Divisibility.StandardLiftValuation:23 | thm | 17 | ⓪ | 3 | signedIndexAtLe_projectedPoincare |
| `signedIndexAtLe_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex:106 | thm | 20 | ⓪ | 6 | signedIndexAtLe_projectedPoincare |
| `_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex:91 | thm | 13 | ⓪ | 4 | signedIndexAtLe_projectedPoincare |
| `normSqAt_projectedPoincare_le` | New.UpperBound.ProjectedPoincareNorm:46 | thm | 41 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `translateDatum_mem_conjGrowth` | New.UpperBound.Size.ChainSize:39 | thm | 14 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:64 | thm | 33 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:168 | thm | 12 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:120 | thm | 33 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:28 | thm | 18 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

```mermaid
flowchart TD
  subgraph g0["JetEstimates.Divisibility"]
    n19["norm_schurJet_jetSeries_le_of_charges_factorialLoss"]
  end
  subgraph g1["ThetaFunction.JetNormalForm"]
    n17["hasNormalForm_jetSeries_atRoot"]
  end
  subgraph g2["ThetaLift.Kernels"]
    n18["mem_raises_predictedDivisibility_factorialLoss"]
  end
  subgraph g3["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.datumTransferProduct_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n7["localSourceModule_spec"]
    n8["mem_raises_neg_divisibilityBound"]
    n21["mem_raises_neg_divisibilityBound_of_standardData"]
    n22["omega_ofSplitPlaces_mem_raises_of_neighbors"]
  end
  subgraph g4["UpperBound.ProjectedPoincareIndex"]
    n10[["signedIndexAtLe_projectedPoincare"]]
    n23["_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare"]
  end
  subgraph g5["UpperBound.ProjectedPoincareNorm"]
    n9["normSqAt_projectedPoincare_le"]
  end
  subgraph g6["UpperBound.Size"]
    n12["translateDatum_mem_conjGrowth"]
    n13["weylNormSq_chainCombination_le"]
    n14["weylNormSq_compositeLift_le"]
    n15["weylNormSq_restrictedChain_le"]
  end
  subgraph g7["UpperBound.TheoremASpanning"]
    n11[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ hasNormalForm_atRoot"])
    n20(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n22
  n2 --> n1
  n3 --> n4
  n4 --> n8
  n5 --> n6
  n6 --> n2
  n7 --> n0
  n8 --> n21
  n9 --> n14
  n10 --> n23
  n11 --> n9
  n12 --> n20
  n13 --> n12
  n14 --> n15
  n15 --> n13
  n17 --> n16
  n18 --> n19
  n19 --> n17
  n21 --> n18
  n22 --> n19
  n23 --> n7
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long_of_signedIndexAtLe`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 16（定理 16）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | New.LowerBound.AuxiliaryFormSpanning:43 | thm | 45 | ① | 8 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:713 | thm | 88 | ① | 11 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.SpanningForms:350 | thm | 68 | ① | 32 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:829 | thm | 21 | ① | 12 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.SpanningForms:315 | thm | 34 | ① | 36 |
| `heightLe_inv_heckeValueProd_div` | New.LowerBound.HeckeValues.InverseRatioHeight:203 | thm | 39 | ⓪①②④ | 10 |
| `heightLe_inv_ratio` | New.LowerBound.HeckeValues.InverseRatioHeight:77 | thm | 125 | ⓪①②④ | 33 |
| `algebraicPartMean_spec` | New.LowerBound.HeckeValues.TestFormPairings:672 | thm | 32 | ① | 4 |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | New.LowerBound.HeckeValues.TestFormPairings:705 | thm | 164 | ⓪①④ | 33 |
| `heightLe_norm_normalizedPairLift_sq` | New.LowerBound.HeckeValues.UntwistedLiftNormHeight:90 | thm | 64 | ② | 17 |
| `heightLe_liftDeterminant_ratio` | New.LowerBound.LiftDeterminantHeight:79 | thm | 48 | ⓪①②④ | 20 |
| `integral_forms_long_of_signedIndexAtLe` | New.LowerBound.TheoremC:52 | thm | 52 | ⓪①②④ | 16 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.ThetaLift.HeckeValues.AlgebraicPartJetBounds:217 | thm | 23 | ① | 21 |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | New.ThetaLift.HeckeValues.AlgebraicPartJetBounds:187 | thm | 29 | ① | 6 |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | New.ThetaLift.HeckeValues.AlgebraicPartJetBounds:87 | thm | 57 | ① | 1 |
| `_private.New.ThetaLift.HeckeValues.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | New.ThetaLift.HeckeValues.AlgebraicPartJetBounds:30 | thm | 49 | ① | 10 |

```mermaid
flowchart TD
  subgraph g0["LowerBound.AuxiliaryFormSpanning"]
    n13["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n10["lowerChain_integral_and_weylNormSq_le"]
    n11["norm_lastPathPeriod_le"]
    n14["span_short_lifts_eq_top"]
    n15["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.HeckeValues"]
    n3["algebraicPartMean_spec"]
    n4["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    n5["heightLe_inv_heckeValueProd_div"]
    n6["heightLe_inv_ratio"]
    n8["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph g3["LowerBound.LiftDeterminantHeight"]
    n7["heightLe_liftDeterminant_ratio"]
  end
  subgraph g4["LowerBound.TheoremC"]
    n9[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph g5["ThetaLift.HeckeValues"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    n18["norm_map_integralAlgebraicPart_le_of_flatLift"]
    n19["_private.New.ThetaLift.HeckeValues.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph gj["jet の評価"]
    n16(["⓪ hasNormalForm_atRoot"])
    n17(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
    n12(["④ sharpnessVacuumScale_spec"])
  end
  n1 --> n2
  n2 --> n18
  n3 --> n1
  n4 --> n3
  n4 --> n12
  n5 --> n6
  n6 --> n4
  n6 --> n8
  n7 --> n5
  n8 --> n0
  n9 --> n7
  n9 --> n13
  n10 --> n11
  n11 --> n15
  n12 --> n16
  n13 --> n14
  n14 --> n10
  n15 --> n17
  n18 --> n19
  n19 --> n17
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


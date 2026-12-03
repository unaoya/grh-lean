## grh-snapshot

jet の評価の頂点：⓪ `hasNormalForm_atRoot`（準備：正規形（フロベニウス合同））、① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（大きさ = s_∞（L 値））、③ `norm_schurJet_jetSeries_le_of_charges`（jet の付値 ≥ s_fin）、③′ `mem_raises_predictedDivisibility_factorialLoss`（持ち上げ一本の付値 ≥ s_fin）、④ `sharpnessVacuumScale_spec`（付値 ≤ s_fin（鋭さ））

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

### 上界（根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`targetIndexNorm_projectedPoincare_le`、`exists_few_translates_finrank_map_ge`）

使う評価：⓪、①、③′（橋の段が直接使うのは ①、③′。⓪ は別の評価の証明の中でだけ使う）。使わない評価：②、③、④。橋の段の宣言 19（定理 19）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:116 | thm | 22 | ⓪③′ | 7 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:85 | thm | 29 | ⓪ | 12 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.datumTransferProduct_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:168 | thm | 120 | ⓪ | 16 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:289 | thm | 56 | ⓪ | 8 | targetIndexNorm_projectedPoincare_le |
| `localSourceModule_gauge` | New.UpperBound.Divisibility.LocalDivisibility:102 | thm | 52 | ⓪③′ | 27 | targetIndexNorm_projectedPoincare_le |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.NeighborLiftValuation:362 | thm | 83 | ⓪ | 16 | targetIndexNorm_projectedPoincare_le |
| `omega_ofSplitPlaces_mem_raises_of_neighbors` | New.UpperBound.Divisibility.NeighborLiftValuation:265 | thm | 79 | ⓪ | 8 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.RestrictedChainValuation:104 | thm | 23 | ⓪③′ | 5 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.RestrictedChainValuation:76 | thm | 27 | ⓪③′ | 10 | targetIndexNorm_projectedPoincare_le |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.StandardLiftValuation:55 | thm | 13 | ⓪③′ | 6 | targetIndexNorm_projectedPoincare_le |
| `mem_raises_neg_divisibilityBound_of_standardData` | New.UpperBound.Divisibility.StandardLiftValuation:25 | thm | 20 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `targetIndexNorm_projectedPoincare_le` | New.UpperBound.ProjectedPoincareMinors:125 | thm | 78 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `zpow_smul_projectedPoincare_lift_mem_lattice` | New.UpperBound.ProjectedPoincareMinors:42 | thm | 13 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `normSqAt_projectedPoincare_le` | New.UpperBound.ProjectedPoincareNorm:46 | thm | 39 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `translateDatum_mem_conjGrowth` | New.UpperBound.Size.ChainSize:39 | thm | 14 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:65 | thm | 34 | ① | 7 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:150 | thm | 20 | ① | 5 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:116 | thm | 33 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:28 | thm | 18 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

```mermaid
flowchart TD
  subgraph g0["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.datumTransferProduct_spec"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n7["localSourceModule_gauge"]
    n8["mem_raises_neg_divisibilityBound"]
    n20["mem_raises_neg_divisibilityBound_of_standardData"]
    n21["omega_ofSplitPlaces_mem_raises_of_neighbors"]
  end
  subgraph g1["UpperBound.ProjectedPoincareMinors"]
    n11[["targetIndexNorm_projectedPoincare_le"]]
    n16["zpow_smul_projectedPoincare_lift_mem_lattice"]
  end
  subgraph g2["UpperBound.ProjectedPoincareNorm"]
    n9["normSqAt_projectedPoincare_le"]
  end
  subgraph g3["UpperBound.Size"]
    n12["translateDatum_mem_conjGrowth"]
    n13["weylNormSq_chainCombination_le"]
    n14["weylNormSq_compositeLift_le"]
    n15["weylNormSq_restrictedChain_le"]
  end
  subgraph g4["UpperBound.TheoremASpanning"]
    n10[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n17(["⓪ hasNormalForm_atRoot"])
    n19(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n18(["③′ mem_raises_predictedDivisibility_factorialLoss"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n21
  n2 --> n1
  n3 --> n4
  n4 --> n8
  n5 --> n6
  n6 --> n2
  n7 --> n0
  n8 --> n20
  n9 --> n14
  n10 --> n9
  n11 --> n16
  n12 --> n19
  n13 --> n12
  n14 --> n15
  n15 --> n13
  n16 --> n7
  n18 --> n17
  n20 --> n18
  n21 -.->|"中の norm_schurJet_jetSeries_le_of_charges_factorialLoss"| n18
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long_of_targetIndexNorm_le`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 15（定理 15）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | New.LowerBound.AuxiliaryFormSpanning:45 | thm | 45 | ① | 8 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:312 | thm | 71 | ① | 32 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:277 | thm | 34 | ① | 36 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:61 | thm | 79 | ① | 14 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:168 | thm | 21 | ① | 12 |
| `norm_map_normalizedMainPairReciprocal_one_le` | New.LowerBound.HeckeValues.MainPairReciprocal:111 | thm | 14 | ② | 2 |
| `norm_padic_normalizedMainPairReciprocal_le` | New.LowerBound.HeckeValues.MainPairReciprocal:126 | thm | 76 | ⓪①④ | 8 |
| `integralAlgebraicPartGeometricMean_spec` | New.LowerBound.HeckeValues.TestFormPairings:694 | thm | 33 | ① | 4 |
| `mainPairTestCoefficient_spec` | New.LowerBound.HeckeValues.TestFormPairings:778 | thm | 152 | ⓪①④ | 29 |
| `norm_map_untwistedNormMultiplier_le` | New.LowerBound.HeckeValues.UntwistedPairNorm:124 | thm | 55 | ② | 30 |
| `integral_forms_long_of_targetIndexNorm_le` | New.LowerBound.TheoremC:108 | thm | 159 | ⓪①②④ | 49 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:217 | thm | 23 | ① | 21 |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:187 | thm | 29 | ① | 6 |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:82 | thm | 57 | ① | 1 |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:32 | thm | 42 | ① | 10 |

```mermaid
flowchart TD
  subgraph g0["LowerBound.AuxiliaryFormSpanning"]
    n12["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n5["lowerChain_integral_and_weylNormSq_le"]
    n7["norm_lastPathPeriod_le"]
    n13["span_short_lifts_eq_top"]
    n14["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.HeckeValues"]
    n3["integralAlgebraicPartGeometricMean_spec"]
    n6["mainPairTestCoefficient_spec"]
    n8["norm_map_normalizedMainPairReciprocal_one_le"]
    n9["norm_map_untwistedNormMultiplier_le"]
    n10["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph g3["LowerBound.TheoremC"]
    n4[["integral_forms_long_of_targetIndexNorm_le"]]
  end
  subgraph g4["ThetaLift.PairLifts"]
    n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n2["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    n17["norm_map_integralAlgebraicPart_le_of_flatLift"]
    n18["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph gj["jet の評価"]
    n15(["⓪ hasNormalForm_atRoot"])
    n16(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"])
    n11(["④ sharpnessVacuumScale_spec"])
  end
  n1 --> n2
  n2 --> n17
  n3 --> n1
  n4 --> n8
  n4 --> n10
  n4 --> n12
  n5 --> n7
  n6 --> n3
  n6 --> n11
  n7 --> n14
  n8 --> n9
  n9 --> n0
  n10 --> n6
  n11 --> n15
  n12 --> n13
  n13 --> n5
  n14 --> n16
  n17 --> n18
  n18 --> n16
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


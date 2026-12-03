## grh-snapshot

jet の評価の頂点：⓪ `CyclotomicTower.Parameters.hasNormalForm_atRoot`（準備：正規形（フロベニウス合同））、① `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（大きさ = s_∞（L 値））、③ `CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges`（jet の付値 ≥ s_fin）、③′ `CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss`（持ち上げ一本の付値 ≥ s_fin）、④ `sharpnessVacuumScale_spec`（付値 ≤ s_fin（鋭さ））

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

### 上界（根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`targetIndexNorm_projectedPoincare_le`、`MatrixAlgebra.exists_few_translates_finrank_map_ge`）

使う評価：⓪、①、③′（橋の段が直接使うのは ①、③′。⓪ は別の評価の証明の中でだけ使う）。使わない評価：②、③、④。橋の段の宣言 19（定理 19）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:118 | thm | 22 | ⓪③′ | 5 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:87 | thm | 29 | ⓪ | 10 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.datumTransferProduct_spec` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:170 | thm | 120 | ⓪ | 14 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:291 | thm | 56 | ⓪ | 7 | targetIndexNorm_projectedPoincare_le |
| `localSourceModule_gauge` | New.UpperBound.Divisibility.LocalDivisibility:104 | thm | 52 | ⓪③′ | 24 | targetIndexNorm_projectedPoincare_le |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.NeighborLiftValuation:364 | thm | 83 | ⓪ | 13 | targetIndexNorm_projectedPoincare_le |
| `omega_ofSplitPlaces_mem_raises_of_neighbors` | New.UpperBound.Divisibility.NeighborLiftValuation:267 | thm | 79 | ⓪ | 5 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.RestrictedChainValuation:106 | thm | 23 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.RestrictedChainValuation:78 | thm | 27 | ⓪③′ | 8 | targetIndexNorm_projectedPoincare_le |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.StandardLiftValuation:57 | thm | 13 | ⓪③′ | 4 | targetIndexNorm_projectedPoincare_le |
| `mem_raises_neg_divisibilityBound_of_standardData` | New.UpperBound.Divisibility.StandardLiftValuation:27 | thm | 20 | ⓪③′ | 0 | targetIndexNorm_projectedPoincare_le |
| `targetIndexNorm_projectedPoincare_le` | New.UpperBound.ProjectedPoincareMinors:127 | thm | 78 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `zpow_smul_projectedPoincare_lift_mem_lattice` | New.UpperBound.ProjectedPoincareMinors:44 | thm | 13 | ⓪③′ | 3 | targetIndexNorm_projectedPoincare_le |
| `normSqAt_projectedPoincare_le` | New.UpperBound.ProjectedPoincareNorm:48 | thm | 39 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `translateDatum_mem_conjGrowth` | New.UpperBound.Size.ChainSize:41 | thm | 14 | ① | 5 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_chainCombination_le` | New.UpperBound.Size.ChainSize:67 | thm | 34 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.CompositeLiftSize:152 | thm | 20 | ① | 5 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.CompositeLiftSize:118 | thm | 33 | ① | 6 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:30 | thm | 18 | ① | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

```mermaid
flowchart TD
  subgraph g0["UpperBound.Divisibility"]
    n3["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n4["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n5["IsWeakChainDatum.datumTransferProduct_spec"]
    n6["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n7["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n8["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n9["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n10["localSourceModule_gauge"]
    n11["mem_raises_neg_divisibilityBound"]
    n20["mem_raises_neg_divisibilityBound_of_standardData"]
    n21["omega_ofSplitPlaces_mem_raises_of_neighbors"]
  end
  subgraph g1["UpperBound.ProjectedPoincareMinors"]
    n14[["targetIndexNorm_projectedPoincare_le"]]
    n19["zpow_smul_projectedPoincare_lift_mem_lattice"]
  end
  subgraph g2["UpperBound.ProjectedPoincareNorm"]
    n12["normSqAt_projectedPoincare_le"]
  end
  subgraph g3["UpperBound.Size"]
    n15["translateDatum_mem_conjGrowth"]
    n16["weylNormSq_chainCombination_le"]
    n17["weylNormSq_compositeLift_le"]
    n18["weylNormSq_restrictedChain_le"]
  end
  subgraph g4["UpperBound.TheoremASpanning"]
    n13[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n0(["⓪ CyclotomicTower.Parameters.hasNormalForm_atRoot"])
    n2(["① CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n1(["③′ CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss"])
  end
  n1 --> n0
  n3 --> n6
  n3 --> n8
  n4 --> n21
  n5 --> n4
  n6 --> n7
  n7 --> n11
  n8 --> n9
  n9 --> n5
  n10 --> n3
  n11 --> n20
  n12 --> n17
  n13 --> n12
  n14 --> n19
  n15 --> n2
  n16 --> n15
  n17 --> n18
  n18 --> n16
  n19 --> n10
  n20 --> n1
  n21 -.->|"中の CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss"| n1
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long_of_targetIndexNorm_le`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 15（定理 15）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | New.LowerBound.AuxiliaryFormSpanning:47 | thm | 45 | ① | 8 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:314 | thm | 71 | ① | 32 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:279 | thm | 34 | ① | 31 |
| `lowerChain_integral_and_weylNormSq_le` | New.LowerBound.AuxiliaryForms.SpanningForms:63 | thm | 79 | ① | 14 |
| `span_short_lifts_eq_top` | New.LowerBound.AuxiliaryForms.SpanningForms:170 | thm | 21 | ① | 12 |
| `norm_map_normalizedMainPairReciprocal_one_le` | New.LowerBound.HeckeValues.MainPairReciprocal:113 | thm | 14 | ② | 2 |
| `norm_padic_normalizedMainPairReciprocal_le` | New.LowerBound.HeckeValues.MainPairReciprocal:128 | thm | 76 | ⓪①④ | 8 |
| `integralAlgebraicPartGeometricMean_spec` | New.LowerBound.HeckeValues.TestFormPairings:696 | thm | 33 | ① | 4 |
| `mainPairTestCoefficient_spec` | New.LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | ⓪①④ | 29 |
| `norm_map_untwistedNormMultiplier_le` | New.LowerBound.HeckeValues.UntwistedPairNorm:126 | thm | 55 | ② | 26 |
| `integral_forms_long_of_targetIndexNorm_le` | New.LowerBound.TheoremC:110 | thm | 159 | ⓪①②④ | 47 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:219 | thm | 23 | ① | 20 |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:189 | thm | 29 | ① | 4 |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:84 | thm | 57 | ① | 0 |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:34 | thm | 42 | ① | 7 |

```mermaid
flowchart TD
  subgraph g0["LowerBound.AuxiliaryFormSpanning"]
    n14["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n7["lowerChain_integral_and_weylNormSq_le"]
    n9["norm_lastPathPeriod_le"]
    n15["span_short_lifts_eq_top"]
    n16["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.HeckeValues"]
    n5["integralAlgebraicPartGeometricMean_spec"]
    n8["mainPairTestCoefficient_spec"]
    n10["norm_map_normalizedMainPairReciprocal_one_le"]
    n11["norm_map_untwistedNormMultiplier_le"]
    n12["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph g3["LowerBound.TheoremC"]
    n6[["integral_forms_long_of_targetIndexNorm_le"]]
  end
  subgraph g4["ThetaLift.PairLifts"]
    n3["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n4["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    n17["norm_map_integralAlgebraicPart_le_of_flatLift"]
    n18["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph gj["jet の評価"]
    n0(["⓪ CyclotomicTower.Parameters.hasNormalForm_atRoot"])
    n1(["① CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n2(["② CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"])
    n13(["④ sharpnessVacuumScale_spec"])
  end
  n3 --> n4
  n4 --> n17
  n5 --> n3
  n6 --> n10
  n6 --> n12
  n6 --> n14
  n7 --> n9
  n8 --> n5
  n8 --> n13
  n9 --> n16
  n10 --> n11
  n11 --> n2
  n12 --> n8
  n13 --> n0
  n14 --> n15
  n15 --> n7
  n16 --> n1
  n17 --> n18
  n18 --> n1
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


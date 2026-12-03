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

### 上界（根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`ProductFormula.coordinateMinorNorm_le_of_colengthNorm`、`MatrixAlgebra.exists_few_translates_finrank_map_ge`）

使う評価：①（橋の段が直接使うのは ①）。使わない評価：⓪、②、③、③′、④。橋の段の宣言 1（定理 1）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning:33 | thm | 197 | ① | 43 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

```mermaid
flowchart TD
  subgraph g0["UpperBound.TheoremASpanning"]
    n1[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph gj["jet の評価"]
    n0(["① CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  n1 --> n0
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`mul_totalRemainder_le_of_short_target_family`）

使う評価：⓪、①、②、④（橋の段が直接使うのは ①、②、④。⓪ は別の評価の証明の中でだけ使う）。使わない評価：③、③′。橋の段の宣言 18（定理 18）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | New.LowerBound.AuxiliaryFormSpanning:49 | thm | 198 | ① | 64 |
| `norm_lastPathPeriod_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:212 | thm | 83 | ① | 38 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.LowerBound.AuxiliaryForms.LastPathBounds:176 | thm | 35 | ① | 31 |
| `chainVolumeReciprocalAtVacuumPoint_one_ne_zero` | New.LowerBound.ChainVolumeBounds:197 | thm | 25 | ⓪①④ | 12 |
| `norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` | New.LowerBound.ChainVolumeBounds:223 | thm | 46 | ⓪①②④ | 15 |
| `norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | New.LowerBound.ChainVolumeBounds:270 | thm | 78 | ⓪①④ | 22 |
| `norm_map_normalizedMainPairReciprocal_one_le` | New.LowerBound.HeckeValues.MainPairReciprocal:109 | thm | 14 | ② | 2 |
| `norm_padic_normalizedMainPairReciprocal_le` | New.LowerBound.HeckeValues.MainPairReciprocal:124 | thm | 33 | ⓪①④ | 6 |
| `integralAlgebraicPartGeometricMean_spec` | New.LowerBound.HeckeValues.TestFormPairings:696 | thm | 33 | ① | 4 |
| `mainPairTestCoefficient_spec` | New.LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | ⓪①④ | 29 |
| `norm_map_untwistedNormMultiplier_le` | New.LowerBound.HeckeValues.UntwistedPairNorm:126 | thm | 55 | ② | 26 |
| `exists_normalizedChainVolume_at_goodTwists` | New.LowerBound.TheoremC:56 | thm | 73 | ⓪①②④ | 26 |
| `exists_spanningAuxiliaryForms_at_goodTwists` | New.LowerBound.TheoremC:168 | thm | 15 | ① | 2 |
| `mul_totalRemainder_le_of_short_target_family` | New.MainInequality.Application.VolumeProductFormula:42 | thm | 59 | ⓪①②④ | 14 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:215 | thm | 24 | ① | 20 |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:184 | thm | 30 | ① | 4 |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:85 | thm | 57 | ① | 0 |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | New.ThetaLift.PairLifts.AlgebraicPartJetBounds:35 | thm | 42 | ① | 7 |

```mermaid
flowchart TD
  subgraph g0["LowerBound.AuxiliaryFormSpanning"]
    n18["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph g1["LowerBound.AuxiliaryForms"]
    n11["norm_lastPathPeriod_le"]
    n19["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph g2["LowerBound.ChainVolumeBounds"]
    n5["chainVolumeReciprocalAtVacuumPoint_one_ne_zero"]
    n12["norm_map_chainVolumeReciprocalAtVacuumPoint_one_le"]
    n15["norm_padic_chainVolumeReciprocalAtVacuumPoint_le"]
  end
  subgraph g3["LowerBound.HeckeValues"]
    n8["integralAlgebraicPartGeometricMean_spec"]
    n9["mainPairTestCoefficient_spec"]
    n13["norm_map_normalizedMainPairReciprocal_one_le"]
    n14["norm_map_untwistedNormMultiplier_le"]
    n16["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph g4["LowerBound.TheoremC"]
    n6["exists_normalizedChainVolume_at_goodTwists"]
    n7["exists_spanningAuxiliaryForms_at_goodTwists"]
  end
  subgraph g5["MainInequality.Application"]
    n10[["mul_totalRemainder_le_of_short_target_family"]]
  end
  subgraph g6["ThetaLift.PairLifts"]
    n3["CriticalPair.norm_map_integralAlgebraicPart_le"]
    n4["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    n20["norm_map_integralAlgebraicPart_le_of_flatLift"]
    n21["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph gj["jet の評価"]
    n0(["⓪ CyclotomicTower.Parameters.hasNormalForm_atRoot"])
    n1(["① CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n2(["② CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"])
    n17(["④ sharpnessVacuumScale_spec"])
  end
  n3 --> n4
  n4 --> n20
  n5 --> n9
  n6 --> n5
  n6 --> n12
  n6 --> n15
  n7 --> n18
  n8 --> n3
  n9 --> n8
  n9 --> n17
  n10 --> n6
  n10 --> n7
  n11 --> n19
  n12 --> n9
  n12 --> n13
  n13 --> n14
  n14 --> n2
  n15 --> n16
  n16 --> n9
  n17 --> n0
  n18 --> n11
  n19 --> n1
  n20 --> n21
  n21 --> n1
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


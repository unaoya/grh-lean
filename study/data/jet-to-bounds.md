## grh

jet の評価の頂点：① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③a `exists_hasNormalForm`（正規形（フロベニウス合同））、③b `norm_jet_minorProd_jetSeries_le`（jet の付値 ≥ s_fin）、③c `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（付値 ≤ s_fin（鋭さ））

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

#### 評価どうしの依存

| 評価 | 証明の中で使う評価 |
|---|---:|
| ① | — |
| ② | — |
| ③a | — |
| ③b | ③a |
| ③c | ③a、③b |
| ④ | ③a |

### 上界（根：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`enough_forms`）

使う評価：①、③a、③b、③c（橋の段が直接使うのは ①、③c。③a、③b は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 33（定理 29）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） | 使う根 |
|---|---:|---:|---:|---:|---:|---:|
| `norm_schurJet_jetSeries_le_of_charges` | New.Derivatives.Vacuum.Divisibility:228 | thm | 44 | ③a | 4 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `divisibilityError` | New.Reduction.ShortAndEnough:39 | def | 3 | ③a③b③c | 1 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `divisibilityError_eq_zero` | New.Reduction.ShortAndEnough:46 | thm | 7 | ③a③b③c | 1 | indexLe_normalizedPoincare |
| `divisibilityError_nonneg` | New.Reduction.ShortAndEnough:43 | thm | 2 | ③a③b③c | 1 | indexLe_normalizedPoincare |
| `enough_forms` | New.Reduction.ShortAndEnough:443 | thm | 11 | ③a③b③c | 1 | enough_forms |
| `exists_colengthDvd_gaugeLe_divisibilityError` | New.Reduction.ShortAndEnough:61 | thm | 23 | ③a③b③c | 1 | indexLe_normalizedPoincare |
| `exists_le_finrank_iSup_range_normalizedPoincare` | New.Reduction.ShortAndEnough:405 | thm | 37 | ③a③b③c | 28 | enough_forms |
| `gainExponent` | New.Reduction.ShortAndEnough:87 | def | 3 | ③a③b③c | 0 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough:370 | thm | 10 | ③a③b③c | 1 | indexLe_normalizedPoincare |
| `indexLe_of_mem_image_normalizedPoincare` | New.Reduction.ShortAndEnough:338 | thm | 31 | ③a③b③c | 10 | indexLe_normalizedPoincare |
| `invGainFactor` | New.Reduction.ShortAndEnough:91 | def | 3 | ③a③b③c | 0 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `invGainFactor_pos` | New.Reduction.ShortAndEnough:106 | thm | 2 | ③a③b③c | 1 | span_short_integralRamified_eq_top、enough_forms |
| `log_invGainFactor_le` | New.Reduction.ShortAndEnough:125 | thm | 25 | ③a③b③c | 9 | span_short_integralRamified_eq_top |
| `normSqAt_normalizedPoincare` | New.Reduction.ShortAndEnough:227 | thm | 12 | ③a③b③c | 0 | span_short_integralRamified_eq_top |
| `norm_invGainFactor` | New.Reduction.ShortAndEnough:151 | thm | 16 | ③a③b③c | 4 | indexLe_normalizedPoincare |
| `normalizedPoincare` | New.Reduction.ShortAndEnough:183 | def | 4 | ③a③b③c | 0 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `normalizedPoincare_mem_integralVectors` | New.Reduction.ShortAndEnough:298 | thm | 39 | ③a③b③c | 4 | indexLe_normalizedPoincare |
| `range_normalizedPoincare` | New.Reduction.ShortAndEnough:383 | thm | 7 | ③a③b③c | 0 | enough_forms |
| `span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough:242 | thm | 45 | ①③a③b③c | 16 | span_short_integralRamified_eq_top |
| `sum_divisibilityError_mul_log_le` | New.Reduction.ShortAndEnough:54 | thm | 6 | ③a③b③c | 1 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:372 | thm | 27 | ③a③b③c | 7 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.LocalDivisibility:218 | thm | 25 | ③a③b③c | 3 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.LocalDivisibility:183 | thm | 34 | ③a③b③c | 9 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:244 | thm | 40 | ③a | 12 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `exists_colengthDvd_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility:402 | thm | 79 | ③a③b③c | 30 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `exists_err_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility:482 | thm | 45 | ③a③b③c | 4 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:292 | thm | 68 | ③a | 14 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:868 | thm | 106 | ③a | 14 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:975 | thm | 53 | ③a | 8 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:62 | thm | 13 | ③a③b③c | 7 | span_short_integralRamified_eq_top、indexLe_normalizedPoincare、enough_forms |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ArchimedeanSize:217 | thm | 42 | ① | 32 | span_short_integralRamified_eq_top |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.ArchimedeanSize:426 | thm | 22 | ① | 3 | span_short_integralRamified_eq_top |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.ArchimedeanSize:347 | thm | 78 | ① | 32 | span_short_integralRamified_eq_top |

```mermaid
flowchart TD
  subgraph g0["Derivatives.Vacuum"]
    n35["norm_schurJet_jetSeries_le_of_charges"]
  end
  subgraph g1["Reduction.ShortAndEnough"]
    n7["divisibilityError"]
    n8["divisibilityError_eq_zero"]
    n9["divisibilityError_nonneg"]
    n10[["enough_forms"]]
    n12["exists_colengthDvd_gaugeLe_divisibilityError"]
    n14["exists_le_finrank_iSup_range_normalizedPoincare"]
    n15["gainExponent"]
    n16[["indexLe_normalizedPoincare"]]
    n17["indexLe_of_mem_image_normalizedPoincare"]
    n18["invGainFactor"]
    n19["invGainFactor_pos"]
    n20["log_invGainFactor_le"]
    n22["normSqAt_normalizedPoincare"]
    n23["norm_invGainFactor"]
    n24["normalizedPoincare"]
    n25["normalizedPoincare_mem_integralVectors"]
    n26["range_normalizedPoincare"]
    n27[["span_short_integralRamified_eq_top"]]
    n29["sum_divisibilityError_mul_log_le"]
  end
  subgraph g2["UpperBound.Divisibility"]
    n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    n2["IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator"]
    n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    n11["exists_colengthDvd_gaugeLe_compositeLift"]
    n13["exists_err_gaugeLe_compositeLift"]
    n21["mem_raises_neg_divisibilityBound"]
  end
  subgraph g3["UpperBound.Size"]
    n28["sqrt_weylNormSq_jetMap_le"]
    n30["weylNormSq_compositeLift_le"]
    n31["weylNormSq_restrictedChain_le"]
  end
  subgraph gj["jet の評価"]
    n36(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n32(["③a exists_hasNormalForm"])
    n34(["③b norm_jet_minorProd_jetSeries_le"])
    n33(["③c mem_raises_predictedDivisibility"])
  end
  n0 --> n3
  n0 --> n5
  n1 --> n35
  n2 --> n1
  n3 --> n4
  n4 --> n21
  n5 --> n6
  n6 --> n2
  n7 --> n13
  n8 --> n7
  n9 --> n7
  n10 --> n14
  n11 --> n0
  n12 --> n7
  n13 --> n11
  n14 --> n26
  n15 --> n7
  n16 --> n17
  n17 --> n9
  n17 --> n12
  n17 --> n25
  n17 --> n29
  n18 --> n15
  n19 --> n18
  n20 --> n18
  n20 --> n29
  n21 --> n33
  n22 --> n19
  n22 --> n24
  n23 --> n8
  n23 --> n18
  n24 --> n18
  n25 --> n23
  n25 --> n24
  n26 --> n19
  n26 --> n24
  n27 --> n20
  n27 --> n22
  n27 --> n30
  n28 --> n36
  n29 --> n7
  n30 --> n31
  n31 --> n28
  n33 --> n34
  n34 --> n32
  n35 -.->|"中の exists_hasNormalForm_jetSeries"| n34
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：①、②、③a、④（橋の段が直接使うのは ①、②、④。③a は別の評価の証明の中でだけ使う）。使わない評価：③b、③c。橋の段の宣言 15（定理 15）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `exists_lowerChain_integral_and_weylNormSq_le` | New.Determinant.AuxiliaryForms.SpanningForms:659 | thm | 78 | ① | 10 |
| `exists_span_short_lifts_eq_top` | New.Determinant.AuxiliaryForms.SpanningForms:765 | thm | 28 | ① | 11 |
| `norm_lastPathPeriod_le` | New.Determinant.AuxiliaryForms.SpanningForms:320 | thm | 65 | ① | 32 |
| `sqrt_weylNormSq_lastPathKernel_le` | New.Determinant.AuxiliaryForms.SpanningForms:286 | thm | 33 | ① | 36 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | New.Determinant.Twist.LongForms:136 | thm | 16 | ①②③a④ | 5 |
| `exists_span_isAuxiliaryForm_eq_top` | New.Determinant.Twist.LongForms:53 | thm | 49 | ① | 16 |
| `integral_forms_long` | New.Determinant.Twist.LongForms:208 | thm | 41 | ①②③a④ | 25 |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | New.OneLift.HeckeValues.AlgebraicPartSize:132 | thm | 28 | ① | 23 |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | New.OneLift.HeckeValues.AlgebraicPartSize:46 | thm | 32 | ① | 14 |
| `heightLe_norm_trivialLift_sq` | New.OneLift.HeckeValues.AlgebraicPartSize:461 | thm | 61 | ② | 32 |
| `exists_isTestForm_le_norm_inner_trivialLift` | New.OneLift.HeckeValues.TwistedValueHeights:691 | thm | 159 | ①③a④ | 30 |
| `exists_root_prod_integralAlgebraicPart` | New.OneLift.HeckeValues.TwistedValueHeights:660 | thm | 30 | ① | 4 |
| `heightLe_inv_heckeValueProd_div` | New.OneLift.HeckeValues.TwistedValueHeights:1057 | thm | 31 | ①②③a④ | 8 |
| `heightLe_inv_ratio` | New.OneLift.HeckeValues.TwistedValueHeights:851 | thm | 114 | ①②③a④ | 45 |
| `heightLe_liftDeterminant_ratio` | New.OneLift.LiftVolumeHeight:722 | thm | 58 | ①②③a④ | 34 |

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
    n18(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
    n0(["② CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize"])
    n17(["③a exists_hasNormalForm"])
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

## grh-compact

jet の評価の頂点：① `norm_jet_le_of_isAdmissibleComb`（大きさ ≤ s_∞）、② `Pair.log_norm_map_norm_sq_trivialLift`（大きさ = s_∞（L 値））、③a `thetaProducts_normal_form`（正規形）、③c `IsGoodDatum.mem_raises`（持ち上げ一本の付値 ≥ s_fin）、④ `depth_indicator_jet`（付値 ≤ s_fin（鋭さ））

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

#### 評価どうしの依存

| 評価 | 証明の中で使う評価 |
|---|---:|
| ① | — |
| ② | — |
| ③a | — |
| ③c | ③a |
| ④ | ③a |

### 上界（根：`exists_family_covolumeSq_le`）

使う評価：①、③a、③c（橋の段が直接使うのは ①、③c。③a は別の評価の証明の中でだけ使う）。使わない評価：②、④。橋の段の宣言 9（定理 9）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `IsGoodDatum.exists_move_markOperator` | New.Columns.LocalStatement:145 | thm | 35 | ③a③c | 8 |
| `IsGoodDatum.gaugeLe_Bmu_of_isMarked` | New.Columns.LocalStatement:252 | thm | 9 | ③a③c | 13 |
| `IsGoodDatum.gaugeLe_collisionSum` | New.Columns.LocalStatement:262 | thm | 7 | ③a③c | 7 |
| `IsGoodDatum.gaugeLe_markOperator_pow` | New.Columns.LocalStatement:181 | thm | 14 | ③a③c | 7 |
| `IsGoodDatum.gaugeLe_pow_jetCeil_smul` | New.Columns.LocalStatement:270 | thm | 7 | ③a③c | 3 |
| `exists_indexDvd_Bmu_divisible` | New.Columns.LocalStatement:280 | thm | 28 | ③a③c | 31 |
| `weylNormSq_Bmu_le` | New.Columns.LocalStatement:198 | thm | 29 | ① | 70 |
| `exists_family_covolumeSq_le` | New.Endgame.LongForms:75 | thm | 18 | ①③a③c | 9 |
| `short_forms` | New.Endgame.ShortAndEnough:134 | thm | 35 | ①③a③c | 24 |

```mermaid
flowchart TD
  subgraph g0["Columns.LocalStatement"]
    n0["IsGoodDatum.exists_move_markOperator"]
    n1["IsGoodDatum.gaugeLe_Bmu_of_isMarked"]
    n2["IsGoodDatum.gaugeLe_collisionSum"]
    n3["IsGoodDatum.gaugeLe_markOperator_pow"]
    n4["IsGoodDatum.gaugeLe_pow_jetCeil_smul"]
    n7["exists_indexDvd_Bmu_divisible"]
    n9["weylNormSq_Bmu_le"]
  end
  subgraph g1["Endgame.LongForms"]
    n6[["exists_family_covolumeSq_le"]]
  end
  subgraph g2["Endgame.ShortAndEnough"]
    n8["short_forms"]
  end
  subgraph gj["jet の評価"]
    n10(["① norm_jet_le_of_isAdmissibleComb"])
    n11(["③a thetaProducts_normal_form"])
    n5(["③c IsGoodDatum.mem_raises"])
  end
  n0 --> n5
  n1 --> n3
  n2 --> n3
  n3 --> n0
  n4 --> n2
  n5 --> n11
  n6 --> n8
  n7 --> n1
  n7 --> n4
  n8 --> n7
  n8 --> n9
  n9 --> n10
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。

### 下界（根：`integral_forms_long`）

使う評価：①、②、③a、④（橋の段が直接使うのは ①、②、④。③a は別の評価の証明の中でだけ使う）。使わない評価：③c。橋の段の宣言 24（定理 22）。評価の証明の中にある宣言は橋に数えない。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `heightLe_volume_ratio_sq` | New.Endgame.LongForms:16 | thm | 17 | ①②③a④ | 21 |
| `heightLe_volume_rows` | New.Endgame.LongForms:36 | thm | 23 | ① | 24 |
| `integral_forms_long` | New.Endgame.LongForms:60 | thm | 12 | ①②③a④ | 14 |
| `crude_rows` | New.Exchange.CrudeRows:186 | thm | 62 | ① | 48 |
| `endPeriod_le` | New.Exchange.CrudeRows:153 | thm | 32 | ① | 47 |
| `comparisonForm` | New.Rows.ComparisonForms:65 | def | 11 | ① | 4 |
| `comparisonForm_apply` | New.Rows.ComparisonForms:70 | thm | 1 | ① | 2 |
| `comparisonForm_mem_integralForms` | New.Rows.ComparisonForms:113 | thm | 14 | ① | 8 |
| `exists_comparison_forms` | New.Rows.ComparisonForms:194 | thm | 34 | ① | 11 |
| `inner_adjoint_comparisonForm` | New.Rows.ComparisonForms:77 | thm | 35 | ① | 13 |
| `lineScale` | New.Rows.ComparisonForms:56 | def | 4 | ① | 1 |
| `normSqAt_comparisonForm_le` | New.Rows.ComparisonForms:128 | thm | 36 | ① | 51 |
| `tableTheta_adjoint_eq_zero` | New.Rows.ComparisonForms:166 | thm | 27 | ① | 24 |
| `heightLe_inv_heckeValueProd_div` | New.Rows.HeckeValueHeight:218 | thm | 20 | ①②③a④ | 22 |
| `heightLe_inv_ratio` | New.Rows.HeckeValueHeight:149 | thm | 68 | ①②③a④ | 61 |
| `heightLe_liftVolume_ratio` | New.Rows.LiftVolumeHeight:97 | thm | 31 | ①②③a④ | 36 |
| `lineMultiplier_integral_and_small` | New.Rows.LineArithmetic:25 | thm | 81 | ① | 63 |
| `exists_modKernel_integral_bound` | New.Rows.MemberKernels:138 | thm | 30 | ① | 35 |
| `Pair.norm_conj_intAlgPart_le` | New.Rows.MonomialCoefficientVector:18 | thm | 19 | ① | 41 |
| `heightLe_norm_trivialLift_sq` | New.Rows.Separation:80 | thm | 16 | ② | 38 |
| `exists_isFitFamily` | New.Selmer.FitTwistsExist:20 | thm | 46 | ① | 71 |
| `exists_mFoldTwist_selmerLengthLe` | New.Selmer.TwistForRows:8 | thm | 52 | ① | 26 |
| `Pair.exists_isIntegralMeasure` | New.Selmer.ValueFamilies:23 | thm | 58 | ① | 34 |
| `exists_isFamily` | New.Selmer.ValueFamilies:108 | thm | 46 | ① | 18 |

```mermaid
flowchart TD
  subgraph g0["Endgame.LongForms"]
    n10["heightLe_volume_ratio_sq"]
    n11["heightLe_volume_rows"]
    n12[["integral_forms_long"]]
  end
  subgraph g1["Exchange.CrudeRows"]
    n3["crude_rows"]
    n5["endPeriod_le"]
  end
  subgraph g2["Rows.ComparisonForms"]
    n16["comparisonForm"]
    n17["comparisonForm_apply"]
    n18["comparisonForm_mem_integralForms"]
    n19["exists_comparison_forms"]
    n24["inner_adjoint_comparisonForm"]
    n25["lineScale"]
    n26["normSqAt_comparisonForm_le"]
    n27["tableTheta_adjoint_eq_zero"]
  end
  subgraph g3["Rows.HeckeValueHeight"]
    n6["heightLe_inv_heckeValueProd_div"]
    n7["heightLe_inv_ratio"]
  end
  subgraph g4["Rows.LiftVolumeHeight"]
    n8["heightLe_liftVolume_ratio"]
  end
  subgraph g5["Rows.LineArithmetic"]
    n13["lineMultiplier_integral_and_small"]
  end
  subgraph g6["Rows.MemberKernels"]
    n23["exists_modKernel_integral_bound"]
  end
  subgraph g7["Rows.MonomialCoefficientVector"]
    n2["Pair.norm_conj_intAlgPart_le"]
  end
  subgraph g8["Rows.Separation"]
    n9["heightLe_norm_trivialLift_sq"]
  end
  subgraph g9["Selmer.FitTwistsExist"]
    n21["exists_isFitFamily"]
  end
  subgraph g10["Selmer.TwistForRows"]
    n22["exists_mFoldTwist_selmerLengthLe"]
  end
  subgraph g11["Selmer.ValueFamilies"]
    n0["Pair.exists_isIntegralMeasure"]
    n20["exists_isFamily"]
  end
  subgraph gj["jet の評価"]
    n14(["① norm_jet_le_of_isAdmissibleComb"])
    n1(["② Pair.log_norm_map_norm_sq_trivialLift"])
    n15(["③a thetaProducts_normal_form"])
    n4(["④ depth_indicator_jet"])
  end
  n0 --> n23
  n2 --> n14
  n3 --> n5
  n4 --> n15
  n5 --> n14
  n6 --> n7
  n7 --> n2
  n7 --> n4
  n7 --> n9
  n8 --> n6
  n8 --> n19
  n9 --> n1
  n10 --> n8
  n11 --> n3
  n12 --> n10
  n12 --> n11
  n12 --> n21
  n13 --> n23
  n16 --> n25
  n17 --> n16
  n18 --> n17
  n19 --> n18
  n19 --> n24
  n19 --> n26
  n19 --> n27
  n20 --> n0
  n21 --> n22
  n22 --> n20
  n23 --> n14
  n24 --> n17
  n25 --> n13
  n26 --> n17
  n27 --> n17
```

図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。


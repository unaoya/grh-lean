## grh

jet の評価の頂点：① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ ≤ s_∞）、② `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（大きさ = s_∞（L 値））、③a `exists_hasNormalForm`（正規形（フロベニウス合同））、③b `norm_jet_minorProd_jetSeries_le`（jet の付値 ≥ s_fin）、③c `mem_raises_predictedDivisibility`（持ち上げ一本の付値 ≥ s_fin）、④ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（付値 ≤ s_fin（鋭さ））

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 上界（根：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`enough_forms`）

使う評価：①、③a、③b、③c。使わない評価：②、④。橋の段の宣言 34（定理 30）。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `exists_hasNormalForm_jetSeries` | New.Derivatives.Vacuum.Divisibility:156 | thm | 38 | ③a | 9 |
| `norm_schurJet_jetSeries_le_of_charges` | New.Derivatives.Vacuum.Divisibility:228 | thm | 44 | ③a | 4 |
| `divisibilityError` | New.Reduction.ShortAndEnough:39 | def | 3 | ③a③b③c | 1 |
| `divisibilityError_eq_zero` | New.Reduction.ShortAndEnough:46 | thm | 7 | ③a③b③c | 1 |
| `divisibilityError_nonneg` | New.Reduction.ShortAndEnough:43 | thm | 2 | ③a③b③c | 1 |
| `enough_forms` | New.Reduction.ShortAndEnough:443 | thm | 11 | ③a③b③c | 1 |
| `exists_colengthDvd_gaugeLe_divisibilityError` | New.Reduction.ShortAndEnough:61 | thm | 23 | ③a③b③c | 1 |
| `exists_le_finrank_iSup_range_normalizedPoincare` | New.Reduction.ShortAndEnough:405 | thm | 37 | ③a③b③c | 28 |
| `gainExponent` | New.Reduction.ShortAndEnough:87 | def | 3 | ③a③b③c | 0 |
| `indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough:370 | thm | 10 | ③a③b③c | 1 |
| `indexLe_of_mem_image_normalizedPoincare` | New.Reduction.ShortAndEnough:338 | thm | 31 | ③a③b③c | 10 |
| `invGainFactor` | New.Reduction.ShortAndEnough:91 | def | 3 | ③a③b③c | 0 |
| `invGainFactor_pos` | New.Reduction.ShortAndEnough:106 | thm | 2 | ③a③b③c | 1 |
| `log_invGainFactor_le` | New.Reduction.ShortAndEnough:125 | thm | 25 | ③a③b③c | 9 |
| `normSqAt_normalizedPoincare` | New.Reduction.ShortAndEnough:227 | thm | 12 | ③a③b③c | 0 |
| `norm_invGainFactor` | New.Reduction.ShortAndEnough:151 | thm | 16 | ③a③b③c | 4 |
| `normalizedPoincare` | New.Reduction.ShortAndEnough:183 | def | 4 | ③a③b③c | 0 |
| `normalizedPoincare_mem_integralVectors` | New.Reduction.ShortAndEnough:298 | thm | 39 | ③a③b③c | 4 |
| `range_normalizedPoincare` | New.Reduction.ShortAndEnough:383 | thm | 7 | ③a③b③c | 0 |
| `span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough:242 | thm | 45 | ①③a③b③c | 16 |
| `sum_divisibilityError_mul_log_le` | New.Reduction.ShortAndEnough:54 | thm | 6 | ③a③b③c | 1 |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:372 | thm | 27 | ③a③b③c | 7 |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | New.UpperBound.Divisibility.LocalDivisibility:218 | thm | 25 | ③a③b③c | 3 |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | New.UpperBound.Divisibility.LocalDivisibility:183 | thm | 34 | ③a③b③c | 9 |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | New.UpperBound.Divisibility.LocalDivisibility:244 | thm | 40 | ③a | 12 |
| `exists_colengthDvd_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility:402 | thm | 79 | ③a③b③c | 30 |
| `exists_err_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility:482 | thm | 45 | ③a③b③c | 4 |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:292 | thm | 68 | ③a | 14 |
| `IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:868 | thm | 106 | ③a | 14 |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:975 | thm | 53 | ③a | 8 |
| `mem_raises_neg_divisibilityBound` | New.UpperBound.Divisibility.ValuationAtNonSplitPrimes:62 | thm | 13 | ③a③b③c | 7 |
| `sqrt_weylNormSq_jetMap_le` | New.UpperBound.Size.ArchimedeanSize:217 | thm | 42 | ① | 32 |
| `weylNormSq_compositeLift_le` | New.UpperBound.Size.ArchimedeanSize:426 | thm | 22 | ① | 3 |
| `weylNormSq_restrictedChain_le` | New.UpperBound.Size.ArchimedeanSize:347 | thm | 78 | ① | 32 |

```mermaid
flowchart TD
  n0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
  n1["IsMarked.ω_ofSplitPlaces_mem_raises"]
  n2["IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator"]
  n3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
  n4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
  n5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
  n6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
  n7["divisibilityError"]
  n8["divisibilityError_eq_zero"]
  n9["divisibilityError_nonneg"]
  n10[["enough_forms"]]
  n11["exists_colengthDvd_gaugeLe_compositeLift"]
  n12["exists_colengthDvd_gaugeLe_divisibilityError"]
  n13["exists_err_gaugeLe_compositeLift"]
  n14["exists_le_finrank_iSup_range_normalizedPoincare"]
  n15["gainExponent"]
  n16[["indexLe_normalizedPoincare"]]
  n17["indexLe_of_mem_image_normalizedPoincare"]
  n18["invGainFactor"]
  n19["invGainFactor_pos"]
  n20["log_invGainFactor_le"]
  n21["mem_raises_neg_divisibilityBound"]
  n22["normSqAt_normalizedPoincare"]
  n23["norm_invGainFactor"]
  n24["normalizedPoincare"]
  n25["normalizedPoincare_mem_integralVectors"]
  n26["range_normalizedPoincare"]
  n27[["span_short_integralRamified_eq_top"]]
  n28["sqrt_weylNormSq_jetMap_le"]
  n29["sum_divisibilityError_mul_log_le"]
  n30["weylNormSq_compositeLift_le"]
  n31["weylNormSq_restrictedChain_le"]
  n32(["③a exists_hasNormalForm"])
  n33["exists_hasNormalForm_jetSeries"]
  n34(["③c mem_raises_predictedDivisibility"])
  n35(["③b norm_jet_minorProd_jetSeries_le"])
  n36["norm_schurJet_jetSeries_le_of_charges"]
  n37(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  n0 --> n3
  n0 --> n5
  n1 --> n36
  n2 --> n1
  n3 --> n4
  n4 --> n21
  n5 --> n6
  n6 --> n2
  n7 --> n13
  n8 --> n7
  n8 --> n13
  n9 --> n7
  n9 --> n13
  n10 --> n14
  n10 --> n24
  n11 --> n0
  n11 --> n4
  n12 --> n7
  n12 --> n13
  n13 --> n11
  n14 --> n24
  n14 --> n26
  n15 --> n7
  n16 --> n17
  n16 --> n24
  n17 --> n7
  n17 --> n9
  n17 --> n12
  n17 --> n24
  n17 --> n25
  n17 --> n29
  n18 --> n15
  n19 --> n15
  n19 --> n18
  n20 --> n7
  n20 --> n15
  n20 --> n18
  n20 --> n29
  n21 --> n34
  n22 --> n18
  n22 --> n19
  n22 --> n24
  n23 --> n7
  n23 --> n8
  n23 --> n15
  n23 --> n18
  n24 --> n18
  n25 --> n7
  n25 --> n15
  n25 --> n18
  n25 --> n23
  n25 --> n24
  n26 --> n18
  n26 --> n19
  n26 --> n24
  n27 --> n18
  n27 --> n20
  n27 --> n22
  n27 --> n24
  n27 --> n30
  n28 --> n37
  n29 --> n7
  n29 --> n13
  n30 --> n31
  n31 --> n28
  n33 --> n32
  n36 --> n33
```

### 下界（根：`integral_forms_long`）

使う評価：①、②、③a、④。使わない評価：③b、③c。橋の段の宣言 20（定理 20）。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `exists_hasNormalForm_resolutionForms` | New.Derivatives.Sharpness.Cases:237 | thm | 29 | ③a | 9 |
| `leastValLE_six_of_isNearPair` | New.Derivatives.Sharpness.Cases:585 | thm | 28 | ③a | 7 |
| `leastValLE_twelve` | New.Derivatives.Sharpness.Cases:669 | thm | 18 | ③a | 10 |
| `leastValLE_twelve_localPrimeSumTotal_of_le` | New.Derivatives.Sharpness.Cases:614 | thm | 54 | ③a | 10 |
| `leastValLE_twelve_of_lt` | New.Derivatives.Sharpness.Cases:540 | thm | 39 | ③a | 11 |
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
  n0(["② CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize"])
  n1["CriticalPair.norm_map_integralAlgebraicPart_le"]
  n2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  n3["exists_hasNormalForm_resolutionForms"]
  n4["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
  n5["exists_isTestForm_le_norm_inner_trivialLift"]
  n6["exists_lowerChain_integral_and_weylNormSq_le"]
  n7["exists_root_prod_integralAlgebraicPart"]
  n8(["④ exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"])
  n9["exists_span_isAuxiliaryForm_eq_top"]
  n10["exists_span_short_lifts_eq_top"]
  n11["heightLe_inv_heckeValueProd_div"]
  n12["heightLe_inv_ratio"]
  n13["heightLe_liftDeterminant_ratio"]
  n14["heightLe_norm_trivialLift_sq"]
  n15[["integral_forms_long"]]
  n16["leastValLE_six_of_isNearPair"]
  n17["leastValLE_twelve"]
  n18["leastValLE_twelve_localPrimeSumTotal_of_le"]
  n19["leastValLE_twelve_of_lt"]
  n20["norm_lastPathPeriod_le"]
  n21["sqrt_weylNormSq_lastPathKernel_le"]
  n22(["③a exists_hasNormalForm"])
  n23(["① sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  n1 --> n2
  n2 --> n23
  n3 --> n22
  n4 --> n13
  n5 --> n1
  n5 --> n7
  n5 --> n8
  n6 --> n20
  n7 --> n1
  n9 --> n10
  n10 --> n6
  n11 --> n12
  n12 --> n5
  n12 --> n14
  n13 --> n11
  n14 --> n0
  n15 --> n4
  n15 --> n9
  n16 --> n3
  n17 --> n18
  n17 --> n19
  n18 --> n16
  n19 --> n3
  n20 --> n21
  n21 --> n23
```

## grh-compact

jet の評価の頂点：① `norm_jet_le_of_isAdmissibleComb`（大きさ ≤ s_∞）、② `Pair.log_norm_map_norm_sq_trivialLift`（大きさ = s_∞（L 値））、③a `thetaProducts_normal_form`（正規形）、③c `IsGoodDatum.mem_raises`（持ち上げ一本の付値 ≥ s_fin）、④ `depth_indicator_jet`（付値 ≤ s_fin（鋭さ））

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 上界（根：`exists_family_covolumeSq_le`）

使う評価：①、③a、③c。使わない評価：②、④。橋の段の宣言 9（定理 9）。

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
  n0["IsGoodDatum.exists_move_markOperator"]
  n1["IsGoodDatum.gaugeLe_Bmu_of_isMarked"]
  n2["IsGoodDatum.gaugeLe_collisionSum"]
  n3["IsGoodDatum.gaugeLe_markOperator_pow"]
  n4["IsGoodDatum.gaugeLe_pow_jetCeil_smul"]
  n5(["③c IsGoodDatum.mem_raises"])
  n6[["exists_family_covolumeSq_le"]]
  n7["exists_indexDvd_Bmu_divisible"]
  n8["short_forms"]
  n9["weylNormSq_Bmu_le"]
  n10(["① norm_jet_le_of_isAdmissibleComb"])
  n11(["③a thetaProducts_normal_form"])
  n0 --> n5
  n1 --> n3
  n2 --> n3
  n3 --> n0
  n4 --> n2
  n6 --> n8
  n7 --> n1
  n7 --> n2
  n7 --> n4
  n8 --> n7
  n8 --> n9
  n9 --> n10
```

### 下界（根：`integral_forms_long`）

使う評価：①、②、③a、④。使わない評価：③c。橋の段の宣言 25（定理 23）。

| 宣言 | 場所 | 種類 | 行数 | 届く評価 | ほかの材料（New の定理、直接） |
|---|---:|---:|---:|---:|---:|
| `exists_hasLargeSplit_of_pairs` | New.Curve.DepthPairs:96 | thm | 51 | ③a | 3 |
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
  n0["Pair.exists_isIntegralMeasure"]
  n1(["② Pair.log_norm_map_norm_sq_trivialLift"])
  n2["Pair.norm_conj_intAlgPart_le"]
  n3["crude_rows"]
  n4(["④ depth_indicator_jet"])
  n5["endPeriod_le"]
  n6["heightLe_inv_heckeValueProd_div"]
  n7["heightLe_inv_ratio"]
  n8["heightLe_liftVolume_ratio"]
  n9["heightLe_norm_trivialLift_sq"]
  n10["heightLe_volume_ratio_sq"]
  n11["heightLe_volume_rows"]
  n12[["integral_forms_long"]]
  n13["lineMultiplier_integral_and_small"]
  n14(["① norm_jet_le_of_isAdmissibleComb"])
  n15(["③a thetaProducts_normal_form"])
  n16["comparisonForm"]
  n17["comparisonForm_apply"]
  n18["comparisonForm_mem_integralForms"]
  n19["exists_comparison_forms"]
  n20["exists_hasLargeSplit_of_pairs"]
  n21["exists_isFamily"]
  n22["exists_isFitFamily"]
  n23["exists_mFoldTwist_selmerLengthLe"]
  n24["exists_modKernel_integral_bound"]
  n25["inner_adjoint_comparisonForm"]
  n26["lineScale"]
  n27["normSqAt_comparisonForm_le"]
  n28["tableTheta_adjoint_eq_zero"]
  n0 --> n24
  n2 --> n14
  n3 --> n5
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
  n12 --> n22
  n13 --> n24
  n16 --> n26
  n17 --> n16
  n17 --> n26
  n18 --> n16
  n18 --> n17
  n18 --> n26
  n19 --> n16
  n19 --> n18
  n19 --> n25
  n19 --> n26
  n19 --> n27
  n19 --> n28
  n20 --> n15
  n21 --> n0
  n22 --> n23
  n23 --> n21
  n24 --> n14
  n25 --> n16
  n25 --> n17
  n25 --> n26
  n26 --> n13
  n27 --> n16
  n27 --> n17
  n27 --> n26
  n28 --> n16
  n28 --> n17
  n28 --> n26
```


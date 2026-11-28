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


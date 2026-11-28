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


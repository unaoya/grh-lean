# 二つの版の枝の対応

生成：`study/tools/edition_map.py`。材料は両方の版の支配木（`decls.domtree.tsv`）。機械の集計。名前が同じ宣言で照合した手がかりで、主張の同一は確かめていない。

## grh の枝 → grh-compact の枝

grh の枝の中の宣言のうち、grh-compact にも同じ名前があるものが、grh-compact のどの枝に入るか。

| grh の枝の頂点 | 役割 | 宣言 | 同じ名前 | grh-compact での行き先（宣言の数） | 主なフォルダ |
|---|---|---:|---:|---|---|
| `New.Data.integral_forms_long` | C：整な形式は長い | 3887 | 218 | integral_forms_long 160、共有 56、exchange_theorem 2 | Congruences 1644、Determinant 1020 |
| `New.Data.exists_err_gaugeLe_compositeLift` |  | 924 | 83 | exists_family_covolumeSq_le 76、共有 7 | UpperBound 828、Derivatives 84 |
| `New.Data.seesaw_identity` | シーソー恒等式 | 418 | 9 | seesaw 8、共有 1 | UpperBound 417、Derivatives 1 |
| `New.Data.enough_forms` | B：十分な形式 | 403 | 20 | ramifiedColumns_fill_rows 16、共有 3、exists_family_covolumeSq_le 1 | Spanning 398、Reduction 5 |
| `New.Filling.enorm_amplitudeSum_mul_le` |  | 339 | 23 | ramifiedColumns_fill_rows 22、共有 1 | Spanning 339 |
| `New.Data.exists_besselSystem` | ベッセルの系 | 222 | 3 | exists_besselSystem 3 | Spanning 220、Appendix 2 |
| `New.Filling.sum_termSize_mul_le` |  | 178 | 3 | ramifiedColumns_fill_rows 3 | Spanning 178 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` |  | 177 | 1 | 共有 1 | Appendix 177 |
| `New.Parameters.exists_hasNormalForm` |  | 77 | 0 |  | Derivatives 77 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` |  | 68 | 4 | seesaw 4 | Spanning 68 |
| `New.Filling.nonempty_linkSplitting` |  | 66 | 3 | ramifiedColumns_fill_rows 3 | Spanning 66 |
| `New.DiscreteSeries.IsSteep.exists_isStationary` |  | 55 | 0 |  | Appendix 55 |
| `New.Data.instIsAdmissibleEFilling` |  | 52 | 5 | 共有 5 | Spanning 48、Reduction 4 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` |  | 48 | 1 | ramifiedColumns_fill_rows 1 | Spanning 48 |
| `New.Floors.Gauge.lintegral_le_of_shells` |  | 42 | 0 |  | Spanning 42 |
| `New.Data.span_short_integralRamified_eq_top` | A：短い形式（張る） | 40 | 2 | exists_family_covolumeSq_le 1、共有 1 | UpperBound 33、Reduction 7 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` |  | 39 | 0 |  | Spanning 37、UpperBound 1 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` |  | 34 | 0 |  | Spanning 34 |
| `New.Filling.pairDiscriminant_sq_le` |  | 30 | 0 |  | Spanning 30 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` |  | 28 | 1 | 共有 1 | Derivatives 28 |
| `New.Filling.exists_lifts_linkDiscSq_le` |  | 23 | 1 | ramifiedColumns_fill_rows 1 | Spanning 23 |
| `New.Parameters.exists_isTightFrame_coprime` |  | 21 | 0 |  | Derivatives 21 |
| `New.Filling.exists_isFillingData` |  | 19 | 0 |  | Spanning 19 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` |  | 19 | 0 |  | UpperBound 19 |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` |  | 18 | 0 |  | UpperBound 18 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` |  | 18 | 0 |  | Spanning 18 |
| `New.Parameters.norm_jet_jetSeries_le_one` |  | 18 | 1 | 共有 1 | Derivatives 18 |
| `New.Filling.card_reducedImage_besselU` |  | 17 | 0 |  | Spanning 17 |
| `New.Data.indexLe_normalizedPoincare` | A：短い形式（指数） | 16 | 0 |  | Reduction 15、UpperBound 1 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` |  | 15 | 0 |  | Spanning 15 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` |  | 12 | 0 |  | Spanning 12 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` |  | 12 | 0 |  | Spanning 12 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` |  | 11 | 0 |  | Spanning 11 |
| `New.Data.trace_heckeOnGood_eq` |  | 10 | 1 | 共有 1 | Spanning 9、Reduction 1 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` |  | 10 | 0 |  | Spanning 10 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` |  | 10 | 0 |  | Spanning 10 |
| `New.Parameters.exists_isJetConjugation` |  | 10 | 0 |  | Derivatives 8、UpperBound 2 |

## grh-compact の枝 → grh の枝

grh-compact の枝の中の宣言のうち、grh にも同じ名前があるものが、grh のどの枝に入るか。

| grh-compact の枝の頂点 | 役割 | 宣言 | 同じ名前 | grh での行き先（宣言の数） | 主なフォルダ |
|---|---|---:|---:|---|---|
| `Data.integral_forms_long` | C：整な形式は長い | 793 | 161 | integral_forms_long 160、共有 1 | Selmer 235、Rows 193 |
| `Data.ramifiedColumns_fill_rows` | filling | 309 | 121 | 共有 75、enorm_amplitudeSum_mul_le 22、enough_forms 16、sum_termSize_mul_le 3 | Filling 281、RealPlace 23 |
| `Data.exists_family_covolumeSq_le` | A＋B をまとめた定理（枝の中身はほぼ A） | 256 | 82 | exists_err_gaugeLe_compositeLift 76、共有 4、span_short_integralRamified_eq_top 1、enough_forms 1 | TwistedHecke 96、Columns 59 |
| `Data.seesaw` | シーソー恒等式 | 109 | 13 | seesaw_identity 8、exists_poincareAt_eq_poincareMap_comp 4、共有 1 | Seesaw 103、Filling 6 |
| `Data.exists_besselSystem` | ベッセルの系 | 59 | 12 | 共有 9、exists_besselSystem 3 | RealPlace 37、DiscreteSeries 19 |
| `exchange_theorem` | 交換恒等式 | 42 | 2 | integral_forms_long 2 | Exchange 42 |
| `IsTwoFactor.laplace_method` | ラプラス法 | 20 | 0 |  | DiscreteSeries 20 |


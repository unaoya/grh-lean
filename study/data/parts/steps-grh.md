# 議論のステップ固有の宣言と共通の土台（grh）

生成：`study/tools/step_owners.py`。頂点の表は AI の判断（`study/data/parts/heads-grh.csv`）。数は機械の集計。

主不等式の閉包の New の宣言（頂点を除く）9804：固有 4789、共通の土台 4999、どの頂点からも届かない 16（主不等式の証明が直接使うものなど）。

## 1. 頂点ごとの固有の宣言

| 頂点 | 宣言 | 固有の宣言 |
|---|---|---:|
| ①jetの大きさ | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | 2 |
| ②L値の大きさ | `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | 10 |
| ③正規形 | `New.Parameters.exists_hasNormalForm` | 76 |
| ③付値≥ | `New.Parameters.norm_jet_minorProd_jetSeries_le` | 2 |
| ③持ち上げ一本 | `New.Parameters.mem_raises_predictedDivisibility` | 2 |
| ④鋭さ | `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | 209 |
| 橋上:シーソー | `New.Data.seesaw_identity` | 417 |
| 橋下:交換恒等式 | `New.Exchange.exchange_identity` | 213 |
| 橋下:正方形 | `New.Exchange.one_square_identity_of_isEdgeFamily` | 38 |
| 橋下:鎖の分解 | `New.Data.exists_chainDeterminant_one_div_eq` | 65 |
| 橋下:比較作用素 | `New.Data.IsComparisonOperator.exists_normDet_sq_mul_det_eq` | 2 |
| 橋下:Rallis | `New.LValueData.inner_thetaLift_constForm_self` | 5 |
| 上:大きさ | `New.Data.weylNormSq_compositeLift_le` | 33 |
| 上:整除性 | `New.Data.exists_err_gaugeLe_compositeLift` | 357 |
| 上:定理A(a) | `New.Data.span_short_integralRamified_eq_top` | 8 |
| 上:定理A(b) | `New.Data.indexLe_normalizedPoincare` | 15 |
| B:定理B | `New.Data.enough_forms` | 402 |
| 下:組の比 | `New.Data.heightLe_inv_ratio` | 54 |
| 下:一本の持ち上げ | `New.Data.heightLe_liftDeterminant_ratio` | 263 |
| 下:体積の比 | `New.Data.heightLe_chainDeterminant_one_div` | 2 |
| 下:補助の形式 | `New.Data.exists_span_isAuxiliaryForm_eq_top` | 451 |
| 下:積公式 | `New.TwistedLattice.covolume_add_index_nonneg` | 19 |
| 下:定理C | `New.Data.integral_forms_long` | 8 |
| 誤差上:単因子 | `New.FrobeniusCycle.elementary_divisors` | 444 |
| 誤差下:良いひねり | `New.exists_isRegularFamily` | 1692 |

## 2. 共通の土台：使う頂点の組（多い順に 40）

| 使う頂点の組 | 宣言 | 主なフォルダ |
|---|---:|---|
| B:定理B、下:一本の持ち上げ | 1381 | Spanning.RemainingTerms 610、Spanning.Unfolding 406、Spanning.Bessel 181 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ | 1135 | Spanning.Frames 490、Spanning.Unfolding 416、Spanning.Bessel 204 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:補助の形式 | 288 | Appendix.DiscreteSeries 283、Determinant.AuxiliaryForms 2、UpperBound.Objects 1 |
| 下:一本の持ち上げ、橋下:比較作用素 | 153 | OneLift.ComparisonOperator 146、UpperBound.Kernels 4、OneLift.LiftVolumeHeight 3 |
| 下:定理C、下:補助の形式、橋下:鎖の分解 | 141 | Determinant.Chain 118、Determinant.AuxiliaryForms 13、UpperBound.Objects 9 |
| 下:一本の持ち上げ、下:組の比 | 126 | OneLift.FalseLifts 119、OneLift.TestedForms 3、OneLift.ComparisonOperator 2 |
| B:定理B、①jetの大きさ、②L値の大きさ、③付値≥、③持ち上げ一本、④鋭さ、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 87 | Derivatives.Vacuum 54、Derivatives.Field 27、Reduction.Data 6 |
| B:定理B、④鋭さ、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 83 | Reduction.Data 83 |
| 下:一本の持ち上げ、誤差下:良いひねり | 72 | Determinant.Exchange 34、Spanning.Multiplicities 13、Determinant.Norms 7 |
| ③付値≥、上:整除性 | 67 | Derivatives.Divisibility 65、Derivatives.Vacuum 2 |
| B:定理B、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 58 | Reduction.Data 31、Derivatives.Field 14、UpperBound.Objects 13 |
| B:定理B、①jetの大きさ、②L値の大きさ、③付値≥、③持ち上げ一本、③正規形、④鋭さ、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 56 | Reduction.Data 39、Derivatives.Field 16、Derivatives.Vacuum 1 |
| ②L値の大きさ、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、橋下:Rallis、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 53 | UpperBound.Objects 51、Determinant.Norms 2 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 48 | UpperBound.Objects 45、Reduction.Data 3 |
| 下:組の比、誤差下:良いひねり | 46 | OneLift.HeckeValues 28、UpperBound.Objects 10、Determinant.Twist 6 |
| B:定理B、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 45 | UpperBound.Objects 43、Reduction.Data 2 |
| 上:整除性、誤差上:単因子 | 40 | UpperBound.ElementaryDivisors 34、Reduction.Lattices 6 |
| B:定理B、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、橋上:シーソー | 39 | UpperBound.Objects 37、UpperBound.Size 1、Reduction.Data 1 |
| B:定理B、②L値の大きさ、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 37 | Derivatives.Field 21、Reduction.Data 14、UpperBound.Objects 2 |
| 上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 36 | UpperBound.Objects 36 |
| ③付値≥、④鋭さ、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋下:比較作用素、誤差下:良いひねり | 31 | Derivatives.Vacuum 31 |
| 上:大きさ、上:整除性 | 31 | UpperBound.Divisibility 19、UpperBound.Objects 12 |
| B:定理B、②L値の大きさ、④鋭さ、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 30 | Reduction.Data 27、Derivatives.Field 3 |
| ③付値≥、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋下:比較作用素、誤差下:良いひねり | 30 | Derivatives.Vacuum 28、Derivatives.FormalGroup 2 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 27 | UpperBound.Seesaw 17、UpperBound.Objects 10 |
| B:定理B、下:一本の持ち上げ、橋下:鎖の分解、誤差下:良いひねり | 25 | Spanning.Multiplicities 24、Reduction.Data 1 |
| 上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋下:比較作用素、誤差下:良いひねり | 20 | Derivatives.Vacuum 15、Derivatives.FormalGroup 4、UpperBound.Seesaw 1 |
| 下:一本の持ち上げ、橋下:比較作用素、誤差下:良いひねり | 20 | UpperBound.Kernels 15、OneLift.ComparisonOperator 4、Derivatives.Vacuum 1 |
| B:定理B、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、誤差下:良いひねり | 19 | Reduction.Data 15、UpperBound.Seesaw 4 |
| ①jetの大きさ、下:一本の持ち上げ、橋下:比較作用素、誤差下:良いひねり | 19 | UpperBound.Kernels 19 |
| ①jetの大きさ、②L値の大きさ、下:一本の持ち上げ、橋下:比較作用素、誤差下:良いひねり | 18 | Derivatives.Vacuum 9、UpperBound.Kernels 7、Derivatives.Field 2 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、橋上:シーソー | 18 | UpperBound.Objects 11、UpperBound.Seesaw 3、Spanning.Unfolding 2 |
| B:定理B、上:定理A(a)、上:定理A(b)、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 17 | UpperBound.Objects 17 |
| 上:定理A(a)、上:定理A(b)、下:体積の比、下:定理C、下:補助の形式、橋下:鎖の分解 | 17 | UpperBound.Objects 15、Determinant.Chain 2 |
| 上:定理A(a)、上:定理A(b)、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 16 | UpperBound.Objects 16 |
| B:定理B、上:定理A(a)、上:定理A(b)、上:整除性、橋上:シーソー | 16 | UpperBound.Size 15、UpperBound.Objects 1 |
| ②L値の大きさ、下:組の比、誤差下:良いひねり | 16 | OneLift.HeckeValues 16 |
| 下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 16 | UpperBound.Objects 14、Determinant.Twist 1、Determinant.Norms 1 |
| B:定理B、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 15 | UpperBound.Objects 12、Reduction.Data 3 |
| ②L値の大きさ、下:一本の持ち上げ、下:組の比、誤差下:良いひねり | 15 | Determinant.Norms 13、UpperBound.Objects 2 |

## 3. 共通の土台の、使う頂点の数ごとの宣言

| 使う頂点の数 | 宣言 |
|---:|---:|
| 2 | 2025 |
| 3 | 261 |
| 4 | 1263 |
| 5 | 400 |
| 6 | 127 |
| 7 | 118 |
| 8 | 81 |
| 9 | 105 |
| 10 | 58 |
| 11 | 86 |
| 12 | 61 |
| 13 | 35 |
| 14 | 59 |
| 15 | 123 |
| 16 | 42 |
| 17 | 3 |
| 18 | 6 |
| 19 | 90 |
| 20 | 56 |


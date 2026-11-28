# 議論のステップ固有の宣言と共通の土台（grh、見方：定義の中の定理を除く）

生成：`study/tools/step_owners.py`。頂点の表は AI の判断（`study/data/parts/heads-grh.csv`）。数は機械の集計。

主不等式の閉包の New の宣言（頂点を除く）9692：固有 6557、共通の土台 3119、どの頂点からも届かない 16（主不等式の証明が直接使うものなど）。

## 1. 頂点ごとの固有の宣言

| 頂点 | 宣言 | 固有の宣言 |
|---|---|---:|
| ①jetの大きさ | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | 2 |
| ②L値の大きさ | `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | 10 |
| ③正規形 | `New.Parameters.exists_hasNormalForm` | 76 |
| ③付値≥ | `New.Parameters.norm_jet_minorProd_jetSeries_le` | 2 |
| ③持ち上げ一本 | `New.Parameters.mem_raises_predictedDivisibility` | 2 |
| ④鋭さ | `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | 209 |
| 橋上:シーソー | `New.Data.seesaw_identity` | 410 |
| 橋下:交換恒等式 | `New.Exchange.exchange_identity` | 209 |
| 橋下:正方形 | `New.Exchange.one_square_identity_of_isEdgeFamily` | 38 |
| 橋下:鎖の分解 | `New.Data.exists_chainDeterminant_one_div_eq` | 65 |
| 橋下:比較作用素 | `New.Data.IsComparisonOperator.exists_normDet_sq_mul_det_eq` | 2 |
| 橋下:Rallis | `New.LValueData.inner_thetaLift_constForm_self` | 5 |
| 上:大きさ | `New.Data.weylNormSq_compositeLift_le` | 33 |
| 上:整除性 | `New.Data.exists_err_gaugeLe_compositeLift` | 355 |
| 上:定理A(a) | `New.Data.span_short_integralRamified_eq_top` | 8 |
| 上:定理A(b) | `New.Data.indexLe_normalizedPoincare` | 16 |
| B:定理Bと目標≠0 | `New.Data.enough_forms` | 1891 |
| 下:組の比 | `New.Data.heightLe_inv_ratio` | 54 |
| 下:一本の持ち上げ | `New.Data.heightLe_liftDeterminant_ratio` | 344 |
| 下:体積の比 | `New.Data.heightLe_chainDeterminant_one_div` | 2 |
| 下:補助の形式 | `New.Data.exists_span_isAuxiliaryForm_eq_top` | 450 |
| 下:積公式 | `New.TwistedLattice.covolume_add_index_nonneg` | 19 |
| 下:定理C | `New.Data.integral_forms_long` | 12 |
| 誤差上:単因子 | `New.FrobeniusCycle.elementary_divisors` | 444 |
| 誤差下:良いひねり | `New.exists_isRegularFamily` | 1689 |
| B:定理Bと目標≠0 | `New.Data.finrank_targetForms_ne_zero` | 1891 |
| ポアンカレ級数 | `New.Filling.Fits.petersson_poincare` | 9 |
| ベッセル系の存在 | `New.Data.exists_besselSystem` | 201 |
| ポアンカレ級数 | `New.Filling.Fits.integral_mul_poincareSeries` | 9 |
（同じラベルの頂点は一つのステップとして数える。固有の数はラベルごと。）

## 2. 共通の土台：使う頂点の組（多い順に 40）

| 使う頂点の組 | 宣言 | 主なフォルダ |
|---|---:|---|
| B:定理Bと目標≠0、ベッセル系の存在 | 382 | Spanning.Frames 360、Spanning.Bessel 22 |
| ベッセル系の存在、下:補助の形式 | 283 | Appendix.DiscreteSeries 279、Determinant.AuxiliaryForms 2、Reduction.Data 1 |
| B:定理Bと目標≠0、ポアンカレ級数 | 248 | Spanning.Unfolding 215、Spanning.Bessel 19、Spanning.RemainingTerms 14 |
| 下:定理C、下:補助の形式、橋下:鎖の分解 | 140 | Determinant.Chain 118、Determinant.AuxiliaryForms 13、UpperBound.Objects 8 |
| 下:一本の持ち上げ、下:組の比 | 126 | OneLift.FalseLifts 119、OneLift.TestedForms 3、OneLift.ComparisonOperator 2 |
| 下:一本の持ち上げ、誤差下:良いひねり | 93 | Determinant.Exchange 34、Spanning.Multiplicities 16、UpperBound.Kernels 15 |
| B:定理Bと目標≠0、ポアンカレ級数、上:定理A(a)、上:定理A(b) | 68 | Spanning.Unfolding 65、Spanning.Bessel 3 |
| ①jetの大きさ、②L値の大きさ、③付値≥、④鋭さ、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋上:シーソー、誤差下:良いひねり | 66 | Derivatives.Vacuum 51、Derivatives.Field 15 |
| ③付値≥、上:整除性 | 66 | Derivatives.Divisibility 64、Derivatives.Vacuum 2 |
| 下:一本の持ち上げ、橋下:比較作用素 | 66 | OneLift.ComparisonOperator 63、OneLift.LiftVolumeHeight 3 |
| B:定理Bと目標≠0、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 50 | Reduction.Data 50 |
| 下:組の比、誤差下:良いひねり | 47 | OneLift.HeckeValues 28、UpperBound.Objects 10、Determinant.Twist 7 |
| 上:整除性、誤差上:単因子 | 40 | UpperBound.ElementaryDivisors 34、Reduction.Lattices 6 |
| B:定理Bと目標≠0、ベッセル系の存在、ポアンカレ級数、上:定理A(a)、上:定理A(b) | 37 | Spanning.Bessel 34、Spanning.MainTerm 3 |
| B:定理Bと目標≠0、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、橋上:シーソー | 36 | UpperBound.Objects 33、Reduction.Data 2、UpperBound.Size 1 |
| 上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 35 | UpperBound.Objects 35 |
| 上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 33 | UpperBound.Objects 33 |
| ③付値≥、④鋭さ、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、誤差下:良いひねり | 31 | Derivatives.Vacuum 31 |
| 上:大きさ、上:整除性 | 31 | UpperBound.Divisibility 19、UpperBound.Objects 12 |
| ③付値≥、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、誤差下:良いひねり | 30 | Derivatives.Vacuum 28、Derivatives.FormalGroup 2 |
| B:定理Bと目標≠0、ベッセル系の存在、上:定理A(a)、上:定理A(b)、下:一本の持ち上げ、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 27 | UpperBound.Objects 25、Reduction.Data 2 |
| B:定理Bと目標≠0、①jetの大きさ、②L値の大きさ、③付値≥、③持ち上げ一本、③正規形、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 26 | Reduction.Data 22、Derivatives.Field 4 |
| ②L値の大きさ、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、橋下:Rallis、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 26 | UpperBound.Objects 25、Determinant.Norms 1 |
| B:定理Bと目標≠0、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 24 | Reduction.Data 24 |
| B:定理Bと目標≠0、上:定理A(a)、上:定理A(b) | 22 | Reduction.ShortAndEnough 8、Spanning.Unfolding 6、UpperBound.Size 6 |
| B:定理Bと目標≠0、ベッセル系の存在、ポアンカレ級数 | 21 | Spanning.Bessel 21 |
| B:定理Bと目標≠0、上:定理A(a)、上:定理A(b)、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 21 | UpperBound.Seesaw 16、UpperBound.Objects 5 |
| ②L値の大きさ、下:一本の持ち上げ、下:組の比、橋下:Rallis、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 21 | UpperBound.Objects 20、Determinant.Norms 1 |
| 上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、誤差下:良いひねり | 20 | Derivatives.Vacuum 15、Derivatives.FormalGroup 4、UpperBound.Seesaw 1 |
| B:定理Bと目標≠0、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:組の比、下:補助の形式、橋上:シーソー、誤差下:良いひねり | 19 | Reduction.Data 14、UpperBound.Seesaw 4、UpperBound.Objects 1 |
| ①jetの大きさ、②L値の大きさ、下:一本の持ち上げ、誤差下:良いひねり | 19 | Derivatives.Vacuum 9、UpperBound.Kernels 7、Derivatives.Field 2 |
| ①jetの大きさ、下:一本の持ち上げ、誤差下:良いひねり | 19 | UpperBound.Kernels 19 |
| B:定理Bと目標≠0、上:定理A(a)、上:定理A(b)、上:整除性、橋上:シーソー | 18 | UpperBound.Size 16、UpperBound.Objects 2 |
| ②L値の大きさ、下:一本の持ち上げ、下:組の比、誤差下:良いひねり | 18 | Determinant.Norms 10、UpperBound.Objects 8 |
| ②L値の大きさ、下:組の比、誤差下:良いひねり | 18 | OneLift.HeckeValues 18 |
| B:定理Bと目標≠0、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:定理C、下:補助の形式、橋上:シーソー、橋下:鎖の分解 | 17 | UpperBound.Objects 14、Reduction.Data 3 |
| B:定理Bと目標≠0、下:一本の持ち上げ、橋下:鎖の分解、誤差下:良いひねり | 17 | Spanning.Multiplicities 16、Reduction.Data 1 |
| B:定理Bと目標≠0、②L値の大きさ、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 15 | Reduction.Data 15 |
| B:定理Bと目標≠0、上:大きさ、上:定理A(a)、上:定理A(b)、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:鎖の分解、誤差下:良いひねり | 15 | Derivatives.Field 13、Reduction.Data 2 |
| 上:整除性、橋上:シーソー | 15 | UpperBound.Objects 11、UpperBound.Size 3、UpperBound.Divisibility 1 |

## 3. 共通の土台の、使う頂点の数ごとの宣言

| 使う頂点の数 | 宣言 |
|---:|---:|
| 2 | 1502 |
| 3 | 309 |
| 4 | 229 |
| 5 | 147 |
| 6 | 156 |
| 7 | 125 |
| 8 | 64 |
| 9 | 101 |
| 10 | 106 |
| 11 | 54 |
| 12 | 45 |
| 13 | 33 |
| 14 | 34 |
| 15 | 68 |
| 16 | 66 |
| 17 | 21 |
| 18 | 17 |
| 19 | 8 |
| 20 | 8 |
| 21 | 26 |

## 4. 共通の土台の名前ごと（名前は AI の判断）

| 土台 | 宣言 | 主なフォルダ | 使う頂点（宣言の数の多い順） |
|---|---:|---|---|
| ポアンカレ級数とベッセル関数の機構 | 769 | Spanning.Frames 360、Spanning.Unfolding 289、Spanning.Bessel 101 | B:定理Bと目標≠0 769、ベッセル系の存在 441、ポアンカレ級数 375、上:定理A(a) 116、上:定理A(b) 115、下:補助の形式 2 |
| 対象：持ち上げの鎖と形式の空間 | 454 | UpperBound.Objects 454 | 橋下:鎖の分解 299、上:定理A(a) 281、橋上:シーソー 279、下:補助の形式 273、上:定理A(b) 270、下:定理C 269 |
| データ・CM 体・素点 | 441 | Reduction.Data 284、Derivatives.Field 139、Reduction.ShortAndEnough 12 | 下:一本の持ち上げ 392、誤差下:良いひねり 388、下:補助の形式 386、下:組の比 363、上:大きさ 356、上:定理A(a) 356 |
| jet の土台：真空・正規形・整除性 | 341 | Derivatives.Vacuum 173、Derivatives.Divisibility 86、UpperBound.Kernels 61 | 上:整除性 264、誤差下:良いひねり 237、下:一本の持ち上げ 229、③付値≥ 225、下:組の比 186、下:補助の形式 182 |
| 離散系列の周期（ラプラス法） | 279 | Appendix.DiscreteSeries 279 | ベッセル系の存在 279、下:補助の形式 279 |
| 持ち上げの鎖のノルム | 179 | Determinant.Chain 144、Determinant.Norms 35 | 橋下:鎖の分解 157、下:定理C 135、下:補助の形式 134、下:一本の持ち上げ 39、誤差下:良いひねり 25、下:体積の比 17 |
| 偽の持ち上げと試験形式 | 137 | OneLift.FalseLifts 123、OneLift.TestedForms 14 | 下:一本の持ち上げ 137、下:組の比 131、誤差下:良いひねり 14、下:定理C 4、橋下:比較作用素 4 |
| 上界の大きさと整除性の部品 | 127 | UpperBound.Size 67、UpperBound.ElementaryDivisors 34、UpperBound.Divisibility 26 | 上:整除性 90、上:定理A(a) 50、上:定理A(b) 48、B:定理Bと目標≠0 38、上:大きさ 38、誤差上:単因子 34 |
| 比較作用素の部品 | 90 | OneLift.ComparisonOperator 87、OneLift.LiftVolumeHeight 3 | 下:一本の持ち上げ 90、橋下:比較作用素 74、誤差下:良いひねり 17、下:補助の形式 14、下:定理C 10、橋下:鎖の分解 10 |
| ヘッケ L 値（ランク 1 の持ち上げ） | 84 | OneLift.HeckeValues 84 | 誤差下:良いひねり 81、下:組の比 79、②L値の大きさ 48、橋下:Rallis 23、下:一本の持ち上げ 22、下:定理C 22 |
| シーソーの部品 | 44 | UpperBound.Seesaw 44 | 下:補助の形式 43、橋上:シーソー 43、下:一本の持ち上げ 26、下:組の比 25、誤差下:良いひねり 25、上:整除性 24 |
| 高さと格子の一般論 | 44 | Reduction.Lattices 44 | 下:積公式 33、下:定理C 32、上:定理A(b) 22、下:一本の持ち上げ 11、下:体積の比 11、下:組の比 10 |
| 交換恒等式の部品 | 42 | Determinant.Exchange 42 | 下:一本の持ち上げ 37、誤差下:良いひねり 37、下:定理C 7、下:補助の形式 7、橋下:鎖の分解 7、橋下:交換恒等式 4 |
| ヘッケ固有系と重複度 | 36 | Spanning.Multiplicities 36 | 下:一本の持ち上げ 35、誤差下:良いひねり 35、橋下:鎖の分解 20、B:定理Bと目標≠0 17 |
| ひねりの条件 | 27 | Determinant.Twist 27 | 下:組の比 26、誤差下:良いひねり 22、下:一本の持ち上げ 19、下:定理C 19、下:補助の形式 7、橋下:鎖の分解 7 |
| 格子の経路（補助の形式） | 22 | Determinant.AuxiliaryForms 22 | 下:補助の形式 22、下:定理C 17、橋下:鎖の分解 13、B:定理Bと目標≠0 3、誤差下:良いひねり 3、ベッセル系の存在 2 |
| 合同とガロア表現 | 3 | Congruences.GaloisRepresentations 3 | 誤差下:良いひねり 3、下:組の比 2、下:一本の持ち上げ 1 |

## 5. 頂点ごとの固有の宣言の内訳（フォルダ）

| 頂点 | 固有 | 主なフォルダ |
|---|---:|---|
| ①jetの大きさ | 2 | UpperBound.Kernels 2 |
| ②L値の大きさ | 10 | OneLift.HeckeValues 10 |
| ③正規形 | 76 | Derivatives.FormalGroup 75、Derivatives.Divisibility 1 |
| ③付値≥ | 2 | Derivatives.Divisibility 2 |
| ③持ち上げ一本 | 2 | UpperBound.Kernels 2 |
| ④鋭さ | 209 | Derivatives.Sharpness 178、Derivatives.Vacuum 20、Derivatives.Divisibility 11 |
| 橋上:シーソー | 410 | UpperBound.Seesaw 394、UpperBound.Objects 14、Derivatives.Field 1、UpperBound.Divisibility 1 |
| 橋下:交換恒等式 | 209 | Determinant.Exchange 209 |
| 橋下:正方形 | 38 | Determinant.Exchange 38 |
| 橋下:鎖の分解 | 65 | Determinant.Chain 34、Determinant.Norms 18、Spanning.Multiplicities 13 |
| 橋下:比較作用素 | 2 | OneLift.LiftVolumeHeight 2 |
| 橋下:Rallis | 5 | OneLift.HeckeValues 5 |
| 上:大きさ | 33 | UpperBound.Size 17、UpperBound.Objects 8、Reduction.Data 3、Reduction.Zeros 2 |
| 上:整除性 | 355 | UpperBound.Divisibility 239、UpperBound.Objects 92、UpperBound.Size 13、Derivatives.Field 5 |
| 上:定理A(a) | 8 | UpperBound.Size 5、Reduction.ShortAndEnough 3 |
| 上:定理A(b) | 16 | Reduction.Lattices 7、Reduction.ShortAndEnough 7、Reduction.IntegralTargetForms 1、UpperBound.Divisibility 1 |
| B:定理Bと目標≠0 | 1891 | Spanning.RemainingTerms 611、Spanning.Unfolding 552、Spanning.MainTerm 237、Spanning.Frames 233 |
| 下:組の比 | 54 | OneLift.HeckeValues 31、OneLift.TestedForms 11、OneLift.FalseLifts 4、Determinant.Twist 3 |
| 下:一本の持ち上げ | 344 | OneLift.ComparisonOperator 283、OneLift.LiftVolumeHeight 27、Determinant.Norms 8、OneLift.HeckeValues 7 |
| 下:体積の比 | 2 | Determinant.Chain 2 |
| 下:補助の形式 | 450 | Determinant.AuxiliaryForms 410、UpperBound.Objects 17、Appendix.DiscreteSeries 11、Determinant.Chain 11 |
| 下:積公式 | 19 | Reduction.Lattices 19 |
| 下:定理C | 12 | Determinant.Twist 5、Reduction.IntegralTargetForms 4、UpperBound.Objects 2、Determinant.AuxiliaryForms 1 |
| 誤差上:単因子 | 444 | UpperBound.ElementaryDivisors 442、Reduction.Lattices 2 |
| 誤差下:良いひねり | 1689 | Congruences.FirstOrder 469、Congruences.Lifting 444、Congruences.Selmer 441、Congruences.GaloisRepresentations 156 |
| B:定理Bと目標≠0 | 1891 | Spanning.RemainingTerms 611、Spanning.Unfolding 552、Spanning.MainTerm 237、Spanning.Frames 233 |
| ポアンカレ級数 | 9 | Spanning.Unfolding 9 |
| ベッセル系の存在 | 201 | Spanning.Frames 107、Spanning.Bessel 91、Appendix.DiscreteSeries 2、Spanning.MainTerm 1 |
| ポアンカレ級数 | 9 | Spanning.Unfolding 9 |


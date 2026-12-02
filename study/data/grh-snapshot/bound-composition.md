# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6552 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 8296 |
| `exists_few_translates_finrank_map_ge` | 上界 | 37 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21462 |

上界の合併 8573、下界の合併 21462、上界だけ 1482、下界だけ 14371、共通 7091。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1062 | 1155 | 0 | 2015 | 5 | 856 | 1159 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 0 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 734 | 758 | 0 | 1443 | 0 | 682 | 761 |
| Lib.Cohomology | 0 | 0 | 0 | 1075 | 0 | 1075 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 644 | 644 | 0 | 864 | 0 | 220 | 644 |
| Lib.GLn | 319 | 325 | 0 | 427 | 15 | 107 | 320 |
| Lib.GaloisRep | 0 | 0 | 0 | 744 | 0 | 744 | 0 |
| Lib.General | 978 | 1104 | 9 | 2206 | 25 | 1118 | 1088 |
| Lib.LocalGL | 0 | 2 | 0 | 171 | 0 | 169 | 2 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1035 | 0 | 1035 | 0 |
| Lib.Shimura | 108 | 108 | 0 | 1405 | 0 | 1297 | 108 |
| Lib.SiegelWeil | 0 | 0 | 0 | 595 | 0 | 595 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1181 | 1226 | 0 | 1804 | 91 | 626 | 1178 |
| New.AutomorphicForm | 122 | 157 | 0 | 168 | 114 | 105 | 63 |
| New.DiscreteSeries | 0 | 0 | 0 | 315 | 0 | 315 | 0 |
| New.ElementaryDivisors | 0 | 358 | 0 | 0 | 358 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 462 | 0 | 462 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1783 | 0 | 1783 | 0 |
| New.JetEstimates | 14 | 70 | 0 | 92 | 68 | 76 | 16 |
| New.LinearAlgebra | 0 | 156 | 28 | 50 | 171 | 37 | 13 |
| New.LowerBound | 1 | 1 | 0 | 1506 | 0 | 1505 | 1 |
| New.NumberTheory | 274 | 570 | 0 | 461 | 286 | 146 | 315 |
| New.ProductFormula | 5 | 40 | 0 | 51 | 22 | 33 | 18 |
| New.Setting | 230 | 237 | 0 | 252 | 4 | 11 | 241 |
| New.ThetaFunction | 100 | 257 | 0 | 426 | 6 | 131 | 295 |
| New.ThetaLift | 136 | 243 | 0 | 519 | 158 | 426 | 93 |
| New.UpperBound | 29 | 96 | 0 | 0 | 114 | 0 | 0 |
| New.YoungDiagram | 175 | 173 | 0 | 233 | 45 | 85 | 148 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.Shimura | 108 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 16、Lib.Shimura.HeckeTower.HeckeData 6 | 114 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic） |
| Lib.ClassField | 761 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 230 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldTower）、`Parameters.zetaExponent_spec`（New.Setting.FieldsAndPlaces） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 190 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


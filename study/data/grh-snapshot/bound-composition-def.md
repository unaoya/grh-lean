# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6120 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 7025 |
| `exists_few_translates_finrank_map_ge` | 上界 | 34 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21214 |

上界の合併 8134、下界の合併 21214、上界だけ 1410、下界だけ 14490、共通 6724。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 972 | 964 | 0 | 1987 | 2 | 924 | 1063 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 580 | 0 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 624 | 202 | 0 | 1425 | 0 | 774 | 651 |
| Lib.Cohomology | 0 | 0 | 0 | 1061 | 0 | 1061 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 631 | 631 | 0 | 855 | 0 | 224 | 631 |
| Lib.GLn | 301 | 306 | 0 | 422 | 15 | 118 | 304 |
| Lib.GaloisRep | 0 | 0 | 0 | 742 | 0 | 742 | 0 |
| Lib.General | 950 | 1054 | 6 | 2185 | 24 | 1123 | 1062 |
| Lib.LocalGL | 0 | 2 | 0 | 170 | 0 | 168 | 2 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1030 | 0 | 1030 | 0 |
| Lib.Shimura | 108 | 108 | 0 | 1396 | 0 | 1288 | 108 |
| Lib.SiegelWeil | 0 | 0 | 0 | 590 | 0 | 590 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1059 | 905 | 0 | 1775 | 30 | 654 | 1121 |
| New.AutomorphicForm | 116 | 151 | 0 | 168 | 110 | 107 | 61 |
| New.DiscreteSeries | 0 | 0 | 0 | 310 | 0 | 310 | 0 |
| New.ElementaryDivisors | 0 | 358 | 0 | 0 | 358 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 453 | 0 | 453 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1765 | 0 | 1765 | 0 |
| New.JetEstimates | 14 | 69 | 0 | 92 | 67 | 76 | 16 |
| New.LinearAlgebra | 0 | 156 | 28 | 50 | 171 | 37 | 13 |
| New.LowerBound | 1 | 1 | 0 | 1491 | 0 | 1490 | 1 |
| New.NumberTheory | 240 | 530 | 0 | 439 | 284 | 153 | 286 |
| New.ProductFormula | 5 | 40 | 0 | 51 | 22 | 33 | 18 |
| New.Setting | 229 | 234 | 0 | 252 | 4 | 12 | 240 |
| New.ThetaFunction | 99 | 229 | 0 | 421 | 6 | 131 | 290 |
| New.ThetaLift | 130 | 233 | 0 | 506 | 158 | 421 | 85 |
| New.UpperBound | 29 | 96 | 0 | 0 | 114 | 0 | 0 |
| New.YoungDiagram | 172 | 170 | 0 | 233 | 45 | 88 | 145 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.Shimura | 108 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 16、Lib.Shimura.HeckeTower.HeckeData 6 | 114 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic） |
| Lib.ClassField | 651 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 63、Lib.ClassField.Places.LocalFields 51、Lib.ClassField.Places.ValuationSubrings 48、Lib.ClassField.GaloisActions.GaloisDefs 45 | 212 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldTower）、`Parameters.zetaExponent_spec`（New.Setting.FieldsAndPlaces） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 190 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


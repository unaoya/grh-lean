# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6125 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 7043 |
| `exists_few_translates_finrank_map_ge` | 上界 | 34 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21268 |

上界の合併 8152、下界の合併 21268、上界だけ 1414、下界だけ 14530、共通 6738。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1135 | 1015 | 0 | 2218 | 2 | 992 | 1226 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 580 | 0 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 617 | 181 | 0 | 1254 | 0 | 624 | 630 |
| Lib.Cohomology | 0 | 0 | 0 | 1058 | 0 | 1058 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 636 | 637 | 0 | 885 | 0 | 248 | 637 |
| Lib.GLn | 71 | 62 | 0 | 138 | 0 | 67 | 71 |
| Lib.GaloisRep | 0 | 2 | 0 | 789 | 0 | 787 | 2 |
| Lib.General | 1177 | 1294 | 6 | 2445 | 39 | 1154 | 1291 |
| Lib.LocalGL | 2 | 31 | 0 | 204 | 3 | 176 | 28 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1087 | 0 | 1087 | 0 |
| Lib.Shimura | 86 | 86 | 0 | 1319 | 0 | 1233 | 86 |
| Lib.SiegelWeil | 0 | 0 | 0 | 590 | 0 | 590 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 921 | 864 | 0 | 1651 | 27 | 680 | 971 |
| New.AutomorphicForm | 116 | 151 | 0 | 168 | 110 | 107 | 61 |
| New.DiscreteSeries | 0 | 0 | 0 | 316 | 0 | 316 | 0 |
| New.Exchange | 0 | 0 | 0 | 471 | 0 | 471 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1770 | 0 | 1770 | 0 |
| New.HeckeColength | 0 | 358 | 0 | 0 | 358 | 0 | 0 |
| New.JetEstimates | 14 | 68 | 0 | 92 | 66 | 76 | 16 |
| New.LinearAlgebra | 0 | 156 | 28 | 50 | 171 | 37 | 13 |
| New.LowerBound | 1 | 1 | 0 | 1495 | 0 | 1494 | 1 |
| New.NumberTheory | 221 | 503 | 0 | 415 | 274 | 152 | 263 |
| New.ProductFormula | 5 | 40 | 0 | 51 | 22 | 33 | 18 |
| New.Setting | 236 | 239 | 0 | 264 | 4 | 13 | 251 |
| New.ThetaFunction | 104 | 243 | 0 | 436 | 6 | 132 | 304 |
| New.ThetaLift | 142 | 259 | 0 | 520 | 172 | 423 | 97 |
| New.UpperBound | 29 | 94 | 0 | 0 | 112 | 0 | 0 |
| New.YoungDiagram | 172 | 173 | 0 | 237 | 48 | 92 | 145 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 2 | Lib.GaloisRep.LocalGlobal.HeckeBaseChange 2 | 4 | `Data.charUnramifiedAt_rankTwist_of_N_mem`（New.ThetaLift.UpperRow.RamifiedLiftVanishing）、`SiegelWeil.spaceChar_div_sqrt_ideleAbs_pow`（Lib.Weil.Unramified.HeckeTransfer）、`Data.IsMarked.charUnramifiedAt_rankTwist`（New.ThetaLift.UpperRow.HeckeTransfer）、`IsSplitLevel.detCharAt_inclGL`（New.NumberTheory.Levels.LevelN.EmbeddedMatrices） |
| Lib.Shimura | 86 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28 | 112 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.ThetaFunction.SpaceTheta.ResolutionProducts） |
| Lib.ClassField | 630 | Lib.ClassField.Places.LocalFields 51、Lib.ClassField.GaloisCohomology.ContinuousCocycles 49、Lib.ClassField.Places.ValuationSubrings 48、Lib.ClassField.GaloisActions.GaloisDefs 45 | 221 | `_private.ThetaLift.UpperRow.LiftsAtLevelPrime.0.Data.norm_detCharAt_diagN_le_liftWeights`（New.ThetaLift.UpperRow.LiftsAtLevelPrime）、`AutChar.HasWeight.apply_det_eq_prod`（Lib.Weil.ExchangeCharacters.TameModulus）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.Parameters.FieldTower） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 192 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


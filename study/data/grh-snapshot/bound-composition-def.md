# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6166 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 6384 |
| `exists_few_translates_finrank_map_ge` | 上界 | 36 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21395 |

上界の合併 7511、下界の合併 21395、上界だけ 761、下界だけ 14645、共通 6750。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1135 | 997 | 0 | 2218 | 1 | 1002 | 1216 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 579 | 0 | 635 | 0 | 15 | 620 |
| Lib.ClassField | 617 | 181 | 0 | 1254 | 0 | 624 | 630 |
| Lib.Cohomology | 0 | 0 | 0 | 1058 | 0 | 1058 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 636 | 636 | 0 | 884 | 0 | 248 | 636 |
| Lib.GLn | 71 | 61 | 0 | 138 | 0 | 67 | 71 |
| Lib.GaloisRep | 0 | 2 | 0 | 789 | 0 | 787 | 2 |
| Lib.General | 975 | 1044 | 6 | 2176 | 4 | 1099 | 1077 |
| Lib.LocalGL | 2 | 31 | 0 | 204 | 3 | 176 | 28 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1087 | 0 | 1087 | 0 |
| Lib.Shimura | 86 | 86 | 0 | 1319 | 0 | 1233 | 86 |
| Lib.SiegelWeil | 0 | 0 | 0 | 252 | 0 | 252 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 930 | 873 | 0 | 1580 | 27 | 600 | 980 |
| KeyTheorems.Exchange | 1 | 1 | 0 | 918 | 0 | 917 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1773 | 0 | 1773 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.AutomorphicForm | 121 | 124 | 0 | 172 | 84 | 110 | 62 |
| New.DiscreteSeries | 0 | 0 | 0 | 326 | 0 | 326 | 0 |
| New.JetEstimates | 14 | 66 | 0 | 92 | 64 | 76 | 16 |
| New.LinearAlgebra | 0 | 0 | 30 | 36 | 30 | 36 | 0 |
| New.LowerBound | 0 | 0 | 0 | 1532 | 0 | 1532 | 0 |
| New.NumberTheory | 228 | 436 | 0 | 423 | 198 | 151 | 272 |
| New.Setting | 236 | 226 | 0 | 264 | 1 | 22 | 242 |
| New.ThetaFunction | 106 | 253 | 0 | 446 | 6 | 131 | 315 |
| New.ThetaLift | 132 | 241 | 0 | 517 | 163 | 429 | 88 |
| New.UpperBound | 29 | 98 | 0 | 0 | 116 | 0 | 0 |
| New.YoungDiagram | 200 | 196 | 0 | 262 | 50 | 93 | 169 |
| NumberTheory.ProductFormula | 5 | 45 | 0 | 65 | 14 | 34 | 31 |
| Representations.FiniteGL | 202 | 202 | 0 | 258 | 0 | 56 | 202 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 2 | Lib.GaloisRep.LocalGlobal.HeckeBaseChange 2 | 4 | `Data.charUnramifiedAt_rankTwist_of_N_mem`（New.ThetaLift.UpperRow.RamifiedLiftVanishing）、`SiegelWeil.spaceChar_div_sqrt_ideleAbs_pow`（Lib.Weil.Unramified.HeckeTransfer）、`Data.IsMarked.charUnramifiedAt_rankTwist`（New.ThetaLift.UpperRow.HeckeTransfer）、`IsSplitLevel.detCharAt_inclGL`（New.NumberTheory.Levels.LevelN.EmbeddedMatrices） |
| Lib.Shimura | 86 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28 | 112 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.ThetaFunction.SpaceTheta.ResolutionProducts） |
| Lib.ClassField | 630 | Lib.ClassField.Places.LocalFields 51、Lib.ClassField.GaloisCohomology.ContinuousCocycles 49、Lib.ClassField.Places.ValuationSubrings 48、Lib.ClassField.GaloisActions.GaloisDefs 45 | 214 | `_private.ThetaLift.UpperRow.LiftsAtLevelPrime.0.Data.norm_detCharAt_diagN_le_liftWeights`（New.ThetaLift.UpperRow.LiftsAtLevelPrime）、`AutChar.HasWeight.apply_det_eq_prod`（Lib.Weil.TameAndSplittingCharacters.TameModulus）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.Parameters.FieldTower） |
| Lib.CM | 620 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 196 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaRescaleQuotientSubOneDivPrime_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


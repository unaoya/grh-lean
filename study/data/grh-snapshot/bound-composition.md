# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6557 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 8314 |
| `exists_few_translates_finrank_map_ge` | 上界 | 37 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21526 |

上界の合併 8592、下界の合併 21526、上界だけ 1487、下界だけ 14421、共通 7105。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1226 | 1319 | 0 | 2249 | 5 | 926 | 1323 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 0 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 727 | 737 | 0 | 1269 | 0 | 529 | 740 |
| Lib.Cohomology | 0 | 0 | 0 | 1072 | 0 | 1072 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 659 | 659 | 0 | 894 | 0 | 235 | 659 |
| Lib.GLn | 72 | 66 | 0 | 140 | 0 | 68 | 72 |
| Lib.GaloisRep | 0 | 2 | 0 | 793 | 0 | 791 | 2 |
| Lib.General | 1211 | 1349 | 9 | 2468 | 40 | 1146 | 1322 |
| Lib.LocalGL | 3 | 32 | 0 | 205 | 3 | 176 | 29 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1093 | 0 | 1093 | 0 |
| Lib.Shimura | 86 | 86 | 0 | 1326 | 0 | 1240 | 86 |
| Lib.SiegelWeil | 0 | 0 | 0 | 595 | 0 | 595 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1041 | 1071 | 0 | 1679 | 88 | 653 | 1026 |
| New.AutomorphicForm | 123 | 158 | 0 | 170 | 114 | 106 | 64 |
| New.DiscreteSeries | 0 | 0 | 0 | 321 | 0 | 321 | 0 |
| New.Exchange | 0 | 0 | 0 | 489 | 0 | 489 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1788 | 0 | 1788 | 0 |
| New.HeckeColength | 0 | 358 | 0 | 0 | 358 | 0 | 0 |
| New.JetEstimates | 14 | 69 | 0 | 92 | 67 | 76 | 16 |
| New.LinearAlgebra | 0 | 156 | 28 | 50 | 171 | 37 | 13 |
| New.LowerBound | 1 | 1 | 0 | 1509 | 0 | 1508 | 1 |
| New.NumberTheory | 255 | 543 | 0 | 437 | 276 | 145 | 292 |
| New.ProductFormula | 5 | 41 | 0 | 51 | 23 | 33 | 18 |
| New.Setting | 237 | 242 | 0 | 264 | 4 | 12 | 252 |
| New.ThetaFunction | 106 | 271 | 0 | 442 | 6 | 132 | 310 |
| New.ThetaLift | 147 | 268 | 0 | 532 | 172 | 428 | 104 |
| New.UpperBound | 29 | 94 | 0 | 0 | 112 | 0 | 0 |
| New.YoungDiagram | 175 | 176 | 0 | 238 | 48 | 90 | 148 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 2 | Lib.GaloisRep.LocalGlobal.HeckeBaseChange 2 | 4 | `Data.charUnramifiedAt_rankTwist_of_N_mem`（New.ThetaLift.UpperRow.RamifiedLiftVanishing）、`SiegelWeil.spaceChar_div_sqrt_ideleAbs_pow`（Lib.Weil.Unramified.HeckeTransfer）、`Data.IsMarked.charUnramifiedAt_rankTwist`（New.ThetaLift.UpperRow.HeckeTransfer）、`IsSplitLevel.detCharAt_inclGL`（New.NumberTheory.Levels.LevelN.EmbeddedMatrices） |
| Lib.Shimura | 86 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28 | 112 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.ThetaFunction.SpaceTheta.ResolutionProducts） |
| Lib.ClassField | 740 | Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.GaloisCohomology.ContinuousCocycles 53、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 238 | `_private.ThetaLift.UpperRow.LiftsAtLevelPrime.0.Data.norm_detCharAt_diagN_le_liftWeights`（New.ThetaLift.UpperRow.LiftsAtLevelPrime）、`AutChar.HasWeight.apply_det_eq_prod`（Lib.Weil.ExchangeCharacters.TameModulus）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.Parameters.FieldTower） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 194 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


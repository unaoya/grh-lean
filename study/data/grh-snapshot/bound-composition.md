# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6594 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 7637 |
| `exists_few_translates_finrank_map_ge` | 上界 | 37 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21594 |

上界の合併 7935、下界の合併 21594、上界だけ 813、下界だけ 14472、共通 7122。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1226 | 1297 | 0 | 2249 | 4 | 931 | 1318 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 0 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 727 | 737 | 0 | 1269 | 0 | 529 | 740 |
| Lib.Cohomology | 0 | 0 | 0 | 1072 | 0 | 1072 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 659 | 659 | 0 | 894 | 0 | 235 | 659 |
| Lib.GLn | 72 | 65 | 0 | 140 | 0 | 68 | 72 |
| Lib.GaloisRep | 0 | 2 | 0 | 793 | 0 | 791 | 2 |
| Lib.General | 1210 | 1301 | 9 | 2467 | 5 | 1158 | 1309 |
| Lib.LocalGL | 3 | 32 | 0 | 205 | 3 | 176 | 29 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1093 | 0 | 1093 | 0 |
| Lib.Shimura | 86 | 86 | 0 | 1326 | 0 | 1240 | 86 |
| Lib.SiegelWeil | 0 | 0 | 0 | 595 | 0 | 595 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1052 | 1082 | 0 | 1689 | 88 | 652 | 1037 |
| New.AutomorphicForm | 127 | 130 | 0 | 172 | 88 | 108 | 64 |
| New.DiscreteSeries | 0 | 0 | 0 | 321 | 0 | 321 | 0 |
| New.Exchange | 0 | 0 | 0 | 489 | 0 | 489 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1791 | 0 | 1791 | 0 |
| New.JetEstimates | 14 | 69 | 0 | 92 | 67 | 76 | 16 |
| New.LinearAlgebra | 0 | 22 | 28 | 50 | 37 | 37 | 13 |
| New.LowerBound | 1 | 1 | 0 | 1518 | 0 | 1517 | 1 |
| New.NumberTheory | 262 | 464 | 0 | 446 | 188 | 145 | 301 |
| New.ProductFormula | 5 | 23 | 0 | 51 | 5 | 33 | 18 |
| New.Setting | 237 | 234 | 0 | 264 | 2 | 18 | 246 |
| New.ThetaFunction | 106 | 277 | 0 | 447 | 6 | 131 | 316 |
| New.ThetaLift | 140 | 253 | 0 | 525 | 164 | 428 | 97 |
| New.UpperBound | 29 | 88 | 0 | 0 | 106 | 0 | 0 |
| New.YoungDiagram | 198 | 199 | 0 | 276 | 50 | 106 | 170 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 2 | Lib.GaloisRep.LocalGlobal.HeckeBaseChange 2 | 4 | `Data.charUnramifiedAt_rankTwist_of_N_mem`（New.ThetaLift.UpperRow.RamifiedLiftVanishing）、`SiegelWeil.spaceChar_div_sqrt_ideleAbs_pow`（Lib.Weil.Unramified.HeckeTransfer）、`Data.IsMarked.charUnramifiedAt_rankTwist`（New.ThetaLift.UpperRow.HeckeTransfer）、`IsSplitLevel.detCharAt_inclGL`（New.NumberTheory.Levels.LevelN.EmbeddedMatrices） |
| Lib.Shimura | 86 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28 | 112 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.ThetaFunction.SpaceTheta.ResolutionProducts） |
| Lib.ClassField | 740 | Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.GaloisCohomology.ContinuousCocycles 53、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 229 | `_private.ThetaLift.UpperRow.LiftsAtLevelPrime.0.Data.norm_detCharAt_diagN_le_liftWeights`（New.ThetaLift.UpperRow.LiftsAtLevelPrime）、`AutChar.HasWeight.apply_det_eq_prod`（Lib.Weil.TameAndSplittingCharacters.TameModulus）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.Parameters.FieldTower） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 198 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


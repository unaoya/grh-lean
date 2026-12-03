# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6597 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 7645 |
| `exists_few_translates_finrank_map_ge` | 上界 | 39 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21647 |

上界の合併 7948、下界の合併 21647、上界だけ 826、下界だけ 14525、共通 7122。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1226 | 1297 | 0 | 2249 | 4 | 931 | 1318 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 609 | 0 | 636 | 0 | 15 | 621 |
| Lib.ClassField | 727 | 737 | 0 | 1269 | 0 | 529 | 740 |
| Lib.Cohomology | 0 | 0 | 0 | 1072 | 0 | 1072 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 659 | 659 | 0 | 893 | 0 | 234 | 659 |
| Lib.GLn | 72 | 65 | 0 | 140 | 0 | 68 | 72 |
| Lib.GaloisRep | 0 | 2 | 0 | 793 | 0 | 791 | 2 |
| Lib.General | 1006 | 1097 | 9 | 2197 | 5 | 1092 | 1105 |
| Lib.LocalGL | 3 | 32 | 0 | 205 | 3 | 176 | 29 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1093 | 0 | 1093 | 0 |
| Lib.Shimura | 86 | 86 | 0 | 1326 | 0 | 1240 | 86 |
| Lib.SiegelWeil | 0 | 0 | 0 | 255 | 0 | 255 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1052 | 1082 | 0 | 1609 | 88 | 572 | 1037 |
| KeyTheorems.Exchange | 1 | 1 | 0 | 930 | 0 | 929 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1791 | 0 | 1791 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.AutomorphicForm | 127 | 130 | 0 | 172 | 88 | 108 | 64 |
| New.DiscreteSeries | 0 | 0 | 0 | 334 | 0 | 334 | 0 |
| New.JetEstimates | 14 | 67 | 0 | 92 | 65 | 76 | 16 |
| New.LinearAlgebra | 0 | 0 | 30 | 36 | 30 | 36 | 0 |
| New.LowerBound | 0 | 0 | 0 | 1547 | 0 | 1547 | 0 |
| New.NumberTheory | 262 | 469 | 0 | 445 | 193 | 144 | 301 |
| New.Setting | 237 | 229 | 0 | 264 | 1 | 21 | 243 |
| New.ThetaFunction | 107 | 281 | 0 | 451 | 6 | 131 | 320 |
| New.ThetaLift | 137 | 250 | 0 | 528 | 163 | 433 | 95 |
| New.UpperBound | 29 | 98 | 0 | 0 | 116 | 0 | 0 |
| New.YoungDiagram | 201 | 197 | 0 | 263 | 50 | 93 | 170 |
| NumberTheory.ProductFormula | 5 | 45 | 0 | 65 | 14 | 34 | 31 |
| Representations.FiniteGL | 206 | 206 | 0 | 261 | 0 | 55 | 206 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 2 | Lib.GaloisRep.LocalGlobal.HeckeBaseChange 2 | 4 | `Data.charUnramifiedAt_rankTwist_of_N_mem`（New.ThetaLift.UpperRow.RamifiedLiftVanishing）、`SiegelWeil.spaceChar_div_sqrt_ideleAbs_pow`（Lib.Weil.Unramified.HeckeTransfer）、`Data.IsMarked.charUnramifiedAt_rankTwist`（New.ThetaLift.UpperRow.HeckeTransfer）、`IsSplitLevel.detCharAt_inclGL`（New.NumberTheory.Levels.LevelN.EmbeddedMatrices） |
| Lib.Shimura | 86 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28 | 112 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.ThetaFunction.SpaceTheta.ResolutionProducts） |
| Lib.ClassField | 740 | Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.GaloisCohomology.ContinuousCocycles 53、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 229 | `_private.ThetaLift.UpperRow.LiftsAtLevelPrime.0.Data.norm_detCharAt_diagN_le_liftWeights`（New.ThetaLift.UpperRow.LiftsAtLevelPrime）、`AutChar.HasWeight.apply_det_eq_prod`（Lib.Weil.TameAndSplittingCharacters.TameModulus）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.SpaceTheta.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.UpperRow.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.Parameters.FieldTower） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 196 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.thetaRescaleQuotientSubOneDivPrime_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Bridge.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.ThetaProducts.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.CurveTheta.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.ThetaProducts.NormalForm） |


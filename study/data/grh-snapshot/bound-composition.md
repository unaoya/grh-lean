# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6540 |
| `Data.signedIndexAtLe_projectedPoincare` | 上界 | 8267 |
| `exists_few_translates_finrank_map_ge` | 上界 | 37 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 下界 | 21296 |

上界の合併 8535、下界の合併 21296、上界だけ 1464、下界だけ 14225、共通 7071。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `signedIndexAtLe_projectedPoincare` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_signedIndexAtLe` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1058 | 1151 | 0 | 2012 | 4 | 856 | 1156 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 0 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 734 | 758 | 0 | 1443 | 0 | 682 | 761 |
| Lib.Cohomology | 0 | 0 | 0 | 1075 | 0 | 1075 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 644 | 644 | 0 | 864 | 0 | 220 | 644 |
| Lib.GLn | 319 | 325 | 0 | 427 | 15 | 107 | 320 |
| Lib.GaloisRep | 71 | 71 | 0 | 816 | 0 | 745 | 71 |
| Lib.General | 707 | 833 | 9 | 1892 | 25 | 1075 | 817 |
| Lib.LocalGL | 204 | 206 | 0 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1035 | 0 | 1035 | 0 |
| Lib.Shimura | 108 | 108 | 0 | 1405 | 0 | 1297 | 108 |
| Lib.SiegelWeil | 0 | 0 | 0 | 595 | 0 | 595 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1181 | 1226 | 0 | 1804 | 91 | 626 | 1178 |
| New.AutomorphicForm | 90 | 169 | 0 | 119 | 154 | 85 | 34 |
| New.DiscreteSeries | 0 | 0 | 0 | 315 | 0 | 315 | 0 |
| New.ElementaryDivisors | 0 | 476 | 0 | 0 | 476 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 452 | 0 | 452 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1820 | 0 | 1820 | 0 |
| New.JetEstimates | 14 | 72 | 0 | 78 | 68 | 60 | 18 |
| New.Lattice | 27 | 86 | 0 | 74 | 47 | 35 | 39 |
| New.LinearAlgebra | 0 | 0 | 28 | 0 | 28 | 0 | 0 |
| New.LowerBound | 1 | 1 | 0 | 1403 | 0 | 1402 | 1 |
| New.NumberTheory | 258 | 448 | 0 | 368 | 240 | 128 | 240 |
| New.Setting | 230 | 240 | 0 | 251 | 4 | 8 | 243 |
| New.ThetaFunction | 114 | 331 | 0 | 517 | 6 | 152 | 365 |
| New.ThetaLift | 140 | 243 | 0 | 520 | 159 | 428 | 92 |
| New.UpperBound | 26 | 88 | 0 | 0 | 105 | 0 | 0 |
| New.YoungDiagram | 174 | 175 | 0 | 234 | 42 | 84 | 150 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 71 | Lib.GaloisRep.Hilbert90.TameActions 54、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 108 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 16、Lib.Shimura.HeckeTower.HeckeData 6 | 114 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic） |
| Lib.ClassField | 761 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 227 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.Vacuum.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.Chain.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldTower）、`Parameters.zetaExponent_spec`（New.Setting.FieldsAndPlaces） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 183 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Vacuum.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.FormalGroup.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.FormalGroup.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.FormalGroup.ThetaProducts） |


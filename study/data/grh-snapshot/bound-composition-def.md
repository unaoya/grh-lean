# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6106 |
| `Data.signedIndexAtLe_projectedPoincare` | 上界 | 6997 |
| `exists_few_translates_finrank_map_ge` | 上界 | 34 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 下界 | 21044 |

上界の合併 8095、下界の合併 21044、上界だけ 1392、下界だけ 14341、共通 6703。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `signedIndexAtLe_projectedPoincare` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_signedIndexAtLe` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 968 | 960 | 0 | 1984 | 1 | 924 | 1060 |
| Lib.Analytic | 3 | 3 | 0 | 9 | 0 | 6 | 3 |
| Lib.Base | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 580 | 0 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 624 | 202 | 0 | 1425 | 0 | 774 | 651 |
| Lib.Cohomology | 0 | 0 | 0 | 1061 | 0 | 1061 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 631 | 631 | 0 | 855 | 0 | 224 | 631 |
| Lib.GLn | 301 | 306 | 0 | 422 | 15 | 118 | 304 |
| Lib.GaloisRep | 70 | 70 | 0 | 813 | 0 | 743 | 70 |
| Lib.General | 684 | 788 | 6 | 1875 | 24 | 1079 | 796 |
| Lib.LocalGL | 200 | 202 | 0 | 413 | 0 | 211 | 202 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1030 | 0 | 1030 | 0 |
| Lib.Shimura | 108 | 108 | 0 | 1396 | 0 | 1288 | 108 |
| Lib.SiegelWeil | 0 | 0 | 0 | 590 | 0 | 590 | 0 |
| Lib.Speed | 2 | 2 | 0 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1059 | 905 | 0 | 1775 | 30 | 654 | 1121 |
| New.AutomorphicForm | 83 | 162 | 0 | 115 | 149 | 83 | 32 |
| New.DiscreteSeries | 0 | 0 | 0 | 310 | 0 | 310 | 0 |
| New.ElementaryDivisors | 0 | 476 | 0 | 0 | 476 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 443 | 0 | 443 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1802 | 0 | 1802 | 0 |
| New.JetEstimates | 14 | 71 | 0 | 78 | 67 | 60 | 18 |
| New.Lattice | 27 | 86 | 0 | 73 | 48 | 35 | 38 |
| New.LinearAlgebra | 0 | 0 | 28 | 0 | 28 | 0 | 0 |
| New.LowerBound | 1 | 1 | 0 | 1388 | 0 | 1387 | 1 |
| New.NumberTheory | 223 | 409 | 0 | 347 | 238 | 136 | 211 |
| New.Setting | 228 | 237 | 0 | 251 | 4 | 10 | 241 |
| New.ThetaFunction | 112 | 302 | 0 | 511 | 6 | 152 | 359 |
| New.ThetaLift | 136 | 235 | 0 | 508 | 159 | 422 | 86 |
| New.UpperBound | 26 | 88 | 0 | 0 | 105 | 0 | 0 |
| New.YoungDiagram | 171 | 172 | 0 | 234 | 42 | 87 | 147 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 70 | Lib.GaloisRep.Hilbert90.TameActions 53、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 108 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 16、Lib.Shimura.HeckeTower.HeckeData 6 | 114 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`finrank_thetaSpace_realLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`PeriodPair.exists_weierstrassP_eq_of_cubic`（Lib.CM.Sigma.Basic） |
| Lib.ClassField | 651 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 63、Lib.ClassField.Places.LocalFields 51、Lib.ClassField.Places.ValuationSubrings 48、Lib.ClassField.GaloisActions.GaloisDefs 45 | 209 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.Vacuum.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.Chain.HeckeTransfer）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldTower）、`Parameters.zetaExponent_spec`（New.Setting.FieldsAndPlaces） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 183 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Vacuum.StandardDataProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.FormalGroup.JetRing）、`CMLattice.expSubst_negLogThetaPart_sub_mem`（New.ThetaFunction.FormalGroup.Exponent）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.FormalGroup.ThetaProducts） |


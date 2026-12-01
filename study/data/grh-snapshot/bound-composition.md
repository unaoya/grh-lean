# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9723 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11251 |
| `Data.exists_le_finrank_iSup_map_goodPoincare` | 上界 | 10499 |
| `Data.integral_forms_long` | 下界 | 24969 |

上界の合併 15020、下界の合併 24969、上界だけ 2524、下界だけ 12473、共通 12496。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `exists_le_finrank_iSup_map_goodPoincare` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1231 | 1289 | 1821 | 2134 | 19 | 179 | 1955 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 73 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 750 | 761 | 690 | 1443 | 0 | 679 | 764 |
| Lib.Cohomology | 0 | 0 | 0 | 1075 | 0 | 1075 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 1218 | 1218 | 1114 | 1352 | 21 | 68 | 1284 |
| Lib.GLn | 324 | 329 | 190 | 433 | 9 | 103 | 330 |
| Lib.GaloisRep | 71 | 71 | 67 | 816 | 0 | 745 | 71 |
| Lib.General | 928 | 1037 | 956 | 2076 | 28 | 936 | 1140 |
| Lib.LocalGL | 206 | 206 | 206 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1035 | 0 | 1035 | 0 |
| Lib.Shimura | 108 | 108 | 102 | 1405 | 0 | 1289 | 116 |
| Lib.SiegelWeil | 0 | 0 | 180 | 710 | 4 | 534 | 176 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1601 | 1610 | 945 | 1922 | 239 | 472 | 1450 |
| New.Appendix | 305 | 305 | 305 | 317 | 0 | 12 | 305 |
| New.Congruences | 0 | 0 | 0 | 1839 | 0 | 1839 | 0 |
| New.Derivatives | 98 | 415 | 10 | 596 | 86 | 250 | 346 |
| New.Determinant | 5 | 9 | 37 | 1242 | 1 | 1200 | 42 |
| New.Foundation | 446 | 500 | 237 | 573 | 113 | 157 | 416 |
| New.OneLift | 0 | 0 | 0 | 869 | 0 | 869 | 0 |
| New.Reduction | 251 | 284 | 217 | 293 | 54 | 39 | 254 |
| New.Spanning | 843 | 843 | 3220 | 2779 | 442 | 1 | 2778 |
| New.UpperBound | 898 | 1650 | 123 | 282 | 1508 | 50 | 232 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 71 | Lib.GaloisRep.Hilbert90.TameActions 54、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 116 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 9 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 764 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 347 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Objects.AdmissibleTranslateCombinations）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 174 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuumCore）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegralityCore）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts） |


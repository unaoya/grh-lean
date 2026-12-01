# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 7692 |
| `Data.indexLe_normalizedPoincare` | 上界 | 9270 |
| `Data.exists_le_finrank_iSup_map_goodPoincare` | 上界 | 9856 |
| `Data.integral_forms_long` | 下界 | 24394 |

上界の合併 14492、下界の合併 24394、上界だけ 2548、下界だけ 12450、共通 11944。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `exists_le_finrank_iSup_map_goodPoincare` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1156 | 1219 | 1754 | 2102 | 21 | 207 | 1895 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 609 | 12 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 640 | 651 | 657 | 1425 | 0 | 704 | 721 |
| Lib.Cohomology | 0 | 0 | 0 | 1061 | 0 | 1061 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 696 | 696 | 1036 | 1263 | 27 | 68 | 1195 |
| Lib.GLn | 318 | 323 | 182 | 425 | 12 | 100 | 325 |
| Lib.GaloisRep | 70 | 70 | 66 | 813 | 0 | 743 | 70 |
| Lib.General | 785 | 896 | 938 | 2055 | 29 | 932 | 1123 |
| Lib.LocalGL | 202 | 202 | 202 | 413 | 0 | 211 | 202 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1030 | 0 | 1030 | 0 |
| Lib.Shimura | 108 | 108 | 32 | 1396 | 0 | 1281 | 115 |
| Lib.SiegelWeil | 0 | 0 | 173 | 698 | 5 | 530 | 168 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1523 | 1561 | 898 | 1887 | 238 | 475 | 1412 |
| New.Appendix | 13 | 13 | 300 | 312 | 0 | 12 | 300 |
| New.Congruences | 0 | 0 | 0 | 1823 | 0 | 1823 | 0 |
| New.Derivatives | 96 | 409 | 10 | 592 | 85 | 252 | 340 |
| New.Determinant | 3 | 5 | 29 | 1226 | 1 | 1194 | 32 |
| New.Foundation | 410 | 466 | 214 | 555 | 111 | 158 | 397 |
| New.OneLift | 0 | 0 | 0 | 859 | 0 | 859 | 0 |
| New.Reduction | 249 | 280 | 214 | 292 | 55 | 40 | 252 |
| New.Spanning | 133 | 133 | 3014 | 2545 | 470 | 1 | 2544 |
| New.UpperBound | 850 | 1623 | 119 | 276 | 1494 | 53 | 223 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 70 | Lib.GaloisRep.Hilbert90.TameActions 53、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 115 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 8 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 721 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 65、Lib.ClassField.Places.ValuationSubrings 54、Lib.ClassField.Places.LocalFields 51、Lib.ClassField.Places.DecompositionCompletion 46 | 332 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Objects.AdmissibleTranslateCombinations）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 174 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuumCore）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegralityCore）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts） |


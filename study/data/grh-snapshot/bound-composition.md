# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9714 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11222 |
| `Data.enough_forms` | 上界 | 13011 |
| `Data.integral_forms_long` | 下界 | 24941 |

上界の合併 14994、下界の合併 24941、上界だけ 2501、下界だけ 12448、共通 12493。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1227 | 1283 | 1894 | 2123 | 17 | 171 | 1952 |
| Lib.Analytic | 3 | 3 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 418 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 749 | 761 | 753 | 1437 | 0 | 673 | 764 |
| Lib.Cohomology | 0 | 0 | 0 | 1069 | 0 | 1069 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 1218 | 1218 | 1305 | 1352 | 21 | 68 | 1284 |
| Lib.GLn | 323 | 328 | 314 | 431 | 9 | 102 | 329 |
| Lib.GaloisRep | 72 | 72 | 72 | 822 | 0 | 750 | 72 |
| Lib.General | 926 | 1035 | 1051 | 2074 | 27 | 935 | 1139 |
| Lib.LocalGL | 205 | 205 | 205 | 416 | 0 | 211 | 205 |
| Lib.PadicComparison | 0 | 0 | 0 | 571 | 0 | 571 | 0 |
| Lib.PadicHodge | 1 | 1 | 1 | 1038 | 0 | 1037 | 1 |
| Lib.Shimura | 108 | 108 | 116 | 1405 | 0 | 1289 | 116 |
| Lib.SiegelWeil | 0 | 0 | 180 | 710 | 4 | 534 | 176 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1606 | 1614 | 1640 | 1926 | 239 | 472 | 1454 |
| New.Appendix | 305 | 305 | 305 | 317 | 0 | 12 | 305 |
| New.Congruences | 0 | 0 | 0 | 1839 | 0 | 1839 | 0 |
| New.Derivatives | 98 | 415 | 76 | 596 | 86 | 250 | 346 |
| New.Determinant | 5 | 9 | 37 | 1245 | 1 | 1203 | 42 |
| New.Foundation | 445 | 500 | 418 | 557 | 113 | 142 | 415 |
| New.OneLift | 0 | 0 | 0 | 866 | 0 | 866 | 0 |
| New.Reduction | 249 | 282 | 234 | 291 | 56 | 39 | 252 |
| New.Spanning | 843 | 843 | 3220 | 2780 | 441 | 1 | 2779 |
| New.UpperBound | 894 | 1627 | 763 | 280 | 1487 | 49 | 231 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 72 | Lib.GaloisRep.Hilbert90.TameActions 54、Lib.GaloisRep.Hilbert90.UnitaryGroups 17、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 1 | Lib.PadicHodge.PeriodRings.AxTheorem 1 | 3 | `valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Shimura | 116 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 9 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 764 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 346 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Objects.AdmissibleCombinations）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.GoodReduction 53、Lib.CM.FormalGroup.IntegralParameter 52 | 174 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegrality）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts） |


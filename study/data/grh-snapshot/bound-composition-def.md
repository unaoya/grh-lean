# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 7684 |
| `Data.indexLe_normalizedPoincare` | 上界 | 9243 |
| `Data.enough_forms` | 上界 | 10083 |
| `Data.integral_forms_long` | 下界 | 24366 |

上界の合併 14468、下界の合併 24366、上界だけ 2526、下界だけ 12424、共通 11942。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1152 | 1214 | 1763 | 2091 | 19 | 198 | 1893 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 609 | 19 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 639 | 651 | 655 | 1419 | 0 | 698 | 721 |
| Lib.Cohomology | 0 | 0 | 0 | 1055 | 0 | 1055 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 696 | 696 | 1044 | 1263 | 27 | 68 | 1195 |
| Lib.GLn | 317 | 322 | 201 | 423 | 12 | 99 | 324 |
| Lib.GaloisRep | 71 | 71 | 67 | 819 | 0 | 748 | 71 |
| Lib.General | 783 | 894 | 951 | 2053 | 28 | 931 | 1122 |
| Lib.LocalGL | 201 | 201 | 201 | 412 | 0 | 211 | 201 |
| Lib.PadicComparison | 0 | 0 | 0 | 557 | 0 | 557 | 0 |
| Lib.PadicHodge | 1 | 1 | 1 | 1033 | 0 | 1032 | 1 |
| Lib.Shimura | 108 | 108 | 32 | 1396 | 0 | 1281 | 115 |
| Lib.SiegelWeil | 0 | 0 | 173 | 698 | 5 | 530 | 168 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1528 | 1565 | 943 | 1891 | 238 | 475 | 1416 |
| New.Appendix | 13 | 13 | 300 | 312 | 0 | 12 | 300 |
| New.Congruences | 0 | 0 | 0 | 1823 | 0 | 1823 | 0 |
| New.Derivatives | 96 | 409 | 16 | 592 | 85 | 252 | 340 |
| New.Determinant | 3 | 5 | 29 | 1229 | 1 | 1197 | 32 |
| New.Foundation | 409 | 466 | 259 | 539 | 111 | 143 | 396 |
| New.OneLift | 0 | 0 | 0 | 856 | 0 | 856 | 0 |
| New.Reduction | 247 | 278 | 226 | 290 | 57 | 40 | 250 |
| New.Spanning | 133 | 133 | 3014 | 2546 | 469 | 1 | 2545 |
| New.UpperBound | 847 | 1601 | 183 | 274 | 1474 | 52 | 222 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 71 | Lib.GaloisRep.Hilbert90.TameActions 53、Lib.GaloisRep.Hilbert90.UnitaryGroups 17、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 1 | Lib.PadicHodge.PeriodRings.AxTheorem 1 | 3 | `valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Shimura | 115 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 8 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 721 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 65、Lib.ClassField.Places.ValuationSubrings 54、Lib.ClassField.Places.LocalFields 51、Lib.ClassField.Places.DecompositionCompletion 46 | 331 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Objects.AdmissibleCombinations）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.GoodReduction 53、Lib.CM.FormalGroup.IntegralParameter 52 | 174 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegrality）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts） |


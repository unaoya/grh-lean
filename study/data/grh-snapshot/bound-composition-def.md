# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 7176 |
| `Data.indexLe_normalizedPoincare` | 上界 | 8660 |
| `Data.enough_forms` | 上界 | 9715 |
| `Data.integral_forms_long` | 下界 | 23486 |

上界の合併 13877、下界の合併 23486、上界だけ 2355、下界だけ 11964、共通 11522。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1049 | 1107 | 1594 | 1879 | 16 | 168 | 1711 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 408 | 575 | 19 | 589 | 0 | 14 | 575 |
| Lib.ClassField | 550 | 562 | 569 | 1207 | 0 | 578 | 629 |
| Lib.Cohomology | 1 | 1 | 1 | 1034 | 0 | 1033 | 1 |
| Lib.Cyclotomic | 0 | 0 | 0 | 145 | 0 | 145 | 0 |
| Lib.DiscreteSeries | 685 | 685 | 1091 | 1321 | 16 | 68 | 1253 |
| Lib.GLn | 308 | 310 | 197 | 407 | 4 | 89 | 318 |
| Lib.GaloisRep | 49 | 49 | 46 | 777 | 0 | 728 | 49 |
| Lib.General | 689 | 786 | 900 | 2031 | 22 | 959 | 1072 |
| Lib.LocalGL | 201 | 201 | 202 | 413 | 0 | 211 | 202 |
| Lib.PadicComparison | 0 | 0 | 0 | 521 | 0 | 521 | 0 |
| Lib.PadicHodge | 3 | 3 | 3 | 1056 | 0 | 1053 | 3 |
| Lib.Shimura | 116 | 116 | 38 | 1429 | 0 | 1305 | 124 |
| Lib.SiegelWeil | 0 | 0 | 166 | 679 | 5 | 518 | 161 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1452 | 1494 | 915 | 1763 | 225 | 409 | 1354 |
| New.Appendix | 0 | 0 | 306 | 318 | 0 | 12 | 306 |
| New.Congruences | 0 | 0 | 0 | 1748 | 0 | 1748 | 0 |
| New.Derivatives | 215 | 505 | 107 | 690 | 84 | 247 | 443 |
| New.Determinant | 2 | 2 | 12 | 1107 | 0 | 1093 | 14 |
| New.OneLift | 1 | 1 | 0 | 796 | 0 | 795 | 1 |
| New.Reduction | 294 | 326 | 265 | 352 | 63 | 50 | 302 |
| New.Spanning | 122 | 121 | 2996 | 2632 | 417 | 53 | 2579 |
| New.UpperBound | 1025 | 1810 | 282 | 579 | 1503 | 163 | 416 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 49 | Lib.GaloisRep.Hilbert90.TameActions 32、Lib.GaloisRep.Hilbert90.UnitaryGroups 13、Lib.GaloisRep.BaseChange.Defs 4 | 5 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 3 | Lib.PadicHodge.PeriodRings.AxTheorem 3 | 6 | `isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Cohomology | 1 | Lib.Cohomology.Etale.Basic 1 | 70 | `AlgHeckeChar.prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow`（Lib.ClassField.HeckeCharacter.AlgebraicValues）、`Variety.roots_eq_map_numberedRoots`（Lib.Adelic.TraceFormula.ChangingSigns）、`artinMap_map_adeleNorm`（Lib.ClassField.Global.ArtinMap）、`Seesaw.injective_arrowTensor`（Lib.Weil.DualPair.TwoEdges）、`exists_mul_prod_eq_one`（Lib.ClassField.Global.AlbertBrauerHasseNoether）、`artinMap_surjective`（Lib.ClassField.Global.NormTheorems） |
| Lib.Shimura | 124 | Lib.Shimura.ComplexTheta.AppellHumbertData 62、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 9 | 180 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections） |
| Lib.ClassField | 629 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 64、Lib.ClassField.Places.ValuationSubrings 50、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.HeckeCharacter.Basic 40 | 343 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces） |
| Lib.CM | 575 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 65、Lib.CM.GoodReduction 50、Lib.CM.FormalGroup.IntegralParameter 49 | 163 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegrality）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution） |


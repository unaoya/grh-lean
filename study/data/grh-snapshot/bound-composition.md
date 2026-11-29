# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9838 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11213 |
| `Data.enough_forms` | 上界 | 12286 |
| `Data.integral_forms_long` | 下界 | 23764 |

上界の合併 14150、下界の合併 23764、上界だけ 2368、下界だけ 11982、共通 11782。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1168 | 1219 | 1707 | 1904 | 15 | 141 | 1763 |
| Lib.Analytic | 4 | 4 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 408 | 575 | 404 | 589 | 0 | 14 | 575 |
| Lib.ClassField | 650 | 659 | 649 | 1220 | 0 | 561 | 659 |
| Lib.Cohomology | 1 | 1 | 1 | 1048 | 0 | 1047 | 1 |
| Lib.Cyclotomic | 0 | 0 | 0 | 145 | 0 | 145 | 0 |
| Lib.DiscreteSeries | 1218 | 1218 | 1290 | 1342 | 16 | 68 | 1274 |
| Lib.GLn | 319 | 315 | 306 | 411 | 4 | 92 | 319 |
| Lib.GaloisRep | 50 | 50 | 50 | 778 | 0 | 728 | 50 |
| Lib.General | 869 | 952 | 988 | 2043 | 22 | 964 | 1079 |
| Lib.LocalGL | 205 | 205 | 206 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 534 | 0 | 534 | 0 |
| Lib.PadicHodge | 3 | 3 | 3 | 1060 | 0 | 1057 | 3 |
| Lib.Shimura | 119 | 119 | 128 | 1438 | 0 | 1310 | 128 |
| Lib.SiegelWeil | 99 | 99 | 171 | 686 | 4 | 519 | 167 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1600 | 1582 | 1570 | 1791 | 225 | 404 | 1387 |
| New.Appendix | 311 | 311 | 311 | 323 | 0 | 12 | 311 |
| New.Congruences | 0 | 0 | 0 | 1757 | 0 | 1757 | 0 |
| New.Derivatives | 231 | 524 | 208 | 702 | 86 | 246 | 456 |
| New.Determinant | 5 | 5 | 12 | 1117 | 0 | 1103 | 14 |
| New.OneLift | 1 | 1 | 1 | 806 | 0 | 805 | 1 |
| New.Reduction | 307 | 338 | 280 | 354 | 62 | 47 | 307 |
| New.Spanning | 1187 | 1187 | 3063 | 2695 | 417 | 49 | 2646 |
| New.UpperBound | 1080 | 1843 | 929 | 591 | 1517 | 164 | 427 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 50 | Lib.GaloisRep.Hilbert90.TameActions 33、Lib.GaloisRep.Hilbert90.UnitaryGroups 13、Lib.GaloisRep.BaseChange.Defs 4 | 5 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 3 | Lib.PadicHodge.PeriodRings.AxTheorem 3 | 6 | `isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Cohomology | 1 | Lib.Cohomology.Etale.Basic 1 | 77 | `exists_isProGalois_ker_of_isCyclic`（Lib.ClassField.Global.NormTheorems）、`IsSplitLevel.norm_detCharAt_diagN_anti`（New.UpperBound.Objects.Columns）、`artinMap_surjective`（Lib.ClassField.Global.NormTheorems）、`Variety.exists_coprime_sign_dvd_norm_sub`（Lib.Adelic.TraceFormula.ChangingSigns）、`Space.Splitting.exists_unitary_mul_eq_of_isotropic`（Lib.Adelic.Witt.IwasawaDecomposition）、`Seesaw.gram_stringFrame_eq_signMatrix`（New.UpperBound.Seesaw.AdmissibleCombinations） |
| Lib.Shimura | 128 | Lib.Shimura.ComplexTheta.AppellHumbertData 62、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 10 | 180 | `CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`existsUnique_mul_toRealVectors_add_mem`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 659 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 51、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.HeckeCharacter.Basic 41 | 353 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 575 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 65、Lib.CM.GoodReduction 50、Lib.CM.FormalGroup.IntegralParameter 49 | 163 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegrality） |


# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9970 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11347 |
| `Data.enough_forms` | 上界 | 12422 |
| `Data.integral_forms_long` | 下界 | 23953 |

上界の合併 14288、下界の合併 23953、上界だけ 2383、下界だけ 12048、共通 11905。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1186 | 1237 | 1725 | 1922 | 15 | 141 | 1781 |
| Lib.Analytic | 4 | 4 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 415 | 584 | 411 | 598 | 0 | 14 | 584 |
| Lib.ClassField | 650 | 659 | 649 | 1220 | 0 | 561 | 659 |
| Lib.Cohomology | 1 | 1 | 1 | 1048 | 0 | 1047 | 1 |
| Lib.Cyclotomic | 0 | 0 | 0 | 145 | 0 | 145 | 0 |
| Lib.DiscreteSeries | 1219 | 1219 | 1291 | 1343 | 16 | 68 | 1275 |
| Lib.GLn | 319 | 315 | 306 | 411 | 4 | 92 | 319 |
| Lib.GaloisRep | 50 | 50 | 50 | 782 | 0 | 732 | 50 |
| Lib.General | 940 | 1023 | 1059 | 2124 | 22 | 974 | 1150 |
| Lib.LocalGL | 205 | 205 | 206 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 534 | 0 | 534 | 0 |
| Lib.PadicHodge | 3 | 3 | 3 | 1060 | 0 | 1057 | 3 |
| Lib.Shimura | 119 | 119 | 128 | 1438 | 0 | 1310 | 128 |
| Lib.SiegelWeil | 99 | 99 | 171 | 691 | 4 | 524 | 167 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1625 | 1607 | 1595 | 1834 | 234 | 431 | 1403 |
| New.Appendix | 311 | 311 | 311 | 323 | 0 | 12 | 311 |
| New.Congruences | 0 | 0 | 0 | 1757 | 0 | 1757 | 0 |
| New.Derivatives | 233 | 526 | 210 | 704 | 86 | 246 | 458 |
| New.Determinant | 5 | 5 | 12 | 1130 | 0 | 1116 | 14 |
| New.OneLift | 1 | 1 | 1 | 813 | 0 | 812 | 1 |
| New.Reduction | 307 | 338 | 280 | 354 | 62 | 47 | 307 |
| New.Spanning | 1193 | 1193 | 3073 | 2701 | 421 | 49 | 2652 |
| New.UpperBound | 1082 | 1845 | 931 | 591 | 1519 | 164 | 427 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 50 | Lib.GaloisRep.Hilbert90.TameActions 33、Lib.GaloisRep.Hilbert90.UnitaryGroups 13、Lib.GaloisRep.BaseChange.Defs 4 | 5 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 3 | Lib.PadicHodge.PeriodRings.AxTheorem 3 | 6 | `isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Cohomology | 1 | Lib.Cohomology.Etale.Basic 1 | 77 | `finite_levelSpace_smoothFormRep`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）、`exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`Variety.isRoot_numberedRoots`（Lib.Adelic.TraceFormula.ChangingSigns）、`CMLattice.reducedOrder`（Lib.CM.FormalGroup.InseparableDegree）、`CMLattice.exists_scaled_formalParam`（Lib.CM.FormalGroup.FormalParameter）、`Filling.besselU_mul_apply_eq_add`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.Shimura | 128 | Lib.Shimura.ComplexTheta.AppellHumbertData 62、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 10 | 180 | `IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections） |
| Lib.ClassField | 659 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 51、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.Places.DecompositionCompletion 41 | 355 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces） |
| Lib.CM | 584 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 65、Lib.CM.GoodReduction 50、Lib.CM.FormalGroup.PrimeNotation 50 | 163 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.Derivatives.Vacuum.JetIntegrality） |


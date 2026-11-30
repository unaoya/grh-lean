# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 10233 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11658 |
| `Data.enough_forms` | 上界 | 12718 |
| `Data.integral_forms_long` | 下界 | 24381 |

上界の合併 14647、下界の合併 24381、上界だけ 2442、下界だけ 12176、共通 12205。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1249 | 1301 | 1797 | 2009 | 17 | 156 | 1853 |
| Lib.Analytic | 4 | 4 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 617 | 428 | 633 | 0 | 14 | 619 |
| Lib.ClassField | 671 | 680 | 670 | 1252 | 0 | 572 | 680 |
| Lib.Cohomology | 1 | 1 | 1 | 1049 | 0 | 1048 | 1 |
| Lib.Cyclotomic | 0 | 0 | 0 | 145 | 0 | 145 | 0 |
| Lib.DiscreteSeries | 1243 | 1243 | 1319 | 1369 | 18 | 68 | 1301 |
| Lib.GLn | 334 | 335 | 321 | 435 | 9 | 101 | 334 |
| Lib.GaloisRep | 70 | 70 | 70 | 806 | 0 | 736 | 70 |
| Lib.General | 983 | 1081 | 1127 | 2237 | 27 | 1017 | 1220 |
| Lib.LocalGL | 205 | 205 | 206 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 534 | 0 | 534 | 0 |
| Lib.PadicHodge | 1 | 1 | 1 | 1063 | 0 | 1062 | 1 |
| Lib.Shimura | 115 | 115 | 123 | 1423 | 0 | 1300 | 123 |
| Lib.SiegelWeil | 99 | 99 | 175 | 694 | 4 | 523 | 171 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1654 | 1627 | 1614 | 1875 | 239 | 449 | 1426 |
| New.Appendix | 311 | 311 | 311 | 323 | 0 | 12 | 311 |
| New.Congruences | 0 | 0 | 0 | 1769 | 0 | 1769 | 0 |
| New.Derivatives | 89 | 391 | 69 | 552 | 85 | 231 | 321 |
| New.Determinant | 5 | 9 | 12 | 1150 | 1 | 1133 | 17 |
| New.Foundation | 378 | 434 | 353 | 482 | 106 | 136 | 346 |
| New.OneLift | 0 | 0 | 0 | 814 | 0 | 814 | 0 |
| New.Reduction | 308 | 334 | 280 | 349 | 61 | 44 | 305 |
| New.Spanning | 1208 | 1208 | 3092 | 2720 | 421 | 49 | 2671 |
| New.UpperBound | 868 | 1589 | 740 | 268 | 1454 | 48 | 220 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 70 | Lib.GaloisRep.Hilbert90.TameActions 51、Lib.GaloisRep.Hilbert90.UnitaryGroups 15、Lib.GaloisRep.BaseChange.Defs 4 | 5 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 1 | Lib.PadicHodge.PeriodRings.AxTheorem 1 | 3 | `IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Cohomology | 1 | Lib.Cohomology.Etale.Basic 1 | 76 | `Grading.integral_besselGroup_unfold`（Lib.Weil.Periods.Unfolding）、`Fock.fockMatrixCoeff_lowerOp`（Lib.Weil.Fock.PolynomialVectors）、`CMLattice.reducedOrder_subst_translatedY`（Lib.CM.FormalGroup.InseparableDegree）、`Seesaw.gram_stringFrame_eq_signMatrix`（New.UpperBound.Seesaw.AdmissibleCombinations）、`exists_mul_prod_eq_one`（Lib.ClassField.Global.AlbertBrauerHasseNoether）、`Cohomology.exists_quadraticIdeleChar_eq_neg_one`（Lib.ClassField.Global.CMSplittingCharacters） |
| Lib.Shimura | 123 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 9 | 175 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`existsUnique_mul_toRealVectors_add_mem`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 680 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 57、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.HeckeCharacter.Basic 44 | 356 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Seesaw.AdmissibleCombinations）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 619 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.GoodReduction 53、Lib.CM.FormalGroup.IntegralParameter 52 | 169 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.exists_exponent_tsum`（New.Derivatives.FormalGroup.Exponent） |


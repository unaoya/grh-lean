# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9787 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11165 |
| `Data.enough_forms` | 上界 | 12162 |
| `Data.integral_forms_long` | 下界 | 23125 |

上界の合併 14015、下界の合併 23125、上界だけ 2256、下界だけ 11366、共通 11759。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1153 | 1206 | 1686 | 1882 | 15 | 136 | 1746 |
| Lib.Analytic | 4 | 4 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 414 | 581 | 410 | 595 | 0 | 14 | 581 |
| Lib.ClassField | 691 | 700 | 688 | 1173 | 0 | 473 | 700 |
| Lib.Cohomology | 3 | 6 | 5 | 1023 | 0 | 1017 | 6 |
| Lib.Cyclotomic | 0 | 0 | 0 | 143 | 0 | 143 | 0 |
| Lib.DiscreteSeries | 1241 | 1241 | 1313 | 1365 | 16 | 68 | 1297 |
| Lib.GLn | 328 | 324 | 315 | 420 | 4 | 92 | 328 |
| Lib.GaloisRep | 58 | 58 | 58 | 727 | 0 | 669 | 58 |
| Lib.General | 816 | 898 | 935 | 1933 | 22 | 909 | 1024 |
| Lib.LocalGL | 202 | 202 | 204 | 409 | 0 | 205 | 204 |
| Lib.PadicComparison | 1 | 1 | 1 | 544 | 0 | 543 | 1 |
| Lib.PadicHodge | 83 | 83 | 83 | 1003 | 0 | 920 | 83 |
| Lib.Shimura | 132 | 132 | 144 | 1424 | 0 | 1280 | 144 |
| Lib.SiegelWeil | 100 | 101 | 172 | 695 | 4 | 526 | 169 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1574 | 1560 | 1548 | 1773 | 208 | 391 | 1382 |
| New.Appendix | 304 | 304 | 304 | 315 | 0 | 11 | 304 |
| New.Congruences | 0 | 0 | 0 | 1674 | 0 | 1674 | 0 |
| New.Derivatives | 218 | 488 | 199 | 649 | 86 | 231 | 418 |
| New.Determinant | 4 | 4 | 11 | 1047 | 0 | 1035 | 12 |
| New.OneLift | 7 | 7 | 7 | 775 | 0 | 768 | 7 |
| New.Reduction | 303 | 335 | 276 | 351 | 61 | 46 | 305 |
| New.Spanning | 1174 | 1174 | 2968 | 2612 | 402 | 46 | 2566 |
| New.UpperBound | 974 | 1753 | 826 | 580 | 1438 | 165 | 415 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 58 | Lib.GaloisRep.Hilbert90.TameActions 33、Lib.GaloisRep.Hilbert90.UnitaryGroups 14、Lib.GaloisRep.Main.SelmerModules 5、Lib.GaloisRep.BaseChange.Defs 5 | 15 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`cmConj_conjGal_smul`（Lib.ClassField.Global.CMSplittingCharacters）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`continuous_conjGal`（Lib.ClassField.Global.CMSplittingCharacters）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 83 | Lib.PadicHodge.PeriodRings.Ainf 35、Lib.PadicHodge.PeriodRings.AxTheorem 25、Lib.PadicHodge.ArtinSchreierSequence 9、Lib.PadicHodge.Crystalline.Basic 7 | 34 | `Lift`（Lib.LocalGL.Shintani.CosetDescent）、`isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`Period.isLocalGalois_of_isOpenEmbedding`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.PadicComparison | 1 | Lib.PadicComparison.Descent.TestCategory 1 | 11 | `finrank_biSup_map_le`（New.Spanning.SecondMoment.FewTranslates）、`IsSpread.exists_few_le_finrank_iSup_range`（New.Spanning.SecondMoment.FewTranslates）、`Parameters.isCoprime_of_pow_add_conj_pow_eq`（New.Derivatives.Vacuum.ShortVectors）、`LevelPlaces.LevelForm.eq_zero_of_innerAt_self`（Lib.Adelic.AutomorphicForms.PAdicGauge）、`exists_eq_intCast_of_mem_quadInt_of_conj_eq`（New.Derivatives.Vacuum.ShortVectors）、`IsNearIsometry.finrank_range_pos`（New.Spanning.SecondMoment.FewTranslates） |
| Lib.Cohomology | 6 | Lib.Cohomology.Etale.Basic 6 | 67 | `totient_le_mul_card_isPrimitivePolynomial`（New.Spanning.MainTerm.BadTypes）、`exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`Variety.exists_aeval_hasSignType_mul_iff`（Lib.Adelic.TraceFormula.ChangingSigns）、`Variety.IsEllipticSimilitude`（Lib.Adelic.TraceFormula.ChangingSigns）、`coeff_subst_linearSeries`（New.Derivatives.FormalGroup.ThetaProducts）、`Exchange.localChar_det`（Lib.ClassField.HeckeCharacter.TameModulus） |
| Lib.Shimura | 144 | Lib.Shimura.ComplexTheta.AppellHumbertData 71、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 24、Lib.Shimura.HeckeTower.HeckeData 14 | 638 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`existsUnique_mul_toRealVectors_add_mem`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections） |
| Lib.ClassField | 700 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 69、Lib.ClassField.Places.ValuationSubrings 54、Lib.ClassField.Places.GaloisDefs 46、Lib.ClassField.Places.DecompositionCompletion 41 | 369 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`Parameters.exists_zeta_pow_eq`（New.Reduction.Data.FieldsAndPlaces）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`IsSplitLevel.detCharAt_inclGL`（New.UpperBound.Objects.Columns） |
| Lib.CM | 581 | Lib.CM.Sigma.Basic 90、Lib.CM.Sigma.ThetaSections 65、Lib.CM.FormalGroup.IntegralParameter 51、Lib.CM.GoodReduction 50 | 203 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`Parameters.exists_norm_gal_torsion_value_le`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution） |


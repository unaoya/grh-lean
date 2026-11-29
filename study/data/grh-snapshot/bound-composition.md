# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 9835 |
| `Data.indexLe_normalizedPoincare` | 上界 | 11244 |
| `Data.enough_forms` | 上界 | 12243 |
| `Data.integral_forms_long` | 下界 | 23323 |

上界の合併 14136、下界の合併 23323、上界だけ 2298、下界だけ 11485、共通 11838。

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
| New.Appendix | 307 | 307 | 307 | 320 | 0 | 13 | 307 |
| New.Congruences | 0 | 0 | 0 | 1722 | 0 | 1722 | 0 |
| New.Derivatives | 227 | 511 | 204 | 685 | 86 | 242 | 443 |
| New.Determinant | 4 | 4 | 11 | 1091 | 0 | 1079 | 12 |
| New.OneLift | 7 | 7 | 7 | 787 | 0 | 780 | 7 |
| New.Reduction | 304 | 336 | 277 | 352 | 61 | 46 | 306 |
| New.Spanning | 1195 | 1195 | 3028 | 2664 | 413 | 49 | 2615 |
| New.UpperBound | 988 | 1784 | 838 | 580 | 1469 | 164 | 416 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 58 | Lib.GaloisRep.Hilbert90.TameActions 33、Lib.GaloisRep.Hilbert90.UnitaryGroups 14、Lib.GaloisRep.Main.SelmerModules 5、Lib.GaloisRep.BaseChange.Defs 5 | 15 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`cmConj_conjGal_smul`（Lib.ClassField.Global.CMSplittingCharacters）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`continuous_conjGal`（Lib.ClassField.Global.CMSplittingCharacters）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`smoothPairing`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms） |
| Lib.PadicHodge | 83 | Lib.PadicHodge.PeriodRings.Ainf 35、Lib.PadicHodge.PeriodRings.AxTheorem 25、Lib.PadicHodge.ArtinSchreierSequence 9、Lib.PadicHodge.Kisin.KummerChartExistence 7 | 34 | `Lift`（Lib.LocalGL.Shintani.CosetDescent）、`isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`GaloisRep.InducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap） |
| Lib.PadicComparison | 1 | Lib.PadicComparison.Descent.TestCategory 1 | 11 | `finrank_biSup_map_le`（New.Spanning.SecondMoment.FewTranslates）、`Data.finrank_ker_ramifyingOp_le`（New.UpperBound.Size.ShortColumns）、`Parameters.omega_finHeisenbergOp_intVacuum`（New.Derivatives.Vacuum.JetIntegrality）、`Seesaw.exists_zeroTermFin_ne_zero`（New.UpperBound.Seesaw.EdgePairEvaluation）、`IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt`（New.UpperBound.Objects.Columns）、`IsSpread.exists_few_le_finrank_iSup_range`（New.Spanning.SecondMoment.FewTranslates） |
| Lib.Cohomology | 6 | Lib.Cohomology.Etale.Basic 6 | 67 | `totient_le_mul_card_isPrimitivePolynomial`（New.Spanning.MainTerm.BadTypes）、`exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`Parameters.norm_intVacuum_le_one`（New.Derivatives.Vacuum.IntegralVacuum）、`Variety.exists_eigenbasis_diag_form`（Lib.Adelic.TraceFormula.ChangingSigns）、`CMLattice.reducedOrder_subst_translatedY`（Lib.CM.FormalGroup.InseparableDegree）、`Variety.numberedRoots`（Lib.Shimura.HeckeTower.HeckeData） |
| Lib.Shimura | 144 | Lib.Shimura.ComplexTheta.AppellHumbertData 71、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 24、Lib.Shimura.HeckeTower.HeckeData 14 | 639 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`existsUnique_mul_toRealVectors_add_mem`（Lib.General.NumberTheory.LatticeCovolumes）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections） |
| Lib.ClassField | 700 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 69、Lib.ClassField.Places.ValuationSubrings 54、Lib.ClassField.Places.GaloisDefs 46、Lib.ClassField.HeckeCharacter.Basic 41 | 369 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 581 | Lib.CM.Sigma.Basic 90、Lib.CM.Sigma.ThetaSections 65、Lib.CM.FormalGroup.IntegralParameter 51、Lib.CM.GoodReduction 50 | 204 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`Parameters.exists_norm_gal_torsion_value_le`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution） |


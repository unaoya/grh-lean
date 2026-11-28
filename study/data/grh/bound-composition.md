# 上界と下界の依存閉包の比べ（grh、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 11079 |
| `Data.indexLe_normalizedPoincare` | 上界 | 10965 |
| `Data.enough_forms` | 上界 | 13521 |
| `Data.integral_forms_long` | 下界 | 23161 |

上界の合併 13819、下界の合併 23161、上界だけ 2235、下界だけ 11577、共通 11584。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1181 | 1204 | 1718 | 1882 | 15 | 138 | 1744 |
| Lib.Analytic | 4 | 4 | 6 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 581 | 581 | 581 | 595 | 0 | 14 | 581 |
| Lib.ClassField | 667 | 667 | 666 | 1198 | 0 | 531 | 667 |
| Lib.Cohomology | 6 | 6 | 6 | 1048 | 0 | 1042 | 6 |
| Lib.Cyclotomic | 0 | 0 | 0 | 143 | 0 | 143 | 0 |
| Lib.DiscreteSeries | 1246 | 1246 | 1318 | 1370 | 16 | 68 | 1302 |
| Lib.GLn | 332 | 324 | 323 | 420 | 4 | 92 | 328 |
| Lib.GaloisRep | 52 | 53 | 52 | 746 | 0 | 693 | 53 |
| Lib.General | 896 | 885 | 1020 | 1934 | 22 | 922 | 1012 |
| Lib.LocalGL | 209 | 209 | 211 | 422 | 0 | 211 | 211 |
| Lib.PadicComparison | 1 | 1 | 1 | 556 | 0 | 555 | 1 |
| Lib.PadicHodge | 5 | 5 | 5 | 1034 | 0 | 1029 | 5 |
| Lib.Shimura | 132 | 132 | 144 | 1459 | 0 | 1315 | 144 |
| Lib.SiegelWeil | 101 | 101 | 173 | 695 | 4 | 526 | 169 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1609 | 1580 | 1580 | 1782 | 225 | 397 | 1385 |
| New.Appendix | 285 | 285 | 285 | 296 | 0 | 11 | 285 |
| New.Congruences | 0 | 0 | 0 | 1644 | 0 | 1644 | 0 |
| New.Derivatives | 497 | 481 | 481 | 642 | 85 | 230 | 412 |
| New.Determinant | 4 | 4 | 5 | 1027 | 0 | 1020 | 7 |
| New.OneLift | 1 | 1 | 1 | 751 | 0 | 750 | 1 |
| New.Reduction | 330 | 339 | 303 | 354 | 61 | 45 | 309 |
| New.Spanning | 1133 | 1133 | 2935 | 2572 | 398 | 35 | 2537 |
| New.UpperBound | 1804 | 1721 | 1704 | 578 | 1405 | 162 | 416 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 53 | Lib.GaloisRep.Hilbert90.TameActions 33、Lib.GaloisRep.Hilbert90.UnitaryGroups 14、Lib.GaloisRep.BaseChange.Defs 5、Lib.GaloisRep.Main.Defs 1 | 8 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`smoothPairing`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`pairing_mem_smoothInvariants`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms） |
| Lib.PadicHodge | 5 | Lib.PadicHodge.PeriodRings.AxTheorem 5 | 31 | `exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`denseRange_emb_padicAlgCl`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion）、`IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap） |
| Lib.PadicComparison | 1 | Lib.PadicComparison.Descent.TestCategory 1 | 11 | `Seesaw.exists_zeroTermFin_ne_zero`（New.UpperBound.Seesaw.EdgePairEvaluation）、`IsSpread.exists_few_le_finrank_iSup_range`（New.Spanning.SecondMoment.FewTranslates）、`Data.finrank_ker_ramifyingOp_le`（New.UpperBound.Size.ShortColumns）、`exists_eq_intCast_of_mem_quadInt_of_conj_eq`（New.Derivatives.Vacuum.ShortVectors）、`IsNearIsometry.finrank_range_pos`（New.Spanning.SecondMoment.FewTranslates）、`Parameters.omega_finHeisenbergOp_intVacuum`（New.Derivatives.Vacuum.JetIntegrality） |
| Lib.Cohomology | 6 | Lib.Cohomology.Etale.Basic 6 | 67 | `exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`totient_le_mul_card_isPrimitivePolynomial`（New.Spanning.MainTerm.BadTypes）、`CMLattice.exists_scaled_formalParam`（Lib.CM.FormalGroup.FormalParameter）、`exists_injective_mulChar`（Lib.General.Geometry.GaloisCovers）、`Variety.isRoot_numberedRoots`（Lib.Adelic.TraceFormula.ChangingSigns）、`Floors.IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry`（New.Spanning.Frames.RealBandLimits） |
| Lib.Shimura | 144 | Lib.Shimura.ComplexTheta.AppellHumbertData 71、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 24、Lib.Shimura.HeckeTower.HeckeData 14 | 640 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.Derivatives.Vacuum.TightFrames）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 667 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 69、Lib.ClassField.Places.ValuationSubrings 53、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.HeckeCharacter.Basic 41 | 347 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`Parameters.exists_zeta_pow_eq`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 581 | Lib.CM.Sigma.Basic 90、Lib.CM.Sigma.ThetaSections 65、Lib.CM.FormalGroup.IntegralParameter 51、Lib.CM.GoodReduction 50 | 203 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`Parameters.exists_norm_gal_torsion_value_le`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution） |


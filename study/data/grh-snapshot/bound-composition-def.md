# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 7218 |
| `Data.indexLe_normalizedPoincare` | 上界 | 8701 |
| `Data.enough_forms` | 上界 | 9673 |
| `Data.integral_forms_long` | 下界 | 22963 |

上界の合併 13805、下界の合併 22963、上界だけ 2342、下界だけ 11500、共通 11463。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1034 | 1087 | 1580 | 1856 | 16 | 163 | 1693 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 414 | 581 | 21 | 595 | 0 | 14 | 581 |
| Lib.ClassField | 557 | 568 | 572 | 1145 | 0 | 513 | 632 |
| Lib.Cohomology | 3 | 6 | 5 | 1001 | 0 | 995 | 6 |
| Lib.Cyclotomic | 0 | 0 | 0 | 139 | 0 | 139 | 0 |
| Lib.DiscreteSeries | 712 | 712 | 1110 | 1344 | 16 | 68 | 1276 |
| Lib.GLn | 317 | 319 | 205 | 416 | 4 | 89 | 327 |
| Lib.GaloisRep | 54 | 54 | 50 | 711 | 0 | 657 | 54 |
| Lib.General | 633 | 729 | 850 | 1903 | 22 | 890 | 1013 |
| Lib.LocalGL | 197 | 197 | 199 | 402 | 0 | 203 | 199 |
| Lib.PadicComparison | 1 | 1 | 1 | 525 | 0 | 524 | 1 |
| Lib.PadicHodge | 61 | 61 | 61 | 992 | 0 | 931 | 61 |
| Lib.Shimura | 129 | 129 | 54 | 1410 | 0 | 1270 | 140 |
| Lib.SiegelWeil | 0 | 1 | 167 | 688 | 5 | 525 | 163 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1431 | 1476 | 917 | 1738 | 215 | 396 | 1342 |
| New.Appendix | 1 | 1 | 306 | 318 | 0 | 12 | 306 |
| New.Congruences | 0 | 0 | 0 | 1722 | 0 | 1722 | 0 |
| New.Derivatives | 215 | 505 | 107 | 690 | 84 | 247 | 443 |
| New.Determinant | 2 | 2 | 11 | 1098 | 0 | 1086 | 12 |
| New.OneLift | 7 | 7 | 6 | 793 | 0 | 786 | 7 |
| New.Reduction | 294 | 326 | 265 | 352 | 63 | 50 | 302 |
| New.Spanning | 133 | 132 | 2904 | 2540 | 417 | 53 | 2487 |
| New.UpperBound | 1017 | 1801 | 276 | 572 | 1500 | 163 | 409 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 54 | Lib.GaloisRep.Hilbert90.TameActions 32、Lib.GaloisRep.Hilbert90.UnitaryGroups 14、Lib.GaloisRep.BaseChange.Defs 5、Lib.GaloisRep.Main.SelmerModules 2 | 11 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`smoothPairing`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`QZChar`（Lib.ClassField.GaloisCohomology.ContinuousCocycles） |
| Lib.PadicHodge | 61 | Lib.PadicHodge.PeriodRings.Ainf 26、Lib.PadicHodge.PeriodRings.AxTheorem 17、Lib.PadicHodge.Crystalline.Basic 7、Lib.PadicHodge.ArtinSchreierSequence 6 | 31 | `Lift`（Lib.LocalGL.Shintani.CosetDescent）、`isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`Period.isLocalGalois_of_isOpenEmbedding`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.PadicComparison | 1 | Lib.PadicComparison.Descent.TestCategory 1 | 10 | `realIntegerCoord_spec`（New.Derivatives.Vacuum.ShortVectors）、`Seesaw.exists_zeroTermFin_ne_zero`（New.UpperBound.Seesaw.EdgePairEvaluation）、`Data.finrank_ker_ramifyingOp_le`（New.UpperBound.Size.ShortColumns）、`IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt`（New.UpperBound.Objects.Columns）、`Parameters.omega_finHeisenbergOp_intVacuum`（New.Derivatives.Vacuum.JetIntegrality）、`Seesaw.exists_sub_orthogonal_of_zeroTermFin_ne_zero`（New.UpperBound.Seesaw.EdgePairEvaluation） |
| Lib.Cohomology | 6 | Lib.Cohomology.Etale.Basic 6 | 61 | `exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`totient_le_mul_card_isPrimitivePolynomial`（New.Spanning.MainTerm.BadTypes）、`Filling.classUnipotentToInf_injective`（New.Spanning.Unfolding.CutoffIntegral）、`Variety.exists_eigenbasis_diag_form`（Lib.Adelic.TraceFormula.ChangingSigns）、`CMLattice.exists_scaled_formalParam`（Lib.CM.FormalGroup.FormalParameter）、`Space.theta_omega_ratEmbed`（Lib.Weil.MixedModel.ThetaInvariance） |
| Lib.Shimura | 140 | Lib.Shimura.ComplexTheta.AppellHumbertData 71、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 24、Lib.Shimura.HeckeTower.HeckeData 13 | 613 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral） |
| Lib.ClassField | 632 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 66、Lib.ClassField.Places.ValuationSubrings 52、Lib.ClassField.Places.GaloisDefs 46、Lib.ClassField.Places.DecompositionCompletion 40 | 349 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.zetaExponent_spec`（New.Reduction.Data.FieldsAndPlaces）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 581 | Lib.CM.Sigma.Basic 90、Lib.CM.Sigma.ThetaSections 65、Lib.CM.FormalGroup.IntegralParameter 51、Lib.CM.GoodReduction 50 | 210 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution）、`Parameters.exists_norm_gal_torsion_value_le`（New.Derivatives.Vacuum.IntegralVacuum） |


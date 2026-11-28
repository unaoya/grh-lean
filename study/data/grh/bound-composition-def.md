# 上界と下界の依存閉包の比べ（grh、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 8643 |
| `Data.indexLe_normalizedPoincare` | 上界 | 8499 |
| `Data.enough_forms` | 上界 | 9512 |
| `Data.integral_forms_long` | 下界 | 22901 |

上界の合併 13571、下界の合併 22901、上界だけ 2226、下界だけ 11556、共通 11345。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1089 | 1094 | 1580 | 1862 | 15 | 165 | 1697 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 581 | 581 | 16 | 595 | 0 | 14 | 581 |
| Lib.ClassField | 570 | 570 | 576 | 1184 | 0 | 547 | 637 |
| Lib.Cohomology | 6 | 6 | 5 | 1035 | 0 | 1029 | 6 |
| Lib.Cyclotomic | 0 | 0 | 0 | 139 | 0 | 139 | 0 |
| Lib.DiscreteSeries | 713 | 713 | 1115 | 1349 | 16 | 68 | 1281 |
| Lib.GLn | 328 | 319 | 205 | 416 | 4 | 89 | 327 |
| Lib.GaloisRep | 51 | 52 | 47 | 743 | 0 | 691 | 52 |
| Lib.General | 730 | 719 | 841 | 1922 | 22 | 916 | 1006 |
| Lib.LocalGL | 204 | 204 | 206 | 418 | 0 | 212 | 206 |
| Lib.PadicComparison | 1 | 1 | 1 | 542 | 0 | 541 | 1 |
| Lib.PadicHodge | 5 | 5 | 5 | 1025 | 0 | 1020 | 5 |
| Lib.Shimura | 129 | 129 | 50 | 1450 | 0 | 1310 | 140 |
| Lib.SiegelWeil | 1 | 1 | 167 | 688 | 5 | 525 | 163 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1521 | 1492 | 917 | 1754 | 225 | 402 | 1352 |
| New.Appendix | 0 | 0 | 281 | 292 | 0 | 11 | 281 |
| New.Congruences | 0 | 0 | 0 | 1640 | 0 | 1640 | 0 |
| New.Derivatives | 488 | 468 | 102 | 635 | 84 | 231 | 404 |
| New.Determinant | 2 | 2 | 5 | 1018 | 0 | 1011 | 7 |
| New.OneLift | 1 | 1 | 0 | 742 | 0 | 741 | 1 |
| New.Reduction | 323 | 327 | 268 | 352 | 62 | 48 | 304 |
| New.Spanning | 118 | 117 | 2879 | 2521 | 398 | 40 | 2481 |
| New.UpperBound | 1776 | 1692 | 240 | 566 | 1395 | 162 | 404 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 52 | Lib.GaloisRep.Hilbert90.TameActions 32、Lib.GaloisRep.Hilbert90.UnitaryGroups 14、Lib.GaloisRep.BaseChange.Defs 5、Lib.GaloisRep.Main.Defs 1 | 7 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`smoothPairing`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials） |
| Lib.PadicHodge | 5 | Lib.PadicHodge.PeriodRings.AxTheorem 5 | 30 | `isLocalGalois_padic`（Lib.ClassField.Places.DecompositionCompletion）、`nonempty_isCompletionEmb_of_isPadicAt`（Lib.ClassField.Places.DecompositionCompletion）、`exists_inducesPlace`（Lib.ClassField.Places.DecompositionCompletion）、`denseRange_emb_padicAlgCl`（Lib.ClassField.Places.DecompositionCompletion）、`Period.isLocalGalois_of_isOpenEmbedding`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.PadicComparison | 1 | Lib.PadicComparison.Descent.TestCategory 1 | 10 | `exists_eq_intCast_of_mem_quadInt_of_conj_eq`（New.Derivatives.Vacuum.ShortVectors）、`IsSpread.exists_few_le_finrank_iSup_range`（New.Spanning.SecondMoment.FewTranslates）、`Seesaw.exists_zeroTermFin_ne_zero`（New.UpperBound.Seesaw.EdgePairEvaluation）、`finrank_biSup_map_le`（New.Spanning.SecondMoment.FewTranslates）、`Parameters.omega_finHeisenbergOp_intVacuum`（New.Derivatives.Vacuum.JetIntegrality）、`IsNearIsometry.finrank_range_pos`（New.Spanning.SecondMoment.FewTranslates） |
| Lib.Cohomology | 6 | Lib.Cohomology.Etale.Basic 6 | 61 | `totient_le_mul_card_isPrimitivePolynomial`（New.Spanning.MainTerm.BadTypes）、`exists_norm_le_norm_sum_mul_eval`（New.Derivatives.Divisibility.Count）、`Fock.fockMatrixCoeff_lowerOp`（Lib.Weil.Fock.PolynomialVectors）、`Filling.besselU_mul_apply_eq_add`（New.Spanning.Unfolding.CutoffIntegral）、`Variety.exists_aeval_hasSignType_mul_iff`（Lib.Adelic.TraceFormula.ChangingSigns）、`AlgHeckeChar.prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow`（Lib.ClassField.HeckeCharacter.AlgebraicValues） |
| Lib.Shimura | 140 | Lib.Shimura.ComplexTheta.AppellHumbertData 71、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 24、Lib.Shimura.HeckeTower.HeckeData 13 | 617 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.Basic）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`Parameters.normalizedShift_prod_comp_of_mem_lattice`（New.Derivatives.Vacuum.TightFrames）、`CMLattice.twistedTranslate_comp_mem`（Lib.CM.Sigma.ThetaSections） |
| Lib.ClassField | 637 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 66、Lib.ClassField.Places.ValuationSubrings 52、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.HeckeCharacter.Basic 40 | 337 | `Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`Parameters.exists_zeta_pow_eq`（New.Reduction.Data.FieldsAndPlaces）、`Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 581 | Lib.CM.Sigma.Basic 90、Lib.CM.Sigma.ThetaSections 65、Lib.CM.FormalGroup.IntegralParameter 51、Lib.CM.GoodReduction 50 | 203 | `CMLattice.exists_rescale_theta_eq_pow_mul_aeval`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`（New.Derivatives.Vacuum.StandardDataProducts）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`Parameters.exists_norm_gal_torsion_value_le`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.pderiv_mem_multiSeriesRing`（New.Derivatives.FormalGroup.Resolution） |


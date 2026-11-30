# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_integralRamified_eq_top` | 上界 | 7490 |
| `Data.indexLe_normalizedPoincare` | 上界 | 9027 |
| `Data.enough_forms` | 上界 | 10012 |
| `Data.integral_forms_long` | 下界 | 24068 |

上界の合併 14343、下界の合併 24068、上界だけ 2431、下界だけ 12156、共通 11912。

## 2. フォルダごと

| フォルダ | `span_short_integralRamified_eq_top` | `indexLe_normalizedPoincare` | `enough_forms` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1122 | 1184 | 1669 | 1981 | 18 | 182 | 1799 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 616 | 19 | 632 | 0 | 14 | 618 |
| Lib.ClassField | 555 | 567 | 589 | 1236 | 0 | 598 | 638 |
| Lib.Cohomology | 1 | 1 | 1 | 1035 | 0 | 1034 | 1 |
| Lib.Cyclotomic | 0 | 0 | 0 | 145 | 0 | 145 | 0 |
| Lib.DiscreteSeries | 686 | 686 | 1117 | 1347 | 18 | 69 | 1278 |
| Lib.GLn | 322 | 329 | 189 | 427 | 12 | 98 | 329 |
| Lib.GaloisRep | 69 | 69 | 65 | 803 | 0 | 734 | 69 |
| Lib.General | 796 | 908 | 1019 | 2217 | 27 | 1009 | 1208 |
| Lib.LocalGL | 201 | 201 | 202 | 413 | 0 | 211 | 202 |
| Lib.PadicComparison | 0 | 0 | 0 | 521 | 0 | 521 | 0 |
| Lib.PadicHodge | 1 | 1 | 1 | 1058 | 0 | 1057 | 1 |
| Lib.Shimura | 112 | 112 | 36 | 1414 | 0 | 1295 | 119 |
| Lib.SiegelWeil | 0 | 0 | 169 | 684 | 5 | 520 | 164 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1500 | 1534 | 933 | 1841 | 238 | 452 | 1389 |
| New.Appendix | 0 | 0 | 306 | 318 | 0 | 12 | 306 |
| New.Congruences | 0 | 0 | 0 | 1759 | 0 | 1759 | 0 |
| New.Derivatives | 87 | 389 | 10 | 550 | 84 | 231 | 319 |
| New.Determinant | 2 | 4 | 12 | 1140 | 1 | 1125 | 15 |
| New.Foundation | 357 | 411 | 206 | 466 | 104 | 133 | 333 |
| New.OneLift | 0 | 0 | 0 | 804 | 0 | 804 | 0 |
| New.Reduction | 295 | 324 | 265 | 347 | 62 | 45 | 302 |
| New.Spanning | 124 | 123 | 3023 | 2655 | 421 | 53 | 2602 |
| New.UpperBound | 820 | 1562 | 175 | 262 | 1441 | 51 | 211 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 69 | Lib.GaloisRep.Hilbert90.TameActions 50、Lib.GaloisRep.Hilbert90.UnitaryGroups 15、Lib.GaloisRep.BaseChange.Defs 4 | 5 | `exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_orthonormal_frame_Ô`（Lib.Adelic.Witt.WittTheorem）、`twistedNorm_diagGL`（Lib.General.LinearAlgebra.MatrixPolynomials）、`twistedNorm_map_eq_prod`（Lib.General.LinearAlgebra.MatrixPolynomials）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.PadicHodge | 1 | Lib.PadicHodge.PeriodRings.AxTheorem 1 | 3 | `IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq`（Lib.ClassField.Local.ArtinMap）、`valuation_comap_intQpBar_lt_one`（Lib.ClassField.Places.DecompositionCompletion）、`isPlaceOver_placeOfEmb`（Lib.ClassField.Places.DecompositionCompletion） |
| Lib.Cohomology | 1 | Lib.Cohomology.Etale.Basic 1 | 69 | `exists_isProGalois_ker_of_isCyclic`（Lib.ClassField.Global.NormTheorems）、`Filling.amplitudeSum_eq_zero_of_not_agrees`（New.Spanning.Unfolding.AmplitudeSums）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`AlgHeckeChar.prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow`（Lib.ClassField.HeckeCharacter.AlgebraicValues）、`Space.row_mul_eq_smul_of_commute`（Lib.Adelic.TraceFormula.OrbitalUnfolding）、`frameVolume_pos`（New.Spanning.RemainingTerms.OneRealPlace） |
| Lib.Shimura | 119 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 8 | 175 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.Construction.ThetaDictionary）、`exists_fundamental_domain_classLattice`（Lib.General.NumberTheory.LatticeCovolumes）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.Spanning.Unfolding.CutoffIntegral）、`Filling.exists_rowCoords_fst_eq`（New.Spanning.Unfolding.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.General.NumberTheory.LatticeCovolumes） |
| Lib.ClassField | 638 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 64、Lib.ClassField.Places.ValuationSubrings 56、Lib.ClassField.Places.GaloisDefs 45、Lib.ClassField.Places.DecompositionCompletion 40 | 344 | `Data.norm_detCharAt_diagN_le`（New.UpperBound.Divisibility.ValuationAtLevel）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.UpperBound.Divisibility.ValuationAtNonSplitPrimes）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.UpperBound.Seesaw.AdmissibleCombinations）、`SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det`（Lib.Weil.Unramified.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Reduction.Data.FieldsAndPlaces）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 618 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.GoodReduction 53、Lib.CM.FormalGroup.IntegralParameter 52 | 169 | `CMLattice.rescaledThetaPolynomial_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.Derivatives.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.Derivatives.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.Derivatives.Vacuum.IntegralVacuum）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.Derivatives.FormalGroup.ThetaProducts）、`CMLattice.exists_exponent_tsum`（New.Derivatives.FormalGroup.Exponent） |


# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 7635 |
| `Data.signedIndexAtLe_projectedPoincare` | 上界 | 9221 |
| `Data.exists_le_finrank_iSup_map_goodPoincare` | 上界 | 9873 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 下界 | 24401 |

上界の合併 14463、下界の合併 24401、上界だけ 2525、下界だけ 12463、共通 11938。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `signedIndexAtLe_projectedPoincare` | `exists_le_finrank_iSup_map_goodPoincare` | `integral_forms_long_of_signedIndexAtLe` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1152 | 1217 | 1755 | 2103 | 21 | 206 | 1897 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 609 | 12 | 635 | 0 | 14 | 621 |
| Lib.ClassField | 640 | 652 | 657 | 1425 | 0 | 704 | 721 |
| Lib.Cohomology | 0 | 0 | 0 | 1061 | 0 | 1061 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 696 | 696 | 1036 | 1263 | 27 | 68 | 1195 |
| Lib.GLn | 318 | 323 | 182 | 425 | 12 | 100 | 325 |
| Lib.GaloisRep | 70 | 70 | 66 | 813 | 0 | 743 | 70 |
| Lib.General | 784 | 894 | 938 | 2055 | 29 | 934 | 1121 |
| Lib.LocalGL | 202 | 202 | 202 | 413 | 0 | 211 | 202 |
| Lib.PadicComparison | 0 | 0 | 0 | 551 | 0 | 551 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1030 | 0 | 1030 | 0 |
| Lib.Shimura | 108 | 108 | 32 | 1396 | 0 | 1281 | 115 |
| Lib.SiegelWeil | 0 | 0 | 173 | 698 | 5 | 530 | 168 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1523 | 1560 | 898 | 1887 | 238 | 476 | 1411 |
| New.AutomorphicForm | 129 | 202 | 92 | 127 | 178 | 53 | 74 |
| New.ElementaryDivisors | 0 | 476 | 0 | 0 | 476 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 347 | 0 | 347 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1841 | 0 | 1841 | 0 |
| New.JetEstimates | 14 | 93 | 0 | 94 | 87 | 74 | 20 |
| New.Lattice | 95 | 154 | 22 | 71 | 116 | 33 | 38 |
| New.LowerBound | 1 | 1 | 0 | 1382 | 0 | 1381 | 1 |
| New.NumberTheory | 255 | 435 | 151 | 343 | 234 | 113 | 230 |
| New.PoincareMap | 152 | 152 | 2954 | 2864 | 103 | 12 | 2852 |
| New.Setting | 229 | 238 | 226 | 254 | 3 | 6 | 248 |
| New.Spanning | 0 | 0 | 379 | 0 | 379 | 0 | 0 |
| New.ThetaFunction | 114 | 326 | 6 | 504 | 6 | 149 | 355 |
| New.ThetaLift | 428 | 506 | 1 | 445 | 429 | 357 | 88 |
| New.UpperBound | 107 | 120 | 0 | 0 | 137 | 0 | 0 |
| New.YoungDiagram | 178 | 181 | 85 | 214 | 45 | 37 | 177 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 70 | Lib.GaloisRep.Hilbert90.TameActions 53、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 115 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 8 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.PoincareMap.Terms.Cutoffs.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.PoincareMap.Terms.Cutoffs.CutoffIntegral） |
| Lib.ClassField | 721 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 65、Lib.ClassField.Places.ValuationSubrings 54、Lib.ClassField.Places.LocalFields 51、Lib.ClassField.Places.DecompositionCompletion 46 | 337 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.Vacuum.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.Chain.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldsAndPlaces）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 621 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 173 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.ThetaFunction.Vacuum.IntegralVacuum）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.FormalGroup.JetRing）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.FormalGroup.ThetaProducts） |


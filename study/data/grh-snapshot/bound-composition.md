# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 9593 |
| `Data.signedIndexAtLe_projectedPoincare` | 上界 | 11197 |
| `Data.exists_le_finrank_iSup_map_goodPoincare` | 上界 | 10516 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 下界 | 24980 |

上界の合併 14984、下界の合併 24980、上界だけ 2501、下界だけ 12497、共通 12483。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `signedIndexAtLe_projectedPoincare` | `exists_le_finrank_iSup_map_goodPoincare` | `integral_forms_long_of_signedIndexAtLe` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 1211 | 1288 | 1822 | 2135 | 19 | 178 | 1957 |
| Lib.Analytic | 3 | 3 | 3 | 10 | 0 | 4 | 6 |
| Lib.Base | 1 | 1 | 1 | 1 | 0 | 0 | 1 |
| Lib.CM | 434 | 610 | 73 | 636 | 0 | 14 | 622 |
| Lib.ClassField | 749 | 761 | 690 | 1443 | 0 | 679 | 764 |
| Lib.Cohomology | 0 | 0 | 0 | 1075 | 0 | 1075 | 0 |
| Lib.Cyclotomic | 0 | 0 | 0 | 147 | 0 | 147 | 0 |
| Lib.DiscreteSeries | 1218 | 1218 | 1114 | 1352 | 21 | 68 | 1284 |
| Lib.GLn | 324 | 329 | 190 | 433 | 9 | 103 | 330 |
| Lib.GaloisRep | 71 | 71 | 67 | 816 | 0 | 745 | 71 |
| Lib.General | 926 | 1035 | 956 | 2076 | 28 | 938 | 1138 |
| Lib.LocalGL | 206 | 206 | 206 | 417 | 0 | 211 | 206 |
| Lib.PadicComparison | 0 | 0 | 0 | 565 | 0 | 565 | 0 |
| Lib.PadicHodge | 0 | 0 | 0 | 1035 | 0 | 1035 | 0 |
| Lib.Shimura | 108 | 108 | 102 | 1405 | 0 | 1289 | 116 |
| Lib.SiegelWeil | 0 | 0 | 180 | 710 | 4 | 534 | 176 |
| Lib.Speed | 2 | 2 | 2 | 2 | 0 | 0 | 2 |
| Lib.Weil | 1576 | 1609 | 945 | 1922 | 239 | 473 | 1449 |
| New.AutomorphicForm | 134 | 207 | 102 | 132 | 179 | 49 | 83 |
| New.ElementaryDivisors | 0 | 476 | 0 | 0 | 476 | 0 | 0 |
| New.Exchange | 0 | 0 | 0 | 352 | 0 | 352 | 0 |
| New.GoodTwists | 0 | 0 | 0 | 1862 | 0 | 1862 | 0 |
| New.JetEstimates | 14 | 94 | 0 | 94 | 88 | 74 | 20 |
| New.Lattice | 95 | 154 | 22 | 72 | 115 | 33 | 39 |
| New.LowerBound | 1 | 1 | 0 | 1393 | 0 | 1392 | 1 |
| New.NumberTheory | 280 | 468 | 175 | 357 | 240 | 106 | 251 |
| New.PoincareMap | 1154 | 1154 | 3165 | 3103 | 75 | 12 | 3091 |
| New.Setting | 233 | 242 | 229 | 254 | 3 | 5 | 249 |
| New.Spanning | 0 | 0 | 379 | 0 | 379 | 0 | 0 |
| New.ThetaFunction | 116 | 327 | 6 | 508 | 6 | 151 | 357 |
| New.ThetaLift | 441 | 522 | 1 | 457 | 438 | 364 | 93 |
| New.UpperBound | 107 | 120 | 0 | 0 | 137 | 0 | 0 |
| New.YoungDiagram | 189 | 191 | 86 | 216 | 45 | 39 | 177 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 71 | Lib.GaloisRep.Hilbert90.TameActions 54、Lib.GaloisRep.Hilbert90.UnitaryGroups 16、Lib.GaloisRep.BaseChange.Defs 1 | 3 | `exists_orthonormal_frame_Ô`（Lib.Adelic.HermitianIsometries.WittTheorem）、`exists_isRootChoice`（Lib.LocalGL.Shintani.CosetRootChoice）、`exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic） |
| Lib.Shimura | 116 | Lib.Shimura.ComplexTheta.AppellHumbertData 58、Lib.Shimura.ComplexTheta.DimensionFormula 28、Lib.Shimura.Uniformisation.AdelicFrames 21、Lib.Shimura.HeckeTower.HeckeData 9 | 142 | `instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice`（Lib.Weil.ThetaExpansions.ThetaDictionary）、`CMLattice.exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）、`Filling.rowCoords_fst_mem_freeLattice`（New.PoincareMap.Terms.Cutoffs.CutoffIntegral）、`existsUnique_mul_toRealVectors_add_mem`（Lib.Adelic.Reduction.LatticeCovolumes）、`classLatticeDomain_spec`（Lib.Adelic.Reduction.LatticeCovolumes）、`Filling.exists_rowCoords_fst_eq`（New.PoincareMap.Terms.Cutoffs.CutoffIntegral） |
| Lib.ClassField | 764 | Lib.ClassField.GaloisCohomology.ContinuousCocycles 67、Lib.ClassField.Places.ValuationSubrings 55、Lib.ClassField.HeckeCharacter.Basic 52、Lib.ClassField.Places.LocalFields 52 | 349 | `Data.norm_detCharAt_diagN_le`（New.NumberTheory.Fields.LevelPrimeCharacters）、`AutChar.HasWeight.norm_apply_detFin_eq_one`（New.ThetaFunction.Vacuum.StandardDataStability）、`Data.IsMarked.norm_baseChange_atUniformizer`（New.ThetaLift.Chain.HeckeTransfer）、`Parameters.irreducible_cyclotomic`（New.Setting.FieldsAndPlaces）、`SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum`（Lib.SiegelWeil.Formula.LagrangianZeroTerms）、`CharUnramifiedAt.det_maxCompactAt_eq_one`（Lib.Weil.Unramified.HeckeTransfer） |
| Lib.CM | 622 | Lib.CM.Sigma.Basic 86、Lib.CM.Sigma.ThetaSections 66、Lib.CM.Integrality.GoodReduction 53、Lib.CM.Integrality.IntegralParameter 52 | 173 | `CMLattice.rescaledThetaPolynomial_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.thetaFrobeniusRemainder_spec`（New.ThetaFunction.FormalGroup.FrobeniusCongruence）、`CMLattice.twistedTranslateThetaProdQuotient_spec`（New.ThetaFunction.Vacuum.StandardDataProducts）、`Parameters.exists_isJetConjugate_translates`（New.ThetaFunction.Vacuum.IntegralVacuum）、`CMLattice.smul_derivative_derivative_negLogTheta_mem`（New.ThetaFunction.FormalGroup.JetRing）、`CMLattice.rescale_mem_range_of_mem_multiSeriesRing`（New.ThetaFunction.FormalGroup.ThetaProducts） |


# 上界と下界の依存閉包の比べ（grh-compact、見方：仮に整理の案 2 も）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_short_ramifiedColumns` | 上界 | 1713 |
| `Data.enough_forms` | 上界 | 10226 |
| `Data.exists_family_covolumeSq_le` | 上界 | 10652 |
| `Data.integral_forms_long` | 下界 | 10327 |

上界の合併 10652、下界の合併 10327、上界だけ 1857、下界だけ 1532、共通 8795。

## 2. フォルダごと

| フォルダ | `span_short_ramifiedColumns` | `enough_forms` | `exists_family_covolumeSq_le` | `integral_forms_long` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 361 | 1004 | 1023 | 1006 | 101 | 84 | 922 |
| Lib.Analytic | 3 | 4 | 4 | 3 | 1 | 0 | 3 |
| Lib.CM | 166 | 166 | 195 | 198 | 0 | 3 | 195 |
| Lib.ClassField | 86 | 623 | 627 | 771 | 0 | 144 | 627 |
| Lib.Cohomology | 3 | 788 | 788 | 788 | 0 | 0 | 788 |
| Lib.Cyclotomic | 0 | 0 | 0 | 36 | 0 | 36 | 0 |
| Lib.DiscreteSeries | 1 | 701 | 701 | 475 | 243 | 17 | 458 |
| Lib.GLn | 111 | 143 | 152 | 181 | 3 | 32 | 149 |
| Lib.GaloisRep | 0 | 246 | 246 | 247 | 1 | 2 | 245 |
| Lib.General | 314 | 1325 | 1342 | 1293 | 143 | 94 | 1199 |
| Lib.LocalGL | 0 | 244 | 244 | 275 | 0 | 31 | 244 |
| Lib.PadicComparison | 0 | 337 | 337 | 337 | 0 | 0 | 337 |
| Lib.PadicHodge | 4 | 555 | 555 | 803 | 0 | 248 | 555 |
| Lib.Shimura | 122 | 912 | 912 | 913 | 0 | 1 | 912 |
| Lib.SiegelWeil | 0 | 156 | 156 | 145 | 15 | 4 | 141 |
| Lib.Weil | 241 | 1162 | 1169 | 1081 | 133 | 45 | 1036 |
| New.Columns | 28 | 37 | 103 | 34 | 74 | 5 | 29 |
| New.Core | 0 | 0 | 11 | 1 | 10 | 0 | 1 |
| New.Curve | 19 | 27 | 83 | 74 | 15 | 6 | 68 |
| New.Data | 219 | 249 | 270 | 256 | 17 | 3 | 253 |
| New.DiscreteSeries | 0 | 54 | 54 | 35 | 21 | 2 | 33 |
| New.Endgame | 0 | 3 | 13 | 8 | 8 | 3 | 5 |
| New.Exchange | 0 | 180 | 194 | 322 | 16 | 144 | 178 |
| New.Filling | 0 | 590 | 590 | 103 | 489 | 2 | 101 |
| New.Forms | 0 | 16 | 16 | 20 | 0 | 4 | 16 |
| New.GaloisRep | 0 | 2 | 2 | 2 | 0 | 0 | 2 |
| New.Heights | 0 | 14 | 14 | 12 | 6 | 4 | 8 |
| New.Lift | 0 | 0 | 0 | 156 | 0 | 156 | 0 |
| New.Patching | 0 | 0 | 0 | 10 | 0 | 10 | 0 |
| New.RealPlace | 0 | 296 | 296 | 0 | 296 | 0 | 0 |
| New.Rows | 1 | 44 | 51 | 236 | 0 | 185 | 51 |
| New.Seesaw | 33 | 274 | 334 | 186 | 168 | 20 | 166 |
| New.Selmer | 0 | 31 | 31 | 266 | 0 | 235 | 31 |
| New.SiegelWeil | 0 | 1 | 1 | 8 | 0 | 7 | 1 |
| New.Trace | 1 | 42 | 42 | 45 | 1 | 4 | 41 |
| New.TwistedHecke | 0 | 0 | 96 | 0 | 96 | 0 | 0 |
| New.Weil | 0 | 0 | 0 | 1 | 0 | 1 | 0 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|
| Lib.GaloisRep | 246 | Lib.GaloisRep.BaseChange.BaseChangePlaces 37、Lib.GaloisRep.Pseudocharacter.SemisimpleReps 19、Lib.GaloisRep.Pseudocharacter.FibreSum 17、Lib.GaloisRep.WeightCongruence.WeightCongruence 17 | 36 | `Data.occurringLabels_subsingleton`（New.GaloisRep.LabelUniqueness）、`isFiniteTypeAt_char`（Lib.PadicHodge.Characters.LocalCharacters）、`Model.exists_galois_rep`（Lib.Cohomology.PointClass.GaloisRep）、`local_clauses_twist`（Lib.PadicHodge.Characters.UnramifiedPeriods）、`local_clauses_of_trace_limit`（Lib.PadicHodge.Limit.LocalLimit）、`local_clauses_of_retract`（Lib.PadicHodge.Characters.UnramifiedPeriods） |
| Lib.PadicHodge | 555 | Lib.PadicHodge.PeriodRings.AmaxStructure 75、Lib.PadicHodge.WachKisin.HodgeFrame 67、Lib.PadicHodge.PeriodRings.Ainf 47、Lib.PadicHodge.PeriodRings.ThetaKernel 47 | 264 | `ellAdicCohom.isCrystalline_and_linearFrob_rel`（Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology）、`exists_crysPeriodAlgebra`（Lib.PadicComparison.Crystalline.CrystallineEtale）、`exists_twist_algHeckeChar`（Lib.GaloisRep.Division.MultiplicityFreeSum）、`IsEigenQuotient.isCrystalline`（Lib.Shimura.Eigenspace.EigenQuotient）、`exists_rep_of_cuspidal_type`（Lib.GaloisRep.Main.SeedRepresentation）、`IsEigenQuotient.exists_word_kill_of_jump_eq_zero`（Lib.Shimura.Eigenspace.EigenQuotient） |
| Lib.PadicComparison | 337 | Lib.PadicComparison.Descent.ReductionModP 58、Lib.PadicComparison.Completion.RootSystems 39、Lib.PadicComparison.HodgeTate.GenericFibreTests 37、Lib.PadicComparison.Duality.IntegrationOverLine 33 | 100 | `projSpace.exists_hodgeTateMap_pointClass_line`（Lib.Cohomology.PointClass.LinePointClass）、`projSpace.hodgeTateMap_pointClass_ne_zero`（Lib.Cohomology.PointClass.ProjectivePointClass）、`hodgeTateMap_symbolClass`（Lib.Cohomology.PointClass.LinePointClass）、`isCohomEquiv_gluing_generic`（Lib.Cohomology.ProjectiveLine.PerfectLine）、`CutsOutLocus.IsNoetherNormalization.pullback_injective`（Lib.Cohomology.ProjectiveLine.NormalizationPullback）、`thickeningOver.shortExact_oneSubMu`（Lib.Cohomology.PointClass.LinePointClass） |
| Lib.Cohomology | 788 | Lib.Cohomology.ProperBaseChange.ValuativeDensity 79、Lib.Cohomology.Duality.Contraction 78、Lib.Cohomology.Hodge.CupProduct 56、Lib.Cohomology.Etale.Defs 51 | 296 | `finite_and_primitive_comparison`（Lib.PadicComparison.Primitive.PrimitiveComparison）、`IdealFamily.exists_move_kernel`（Lib.PadicComparison.Duality.MovingKernel）、`ComparedTheory.isGood_topPoints_of_surjective`（Lib.PadicComparison.Duality.IntegrationOverLine）、`HodgeTatePair.contractionPow_cup`（Lib.PadicComparison.HodgeTate.HodgeTateMap）、`ComparedTheory.isGood_of_integrate_params`（Lib.PadicComparison.Duality.IntegrationOverLine）、`exists_period_map`（Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology） |
| Lib.Shimura | 912 | Lib.Shimura.Uniformisation.LieExponential 65、Lib.Shimura.ThetaModuli.ThetaTorus 54、Lib.Shimura.Uniformisation.HolomorphicFamily 54、Lib.Shimura.AbelianScheme.ThetaFamily 49 | 160 | `Model.isNullHecke_of_isNullFamily`（Lib.General.Geometry.Lefschetz）、`exists_rep_of_cuspidal_type`（Lib.GaloisRep.Main.SeedRepresentation）、`Space.exists_entireTheta_eq`（Lib.Weil.Construction.FockThetaFunctions）、`Model.exists_galois_rep`（Lib.Cohomology.PointClass.GaloisRep）、`IsAppellHumbert.exists_apply_ne_zero`（Lib.CM.Sigma.SigmaFunction）、`IsAppellHumbert.finrank_thetaSpace_nsmul`（Lib.CM.Sigma.SigmaFunction） |
| Lib.ClassField | 627 | Lib.ClassField.Places.GaloisDefs 44、Lib.ClassField.HeckeL.EulerProduct 42、Lib.ClassField.HeckeCharacter.LineParabolic 40、Lib.ClassField.Places.CyclotomicCharacter 29 | 567 | `avatarCompatAt_of_stablyUnram`（Lib.GaloisRep.Main.AvatarCompatibility）、`Attached.local_global_of_eigencharacter`（Lib.GaloisRep.LocalGlobal.EigencharCompatibility）、`exists_quadratic_step`（Lib.GaloisRep.Main.AttachedDeterminant）、`sphericalCompat_of_odd`（Lib.GaloisRep.Main.AvatarCompatibility）、`IsWeakBaseChange.exists_attached_descent`（Lib.GaloisRep.Main.AttachedDeterminant）、`Attached.isLabelledAt`（Lib.GaloisRep.LocalGlobal.LabelCompatibility） |
| Lib.CM | 195 | Lib.CM.Sigma.CurveTheta 71、Lib.CM.LocalHeight.IntegralParameter 39、Lib.CM.Sigma.SigmaFunction 27、Lib.CM.Sigma.PadicSeriesDefs 20 | 40 | `CMLattice.exists_formal_parameter`（New.Curve.FormalParameter）、`CMLattice.jet_theta_prod_integral`（New.Curve.FormalParameter）、`Parameters.exists_isJetConjugate_generator`（New.Curve.ConjugateGenerator）、`Parameters.exists_finitePart_of_isTightFrame`（New.Curve.FrameSections）、`Parameters.norm_jetSeries_le`（New.Curve.ConjugatesOfJets）、`Parameters.thetaProducts_normal_form`（New.Curve.ThetaProducts） |
| New.Selmer | 31 | New.Selmer.FitTwists 30、New.Selmer.LevelPlacesChosen 1 | 18 | `Data.trace_heckeOnGood_eq`（New.Trace.GoodFormTransfer）、`Data.occurringLabels_subsingleton`（New.GaloisRep.LabelUniqueness）、`Data.auxLift_principalRep`（New.Exchange.CharacterLiftNorm）、`Data.inner_auxLift`（New.Exchange.CharacterLiftNorm）、`Data.exists_isSphericalWith_iota`（New.Exchange.CharacterLiftNorm）、`Data.hasRigidLabels_spaceW`（New.Trace.LabelRigidity） |


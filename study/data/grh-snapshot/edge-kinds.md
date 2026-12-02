# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 63122 | 89433 | 123311 |
| 証明 | 53233 | 55047 | 102886 |
| 定義の中の証明 | 1225 | 1524 | 2956 |
| 存在を構成に | 13 | 14 | 70 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.AutomorphicForm.Spaces.GradedLiftSpaces | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.AutomorphicForm.Spaces.GradedLiftSpaces | 168 |  |
| `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 26 |  |
| `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 26 |  |
| `New.Parameters.vacuumScale` | New.ThetaFunction.SpaceTheta.VacuumData | `New.Parameters.vacuumBoundConst_spec` | New.ThetaFunction.SpaceTheta.VacuumData | 22 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.IsPlaceOver.valuation_natCast_lt_one_iff` | Lib.ClassField.Places.ValuationSubrings | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.exists_comap_intQpBar_eq` | Lib.ClassField.Places.DecompositionCompletion | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.exists_inducesPlace` | Lib.ClassField.Places.DecompositionCompletion | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 15 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.instIsProGaloisAlgEquivOfIsGalois` | Lib.ClassField.Places.ProfiniteGalois | 15 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | 13 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 13 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 13 |  |
| `New.Exchange.cosetRepsForPrimitiveProducts` | New.Exchange.MatchedFunctions.MatchingPartners | `New.Exchange.exists_isTwoSidedPrimitiveCosetSection` | New.Exchange.MatchedFunctions.MatchingPartners | 7 |  |
| `New.BesselSeriesData.MatchesGradedSpace.weylBesselEquiv` | New.PoincareMap.Series.SourceFrameCoordinates | `New.BesselSeriesData.MatchesGradedSpace.exists_weylBesselEquiv` | New.PoincareMap.Series.SourceFrameCoordinates | 6 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 3 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 3 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.JetScale.Periods | `New.CMLattice.chowla_selberg` | Lib.CM.ChowlaSelberg | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.JetScale.Periods | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 2 |  |
| `New.BesselSeriesData.classFixerCutoff` | New.PoincareMap.Data.FillingDataAndTerms | `New.BesselSeriesData.exists_cutoff_classUnipotent` | New.PoincareMap.Data.FillingDataAndTerms | 1 |  |
| `New.BesselSeriesData.classFixerCutoff` | New.PoincareMap.Data.FillingDataAndTerms | `New.CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.BesselSeriesData.classFixerCutoff` | New.PoincareMap.Data.FillingDataAndTerms | `New.CMType.toNumberField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.BesselSeriesData.classFixerCutoff` | New.PoincareMap.Data.FillingDataAndTerms | `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 1 |  |
| `New.Data.conjCongruenceExponent` | New.AutomorphicForm.Levels.TwistLevels | `New.Data.exists_conj_localCongruence_le` | New.AutomorphicForm.Levels.TwistLevels | 1 |  |

Lib の定義の分：95 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：New.Data.integral_forms_long_of_targetIndexNorm_le（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、New.Data.exists_targetMinorCoordinates_projectedPoincare（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）、シーソー恒等式（`New.Data.seesaw_identity`）、New.Data.isNearIsometry_e₀_comp_scaledPoincare（`New.Data.isNearIsometry_e₀_comp_scaledPoincare`）、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、New.Data.le_finrank_ramifiedSourceForm（`New.Data.le_finrank_ramifiedSourceForm`）、New.Data.compositeLiftLogError_le_errorUnit（`New.Data.compositeLiftLogError_le_errorUnit`）、New.exists_few_translates_finrank_map_ge（`New.exists_few_translates_finrank_map_ge`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：New.Data.integral_forms_long_of_targetIndexNorm_le／New.Data.exists_targetMinorCoordinates_projectedPoincare／New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le／シーソー恒等式／New.Data.isNearIsometry_e₀_comp_scaledPoincare／New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top／New.Data.le_finrank_ramifiedSourceForm／New.Data.compositeLiftLogError_le_errorUnit／New.exists_few_translates_finrank_map_ge

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| New.BesselSeriesData.enorm_amplitudeSum_mul_le | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | ○×○×○×××× | ○×○×○×××× | ○×××××××× | ○×××××××× |
| New.Data.hasAmplitudeBlocks_scaledPoincare | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.BesselSeriesData.nonempty_linkComplementLattice | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.Data.besselSystem | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.Data.instHasLevelAndSizeBoundsEFilling | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |
| New.Parameters.hasNormalForm_atRoot | ○○××××××× | ○○××××××× | ○○××××××× | ○○××××××× |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | ○×○×○×××× | ○×○×○×××× | ○×××××××× | ○×××××××× |
| New.Floors.Gauge.lintegral_le_of_shells | ××○×○×××× | ××○×○×××× | ××○×○×××× | ××○×○×××× |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 11529。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 4727、New.Data.exists_targetMinorCoordinates_projectedPoincare 1098、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 613、シーソー恒等式 483、New.BesselSeriesData.enorm_amplitudeSum_mul_le 373、New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le 200、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Data.hasAmplitudeBlocks_scaledPoincare 81、New.BesselSeriesData.nonempty_linkComplementLattice 75、New.Data.besselSystem 73、New.Data.instHasLevelAndSizeBoundsEFilling 54、New.Parameters.hasNormalForm_atRoot 52、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Floors.Gauge.lintegral_le_of_shells 48、New.Data.isNearIsometry_e₀_comp_scaledPoincare 39、`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 38、`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` 37、`New.BesselSeriesData.exists_isFillingData` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 35、`New.BesselSeriesData.pairDiscriminant_sq_le` 30、`New.BesselSeriesData.exists_lifts_linkDiscSq_le` 28、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 21、`New.BesselSeriesData.card_reducedImage_besselU` 20、`New.Parameters.pairedOrbitLength_spec` 20、`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` 17、`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Data.mainAmount_nonneg` 14、`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 13、`New.Parameters.exists_isJetConjugation` 13、`New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 11、`New.CMLattice.exponentCongruenceCoeff_spec` 11、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 11、New.exists_few_translates_finrank_map_ge 10、`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` 10、`New.Parameters.instWeilDataE` 10。枝の外（共有と小さい枝）：2770

**存在を除く**：New の宣言 11529。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 4727、New.Data.exists_targetMinorCoordinates_projectedPoincare 1098、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 613、シーソー恒等式 483、New.BesselSeriesData.enorm_amplitudeSum_mul_le 373、New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le 200、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Data.hasAmplitudeBlocks_scaledPoincare 86、New.BesselSeriesData.nonempty_linkComplementLattice 75、New.Data.besselSystem 73、New.Data.instHasLevelAndSizeBoundsEFilling 54、New.Parameters.hasNormalForm_atRoot 52、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Floors.Gauge.lintegral_le_of_shells 48、New.Data.isNearIsometry_e₀_comp_scaledPoincare 39、`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 38、`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` 37、`New.BesselSeriesData.exists_isFillingData` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 35、`New.BesselSeriesData.pairDiscriminant_sq_le` 30、`New.BesselSeriesData.exists_lifts_linkDiscSq_le` 28、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 21、`New.BesselSeriesData.card_reducedImage_besselU` 20、`New.Parameters.pairedOrbitLength_spec` 20、`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` 17、`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Data.mainAmount_nonneg` 14、`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 13、`New.Parameters.exists_isJetConjugation` 13、`New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 11、`New.CMLattice.exponentCongruenceCoeff_spec` 11、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 11、New.exists_few_translates_finrank_map_ge 10、`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` 10、`New.Parameters.instWeilDataE` 10。枝の外（共有と小さい枝）：2765

**定義の中の定理を除く**：New の宣言 11284。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 4984、New.Data.exists_targetMinorCoordinates_projectedPoincare 1098、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 598、シーソー恒等式 476、New.BesselSeriesData.enorm_amplitudeSum_mul_le 373、New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le 199、New.Data.hasAmplitudeBlocks_scaledPoincare 96、New.Parameters.hasNormalForm_atRoot 87、New.BesselSeriesData.nonempty_linkComplementLattice 75、New.Data.instHasLevelAndSizeBoundsEFilling 55、New.Floors.Gauge.lintegral_le_of_shells 48、New.Data.isNearIsometry_e₀_comp_scaledPoincare 39、`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` 38、`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 35、`New.BesselSeriesData.pairDiscriminant_sq_le` 30、`New.BesselSeriesData.exists_isFillingData` 29、`New.BesselSeriesData.exists_lifts_linkDiscSq_le` 28、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 21、`New.Parameters.pairedOrbitLength_spec` 21、`New.BesselSeriesData.card_reducedImage_besselU` 19、`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` 17、`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Data.mainAmount_nonneg` 14、`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Parameters.exists_isJetConjugation` 13、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 12、`New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 11、New.Data.compositeLiftLogError_le_errorUnit 11、New.exists_few_translates_finrank_map_ge 10、`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` 10、`New.BesselSeriesData.besselUApprox_spec` 10、`New.Data.lowerChain_principalRep` 10。枝の外（共有と小さい枝）：2576

**仮に整理の案 2 も**：New の宣言 11284。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 4984、New.Data.exists_targetMinorCoordinates_projectedPoincare 1098、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 598、シーソー恒等式 476、New.BesselSeriesData.enorm_amplitudeSum_mul_le 373、New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le 199、New.Data.hasAmplitudeBlocks_scaledPoincare 96、New.Parameters.hasNormalForm_atRoot 87、New.BesselSeriesData.nonempty_linkComplementLattice 75、New.Data.instHasLevelAndSizeBoundsEFilling 55、New.Floors.Gauge.lintegral_le_of_shells 48、New.Data.isNearIsometry_e₀_comp_scaledPoincare 39、`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` 38、`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 35、`New.BesselSeriesData.pairDiscriminant_sq_le` 30、`New.BesselSeriesData.exists_isFillingData` 29、`New.BesselSeriesData.exists_lifts_linkDiscSq_le` 28、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 21、`New.Parameters.pairedOrbitLength_spec` 21、`New.BesselSeriesData.card_reducedImage_besselU` 19、`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` 17、`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Data.mainAmount_nonneg` 14、`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Parameters.exists_isJetConjugation` 13、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 12、`New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 11、New.Data.compositeLiftLogError_le_errorUnit 11、New.exists_few_translates_finrank_map_ge 10、`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` 10、`New.BesselSeriesData.besselUApprox_spec` 10、`New.Data.lowerChain_principalRep` 10。枝の外（共有と小さい枝）：2576

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.DiscreteSeries.IsSteep.stationaryMatrices_even` | New.DiscreteSeries.StationaryPeriod | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 7 |
| `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` | New.DiscreteSeries.StationaryPeriod | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 11 |
| `New.DiscreteSeries.IsSteep.stationaryBesselMatrices_spec` | New.PoincareMap.RealPlace.StationaryBesselPoint | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 15 |
| `New.BesselSeriesData.linkSecondMoment_le_of_le_frameIntersectionPlaceNormProd` | New.PoincareMap.RemainingTerms.Sum | New.BesselSeriesData.enorm_amplitudeSum_mul_le | 24 |
| `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le` | New.PoincareMap.RemainingTerms.PairSizeBounds | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | 24 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.BesselPoincare.AmplitudeBlocks | New.Data.instHasLevelAndSizeBoundsEFilling | 24 |
| `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le` | New.PoincareMap.RemainingTerms.PairSizeBounds | New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le | 27 |
| `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec` | New.PoincareMap.RealPlace.StationaryBesselPoint | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 27 |
| `New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` | New.PoincareMap.RemainingTerms.Links.PairLatticeIndex | New.BesselSeriesData.nonempty_linkComplementLattice | 28 |
| `New.Floors.IsCutBessel.formConst_mul_lintegral_le` | New.PoincareMap.LocalDensities.RealPlace.RealShells | New.Floors.Gauge.lintegral_le_of_shells | 29 |
| `New.BesselSeriesData.framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le` | New.PoincareMap.RemainingTerms.Links.LinkCongruenceBounds | New.BesselSeriesData.nonempty_linkComplementLattice | 30 |
| `New.Parameters.hasNormalForm_jetSeries_atRoot` | New.ThetaFunction.JetNormalForm | New.Parameters.hasNormalForm_atRoot | 32 |
| `New.IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot` | New.JetEstimates.Sharpness.ResolutionForms | New.Parameters.hasNormalForm_atRoot | 33 |
| `New.BesselSeriesData.enorm_amplitudeSum_sq_le` | New.PoincareMap.RemainingTerms.Sum | New.BesselSeriesData.enorm_amplitudeSum_mul_le | 35 |
| `_private.New.BesselPoincare.LevelAndVolume.0.New.Data.gradedLatticeBasis_filling_eq` | New.BesselPoincare.LevelAndVolume | New.Data.besselSystem | 37 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | New.PoincareMap.LocalDensities.FinitePlaces.FiniteDenominatorShells | New.Floors.Gauge.lintegral_le_of_shells | 42 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.BesselPoincare.NearIsometry | New.Data.hasAmplitudeBlocks_scaledPoincare | 46 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.BesselPoincare.NearIsometry | New.Data.instHasLevelAndSizeBoundsEFilling | 46 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.MainInequality.Application.SecondMoment | New.Data.hasAmplitudeBlocks_scaledPoincare | 48 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.MainInequality.Application.SecondMoment | New.Data.instHasLevelAndSizeBoundsEFilling | 48 |
| `New.Data.poincareAt_besselPoint_besselForm` | New.BesselPoincare.Map | New.Data.besselSystem | 65 |


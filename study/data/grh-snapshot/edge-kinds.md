# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 61660 | 85736 | 123317 |
| 証明 | 51446 | 54141 | 102910 |
| 定義の中の証明 | 1192 | 1456 | 2956 |
| 存在を構成に | 29 | 19 | 70 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.AutomorphicForm.Spaces.GradedLiftSpaces | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.AutomorphicForm.Spaces.GradedLiftSpaces | 164 |  |
| `New.Parameters.cmCurve` | New.Setting.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.FieldsAndPlaces | 24 |  |
| `New.Parameters.cmCurve` | New.Setting.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 24 |  |
| `New.Parameters.vacuumScale` | New.ThetaFunction.Vacuum.IntegralVacuum | `New.Parameters.vacuumBoundConst_spec` | New.ThetaFunction.Vacuum.IntegralVacuum | 16 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.IsPlaceOver.valuation_natCast_lt_one_iff` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.exists_comap_intQpBar_eq` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.exists_inducesPlace` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Selmer.localChart` | New.GoodTwists.LocalLoss.Basic | `New.instIsProGaloisAlgEquivOfIsGalois` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Parameters.cmPeriod` | New.Setting.CMConstants.CMCurve | `New.Parameters.cmCurve` | New.Setting.CMConstants.CMCurve | 11 |  |
| `New.Parameters.cmPeriod` | New.Setting.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.FieldsAndPlaces | 11 |  |
| `New.Parameters.cmPeriod` | New.Setting.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 11 |  |
| `New.Rows.twistFactor` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Data.instIsCMFieldE` | New.Setting.AdmissibleData | 8 |  |
| `New.Rows.twistFactor` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 8 |  |
| `New.Rows.twistFactor` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Rows.exists_mul_firstFactorPairing_eq` | New.LowerBound.ComparisonOperator.GluingMaps | 8 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.WeightedLevelClasses | `New.Data.exists_isStageCut` | New.UpperBound.Seesaw.WeightedLevelClasses | 7 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.WeightedLevelClasses | `New.Data.instIsCMFieldE` | New.Setting.AdmissibleData | 7 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.WeightedLevelClasses | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.CMType.toNumberField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.Parameters.conductor_mem_differentIdeal` | New.NumberTheory.Fields.PrimeDecomposition | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.Parameters.instNeZeroNatQ₀` | New.Setting.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.Parameters.instNeZeroNatTowerDeg` | New.Setting.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.Parameters.instPrimeSevenModEight` | New.Setting.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.QuadField.instNeZeroNat` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Data.shortRows` | New.LowerBound.ComparisonData | `New.Space.exists_short_basis_stdSpace` | Lib.Adelic.Reduction.FirstMinimumShortBases | 7 |  |
| `New.Exchange.commonCosetRep` | New.Exchange.MatchingPartners | `New.Exchange.exists_isCommonCosetRep` | New.Exchange.MatchingPartners | 7 |  |
| `New.Rows.glueLattice` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Data.instIsCMFieldE` | New.Setting.AdmissibleData | 6 |  |
| `New.Rows.glueLattice` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 6 |  |
| `New.Rows.glueLattice` | New.LowerBound.ComparisonOperator.GluingMaps | `New.Rows.DividedSplitting.exists_isGlued` | New.LowerBound.ComparisonOperator.GluedLattices | 6 |  |
| `New.Filling.Fits.weylBesselEquiv` | New.PoincareMap.PoincareSeries.PoincareSeries | `New.Filling.Fits.exists_weylBesselEquiv` | New.PoincareMap.PoincareSeries.PoincareSeries | 5 |  |
| `New.fillingCharge` | New.JetEstimates.Divisibility.MinorJetDivisibility | `New.columnDetProd` | New.JetEstimates.Divisibility.MinorJetDivisibility | 4 |  |
| `New.Data.chiM` | New.NumberTheory.Fields.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Fields.ChosenPlaces | 3 |  |
| `New.Data.chiM` | New.NumberTheory.Fields.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 3 |  |
| `New.Rows.pointLift` | New.ThetaLift.Descent.PointForms | `New.Rows.exists_isPointLift` | New.ThetaLift.Descent.PointForms | 3 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.Vacuum.TightFrames | `New.CMLattice.chowla_selberg` | Lib.CM.ChowlaSelberg | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Setting.FieldsAndPlaces | 2 |  |
| `New.Data.chiZero` | New.NumberTheory.Fields.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Fields.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.NumberTheory.Fields.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 1 |  |
| `New.Data.conjCongruenceExponent` | New.AutomorphicForm.Levels.TwistLevels | `New.Data.exists_conj_localCongruence_le` | New.AutomorphicForm.Levels.TwistLevels | 1 |  |
| `New.Exchange.commonCosetSum` | New.Exchange.MatchingPartners | `New.Exchange.exists_linearMap_eq_sum` | New.Exchange.MatchingPartners | 1 |  |
| `New.Filling.classFixerCutoff` | New.PoincareMap.Terms.Setting.FillingDataAndTerms | `New.CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.Filling.classFixerCutoff` | New.PoincareMap.Terms.Setting.FillingDataAndTerms | `New.CMType.toNumberField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.Filling.classFixerCutoff` | New.PoincareMap.Terms.Setting.FillingDataAndTerms | `New.Filling.exists_cutoff_classUnipotent` | New.PoincareMap.Terms.Setting.FillingDataAndTerms | 1 |  |
| `New.Filling.classFixerCutoff` | New.PoincareMap.Terms.Setting.FillingDataAndTerms | `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.Data.seesawConst` | New.UpperBound.ProjectedPoincare | `New.Data.instIsCMFieldE` | New.Setting.AdmissibleData | 0 |  |
| `New.Data.seesawConst` | New.UpperBound.ProjectedPoincare | `New.Data.instNumberFieldE` | New.Setting.AdmissibleData | 0 |  |
| `New.Data.seesawConst` | New.UpperBound.ProjectedPoincare | `New.Data.seesaw_identity` | New.UpperBound.Seesaw.SeesawIdentity | 0 | シーソー恒等式 |

Lib の定義の分：95 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：New.Data.integral_forms_long_of_signedIndexAtLe（`New.Data.integral_forms_long_of_signedIndexAtLe`）、New.Data.exists_le_finrank_iSup_map_goodPoincare（`New.Data.exists_le_finrank_iSup_map_goodPoincare`）、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、New.Data.signedIndexAtLe_projectedPoincare（`New.Data.signedIndexAtLe_projectedPoincare`）、New.Data.compositeLiftLogError_le_errorUnit（`New.Data.compositeLiftLogError_le_errorUnit`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：New.Data.integral_forms_long_of_signedIndexAtLe／New.Data.exists_le_finrank_iSup_map_goodPoincare／New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top／New.Data.signedIndexAtLe_projectedPoincare／New.Data.compositeLiftLogError_le_errorUnit

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| New.Data.localSourceModule_spec | ×××○× | ×××○× | ×××○× | ×××○× |
| シーソー恒等式 | ××○○× | ××○○× | ××○○× | ××○○× |
| New.Filling.enorm_amplitudeSum_mul_le | ○○××× | ○○××× | ○○××× | ○○××× |
| New.Filling.sum_termSize_mul_le | ○○××× | ○○××× | ○○××× | ○○××× |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | ○○○○× | ○○○○× | ○○××× | ○○××× |
| New.Data.besselSystem | ○○○○× | ○○○○× | ○○○○× | ○○○○× |
| New.Data.hasAmplitudeBlocks_scaledPoincare | ○○××× | ○○××× | ○○××× | ○○××× |
| New.Filling.nonempty_linkSplitting | ○○××× | ○○××× | ○○××× | ○○××× |
| New.Parameters.hasNormalForm_atRoot | ○××○× | ○××○× | ○××○× | ○××○× |
| New.Data.instIsAdmissibleEFilling | ○○××× | ○○××× | ○○××× | ○○××× |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | ○○○○× | ○○○○× | ○○××× | ○○××× |
| New.Floors.Gauge.lintegral_le_of_shells | ○○○○× | ○○○○× | ○○××× | ○○××× |
| _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | ○○××× | ○○××× | ○○××× | ○○××× |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | ○○××× | ○○××× | ○○××× | ○○××× |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 11017。枝：New.Data.integral_forms_long_of_signedIndexAtLe 4402、New.Data.localSourceModule_spec 950、シーソー恒等式 483、New.Data.exists_le_finrank_iSup_map_goodPoincare 452、New.Filling.enorm_amplitudeSum_mul_le 369、New.Filling.sum_termSize_mul_le 197、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Data.besselSystem 168、New.Data.hasAmplitudeBlocks_scaledPoincare 82、New.Filling.nonempty_linkSplitting 74、New.Parameters.hasNormalForm_atRoot 55、New.Data.instIsAdmissibleEFilling 54、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Floors.Gauge.lintegral_le_of_shells 47、_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt 45、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、`New.Data.besselAveragePoint_spec` 32、`New.Filling.pairDiscriminant_sq_le` 30、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Filling.exists_lifts_linkDiscSq_le` 26、`New.normalizedBesselAverage_spec` 23、`New.Filling.exists_isFillingData` 22、`New.Filling.card_reducedImage_besselU` 22、`New.Parameters.pairedOrbitLength_spec` 20、`New.Parameters.norm_jet_le_of_isVacuumCombination` 18、`New.Parameters.norm_jet_jetSeries_le_one` 18、New.Data.signedIndexAtLe_projectedPoincare 17、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 13、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 11、`New.Parameters.exists_isJetConjugation` 11、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10、New.Data.compositeLiftLogError_le_errorUnit 10。枝の外（共有と小さい枝）：2811

**存在を除く**：New の宣言 11017。枝：New.Data.integral_forms_long_of_signedIndexAtLe 4402、New.Data.localSourceModule_spec 950、`New.Data.exists_lowerChain_poincare_eq` 484、New.Data.exists_le_finrank_iSup_map_goodPoincare 452、New.Filling.enorm_amplitudeSum_mul_le 369、New.Filling.sum_termSize_mul_le 197、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Data.besselSystem 168、New.Data.hasAmplitudeBlocks_scaledPoincare 85、New.Filling.nonempty_linkSplitting 74、New.Parameters.hasNormalForm_atRoot 55、New.Data.instIsAdmissibleEFilling 54、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Floors.Gauge.lintegral_le_of_shells 47、_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt 45、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、`New.Data.besselAveragePoint_spec` 32、`New.Filling.pairDiscriminant_sq_le` 30、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 27、`New.Filling.exists_lifts_linkDiscSq_le` 26、`New.normalizedBesselAverage_spec` 23、`New.Filling.exists_isFillingData` 22、`New.Filling.card_reducedImage_besselU` 22、`New.Parameters.pairedOrbitLength_spec` 20、`New.Parameters.norm_jet_le_of_isVacuumCombination` 18、`New.Parameters.norm_jet_jetSeries_le_one` 18、New.Data.signedIndexAtLe_projectedPoincare 17、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 13、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 11、`New.Parameters.exists_isJetConjugation` 11、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10、New.Data.compositeLiftLogError_le_errorUnit 10。枝の外（共有と小さい枝）：2807

**定義の中の定理を除く**：New の宣言 10719。枝：New.Data.integral_forms_long_of_signedIndexAtLe 4367、New.Data.localSourceModule_spec 973、New.Data.exists_le_finrank_iSup_map_goodPoincare 480、`New.Data.exists_lowerChain_poincare_eq` 477、New.Filling.enorm_amplitudeSum_mul_le 368、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 198、New.Filling.sum_termSize_mul_le 196、New.Data.hasAmplitudeBlocks_scaledPoincare 94、New.Parameters.hasNormalForm_atRoot 88、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 83、`New.Data.filling_fits` 78、New.Filling.nonempty_linkSplitting 74、New.Data.instIsAdmissibleEFilling 55、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt 45、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 26、`New.Filling.exists_isFillingData` 23、`New.Parameters.pairedOrbitLength_spec` 21、`New.Filling.card_reducedImage_besselU` 21、New.Data.signedIndexAtLe_projectedPoincare 18、`New.Parameters.norm_jet_le_of_isVacuumCombination` 18、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 13、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Parameters.exists_isJetConjugation` 11、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10、`New.Filling.besselUApprox_spec` 10、New.Data.compositeLiftLogError_le_errorUnit 10。枝の外（共有と小さい枝）：2585

**仮に整理の案 2 も**：New の宣言 10719。枝：New.Data.integral_forms_long_of_signedIndexAtLe 4367、New.Data.localSourceModule_spec 973、New.Data.exists_le_finrank_iSup_map_goodPoincare 480、`New.Data.exists_lowerChain_poincare_eq` 477、New.Filling.enorm_amplitudeSum_mul_le 368、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 198、New.Filling.sum_termSize_mul_le 196、New.Data.hasAmplitudeBlocks_scaledPoincare 94、New.Parameters.hasNormalForm_atRoot 88、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 83、`New.Data.filling_fits` 78、New.Filling.nonempty_linkSplitting 74、New.Data.instIsAdmissibleEFilling 55、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt 45、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 38、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 36、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 26、`New.Filling.exists_isFillingData` 23、`New.Parameters.pairedOrbitLength_spec` 21、`New.Filling.card_reducedImage_besselU` 21、New.Data.signedIndexAtLe_projectedPoincare 18、`New.Parameters.norm_jet_le_of_isVacuumCombination` 18、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 17、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 14、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 13、`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Parameters.exists_isJetConjugation` 11、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10、`New.Filling.besselUApprox_spec` 10、New.Data.compositeLiftLogError_le_errorUnit 10。枝の外（共有と小さい枝）：2585

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.DiscreteSeries.IsSteep.stationaryMatrices_even` | New.PoincareMap.BesselFunctions.Periods.PositionGroup | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 7 |
| `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` | New.PoincareMap.BesselFunctions.Periods.PositionGroup | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 11 |
| `New.DiscreteSeries.IsSteep.stationaryBesselMatrices_spec` | New.PoincareMap.BesselFunctions.LargeFunction | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 15 |
| `New.Data.finrank_targetForm_ne_zero` | New.PoincareMap.NearIsometry.SecondMomentNearIsometry | New.Data.isNearIsometry_e₀_comp_scaledPoincare | 18 |
| `New.Data.localSourceExponent_le_allowedLoss_mul_finrank` | New.UpperBound.ProjectedPoincareIndex | New.Data.localSourceModule_spec | 20 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.PoincareMap.NearIsometry.SecondMomentNearIsometry | New.Data.instIsAdmissibleEFilling | 24 |
| `New.Filling.linkSecondMoment_le_of_le_meetNorm` | New.PoincareMap.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 24 |
| `New.Filling.sum_termSize_mul_not_inSameLinkClass_le` | New.PoincareMap.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 24 |
| `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec` | New.PoincareMap.BesselFunctions.LargeFunction | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 27 |
| `New.Filling.sum_termSize_mul_inSameLinkClass_le` | New.PoincareMap.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 27 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | New.PoincareMap.RemainingTerms.Links.Gain | New.Filling.nonempty_linkSplitting | 28 |
| `New.Floors.IsCutBessel.formConst_mul_lintegral_le` | New.PoincareMap.LocalDensities.RealPlace.RealShells | New.Floors.Gauge.lintegral_le_of_shells | 29 |
| `New.Filling.torsionIndex_mul_discriminant_commonPart_le` | New.PoincareMap.RemainingTerms.Links.Gain | New.Filling.nonempty_linkSplitting | 30 |
| `New.Parameters.hasNormalForm_jetSeries_atRoot` | New.ThetaFunction.Vacuum.StandardDataNormalForm | New.Parameters.hasNormalForm_atRoot | 32 |
| `New.Data.isSpread_goodPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.isNearIsometry_e₀_comp_scaledPoincare | 33 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` | New.PoincareMap.RemainingTerms.SquareExpansion | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | 34 |
| `New.Data.hasNormalForm_resolutionForms_atRoot` | New.JetEstimates.Sharpness.Cases | New.Parameters.hasNormalForm_atRoot | 35 |
| `New.Filling.enorm_amplitudeSum_sq_le` | New.PoincareMap.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 35 |
| `_private.New.PoincareMap.PoincareSeries.FillingAdmissible.0.New.Data.gradedLatticeBasis_filling_eq` | New.PoincareMap.PoincareSeries.FillingAdmissible | New.Data.besselSystem | 37 |
| `New.Filling.secondMoment_compl_besselS_le` | New.PoincareMap.RemainingTerms.SquareExpansion | _private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.Filling.sqrt_secondMoment_compl_besselS_le_add_sqrt | 39 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | New.PoincareMap.LocalDensities.FinitePlaces.FiniteShells | New.Floors.Gauge.lintegral_le_of_shells | 42 |
| `_private.New.UpperBound.ProjectedPoincareIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex | New.Data.localSourceModule_spec | 43 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.PoincareMap.NearIsometry.SecondMomentNearIsometry | New.Data.hasAmplitudeBlocks_scaledPoincare | 45 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.PoincareMap.NearIsometry.SecondMomentNearIsometry | New.Data.instIsAdmissibleEFilling | 45 |
| `New.Data.exists_lowerChain_poincare_eq` | New.UpperBound.ProjectedPoincare | シーソー恒等式 | 46 |


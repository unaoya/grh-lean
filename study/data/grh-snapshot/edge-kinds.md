# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 59770 | 84622 | 120304 |
| 証明 | 50146 | 53008 | 100571 |
| 定義の中の証明 | 1030 | 1226 | 2649 |
| 存在を構成に | 49 | 27 | 82 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.UpperBound.Objects.Rows | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.UpperBound.Objects.Rows | 158 |  |
| `New.Data.filling` | New.Spanning.Bessel.FillingData | `New.Data.exists_besselSystem` | New.Spanning.Bessel.FillingData | 43 | ベッセルの系 |
| `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 21 |  |
| `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction | 21 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 17 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 17 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.Space.Splitting.exists_isAdapted_and_frame_eq` | Lib.Weil.MixedModel.IsotropicSplitting | 17 |  |
| `New.Parameters.vacuumScale` | New.Derivatives.Vacuum.IntegralVacuum | `New.Parameters.vacuumBoundConst_spec` | New.Derivatives.Vacuum.IntegralVacuum | 16 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.IsPlaceOver.valuation_natCast_lt_one_iff` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.exists_comap_intQpBar_eq` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.exists_inducesPlace` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.instIsProGaloisAlgEquivOfIsGalois` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | 9 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 9 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction | 9 |  |
| `New.Rows.twistFactor` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 8 |  |
| `New.Rows.twistFactor` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 8 |  |
| `New.Rows.twistFactor` | New.OneLift.ComparisonOperator.GluingMaps | `New.Rows.exists_mul_firstFactorPairing_eq` | New.OneLift.ComparisonOperator.GluingMaps | 8 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.Cut | `New.Data.exists_isStageCut` | New.UpperBound.Seesaw.Cut | 7 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.Cut | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Data.cutPoints` | New.UpperBound.Seesaw.Cut | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.Parameters.conductor_mem_differentIdeal` | New.Derivatives.Field.PrimeDecomposition | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.Parameters.instNeZeroNatQ₀` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.Parameters.instNeZeroNatTowerDeg` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.QuadField.instNeZeroNat` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Data.shortRows` | New.OneLift.ComparisonOperator.ExchangeData | `New.Space.exists_short_basis_stdSpace` | Lib.Adelic.Reduction.FirstMinimumShortBases | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Rows.DividedSplitting.exists_isGlued` | New.OneLift.ComparisonOperator.GluedLattices | 7 |  |
| `New.commonCosetRep` | New.Determinant.Exchange.MatchingPartners | `New.exists_isCommonCosetRep` | New.Determinant.Exchange.MatchingPartners | 7 |  |
| `New.fillingCharge` | New.Derivatives.Divisibility.Count | `New.minorProd` | New.Derivatives.Divisibility.Count | 6 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.instNonemptyY` | New.UpperBound.Objects.RowChain | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.isHCParam_lastPathColumns` | New.Determinant.AuxiliaryForms.LastPath | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.isHCParam_paramY` | New.UpperBound.Objects.Rows | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.exists_isDualPairing_of_isHCParam` | Lib.GLn.Dual | 5 |  |
| `New.Filling.Fits.weylBesselEquiv` | New.Spanning.Unfolding.PoincareSeries | `New.Filling.Fits.exists_weylBesselEquiv` | New.Spanning.Unfolding.PoincareSeries | 5 |  |
| `New.Rows.firstFactorScale` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.exists_isIntegralAndSmall_leftSideSeries` | New.OneLift.ComparisonOperator.FirstFactors | 4 |  |
| `New.columnDetProd` | New.Derivatives.Divisibility.Count | `New.minorProd` | New.Derivatives.Divisibility.Count | 4 |  |
| `New.Data.chiM` | New.Derivatives.Field.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.Derivatives.Field.ChosenPlaces | 3 |  |
| `New.Data.chiM` | New.Derivatives.Field.ChosenPlaces | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.gridParam_interlace` | New.UpperBound.Objects.Parameters | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.gridSigns_eq_one` | New.UpperBound.Objects.Parameters | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.instNonemptyGridIndex` | New.UpperBound.Objects.Parameters | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.isHCParam_lastPathColumns` | New.Determinant.AuxiliaryForms.LastPath | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.sumElim_gridSigns_comp_gridDiagEquiv_symm` | New.UpperBound.Objects.Parameters | 3 |  |
| `New.Data.lastPathBranching` | New.Determinant.AuxiliaryForms.LastPath | `New.Exchange.exists_isBranchingPairing` | New.Determinant.AuxiliaryForms.LastPath | 3 |  |
| `New.Rows.pointLift` | New.OneLift.TestedForms | `New.Rows.exists_isPointLift` | New.OneLift.TestedForms | 3 |  |
| `New.Data.chiMLocalRoot` | New.Derivatives.Field.ChosenPlaces | `New.Data.exists_mulChar_orderOf_eq_sq_of_isChosen` | New.Derivatives.Field.ChosenPlaces | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.Derivatives.Vacuum.TightFrames | `New.CMLattice.chowla_selberg` | Lib.CM.ChowlaSelberg | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 2 |  |
| `New.Data.branching` | New.UpperBound.Objects.Columns | `New.Data.exists_isBranchingMap` | New.UpperBound.Objects.Columns | 1 |  |
| `New.Data.chiZero` | New.Derivatives.Field.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.Derivatives.Field.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.Derivatives.Field.ChosenPlaces | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 1 |  |
| `New.Filling.classFixerCutoff` | New.Spanning.Unfolding.Setup | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 1 |  |
| `New.Filling.classFixerCutoff` | New.Spanning.Unfolding.Setup | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 1 |  |
| `New.Filling.classFixerCutoff` | New.Spanning.Unfolding.Setup | `New.Filling.exists_cutoff_classUnipotent` | New.Spanning.Unfolding.Setup | 1 |  |
| `New.Filling.classFixerCutoff` | New.Spanning.Unfolding.Setup | `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1 |  |
| `New.commonCosetSum` | New.Determinant.Exchange.MatchingPartners | `New.exists_linearMap_eq_sum` | New.Determinant.Exchange.MatchingPartners | 1 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.exists_poincareAt_eq_poincareMap_comp` | New.Spanning.Unfolding.SeriesPeriod | 0 | New.Data.exists_poincareAt_eq_poincareMap_comp |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.filling_fits` | New.Spanning.Unfolding.FillingAdmissible | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.hasLogBound_natCast` | New.Reduction.Data.Magnitudes | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | New.Reduction.Data.Magnitudes | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.instIsAdmissibleEFilling` | New.Spanning.Unfolding.FillingAdmissible | 0 | New.Data.instIsAdmissibleEFilling |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.nat_le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Parameters.instHasPrimitiveRoot5040E` | New.Derivatives.Field.PrimeDecomposition | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.instIsTopologicalGroupGf` | Lib.Adelic.Unitary.Defs | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 0 |  |
| `New.Data.besselPoint` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.exists_poincareAt_eq_poincareMap_comp` | New.Spanning.Unfolding.SeriesPeriod | 0 | New.Data.exists_poincareAt_eq_poincareMap_comp |
| `New.Data.seesawConst` | New.Reduction.ShortAndEnough | `New.Data.seesaw_identity` | New.UpperBound.Seesaw.SeesawIdentity | 0 | シーソー恒等式 |

Lib の定義の分：115 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：C：整な形式は長い（`New.Data.integral_forms_long`）、A：短い形式（指数）（`New.Data.indexLe_normalizedPoincare`）、B：十分な形式（`New.Data.enough_forms`）、A：短い形式（張る）（`New.Data.span_short_integralRamified_eq_top`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：C／A／B／A

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| シーソー恒等式 | ×○○○ | ×○×○ | ×○×○ | ×○×○ |
| New.Filling.enorm_amplitudeSum_mul_le | ○×○× | ○×○× | ○×○× | ○×○× |
| ベッセルの系 | ○○○○ | ○○○○ | ○×○× | ○×○× |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | ○○○○ | ○○○○ | ○×○× | ○×○× |
| New.Filling.sum_termSize_mul_le | ○×○× | ○×○× | ○×○× | ○×○× |
| New.Parameters.exists_hasNormalForm | ○○×× | ○○×× | ○○×× | ○○×× |
| New.Filling.nonempty_linkSplitting | ○×○× | ○×○× | ○×○× | ○×○× |
| New.Data.exists_poincareAt_eq_poincareMap_comp | ○○○○ | ○×○× | ○×○× | ○×○× |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | ○○○○ | ○○○○ | ○×○× | ○×○× |
| New.Data.instIsAdmissibleEFilling | ○○○○ | ○○○○ | ○×○× | ○×○× |
| New.Filling.sqrt_secondMoment_compl_besselS_le | ○×○× | ○×○× | ○×○× | ○×○× |
| New.Floors.Gauge.lintegral_le_of_shells | ○○○○ | ○○○○ | ○×○× | ○×○× |
| New.Data.isNearIsometry_e₀_comp_scaledPoincare | ○×○× | ○×○× | ○×○× | ○×○× |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 10438。枝：C：整な形式は長い 4169、A：短い形式（指数） 949、シーソー恒等式 455、B：十分な形式 422、New.Filling.enorm_amplitudeSum_mul_le 348、ベッセルの系 241、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Filling.sum_termSize_mul_le 186、New.Parameters.exists_hasNormalForm 88、New.Filling.nonempty_linkSplitting 72、New.Data.exists_poincareAt_eq_poincareMap_comp 72、New.Data.instIsAdmissibleEFilling 52、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 47、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、A：短い形式（張る） 40、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 35、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 33、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Filling.exists_isFillingData` 22、`New.Filling.card_reducedImage_besselU` 22、`New.Parameters.norm_jet_le_of_isVacuumCombination` 20、`New.Parameters.pairedOrbitLength_spec` 20、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.expandedChainDatum_spec` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2584

**存在を除く**：New の宣言 10438。枝：C：整な形式は長い 4171、A：短い形式（指数） 949、`New.Data.exists_lowerChain_poincare_eq` 456、B：十分な形式 422、New.Filling.enorm_amplitudeSum_mul_le 348、ベッセルの系 241、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 195、New.Filling.sum_termSize_mul_le 186、`New.Data.hasAmplitudeBlocks_scaledPoincare` 94、New.Parameters.exists_hasNormalForm 88、New.Filling.nonempty_linkSplitting 72、New.Data.instIsAdmissibleEFilling 52、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 47、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、A：短い形式（張る） 40、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 35、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 33、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Filling.exists_isFillingData` 22、`New.Filling.card_reducedImage_besselU` 22、`New.Parameters.norm_jet_le_of_isVacuumCombination` 20、`New.Parameters.pairedOrbitLength_spec` 20、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.expandedChainDatum_spec` 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2559

**定義の中の定理を除く**：New の宣言 10304。枝：C：整な形式は長い 4147、A：短い形式（指数） 973、`New.Data.exists_lowerChain_poincare_eq` 449、B：十分な形式 422、New.Filling.enorm_amplitudeSum_mul_le 346、ベッセルの系 218、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 198、New.Filling.sum_termSize_mul_le 187、`New.Data.hasAmplitudeBlocks_scaledPoincare` 97、New.Parameters.exists_hasNormalForm 88、New.Filling.nonempty_linkSplitting 72、New.Data.instIsAdmissibleEFilling 53、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 47、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、A：短い形式（張る） 40、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 35、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 33、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Filling.exists_isFillingData` 22、`New.Parameters.pairedOrbitLength_spec` 21、`New.Filling.card_reducedImage_besselU` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 20、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.expandedChainDatum_spec` 16、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2434

**仮に整理の案 2 も**：New の宣言 10304。枝：C：整な形式は長い 4147、A：短い形式（指数） 973、`New.Data.exists_lowerChain_poincare_eq` 449、B：十分な形式 422、New.Filling.enorm_amplitudeSum_mul_le 346、ベッセルの系 218、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 198、New.Filling.sum_termSize_mul_le 187、`New.Data.hasAmplitudeBlocks_scaledPoincare` 97、New.Parameters.exists_hasNormalForm 88、New.Filling.nonempty_linkSplitting 72、New.Data.instIsAdmissibleEFilling 53、New.DiscreteSeries.IsSteep.stationaryMatrices_spec 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 47、New.Data.isNearIsometry_e₀_comp_scaledPoincare 43、A：短い形式（張る） 40、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 35、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 33、`New.Filling.pairDiscriminant_sq_le` 30、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Filling.exists_isFillingData` 22、`New.Parameters.pairedOrbitLength_spec` 21、`New.Filling.card_reducedImage_besselU` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 20、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.expandedChainDatum_spec` 16、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 12、`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2434

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.DiscreteSeries.IsSteep.stationaryMatrices_even` | New.Appendix.DiscreteSeries.PositionGroup | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 7 |
| `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` | New.Appendix.DiscreteSeries.PositionGroup | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 11 |
| `New.Data.finrank_targetForms_ne_zero` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.isNearIsometry_e₀_comp_scaledPoincare | 18 |
| `New.Data.isDiscreteSeriesBessel_filling_besselSystem` | New.Spanning.Bessel.FillingData | ベッセルの系 | 19 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 24 |
| `New.Filling.linkSecondMoment_le_of_le_meetNorm` | New.Spanning.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 24 |
| `New.Filling.sum_termSize_mul_not_inSameLinkClass_le` | New.Spanning.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 24 |
| `New.Data.exists_hasNormalForm_resolutionForms` | New.Derivatives.Sharpness.Cases | New.Parameters.exists_hasNormalForm | 25 |
| `New.DiscreteSeries.IsSteep.exists_stationary_point` | New.Spanning.Bessel.LargeFunction | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 26 |
| `New.DiscreteSeries.IsSteep.exists_stationary_point` | New.Spanning.Bessel.LargeFunction | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 26 |
| `New.Filling.sum_termSize_mul_inSameLinkClass_le` | New.Spanning.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 27 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | New.Spanning.RemainingTerms.Gain | New.Filling.nonempty_linkSplitting | 28 |
| `New.Parameters.exists_hasNormalForm_jetSeries` | New.Derivatives.Vacuum.Divisibility | New.Parameters.exists_hasNormalForm | 28 |
| `New.Floors.IsCutBessel.formConst_mul_lintegral_le` | New.Spanning.Frames.RealShells | New.Floors.Gauge.lintegral_le_of_shells | 29 |
| `New.Filling.torsionIndex_mul_discriminant_commonPart_le` | New.Spanning.RemainingTerms.Gain | New.Filling.nonempty_linkSplitting | 30 |
| `New.Filling.enorm_amplitudeSum_sq_le` | New.Spanning.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 35 |
| `New.Filling.secondMoment_fixer_isOpenElement_le` | New.Spanning.Unfolding.MomentBounds | New.Filling.sqrt_secondMoment_compl_besselS_le | 35 |
| `New.Filling.secondMoment_fixer_univ_le` | New.Spanning.Unfolding.MomentBounds | New.Filling.sqrt_secondMoment_compl_besselS_le | 36 |
| `_private.New.Spanning.Unfolding.FillingAdmissible.0.New.Data.gradedLatticeBasis_filling_eq` | New.Spanning.Unfolding.FillingAdmissible | ベッセルの系 | 37 |
| `New.Filling.secondMoment_compl_besselS_le` | New.Spanning.Unfolding.SquareExpansion | New.Filling.sqrt_secondMoment_compl_besselS_le | 39 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | New.Spanning.Frames.FiniteShells | New.Floors.Gauge.lintegral_le_of_shells | 41 |
| `New.Data.isSpread_goodPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.isNearIsometry_e₀_comp_scaledPoincare | 42 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 45 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 47 |
| `New.Data.exists_lowerChain_poincare_eq` | New.Reduction.ShortAndEnough | シーソー恒等式 | 53 |


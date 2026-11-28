# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 57439 | 81971 | 117422 |
| 証明 | 47729 | 52231 | 99423 |
| 定義の中の証明 | 739 | 954 | 2711 |
| 存在を構成に | 67 | 47 | 85 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.UpperBound.Objects.Rows | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.UpperBound.Objects.Rows | 157 |  |
| `New.Data.filling` | New.Spanning.Bessel.FillingData | `New.Data.exists_besselSystem` | New.Spanning.Bessel.FillingData | 42 | ベッセルの系 |
| `New.Data.lastPathColumns` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.exists_isLiftWeight_isHCParam` | New.Determinant.AuxiliaryForms.LastPath | 34 |  |
| `New.Data.lastPathDetExp` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.exists_isLiftWeight_isHCParam` | New.Determinant.AuxiliaryForms.LastPath | 28 |  |
| `New.Data.lastPathDetExp` | New.Determinant.AuxiliaryForms.LastPath | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 28 |  |
| `New.Filling.classCutoff` | New.Spanning.Unfolding.Setup | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 25 |  |
| `New.Filling.classCutoff` | New.Spanning.Unfolding.Setup | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 25 |  |
| `New.Filling.classCutoff` | New.Spanning.Unfolding.Setup | `New.Filling.exists_cutoff_classUnipotent` | New.Spanning.Unfolding.Setup | 25 |  |
| `New.Filling.classCutoff` | New.Spanning.Unfolding.Setup | `New.isIntegral_rat` | Lib.Adelic.Adeles.Basic | 25 |  |
| `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 21 |  |
| `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction | 21 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 17 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 17 |  |
| `New.Seesaw.zeroTermFin` | New.UpperBound.Seesaw.EdgePairEvaluation | `New.Space.Splitting.exists_isAdapted_and_frame_eq` | Lib.Weil.MixedModel.IsotropicSplitting | 17 |  |
| `New.Parameters.vacuumScale` | New.Derivatives.Vacuum.IntegralVacuum | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 16 |  |
| `New.Parameters.vacuumScale` | New.Derivatives.Vacuum.IntegralVacuum | `New.Parameters.exists_mul_vacElem_integral_bounded` | New.Derivatives.Vacuum.IntegralVacuum | 16 |  |
| `New.Parameters.vacuumScale` | New.Derivatives.Vacuum.IntegralVacuum | `New.Parameters.instNumberFieldE` | New.Reduction.Data.FieldsAndPlaces | 16 |  |
| `New.Data.scalingGenerator` | New.UpperBound.Size.ShortColumns | `New.Data.exists_isScalingAt_valuation_pow_iff` | New.UpperBound.Size.ShortColumns | 15 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.IsPlaceOver.valuation_natCast_lt_one_iff` | Lib.ClassField.Places.ValuationSubrings | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.exists_comap_intQpBar_eq` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.exists_inducesPlace` | Lib.ClassField.Places.DecompositionCompletion | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Selmer.localChart` | New.Congruences.LocalLoss.Basic | `New.instIsProGaloisAlgEquivOfIsGalois` | Lib.ClassField.Places.ProfiniteGalois | 13 |  |
| `New.Data.gridDiagEquiv` | New.UpperBound.Objects.Parameters | `New.Data.exists_equiv_diagonal_signs` | New.UpperBound.Objects.Parameters | 11 |  |
| `New.Selmer.ofGalPlus` | New.Congruences.FirstOrder.KummerMaps | `New.Selmer.exists_toGalPlus_eq_ite` | New.Congruences.FirstOrder.KummerMaps | 11 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.cmCurve` | New.Derivatives.Vacuum.TightFrames | 9 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 9 |  |
| `New.Parameters.cmPeriod` | New.Derivatives.Vacuum.TightFrames | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction | 9 |  |
| `New.Lift.KummerChart.JumpLattice.coordRetract` | New.Congruences.Lifting.ExponentLattices | `New.Lift.KummerChart.JumpLattice.exists_coordRetract` | New.Congruences.Lifting.ExponentLattices | 8 |  |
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
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.Place.toIsTopologicalRing` | Lib.General.Measure.QuadricDisintegration | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.Place.toPolishSpace` | Lib.General.Measure.QuadricDisintegration | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure` | New.Spanning.Frames.Levels | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.PlaceData.isMulRightInvariant_groupMeasure` | New.Spanning.Frames.Levels | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv` | Lib.DiscreteSeries.Bruhat.FloorMeasures | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure` | Lib.DiscreteSeries.Bruhat.FloorMeasures | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁` | Lib.DiscreteSeries.Bessel.Basic | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.RealPlace.isHermitianInvolution_J₁` | Lib.DiscreteSeries.Bessel.Basic | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.U.borelSpace` | Lib.General.Groups.CongruenceSubgroups | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.exists_eq_smul_haar` | Lib.Adelic.QuotientMeasure.Basic | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instContinuousAddComplex_lib` | Lib.Shimura.ComplexTheta.AppellHumbertData | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume` | Lib.DiscreteSeries.Haar.CayleyChart | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume` | Lib.DiscreteSeries.Haar.GramPolar | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU` | Lib.Adelic.Adeles.AdditiveCharacter | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instPolishSpaceMatrixOfCountable_lib` | Lib.General.Groups.CongruenceSubgroups | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instPolishSpaceUnits_lib` | Lib.General.Groups.CongruenceSubgroups | 7 |  |
| `New.Floors.RealPlaceSizes.haarRatio` | New.Spanning.Frames.RealPlaceGauge | `New.instSecondCountableTopologySubtypeMem_lib` | Lib.Adelic.QuotientMeasure.Basic | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Rows.glueLattice` | New.OneLift.ComparisonOperator.GluingMaps | `New.Rows.DividedSplitting.exists_isGlued` | New.OneLift.ComparisonOperator.GluedLattices | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Data.algebraMap_mem_cycloField` | New.Congruences.GaloisRepresentations.SelmerHypotheses | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Parameters.instNeZeroNatQ₀` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Parameters.instNeZeroNatTowerDeg` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.QuadField.instNeZeroNat` | Lib.General.NumberTheory.ImaginaryQuadraticField | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 7 |  |
| `New.Selmer.oddClassBound` | New.Congruences.FirstOrder.TraceRelations | `New.exists_length_shaOdd_le` | Lib.Cyclotomic.OddSha | 7 |  |
| `New.commonCosetRep` | New.Determinant.Exchange.MatchingPartners | `New.exists_linearMap_eq_sum_and_isCommonCosetRep` | New.Determinant.Exchange.MatchingPartners | 6 |  |
| `New.fillingCharge` | New.Derivatives.Divisibility.Count | `New.minorProd` | New.Derivatives.Divisibility.Count | 6 |  |
| `New.Data.divisibilityError` | New.Reduction.ShortAndEnough | `New.Data.exists_err_gaugeLe_compositeLift` | New.UpperBound.Divisibility.LocalDivisibility | 5 | New.Data.exists_err_gaugeLe_compositeLift |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.instNonemptyY` | New.UpperBound.Objects.RowChain | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.isHCParam_lastPathColumns` | New.Determinant.AuxiliaryForms.LastPath | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.Data.isHCParam_paramY` | New.UpperBound.Objects.Rows | 5 |  |
| `New.Data.dualPairing` | New.Determinant.AuxiliaryForms.SpanningForms | `New.exists_isDualPairing_of_isHCParam` | Lib.GLn.Dual | 5 |  |
| `New.Data.rallisOperator` | New.Determinant.Norms.AdjointThetaLift | `New.Data.exists_end_eq_liftSeries` | New.Determinant.Norms.AdjointThetaLift | 5 |  |
| `New.Data.subdiagEquiv` | New.Determinant.AuxiliaryForms.DiagonalTurns | `New.Data.gridSpace_subdiag` | New.Determinant.AuxiliaryForms.PathData | 5 |  |
| `New.Filling.Fits.weylBesselEquiv` | New.Spanning.Unfolding.PoincareSeries | `New.Filling.Fits.exists_weylBesselEquiv` | New.Spanning.Unfolding.PoincareSeries | 5 |  |
| `New.Parameters.differentGenPhase` | New.Derivatives.Field.PrimeDecomposition | `New.Parameters.exists_unit_mul_relDifferentGen_real` | New.Derivatives.Field.PrimeDecomposition | 5 |  |
| `New.Filling.Fits.poincareMap` | New.Spanning.Unfolding.PoincareSeries | `New.Filling.Fits.exists_levelSpace_tsum_cutBessel_eq` | New.Spanning.Unfolding.PoincareSeries | 4 |  |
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
| `New.IsSplitLevel.lastRowColGL` | New.UpperBound.Objects.LiftLawsModuloN | `New.IsSplitLevel.exists_GL_last_col_and_row` | New.UpperBound.Objects.LiftLawsModuloN | 3 |  |
| `New.Parameters.vacuumBoundConst` | New.Derivatives.Vacuum.IntegralVacuum | `New.Parameters.exists_mul_vacElem_integral_bounded` | New.Derivatives.Vacuum.IntegralVacuum | 3 |  |
| `New.Rows.pointLift` | New.OneLift.TestedForms | `New.Rows.exists_isPointLift` | New.OneLift.TestedForms | 3 |  |
| `New.Data.chiMLocalRoot` | New.Derivatives.Field.ChosenPlaces | `New.Data.exists_mulChar_orderOf_eq_sq_of_isChosen` | New.Derivatives.Field.ChosenPlaces | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.Derivatives.Vacuum.TightFrames | `New.CMLattice.chowla_selberg` | Lib.CM.ChowlaSelberg | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.Derivatives.Vacuum.TightFrames | `New.Parameters.instPrimeSevenModEight` | New.Reduction.Data.FieldsAndPlaces | 2 |  |
| `New.Data.branching` | New.UpperBound.Objects.Columns | `New.Data.exists_isBranchingMap` | New.UpperBound.Objects.Columns | 1 |  |
| `New.Data.chiZero` | New.Derivatives.Field.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.Derivatives.Field.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.Derivatives.Field.ChosenPlaces | `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 1 |  |
| `New.commonCosetSum` | New.Determinant.Exchange.MatchingPartners | `New.exists_linearMap_eq_sum_and_isCommonCosetRep` | New.Determinant.Exchange.MatchingPartners | 1 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.exists_poincareAt_eq_poincareMap_comp` | New.Spanning.Unfolding.SeriesPeriod | 0 | New.Data.exists_poincareAt_eq_poincareMap_comp |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.filling_fits` | New.Spanning.Unfolding.FillingAdmissible | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.instIsAdmissibleEFilling` | New.Spanning.Unfolding.FillingAdmissible | 0 | New.Data.instIsAdmissibleEFilling |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.Parameters.instHasPrimitiveRoot5040E` | New.Derivatives.Field.PrimeDecomposition | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.instIsTopologicalGroupGf` | Lib.Adelic.Unitary.Defs | 0 |  |
| `New.Data.besselForm` | New.Spanning.Unfolding.SeriesPeriod | `New.isIntegral_rat` | Lib.Adelic.Adeles.Basic | 0 |  |
| `New.Data.besselPoint` | New.Spanning.Unfolding.SeriesPeriod | `New.Data.exists_poincareAt_eq_poincareMap_comp` | New.Spanning.Unfolding.SeriesPeriod | 0 | New.Data.exists_poincareAt_eq_poincareMap_comp |
| `New.Data.seesawConst` | New.Reduction.ShortAndEnough | `New.Data.seesaw_identity` | New.UpperBound.Seesaw.SeesawIdentity | 0 | シーソー恒等式 |

Lib の定義の分：118 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：C：整な形式は長い（`New.Data.integral_forms_long`）、B：十分な形式（`New.Data.enough_forms`）、A：短い形式（張る）（`New.Data.span_short_integralRamified_eq_top`）、A：短い形式（指数）（`New.Data.indexLe_normalizedPoincare`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：C／B／A／A

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| New.Data.exists_err_gaugeLe_compositeLift | ×○○○ | ××○○ | ××○○ | ××○○ |
| シーソー恒等式 | ×○○○ | ××○○ | ××○○ | ××○○ |
| New.Filling.enorm_amplitudeSum_mul_le | ○○×× | ○○×× | ○○×× | ○○×× |
| ベッセルの系 | ○○○○ | ○○○○ | ○○×× | ○○×× |
| New.Filling.sum_termSize_mul_le | ○○×× | ○○×× | ○○×× | ○○×× |
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | ○○○○ | ○○○○ | ○○×× | ○○×× |
| New.Parameters.exists_hasNormalForm | ○○○○ | ○×○○ | ○×○○ | ○×○○ |
| New.Data.exists_poincareAt_eq_poincareMap_comp | ○○○○ | ○○×× | ○○×× | ○○×× |
| New.Filling.nonempty_linkSplitting | ○○×× | ○○×× | ○○×× | ○○×× |
| New.DiscreteSeries.IsSteep.exists_isStationary | ○○○○ | ○○○○ | ○○×× | ○○×× |
| New.Data.instIsAdmissibleEFilling | ○○○○ | ○○○○ | ○○×× | ○○×× |
| New.Filling.sqrt_secondMoment_compl_besselS_le | ○○×× | ○○×× | ○○×× | ○○×× |
| New.Floors.Gauge.lintegral_le_of_shells | ○○○○ | ○○○○ | ○○×× | ○○×× |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 9824。枝：C：整な形式は長い 3883、New.Data.exists_err_gaugeLe_compositeLift 924、シーソー恒等式 418、B：十分な形式 403、New.Filling.enorm_amplitudeSum_mul_le 339、ベッセルの系 222、New.Filling.sum_termSize_mul_le 178、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 177、New.Parameters.exists_hasNormalForm 77、New.Data.exists_poincareAt_eq_poincareMap_comp 68、New.Filling.nonempty_linkSplitting 66、New.DiscreteSeries.IsSteep.exists_isStationary 55、New.Data.instIsAdmissibleEFilling 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 42、A：短い形式（張る） 40、`New.Data.isNearIsometry_e₀_comp_scaledPoincare` 39、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 28、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Parameters.exists_isTightFrame_coprime` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 19、`New.Filling.exists_isFillingData` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` 18、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 18、`New.Filling.card_reducedImage_besselU` 17、A：短い形式（指数） 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2427

**存在を除く**：New の宣言 9824。枝：C：整な形式は長い 3885、New.Data.exists_err_gaugeLe_compositeLift 924、`New.Data.exists_lowerChain_poincare_eq` 419、B：十分な形式 403、New.Filling.enorm_amplitudeSum_mul_le 339、ベッセルの系 222、New.Filling.sum_termSize_mul_le 178、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 177、`New.Data.hasAmplitudeBlocks_scaledPoincare` 106、New.Parameters.exists_hasNormalForm 77、New.Filling.nonempty_linkSplitting 66、New.DiscreteSeries.IsSteep.exists_isStationary 55、New.Data.instIsAdmissibleEFilling 52、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 42、A：短い形式（張る） 40、`New.Data.isNearIsometry_e₀_comp_scaledPoincare` 39、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 28、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Parameters.exists_isTightFrame_coprime` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 19、`New.Filling.exists_isFillingData` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` 18、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 18、`New.Filling.card_reducedImage_besselU` 17、A：短い形式（指数） 16、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2386

**定義の中の定理を除く**：New の宣言 9720。枝：C：整な形式は長い 3870、New.Data.exists_err_gaugeLe_compositeLift 921、`New.Data.exists_lowerChain_poincare_eq` 412、B：十分な形式 403、New.Filling.enorm_amplitudeSum_mul_le 337、ベッセルの系 202、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 181、New.Filling.sum_termSize_mul_le 179、`New.Data.hasAmplitudeBlocks_scaledPoincare` 97、New.Parameters.exists_hasNormalForm 77、New.Filling.nonempty_linkSplitting 66、New.DiscreteSeries.IsSteep.exists_isStationary 55、New.Data.instIsAdmissibleEFilling 53、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 42、A：短い形式（張る） 40、`New.Data.isNearIsometry_e₀_comp_scaledPoincare` 39、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 28、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Parameters.exists_isTightFrame_coprime` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 19、`New.Filling.exists_isFillingData` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` 18、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 18、A：短い形式（指数） 17、`New.Filling.card_reducedImage_besselU` 17、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2316

**仮に整理の案 2 も**：New の宣言 9720。枝：C：整な形式は長い 3870、New.Data.exists_err_gaugeLe_compositeLift 921、`New.Data.exists_lowerChain_poincare_eq` 412、B：十分な形式 403、New.Filling.enorm_amplitudeSum_mul_le 337、ベッセルの系 202、New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective 181、New.Filling.sum_termSize_mul_le 179、`New.Data.hasAmplitudeBlocks_scaledPoincare` 97、New.Parameters.exists_hasNormalForm 77、New.Filling.nonempty_linkSplitting 66、New.DiscreteSeries.IsSteep.exists_isStationary 55、New.Data.instIsAdmissibleEFilling 53、New.Filling.sqrt_secondMoment_compl_besselS_le 48、New.Floors.Gauge.lintegral_le_of_shells 42、A：短い形式（張る） 40、`New.Data.isNearIsometry_e₀_comp_scaledPoincare` 39、`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` 34、`New.Filling.pairDiscriminant_sq_le` 30、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 28、`New.Filling.exists_lifts_linkDiscSq_le` 23、`New.Parameters.exists_isTightFrame_coprime` 21、`New.Parameters.norm_jet_le_of_isVacuumCombination` 19、`New.Filling.exists_isFillingData` 19、`New.Parameters.norm_jet_jetSeries_le_one` 18、`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` 18、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` 18、A：短い形式（指数） 17、`New.Filling.card_reducedImage_besselU` 17、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 15、`New.Floors.Gauge.lintegral_mul_invDepthWeight_le` 15、`New.Data.mainAmount_nonneg` 14、`New.Filling.isLatticeOfRank_and_pairDiscriminant_le` 12、`New.Filling.HasCellRank.finrank_linkedX₀_add_sub` 12、`New.Filling.isBoxPartitionOfUnity_reducedIndicator` 11、`New.Parameters.exists_isJetConjugation` 10、`New.Data.trace_heckeOnGood_eq` 10、`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` 10、`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` 10。枝の外（共有と小さい枝）：2316

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.Data.divisibilityError_nonneg` | New.Reduction.ShortAndEnough | New.Data.exists_err_gaugeLe_compositeLift | 3 |
| `New.Data.sum_divisibilityError_mul_log_le` | New.Reduction.ShortAndEnough | New.Data.exists_err_gaugeLe_compositeLift | 4 |
| `New.DiscreteSeries.IsSteep.exists_isStationary_conjTranspose_mul_mul_eq_one` | New.Appendix.DiscreteSeries.PositionGroup | New.DiscreteSeries.IsSteep.exists_isStationary | 5 |
| `New.Data.divisibilityError_eq_zero` | New.Reduction.ShortAndEnough | New.Data.exists_err_gaugeLe_compositeLift | 9 |
| `New.DiscreteSeries.IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` | New.Appendix.DiscreteSeries.PositionGroup | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 10 |
| `New.Data.isDiscreteSeriesBessel_filling_besselSystem` | New.Spanning.Bessel.FillingData | ベッセルの系 | 19 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 24 |
| `New.Filling.linkSecondMoment_le_of_le_meetNorm` | New.Spanning.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 24 |
| `New.Filling.sum_termSize_mul_not_inSameLinkClass_le` | New.Spanning.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 24 |
| `New.Data.exists_hasNormalForm_resolutionForms` | New.Derivatives.Sharpness.Cases | New.Parameters.exists_hasNormalForm | 25 |
| `New.DiscreteSeries.IsSteep.exists_stationary_point` | New.Spanning.Bessel.LargeFunction | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 26 |
| `New.DiscreteSeries.IsSteep.exists_stationary_point` | New.Spanning.Bessel.LargeFunction | New.DiscreteSeries.IsSteep.exists_isStationary | 26 |
| `New.Filling.sum_termSize_mul_inSameLinkClass_le` | New.Spanning.RemainingTerms.Sum | New.Filling.sum_termSize_mul_le | 27 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` | New.Spanning.RemainingTerms.Gain | New.Filling.nonempty_linkSplitting | 28 |
| `New.Parameters.exists_hasNormalForm_jetSeries` | New.Derivatives.Vacuum.Divisibility | New.Parameters.exists_hasNormalForm | 28 |
| `New.Floors.IsCutBessel.formConst_mul_lintegral_le` | New.Spanning.Frames.RealShells | New.Floors.Gauge.lintegral_le_of_shells | 29 |
| `New.Data.filling_fits` | New.Spanning.Unfolding.FillingAdmissible | ベッセルの系 | 30 |
| `New.Filling.torsionIndex_mul_discriminant_commonPart_le` | New.Spanning.RemainingTerms.Gain | New.Filling.nonempty_linkSplitting | 30 |
| `New.Filling.enorm_amplitudeSum_sq_le` | New.Spanning.RemainingTerms.Sum | New.Filling.enorm_amplitudeSum_mul_le | 35 |
| `New.Filling.secondMoment_fixer_isOpenElement_le` | New.Spanning.Unfolding.MomentBounds | New.Filling.sqrt_secondMoment_compl_besselS_le | 35 |
| `New.Filling.secondMoment_fixer_univ_le` | New.Spanning.Unfolding.MomentBounds | New.Filling.sqrt_secondMoment_compl_besselS_le | 36 |
| `New.Filling.secondMoment_compl_besselS_le` | New.Spanning.Unfolding.SquareExpansion | New.Filling.sqrt_secondMoment_compl_besselS_le | 39 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` | New.Spanning.Frames.FiniteShells | New.Floors.Gauge.lintegral_le_of_shells | 41 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 45 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.Spanning.SecondMoment.SpanningTheorem | New.Data.instIsAdmissibleEFilling | 47 |


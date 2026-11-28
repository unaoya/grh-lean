# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 17293 | 25188 | 62219 |
| 証明 | 22430 | 35296 | 71301 |
| 定義の中の証明 | 489 | 681 | 2204 |
| 存在を構成に | 67 | 53 | 108 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `Data.N` | New.Seesaw.IndexTypes | `Data.exists_prime_window` | New.Data.AdmissibleData | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.hasLogBound_mul` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.instHasLogBoundHPowRealNatHMulCast` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.instHasLogBoundHPowRealNatOfNatS` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.instHasLogBoundLogBLog` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.instHasLogBoundOfNatRealIteEqBoolTrue` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.le_of_hasLogBound` | New.Data.Magnitudes | 60 |  |
| `Data.N` | New.Seesaw.IndexTypes | `Data.logLevelTarget_mem_Icc` | New.Seesaw.IndexTypes | 60 |  |
| `Data.spaceY` | New.Trace.GoodIdempotent | `Data.exists_spaceY` | New.Trace.GoodIdempotent | 52 |  |
| `Data.ω` | New.Seesaw.IndexTypes | `Data.exists_residue_char_of_order` | New.Seesaw.IndexTypes | 13 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.gridSigns_eq_one` | New.Exchange.GridParameters | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.hasGap_gridParam` | New.Exchange.GridParameters | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.hasLogBound_natCast` | New.Data.Magnitudes | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | New.Data.Magnitudes | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.instNumberFieldE` | New.Data.AdmissibleData | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `Data.nat_le_of_hasLogBound` | New.Data.Magnitudes | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `HCParam.HasGap.neg` | Lib.DiscreteSeries.Rigidity.CasimirBound | 9 |  |
| `Data.endWeightData` | New.Exchange.GridMove | `exists_isHCParam_of_le` | New.Rows.MemberKernels | 9 |  |
| `Data.filling` | New.Filling.FillingData | `Data.exists_besselSystem` | New.Filling.FillingData | 9 | ベッセルの系 |
| `Data.auxLift` | New.Selmer.FitTwists | `Data.exists_theta_to_principalForms` | New.Selmer.FitTwists | 7 |  |
| `Filling.classCutoff` | New.Filling.Setup | `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 7 |  |
| `Filling.classCutoff` | New.Filling.Setup | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 7 |  |
| `Filling.classCutoff` | New.Filling.Setup | `Filling.exists_cutoff_classUnip` | New.Filling.Setup | 7 |  |
| `IsSplitLevel.fourierOp` | New.Seesaw.NamesAtSplitLevel | `IsSplitLevel.exists_GL_last_col_and_row` | New.Seesaw.NamesAtSplitLevel | 7 |  |
| `Parameters.vacuumScale` | New.Curve.IntegralVacuum | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 7 |  |
| `Parameters.vacuumScale` | New.Curve.IntegralVacuum | `Parameters.exists_isJetConjugate_generator` | New.Curve.ConjugateGenerator | 7 |  |
| `Parameters.vacuumScale` | New.Curve.IntegralVacuum | `Parameters.instNumberFieldE` | New.Data.Different | 7 |  |
| `Parameters.vacuumScale` | New.Curve.IntegralVacuum | `instIsStdStdSpace` | Lib.Weil.Construction.DataProduct | 7 |  |
| `Data.π` | New.Seesaw.IndexTypes | `Data.exists_pi_mul_star` | New.Seesaw.IndexTypes | 6 |  |
| `Parameters.c` | New.Data.AdmissibleData | `Parameters.exists_isJetConjugate_generator` | New.Curve.ConjugateGenerator | 6 |  |
| `Data.gridDiagEquiv` | New.Exchange.GridParameters | `Data.card_gridIndex` | New.Exchange.GridParameters | 5 |  |
| `Data.gridDiagEquiv` | New.Exchange.GridParameters | `Data.card_neg_gridSigns` | New.Exchange.GridParameters | 5 |  |
| `Data.gridDiagEquiv` | New.Exchange.GridParameters | `Data.t_odd` | New.Data.Magnitudes | 5 |  |
| `Data.gridDiagEquiv` | New.Exchange.GridParameters | `exists_equiv_of_card_neg` | Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs | 5 |  |
| `Data.gridDiagEquiv` | New.Exchange.GridParameters | `negCount_sumElim` | Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs | 5 |  |
| `Lift.KummerChart.JumpLattice.coordRetract` | New.Lift.ExponentLattices | `Lift.KummerChart.JumpLattice.exists_coordRetract` | New.Lift.ExponentLattices | 5 |  |
| `Parameters.periodFactor` | New.Curve.PeriodDefs | `CMLattice.chowla_selberg` | Lib.CM.FormalGroup.FormalHeight | 5 |  |
| `Parameters.periodFactor` | New.Curve.PeriodDefs | `Parameters.instHeegD` | New.Data.Different | 5 |  |
| `Parameters.ϖ` | New.Data.Different | `Parameters.exists_unit_mul_relDifferentGen_real` | New.Data.Different | 5 |  |
| `zeroTermFin` | New.Seesaw.EdgePair | `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 5 |  |
| `zeroTermFin` | New.Seesaw.EdgePair | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 5 |  |
| `zeroTermFin` | New.Seesaw.EdgePair | `Space.Splitting.exists_isAdapted_and_frame_eq` | Lib.Weil.MixedModel.ZeroTerm | 5 |  |
| `pointForm` | New.Rows.MemberKernels | `exists_reduceAt_mul_incl_eq` | New.Rows.MemberKernels | 4 |  |
| `Data.centralGen` | New.Columns.ChainValuation | `Data.exists_centralGen` | New.Columns.ChainValuation | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `Parameters.cycloConductor_mem_different` | New.Data.Different | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `Parameters.instHeegD` | New.Data.Different | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `Parameters.instNeZeroNatN₀` | New.Data.Different | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `Parameters.instNeZeroNatTowerDeg` | New.Data.Different | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight` | Lib.General.NumberTheory.QuadField | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `QuadField.instNeZeroNat` | Lib.General.NumberTheory.QuadField | 3 |  |
| `Data.shortRows` | New.Rows.LineCoordinates | `Space.exists_short_basis_stdSpace` | Lib.Adelic.Transference.MassBasic | 3 |  |
| `Parameters.cmCurve` | New.Curve.PeriodDefs | `Parameters.instHeegD` | New.Data.Different | 2 |  |
| `Parameters.cmCurve` | New.Curve.PeriodDefs | `QuadField.exists_latticeModule_eq_scaledIdeal` | Lib.CM.Sigma.CurveTheta | 2 |  |
| `Parameters.Ω₀` | New.Curve.PeriodDefs | `Parameters.cmCurve` | New.Curve.PeriodDefs | 2 |  |
| `Parameters.Ω₀` | New.Curve.PeriodDefs | `Parameters.instHeegD` | New.Data.Different | 2 |  |
| `Parameters.Ω₀` | New.Curve.PeriodDefs | `QuadField.exists_latticeModule_eq_scaledIdeal` | Lib.CM.Sigma.CurveTheta | 2 |  |
| `lineScale` | New.Rows.ComparisonForms | `Data.lineMultiplier_integral_and_small` | New.Rows.LineArithmetic | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionLocal | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.Places | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `IsPlaceOver.valuation_natCast_lt_one_iff` | Lib.ClassField.Places.Places | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `ThePrime.toFact` | Lib.General.Algebra.AdicRingHomExt | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `exists_comap_intQpBar_eq` | Lib.ClassField.Places.DecompositionLocal | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `exists_inducesPlace` | Lib.ClassField.Places.PadicDecomposition | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 2 |  |
| `localChart` | New.Selmer.DeterminantBound | `instIsProGaloisAlgEquivOfIsGalois` | Lib.ClassField.Places.ProfiniteGalois | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Data.algebraMap_mem_cycloField` | New.Selmer.LevelPlacesChosen | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Data.instIsCMFieldE` | New.Data.AdmissibleData | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Data.instNumberFieldE` | New.Data.AdmissibleData | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Parameters.instHeegD` | New.Data.Different | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Parameters.instNeZeroNatN₀` | New.Data.Different | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `Parameters.instNeZeroNatTowerDeg` | New.Data.Different | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight` | Lib.General.NumberTheory.QuadField | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `QuadField.instNeZeroNat` | Lib.General.NumberTheory.QuadField | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `ThePrime.toFact` | Lib.General.Algebra.AdicRingHomExt | 2 |  |
| `rowBudget` | New.Selmer.RibetElement | `exists_length_shaOdd_le` | Lib.Cyclotomic.OddSha.OddShaBound | 2 |  |
| `Data.muFlat` | New.Seesaw.IndexTypes | `Data.exists_char_hasWeight` | New.Seesaw.IndexTypes | 1 |  |
| `Data.muFlat` | New.Seesaw.IndexTypes | `Data.instNumberFieldE` | New.Data.AdmissibleData | 1 |  |
| `Data.χ` | New.Seesaw.IndexTypes | `Data.exists_char_hasWeight` | New.Seesaw.IndexTypes | 1 |  |
| `Data.χ` | New.Seesaw.IndexTypes | `Data.instNumberFieldE` | New.Data.AdmissibleData | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.Fits.isBessel` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.Fits.isIdempotentKernel` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.Fits.measurable_cutBessel` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.Fits.tsum_cutBessel_classUnip` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.Fits.tsum_cutBessel_le` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.IsBessel.kernel_fix` | New.DiscreteSeries.BesselExistence | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG` | New.Filling.Setup | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `Space.exists_form_eq_tsum` | Lib.Adelic.CuspForms.ReproducingKernel | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instBorelSpaceG` | Lib.Adelic.Unitary.SpaceDefs | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instContinuousAddComplex_lib` | Lib.Shimura.Uniformisation.LieExponential | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume` | Lib.DiscreteSeries.Haar.CompactDualMeasure | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instIsHermInvolutionSignMatrix` | Lib.DiscreteSeries.Haar.UnitaryNorm | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instIsTopologicalGroupGf` | Lib.Adelic.Unitary.SpaceDefs | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instSecondCountableTopologyComplex_lib` | Lib.General.LinearAlgebra.Base | 1 |  |
| `Filling.Fits.poincareMap` | New.Filling.PoincareSeries | `instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU` | Lib.DiscreteSeries.FlenstedJensen.PsiBasic | 1 |  |
| `Filling.Fits.weylBesselEquiv` | New.Filling.ColumnCoords | `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 1 |  |
| `Filling.Fits.weylBesselEquiv` | New.Filling.ColumnCoords | `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 1 |  |
| `Filling.Fits.weylBesselEquiv` | New.Filling.ColumnCoords | `Filling.Fits.isBessel` | New.Filling.PoincareSeries | 1 |  |
| `Filling.Fits.weylBesselEquiv` | New.Filling.ColumnCoords | `Filling.IsBessel.equiv_schur` | New.DiscreteSeries.BesselExistence | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure` | New.RealPlace.LevelGauge | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `Level.isMulRightInvariant_groupMeasure` | New.RealPlace.LevelGauge | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `Place.toIsTopologicalRing` | Lib.General.Measure.Place | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `Place.toPolishSpace` | Lib.General.Measure.Place | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `U.borelSpace` | Lib.General.Groups.ValuationPair | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `exists_eq_smul_haar` | Lib.Adelic.QuotientMeasure.Unimodular | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume` | Lib.DiscreteSeries.Haar.CompactDualMeasure | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instIsHermUnitComplexBesselIndexJ₁` | Lib.DiscreteSeries.Bessel.UnipotentCoords | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume` | Lib.DiscreteSeries.Haar.HaarMass | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU` | Lib.Adelic.Adeles.AdditiveCharDefs | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instPolishSpaceMatrixOfCountable_lib` | Lib.General.Groups.ValuationPair | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instPolishSpaceUnits_lib` | Lib.General.Groups.ValuationPair | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv` | Lib.DiscreteSeries.Bruhat.BigCell | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure` | Lib.DiscreteSeries.Bruhat.BigCell | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `instSecondCountableTopologySubtypeMem_new` | Lib.Adelic.QuotientMeasure.Unimodular | 1 |  |
| `RealPlaceSizes.haarRatio` | New.RealPlace.ComplexGauge | `isHermInvolution_J₁` | Lib.DiscreteSeries.Bessel.UnipotentCoords | 1 |  |
| `localSection` | New.Exchange.BlockPartners | `exists_common_coset_reps` | New.Exchange.BlockPartners | 1 |  |
| `Data.branching` | New.Columns.ColumnDefs | `Data.instNumberFieldE` | New.Data.AdmissibleData | 0 |  |
| `Data.branching` | New.Columns.ColumnDefs | `exists_branching_matrix` | Lib.GLn.Branching.Branching | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `Data.gridDiagEquiv_spec` | New.Exchange.GridParameters | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `Data.gridParam_interlace` | New.Exchange.GridParameters | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `Data.gridSigns_eq_one` | New.Exchange.GridParameters | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `Data.instNonemptyGridIndex` | New.Exchange.GridParameters | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `Data.instNumberFieldE` | New.Data.AdmissibleData | 0 |  |
| `Data.endBranching` | New.Exchange.GridMove | `exists_branching_pairing` | New.Seesaw.PairTensorData | 0 |  |
| `Data.scaledInclusion` | New.Endgame.ShortAndEnough | `Data.seesaw` | New.Seesaw.SeesawTheorem | 0 | シーソー恒等式 |

Lib の定義の分：148 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`star_inequality` が直接使う枝（主な枝）：C：整な形式は長い（`Data.integral_forms_long`）、A＋B をまとめた定理（枝の中身はほぼ A）（`Data.exists_family_covolumeSq_le`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：C／A＋B をまとめた定理（枝の中身はほぼ A）

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| filling | ○○ | ○○ | ○○ | ×○ |
| シーソー恒等式 | ○○ | ×○ | ×○ | ×○ |
| ベッセルの系 | ○○ | ○○ | ○○ | ×○ |
| 交換恒等式 | ○○ | ○○ | ○○ | ○○ |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 3018。枝：C：整な形式は長い 794、filling 309、A＋B をまとめた定理（枝の中身はほぼ A） 256、シーソー恒等式 109、ベッセルの系 59、交換恒等式 42、`IsTwoFactor.laplace_method` 20。枝の外（共有と小さい枝）：1428

**存在を除く**：New の宣言 3008。枝：C：整な形式は長い 788、A＋B をまとめた定理（枝の中身はほぼ A） 378、filling 309、ベッセルの系 59、交換恒等式 42、`IsTwoFactor.laplace_method` 20。枝の外（共有と小さい枝）：1411

**定義の中の定理を除く**：New の宣言 2994。枝：C：整な形式は長い 791、A＋B をまとめた定理（枝の中身はほぼ A） 382、filling 312、ベッセルの系 56、交換恒等式 42、`IsTwoFactor.laplace_method` 20、`le_lintegral_of_gramSection` 10。枝の外（共有と小さい枝）：1380

**仮に整理の案 2 も**：New の宣言 2994。枝：A＋B をまとめた定理（枝の中身はほぼ A） 1212、C：整な形式は長い 791、交換恒等式 42、`IsTwoFactor.laplace_method` 20。枝の外（共有と小さい枝）：928

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `Data.instIsAdmissibleEFilling` | New.Filling.FillingAdmissible | ベッセルの系 | 9 |
| `Data.finrank_rows_ne_zero` | New.Filling.FillingTheorem | filling | 18 |
| `Data.filling_fits` | New.Seesaw.BesselGeneric | ベッセルの系 | 27 |
| `one_square` | New.Exchange.OneSquare | 交換恒等式 | 27 |
| `explicit_matching` | New.Rows.Carrier | 交換恒等式 | 33 |
| `Data.enough_forms` | New.Endgame.ShortAndEnough | filling | 42 |
| `Data.enough_forms` | New.Endgame.ShortAndEnough | シーソー恒等式 | 42 |
| `Data.isGeneric_unfoldStage` | New.Seesaw.UnfoldingStages | ベッセルの系 | 43 |
| `Data.ramifiedColumns_fill_rows` | New.Filling.FillingTheorem | ベッセルの系 | 52 |
| `Data.short_forms` | New.Endgame.ShortAndEnough | シーソー恒等式 | 63 |


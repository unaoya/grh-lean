# 枝の形と、ファイル・フォルダへの配置

生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。

## 1. 枝の形（一本道を縮めた支配木）

枝の頂点から支配木を下る。支配する宣言が 5 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。

### C：`Data.integral_forms_long`（793）

- `Data.integral_forms_long` ［793］ ｛Endgame.LongForms｝
  - `exists_isFitFamily` ［394］ ｛Selmer.FitTwistsExist｝
    - `denominatorLe_rowBudget` ［236］ ｛Selmer.DenominatorBound｝
      - `ribet_columns` ［193］ ｛Selmer.RibetElement｝
        - `sum_blockLoss_le` → `block_defect_le_at_place` ［170］ ｛Selmer.RibetElement、Selmer.OnePlaceDefect｝
          - `crystalline_defect_le` ［21］ ｛Selmer.CrystallineBound｝
            - `Lift.KummerChart.few_low_jumps` → `Lift.KummerChart.PairingSide.exists_scaledCupBounds_few_low_jumps` → `Lift.KummerChart.PairingSide.exists_relLength_deepConstants_le` ［9］ ｛Lift.ExponentTheorems、Lift.FewLowJumps ×2｝
              - （小さい子 4、計 5 宣言）
            - `Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_cut_windows` ［9］ ｛Lift.SparseThickLetters｝
              - （小さい子 4、計 8 宣言）
            - （小さい子 2、計 2 宣言）
          - `Lift.tame_types_exponent` ［18］ ｛Lift.ExponentTheorems｝
            - `Lift.TameChart.killsCokernel_of_isKilledBy` ［8］ ｛Lift.SparseThickLetters｝
              - （小さい子 6、計 7 宣言）
            - （小さい子 9、計 9 宣言）
          - `Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_points_at_cuts` ［15］ ｛Lift.LongGap｝
            - `Lift.KummerChart.PairingSide.SidePairing.isSafe_of_exponents` ［6］ ｛Lift.LongGap｝
              - （小さい子 4、計 5 宣言）
            - （小さい子 6、計 8 宣言）
          - （小さい子 105、計 111 宣言）
        - `ribet_first_order` ［6］ ｛Selmer.RibetFirstOrder｝
          - （小さい子 2、計 5 宣言）
        - （小さい子 13、計 16 宣言）
      - `exists_isPrimeTriangle` ［12］ ｛Selmer.TrianglePrimes｝
        - （小さい子 11、計 11 宣言）
      - `BaseLevel.exists_diagOp_mem_ellIntegralForms` → `BaseLevel.exists_tie` ［9］ ｛Patching.OnePrimeTie ×2｝
        - （小さい子 5、計 6 宣言）
      - （小さい子 19、計 21 宣言）
    - `exists_mFoldTwist_selmerLengthLe` ［66］ ｛Selmer.TwistForRows｝
      - `exists_anticyclotomic_twist` ［45］ ｛Selmer.TwistTheorem｝
        - `exists_isPencil` ［8］ ｛Selmer.TwistTheorem｝
          - （小さい子 5、計 7 宣言）
        - （小さい子 34、計 36 宣言）
      - `exists_isFamily` → `Data.Pair.exists_isIntegralMeasure` ［8］ ｛Selmer.ValueFamilies ×2｝
        - （小さい子 6、計 6 宣言）
      - （小さい子 9、計 12 宣言）
    - （小さい子 86、計 91 宣言）
  - `Data.heightLe_volume_ratio_sq` → `Data.heightLe_liftVolume_ratio` ［208］ ｛Endgame.LongForms、Rows.LiftVolumeHeight｝
    - `exists_comparison_forms` ［132］ ｛Rows.ComparisonForms｝
      - `Data.eq_zero_of_integral_fNatural_tableTheta` ［17］ ｛Rows.Separation｝
        - `Data.exists_fNatural_approx` ［9］ ｛Rows.NaturalFormNear｝
          - （小さい子 6、計 8 宣言）
        - （小さい子 7、計 7 宣言）
      - `inner_adjoint_comparisonForm` ［6］ ｛Rows.ComparisonForms｝
        - （小さい子 2、計 5 宣言）
      - `Data.cosetKernelSum_eq_fNatural` ［5］ ｛Rows.Separation｝
        - （小さい子 3、計 4 宣言）
      - `tableTheta_adjoint_eq_zero` ［5］ ｛Rows.ComparisonForms｝
        - （小さい子 3、計 4 宣言）
      - `lineScale` ［5］ ｛Rows.ComparisonForms｝
        - （小さい子 1、計 4 宣言）
      - `glueLattice` ［5］ ｛Rows.ComparisonForms｝
        - （小さい子 1、計 4 宣言）
      - （小さい子 82、計 88 宣言）
    - `Data.heightLe_inv_heckeValueProd_div` → `Data.heightLe_inv_ratio` ［31］ ｛Rows.HeckeValueHeight ×2｝
      - `Data.exists_test_form_inner_kernelForm` ［7］ ｛Rows.HeckeValueHeight｝
        - （小さい子 6、計 6 宣言）
      - `Data.depth_indicator_jet` ［6］ ｛Rows.GluedFormTheta｝
        - （小さい子 5、計 5 宣言）
      - （小さい子 14、計 16 宣言）
    - `stdClassSum_period_eq_zero` → `descentsVanish_hypSum` ［10］ ｛Rows.MemberOrthogonality ×2｝
      - （小さい子 2、計 6 宣言）
    - （小さい子 31、計 33 宣言）
  - `Data.heightLe_volume_rows` → `Data.crude_rows` ［110］ ｛Endgame.LongForms、Exchange.CrudeRows｝
    - `Data.exists_isTidy_integral_eq_gridPeriod` ［19］ ｛Exchange.CrudeRows｝
      - `Data.exists_isTidy_diagonalPeriodForm_eq` ［8］ ｛Exchange.GridFirstColumns｝
        - （小さい子 6、計 7 宣言）
      - （小さい子 7、計 10 宣言）
    - `Data.gridPeriod_climb` → `Data.hasRoute_succ` ［15］ ｛Exchange.CrudeRows ×2｝
      - `Data.IsTidy.exists_square_move` ［8］ ｛Exchange.GridMove｝
        - （小さい子 5、計 7 宣言）
      - （小さい子 4、計 4 宣言）
    - （小さい子 68、計 72 宣言）
  - `Data.volume_iota_eq_prod_liftVolume` ［6］ ｛Rows.RowVolume｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 72、計 74 宣言）

### filling：`Data.ramifiedColumns_fill_rows`（309）

- `Data.ramifiedColumns_fill_rows` ［309］ ｛Filling.FillingTheorem｝
  - `Filling.Fits.exists_translate_finrank_comap_le` ［299］ ｛Filling.Moments｝
    - `Filling.energy_le_of_linkEnergy_le` ［148］ ｛Filling.CrudeEnergy｝
      - `Filling.energy_le_of_level_pairs` ［123］ ｛Filling.CrudeEnergy｝
        - `Filling.enorm_amplitudeSum_le_classSize` ［40］ ｛Filling.BlockBound｝
          - `Filling.enorm_amplitudeSum_le_classSize_top` → `BesselSystem.open_cell` ［13］ ｛Filling.BlockBound、RealPlace.OpenCellBound｝
            - （小さい子 7、計 8 宣言）
          - `Filling.tsum_amplitudeAbs_class_le` → `Filling.tsum_schurIntegral_le` ［10］ ｛Filling.ThinClasses ×2｝
            - （小さい子 8、計 8 宣言）
          - （小さい子 15、計 16 宣言）
        - `Filling.sum_pairWeight_le` ［10］ ｛Filling.BlockBound｝
          - （小さい子 6、計 9 宣言）
        - `Filling.exists_link_split_le_classGauge` ［10］ ｛Filling.LinkPairing｝
          - `Filling.minorNorm_sq_le_linkDiscSq_mul` ［5］ ｛Filling.LinkPairing｝
            - （小さい子 2、計 4 宣言）
          - （小さい子 4、計 4 宣言）
        - （小さい子 59、計 62 宣言）
      - （小さい子 22、計 24 宣言）
    - `Filling.sum_le_of_positive_type` → `Filling.energy_fixingSet_le` ［57］ ｛Filling.Moments ×2｝
      - `Filling.sieve` ［15］ ｛Filling.GlobalSieve｝
        - （小さい子 10、計 14 宣言）
      - `Filling.IsFillingLevel.sum_blocks_le_topKernel` → `Filling.IsFillingLevel.siegel_sum_le_lintegral_quadric` ［10］ ｛Filling.FiniteSystem ×2｝
        - （小さい子 5、計 5 宣言）
      - `Filling.IsFillingLevel.exists_finite_sieveSystem` ［7］ ｛Filling.FiniteSystem｝
        - （小さい子 5、計 6 宣言）
      - （小さい子 20、計 21 宣言）
    - （小さい子 85、計 93 宣言）
  - （小さい子 9、計 9 宣言）

### A＋B：`Data.exists_family_covolumeSq_le`（256）

- `Data.exists_family_covolumeSq_le` → `Data.short_forms` ［256］ ｛Endgame.LongForms、Endgame.ShortAndEnough｝
  - `Data.exists_indexDvd_Bmu_divisible` ［224］ ｛Columns.LocalStatement｝
    - `Data.IsMarked.hasType_prod_markOperator_pow` → `Data.IsMarked.hasType_markOperator` ［101］ ｛Columns.LocalStatement、Columns.MarkedPrimeType｝
      - `Columns.hasType_markOperator` ［90］ ｛Columns.TwistedHeckeType｝
        - `TwistingData.hasType_twisted_hecke` ［79］ ｛TwistedHecke.ElementaryDivisors｝
          - `TwistingData.exists_projector` ［17］ ｛TwistedHecke.ElementaryDivisors｝
            - （小さい子 14、計 16 宣言）
          - `TwistingData.index_mul_finrank_excessCond_le` ［15］ ｛TwistedHecke.Counting｝
            - （小さい子 12、計 14 宣言）
          - （小さい子 43、計 46 宣言）
        - （小さい子 10、計 10 宣言）
      - （小さい子 7、計 7 宣言）
    - `Data.gaugeLe_Bmu_at_N` ［26］ ｛Columns.TwistedHeckeType｝
      - `Data.chain₂_pairTranslates_eq_smul_chain` ［18］ ｛Columns.TwistedHeckeType｝
        - `IsSplitLevel.compUpTo_pairs_eq_smul` ［7］ ｛Seesaw.NamesAtSplitLevel｝
          - （小さい子 4、計 6 宣言）
        - （小さい子 9、計 10 宣言）
      - （小さい子 7、計 7 宣言）
    - `Data.IsGoodDatum.gaugeLe_markOperator_pow` → `Data.IsGoodDatum.exists_move_markOperator` ［8］ ｛Columns.LocalStatement ×2｝
      - （小さい子 3、計 5 宣言）
    - `Data.exists_indexDvd_fourierOp_pow` ［5］ ｛Seesaw.LiftCharacters｝
      - （小さい子 2、計 4 宣言）
    - （小さい子 79、計 83 宣言）
  - （小さい子 24、計 27 宣言）

### シーソー：`Data.seesaw`（109）

- `Data.seesaw` ［109］ ｛Seesaw.SeesawTheorem｝
  - `Data.exists_isAdmissibleComb_unfolding` ［29］ ｛Seesaw.SeesawTheorem｝
    - `Data.exists_stage_cut` ［23］ ｛Seesaw.SeesawTheorem｝
      - `Data.hasNearLines_of_unfoldStage_ne_zero` ［5］ ｛Seesaw.UnfoldingStages｝
        - （小さい子 4、計 4 宣言）
      - （小さい子 17、計 17 宣言）
    - （小さい子 4、計 5 宣言）
  - `Data.exists_isAdmissibleComb_reducedVacuum` ［13］ ｛Seesaw.GoodDatumExists｝
    - `Data.isAdmissibleEval_pairEvalY` ［6］ ｛Seesaw.GoodDatumExists｝
      - （小さい子 2、計 5 宣言）
    - （小さい子 6、計 6 宣言）
  - `Data.unfoldStage_even` ［5］ ｛Seesaw.UnfoldingStages｝
    - （小さい子 2、計 4 宣言）
  - `ArrowPair.zeroTerm_splitting_tripleWeil` ［5］ ｛Seesaw.EdgePair｝
    - （小さい子 4、計 4 宣言）
  - （小さい子 49、計 56 宣言）

### ベッセル：`Data.exists_besselSystem`（59）

- `Data.exists_besselSystem` ［59］ ｛Filling.FillingData｝
  - `hasBandLimits_of_isCutBessel` ［33］ ｛RealPlace.BandLimits｝
    - （小さい子 26、計 32 宣言）
  - （小さい子 19、計 25 宣言）

### 交換：`exchange_theorem`（42）

- `exchange_theorem` ［42］ ｛Exchange.ExchangeTheorem｝
  - `exists_stdExchange_removing_planes` ［6］ ｛Exchange.EqualRankValue｝
    - （小さい子 2、計 5 宣言）
  - `stdExchange_of_periods` ［6］ ｛Exchange.LowRankIdentity｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 21、計 29 宣言）

### ラプラス：`IsTwoFactor.laplace_method`（20）

- `IsTwoFactor.laplace_method` ［20］ ｛DiscreteSeries.RestrictionLemma｝
  - `IsTwoFactor.exists_near_one` ［8］ ｛DiscreteSeries.TwoFactorSetup｝
    - （小さい子 7、計 7 宣言）
  - `dsCoeff_gaussian_shape` ［6］ ｛DiscreteSeries.GaussianShape｝
    - （小さい子 4、計 5 宣言）
  - （小さい子 5、計 5 宣言）

## 2. ファイルごとの、枝への配置

そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。

| ファイル | 宣言 | 純度 | 主な枝 | C | filling | A＋B | シーソー | ベッセル | 交換 | ラプラス | 共有 | 骨格より上 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Columns.ChainValuation` | 36 | 61% | 共有 | 5 |  | 9 |  |  |  |  | 22 |  |
| `Columns.ColumnDefs` | 18 | 94% | 共有 |  |  | 1 |  |  |  |  | 17 |  |
| `Columns.JetExponentBound` | 26 | 100% | A＋B |  |  | 26 |  |  |  |  |  |  |
| `Columns.LocalStatement` | 12 | 100% | A＋B |  |  | 12 |  |  |  |  |  |  |
| `Columns.MarkedPrimeType` | 1 | 100% | A＋B |  |  | 1 |  |  |  |  |  |  |
| `Columns.SizeEstimates` | 10 | 50% | 共有 |  |  | 5 |  |  |  |  | 5 |  |
| `Columns.TwistedHeckeType` | 5 | 100% | A＋B |  |  | 5 |  |  |  |  |  |  |
| `Core.ClassCountBound` | 1 | 100% | 共有 |  |  |  |  |  |  |  | 1 |  |
| `Core.ModuleIndex` | 10 | 100% | A＋B |  |  | 10 |  |  |  |  |  |  |
| `Curve.ConjugateGenerator` | 3 | 67% | 共有 |  |  |  |  |  |  |  | 2 | 1 |
| `Curve.ConjugatesOfJets` | 12 | 92% | 共有 | 1 |  |  |  |  |  |  | 11 |  |
| `Curve.DepthPairs` | 6 | 67% | C | 4 |  |  |  |  |  |  | 2 |  |
| `Curve.FormalParameter` | 6 | 100% | 共有 |  |  |  |  |  |  |  | 6 |  |
| `Curve.FrameSections` | 7 | 86% | 骨格より上 |  |  |  |  |  |  |  | 1 | 6 |
| `Curve.IntegralVacuum` | 11 | 100% | 共有 |  |  |  |  |  |  |  | 11 |  |
| `Curve.JetDivisibility` | 2 | 100% | A＋B |  |  | 2 |  |  |  |  |  |  |
| `Curve.KatzDivisibility` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Curve.LiveSum` | 20 | 65% | A＋B |  |  | 13 |  |  |  |  | 7 |  |
| `Curve.PeriodDefs` | 7 | 100% | 骨格より上 |  |  |  |  |  |  |  |  | 7 |
| `Curve.ThetaProducts` | 5 | 100% | 共有 |  |  |  |  |  |  |  | 5 |  |
| `Curve.TightFrameExists` | 9 | 67% | 共有 |  |  |  |  |  |  |  | 6 | 3 |
| `Data.AdmissibleData` | 60 | 68% | 骨格より上 |  |  |  |  |  |  |  | 19 | 41 |
| `Data.ChosenPlaceLevels` | 19 | 95% | 共有 | 1 |  |  |  |  |  |  | 18 |  |
| `Data.DataExist` | 3 | 100% | 骨格より上 |  |  |  |  |  |  |  |  | 3 |
| `Data.Different` | 82 | 91% | 骨格より上 |  |  |  |  |  |  |  | 7 | 75 |
| `Data.Magnitudes` | 76 | 55% | 共有 |  |  | 1 |  |  |  |  | 42 | 33 |
| `Data.Weights` | 10 | 100% | 共有 |  |  |  |  |  |  |  | 10 |  |
| `Data.WeilDataOfE` | 31 | 68% | 共有 |  |  | 4 |  |  |  |  | 21 | 6 |
| `DiscreteSeries.BesselExistence` | 24 | 75% | ベッセル |  |  |  |  | 18 |  |  | 6 |  |
| `DiscreteSeries.GaussianShape` | 4 | 100% | ラプラス |  |  |  |  |  |  | 4 |  |  |
| `DiscreteSeries.MinorExpansion` | 2 | 100% | ラプラス |  |  |  |  |  |  | 2 |  |  |
| `DiscreteSeries.RestrictionLemma` | 3 | 67% | C | 2 |  |  |  |  |  | 1 |  |  |
| `DiscreteSeries.TwoFactorSetup` | 24 | 54% | ラプラス |  |  |  |  | 1 |  | 13 | 10 |  |
| `Endgame.LongForms` | 4 | 75% | C | 3 |  | 1 |  |  |  |  |  |  |
| `Endgame.OneSidedCriterion` | 3 | 100% | 骨格より上 |  |  |  |  |  |  |  |  | 3 |
| `Endgame.PrimeError` | 9 | 100% | 骨格より上 |  |  |  |  |  |  |  |  | 9 |
| `Endgame.ShortAndEnough` | 13 | 38% | 共有 |  |  | 5 |  |  |  |  | 5 | 3 |
| `Exchange.AlgebraicPartConjugates` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Exchange.AlgebraicPartDefs` | 43 | 67% | 共有 | 14 |  |  |  |  |  |  | 29 |  |
| `Exchange.BlockPartners` | 9 | 89% | 交換 |  |  |  |  |  | 8 |  | 1 |  |
| `Exchange.ChainNorms` | 3 | 67% | 共有 | 1 |  |  |  |  |  |  | 2 |  |
| `Exchange.CharacterLiftNorm` | 13 | 85% | 共有 | 2 |  |  |  |  |  |  | 11 |  |
| `Exchange.CostOfSquares` | 7 | 100% | 共有 |  |  |  |  |  |  |  | 7 |  |
| `Exchange.CrudeModularData` | 26 | 54% | A＋B | 3 |  | 14 |  |  |  |  | 9 |  |
| `Exchange.CrudeRows` | 7 | 100% | C | 7 |  |  |  |  |  |  |  |  |
| `Exchange.DeterminantVectors` | 7 | 100% | 交換 |  |  |  |  |  | 7 |  |  |  |
| `Exchange.EqualRankValue` | 7 | 100% | 交換 |  |  |  |  |  | 7 |  |  |  |
| `Exchange.ExchangeDifference` | 2 | 100% | 交換 |  |  |  |  |  | 2 |  |  |  |
| `Exchange.ExchangeTheorem` | 1 | 100% | 交換 |  |  |  |  |  | 1 |  |  |  |
| `Exchange.GridFirstColumns` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |
| `Exchange.GridModuli` | 24 | 71% | C | 17 |  |  |  |  |  |  | 7 |  |
| `Exchange.GridMove` | 49 | 100% | C | 49 |  |  |  |  |  |  |  |  |
| `Exchange.GridParameters` | 31 | 90% | 共有 | 3 |  |  |  |  |  |  | 28 |  |
| `Exchange.LValueRatio` | 10 | 90% | 共有 | 1 |  |  |  |  |  |  | 9 |  |
| `Exchange.LowRankIdentity` | 7 | 100% | 交換 |  |  |  |  |  | 7 |  |  |  |
| `Exchange.NonnegativeVanishing` | 1 | 100% | 交換 |  |  |  |  |  | 1 |  |  |  |
| `Exchange.OneSquare` | 4 | 100% | 共有 |  |  |  |  |  |  |  | 4 |  |
| `Exchange.PartnersMatch` | 1 | 100% | 交換 |  |  |  |  |  | 1 |  |  |  |
| `Exchange.RealPair` | 3 | 100% | 交換 |  |  |  |  |  | 3 |  |  |  |
| `Exchange.RowLadder` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Exchange.RowsReached` | 4 | 100% | C | 4 |  |  |  |  |  |  |  |  |
| `Exchange.SquareLawFourier` | 25 | 60% | 共有 | 9 |  |  |  |  | 1 |  | 15 |  |
| `Exchange.StableSpaces` | 3 | 100% | 交換 |  |  |  |  |  | 3 |  |  |  |
| `Exchange.StandardCoefficients` | 1 | 100% | 交換 |  |  |  |  |  | 1 |  |  |  |
| `Exchange.SteepParameters` | 1 | 100% | 共有 |  |  |  |  |  |  |  | 1 |  |
| `Exchange.TriangleArrows` | 9 | 100% | 共有 |  |  |  |  |  |  |  | 9 |  |
| `Exchange.TriangleLevelExponent` | 18 | 72% | C | 13 |  |  |  |  |  |  | 5 |  |
| `Exchange.TriangleNorms` | 10 | 90% | 共有 | 1 |  |  |  |  |  |  | 9 |  |
| `Filling.AmplitudeSums` | 15 | 60% | filling |  | 9 |  |  |  |  |  | 6 |  |
| `Filling.BesselSystem` | 37 | 81% | 共有 |  | 5 |  |  | 2 |  |  | 30 |  |
| `Filling.BlockBound` | 7 | 100% | filling |  | 7 |  |  |  |  |  |  |  |
| `Filling.BoxPartition` | 54 | 80% | filling |  | 43 |  |  |  |  |  | 11 |  |
| `Filling.ColumnCoords` | 6 | 67% | シーソー |  |  |  | 4 |  |  |  | 2 |  |
| `Filling.CrudeBoundDefs` | 20 | 80% | filling |  | 16 |  |  |  |  |  | 4 |  |
| `Filling.CrudeEnergy` | 6 | 100% | filling |  | 6 |  |  |  |  |  |  |  |
| `Filling.DegreeBounds` | 4 | 75% | 共有 |  |  |  | 1 |  |  |  | 3 |  |
| `Filling.EichlerFlag` | 27 | 63% | filling |  | 17 |  |  |  |  |  | 10 |  |
| `Filling.FillingAdmissible` | 3 | 100% | 共有 |  |  |  |  |  |  |  | 3 |  |
| `Filling.FillingData` | 7 | 71% | 共有 | 1 |  |  |  | 1 |  |  | 5 |  |
| `Filling.FillingTheorem` | 3 | 67% | 共有 |  | 1 |  |  |  |  |  | 2 |  |
| `Filling.FiniteSystem` | 4 | 100% | filling |  | 4 |  |  |  |  |  |  |  |
| `Filling.FixedLines` | 3 | 100% | filling |  | 3 |  |  |  |  |  |  |  |
| `Filling.GlobalSieve` | 7 | 86% | filling |  | 6 |  |  |  |  |  | 1 |  |
| `Filling.GlobalToLocal` | 27 | 67% | 共有 |  | 9 |  |  |  |  |  | 18 |  |
| `Filling.GramLiouville` | 9 | 67% | filling |  | 6 |  |  |  |  |  | 3 |  |
| `Filling.LatticeChart` | 11 | 64% | 共有 |  | 4 |  |  |  |  |  | 7 |  |
| `Filling.LevelBridge` | 31 | 100% | 共有 |  |  |  |  |  |  |  | 31 |  |
| `Filling.LinkPairing` | 9 | 100% | filling |  | 9 |  |  |  |  |  |  |  |
| `Filling.Moments` | 6 | 100% | filling |  | 6 |  |  |  |  |  |  |  |
| `Filling.NearTerms` | 37 | 54% | filling |  | 20 |  |  |  |  |  | 17 |  |
| `Filling.PoincareSeries` | 26 | 92% | 共有 |  | 1 |  | 1 |  |  |  | 24 |  |
| `Filling.RowDimension` | 2 | 50% | C | 1 | 1 |  |  |  |  |  |  |  |
| `Filling.SchurTest` | 15 | 100% | filling |  | 15 |  |  |  |  |  |  |  |
| `Filling.Setup` | 134 | 80% | 共有 |  | 27 |  |  |  |  |  | 107 |  |
| `Filling.StableCells` | 13 | 85% | filling |  | 11 |  |  |  |  |  | 2 |  |
| `Filling.StandardLevel` | 21 | 52% | 共有 |  | 10 |  |  |  |  |  | 11 |  |
| `Filling.ThinClasses` | 3 | 100% | filling |  | 3 |  |  |  |  |  |  |  |
| `Filling.TopFloor` | 46 | 91% | filling |  | 42 |  |  |  |  |  | 4 |  |
| `Filling.UnipotentCovolume` | 1 | 100% | 共有 |  |  |  |  |  |  |  | 1 |  |
| `Forms.AuxiliaryPair` | 20 | 80% | 共有 | 4 |  |  |  |  |  |  | 16 |  |
| `GaloisRep.LabelUniqueness` | 2 | 100% | 共有 |  |  |  |  |  |  |  | 2 |  |
| `Heights.Heights` | 9 | 78% | 共有 | 2 |  |  |  |  |  |  | 7 |  |
| `Heights.OneDeterminant` | 9 | 44% | filling | 2 | 4 | 1 |  |  |  |  | 2 |  |
| `Lift.CokernelKillers` | 23 | 100% | C | 23 |  |  |  |  |  |  |  |  |
| `Lift.CupProductBound` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |
| `Lift.ExponentLattices` | 31 | 100% | C | 31 |  |  |  |  |  |  |  |  |
| `Lift.ExponentTheorems` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Lift.FewLowJumps` | 4 | 100% | C | 4 |  |  |  |  |  |  |  |  |
| `Lift.HodgeExpansion` | 20 | 100% | C | 20 |  |  |  |  |  |  |  |  |
| `Lift.LongGap` | 35 | 100% | C | 35 |  |  |  |  |  |  |  |  |
| `Lift.SparseThickLetters` | 21 | 100% | C | 21 |  |  |  |  |  |  |  |  |
| `Main` | 3 | 67% | 骨格より上 |  |  |  |  |  |  |  | 1 | 2 |
| `Patching.OnePrime` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Patching.OnePrimeTie` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `RealPlace.BandLimits` | 3 | 100% | ベッセル |  |  |  |  | 3 |  |  |  |  |
| `RealPlace.BesselCut` | 2 | 100% | ベッセル |  |  |  |  | 2 |  |  |  |  |
| `RealPlace.BesselOrthonormal` | 1 | 100% | filling |  | 1 |  |  |  |  |  |  |  |
| `RealPlace.CellNeighbourhood` | 9 | 78% | 共有 |  | 2 |  |  |  |  |  | 7 |  |
| `RealPlace.ComplexGauge` | 21 | 100% | ベッセル |  |  |  |  | 21 |  |  |  |  |
| `RealPlace.ComplexShells` | 10 | 100% | ベッセル |  |  |  |  | 10 |  |  |  |  |
| `RealPlace.FlatCharts` | 28 | 100% | 共有 |  |  |  |  |  |  |  | 28 |  |
| `RealPlace.FloorKernels` | 15 | 100% | 共有 |  |  |  |  |  |  |  | 15 |  |
| `RealPlace.FrameNorm` | 19 | 79% | 共有 |  | 3 |  |  | 1 |  |  | 15 |  |
| `RealPlace.GramSection` | 9 | 100% | 共有 |  |  |  |  |  |  |  | 9 |  |
| `RealPlace.GramSectionBounds` | 17 | 88% | 共有 |  | 2 |  |  |  |  |  | 15 |  |
| `RealPlace.LevelGauge` | 75 | 100% | 共有 |  |  |  |  |  |  |  | 75 |  |
| `RealPlace.LocalTheorem` | 35 | 100% | 共有 |  |  |  |  |  |  |  | 35 |  |
| `RealPlace.OpenCellBound` | 1 | 100% | filling |  | 1 |  |  |  |  |  |  |  |
| `RealPlace.Size` | 31 | 100% | 共有 |  |  |  |  |  |  |  | 31 |  |
| `RealPlace.SobolevCell` | 3 | 67% | filling |  | 2 |  |  |  |  |  | 1 |  |
| `RealPlace.VolumeKernel` | 12 | 100% | filling |  | 12 |  |  |  |  |  |  |  |
| `RealPlace.WeightPlancherel` | 9 | 100% | 共有 |  |  |  |  |  |  |  | 9 |  |
| `Rows.Carrier` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Rows.CartanIntegrality` | 3 | 100% | C | 3 |  |  |  |  |  |  |  |  |
| `Rows.ComparisonForms` | 17 | 100% | C | 17 |  |  |  |  |  |  |  |  |
| `Rows.GluedFormTheta` | 22 | 100% | C | 22 |  |  |  |  |  |  |  |  |
| `Rows.HeckeValueHeight` | 8 | 100% | C | 8 |  |  |  |  |  |  |  |  |
| `Rows.LiftVolumeHeight` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Rows.LineArithmetic` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Rows.LineCoordinates` | 39 | 95% | C | 37 |  |  |  |  |  |  | 2 |  |
| `Rows.MemberKernels` | 16 | 69% | C | 11 |  |  |  |  |  |  | 5 |  |
| `Rows.MemberOrthogonality` | 3 | 100% | C | 3 |  |  |  |  |  |  |  |  |
| `Rows.MonomialCoefficientVector` | 5 | 60% | 共有 | 2 |  |  |  |  |  |  | 3 |  |
| `Rows.NaturalFormNear` | 4 | 100% | C | 4 |  |  |  |  |  |  |  |  |
| `Rows.PartnerCut` | 4 | 100% | C | 4 |  |  |  |  |  |  |  |  |
| `Rows.RealMatching` | 9 | 100% | C | 9 |  |  |  |  |  |  |  |  |
| `Rows.RowVolume` | 8 | 88% | C | 7 |  |  |  |  |  |  | 1 |  |
| `Rows.SemiInvariantNorm` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Rows.Separation` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |
| `Rows.SparseThetaSum` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Rows.StackedDeterminants` | 71 | 56% | 共有 | 31 |  |  |  |  |  |  | 40 |  |
| `Seesaw.AdmissibleComb` | 12 | 75% | 共有 |  |  |  | 3 |  |  |  | 9 |  |
| `Seesaw.AdmissibleEvaluation` | 8 | 100% | シーソー |  |  |  | 8 |  |  |  |  |  |
| `Seesaw.BesselGeneric` | 7 | 57% | シーソー |  |  |  | 4 |  |  |  | 3 |  |
| `Seesaw.DoubleLiftValue` | 2 | 100% | シーソー |  |  |  | 2 |  |  |  |  |  |
| `Seesaw.EdgePair` | 34 | 100% | シーソー |  |  |  | 34 |  |  |  |  |  |
| `Seesaw.EqualLinesOrbit` | 14 | 100% | シーソー |  |  |  | 14 |  |  |  |  |  |
| `Seesaw.FramesForY` | 2 | 100% | 共有 |  |  |  |  |  |  |  | 2 |  |
| `Seesaw.GoodDatumExists` | 5 | 100% | シーソー |  |  |  | 5 |  |  |  |  |  |
| `Seesaw.GradingsOfY` | 33 | 79% | 共有 | 2 |  |  | 5 |  |  |  | 26 |  |
| `Seesaw.IndexTypes` | 92 | 99% | 共有 | 1 |  |  |  |  |  |  | 91 |  |
| `Seesaw.IntegralAsCosetSum` | 5 | 100% | シーソー |  |  |  | 5 |  |  |  |  |  |
| `Seesaw.IntegralAway` | 4 | 75% | 共有 |  |  |  | 1 |  |  |  | 3 |  |
| `Seesaw.LatticeAndTorsionDefs` | 10 | 100% | 共有 |  |  |  |  |  |  |  | 10 |  |
| `Seesaw.LiftCharacters` | 16 | 94% | A＋B |  |  | 15 |  |  |  |  | 1 |  |
| `Seesaw.LinesStep` | 2 | 100% | シーソー |  |  |  | 2 |  |  |  |  |  |
| `Seesaw.MovedVacuumComb` | 1 | 100% | シーソー |  |  |  | 1 |  |  |  |  |  |
| `Seesaw.NamesAtSplitLevel` | 69 | 51% | A＋B |  |  | 35 | 2 |  |  |  | 32 |  |
| `Seesaw.PairTensorData` | 29 | 62% | C | 18 |  |  | 5 |  |  |  | 6 |  |
| `Seesaw.SeesawTheorem` | 3 | 100% | シーソー |  |  |  | 3 |  |  |  |  |  |
| `Seesaw.StandardLatticeLevel` | 2 | 100% | シーソー |  |  |  | 2 |  |  |  |  |  |
| `Seesaw.UnfoldingStages` | 7 | 100% | シーソー |  |  |  | 7 |  |  |  |  |  |
| `Selmer.AptTupleDefs` | 32 | 100% | C | 32 |  |  |  |  |  |  |  |  |
| `Selmer.AptTuples` | 13 | 100% | C | 13 |  |  |  |  |  |  |  |  |
| `Selmer.BaseLevelOfLabel` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.BlocksAndCocycles` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.Corepresentable` | 51 | 100% | C | 51 |  |  |  |  |  |  |  |  |
| `Selmer.CrystallineBound` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.CrystallineRank` | 3 | 100% | C | 3 |  |  |  |  |  |  |  |  |
| `Selmer.DenominatorBound` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Selmer.DeterminantBound` | 22 | 100% | C | 22 |  |  |  |  |  |  |  |  |
| `Selmer.FitTwists` | 36 | 83% | 共有 | 6 |  |  |  |  |  |  | 30 |  |
| `Selmer.FitTwistsExist` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.HeckeStableSubspaces` | 7 | 100% | C | 7 |  |  |  |  |  |  |  |  |
| `Selmer.HeckeString` | 4 | 100% | C | 4 |  |  |  |  |  |  |  |  |
| `Selmer.LabelledColumns` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Selmer.LevelPlacesChosen` | 14 | 93% | C | 13 |  |  |  |  |  |  | 1 |  |
| `Selmer.LinePointPowers` | 3 | 100% | C | 3 |  |  |  |  |  |  |  |  |
| `Selmer.OnePlaceDefect` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.RankOneDenominator` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `Selmer.ReciprocityLaw` | 10 | 100% | C | 10 |  |  |  |  |  |  |  |  |
| `Selmer.RibetCramer` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.RibetElement` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.RibetFirstOrder` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.RootsOfUnityPoints` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Selmer.RowBalanced` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.RowsExist` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Selmer.TateTwistSteps` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Selmer.ThickSpacing` | 5 | 100% | C | 5 |  |  |  |  |  |  |  |  |
| `Selmer.TiltingLemma` | 7 | 100% | C | 7 |  |  |  |  |  |  |  |  |
| `Selmer.TrianglePrimes` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.TwistForRows` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |
| `Selmer.TwistTheorem` | 2 | 100% | C | 2 |  |  |  |  |  |  |  |  |
| `Selmer.ValueFamilies` | 6 | 100% | C | 6 |  |  |  |  |  |  |  |  |
| `SiegelWeil.AuxPairVanishing` | 5 | 80% | C | 4 |  |  |  |  |  |  | 1 |  |
| `SiegelWeil.DescentsVanishPlanes` | 3 | 100% | C | 3 |  |  |  |  |  |  |  |  |
| `Trace.BadShare` | 6 | 83% | 共有 |  | 1 |  |  |  |  |  | 5 |  |
| `Trace.GoodFormTransfer` | 5 | 60% | C | 3 |  |  |  |  |  |  | 2 |  |
| `Trace.GoodIdempotent` | 31 | 97% | 共有 | 1 |  |  |  |  |  |  | 30 |  |
| `Trace.LabelRigidity` | 4 | 100% | 共有 |  |  |  |  |  |  |  | 4 |  |
| `TwistedHecke.ClassMeans` | 5 | 100% | A＋B |  |  | 5 |  |  |  |  |  |  |
| `TwistedHecke.Counting` | 10 | 100% | A＋B |  |  | 10 |  |  |  |  |  |  |
| `TwistedHecke.DeepFormCost` | 2 | 100% | A＋B |  |  | 2 |  |  |  |  |  |  |
| `TwistedHecke.ElementaryDivisors` | 6 | 100% | A＋B |  |  | 6 |  |  |  |  |  |  |
| `TwistedHecke.FrobeniusFactors` | 10 | 100% | A＋B |  |  | 10 |  |  |  |  |  |  |
| `TwistedHecke.InterlacingCone` | 8 | 100% | A＋B |  |  | 8 |  |  |  |  |  |  |
| `TwistedHecke.RootLemma` | 12 | 100% | A＋B |  |  | 12 |  |  |  |  |  |  |
| `TwistedHecke.TwistingData` | 43 | 100% | A＋B |  |  | 43 |  |  |  |  |  |  |
| `Weil.FockCoeffDecay` | 1 | 100% | C | 1 |  |  |  |  |  |  |  |  |

ファイル 219。純度 100% のファイル 142、80% 以上 169、50% 未満 2。

## 3. フォルダ × 枝（宣言の数）

| フォルダ | 宣言 | C | filling | A＋B | シーソー | ベッセル | 交換 | ラプラス | 共有 | 骨格より上 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Filling` | 594 | 2 | 281 |  | 6 | 3 |  |  | 302 |  |
| `Seesaw` | 357 | 21 |  | 50 | 103 |  |  |  | 183 |  |
| `Exchange` | 340 | 138 |  | 14 |  |  | 42 |  | 146 |  |
| `RealPlace` | 300 |  | 23 |  |  | 37 |  |  | 240 |  |
| `Data` | 281 | 1 |  | 5 |  |  |  |  | 117 | 158 |
| `Selmer` | 266 | 235 |  |  |  |  |  |  | 31 |  |
| `Rows` | 244 | 193 |  |  |  |  |  |  | 51 |  |
| `Lift` | 157 | 157 |  |  |  |  |  |  |  |  |
| `Columns` | 108 | 5 |  | 59 |  |  |  |  | 44 |  |
| `TwistedHecke` | 96 |  |  | 96 |  |  |  |  |  |  |
| `Curve` | 89 | 6 |  | 15 |  |  |  |  | 51 | 17 |
| `DiscreteSeries` | 57 | 2 |  |  |  | 19 |  | 20 | 16 |  |
| `Trace` | 46 | 4 | 1 |  |  |  |  |  | 41 |  |
| `Endgame` | 29 | 3 |  | 6 |  |  |  |  | 5 | 15 |
| `Forms` | 20 | 4 |  |  |  |  |  |  | 16 |  |
| `Heights` | 18 | 4 | 4 | 1 |  |  |  |  | 9 |  |
| `Core` | 11 |  |  | 10 |  |  |  |  | 1 |  |
| `Patching` | 10 | 10 |  |  |  |  |  |  |  |  |
| `SiegelWeil` | 8 | 7 |  |  |  |  |  |  | 1 |  |
| `Main` | 3 |  |  |  |  |  |  |  | 1 | 2 |
| `GaloisRep` | 2 |  |  |  |  |  |  |  | 2 |  |
| `Weil` | 1 | 1 |  |  |  |  |  |  |  |  |

## 4. 枝ごとの、ファイルとフォルダの広がり

| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |
|---|---:|---:|---:|---|
| C | 793 | 97 | 17 | Selmer 235、Rows 193、Lift 157、Exchange 138 |
| filling | 309 | 34 | 4 | Filling 281、RealPlace 23、Heights 4、Trace 1 |
| A＋B | 256 | 26 | 9 | TwistedHecke 96、Columns 59、Seesaw 50、Curve 15 |
| シーソー | 109 | 20 | 2 | Seesaw 103、Filling 6 |
| ベッセル | 59 | 9 | 3 | RealPlace 37、DiscreteSeries 19、Filling 3 |
| 交換 | 42 | 12 | 1 | Exchange 42 |
| ラプラス | 20 | 4 | 1 | DiscreteSeries 20 |


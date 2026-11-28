# New の依存グラフの構造：`study/data/grh-compact/decls`

生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。

- 閉包のノード：12324。うち New（と Main・Statements）：3039
- New → New の辺：40176。New → Lib の辺：60994
- 輪（2 つ以上のノードの強連結成分）：23
    - 10 ノード：`Heisenberg.IsVacuum`、`Heisenberg.IsVacuum.Model`、`Heisenberg.IsVacuum.apply_neg`、`Heisenberg.IsVacuum.apply_zero`、`Heisenberg.IsVacuum.conj_apply`、`Heisenberg.IsVacuum.integrable_mul_kernel` …
    - 7 ノード：`DiscreteModule`、`DiscreteModule.V`、`DiscreteModule.addCommGroup`、`DiscreteModule.continuous`、`DiscreteModule.moduleR`、`DiscreteModule.topologicalSpace` …
    - 7 ノード：`LineBundle`、`LineBundle.cover`、`LineBundle.opens`、`LineBundle.regular`、`LineBundle.transition`、`LineBundle.transition_self` …
    - 5 ノード：`Space`、`Space.J`、`Space.gram_point`、`Space.map_J`、`Space.x`
    - 4 ノード：`ValuativeArc`、`ValuativeArc.genericPt`、`ValuativeArc.genericPt_eq`、`ValuativeArc.toAlgebra`
    - 4 ノード：`Lift.DiagTensor`、`Lift.DiagTensor.instIsScalarTowerOfWittCFlat`、`Lift.DiagTensor.instModule`、`Lift.instAddCommGroupDiagTensor`
    - 3 ノード：`Gf`、`Gf.atPlace`、`instGroupGf`
    - 2 ノード：`FinPlace`、`FinPlace.comap`
    - 2 ノード：`QZ`、`instAddCommGroupQZ`
    - 2 ノード：`Side`、`Side.ctorIdx`

## 1. New のフォルダの間の辺

行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。

順向きの辺 14347、逆向きの辺 6258（30.4%）。

| フォルダ | 宣言 | 高さの中央値 |
|---|---:|---:|
| New.Main | 3 | 101 |
| GaloisRep | 2 | 75 |
| Columns | 108 | 71 |
| Trace | 46 | 70 |
| Exchange | 340 | 68 |
| Endgame | 29 | 62 |
| Selmer | 266 | 61 |
| Seesaw | 357 | 59 |
| Data | 281 | 57 |
| Curve | 89 | 51 |
| Rows | 244 | 48 |
| Patching | 10 | 44 |
| Lift | 157 | 43 |
| SiegelWeil | 8 | 31 |
| Filling | 594 | 30 |
| Forms | 20 | 25 |
| Weil | 1 | 23 |
| RealPlace | 300 | 12 |
| DiscreteSeries | 57 | 10 |
| TwistedHecke | 96 | 3 |
| Heights | 18 | 2 |
| Core | 11 | 1 |
| Statements | 2 | 1 |

| 使う側 \ 使われる側 | New.Main | GaloisRep | Columns | Trace | Exchange | Endgame | Selmer | Seesaw | Data | Curve | Rows | Patching | Lift | SiegelWeil | Filling | Forms | Weil | RealPlace | DiscreteSeries | TwistedHecke | Heights | Core | Statements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **New.Main** |  |  |  | 7 | 4 | 13 |  | 8 | 100 | 2 | 1 |  |  |  | 1 |  |  |  |  |  |  |  | 2 |
| **GaloisRep** |  |  |  | 5 |  |  | 6 | 16 | 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Columns** |  |  |  | 8 | 203 | 1 |  | 483 | 1914 | 266 | 7 |  |  |  |  |  |  |  |  | 24 |  | 10 |  |
| **Trace** |  | 2 | 4 |  | 26 |  | 26 | 270 | 462 | 2 | 26 |  |  | 1 |  |  |  |  |  |  |  |  |  |
| **Exchange** |  |  | 14 | 158 |  |  | 23 | 1125 | 2508 | 77 | 496 |  |  |  |  | 49 |  |  | 8 |  | 15 |  |  |
| **Endgame** |  |  | 28 | 46 | 38 |  | 6 | 127 | 399 | 26 | 17 |  |  |  | 14 |  |  |  |  |  | 17 | 3 |  |
| **Selmer** |  | 1 | 8 | 92 | 117 |  |  | 418 | 1692 |  | 499 | 2 | 16 |  | 1 | 7 |  |  |  |  | 9 |  |  |
| **Seesaw** |  |  | 124 | 138 | 217 |  |  |  | 1809 | 61 | 8 |  |  |  | 226 |  |  |  | 6 |  |  | 5 |  |
| **Data** |  |  |  |  |  | 1 |  | 57 |  | 4 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Curve** |  |  |  |  |  |  |  | 9 | 712 |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |
| **Rows** |  |  | 6 | 208 | 275 |  | 97 | 780 | 1775 | 63 |  |  |  | 5 | 2 | 30 | 1 |  |  |  | 17 |  |  |
| **Patching** |  |  |  |  |  |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Lift** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **SiegelWeil** |  |  |  |  |  |  |  |  |  |  | 38 |  |  |  |  |  |  |  |  |  |  |  |  |
| **Filling** |  |  | 40 | 64 | 31 |  |  | 191 | 510 | 16 | 20 |  |  |  |  |  |  | 589 | 61 |  | 9 |  |  |
| **Forms** |  |  |  |  |  |  |  |  |  |  | 153 |  |  |  |  |  |  |  |  |  |  |  |  |
| **Weil** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **RealPlace** |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 203 |  |  |  | 17 |  |  |  |  |
| **DiscreteSeries** |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 18 |  |  | 1 |  |  |  |  |  |
| **TwistedHecke** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 9 |  |
| **Heights** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| **Core** |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |  |  |  |  |  |  |  |  |
| **Statements** |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

フォルダの間の輪（強連結成分）：1
- Columns、Core、Curve、Data、DiscreteSeries、Endgame、Exchange、Filling、Forms、GaloisRep、Patching、RealPlace、Rows、Seesaw、Selmer、SiegelWeil、Trace、TwistedHecke

フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：

| 高さ | フォルダ |
|---:|---|
| 2 | New.Main |
| 1 | Columns、Core、Curve、Data、DiscreteSeries、Endgame、Exchange、Filling、Forms、GaloisRep、Patching、RealPlace、Rows、Seesaw、Selmer、SiegelWeil、Trace、TwistedHecke |
| 0 | Heights、Lift、Statements、Weil |

## 2. 層：葉からの高さ

高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。

| 高さ | New の宣言 |
|---:|---:|
| 0 | 77 |
| 1 | 84 |
| 2 | 74 |
| 3 | 65 |
| 4 | 53 |
| 5 | 45 |
| 6 | 60 |
| 7 | 51 |
| 8 | 39 |
| 9 | 43 |
| 10 | 52 |
| 11 | 44 |
| 12 | 43 |
| 13 | 49 |
| 14 | 46 |
| 15 | 52 |
| 16 | 33 |
| 17 | 25 |
| 18 | 33 |
| 19 | 34 |
| 20 | 53 |
| 21 | 67 |
| 22 | 37 |
| 23 | 34 |
| 24 | 21 |
| 25 | 29 |
| 26 | 38 |
| 27 | 56 |
| 28 | 36 |
| 29 | 30 |
| 30 | 43 |
| 31 | 47 |
| 32 | 43 |
| 33 | 26 |
| 34 | 22 |
| 35 | 23 |
| 36 | 34 |
| 37 | 34 |
| 38 | 25 |
| 39 | 24 |
| 40 | 17 |
| 41 | 21 |
| 42 | 26 |
| 43 | 17 |
| 44 | 9 |
| 45 | 16 |
| 46 | 23 |
| 47 | 9 |
| 48 | 14 |
| 49 | 11 |
| 50 | 9 |
| 51 | 12 |
| 52 | 8 |
| 53 | 10 |
| 54 | 11 |
| 55 | 11 |
| 56 | 17 |
| 57 | 51 |
| 58 | 54 |
| 59 | 34 |
| 60 | 27 |
| 61 | 30 |
| 62 | 41 |
| 63 | 59 |
| 64 | 59 |
| 65 | 54 |
| 66 | 41 |
| 67 | 50 |
| 68 | 31 |
| 69 | 36 |
| 70 | 39 |
| 71 | 31 |
| 72 | 40 |
| 73 | 43 |
| 74 | 36 |
| 75 | 41 |
| 76 | 33 |
| 77 | 29 |
| 78 | 28 |
| 79 | 29 |
| 80 | 28 |
| 81 | 18 |
| 82 | 19 |
| 83 | 11 |
| 84 | 13 |
| 85 | 11 |
| 86 | 15 |
| 87 | 7 |
| 88 | 7 |
| 89 | 7 |
| 90 | 2 |
| 91 | 2 |
| 92 | 2 |
| 93 | 2 |
| 94 | 2 |
| 95 | 1 |
| 96 | 2 |
| 97 | 2 |
| 98 | 2 |
| 99 | 2 |
| 100 | 1 |
| 101 | 1 |
| 102 | 1 |

高さの上位（New）：

- 102：`New.grh`（New.Main）
- 101：`eventually_primeError_le_rpow`（New.Main）
- 100：`star_inequality`（New.Main）
- 99：`Data.integral_forms_long`（New.Endgame.LongForms）
- 99：`Data.exists_family_covolumeSq_le`（New.Endgame.LongForms）
- 98：`Data.heightLe_volume_rows`（New.Endgame.LongForms）
- 98：`Data.short_forms`（New.Endgame.ShortAndEnough）
- 97：`Data.enough_forms`（New.Endgame.ShortAndEnough）
- 97：`Data.IndexLe`（New.Endgame.ShortAndEnough）
- 96：`Data.projectedPoincare`（New.Endgame.ShortAndEnough）
- 96：`Data.integralRamified`（New.Endgame.ShortAndEnough）
- 95：`Data.scaledInclusion`（New.Endgame.ShortAndEnough）
- 94：`Data.seesaw`（New.Seesaw.SeesawTheorem）
- 94：`Data.heightLe_volume_ratio_sq`（New.Endgame.LongForms）
- 93：`Data.exists_isAdmissibleComb_unfolding`（New.Seesaw.SeesawTheorem）

## 3. 支配木（議論の関所）

v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。

```
New.grh  [3039]  (Main)
  eventually_primeError_le_rpow  [3016]  (Main)
    star_inequality  [2845]  (Main)
      Data.integral_forms_long  [793]  (Endgame.LongForms)
        exists_isFitFamily  [394]  (Selmer.FitTwistsExist)
          denominatorLe_rowBudget  [236]  (Selmer.DenominatorBound)
            ribet_columns  [193]  (Selmer.RibetElement)
              sum_blockLoss_le  [170]  (Selmer.RibetElement)
                block_defect_le_at_place  [166]  (Selmer.OnePlaceDefect)
                  crystalline_defect_le  [21]  (Selmer.CrystallineBound)
                  Lift.tame_types_exponent  [18]  (Lift.ExponentTheorems)
                  Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_points_at_cuts  [15]  (Lift.LongGap)
          exists_mFoldTwist_selmerLengthLe  [66]  (Selmer.TwistForRows)
            exists_anticyclotomic_twist  [45]  (Selmer.TwistTheorem)
        Data.heightLe_volume_ratio_sq  [208]  (Endgame.LongForms)
          Data.heightLe_liftVolume_ratio  [207]  (Rows.LiftVolumeHeight)
            exists_comparison_forms  [132]  (Rows.ComparisonForms)
              Data.eq_zero_of_integral_fNatural_tableTheta  [17]  (Rows.Separation)
            Data.heightLe_inv_heckeValueProd_div  [31]  (Rows.HeckeValueHeight)
              Data.heightLe_inv_ratio  [30]  (Rows.HeckeValueHeight)
        Data.heightLe_volume_rows  [110]  (Endgame.LongForms)
          Data.crude_rows  [107]  (Exchange.CrudeRows)
            Data.exists_isTidy_integral_eq_gridPeriod  [19]  (Exchange.CrudeRows)
            Data.gridPeriod_climb  [15]  (Exchange.CrudeRows)
      Data.ramifiedColumns_fill_rows  [309]  (Filling.FillingTheorem)
        Filling.Fits.exists_translate_finrank_comap_le  [299]  (Filling.Moments)
          Filling.energy_le_of_linkEnergy_le  [148]  (Filling.CrudeEnergy)
            Filling.energy_le_of_level_pairs  [123]  (Filling.CrudeEnergy)
              Filling.enorm_amplitudeSum_le_classSize  [40]  (Filling.BlockBound)
          Filling.sum_le_of_positive_type  [57]  (Filling.Moments)
            Filling.energy_fixingSet_le  [54]  (Filling.Moments)
              Filling.sieve  [15]  (Filling.GlobalSieve)
      Data.exists_family_covolumeSq_le  [256]  (Endgame.LongForms)
        Data.short_forms  [252]  (Endgame.ShortAndEnough)
          Data.exists_indexDvd_Bmu_divisible  [224]  (Columns.LocalStatement)
            Data.IsMarked.hasType_prod_markOperator_pow  [101]  (Columns.LocalStatement)
              Data.IsMarked.hasType_markOperator  [98]  (Columns.MarkedPrimeType)
                Columns.hasType_markOperator  [90]  (Columns.TwistedHeckeType)
                  TwistingData.hasType_twisted_hecke  [79]  (TwistedHecke.ElementaryDivisors)
                    TwistingData.exists_projector  [17]  (TwistedHecke.ElementaryDivisors)
                    TwistingData.index_mul_finrank_excessCond_le  [15]  (TwistedHecke.Counting)
            Data.gaugeLe_Bmu_at_N  [26]  (Columns.TwistedHeckeType)
              Data.chain₂_pairTranslates_eq_smul_chain  [18]  (Columns.TwistedHeckeType)
      Data.seesaw  [109]  (Seesaw.SeesawTheorem)
        Data.exists_isAdmissibleComb_unfolding  [29]  (Seesaw.SeesawTheorem)
          Data.exists_stage_cut  [23]  (Seesaw.SeesawTheorem)
      Data.exists_besselSystem  [59]  (Filling.FillingData)
        hasBandLimits_of_isCutBessel  [33]  (RealPlace.BandLimits)
      exchange_theorem  [42]  (Exchange.ExchangeTheorem)
      IsTwoFactor.laplace_method  [20]  (DiscreteSeries.RestrictionLemma)
```

根の直下で、支配する数が 15 未満のもの：0（合計 0 宣言）。これらは複数の関所から共有されている宣言。

New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：1

### `star_inequality` の枝の中身

`star_inequality` が支配する New の宣言 2845（自身を含む）のうち、宣言 10 以上の枝 7 本に属するもの 1588、それ以外（小さい枝と、`star_inequality` が直接支配する共有の宣言）1256。共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。

| 枝 | 宣言 | 主なフォルダ（宣言の数） |
|---|---:|---|
| `Data.integral_forms_long` | 793 | Selmer 235、Rows 193、Lift 157、Exchange 138、Seesaw 21 |
| `Data.ramifiedColumns_fill_rows` | 309 | Filling 281、RealPlace 23、Heights 4、Trace 1 |
| `Data.exists_family_covolumeSq_le` | 256 | TwistedHecke 96、Columns 59、Seesaw 50、Curve 15、Exchange 14 |
| `Data.seesaw` | 109 | Seesaw 103、Filling 6 |
| `Data.exists_besselSystem` | 59 | RealPlace 37、DiscreteSeries 19、Filling 3 |
| `exchange_theorem` | 42 | Exchange 42 |
| `IsTwoFactor.laplace_method` | 20 | DiscreteSeries 20 |
| （共有） | 1184 | Filling 290、RealPlace 218、Seesaw 182、Exchange 127、Data 112、Rows 51 |

## 4. ハブ

New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：

| 宣言 | 種類 | 使う New の宣言 | モジュール |
|---|---|---:|---|
| `Parameters` | inductive | 1138 | New.Data.Different |
| `Data` | inductive | 970 | New.Data.AdmissibleData |
| `Parameters.instFieldE` | def | 816 | New.Data.Different |
| `Data.s` | def | 734 | New.Data.AdmissibleData |
| `Data.E` | def | 675 | New.Data.AdmissibleData |
| `Parameters.instCMTypeE` | def | 531 | New.Data.Different |
| `Data.instNumberFieldE` | thm | 502 | New.Data.AdmissibleData |
| `Filling` | inductive | 401 | New.Filling.Setup |
| `Data.instIsCMFieldE` | thm | 351 | New.Data.AdmissibleData |
| `Parameters.E` | def | 342 | New.Data.Different |
| `Data.m` | def | 328 | New.Data.AdmissibleData |
| `Parameters.d` | def | 291 | New.Data.Different |
| `Data.t` | def | 274 | New.Data.AdmissibleData |
| `Data.Φ` | def | 234 | New.Data.AdmissibleData |
| `Data.RowIndex` | def | 231 | New.Seesaw.IndexTypes |
| `Level` | inductive | 227 | New.RealPlace.LevelGauge |
| `Data.instFintypeRowIndex` | def | 211 | New.Seesaw.IndexTypes |
| `Parameters.N₀` | def | 207 | New.Data.Different |
| `Parameters.instWeilDataE` | def | 205 | New.Data.WeilDataOfE |
| `Data.n` | def | 202 | New.Data.AdmissibleData |
| `AuxPair` | inductive | 188 | New.Rows.StackedDeterminants |
| `AuxPair.toLevelPlaces` | def | 181 | New.Rows.StackedDeterminants |
| `Filling.G` | def | 179 | New.Filling.Setup |
| `Data.r` | def | 178 | New.Data.AdmissibleData |
| `Filling.N` | def | 159 | New.Filling.Setup |
| `Filling.GFin` | def | 159 | New.Filling.Setup |
| `Data.logB` | def | 158 | New.Data.AdmissibleData |
| `Data.TameChar` | inductive | 155 | New.Seesaw.IndexTypes |
| `Data.InitIndex` | def | 153 | New.Seesaw.IndexTypes |
| `Data.logX` | def | 146 | New.Data.AdmissibleData |

多くの New の宣言を直接使う宣言（証明の組み立て役）：

| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |
|---|---:|---:|---|
| `exists_isFitFamily` | 205 | 103 | New.Selmer.FitTwistsExist |
| `Data.heightLe_inv_ratio` | 185 | 107 | New.Rows.HeckeValueHeight |
| `normSqAt_comparisonForm_le` | 167 | 107 | New.Rows.ComparisonForms |
| `Data.instIsAdmissibleEFilling` | 158 | 42 | New.Filling.FillingAdmissible |
| `Data.weylNormSq_Bmu_le` | 158 | 51 | New.Columns.LocalStatement |
| `Data.lineMultiplier_integral_and_small` | 155 | 122 | New.Rows.LineArithmetic |
| `Data.exists_fNatural_approx` | 144 | 166 | New.Rows.NaturalFormNear |
| `Data.heightLe_liftVolume_ratio` | 140 | 61 | New.Rows.LiftVolumeHeight |
| `Data.eq_zero_of_integral_fNatural_tableTheta` | 136 | 186 | New.Rows.Separation |
| `Data.cosetKernelSum_eq_fNatural` | 134 | 128 | New.Rows.Separation |
| `Data.crude_rows` | 129 | 134 | New.Exchange.CrudeRows |
| `Data.Pair.norm_conj_intAlgPart_le` | 127 | 91 | New.Rows.MonomialCoefficientVector |
| `denominatorLe_rowBudget` | 125 | 171 | New.Selmer.DenominatorBound |
| `Data.ramifiedColumns_fill_rows` | 124 | 66 | New.Filling.FillingTheorem |
| `tableTheta_adjoint_eq_zero` | 123 | 96 | New.Rows.ComparisonForms |
| `Data.hasNearLines_of_unfoldStage_ne_zero` | 123 | 141 | New.Seesaw.UnfoldingStages |
| `Data.exists_test_form_inner_kernelForm` | 121 | 175 | New.Rows.HeckeValueHeight |
| `Data.endPeriod_le` | 121 | 68 | New.Exchange.CrudeRows |
| `Data.heightLe_norm_trivialLift_sq` | 120 | 17 | New.Rows.Separation |
| `Data.exists_isTriangle` | 119 | 150 | New.Exchange.TriangleArrows |

## 5. New から直接使われる Lib の宣言（出口）

出口の宣言：4233（Lib の閉包 9285 のうち）

| Lib のフォルダ | 出口の宣言 |
|---|---:|
| `Lib.Weil` | 855 |
| `Lib.Adelic` | 788 |
| `Lib.General` | 774 |
| `Lib.PadicHodge` | 461 |
| `Lib.DiscreteSeries` | 456 |
| `Lib.ClassField` | 403 |
| `Lib.GLn` | 122 |
| `Lib.CM` | 110 |
| `Lib.SiegelWeil` | 82 |
| `Lib.LocalGL` | 71 |
| `Lib.GaloisRep` | 50 |
| `Lib.Shimura` | 40 |
| `Lib.Analytic` | 13 |
| `Lib.Cyclotomic` | 3 |
| `Lib.Cohomology` | 3 |
| `Lib.PadicComparison` | 2 |


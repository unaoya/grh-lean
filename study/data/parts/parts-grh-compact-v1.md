# 主不等式の閉包の New の宣言の、部への振り分け（grh-compact）

生成：`study/tools/parts_assign.py`。振り分け表は AI の判断（`study/data/parts/parts-map-grh-compact.csv`）。数は機械の集計。

New の宣言 3019、振り分けられなかったもの 0。

## 1. 部ごとの宣言の数

| 部 | 名前 | 順位 | 宣言 |
|---|---|---:|---:|
| 0 | 設定 | 0 | 276 |
| 0b | 対象 | 1 | 141 |
| 1 | jet の評価 | 2 | 129 |
| 2上 | 橋（上界） | 3 | 265 |
| 2下 | 橋（下界） | 3 | 399 |
| 4上 | 誤差（単因子） | 3 | 128 |
| 4下 | 誤差（良いひねり） | 3 | 444 |
| 4B | 定理 B | 3 | 966 |
| 3上 | 上界の組み立て | 4 | 60 |
| 3下 | 下界の組み立て | 4 | 174 |
| 3主 | 格子と主不等式 | 5 | 37 |

## 2. 部の間の辺（行が使う側、列が使われる側）

| 使う＼使われる | 0 | 0b | 1 | 2上 | 2下 | 4上 | 4下 | 4B | 3上 | 3下 | 3主 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2514 | 57 | 4 |  |  |  |  |  | 1 |  |  |
| 0b | 1311 | 525 | 22 | 11 | 1 |  |  | 3 |  | 15 |  |
| 1 | 891 | 15 | 322 | 13 | 326 |  |  |  | 1 | 3 | 1 |
| 2上 | 1051 | 776 | 59 | 1090 | 54 | 3 |  | 232 | 39 | 168 | 5 |
| 2下 | 2075 | 1279 | 129 | 83 | 2558 |  | 65 | 3 | 6 | 145 | 5 |
| 4上 | 756 | 81 | 108 | 88 | 6 | 592 |  |  | 8 | 71 | 11 |
| 4下 | 1856 | 627 | 4 | 14 | 654 |  | 2170 | 19 | 8 | 5 | 9 |
| 4B | 510 | 259 | 17 | 29 | 25 |  | 1 | 9081 | 4 | 25 | 4 |
| 3上 | 942 | 317 | 143 | 39 | 12 | 38 |  |  | 115 | 118 | 8 |
| 3下 | 2029 | 621 | 66 | 271 | 526 |  | 62 | 7 | 4 | 909 | 27 |
| 3主 | 390 | 170 | 28 | 27 | 38 |  | 6 | 19 | 21 | 22 | 91 |

辺 39969、逆向き 1006（2.5%）、同じ順位の別の部の間（横向き）1398（3.5%）。

## 3. 逆向きの辺（モジュールの組、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Rows.GluedFormTheta（1） | New.Rows.StackedDeterminants（2下） | 198 |
| New.Seesaw.PairTensorData（2上） | New.Exchange.GridParameters（3下） | 66 |
| New.Rows.MemberKernels（1） | New.Rows.StackedDeterminants（2下） | 58 |
| New.Data.ChosenPlaceLevels（0） | New.Seesaw.IndexTypes（0b） | 57 |
| New.Exchange.TriangleArrows（2下） | New.Exchange.GridParameters（3下） | 41 |
| New.Columns.JetExponentBound（4上） | New.Exchange.CrudeModularData（3下） | 41 |
| New.Seesaw.GradingsOfY（2上） | New.Exchange.GridParameters（3下） | 32 |
| New.Exchange.AlgebraicPartConjugates（1） | New.Exchange.AlgebraicPartDefs（2下） | 29 |
| New.Exchange.AlgebraicPartConjugates（1） | New.Rows.StackedDeterminants（2下） | 28 |
| New.Columns.TwistedHeckeType（4上） | New.Exchange.CrudeModularData（3下） | 23 |
| New.Rows.Separation（2下） | New.Exchange.GridModuli（3下） | 19 |
| New.Columns.ColumnDefs（0b） | New.Curve.LiveSum（1） | 18 |
| New.Seesaw.PairTensorData（2上） | New.Exchange.GridModuli（3下） | 15 |
| New.Seesaw.GoodDatumExists（2上） | New.Exchange.CrudeModularData（3下） | 15 |
| New.Seesaw.GoodDatumExists（2上） | New.Columns.ChainValuation（3上） | 15 |
| New.Trace.GoodIdempotent（0b） | New.Exchange.GridParameters（3下） | 14 |
| New.Rows.ComparisonForms（2下） | New.Exchange.GridModuli（3下） | 13 |
| New.Exchange.ChainNorms（2下） | New.Exchange.GridParameters（3下） | 13 |
| New.Filling.FillingData（4B） | New.Exchange.GridParameters（3下） | 12 |
| New.Exchange.CostOfSquares（3下） | New.Heights.Heights（3主） | 12 |
| New.Seesaw.LiftCharacters（2上） | New.Columns.ChainValuation（3上） | 10 |
| New.Rows.HeckeValueHeight（3下） | New.Heights.Heights（3主） | 10 |
| New.TwistedHecke.ElementaryDivisors（4上） | New.Core.ModuleIndex（3主） | 9 |
| New.Seesaw.UnfoldingStages（2上） | New.Exchange.GridParameters（3下） | 8 |
| New.Columns.TwistedHeckeType（4上） | New.Columns.ChainValuation（3上） | 8 |
| New.Exchange.SteepParameters（2下） | New.Exchange.GridParameters（3下） | 8 |
| New.Columns.MarkedPrimeType（4上） | New.Exchange.CrudeModularData（3下） | 7 |
| New.Seesaw.UnfoldingStages（2上） | New.Columns.ChainValuation（3上） | 7 |
| New.Exchange.AlgebraicPartDefs（2下） | New.Exchange.GridParameters（3下） | 7 |
| New.Columns.LocalStatement（3上） | New.Core.ModuleIndex（3主） | 7 |
| New.Exchange.TriangleArrows（2下） | New.Exchange.GridModuli（3下） | 7 |
| New.Rows.RowVolume（2下） | New.Exchange.GridParameters（3下） | 7 |
| New.Seesaw.UnfoldingStages（2上） | New.Exchange.CrudeModularData（3下） | 7 |
| New.Seesaw.LiftCharacters（2上） | New.Exchange.CrudeModularData（3下） | 6 |
| New.Trace.GoodIdempotent（0b） | New.Seesaw.LatticeAndTorsionDefs（2上） | 6 |
| New.Selmer.FitTwists（4下） | New.Heights.Heights（3主） | 6 |
| New.Seesaw.SeesawTheorem（2上） | New.Exchange.CrudeModularData（3下） | 6 |
| New.Exchange.TriangleArrows（2下） | New.Exchange.CostOfSquares（3下） | 6 |
| New.Seesaw.LiftCharacters（2上） | New.Core.ModuleIndex（3主） | 5 |
| New.Rows.LiftVolumeHeight（3下） | New.Heights.Heights（3主） | 5 |

## 4. 横向きの辺（橋渡しと誤差の制御の間など、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Selmer.FitTwists（4下） | New.Rows.StackedDeterminants（2下） | 186 |
| New.Columns.LocalStatement（3上） | New.Exchange.CrudeModularData（3下） | 85 |
| New.Seesaw.BesselGeneric（2上） | New.Filling.Setup（4B） | 76 |
| New.Columns.TwistedHeckeType（4上） | New.Seesaw.NamesAtSplitLevel（2上） | 68 |
| New.Selmer.RankOneDenominator（4下） | New.Rows.StackedDeterminants（2下） | 61 |
| New.Selmer.AptTupleDefs（4下） | New.Rows.StackedDeterminants（2下） | 56 |
| New.Selmer.AptTuples（4下） | New.Rows.StackedDeterminants（2下） | 37 |
| New.Selmer.HeckeStableSubspaces（4下） | New.Rows.StackedDeterminants（2下） | 36 |
| New.Columns.ChainValuation（3上） | New.Exchange.CrudeModularData（3下） | 33 |
| New.Seesaw.BesselGeneric（2上） | New.Filling.PoincareSeries（4B） | 32 |
| New.Selmer.RankOneDenominator（4下） | New.Exchange.AlgebraicPartDefs（2下） | 31 |
| New.Seesaw.UnfoldingStages（2上） | New.Filling.Setup（4B） | 24 |
| New.Trace.LabelRigidity（4下） | New.Rows.StackedDeterminants（2下） | 24 |
| New.Seesaw.PairTensorData（2上） | New.Exchange.LValueRatio（2下） | 22 |
| New.Selmer.RowsExist（4下） | New.Rows.StackedDeterminants（2下） | 22 |
| New.Selmer.LabelledColumns（4下） | New.Rows.StackedDeterminants（2下） | 21 |
| New.Selmer.DenominatorBound（4下） | New.Rows.StackedDeterminants（2下） | 20 |
| New.Selmer.HeckeStableSubspaces（4下） | New.Exchange.AlgebraicPartDefs（2下） | 20 |
| New.Rows.ComparisonForms（2下） | New.Selmer.FitTwists（4下） | 18 |
| New.Selmer.BaseLevelOfLabel（4下） | New.Rows.StackedDeterminants（2下） | 18 |
| New.Columns.TwistedHeckeType（4上） | New.Seesaw.LiftCharacters（2上） | 17 |
| New.Exchange.TriangleArrows（2下） | New.Seesaw.PairTensorData（2上） | 16 |
| New.Exchange.CharacterLiftNorm（2下） | New.Selmer.FitTwists（4下） | 15 |
| New.Rows.MonomialCoefficientVector（2下） | New.Seesaw.GradingsOfY（2上） | 14 |
| New.Filling.FillingData（4B） | New.Rows.LineCoordinates（2下） | 14 |
| New.Selmer.FitTwistsExist（4下） | New.Rows.StackedDeterminants（2下） | 14 |
| New.Rows.RowVolume（2下） | New.Selmer.FitTwists（4下） | 13 |
| New.Exchange.ChainNorms（2下） | New.Seesaw.GradingsOfY（2上） | 13 |
| New.Selmer.ValueFamilies（4下） | New.Exchange.LValueRatio（2下） | 12 |
| New.Exchange.CharacterLiftNorm（2下） | New.Seesaw.GradingsOfY（2上） | 12 |


# 主不等式の閉包の New の宣言の、部への振り分け（grh-compact）

生成：`study/tools/parts_assign.py`。振り分け表は AI の判断（`study/data/parts/parts-map-grh-compact.csv`）。数は機械の集計。

New の宣言 3019、振り分けられなかったもの 0。

## 1. 部ごとの宣言の数

| 部 | 名前 | 順位 | 宣言 |
|---|---|---:|---:|
| 0 | 設定 | 0 | 407 |
| 0b | 対象 | 1 | 280 |
| 1 | jet の評価 | 2 | 109 |
| 2上 | 橋（上界） | 3 | 265 |
| 2下 | 橋（下界） | 3 | 285 |
| 4上 | 誤差（単因子） | 3 | 128 |
| 4下 | 誤差（良いひねり） | 3 | 408 |
| 4B | 定理 B | 3 | 966 |
| 3上 | 上界の組み立て | 4 | 60 |
| 3下 | 下界の組み立て | 4 | 93 |
| 3主 | 格子と主不等式 | 5 | 18 |

## 2. 部の間の辺（行が使う側、列が使われる側）

| 使う＼使われる | 0 | 0b | 1 | 2上 | 2下 | 4上 | 4下 | 4B | 3上 | 3下 | 3主 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3699 | 1 | 8 |  |  |  |  | 1 | 1 |  |  |
| 0b | 2429 | 1183 | 13 | 20 | 72 |  |  | 3 |  |  |  |
| 1 | 801 | 317 | 299 | 13 | 13 |  |  |  | 1 |  |  |
| 2上 | 1662 | 396 | 10 | 1090 | 45 | 3 |  | 232 | 39 |  |  |
| 2下 | 2874 | 1388 | 105 | 83 | 1066 |  | 9 | 3 | 6 | 10 |  |
| 4上 | 916 | 98 | 13 | 88 | 6 | 592 |  |  | 8 |  |  |
| 4下 | 2042 | 541 | 2 | 14 | 54 |  | 2031 | 18 | 8 |  |  |
| 4B | 692 | 132 | 1 | 29 | 15 |  | 1 | 9081 | 4 |  |  |
| 3上 | 1290 | 208 | 33 | 39 | 8 | 38 |  |  | 115 |  | 1 |
| 3下 | 1559 | 614 | 30 | 262 | 255 |  | 11 | 7 | 4 | 436 |  |
| 3主 | 541 | 85 | 2 | 27 | 37 |  | 1 | 19 | 21 | 5 | 40 |

辺 39969、逆向き 222（0.6%）、同じ順位の別の部の間（横向き）604（1.5%）。

## 3. 逆向きの辺（モジュールの組、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Exchange.GridModuli（0b） | New.Rows.LineCoordinates（2下） | 31 |
| New.Seesaw.GoodDatumExists（2上） | New.Columns.ChainValuation（3上） | 15 |
| New.Selmer.FitTwists（0b） | New.Exchange.LValueRatio（2下） | 11 |
| New.Exchange.CrudeModularData（0b） | New.Curve.IntegralVacuum（1） | 10 |
| New.Seesaw.LiftCharacters（2上） | New.Columns.ChainValuation（3上） | 10 |
| New.Exchange.GridModuli（0b） | New.Exchange.LValueRatio（2下） | 10 |
| New.Columns.TwistedHeckeType（4上） | New.Columns.ChainValuation（3上） | 8 |
| New.Selmer.FitTwists（0b） | New.Forms.AuxiliaryPair（2下） | 7 |
| New.Seesaw.UnfoldingStages（2上） | New.Columns.ChainValuation（3上） | 7 |
| New.Exchange.TriangleArrows（2下） | New.Exchange.CostOfSquares（3下） | 6 |
| New.Trace.GoodIdempotent（0b） | New.Seesaw.LatticeAndTorsionDefs（2上） | 6 |
| New.Seesaw.SeesawTheorem（2上） | New.Columns.ChainValuation（3上） | 5 |
| New.Exchange.AlgebraicPartDefs（0b） | New.Forms.AuxiliaryPair（2下） | 5 |
| New.Exchange.GridModuli（0b） | New.Forms.AuxiliaryPair（2下） | 5 |
| New.Rows.GluedFormTheta（1） | New.Rows.PartnerCut（2下） | 5 |
| New.Selmer.ValueFamilies（4下） | New.Columns.ChainValuation（3上） | 5 |
| New.Exchange.CrudeModularData（0b） | New.Seesaw.AdmissibleComb（2上） | 4 |
| New.Exchange.CrudeModularData（0b） | New.Seesaw.LatticeAndTorsionDefs（2上） | 4 |
| New.Filling.FillingTheorem（4B） | New.Columns.ChainValuation（3上） | 4 |
| New.Curve.IntegralVacuum（1） | New.Seesaw.AdmissibleComb（2上） | 4 |
| New.Exchange.AlgebraicPartConjugates（1） | New.Exchange.LValueRatio（2下） | 4 |
| New.Rows.MemberKernels（1） | New.Seesaw.LatticeAndTorsionDefs（2上） | 3 |
| New.Exchange.CrudeModularData（0b） | New.Exchange.LValueRatio（2下） | 3 |
| New.Selmer.RankOneDenominator（4下） | New.Columns.ChainValuation（3上） | 3 |
| New.Rows.RowVolume（2下） | New.Exchange.CostOfSquares（3下） | 3 |
| New.Curve.ConjugatesOfJets（1） | New.Seesaw.IntegralAway（2上） | 2 |
| New.Seesaw.IndexTypes（0） | New.Curve.PeriodDefs（1） | 2 |
| New.Seesaw.IndexTypes（0） | New.Curve.ConjugateGenerator（1） | 2 |
| New.Rows.MonomialCoefficientVector（2下） | New.Columns.SizeEstimates（3上） | 2 |
| New.Rows.MemberKernels（1） | New.Rows.PartnerCut（2下） | 2 |
| New.Curve.IntegralVacuum（1） | New.Seesaw.LatticeAndTorsionDefs（2上） | 2 |
| New.Columns.ColumnDefs（0b） | New.Seesaw.NamesAtSplitLevel（2上） | 2 |
| New.Trace.GoodIdempotent（0b） | New.Trace.BadShare（4B） | 2 |
| New.Trace.GoodIdempotent（0b） | New.Seesaw.FramesForY（2上） | 2 |
| New.Rows.ComparisonForms（2下） | New.Columns.SizeEstimates（3上） | 1 |
| New.Rows.LineArithmetic（2下） | New.Columns.SizeEstimates（3上） | 1 |
| New.Exchange.TriangleLevelExponent（2下） | New.Columns.ChainValuation（3上） | 1 |
| New.Exchange.CrudeModularData（0b） | New.Curve.PeriodDefs（1） | 1 |
| New.Seesaw.BesselGeneric（2上） | New.Columns.ChainValuation（3上） | 1 |
| New.Seesaw.IndexTypes（0） | New.Exchange.GridParameters（0b） | 1 |

## 4. 横向きの辺（橋渡しと誤差の制御の間など、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Seesaw.BesselGeneric（2上） | New.Filling.Setup（4B） | 76 |
| New.Columns.TwistedHeckeType（4上） | New.Seesaw.NamesAtSplitLevel（2上） | 68 |
| New.Seesaw.BesselGeneric（2上） | New.Filling.PoincareSeries（4B） | 32 |
| New.Seesaw.UnfoldingStages（2上） | New.Filling.Setup（4B） | 24 |
| New.Seesaw.PairTensorData（2上） | New.Exchange.LValueRatio（2下） | 22 |
| New.Columns.TwistedHeckeType（4上） | New.Seesaw.LiftCharacters（2上） | 17 |
| New.Exchange.TriangleArrows（2下） | New.Seesaw.PairTensorData（2上） | 16 |
| New.Filling.FillingData（4B） | New.Rows.LineCoordinates（2下） | 14 |
| New.Rows.MonomialCoefficientVector（2下） | New.Seesaw.GradingsOfY（2上） | 14 |
| New.Exchange.ChainNorms（2下） | New.Seesaw.GradingsOfY（2上） | 13 |
| New.Seesaw.BesselGeneric（2上） | New.Filling.BesselSystem（4B） | 12 |
| New.Exchange.CharacterLiftNorm（2下） | New.Seesaw.GradingsOfY（2上） | 12 |
| New.Selmer.ValueFamilies（4下） | New.Exchange.LValueRatio（2下） | 12 |
| New.Seesaw.SeesawTheorem（2上） | New.Filling.Setup（4B） | 11 |
| New.Seesaw.UnfoldingStages（2上） | New.Filling.FillingData（4B） | 11 |
| New.Seesaw.BesselGeneric（2上） | New.Filling.ColumnCoords（4B） | 10 |
| New.Selmer.ValueFamilies（4下） | New.Exchange.TriangleLevelExponent（2下） | 10 |
| New.Filling.DegreeBounds（4B） | New.Seesaw.GradingsOfY（2上） | 9 |
| New.Trace.LabelRigidity（4下） | New.Seesaw.GradingsOfY（2上） | 9 |
| New.Seesaw.SeesawTheorem（2上） | New.Filling.PoincareSeries（4B） | 8 |
| New.Rows.RowVolume（2下） | New.Seesaw.GradingsOfY（2上） | 8 |
| New.Seesaw.GradingsOfY（2上） | New.Exchange.LValueRatio（2下） | 8 |
| New.Filling.FillingTheorem（4B） | New.Seesaw.BesselGeneric（2上） | 7 |
| New.Selmer.FitTwistsExist（4下） | New.Exchange.LValueRatio（2下） | 7 |
| New.Seesaw.UnfoldingStages（2上） | New.Exchange.LValueRatio（2下） | 7 |
| New.Columns.TwistedHeckeType（4上） | New.Exchange.LValueRatio（2下） | 6 |
| New.Selmer.TwistForRows（4下） | New.Exchange.LValueRatio（2下） | 5 |
| New.Seesaw.SeesawTheorem（2上） | New.Filling.FillingData（4B） | 5 |
| New.Exchange.ChainNorms（2下） | New.Seesaw.PairTensorData（2上） | 5 |
| New.Seesaw.BesselGeneric（2上） | New.DiscreteSeries.BesselExistence（4B） | 5 |


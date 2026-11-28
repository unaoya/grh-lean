# 主不等式の閉包の New の宣言の、部への振り分け（grh）

生成：`study/tools/parts_assign.py`。振り分け表は AI の判断（`study/data/parts/parts-map-grh.csv`）。数は機械の集計。

New の宣言 9829、振り分けられなかったもの 0。

## 1. 部ごとの宣言の数

| 部 | 名前 | 順位 | 宣言 |
|---|---|---:|---:|
| 0 | 設定 | 0 | 462 |
| 0b | 対象 | 1 | 613 |
| 1 | jet の評価 | 2 | 660 |
| 2上 | 橋（上界） | 3 | 448 |
| 2下 | 橋（下界） | 3 | 1230 |
| 4上 | 誤差（単因子） | 3 | 622 |
| 4下 | 誤差（良いひねり） | 3 | 1676 |
| 4B | 定理 B | 3 | 3266 |
| 3上 | 上界の組み立て | 4 | 243 |
| 3下 | 下界の組み立て | 4 | 503 |
| 3主 | 格子と主不等式 | 5 | 106 |

## 2. 部の間の辺（行が使う側、列が使われる側）

| 使う＼使われる | 0 | 0b | 1 | 2上 | 2下 | 4上 | 4下 | 4B | 3上 | 3下 | 3主 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4049 |  | 5 |  |  |  |  |  |  |  |  |
| 0b | 3353 | 3563 | 3 | 22 | 5 |  |  |  | 10 |  | 19 |
| 1 | 3281 | 82 | 1924 | 22 | 94 |  | 12 |  | 15 |  | 5 |
| 2上 | 1403 | 1347 | 4 | 1914 | 3 |  |  | 1 | 15 |  |  |
| 2下 | 6484 | 4766 | 41 | 10 | 5098 |  | 53 | 16 | 5 | 132 | 18 |
| 4上 | 1320 | 253 | 22 | 1 |  | 3527 |  |  | 108 |  | 15 |
| 4下 | 4365 | 1105 | 3 | 3 | 112 |  | 8350 | 16 | 1 | 1 | 23 |
| 4B | 1977 | 1051 |  | 18 | 8 |  |  | 24969 | 2 | 3 |  |
| 3上 | 3436 | 1341 | 72 | 20 |  | 58 |  | 4 | 715 |  | 17 |
| 3下 | 4520 | 1874 | 52 | 2 | 521 |  | 102 | 6 | 11 | 3372 | 61 |
| 3主 | 431 | 355 |  | 2 | 4 | 8 |  | 24 | 62 | 1 | 519 |

辺 102617、逆向き 613（0.6%）、同じ順位の別の部の間（横向き）252（0.2%）。

## 3. 逆向きの辺（モジュールの組、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Determinant.Chain.TriangleLifts（2下） | New.Determinant.AuxiliaryForms.PathData（3下） | 78 |
| New.UpperBound.Divisibility.MarkedPrimes（4上） | New.UpperBound.Size.ShortColumns（3上） | 53 |
| New.Determinant.Chain.ChainNorms（2下） | New.Determinant.AuxiliaryForms.PathData（3下） | 48 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.CharacterLift（2下） | 43 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 41 |
| New.Determinant.Twist.LongForms（3下） | New.Reduction.Lattices.Heights（3主） | 27 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes（4上） | New.UpperBound.Size.ShortColumns（3上） | 22 |
| New.Determinant.Twist.FitTwists（4下） | New.Reduction.Lattices.Heights（3主） | 19 |
| New.UpperBound.Kernels.ThetaLiftGauge（1） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 15 |
| New.Reduction.IntegralTargetForms（0b） | New.Reduction.Lattices.TwistedLattice（3主） | 14 |
| New.OneLift.HeckeValues.TwistedValueHeights（3下） | New.Reduction.Lattices.Heights（3主） | 14 |
| New.UpperBound.Divisibility.MarkOperator（4上） | New.UpperBound.Size.ShortColumns（3上） | 13 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.Determinant.Twist.FitTwists（4下） | 12 |
| New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem（4上） | New.Reduction.Lattices.Colength（3主） | 12 |
| New.OneLift.LiftVolumeHeight（3下） | New.Reduction.Lattices.Heights（3主） | 11 |
| New.UpperBound.Objects.CharactersAtLevel（0b） | New.UpperBound.Size.ShortColumns（3上） | 10 |
| New.UpperBound.Objects.Rows（0b） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 9 |
| New.Derivatives.Sharpness.Cases（1） | New.UpperBound.Size.ShortColumns（3上） | 9 |
| New.UpperBound.Divisibility.LocalDivisibility（3上） | New.Reduction.Lattices.Colength（3主） | 9 |
| New.Determinant.Twist.LongForms（3下） | New.Reduction.Lattices.TwistedLattice（3主） | 9 |
| New.UpperBound.Seesaw.UnfoldingStages（2上） | New.UpperBound.Size.ShortColumns（3上） | 9 |
| New.UpperBound.Objects.Columns（0b） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 8 |
| New.UpperBound.Divisibility.ColengthAtLevel（3上） | New.Reduction.Lattices.Colength（3主） | 8 |
| New.Determinant.Chain.Moduli（2下） | New.Reduction.Lattices.Heights（3主） | 7 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes（4上） | New.UpperBound.Divisibility.JetExponent（3上） | 7 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes（4上） | New.UpperBound.Divisibility.ChainValuation（3上） | 7 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | 7 |
| New.Determinant.Chain.NormOfChain（2下） | New.Determinant.AuxiliaryForms.PathData（3下） | 6 |
| New.OneLift.HeckeValues.TwistedRatio（2下） | New.Reduction.Lattices.Heights（3主） | 6 |
| New.Reduction.IntegralTargetForms（0b） | New.Reduction.Lattices.Heights（3主） | 5 |
| New.UpperBound.Divisibility.MarkedPrimes（4上） | New.UpperBound.Divisibility.JetExponent（3上） | 5 |
| New.Determinant.Chain.NormOfChain（2下） | New.Reduction.Lattices.Heights（3主） | 5 |
| New.UpperBound.Objects.PoincareMap（0b） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 5 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.Reduction.Lattices.Heights（3主） | 5 |
| New.Congruences.FitTwistsExist（4下） | New.Reduction.Lattices.Heights（3主） | 4 |
| New.Reduction.IntegralTargetForms（0b） | New.Determinant.Chain.NormOfChain（2下） | 3 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.UpperBound.Size.Estimates（3上） | 3 |
| New.UpperBound.Seesaw.SeesawIdentity（2上） | New.UpperBound.Size.ShortColumns（3上） | 3 |
| New.UpperBound.Kernels.DefiniteKernelSize（1） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 3 |
| New.UpperBound.Kernels.JetConjugatesAndBounds（1） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 3 |

## 4. 横向きの辺（橋渡しと誤差の制御の間など、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Congruences.FirstOrder.DenominatorBound（4下） | New.OneLift.TestedForms（2下） | 22 |
| New.Determinant.Chain.Moduli（2下） | New.Determinant.Twist.FitTwists（4下） | 19 |
| New.OneLift.ComparisonOperator.GluingMaps（2下） | New.Determinant.Twist.FitTwists（4下） | 13 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.TestedForms（2下） | 11 |
| New.Congruences.GaloisRepresentations.RowsFromEigensystems（4下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 10 |
| New.OneLift.HeckeValues.TwistedRatio（2下） | New.Determinant.Twist.FitTwists（4下） | 10 |
| New.Determinant.Chain.NormOfChain（2下） | New.Determinant.Twist.FitTwists（4下） | 8 |
| New.Spanning.Multiplicities.EqualMultiplicities（4B） | New.Determinant.Norms.AdjointThetaLift（2下） | 8 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.PeriodAtOne（2下） | 8 |
| New.Spanning.Unfolding.FillingAdmissible（4B） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 7 |
| New.Determinant.Chain.NormOfChain（2下） | New.Spanning.Multiplicities.EqualMultiplicities（4B） | 6 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.HeckeValues.CharacterLift（2下） | 6 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | 6 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 6 |
| New.Determinant.Norms.AdjointThetaLift（2下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 5 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.TwistedRatio（2下） | 5 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.ComparisonOperator.ExchangeData（2下） | 5 |
| New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 5 |
| New.Congruences.GaloisRepresentations.AttachedRepresentations（4下） | New.OneLift.HeckeValues.CharacterLift（2下） | 5 |
| New.Determinant.Twist.FitTwists（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 4 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 4 |
| New.Congruences.GaloisRepresentations.SelmerHypotheses（4下） | New.OneLift.TestedForms（2下） | 4 |
| New.Determinant.Twist.FitTwists（4下） | New.OneLift.HeckeValues.CharacterLift（2下） | 4 |
| New.Spanning.Unfolding.SeriesPeriod（4B） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 4 |
| New.Congruences.FitTwistsExist（4下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 4 |
| New.Spanning.Bessel.FillingData（4B） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 4 |
| New.OneLift.ComparisonOperator.FirstFactors（2下） | New.UpperBound.Seesaw.AdmissibleCombinations（2上） | 4 |
| New.Determinant.Twist.FitTwists（4下） | New.OneLift.TestedForms（2下） | 3 |
| New.Congruences.GaloisRepresentations.AttachedRepresentations（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 3 |
| New.Determinant.AuxiliaryForms.SpanningForms（3下） | New.UpperBound.Size.ShortColumns（3上） | 3 |


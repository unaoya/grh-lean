# 主不等式の閉包の New の宣言の、部への振り分け（grh）

生成：`study/tools/parts_assign.py`。振り分け表は AI の判断（`study/data/parts/parts-map-grh.csv`）。数は機械の集計。

New の宣言 9829、振り分けられなかったもの 0。

## 1. 部ごとの宣言の数

| 部 | 名前 | 順位 | 宣言 |
|---|---|---:|---:|
| 0 | 設定 | 0 | 491 |
| 0b | 対象 | 1 | 837 |
| 1 | jet の評価 | 2 | 710 |
| 2上 | 橋（上界） | 3 | 398 |
| 2下 | 橋（下界） | 3 | 1230 |
| 4上 | 誤差（単因子） | 3 | 622 |
| 4下 | 誤差（良いひねり） | 3 | 1644 |
| 4B | 定理 B | 3 | 3266 |
| 3上 | 上界の組み立て | 4 | 181 |
| 3下 | 下界の組み立て | 4 | 373 |
| 3主 | 格子と主不等式 | 5 | 77 |

## 2. 部の間の辺（行が使う側、列が使われる側）

| 使う＼使われる | 0 | 0b | 1 | 2上 | 2下 | 4上 | 4下 | 4B | 3上 | 3下 | 3主 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4126 |  | 5 |  |  |  |  |  |  |  |  |
| 0b | 4685 | 4672 | 21 | 5 | 22 |  |  |  |  |  | 14 |
| 1 | 3286 | 106 | 2049 |  | 94 |  |  |  | 3 |  |  |
| 2上 | 1403 | 1361 | 193 | 1622 | 3 |  |  | 1 | 1 |  |  |
| 2下 | 6502 | 4953 | 51 |  | 5098 |  |  | 16 | 3 |  |  |
| 4上 | 1335 | 342 | 23 |  |  | 3527 |  |  | 19 |  |  |
| 4下 | 4132 | 1127 | 6 |  | 100 |  | 8229 | 16 | 1 | 1 |  |
| 4B | 1977 | 1053 | 5 | 13 | 8 |  |  | 24969 |  | 3 |  |
| 3上 | 2992 | 1275 | 91 |  |  | 58 |  | 4 | 485 |  |  |
| 3下 | 3962 | 3069 | 53 | 1 | 516 |  | 5 | 6 | 6 | 1575 | 9 |
| 3主 | 520 | 393 |  | 2 | 4 | 8 |  | 24 | 24 | 1 | 353 |

辺 102617、逆向き 201（0.2%）、同じ順位の別の部の間（横向き）163（0.2%）。

## 3. 逆向きの辺（モジュールの組、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.CharacterLift（2下） | 43 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 41 |
| New.Reduction.IntegralTargetForms（0b） | New.Reduction.Lattices.TwistedLattice（3主） | 14 |
| New.UpperBound.Objects.Rows（0b） | New.UpperBound.Seesaw.AdmissibleCombinations（1） | 9 |
| New.Determinant.Twist.LongForms（3下） | New.Reduction.Lattices.TwistedLattice（3主） | 9 |
| New.UpperBound.Objects.Columns（0b） | New.UpperBound.Seesaw.AdmissibleCombinations（1） | 8 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes（4上） | New.UpperBound.Divisibility.JetExponent（3上） | 7 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes（4上） | New.UpperBound.Divisibility.ChainValuation（3上） | 7 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | 7 |
| New.UpperBound.Objects.PoincareMap（0b） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 5 |
| New.UpperBound.Divisibility.MarkedPrimes（4上） | New.UpperBound.Divisibility.JetExponent（3上） | 5 |
| New.Determinant.Twist.FitTwists（0b） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 4 |
| New.Determinant.Twist.FitTwists（0b） | New.OneLift.HeckeValues.CharacterLift（2下） | 4 |
| New.Determinant.AuxiliaryForms.PathData（0b） | New.OneLift.ComparisonOperator.ExchangeData（2下） | 3 |
| New.Reduction.IntegralTargetForms（0b） | New.Determinant.Chain.NormOfChain（2下） | 3 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.UpperBound.Size.Estimates（3上） | 3 |
| New.Determinant.Twist.FitTwists（0b） | New.OneLift.TestedForms（2下） | 3 |
| New.OneLift.HeckeValues.AlgebraicPartSize（1） | New.OneLift.HeckeValues.TwistedRatio（2下） | 2 |
| New.Spanning.SecondMoment.SpanningTheorem（4B） | New.Determinant.AuxiliaryForms.RegularParameters（3下） | 2 |
| New.UpperBound.Objects.Columns（0b） | New.Derivatives.Vacuum.IntegralVacuum（1） | 2 |
| New.Determinant.AuxiliaryForms.PathData（0b） | New.Determinant.Chain.SquareLaw（2下） | 2 |
| New.OneLift.ComparisonOperator.GluingMaps（2下） | New.UpperBound.Size.Estimates（3上） | 1 |
| New.Spanning.Bessel.FillingData（4B） | New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod（3下） | 1 |
| New.Reduction.Data.Magnitudes（0） | New.Derivatives.Vacuum.IntegralVacuum（1） | 1 |
| New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | New.UpperBound.Divisibility.ChainValuation（3上） | 1 |
| New.UpperBound.Size.ShortColumns（0b） | New.UpperBound.Kernels.JetConjugatesAndBounds（1） | 1 |
| New.Derivatives.Field.ChosenPlaces（0） | New.Derivatives.Vacuum.IntegralVacuum（1） | 1 |
| New.UpperBound.Objects.Columns（0b） | New.Derivatives.Vacuum.TightFrames（1） | 1 |
| New.UpperBound.Seesaw.SeesawIdentity（2上） | New.UpperBound.Divisibility.ChainValuation（3上） | 1 |
| New.Reduction.Data.LevelAndTwists（0） | New.Derivatives.Vacuum.IntegralVacuum（1） | 1 |
| New.UpperBound.Kernels.DefiniteKernelSize（1） | New.OneLift.ComparisonOperator.DeterminantProducts（2下） | 1 |
| New.Congruences.FitTwistsExist（4下） | New.UpperBound.Size.Estimates（3上） | 1 |
| New.Reduction.Data.AdmissibleData（0） | New.Derivatives.Vacuum.IntegralVacuum（1） | 1 |
| New.UpperBound.Objects.RowChain（0b） | New.Determinant.Chain.TriangleNorms（2下） | 1 |
| New.Reduction.Data.Sizes（0） | New.Derivatives.Vacuum.IntegralVacuum（1） | 1 |
| New.Congruences.GaloisRepresentations.RowsFromEigensystems（4下） | New.Determinant.AuxiliaryForms.RegularParameters（3下） | 1 |
| New.Determinant.Twist.FitTwists（0b） | New.Determinant.Norms.AdjointThetaLift（2下） | 1 |
| New.Reduction.IntegralTargetForms（0b） | New.Determinant.Chain.ChainNorms（2下） | 1 |
| New.OneLift.ComparisonOperator.FirstFactors（2下） | New.UpperBound.Size.Estimates（3上） | 1 |

## 4. 横向きの辺（橋渡しと誤差の制御の間など、多い順）

| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |
|---|---|---:|
| New.Congruences.FirstOrder.DenominatorBound（4下） | New.OneLift.TestedForms（2下） | 22 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.TestedForms（2下） | 11 |
| New.Congruences.GaloisRepresentations.RowsFromEigensystems（4下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 10 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.PeriodAtOne（2下） | 8 |
| New.Spanning.Multiplicities.EqualMultiplicities（4B） | New.Determinant.Norms.AdjointThetaLift（2下） | 8 |
| New.Spanning.Unfolding.FillingAdmissible（4B） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 7 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.AlgebraicPartIntegrality（2下） | 6 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 6 |
| New.Determinant.Chain.NormOfChain（2下） | New.Spanning.Multiplicities.EqualMultiplicities（4B） | 6 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.HeckeValues.CharacterLift（2下） | 6 |
| New.Congruences.GaloisRepresentations.AttachedRepresentations（4下） | New.OneLift.HeckeValues.CharacterLift（2下） | 5 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.HeckeValues.TwistedRatio（2下） | 5 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.ComparisonOperator.ExchangeData（2下） | 5 |
| New.Determinant.Norms.AdjointThetaLift（2下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 5 |
| New.Congruences.GaloisRepresentations.SelmerHypotheses（4下） | New.OneLift.TestedForms（2下） | 4 |
| New.Congruences.FitTwistsExist（4下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 4 |
| New.Spanning.Unfolding.SeriesPeriod（4B） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 4 |
| New.Congruences.FitTwistsExist（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 4 |
| New.Congruences.GaloisRepresentations.AttachedRepresentations（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 3 |
| New.Determinant.Chain.NormOfChain（2下） | New.Spanning.Multiplicities.HeckeEigensystems（4B） | 3 |
| New.Determinant.Twist.LongForms（3下） | New.Reduction.PrimeSums（3上） | 2 |
| New.Determinant.Twist.LongForms（3下） | New.UpperBound.Size.ArchimedeanSize（3上） | 2 |
| New.Congruences.FitTwistsExist（4下） | New.Determinant.Norms.AdjointThetaLift（2下） | 2 |
| New.Congruences.FitTwistsExist（4下） | New.Determinant.Chain.NormOfChain（2下） | 2 |
| New.Spanning.SecondMoment.SpanningTheorem（4B） | New.UpperBound.Seesaw.EdgePairEvaluation（2上） | 2 |
| New.Congruences.Selmer.LValueSystems（4下） | New.OneLift.HeckeValues.CharacterLiftNorm（2下） | 2 |
| New.Determinant.AuxiliaryForms.SpanningForms（3下） | New.UpperBound.Size.Estimates（3上） | 1 |
| New.OneLift.HeckeValues.TwistedValueHeights（3下） | New.UpperBound.Size.Estimates（3上） | 1 |
| New.Congruences.GaloisRepresentations.BaseLevelOfLabel（4下） | New.OneLift.FalseLifts.BottomOfTower（2下） | 1 |
| New.Congruences.Selmer.ClassSums（4下） | New.OneLift.ComparisonOperator.FirstFactors（2下） | 1 |


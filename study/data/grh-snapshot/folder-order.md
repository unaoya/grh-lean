# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 573
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Weil` < `Cohomology` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `CM` < `Cyclotomic` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 246099、うち逆向き 5384（2.2%）
- 逆向きの辺を持つファイル：102 / 573

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1197 |
| `Lib.Adelic` | `Lib.GLn` | 783 |
| `Lib.ClassField` | `Lib.Weil` | 620 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 380 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 347 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 321 |
| `Lib.Weil` | `Lib.GLn` | 307 |
| `Lib.Adelic` | `Lib.Weil` | 293 |
| `Lib.ClassField` | `Lib.PadicHodge` | 293 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 219 |
| `Lib.ClassField` | `Lib.GaloisRep` | 143 |
| `Lib.Adelic` | `Lib.Shimura` | 93 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 673 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 573 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 405 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 233 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 232 |
| `Lib.Adelic.Witt.IwasawaDecomposition` | 227 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 222 |
| `Lib.PadicHodge.Characters` | 215 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 196 |
| `Lib.Weil.CompactLift.ThetaKernelDefs` | 176 |
| `Lib.Weil.Lift` | 138 |
| `Lib.ClassField.HeckeCharacter.SplitTameCharacters` | 123 |

## New

- フォルダ 10、ファイル 327
- 並び（土台 → 上）：`Reduction` < `Foundation` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Derivatives` < `Spanning` < `Congruences` < `Main`
- フォルダの間の宣言の辺の重み 132302、うち逆向き 1442（1.1%）
- 逆向きの辺を持つファイル：38 / 327

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.Foundation` | 605 |
| `New.Reduction` | `New.UpperBound` | 343 |
| `New.UpperBound` | `New.Derivatives` | 268 |
| `New.Determinant` | `New.OneLift` | 82 |
| `New.OneLift` | `New.Derivatives` | 68 |
| `New.Reduction` | `New.Spanning` | 37 |
| `New.Reduction` | `New.Determinant` | 16 |
| `New.Determinant` | `New.Derivatives` | 13 |
| `New.Reduction` | `New.Derivatives` | 3 |
| `New.Determinant` | `New.Congruences` | 2 |
| `New.Foundation` | `New.Derivatives` | 2 |
| `New.Determinant` | `New.Appendix` | 2 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Reduction.ShortAndEnough` | 952 |
| `New.UpperBound.Kernels.ThetaLiftGauge` | 69 |
| `New.UpperBound.Kernels.JetConjugatesAndBounds` | 54 |
| `New.UpperBound.Divisibility.JetExponent` | 53 |
| `New.Determinant.Twist.FitTwists` | 42 |
| `New.Reduction.MainInequality` | 37 |
| `New.UpperBound.Divisibility.ChainValuation` | 26 |
| `New.OneLift.HeckeValues.TwistedValueHeights` | 22 |
| `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes` | 20 |
| `New.OneLift.HeckeValues.AlgebraicPartIntegrality` | 16 |
| `New.Determinant.AuxiliaryForms.LastPath` | 15 |
| `New.UpperBound.Kernels.DefiniteKernelSize` | 15 |


# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 536
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Cohomology` < `Weil` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `CM` < `Cyclotomic` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 237224、うち逆向き 8865（3.7%）
- 逆向きの辺を持つファイル：149 / 536

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1296 |
| `Lib.Adelic` | `Lib.GLn` | 820 |
| `Lib.General` | `Lib.Adelic` | 804 |
| `Lib.General` | `Lib.Cohomology` | 725 |
| `Lib.ClassField` | `Lib.Weil` | 616 |
| `Lib.ClassField` | `Lib.PadicHodge` | 513 |
| `Lib.General` | `Lib.ClassField` | 493 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 416 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 415 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 389 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 380 |
| `Lib.General` | `Lib.Weil` | 346 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 691 |
| `Lib.General.Algebra.LevelModulus` | 604 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 579 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 439 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 402 |
| `Lib.General.Algebra.CohomologyBaseChange` | 376 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 256 |
| `Lib.Adelic.Witt.IwasawaDecomposition` | 248 |
| `Lib.General.Groups.ProfiniteCharacters` | 246 |
| `Lib.General.Algebra.CartanMap` | 238 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 233 |
| `Lib.PadicHodge.Characters` | 217 |

## New

- フォルダ 10、ファイル 310
- 並び（土台 → 上）：`Reduction` < `Foundation` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Spanning` < `Congruences` < `Derivatives` < `Main`
- フォルダの間の宣言の辺の重み 127177、うち逆向き 1417（1.1%）
- 逆向きの辺を持つファイル：45 / 310

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.Foundation` | 529 |
| `New.Reduction` | `New.UpperBound` | 319 |
| `New.UpperBound` | `New.Derivatives` | 260 |
| `New.Determinant` | `New.OneLift` | 120 |
| `New.OneLift` | `New.Derivatives` | 65 |
| `New.Reduction` | `New.Spanning` | 34 |
| `New.Determinant` | `New.Spanning` | 25 |
| `New.Reduction` | `New.Determinant` | 16 |
| `New.UpperBound` | `New.Spanning` | 14 |
| `New.Determinant` | `New.Derivatives` | 13 |
| `New.Determinant` | `New.Appendix` | 11 |
| `New.OneLift` | `New.Spanning` | 4 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Reduction.ShortAndEnough` | 842 |
| `New.UpperBound.Kernels.ThetaLiftGauge` | 69 |
| `New.UpperBound.Divisibility.JetExponent` | 53 |
| `New.UpperBound.Kernels.JetConjugatesAndBounds` | 48 |
| `New.Determinant.Twist.FitTwists` | 42 |
| `New.Determinant.Exchange.ExplicitMatching` | 34 |
| `New.Reduction.MainInequality` | 29 |
| `New.UpperBound.Divisibility.ChainValuation` | 26 |
| `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes` | 20 |
| `New.OneLift.HeckeValues.TwistedValueHeights` | 19 |
| `New.Determinant.Chain.NormOfChain` | 18 |
| `New.Reduction.Data.LevelAndTwists` | 18 |


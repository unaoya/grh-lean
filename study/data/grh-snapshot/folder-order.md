# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 511
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Cohomology` < `Weil` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `CM` < `Cyclotomic` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 225353、うち逆向き 8988（4.0%）
- 逆向きの辺を持つファイル：149 / 511

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1296 |
| `Lib.Adelic` | `Lib.GLn` | 797 |
| `Lib.General` | `Lib.Adelic` | 761 |
| `Lib.General` | `Lib.Cohomology` | 735 |
| `Lib.ClassField` | `Lib.Weil` | 688 |
| `Lib.ClassField` | `Lib.PadicHodge` | 537 |
| `Lib.General` | `Lib.ClassField` | 486 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 417 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 408 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 389 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 382 |
| `Lib.Adelic` | `Lib.Weil` | 369 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 691 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 579 |
| `Lib.General.Algebra.LevelModulus` | 484 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 451 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 404 |
| `Lib.General.Algebra.CohomologyBaseChange` | 388 |
| `Lib.General.Algebra.CartanMap` | 264 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 256 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 255 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 247 |
| `Lib.Adelic.Witt.IwasawaDecomposition` | 243 |
| `Lib.PadicHodge.Characters` | 217 |

## New

- フォルダ 9、ファイル 307
- 並び（土台 → 上）：`Reduction` < `Derivatives` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Spanning` < `Congruences` < `Main`
- フォルダの間の宣言の辺の重み 117759、うち逆向き 1404（1.2%）
- 逆向きの辺を持つファイル：36 / 307

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.UpperBound` | 1097 |
| `New.Determinant` | `New.OneLift` | 116 |
| `New.Reduction` | `New.Spanning` | 42 |
| `New.Reduction` | `New.Derivatives` | 35 |
| `New.Derivatives` | `New.UpperBound` | 35 |
| `New.Determinant` | `New.Spanning` | 25 |
| `New.UpperBound` | `New.Spanning` | 14 |
| `New.Reduction` | `New.Determinant` | 13 |
| `New.Determinant` | `New.Appendix` | 11 |
| `New.UpperBound` | `New.OneLift` | 6 |
| `New.OneLift` | `New.Spanning` | 4 |
| `New.OneLift` | `New.Congruences` | 4 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Reduction.ShortAndEnough` | 881 |
| `New.Reduction.IntegralTargetForms` | 247 |
| `New.Determinant.Twist.FitTwists` | 42 |
| `New.Determinant.Exchange.ExplicitMatching` | 33 |
| `New.Reduction.MainInequality` | 27 |
| `New.Derivatives.Sharpness.Cases` | 20 |
| `New.Determinant.Chain.NormOfChain` | 18 |
| `New.Reduction.Data.LevelAndTwists` | 18 |
| `New.Determinant.Chain.Moduli` | 14 |
| `New.Derivatives.Sharpness.NearPairs` | 12 |
| `New.UpperBound.Size.ArchimedeanSize` | 12 |
| `New.Determinant.AuxiliaryForms.DeepLevelVanishing` | 9 |


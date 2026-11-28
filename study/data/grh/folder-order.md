# フォルダの並びと、逆向きの依存：`study/data/grh/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 495
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Cohomology` < `Weil` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `PadicComparison` < `CM` < `Cyclotomic` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 199348、うち逆向き 12396（6.2%）
- 逆向きの辺を持つファイル：193 / 495

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1591 |
| `Lib.General` | `Lib.Cohomology` | 1390 |
| `Lib.General` | `Lib.Adelic` | 977 |
| `Lib.Adelic` | `Lib.GLn` | 886 |
| `Lib.ClassField` | `Lib.PadicHodge` | 824 |
| `Lib.ClassField` | `Lib.Weil` | 696 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 596 |
| `Lib.Weil` | `Lib.Shimura` | 583 |
| `Lib.General` | `Lib.ClassField` | 491 |
| `Lib.Adelic` | `Lib.Weil` | 475 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 424 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 404 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 886 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 604 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 517 |
| `Lib.General.Algebra.LevelModulus` | 502 |
| `Lib.General.Algebra.CohomologyBaseChange` | 477 |
| `Lib.General.Geometry.EtaleCharts` | 465 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 462 |
| `Lib.Weil.Construction.ThetaDictionary` | 405 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 324 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 277 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 272 |
| `Lib.General.Algebra.CartanMap` | 264 |

## New

- フォルダ 9、ファイル 306
- 並び（土台 → 上）：`Reduction` < `Derivatives` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Spanning` < `Congruences` < `Main`
- フォルダの間の宣言の辺の重み 109683、うち逆向き 1432（1.3%）
- 逆向きの辺を持つファイル：36 / 306

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.UpperBound` | 1143 |
| `New.Determinant` | `New.OneLift` | 116 |
| `New.Reduction` | `New.Spanning` | 42 |
| `New.Reduction` | `New.Derivatives` | 30 |
| `New.Derivatives` | `New.UpperBound` | 29 |
| `New.Determinant` | `New.Spanning` | 25 |
| `New.UpperBound` | `New.Spanning` | 14 |
| `New.Reduction` | `New.Determinant` | 13 |
| `New.UpperBound` | `New.OneLift` | 6 |
| `New.Determinant` | `New.Appendix` | 5 |
| `New.OneLift` | `New.Spanning` | 4 |
| `New.OneLift` | `New.Congruences` | 4 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Reduction.ShortAndEnough` | 927 |
| `New.Reduction.IntegralTargetForms` | 247 |
| `New.Determinant.Twist.FitTwists` | 41 |
| `New.Determinant.Exchange.ExplicitMatching` | 33 |
| `New.Reduction.MainInequality` | 27 |
| `New.Derivatives.Sharpness.Cases` | 20 |
| `New.Reduction.Data.LevelAndTwists` | 18 |
| `New.Determinant.Chain.NormOfChain` | 18 |
| `New.Determinant.Chain.Moduli` | 14 |
| `New.UpperBound.Size.ArchimedeanSize` | 12 |
| `New.Determinant.Norms.AdjointThetaLift` | 9 |
| `New.Determinant.Twist.LongForms` | 7 |


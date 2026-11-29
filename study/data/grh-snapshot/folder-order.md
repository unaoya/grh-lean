# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 495
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Cohomology` < `Weil` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `PadicComparison` < `CM` < `Cyclotomic` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 200115、うち逆向き 12571（6.3%）
- 逆向きの辺を持つファイル：194 / 495

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1637 |
| `Lib.General` | `Lib.Cohomology` | 1391 |
| `Lib.General` | `Lib.Adelic` | 977 |
| `Lib.Adelic` | `Lib.GLn` | 898 |
| `Lib.ClassField` | `Lib.PadicHodge` | 818 |
| `Lib.ClassField` | `Lib.Weil` | 708 |
| `Lib.Weil` | `Lib.Shimura` | 609 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 596 |
| `Lib.General` | `Lib.ClassField` | 491 |
| `Lib.Adelic` | `Lib.Weil` | 483 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 432 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 428 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 891 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 598 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 587 |
| `Lib.General.Algebra.LevelModulus` | 502 |
| `Lib.General.Algebra.CohomologyBaseChange` | 480 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 474 |
| `Lib.General.Geometry.EtaleCharts` | 469 |
| `Lib.Weil.Construction.ThetaDictionary` | 431 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 324 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 277 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 272 |
| `Lib.General.Algebra.CartanMap` | 264 |

## New

- フォルダ 9、ファイル 306
- 並び（土台 → 上）：`Reduction` < `Derivatives` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Spanning` < `Congruences` < `Main`
- フォルダの間の宣言の辺の重み 116749、うち逆向き 1392（1.2%）
- 逆向きの辺を持つファイル：36 / 306

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.UpperBound` | 1097 |
| `New.Determinant` | `New.OneLift` | 116 |
| `New.Reduction` | `New.Spanning` | 42 |
| `New.Reduction` | `New.Derivatives` | 30 |
| `New.Derivatives` | `New.UpperBound` | 29 |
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
| `New.Determinant.Twist.FitTwists` | 41 |
| `New.Determinant.Exchange.ExplicitMatching` | 33 |
| `New.Reduction.MainInequality` | 27 |
| `New.Derivatives.Sharpness.Cases` | 20 |
| `New.Determinant.Chain.NormOfChain` | 18 |
| `New.Reduction.Data.LevelAndTwists` | 18 |
| `New.Determinant.Chain.Moduli` | 14 |
| `New.UpperBound.Size.ArchimedeanSize` | 12 |
| `New.Determinant.AuxiliaryForms.DeepLevelVanishing` | 9 |
| `New.Determinant.Norms.AdjointThetaLift` | 9 |


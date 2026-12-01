# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 587
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Weil` < `Cohomology` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `CM` < `Cyclotomic` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 246029、うち逆向き 5326（2.2%）
- 逆向きの辺を持つファイル：97 / 587

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1194 |
| `Lib.Adelic` | `Lib.GLn` | 878 |
| `Lib.ClassField` | `Lib.Weil` | 496 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 380 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 370 |
| `Lib.Weil` | `Lib.GLn` | 348 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 347 |
| `Lib.ClassField` | `Lib.PadicHodge` | 286 |
| `Lib.Adelic` | `Lib.Weil` | 275 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 188 |
| `Lib.Adelic` | `Lib.ClassField` | 102 |
| `Lib.Weil` | `Lib.Shimura` | 92 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 673 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 573 |
| `Lib.Adelic.AutomorphicForms.PAdicGauge` | 254 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 237 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 233 |
| `Lib.ClassField.HeckeCharacter.TameModulus` | 231 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 228 |
| `Lib.Adelic.HermitianIsometries.IwasawaDecomposition` | 227 |
| `Lib.Weil.CompactLift.ThetaKernelDefs` | 215 |
| `Lib.Adelic.AutomorphicForms.LevelForms` | 190 |
| `Lib.PadicHodge.Characters` | 184 |
| `Lib.Weil.Lift` | 164 |

## New

- フォルダ 10、ファイル 403
- 並び（土台 → 上）：`Reduction` < `Foundation` < `UpperBound` < `Determinant` < `OneLift` < `Appendix` < `Derivatives` < `Spanning` < `Congruences` < `Main`
- フォルダの間の宣言の辺の重み 133968、うち逆向き 1412（1.1%）
- 逆向きの辺を持つファイル：45 / 403

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Reduction` | `New.Foundation` | 550 |
| `New.Reduction` | `New.UpperBound` | 392 |
| `New.UpperBound` | `New.Derivatives` | 268 |
| `New.Determinant` | `New.OneLift` | 65 |
| `New.OneLift` | `New.Derivatives` | 64 |
| `New.Reduction` | `New.Spanning` | 34 |
| `New.Reduction` | `New.Determinant` | 16 |
| `New.Determinant` | `New.Derivatives` | 13 |
| `New.Reduction` | `New.Derivatives` | 3 |
| `New.Determinant` | `New.Congruences` | 2 |
| `New.Foundation` | `New.Derivatives` | 2 |
| `New.Determinant` | `New.Appendix` | 2 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Reduction.NormalizedPoincare` | 394 |
| `New.Reduction.TheoremA` | 238 |
| `New.Reduction.RamifiedSources` | 175 |
| `New.Reduction.EnoughForms` | 114 |
| `New.UpperBound.Kernels.ThetaLiftGauge` | 69 |
| `New.UpperBound.Kernels.JetConjugateBounds` | 54 |
| `New.UpperBound.Divisibility.JetExponent` | 53 |
| `New.Reduction.MainInequality` | 49 |
| `New.Determinant.Twist.Statement` | 34 |
| `New.UpperBound.Divisibility.ChainValuationBounds` | 26 |
| `New.OneLift.HeckeValues.TwistedValueHeights` | 22 |
| `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes` | 20 |


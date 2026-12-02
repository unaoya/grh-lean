# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 587
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Weil` < `Cohomology` < `PadicHodge` < `GLn` < `LocalGL` < `Shimura` < `GaloisRep` < `DiscreteSeries` < `Analytic` < `Base` < `CM` < `Cyclotomic` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 246025、うち逆向き 5322（2.2%）
- 逆向きの辺を持つファイル：97 / 587

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1194 |
| `Lib.Adelic` | `Lib.GLn` | 874 |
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
| `Lib.Adelic.HermitianIsometries.IwasawaDecomposition` | 227 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 224 |
| `Lib.Weil.CompactLift.ThetaKernelDefs` | 215 |
| `Lib.Adelic.AutomorphicForms.LevelForms` | 190 |
| `Lib.PadicHodge.Characters` | 184 |
| `Lib.Weil.Lift` | 164 |

## New

- フォルダ 19、ファイル 439
- 並び（土台 → 上）：`Setting` < `NumberTheory` < `YoungDiagram` < `AutomorphicForm` < `ThetaFunction` < `Lattice` < `ThetaLift` < `PoincareMap` < `JetEstimates` < `Exchange` < `GoodTwists` < `ElementaryDivisors` < `UpperBound` < `Criterion` < `LowerBound` < `Spanning` < `MainInequality` < `Main` < `OneSidedBound`
- フォルダの間の宣言の辺の重み 145542、うち逆向き 174（0.1%）
- 逆向きの辺を持つファイル：7 / 439

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.AutomorphicForm` | `New.Lattice` | 130 |
| `New.AutomorphicForm` | `New.ElementaryDivisors` | 44 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.AutomorphicForm.HeckeEdges` | 72 |
| `New.AutomorphicForm.HeckeEdgeCoordinates` | 48 |
| `New.AutomorphicForm.Spaces.GradedLiftSpaces` | 20 |
| `New.AutomorphicForm.RamifiedSourceForms.Integrality` | 19 |
| `New.AutomorphicForm.Levels.LevelPrimeColength` | 9 |
| `New.AutomorphicForm.Spaces.LiftTowerGrading` | 5 |
| `New.AutomorphicForm.Levels.SourceLevel` | 1 |


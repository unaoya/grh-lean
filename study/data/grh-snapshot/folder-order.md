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

- フォルダ 21、ファイル 660
- 並び（土台 → 上）：`Setting` < `NumberTheory` < `YoungDiagram` < `AutomorphicForm` < `ThetaLift` < `PoincareMap` < `GoodTwists` < `ProductFormula` < `ThetaFunction` < `LinearAlgebra` < `Exchange` < `JetEstimates` < `BesselPoincare` < `UpperBound` < `LowerBound` < `Criterion` < `MainInequality` < `DiscreteSeries` < `ElementaryDivisors` < `Main` < `OneSidedBound`
- フォルダの間の宣言の辺の重み 139891、うち逆向き 534（0.4%）
- 逆向きの辺を持つファイル：33 / 660

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.ThetaLift` | `New.ThetaFunction` | 210 |
| `New.AutomorphicForm` | `New.ElementaryDivisors` | 83 |
| `New.PoincareMap` | `New.DiscreteSeries` | 81 |
| `New.PoincareMap` | `New.LinearAlgebra` | 54 |
| `New.ThetaLift` | `New.ProductFormula` | 38 |
| `New.AutomorphicForm` | `New.ProductFormula` | 30 |
| `New.ThetaLift` | `New.JetEstimates` | 25 |
| `New.UpperBound` | `New.ElementaryDivisors` | 6 |
| `New.ProductFormula` | `New.LinearAlgebra` | 2 |
| `New.BesselPoincare` | `New.DiscreteSeries` | 2 |
| `New.LowerBound` | `New.DiscreteSeries` | 2 |
| `New.AutomorphicForm` | `New.LinearAlgebra` | 1 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 85 |
| `New.PoincareMap.RealPlace.LargeFunction` | 81 |
| `New.ThetaLift.Chains.VacuumDatumCombinations` | 45 |
| `New.ThetaLift.LowerRow.TargetLattice` | 38 |
| `New.ThetaLift.Kernels.SchurJetGauge` | 34 |
| `New.ThetaLift.Kernels.DefiniteKernelSize` | 25 |
| `New.ThetaLift.PairLifts.AlgebraicPartJetBounds` | 22 |
| `New.PoincareMap.AmplitudeBlocks.Moments` | 21 |
| `New.ThetaLift.PairLifts.AlgebraicPartIntegrality` | 20 |
| `New.ThetaLift.UpperRow.TranslationSupport` | 20 |
| `New.AutomorphicForm.SourceForms.Integrality` | 19 |
| `New.PoincareMap.NearIsometry` | 17 |


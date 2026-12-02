# フォルダの並びと、逆向きの依存：`study/data/grh-snapshot/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 18、ファイル 606
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `Weil` < `PadicHodge` < `Cohomology` < `LocalGL` < `DiscreteSeries` < `Shimura` < `GaloisRep` < `Base` < `Analytic` < `CM` < `Cyclotomic` < `GLn` < `PadicComparison` < `SiegelWeil` < `Speed`
- フォルダの間の宣言の辺の重み 254561、うち逆向き 3385（1.3%）
- 逆向きの辺を持つファイル：108 / 606

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1194 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 586 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 401 |
| `Lib.Adelic` | `Lib.Weil` | 263 |
| `Lib.PadicHodge` | `Lib.Cohomology` | 245 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 188 |
| `Lib.Adelic` | `Lib.ClassField` | 105 |
| `Lib.Weil` | `Lib.Shimura` | 77 |
| `Lib.Adelic` | `Lib.GLn` | 67 |
| `Lib.Weil` | `Lib.LocalGL` | 55 |
| `Lib.Weil` | `Lib.GLn` | 41 |
| `Lib.Shimura` | `Lib.GaloisRep` | 37 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.Cohomology.PointClass.ProjectiveNonvanishing` | 604 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 291 |
| `Lib.PadicHodge.Characters` | 232 |
| `Lib.Adelic.HermitianIsometries.IsotropicSplitting` | 196 |
| `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` | 164 |
| `Lib.Weil.Lift` | 164 |
| `Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic` | 139 |
| `Lib.Adelic.AutomorphicForms.RealConvolution` | 114 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 81 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 62 |
| `Lib.Weil.ThetaExpansions.ThetaDictionary` | 60 |
| `Lib.Adelic.TraceFormula.TraceComparison` | 59 |

## New

- フォルダ 21、ファイル 763
- 並び（土台 → 上）：`Setting` < `NumberTheory` < `YoungDiagram` < `AutomorphicForm` < `ThetaLift` < `PoincareMap` < `GoodTwists` < `ProductFormula` < `ThetaFunction` < `LinearAlgebra` < `Exchange` < `BesselPoincare` < `JetEstimates` < `HeckeColength` < `UpperBound` < `DiscreteSeries` < `LowerBound` < `Criterion` < `MainInequality` < `Main` < `OneSidedBound`
- フォルダの間の宣言の辺の重み 139908、うち逆向き 642（0.5%）
- 逆向きの辺を持つファイル：43 / 763

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.ThetaLift` | `New.ThetaFunction` | 201 |
| `New.PoincareMap` | `New.DiscreteSeries` | 91 |
| `New.AutomorphicForm` | `New.HeckeColength` | 83 |
| `New.AutomorphicForm` | `New.ThetaLift` | 65 |
| `New.PoincareMap` | `New.LinearAlgebra` | 54 |
| `New.ThetaLift` | `New.ProductFormula` | 41 |
| `New.AutomorphicForm` | `New.ProductFormula` | 39 |
| `New.ThetaLift` | `New.JetEstimates` | 25 |
| `New.ProductFormula` | `New.LinearAlgebra` | 22 |
| `New.Setting` | `New.NumberTheory` | 10 |
| `New.Setting` | `New.ThetaFunction` | 5 |
| `New.AutomorphicForm` | `New.LinearAlgebra` | 2 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.PoincareMap.RealPlace.StationaryBesselPoint` | 86 |
| `New.AutomorphicForm.SourceForms.HeckeEdgeCoordinates` | 85 |
| `New.ThetaLift.LowerRow.TargetLattice` | 41 |
| `New.AutomorphicForm.SourceForms.LevelPrimeColength` | 40 |
| `New.ThetaLift.Chains.VacuumDatumCombinations` | 37 |
| `New.ThetaLift.Kernels.SchurJetGauge` | 34 |
| `New.AutomorphicForm.SourceForms.LevelPrimeSourceForms` | 32 |
| `New.ThetaLift.PairLifts.AlgebraicPartJetBounds` | 22 |
| `New.ThetaLift.Kernels.DefiniteKernelSize` | 22 |
| `New.PoincareMap.AmplitudeBlocks.Moments` | 21 |
| `New.ThetaLift.PairLifts.AlgebraicPartIntegrality` | 20 |
| `New.ThetaLift.UpperRow.TranslationSupport` | 20 |


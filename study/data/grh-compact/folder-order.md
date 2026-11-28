# フォルダの並びと、逆向きの依存：`study/data/grh-compact/decls`

生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。

## Lib

- フォルダ 16、ファイル 573
- 並び（土台 → 上）：`General` < `Adelic` < `ClassField` < `PadicHodge` < `Weil` < `Cohomology` < `GLn` < `DiscreteSeries` < `Shimura` < `LocalGL` < `SiegelWeil` < `GaloisRep` < `Analytic` < `CM` < `Cyclotomic` < `PadicComparison`
- フォルダの間の宣言の辺の重み 164179、うち逆向き 10176（6.2%）
- 逆向きの辺を持つファイル：162 / 573

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 1735 |
| `Lib.General` | `Lib.Adelic` | 1155 |
| `Lib.General` | `Lib.Shimura` | 1042 |
| `Lib.Adelic` | `Lib.GLn` | 686 |
| `Lib.General` | `Lib.Cohomology` | 680 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 616 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 494 |
| `Lib.ClassField` | `Lib.Weil` | 488 |
| `Lib.Adelic` | `Lib.ClassField` | 443 |
| `Lib.ClassField` | `Lib.PadicHodge` | 437 |
| `Lib.General` | `Lib.ClassField` | 414 |
| `Lib.General` | `Lib.DiscreteSeries` | 312 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `Lib.General.Geometry.Lefschetz` | 765 |
| `Lib.General.NumberTheory.UpsilonValues` | 570 |
| `Lib.Adelic.CuspForms.BaseLevel` | 408 |
| `Lib.Cohomology.PointClass.LinePointClass` | 387 |
| `Lib.Cohomology.Etale.ConnectedComponents` | 384 |
| `Lib.ClassField.HeckeCharacter.LevelModulus` | 350 |
| `Lib.ClassField.LocalDuality.CrystallineDuality` | 286 |
| `Lib.Weil.CompactLift.RallisFormula` | 265 |
| `Lib.Cohomology.PointClass.GaloisRep` | 248 |
| `Lib.General.Geometry.ConstantFunctions` | 243 |
| `Lib.General.Algebra.CechDescent` | 239 |
| `Lib.General.Groups.ArtinDefs` | 217 |

## New

- フォルダ 22、ファイル 219
- 並び（土台 → 上）：`Data` < `Curve` < `Seesaw` < `Trace` < `Rows` < `DiscreteSeries` < `Exchange` < `RealPlace` < `Columns` < `Heights` < `Lift` < `Filling` < `Core` < `Selmer` < `Endgame` < `Forms` < `GaloisRep` < `Main` < `Patching` < `SiegelWeil` < `TwistedHecke` < `Weil`
- フォルダの間の宣言の辺の重み 77772、うち逆向き 4218（5.4%）
- 逆向きの辺を持つファイル：62 / 219

逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：

| 使う側 | 使われる側 | 宣言の辺 |
|---|---|---:|
| `New.Rows` | `New.Exchange` | 861 |
| `New.Seesaw` | `New.Exchange` | 562 |
| `New.Seesaw` | `New.Trace` | 549 |
| `New.Seesaw` | `New.Filling` | 487 |
| `New.RealPlace` | `New.Filling` | 441 |
| `New.Rows` | `New.Selmer` | 336 |
| `New.Seesaw` | `New.Columns` | 259 |
| `New.Data` | `New.Seesaw` | 98 |
| `New.Columns` | `New.TwistedHecke` | 79 |
| `New.Exchange` | `New.Forms` | 75 |
| `New.DiscreteSeries` | `New.Filling` | 59 |
| `New.Trace` | `New.Exchange` | 56 |

逆向きの辺の多いファイル（上位 12）：

| ファイル | 逆向きの宣言の辺 |
|---|---:|
| `New.Seesaw.BesselGeneric` | 511 |
| `New.Rows.HeckeValueHeight` | 435 |
| `New.Rows.Separation` | 349 |
| `New.Seesaw.PairTensorData` | 317 |
| `New.Seesaw.GradingsOfY` | 280 |
| `New.Seesaw.UnfoldingStages` | 259 |
| `New.Seesaw.GoodDatumExists` | 222 |
| `New.RealPlace.VolumeKernel` | 189 |
| `New.Rows.MonomialCoefficientVector` | 183 |
| `New.Seesaw.SeesawTheorem` | 153 |
| `New.Seesaw.LiftCharacters` | 145 |
| `New.Rows.LiftVolumeHeight` | 107 |


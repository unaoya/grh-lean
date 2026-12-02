# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1366
- 宣言（自動で作られたものを含む）：69698
- 宣言（親に寄せた後）：29262（定理 21816、定義 6948、帰納型・構造体 498、opaque 0、axiom 0）
- うち instance 1052、private 1217、docstring あり 26010
- New.grh の閉包に入る宣言（親に寄せた後）：28313（96.8%）。届かない：949
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 144 | 3137 | 2410 | 687 | 40 | 37 | 2878 | 3090 | 99% |
| `Lib.General` | 115 | 2795 | 2066 | 674 | 55 | 184 | 2306 | 2695 | 96% |
| `Lib.Adelic` | 95 | 2490 | 1892 | 566 | 32 | 182 | 2059 | 2389 | 96% |
| `Lib.Weil` | 69 | 2118 | 1584 | 502 | 32 | 53 | 1854 | 2029 | 96% |
| `New.GoodTwists` | 71 | 1828 | 1351 | 429 | 48 | 8 | 1704 | 1785 | 98% |
| `New.LowerBound` | 84 | 1558 | 1029 | 506 | 23 | 16 | 1434 | 1495 | 96% |
| `Lib.DiscreteSeries` | 42 | 1429 | 1162 | 247 | 20 | 35 | 1271 | 1400 | 98% |
| `Lib.Shimura` | 44 | 1388 | 1071 | 270 | 47 | 52 | 1274 | 1326 | 96% |
| `Lib.ClassField` | 53 | 1301 | 974 | 299 | 28 | 83 | 1166 | 1268 | 97% |
| `Lib.PadicHodge` | 27 | 1142 | 854 | 271 | 17 | 149 | 953 | 1091 | 96% |
| `Lib.Cohomology` | 36 | 1138 | 770 | 340 | 28 | 36 | 1009 | 1071 | 94% |
| `New.ThetaLift` | 85 | 1034 | 690 | 329 | 15 | 8 | 985 | 1004 | 97% |
| `New.NumberTheory` | 77 | 978 | 717 | 244 | 17 | 23 | 858 | 943 | 96% |
| `Lib.GaloisRep` | 34 | 812 | 649 | 138 | 25 | 18 | 755 | 793 | 98% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.Exchange` | 26 | 496 | 363 | 127 | 6 | 0 | 475 | 480 | 97% |
| `New.ThetaFunction` | 36 | 449 | 349 | 94 | 6 | 1 | 432 | 447 | 100% |
| `New.AutomorphicForm` | 55 | 407 | 290 | 116 | 1 | 7 | 385 | 391 | 96% |
| `New.HeckeColength` | 25 | 368 | 260 | 102 | 6 | 1 | 311 | 358 | 97% |
| `New.DiscreteSeries` | 10 | 325 | 264 | 54 | 7 | 0 | 300 | 323 | 99% |
| `New.YoungDiagram` | 38 | 305 | 210 | 92 | 3 | 12 | 278 | 288 | 94% |
| `New.Setting` | 11 | 279 | 199 | 77 | 3 | 68 | 249 | 276 | 99% |
| `New.LinearAlgebra` | 22 | 252 | 198 | 51 | 3 | 1 | 223 | 230 | 91% |
| `New.UpperBound` | 32 | 244 | 166 | 77 | 1 | 0 | 215 | 230 | 94% |
| `Lib.LocalGL` | 7 | 212 | 182 | 29 | 1 | 7 | 193 | 210 | 99% |
| `New.JetEstimates` | 19 | 171 | 102 | 66 | 3 | 2 | 141 | 159 | 93% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `Lib.GLn` | 5 | 145 | 97 | 45 | 3 | 0 | 135 | 140 | 97% |
| `New.BesselPoincare` | 7 | 95 | 76 | 19 | 0 | 3 | 86 | 94 | 99% |
| `New.ProductFormula` | 8 | 83 | 51 | 30 | 2 | 3 | 69 | 75 | 90% |
| `New.OneSidedBound` | 1 | 9 | 9 | 0 | 0 | 0 | 9 | 9 | 100% |
| `New.MainInequality` | 3 | 8 | 7 | 1 | 0 | 0 | 8 | 8 | 100% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 0 | 0% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `Lib.Speed` | 1 | 2 | 1 | 1 | 0 | 0 | 2 | 2 | 100% |
| `New.Main` | 1 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0% |
| `Lib.Base` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |
| `New.Criterion` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |

## 根からの距離の分布（閉包の中）

| 距離 | 宣言 |
|---:|---:|
| 0 | 1 |
| 1 | 6 |
| 2 | 20 |
| 3 | 31 |
| 4 | 55 |
| 5 | 280 |
| 6 | 653 |
| 7 | 1124 |
| 8 | 1541 |
| 9 | 1972 |
| 10 | 2187 |
| 11 | 2258 |
| 12 | 2424 |
| 13 | 2153 |
| 14 | 2069 |
| 15 | 1870 |
| 16 | 1569 |
| 17 | 1314 |
| 18 | 1066 |
| 19 | 987 |
| 20 | 917 |
| 21 | 956 |
| 22 | 909 |
| 23 | 734 |
| 24 | 539 |
| 25 | 280 |
| 26 | 185 |
| 27 | 117 |
| 28 | 57 |
| 29 | 34 |
| 30 | 4 |
| 31 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `Lib.Shimura.Deformation.TangentBound` | 20 | 24 |
| `New.LowerBound.GridPaths.Paths` | 16 | 41 |
| `Lib.Adelic.Unitary.Defs` | 16 | 97 |
| `New.LinearAlgebra.TruncatedColength` | 16 | 1 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.General.Topology` | 10 | 29 |
| `Lib.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `Lib.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 57 |
| `Lib.Weil.ExchangeCharacters.SplittingCharacters` | 8 | 3 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 87 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `New.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 18 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `New.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `New.LowerBound.GridPaths.PathData` | 6 | 96 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `Lib.Weil.DualPair.ThetaLiftConvergence` | 6 | 33 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.Weil.Fock.Basic` | 6 | 60 |


# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1293
- 宣言（自動で作られたものを含む）：69558
- 宣言（親に寄せた後）：29198（定理 21764、定義 6936、帰納型・構造体 498、opaque 0、axiom 0）
- うち instance 1052、private 1197、docstring あり 25947
- New.grh の閉包に入る宣言（親に寄せた後）：28249（96.7%）。届かない：949
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 116 | 3131 | 2405 | 686 | 40 | 37 | 2872 | 3085 | 99% |
| `Lib.General` | 106 | 2508 | 1857 | 598 | 53 | 177 | 2054 | 2417 | 96% |
| `Lib.Adelic` | 86 | 2253 | 1722 | 502 | 29 | 174 | 1874 | 2155 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2159 | 96% |
| `New.GoodTwists` | 70 | 1823 | 1346 | 429 | 48 | 8 | 1695 | 1780 | 98% |
| `New.LowerBound` | 81 | 1553 | 1025 | 505 | 23 | 16 | 1427 | 1492 | 96% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.NumberTheory` | 73 | 1014 | 740 | 257 | 17 | 30 | 894 | 979 | 97% |
| `New.ThetaLift` | 73 | 1003 | 675 | 313 | 15 | 7 | 956 | 976 | 97% |
| `Lib.GaloisRep` | 31 | 763 | 606 | 134 | 23 | 18 | 708 | 744 | 98% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.Exchange` | 26 | 477 | 348 | 123 | 6 | 0 | 466 | 461 | 97% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `New.ThetaFunction` | 32 | 434 | 338 | 90 | 6 | 1 | 410 | 432 | 100% |
| `New.AutomorphicForm` | 55 | 412 | 295 | 116 | 1 | 7 | 390 | 391 | 95% |
| `New.ElementaryDivisors` | 25 | 368 | 260 | 102 | 6 | 1 | 311 | 358 | 97% |
| `New.DiscreteSeries` | 9 | 319 | 259 | 54 | 6 | 0 | 294 | 317 | 99% |
| `New.YoungDiagram` | 34 | 295 | 202 | 89 | 4 | 12 | 270 | 278 | 94% |
| `New.Setting` | 11 | 265 | 183 | 79 | 3 | 62 | 235 | 262 | 99% |
| `New.LinearAlgebra` | 22 | 252 | 198 | 51 | 3 | 1 | 223 | 230 | 91% |
| `New.UpperBound` | 32 | 246 | 167 | 78 | 1 | 0 | 217 | 232 | 94% |
| `Lib.LocalGL` | 6 | 173 | 146 | 26 | 1 | 5 | 161 | 171 | 99% |
| `New.JetEstimates` | 19 | 172 | 102 | 67 | 3 | 2 | 142 | 160 | 93% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `New.BesselPoincare` | 7 | 97 | 78 | 19 | 0 | 3 | 88 | 96 | 99% |
| `New.ProductFormula` | 8 | 84 | 52 | 30 | 2 | 3 | 70 | 75 | 89% |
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
| 6 | 650 |
| 7 | 1130 |
| 8 | 1547 |
| 9 | 1963 |
| 10 | 2184 |
| 11 | 2268 |
| 12 | 2416 |
| 13 | 2144 |
| 14 | 2050 |
| 15 | 1856 |
| 16 | 1562 |
| 17 | 1310 |
| 18 | 1051 |
| 19 | 985 |
| 20 | 919 |
| 21 | 960 |
| 22 | 911 |
| 23 | 734 |
| 24 | 538 |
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
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `New.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 18 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `New.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `New.LowerBound.GridPaths.PathData` | 6 | 97 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `Lib.Weil.DualPair.ThetaLiftConvergence` | 6 | 33 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.Weil.Fock.Basic` | 6 | 60 |


# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1006
- 宣言（自動で作られたものを含む）：68742
- 宣言（親に寄せた後）：28651（定理 21393、定義 6762、帰納型・構造体 496、opaque 0、axiom 0）
- うち instance 1049、private 1072、docstring あり 25475
- New.grh の閉包に入る宣言（親に寄せた後）：27788（97.0%）。届かない：863
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 95 | 3219 | 2477 | 697 | 45 | 39 | 2952 | 3168 | 98% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2151 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2160 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.GoodTwists` | 57 | 1906 | 1423 | 435 | 48 | 9 | 1784 | 1852 | 97% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `New.LowerBound` | 37 | 1425 | 944 | 459 | 22 | 13 | 1315 | 1383 | 97% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `New.ThetaLift` | 34 | 838 | 551 | 273 | 14 | 7 | 796 | 822 | 98% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `New.NumberTheory` | 35 | 654 | 480 | 159 | 15 | 25 | 569 | 632 | 97% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `New.ElementaryDivisors` | 11 | 603 | 422 | 171 | 10 | 5 | 516 | 585 | 97% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `New.JetEstimates` | 17 | 436 | 323 | 106 | 7 | 3 | 388 | 425 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.Spanning` | 18 | 380 | 311 | 68 | 1 | 1 | 350 | 376 | 99% |
| `New.ThetaFunction` | 12 | 368 | 269 | 95 | 4 | 3 | 351 | 364 | 99% |
| `New.Exchange` | 17 | 356 | 259 | 93 | 4 | 0 | 349 | 348 | 98% |
| `New.UpperBound` | 23 | 346 | 243 | 102 | 1 | 0 | 335 | 337 | 97% |
| `New.Setting` | 8 | 252 | 175 | 74 | 3 | 62 | 226 | 250 | 99% |
| `New.YoungDiagram` | 12 | 240 | 161 | 75 | 4 | 12 | 215 | 235 | 98% |
| `New.AutomorphicForm` | 25 | 206 | 148 | 57 | 1 | 5 | 192 | 203 | 99% |
| `New.Lattice` | 10 | 176 | 122 | 51 | 3 | 3 | 157 | 169 | 96% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `New.OneSidedBound` | 1 | 9 | 9 | 0 | 0 | 0 | 9 | 9 | 100% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 0 | 0% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `Lib.Speed` | 1 | 2 | 1 | 1 | 0 | 0 | 2 | 2 | 100% |
| `New.Main` | 1 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0% |
| `Lib.Base` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |
| `New.MainInequality` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |
| `New.Criterion` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |

## 根からの距離の分布（閉包の中）

| 距離 | 宣言 |
|---:|---:|
| 0 | 1 |
| 1 | 6 |
| 2 | 20 |
| 3 | 31 |
| 4 | 53 |
| 5 | 169 |
| 6 | 316 |
| 7 | 518 |
| 8 | 807 |
| 9 | 1166 |
| 10 | 1473 |
| 11 | 1907 |
| 12 | 2277 |
| 13 | 2471 |
| 14 | 2333 |
| 15 | 2062 |
| 16 | 1839 |
| 17 | 1505 |
| 18 | 1186 |
| 19 | 1056 |
| 20 | 1145 |
| 21 | 1229 |
| 22 | 1071 |
| 23 | 894 |
| 24 | 780 |
| 25 | 519 |
| 26 | 375 |
| 27 | 239 |
| 28 | 119 |
| 29 | 100 |
| 30 | 53 |
| 31 | 50 |
| 32 | 11 |
| 33 | 6 |
| 34 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `Lib.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Lib.Adelic.Unitary.Defs` | 16 | 97 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.General.Topology` | 10 | 29 |
| `Lib.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `Lib.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 57 |
| `New.GoodTwists.LocalLoss.CrystallineDefect` | 8 | 21 |
| `New.JetEstimates.Divisibility.NullFrames` | 8 | 38 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `New.LowerBound.Chain.GridPaths` | 7 | 48 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.PoincareMap.BesselFunctions.Basic.BesselBasic` | 6 | 108 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `Lib.Weil.DualPair.ThetaLiftConvergence` | 6 | 33 |
| `New.GoodTwists.Selmer.SelmerData` | 6 | 76 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.Weil.Fock.Basic` | 6 | 60 |
| `Lib.PadicHodge.Crystalline.Basic` | 5 | 53 |


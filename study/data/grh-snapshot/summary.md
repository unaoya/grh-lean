# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1030
- 宣言（自動で作られたものを含む）：68786
- 宣言（親に寄せた後）：28648（定理 21397、定義 6756、帰納型・構造体 495、opaque 0、axiom 0）
- うち instance 1049、private 1074、docstring あり 25469
- New.grh の閉包に入る宣言（親に寄せた後）：27782（97.0%）。届かない：866
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 95 | 3219 | 2477 | 697 | 45 | 39 | 2952 | 3168 | 98% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2152 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2160 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.GoodTwists` | 57 | 1906 | 1423 | 435 | 48 | 9 | 1784 | 1852 | 97% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `New.LowerBound` | 37 | 1425 | 944 | 459 | 22 | 13 | 1315 | 1383 | 97% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.ThetaLift` | 41 | 866 | 576 | 276 | 14 | 7 | 824 | 847 | 98% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `New.NumberTheory` | 41 | 733 | 529 | 189 | 15 | 25 | 645 | 714 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.ElementaryDivisors` | 10 | 543 | 386 | 149 | 8 | 5 | 462 | 528 | 97% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `New.JetEstimates` | 21 | 452 | 336 | 109 | 7 | 3 | 404 | 441 | 98% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.Spanning` | 18 | 380 | 311 | 68 | 1 | 1 | 350 | 376 | 99% |
| `New.ThetaFunction` | 12 | 367 | 268 | 95 | 4 | 3 | 350 | 363 | 99% |
| `New.Exchange` | 17 | 356 | 259 | 93 | 4 | 0 | 349 | 348 | 98% |
| `New.AutomorphicForm` | 32 | 314 | 224 | 88 | 2 | 5 | 293 | 308 | 98% |
| `New.YoungDiagram` | 15 | 262 | 179 | 79 | 4 | 12 | 235 | 257 | 98% |
| `New.Setting` | 9 | 256 | 176 | 77 | 3 | 62 | 230 | 254 | 99% |
| `New.Lattice` | 11 | 178 | 122 | 53 | 3 | 3 | 159 | 171 | 96% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `New.UpperBound` | 19 | 145 | 102 | 42 | 1 | 0 | 137 | 132 | 91% |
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
| 6 | 305 |
| 7 | 484 |
| 8 | 779 |
| 9 | 1174 |
| 10 | 1576 |
| 11 | 2080 |
| 12 | 2325 |
| 13 | 2507 |
| 14 | 2311 |
| 15 | 2022 |
| 16 | 1804 |
| 17 | 1474 |
| 18 | 1137 |
| 19 | 1026 |
| 20 | 1121 |
| 21 | 1209 |
| 22 | 1039 |
| 23 | 881 |
| 24 | 775 |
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


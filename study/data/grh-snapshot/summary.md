# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1188
- 宣言（自動で作られたものを含む）：69051
- 宣言（親に寄せた後）：28896（定理 21566、定義 6831、帰納型・構造体 499、opaque 0、axiom 0）
- うち instance 1050、private 1124、docstring あり 25692
- New.grh の閉包に入る宣言（親に寄せた後）：28009（96.9%）。届かない：887
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 107 | 2992 | 2296 | 657 | 39 | 37 | 2751 | 2956 | 99% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2152 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2159 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.GoodTwists` | 68 | 1870 | 1373 | 446 | 51 | 9 | 1736 | 1817 | 97% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `New.LowerBound` | 78 | 1444 | 963 | 461 | 20 | 14 | 1332 | 1395 | 97% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.ThetaLift` | 55 | 979 | 662 | 300 | 17 | 8 | 937 | 957 | 98% |
| `New.NumberTheory` | 59 | 859 | 625 | 218 | 16 | 25 | 761 | 829 | 97% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.ThetaFunction` | 20 | 526 | 400 | 120 | 6 | 3 | 496 | 523 | 99% |
| `New.ElementaryDivisors` | 23 | 482 | 350 | 125 | 7 | 4 | 407 | 476 | 99% |
| `New.Exchange` | 26 | 464 | 342 | 116 | 6 | 0 | 451 | 451 | 97% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.AutomorphicForm` | 38 | 344 | 249 | 93 | 2 | 5 | 321 | 334 | 97% |
| `New.DiscreteSeries` | 9 | 319 | 259 | 54 | 6 | 0 | 294 | 317 | 99% |
| `New.Lattice` | 20 | 309 | 223 | 82 | 4 | 4 | 276 | 298 | 96% |
| `New.YoungDiagram` | 25 | 292 | 199 | 89 | 4 | 12 | 268 | 275 | 94% |
| `New.Setting` | 10 | 264 | 183 | 78 | 3 | 62 | 234 | 261 | 99% |
| `New.UpperBound` | 25 | 208 | 141 | 66 | 1 | 0 | 187 | 197 | 95% |
| `New.JetEstimates` | 18 | 158 | 101 | 54 | 3 | 2 | 138 | 146 | 92% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `New.BesselPoincare` | 7 | 98 | 79 | 19 | 0 | 3 | 88 | 97 | 99% |
| `New.LinearAlgebra` | 3 | 35 | 30 | 5 | 0 | 0 | 28 | 34 | 97% |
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
| 4 | 53 |
| 5 | 257 |
| 6 | 546 |
| 7 | 976 |
| 8 | 1363 |
| 9 | 1865 |
| 10 | 2148 |
| 11 | 2298 |
| 12 | 2479 |
| 13 | 2173 |
| 14 | 2066 |
| 15 | 1904 |
| 16 | 1593 |
| 17 | 1329 |
| 18 | 1028 |
| 19 | 997 |
| 20 | 1002 |
| 21 | 1013 |
| 22 | 909 |
| 23 | 733 |
| 24 | 538 |
| 25 | 281 |
| 26 | 184 |
| 27 | 119 |
| 28 | 58 |
| 29 | 34 |
| 30 | 4 |
| 31 | 1 |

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
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `New.LowerBound.GridPaths.Paths` | 7 | 48 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 90 |
| `New.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 18 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `New.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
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


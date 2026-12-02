# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1069
- 宣言（自動で作られたものを含む）：68718
- 宣言（親に寄せた後）：28655（定理 21419、定義 6743、帰納型・構造体 493、opaque 0、axiom 0）
- うち instance 1049、private 1082、docstring あり 25477
- New.grh の閉包に入る宣言（親に寄せた後）：27754（96.9%）。届かない：901
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 95 | 3221 | 2478 | 698 | 45 | 39 | 2954 | 3169 | 98% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2152 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2160 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.GoodTwists` | 57 | 1900 | 1420 | 433 | 47 | 9 | 1778 | 1847 | 97% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `New.LowerBound` | 37 | 1424 | 941 | 461 | 22 | 13 | 1314 | 1383 | 97% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.ThetaLift` | 49 | 908 | 605 | 288 | 15 | 8 | 865 | 887 | 98% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `New.NumberTheory` | 49 | 804 | 587 | 201 | 16 | 25 | 709 | 781 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.ThetaFunction` | 20 | 516 | 392 | 118 | 6 | 3 | 486 | 511 | 99% |
| `New.ElementaryDivisors` | 23 | 484 | 352 | 125 | 7 | 4 | 408 | 476 | 98% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.Spanning` | 18 | 380 | 311 | 68 | 1 | 1 | 350 | 374 | 98% |
| `New.Exchange` | 18 | 359 | 261 | 94 | 4 | 0 | 352 | 351 | 98% |
| `New.AutomorphicForm` | 33 | 322 | 230 | 90 | 2 | 5 | 298 | 313 | 97% |
| `New.YoungDiagram` | 16 | 267 | 181 | 82 | 4 | 12 | 240 | 262 | 98% |
| `New.Setting` | 9 | 256 | 176 | 77 | 3 | 62 | 230 | 254 | 99% |
| `New.Lattice` | 15 | 211 | 151 | 57 | 3 | 4 | 190 | 188 | 89% |
| `New.JetEstimates` | 16 | 191 | 129 | 59 | 3 | 2 | 166 | 182 | 95% |
| `New.UpperBound` | 19 | 166 | 120 | 45 | 1 | 0 | 157 | 136 | 82% |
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
| 5 | 192 |
| 6 | 344 |
| 7 | 530 |
| 8 | 828 |
| 9 | 1306 |
| 10 | 1656 |
| 11 | 1999 |
| 12 | 2346 |
| 13 | 2485 |
| 14 | 2294 |
| 15 | 1900 |
| 16 | 1732 |
| 17 | 1406 |
| 18 | 1131 |
| 19 | 1016 |
| 20 | 1116 |
| 21 | 1207 |
| 22 | 1028 |
| 23 | 879 |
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
| `New.Lattice.TwistedLattice` | 14 | 47 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.General.Topology` | 10 | 29 |
| `Lib.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `Lib.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 57 |
| `New.UpperBound.NormalizedPoincare` | 9 | 2 |
| `New.GoodTwists.LocalLoss.CrystallineDefect` | 8 | 21 |
| `New.JetEstimates.Divisibility.NullFrames` | 8 | 28 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `New.UpperBound.TheoremAIndex` | 7 | 7 |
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


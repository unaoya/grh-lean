# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1076
- 宣言（自動で作られたものを含む）：68645
- 宣言（親に寄せた後）：28664（定理 21427、定義 6744、帰納型・構造体 493、opaque 0、axiom 0）
- うち instance 1049、private 1097、docstring あり 25483
- New.grh の閉包に入る宣言（親に寄せた後）：27800（97.0%）。届かない：864
- 根からの最短距離の最大：33
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 95 | 3226 | 2483 | 698 | 45 | 39 | 2958 | 3174 | 98% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2152 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2160 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.GoodTwists` | 64 | 1911 | 1438 | 426 | 47 | 9 | 1791 | 1859 | 97% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `New.LowerBound` | 37 | 1425 | 938 | 465 | 22 | 13 | 1315 | 1385 | 97% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.ThetaLift` | 49 | 914 | 609 | 290 | 15 | 8 | 871 | 893 | 98% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `New.NumberTheory` | 49 | 804 | 587 | 201 | 16 | 25 | 709 | 780 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.ThetaFunction` | 20 | 516 | 392 | 118 | 6 | 3 | 486 | 514 | 100% |
| `New.ElementaryDivisors` | 23 | 484 | 352 | 125 | 7 | 4 | 408 | 476 | 98% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.Spanning` | 18 | 387 | 317 | 69 | 1 | 1 | 353 | 379 | 98% |
| `New.Exchange` | 18 | 359 | 261 | 94 | 4 | 0 | 352 | 351 | 98% |
| `New.AutomorphicForm` | 33 | 323 | 231 | 90 | 2 | 5 | 299 | 314 | 97% |
| `New.YoungDiagram` | 16 | 265 | 179 | 82 | 4 | 12 | 240 | 260 | 98% |
| `New.Setting` | 9 | 263 | 183 | 77 | 3 | 62 | 233 | 261 | 99% |
| `New.Lattice` | 15 | 196 | 138 | 55 | 3 | 4 | 176 | 188 | 96% |
| `New.JetEstimates` | 16 | 191 | 129 | 59 | 3 | 2 | 166 | 182 | 95% |
| `New.UpperBound` | 19 | 154 | 105 | 48 | 1 | 0 | 146 | 144 | 94% |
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
| 5 | 204 |
| 6 | 359 |
| 7 | 567 |
| 8 | 905 |
| 9 | 1443 |
| 10 | 1815 |
| 11 | 2289 |
| 12 | 2578 |
| 13 | 2560 |
| 14 | 2223 |
| 15 | 1781 |
| 16 | 1545 |
| 17 | 1271 |
| 18 | 1185 |
| 19 | 1170 |
| 20 | 1267 |
| 21 | 1217 |
| 22 | 954 |
| 23 | 781 |
| 24 | 523 |
| 25 | 414 |
| 26 | 275 |
| 27 | 133 |
| 28 | 94 |
| 29 | 50 |
| 30 | 57 |
| 31 | 18 |
| 32 | 9 |
| 33 | 2 |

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
| `New.GoodTwists.LocalLoss.CrystallineDefect` | 8 | 19 |
| `New.JetEstimates.Divisibility.NullFrames` | 8 | 28 |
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


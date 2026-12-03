# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1417
- 宣言（自動で作られたものを含む）：69928
- 宣言（親に寄せた後）：29353（定理 21844、定義 7010、帰納型・構造体 499、opaque 0、axiom 0）
- うち instance 1052、private 1239、docstring あり 26109
- New.grh の閉包に入る宣言（親に寄せた後）：28410（96.8%）。届かない：943
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.PoincareMap` | 168 | 3136 | 2404 | 692 | 40 | 37 | 2876 | 3094 | 99% |
| `Lib.General` | 116 | 2795 | 2066 | 674 | 55 | 183 | 2307 | 2694 | 96% |
| `Lib.Adelic` | 95 | 2490 | 1892 | 566 | 32 | 182 | 2059 | 2389 | 96% |
| `Lib.Weil` | 70 | 2130 | 1590 | 507 | 33 | 54 | 1863 | 2039 | 96% |
| `New.GoodTwists` | 79 | 1831 | 1352 | 431 | 48 | 8 | 1709 | 1788 | 98% |
| `New.LowerBound` | 84 | 1552 | 1019 | 510 | 23 | 16 | 1428 | 1504 | 97% |
| `Lib.DiscreteSeries` | 42 | 1425 | 1158 | 247 | 20 | 35 | 1267 | 1400 | 98% |
| `Lib.Shimura` | 44 | 1387 | 1070 | 270 | 47 | 52 | 1274 | 1326 | 96% |
| `Lib.ClassField` | 53 | 1301 | 974 | 299 | 28 | 83 | 1166 | 1268 | 97% |
| `Lib.PadicHodge` | 27 | 1143 | 855 | 271 | 17 | 149 | 954 | 1091 | 95% |
| `Lib.Cohomology` | 36 | 1138 | 770 | 340 | 28 | 36 | 1009 | 1071 | 94% |
| `New.ThetaLift` | 86 | 1010 | 677 | 318 | 15 | 7 | 963 | 989 | 98% |
| `New.NumberTheory` | 80 | 982 | 711 | 254 | 17 | 24 | 864 | 960 | 98% |
| `Lib.GaloisRep` | 34 | 811 | 648 | 138 | 25 | 18 | 754 | 793 | 98% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `Lib.CM` | 17 | 646 | 556 | 85 | 5 | 6 | 516 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.Exchange` | 26 | 500 | 366 | 128 | 6 | 0 | 479 | 488 | 98% |
| `New.ThetaFunction` | 38 | 455 | 355 | 94 | 6 | 1 | 441 | 453 | 100% |
| `New.AutomorphicForm` | 58 | 417 | 298 | 118 | 1 | 7 | 399 | 404 | 97% |
| `New.HeckeColength` | 25 | 368 | 260 | 102 | 6 | 1 | 311 | 358 | 97% |
| `New.YoungDiagram` | 44 | 367 | 242 | 122 | 3 | 12 | 341 | 328 | 89% |
| `New.DiscreteSeries` | 10 | 325 | 264 | 54 | 7 | 0 | 300 | 323 | 99% |
| `New.Setting` | 11 | 279 | 199 | 77 | 3 | 68 | 249 | 276 | 99% |
| `New.LinearAlgebra` | 23 | 278 | 220 | 55 | 3 | 1 | 244 | 248 | 89% |
| `New.UpperBound` | 34 | 260 | 174 | 85 | 1 | 0 | 231 | 232 | 89% |
| `Lib.LocalGL` | 7 | 212 | 182 | 29 | 1 | 7 | 193 | 210 | 99% |
| `New.JetEstimates` | 19 | 170 | 101 | 66 | 3 | 2 | 140 | 159 | 94% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `Lib.GLn` | 5 | 145 | 97 | 45 | 3 | 0 | 135 | 140 | 97% |
| `New.BesselPoincare` | 7 | 99 | 76 | 23 | 0 | 3 | 86 | 94 | 95% |
| `New.ProductFormula` | 7 | 65 | 35 | 28 | 2 | 3 | 56 | 58 | 89% |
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
| 6 | 654 |
| 7 | 1122 |
| 8 | 1528 |
| 9 | 1943 |
| 10 | 2159 |
| 11 | 2228 |
| 12 | 2436 |
| 13 | 2196 |
| 14 | 2067 |
| 15 | 1905 |
| 16 | 1582 |
| 17 | 1326 |
| 18 | 1063 |
| 19 | 984 |
| 20 | 944 |
| 21 | 966 |
| 22 | 924 |
| 23 | 760 |
| 24 | 547 |
| 25 | 287 |
| 26 | 184 |
| 27 | 118 |
| 28 | 55 |
| 29 | 34 |
| 30 | 4 |
| 31 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `New.LinearAlgebra.TruncatedColength` | 22 | 1 |
| `Lib.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Lib.Adelic.Unitary.Defs` | 16 | 97 |
| `New.LowerBound.GridPaths.Paths` | 13 | 41 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.General.Topology` | 10 | 29 |
| `New.UpperBound.SpanningSignatures` | 10 | 0 |
| `Lib.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `Lib.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 57 |
| `New.UpperBound.StandardSpanningComponents` | 8 | 0 |
| `Lib.Weil.TameAndSplittingCharacters.SplittingCharacters` | 8 | 3 |
| `New.YoungDiagram.Grids.GridNodes` | 7 | 27 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 87 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.General.Algebra.AdicCompletion` | 7 | 83 |
| `New.YoungDiagram.Indices.RowIndices` | 6 | 10 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `New.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 14 |
| `New.YoungDiagram.Weights.WeightParameters` | 6 | 30 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `Lib.Weil.Construction.AdelicRepresentation` | 6 | 93 |
| `New.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |


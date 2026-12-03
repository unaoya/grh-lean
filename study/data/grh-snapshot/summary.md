# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1423
- 宣言（自動で作られたものを含む）：70031
- 宣言（親に寄せた後）：29461（定理 21924、定義 7038、帰納型・構造体 499、opaque 0、axiom 0）
- うち instance 1054、private 1254、docstring あり 26219
- New.grh の閉包に入る宣言（親に寄せた後）：28532（96.8%）。届かない：929
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `KeyTheorems.PoincareMap` | 192 | 3889 | 2991 | 849 | 49 | 72 | 3526 | 3828 | 98% |
| `Lib.General` | 107 | 2449 | 1798 | 601 | 50 | 157 | 2012 | 2354 | 96% |
| `Lib.Adelic` | 94 | 2433 | 1848 | 554 | 31 | 182 | 2003 | 2339 | 96% |
| `Lib.Weil` | 69 | 2048 | 1535 | 482 | 31 | 54 | 1788 | 1959 | 96% |
| `KeyTheorems.GoodTwists` | 79 | 1830 | 1351 | 431 | 48 | 8 | 1718 | 1788 | 98% |
| `New.LowerBound` | 84 | 1588 | 1052 | 513 | 23 | 18 | 1466 | 1534 | 97% |
| `Lib.Shimura` | 44 | 1387 | 1070 | 270 | 47 | 52 | 1274 | 1326 | 96% |
| `Lib.ClassField` | 53 | 1294 | 967 | 299 | 28 | 83 | 1159 | 1268 | 98% |
| `Lib.PadicHodge` | 27 | 1143 | 855 | 271 | 17 | 149 | 954 | 1091 | 95% |
| `Lib.Cohomology` | 36 | 1135 | 767 | 340 | 28 | 36 | 1007 | 1071 | 94% |
| `New.ThetaLift` | 85 | 1012 | 681 | 316 | 15 | 7 | 965 | 991 | 98% |
| `KeyTheorems.Exchange` | 43 | 950 | 703 | 235 | 12 | 7 | 881 | 929 | 98% |
| `New.NumberTheory` | 77 | 949 | 685 | 248 | 16 | 24 | 835 | 927 | 98% |
| `Lib.DiscreteSeries` | 30 | 933 | 774 | 143 | 16 | 16 | 842 | 918 | 98% |
| `Lib.GaloisRep` | 34 | 811 | 648 | 138 | 25 | 18 | 754 | 793 | 98% |
| `Lib.CM` | 17 | 646 | 556 | 85 | 5 | 6 | 516 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.ThetaFunction` | 38 | 459 | 358 | 95 | 6 | 1 | 445 | 457 | 100% |
| `New.AutomorphicForm` | 58 | 417 | 298 | 118 | 1 | 7 | 399 | 404 | 97% |
| `KeyTheorems.HeckeColength` | 27 | 407 | 287 | 113 | 7 | 1 | 344 | 395 | 97% |
| `New.YoungDiagram` | 43 | 368 | 238 | 127 | 3 | 12 | 342 | 316 | 86% |
| `New.DiscreteSeries` | 10 | 338 | 276 | 55 | 7 | 0 | 312 | 336 | 99% |
| `New.UpperBound` | 35 | 294 | 198 | 95 | 1 | 0 | 261 | 266 | 90% |
| `New.Setting` | 11 | 279 | 199 | 77 | 3 | 68 | 249 | 276 | 99% |
| `Representations.FiniteGL` | 9 | 264 | 204 | 59 | 1 | 12 | 238 | 261 | 99% |
| `Lib.SiegelWeil` | 8 | 256 | 221 | 31 | 4 | 0 | 241 | 255 | 100% |
| `New.LinearAlgebra` | 21 | 229 | 177 | 49 | 3 | 1 | 206 | 222 | 97% |
| `Lib.LocalGL` | 7 | 212 | 182 | 29 | 1 | 7 | 193 | 210 | 99% |
| `New.JetEstimates` | 19 | 170 | 101 | 66 | 3 | 2 | 140 | 159 | 94% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `Lib.GLn` | 5 | 145 | 97 | 45 | 3 | 0 | 135 | 140 | 97% |
| `NumberTheory.ProductFormula` | 9 | 116 | 80 | 34 | 2 | 3 | 97 | 106 | 91% |
| `New.BesselPoincare` | 7 | 99 | 76 | 23 | 0 | 3 | 87 | 94 | 95% |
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
| 6 | 664 |
| 7 | 1143 |
| 8 | 1538 |
| 9 | 1959 |
| 10 | 2190 |
| 11 | 2240 |
| 12 | 2439 |
| 13 | 2200 |
| 14 | 2073 |
| 15 | 1909 |
| 16 | 1585 |
| 17 | 1321 |
| 18 | 1070 |
| 19 | 984 |
| 20 | 943 |
| 21 | 965 |
| 22 | 925 |
| 23 | 760 |
| 24 | 546 |
| 25 | 287 |
| 26 | 185 |
| 27 | 119 |
| 28 | 55 |
| 29 | 34 |
| 30 | 4 |
| 31 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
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
| `New.YoungDiagram.Weights.WeightParameters` | 6 | 30 |
| `Lib.Weil.Lift` | 6 | 46 |
| `New.LowerBound.ComparisonGeometry.GluedLattices` | 6 | 72 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `Lib.Weil.Construction.AdelicRepresentation` | 6 | 93 |
| `New.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 14 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |


# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1423
- 宣言（自動で作られたものを含む）：70052
- 宣言（親に寄せた後）：29476（定理 21939、定義 7038、帰納型・構造体 499、opaque 0、axiom 0）
- うち instance 1054、private 1264、docstring あり 26226
- New.grh の閉包に入る宣言（親に寄せた後）：28543（96.8%）。届かない：933
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `KeyTheorems.PoincareMap` | 192 | 3895 | 2997 | 849 | 49 | 72 | 3526 | 3834 | 98% |
| `GaloisRepresentations.Existence` | 119 | 3497 | 2454 | 943 | 100 | 169 | 3136 | 3341 | 96% |
| `GaloisRepresentations.PadicHodge` | 49 | 1686 | 1278 | 379 | 29 | 160 | 1468 | 1620 | 96% |
| `New.LowerBound` | 84 | 1593 | 1057 | 513 | 23 | 18 | 1471 | 1535 | 96% |
| `AutomorphicTheory.ThetaFunction` | 85 | 1588 | 1261 | 308 | 19 | 18 | 1365 | 1563 | 98% |
| `AutomorphicTheory.Weil` | 49 | 1532 | 1140 | 364 | 28 | 45 | 1333 | 1455 | 95% |
| `NumberTheory.NumberFields` | 64 | 1524 | 1138 | 355 | 31 | 179 | 1166 | 1468 | 96% |
| `AutomorphicTheory.AutomorphicForm` | 74 | 1480 | 1163 | 296 | 21 | 36 | 1338 | 1444 | 98% |
| `KeyTheorems.GoodTwists` | 61 | 1349 | 967 | 343 | 39 | 6 | 1259 | 1319 | 98% |
| `AutomorphicTheory.ThetaLift` | 59 | 1221 | 917 | 286 | 18 | 11 | 1156 | 1196 | 98% |
| `GaloisRepresentations.Selmer` | 46 | 1147 | 924 | 191 | 32 | 21 | 1070 | 1126 | 98% |
| `Representations.DiscreteSeries` | 40 | 1074 | 868 | 189 | 17 | 17 | 968 | 1059 | 99% |
| `Representations.UnitaryGroups` | 39 | 1023 | 753 | 261 | 9 | 52 | 851 | 978 | 96% |
| `KeyTheorems.Exchange` | 43 | 952 | 705 | 235 | 12 | 7 | 883 | 931 | 98% |
| `Foundations.LinearAlgebra` | 52 | 913 | 636 | 263 | 14 | 38 | 750 | 865 | 95% |
| `NumberTheory.ClassField` | 38 | 752 | 570 | 170 | 12 | 31 | 702 | 732 | 97% |
| `New.NumberTheory` | 36 | 494 | 350 | 131 | 13 | 15 | 435 | 478 | 97% |
| `New.ThetaLift` | 47 | 457 | 314 | 137 | 6 | 3 | 433 | 448 | 98% |
| `Representations.SchurModule` | 22 | 444 | 311 | 131 | 2 | 5 | 403 | 434 | 98% |
| `KeyTheorems.HeckeColength` | 27 | 407 | 287 | 113 | 7 | 1 | 344 | 395 | 97% |
| `Foundations.Analysis` | 15 | 326 | 274 | 48 | 4 | 32 | 263 | 319 | 98% |
| `New.UpperBound` | 35 | 294 | 198 | 95 | 1 | 0 | 261 | 266 | 90% |
| `New.YoungDiagram` | 29 | 268 | 186 | 82 | 0 | 9 | 249 | 220 | 82% |
| `NumberTheory.CyclotomicTower` | 16 | 265 | 207 | 55 | 3 | 19 | 211 | 261 | 98% |
| `Representations.FiniteGL` | 9 | 264 | 204 | 59 | 1 | 12 | 238 | 261 | 99% |
| `New.AutomorphicForm` | 37 | 258 | 180 | 78 | 0 | 7 | 251 | 253 | 98% |
| `New.Setting` | 9 | 211 | 154 | 55 | 2 | 55 | 201 | 209 | 99% |
| `Foundations.PowerSeries` | 16 | 202 | 169 | 30 | 3 | 10 | 177 | 197 | 98% |
| `NumberTheory.ProductFormula` | 9 | 116 | 80 | 34 | 2 | 3 | 97 | 106 | 91% |
| `New.BesselPoincare` | 7 | 99 | 76 | 23 | 0 | 3 | 87 | 94 | 95% |
| `Lib.Analytic` | 4 | 85 | 77 | 7 | 1 | 0 | 80 | 85 | 100% |
| `New.JetEstimates` | 2 | 30 | 19 | 10 | 1 | 0 | 28 | 30 | 100% |
| `New.OneSidedBound` | 1 | 9 | 9 | 0 | 0 | 0 | 9 | 9 | 100% |
| `New.MainInequality` | 3 | 8 | 7 | 1 | 0 | 0 | 8 | 8 | 100% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 0 | 0% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `New.Main` | 1 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0% |
| `New.LinearAlgebra` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |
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
| 11 | 2244 |
| 12 | 2435 |
| 13 | 2200 |
| 14 | 2075 |
| 15 | 1911 |
| 16 | 1586 |
| 17 | 1321 |
| 18 | 1073 |
| 19 | 987 |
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
| `GaloisRepresentations.Existence.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Representations.UnitaryGroups.Adelic.Unitary.Defs` | 16 | 97 |
| `New.LowerBound.GridPaths.Paths` | 13 | 41 |
| `GaloisRepresentations.Existence.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `GaloisRepresentations.Existence.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Foundations.LinearAlgebra.General.Topology` | 10 | 29 |
| `New.UpperBound.SpanningSignatures` | 10 | 0 |
| `AutomorphicTheory.Weil.DualPair.WeilAction` | 9 | 57 |
| `NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `AutomorphicTheory.Weil.TameAndSplittingCharacters.SplittingCharacters` | 8 | 3 |
| `New.UpperBound.StandardSpanningComponents` | 8 | 0 |
| `GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `New.YoungDiagram.Grids.GridNodes` | 7 | 27 |
| `AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 87 |
| `NumberTheory.NumberFields.General.Algebra.AdicCompletion` | 7 | 83 |
| `New.YoungDiagram.Indices.RowIndices` | 6 | 10 |
| `AutomorphicTheory.ThetaLift.Weil.Lift` | 6 | 46 |
| `NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `AutomorphicTheory.Weil.DualPair.ThetaLiftConvergence` | 6 | 33 |
| `New.YoungDiagram.Weights.WeightParameters` | 6 | 30 |
| `GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `New.LowerBound.ComparisonGeometry.GluedLattices` | 6 | 72 |
| `AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `AutomorphicTheory.ThetaFunction.CM.Sigma.Basic` | 6 | 86 |
| `GaloisRepresentations.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 14 |


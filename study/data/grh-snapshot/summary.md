# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1546
- 宣言（自動で作られたものを含む）：70028
- 宣言（親に寄せた後）：29461（定理 21903、定義 7056、帰納型・構造体 502、opaque 0、axiom 0）
- うち instance 1054、private 1269、docstring あり 26218
- New.grh の閉包に入る宣言（親に寄せた後）：28584（97.0%）。届かない：877
- 根からの最短距離の最大：31
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `KeyTheorems.PoincareMap` | 196 | 3938 | 3031 | 858 | 49 | 72 | 3569 | 3877 | 98% |
| `GaloisRepresentations.Existence` | 119 | 3497 | 2454 | 943 | 100 | 169 | 3136 | 3341 | 96% |
| `AutomorphicTheory.ThetaLift` | 127 | 1780 | 1271 | 480 | 29 | 15 | 1665 | 1734 | 97% |
| `GaloisRepresentations.PadicHodge` | 49 | 1687 | 1278 | 380 | 29 | 160 | 1469 | 1621 | 96% |
| `AutomorphicTheory.AutomorphicForm` | 106 | 1617 | 1260 | 333 | 24 | 36 | 1472 | 1578 | 98% |
| `AutomorphicTheory.ThetaFunction` | 87 | 1603 | 1268 | 315 | 20 | 18 | 1380 | 1580 | 99% |
| `AutomorphicTheory.Weil` | 51 | 1517 | 1126 | 363 | 28 | 45 | 1324 | 1459 | 96% |
| `NumberTheory.NumberFields` | 64 | 1515 | 1133 | 351 | 31 | 179 | 1157 | 1468 | 97% |
| `KeyTheorems.GoodTwists` | 63 | 1406 | 1010 | 357 | 39 | 6 | 1304 | 1374 | 98% |
| `GaloisRepresentations.Selmer` | 46 | 1147 | 924 | 191 | 32 | 21 | 1070 | 1126 | 98% |
| `Representations.DiscreteSeries` | 41 | 1080 | 871 | 192 | 17 | 17 | 973 | 1064 | 99% |
| `Representations.UnitaryGroups` | 40 | 1021 | 750 | 262 | 9 | 52 | 850 | 990 | 97% |
| `New.LowerBound` | 71 | 1013 | 665 | 336 | 12 | 14 | 943 | 954 | 94% |
| `KeyTheorems.Exchange` | 48 | 989 | 734 | 242 | 13 | 7 | 914 | 968 | 98% |
| `Foundations.LinearAlgebra` | 60 | 920 | 640 | 266 | 14 | 38 | 760 | 889 | 97% |
| `NumberTheory.ClassField` | 39 | 753 | 571 | 170 | 12 | 31 | 703 | 731 | 97% |
| `New.NumberTheory` | 36 | 494 | 350 | 131 | 13 | 15 | 435 | 478 | 97% |
| `Representations.SchurModule` | 24 | 457 | 317 | 138 | 2 | 5 | 414 | 448 | 98% |
| `KeyTheorems.HeckeColength` | 27 | 407 | 287 | 113 | 7 | 1 | 344 | 395 | 97% |
| `New.ThetaLift` | 46 | 402 | 276 | 120 | 6 | 3 | 383 | 388 | 97% |
| `Foundations.Analysis` | 19 | 329 | 277 | 48 | 4 | 32 | 269 | 329 | 100% |
| `New.YoungDiagram` | 29 | 268 | 186 | 82 | 0 | 9 | 249 | 214 | 80% |
| `Representations.FiniteGL` | 10 | 266 | 206 | 59 | 1 | 12 | 239 | 263 | 99% |
| `NumberTheory.CyclotomicTower` | 16 | 265 | 207 | 55 | 3 | 19 | 211 | 261 | 98% |
| `New.AutomorphicForm` | 37 | 237 | 167 | 70 | 0 | 7 | 230 | 235 | 99% |
| `New.Setting` | 9 | 211 | 154 | 55 | 2 | 55 | 201 | 209 | 99% |
| `Foundations.PowerSeries` | 16 | 196 | 165 | 28 | 3 | 10 | 171 | 196 | 100% |
| `New.UpperBound` | 33 | 142 | 86 | 56 | 0 | 0 | 119 | 133 | 94% |
| `NumberTheory.ProductFormula` | 15 | 138 | 100 | 36 | 2 | 3 | 116 | 128 | 93% |
| `Lib.Analytic` | 4 | 85 | 77 | 7 | 1 | 0 | 80 | 85 | 100% |
| `New.BesselPoincare` | 7 | 41 | 27 | 14 | 0 | 3 | 35 | 37 | 90% |
| `New.MainInequality` | 4 | 11 | 10 | 1 | 0 | 0 | 9 | 11 | 100% |
| `New.OneSidedBound` | 1 | 9 | 9 | 0 | 0 | 0 | 9 | 9 | 100% |
| `New.JetEstimates` | 1 | 7 | 7 | 0 | 0 | 0 | 6 | 7 | 100% |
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
| 5 | 293 |
| 6 | 797 |
| 7 | 1188 |
| 8 | 1622 |
| 9 | 2103 |
| 10 | 2170 |
| 11 | 2256 |
| 12 | 2401 |
| 13 | 2183 |
| 14 | 1988 |
| 15 | 1784 |
| 16 | 1558 |
| 17 | 1292 |
| 18 | 1033 |
| 19 | 1005 |
| 20 | 988 |
| 21 | 950 |
| 22 | 898 |
| 23 | 733 |
| 24 | 542 |
| 25 | 287 |
| 26 | 184 |
| 27 | 121 |
| 28 | 56 |
| 29 | 34 |
| 30 | 4 |
| 31 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `GaloisRepresentations.Existence.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Representations.UnitaryGroups.Adelic.Unitary.Defs` | 15 | 97 |
| `New.LowerBound.GridPaths.Paths` | 13 | 54 |
| `New.LowerBound.AuxiliaryForms.DeepLevelPeriods` | 12 | 0 |
| `GaloisRepresentations.Existence.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `GaloisRepresentations.Existence.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic` | 9 | 148 |
| `AutomorphicTheory.Weil.TameAndSplittingCharacters.SplittingCharacters` | 8 | 3 |
| `New.YoungDiagram.Sizes.RowSize` | 8 | 10 |
| `GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `New.YoungDiagram.Grids.GridNodes` | 7 | 27 |
| `AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 87 |
| `AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts` | 7 | 5 |
| `NumberTheory.NumberFields.General.Algebra.AdicCompletion` | 7 | 83 |
| `Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups` | 7 | 84 |
| `New.YoungDiagram.Indices.RowIndices` | 6 | 10 |
| `NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `Foundations.LinearAlgebra.General.Topology` | 6 | 29 |
| `New.YoungDiagram.Weights.WeightParameters` | 6 | 30 |
| `GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices` | 6 | 72 |
| `New.ThetaLift.LowerRow.GoodProjectionLifts` | 6 | 2 |
| `AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.CongruenceCover` | 6 | 25 |
| `KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic` | 6 | 92 |
| `GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `AutomorphicTheory.ThetaFunction.CM.Sigma.Basic` | 6 | 86 |
| `GaloisRepresentations.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect` | 6 | 14 |
| `AutomorphicTheory.Weil.Fock.Basic` | 6 | 60 |
| `GaloisRepresentations.Existence.PadicComparison.HodgeTate.Map` | 6 | 49 |


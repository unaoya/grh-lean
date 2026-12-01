# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：1051
- 宣言（自動で作られたものを含む）：68717
- 宣言（親に寄せた後）：28649（定理 21391、定義 6762、帰納型・構造体 496、opaque 0、axiom 0）
- うち instance 1049、private 1072、docstring あり 25473
- New.grh の閉包に入る宣言（親に寄せた後）：27786（97.0%）。届かない：863
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 114 | 3269 | 2521 | 708 | 40 | 40 | 2998 | 3217 | 98% |
| `Lib.Adelic` | 85 | 2246 | 1708 | 510 | 28 | 174 | 1867 | 2150 | 96% |
| `Lib.Weil` | 67 | 2242 | 1681 | 528 | 33 | 51 | 1941 | 2160 | 96% |
| `Lib.General` | 95 | 2187 | 1619 | 516 | 52 | 165 | 1765 | 2103 | 96% |
| `New.Congruences` | 57 | 1888 | 1413 | 432 | 43 | 9 | 1767 | 1835 | 97% |
| `New.UpperBound` | 101 | 1844 | 1295 | 523 | 26 | 17 | 1688 | 1804 | 98% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `New.Determinant` | 52 | 1276 | 856 | 397 | 23 | 7 | 1186 | 1233 | 97% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1079 | 819 | 246 | 14 | 139 | 895 | 1033 | 96% |
| `New.OneLift` | 48 | 888 | 622 | 255 | 11 | 10 | 845 | 869 | 98% |
| `Lib.GaloisRep` | 33 | 842 | 667 | 151 | 24 | 18 | 780 | 816 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `New.Foundation` | 27 | 703 | 466 | 224 | 13 | 35 | 623 | 685 | 97% |
| `New.Derivatives` | 29 | 696 | 504 | 183 | 9 | 5 | 634 | 682 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.Reduction` | 22 | 530 | 380 | 139 | 11 | 64 | 468 | 517 | 98% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 385 | 417 | 99% |
| `New.Appendix` | 9 | 320 | 260 | 54 | 6 | 0 | 295 | 317 | 99% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 148 | 137 | 8 | 3 | 0 | 140 | 147 | 99% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 0 | 0% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `Lib.Speed` | 1 | 2 | 1 | 1 | 0 | 0 | 2 | 2 | 100% |
| `New.Main` | 1 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0% |
| `Lib.Base` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |

## 根からの距離の分布（閉包の中）

| 距離 | 宣言 |
|---:|---:|
| 0 | 1 |
| 1 | 6 |
| 2 | 20 |
| 3 | 31 |
| 4 | 53 |
| 5 | 170 |
| 6 | 317 |
| 7 | 516 |
| 8 | 814 |
| 9 | 1171 |
| 10 | 1472 |
| 11 | 1906 |
| 12 | 2295 |
| 13 | 2478 |
| 14 | 2345 |
| 15 | 2039 |
| 16 | 1822 |
| 17 | 1497 |
| 18 | 1185 |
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
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 21 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 38 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `New.Determinant.Chain.GridPaths` | 7 | 48 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.Spanning.Bessel.Basic` | 6 | 108 |
| `Lib.Weil.Lift` | 6 | 46 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Hecke.Basic` | 6 | 36 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Adelic.SemilocalAnalysis.LocalFactors` | 6 | 48 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `Lib.Weil.DualPair.ThetaLiftConvergence` | 6 | 33 |
| `New.Congruences.Selmer.SelmerData` | 6 | 76 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.Weil.Fock.Basic` | 6 | 60 |
| `Lib.PadicHodge.Crystalline.Basic` | 5 | 53 |


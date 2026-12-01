# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：934
- 宣言（自動で作られたものを含む）：68646
- 宣言（親に寄せた後）：28641（定理 21395、定義 6750、帰納型・構造体 496、opaque 0、axiom 0）
- うち instance 1048、private 1068、docstring あり 25465
- New.grh の閉包に入る宣言（親に寄せた後）：27775（97.0%）。届かない：866
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 94 | 3269 | 2521 | 708 | 40 | 40 | 2998 | 3217 | 98% |
| `Lib.Adelic` | 85 | 2241 | 1711 | 502 | 28 | 173 | 1862 | 2146 | 96% |
| `Lib.Weil` | 67 | 2240 | 1680 | 527 | 33 | 51 | 1939 | 2160 | 96% |
| `Lib.General` | 95 | 2193 | 1625 | 516 | 52 | 165 | 1771 | 2103 | 96% |
| `New.Congruences` | 57 | 1888 | 1413 | 432 | 43 | 9 | 1767 | 1835 | 97% |
| `New.UpperBound` | 63 | 1838 | 1291 | 521 | 26 | 17 | 1681 | 1797 | 98% |
| `Lib.ClassField` | 57 | 1489 | 1110 | 344 | 35 | 100 | 1336 | 1442 | 97% |
| `Lib.Shimura` | 44 | 1468 | 1124 | 296 | 48 | 59 | 1338 | 1405 | 96% |
| `Lib.DiscreteSeries` | 40 | 1399 | 1140 | 239 | 20 | 34 | 1241 | 1370 | 98% |
| `New.Determinant` | 38 | 1276 | 856 | 397 | 23 | 7 | 1186 | 1233 | 97% |
| `Lib.Cohomology` | 36 | 1141 | 771 | 342 | 28 | 37 | 1012 | 1074 | 94% |
| `Lib.PadicHodge` | 24 | 1080 | 820 | 246 | 14 | 139 | 896 | 1034 | 96% |
| `New.OneLift` | 26 | 888 | 622 | 255 | 11 | 10 | 845 | 869 | 98% |
| `Lib.GaloisRep` | 33 | 843 | 668 | 151 | 24 | 18 | 781 | 817 | 97% |
| `Lib.SiegelWeil` | 27 | 725 | 582 | 135 | 8 | 9 | 665 | 714 | 98% |
| `New.Foundation` | 16 | 701 | 465 | 223 | 13 | 35 | 622 | 685 | 98% |
| `New.Derivatives` | 25 | 697 | 505 | 183 | 9 | 5 | 635 | 682 | 98% |
| `Lib.CM` | 17 | 647 | 557 | 85 | 5 | 6 | 517 | 636 | 98% |
| `Lib.PadicComparison` | 20 | 580 | 348 | 223 | 9 | 48 | 519 | 562 | 97% |
| `New.Reduction` | 14 | 529 | 379 | 139 | 11 | 64 | 467 | 516 | 98% |
| `Lib.GLn` | 14 | 455 | 325 | 126 | 4 | 5 | 415 | 442 | 97% |
| `Lib.LocalGL` | 13 | 421 | 336 | 83 | 2 | 17 | 384 | 416 | 99% |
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
| 5 | 153 |
| 6 | 295 |
| 7 | 466 |
| 8 | 743 |
| 9 | 1083 |
| 10 | 1312 |
| 11 | 1809 |
| 12 | 2324 |
| 13 | 2448 |
| 14 | 2420 |
| 15 | 2088 |
| 16 | 1809 |
| 17 | 1490 |
| 18 | 1258 |
| 19 | 1158 |
| 20 | 1179 |
| 21 | 1242 |
| 22 | 1139 |
| 23 | 918 |
| 24 | 784 |
| 25 | 516 |
| 26 | 403 |
| 27 | 268 |
| 28 | 126 |
| 29 | 94 |
| 30 | 50 |
| 31 | 60 |
| 32 | 18 |
| 33 | 9 |
| 34 | 2 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `Lib.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Lib.Adelic.Unitary.Defs` | 15 | 97 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Adelic.FiniteAdeles.Basic` | 10 | 148 |
| `Lib.General.Topology` | 10 | 29 |
| `Lib.General.Groups.CongruenceSubgroups` | 9 | 84 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 57 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 21 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 38 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `Lib.Weil.HeisenbergRepresentation.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `New.Determinant.Chain.GridPaths` | 7 | 48 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 39 |
| `New.Spanning.Bessel.Basic` | 6 | 108 |
| `Lib.PadicHodge.Kisin.RadiusLemma` | 6 | 21 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Adelic.Reduction.LatticeCovolumes` | 6 | 50 |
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
| `Lib.General.LinearAlgebra.NormalFormExamples` | 5 | 0 |


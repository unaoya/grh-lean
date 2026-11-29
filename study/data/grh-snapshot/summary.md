# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：826
- 宣言（自動で作られたものを含む）：66188
- 宣言（親に寄せた後）：27519（定理 20994、定義 6031、帰納型・構造体 494、opaque 0、axiom 0）
- うち instance 1047、private 1010、docstring あり 24452
- New.grh の閉包に入る宣言（親に寄せた後）：26626（96.8%）。届かない：893
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3212 | 2543 | 628 | 41 | 39 | 3005 | 3119 | 97% |
| `Lib.General` | 80 | 2213 | 1711 | 449 | 53 | 141 | 1813 | 2147 | 97% |
| `Lib.Weil` | 61 | 2158 | 1672 | 452 | 34 | 52 | 1855 | 2068 | 96% |
| `New.UpperBound` | 55 | 2158 | 1508 | 618 | 32 | 34 | 1969 | 2105 | 98% |
| `Lib.Adelic` | 57 | 1996 | 1556 | 415 | 25 | 176 | 1627 | 1935 | 97% |
| `New.Congruences` | 54 | 1812 | 1387 | 382 | 43 | 9 | 1689 | 1754 | 97% |
| `Lib.Shimura` | 43 | 1503 | 1140 | 312 | 51 | 72 | 1359 | 1438 | 96% |
| `Lib.DiscreteSeries` | 40 | 1394 | 1149 | 225 | 20 | 37 | 1228 | 1357 | 97% |
| `Lib.ClassField` | 46 | 1273 | 980 | 263 | 30 | 93 | 1134 | 1219 | 96% |
| `New.Determinant` | 33 | 1159 | 804 | 333 | 22 | 7 | 1070 | 1122 | 97% |
| `Lib.PadicHodge` | 24 | 1113 | 854 | 243 | 16 | 142 | 922 | 1058 | 95% |
| `Lib.Cohomology` | 31 | 1112 | 741 | 343 | 28 | 42 | 987 | 1047 | 94% |
| `New.OneLift` | 24 | 833 | 591 | 231 | 11 | 10 | 794 | 813 | 98% |
| `New.Derivatives` | 23 | 810 | 619 | 181 | 10 | 11 | 719 | 790 | 98% |
| `Lib.GaloisRep` | 31 | 805 | 640 | 140 | 25 | 21 | 739 | 782 | 97% |
| `Lib.SiegelWeil` | 27 | 707 | 580 | 119 | 8 | 9 | 647 | 695 | 98% |
| `Lib.CM` | 16 | 612 | 543 | 64 | 5 | 6 | 489 | 598 | 98% |
| `New.Reduction` | 17 | 611 | 439 | 158 | 14 | 76 | 545 | 592 | 97% |
| `Lib.PadicComparison` | 18 | 549 | 321 | 219 | 9 | 48 | 492 | 531 | 97% |
| `Lib.GLn` | 13 | 430 | 328 | 98 | 4 | 5 | 393 | 415 | 97% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 384 | 417 | 99% |
| `New.Appendix` | 9 | 326 | 265 | 54 | 7 | 0 | 301 | 323 | 99% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 146 | 137 | 6 | 3 | 0 | 138 | 145 | 99% |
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
| 3 | 32 |
| 4 | 53 |
| 5 | 163 |
| 6 | 301 |
| 7 | 449 |
| 8 | 713 |
| 9 | 1057 |
| 10 | 1330 |
| 11 | 1857 |
| 12 | 2263 |
| 13 | 2319 |
| 14 | 2208 |
| 15 | 1909 |
| 16 | 1661 |
| 17 | 1375 |
| 18 | 1199 |
| 19 | 1098 |
| 20 | 1123 |
| 21 | 1196 |
| 22 | 1113 |
| 23 | 919 |
| 24 | 779 |
| 25 | 499 |
| 26 | 384 |
| 27 | 257 |
| 28 | 118 |
| 29 | 94 |
| 30 | 45 |
| 31 | 48 |
| 32 | 28 |
| 33 | 8 |
| 34 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `Lib.Shimura.Deformation.TangentBound` | 20 | 24 |
| `Lib.Adelic.Unitary.Defs` | 15 | 97 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 12 | 3 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `New.Spanning.Unfolding.ReducedGroups` | 11 | 28 |
| `New.Spanning.RemainingTerms.LinkVectors` | 10 | 19 |
| `New.Spanning.RemainingTerms.Denominators` | 10 | 0 |
| `Lib.Adelic.Adeles.Basic` | 10 | 167 |
| `Lib.PadicHodge.Crystalline.Basic` | 10 | 57 |
| `Lib.Weil.DualPair.WeilAction` | 9 | 51 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 21 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 8 | 38 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 33 |
| `New.Determinant.AuxiliaryForms.GridPaths` | 7 | 48 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.Shimura.AbelianScheme.Basic` | 7 | 49 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 89 |
| `Lib.Adelic.Adeles.LocalFactors` | 6 | 48 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 6 | 81 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Weil.Periods.StringPowers` | 6 | 15 |
| `New.Spanning.Bessel.Basic` | 6 | 105 |
| `New.Determinant.Exchange.OneSquare` | 6 | 41 |
| `Lib.PadicHodge.RadiusLemma` | 6 | 21 |
| `New.Congruences.Selmer.SelmerData` | 6 | 76 |


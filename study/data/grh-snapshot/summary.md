# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：820
- 宣言（自動で作られたものを含む）：65827
- 宣言（親に寄せた後）：27406（定理 21036、定義 5879、帰納型・構造体 491、opaque 0、axiom 0）
- うち instance 1046、private 998、docstring あり 24324
- New.grh の閉包に入る宣言（親に寄せた後）：26418（96.4%）。届かない：988
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3227 | 2565 | 621 | 41 | 39 | 3019 | 3109 | 96% |
| `New.UpperBound` | 55 | 2173 | 1525 | 616 | 32 | 34 | 1982 | 2103 | 97% |
| `Lib.General` | 74 | 2120 | 1677 | 393 | 50 | 141 | 1721 | 2066 | 97% |
| `Lib.Weil` | 61 | 2114 | 1665 | 415 | 34 | 52 | 1810 | 2016 | 95% |
| `Lib.Adelic` | 57 | 1984 | 1560 | 399 | 25 | 176 | 1611 | 1917 | 97% |
| `New.Congruences` | 54 | 1812 | 1387 | 382 | 43 | 9 | 1689 | 1754 | 97% |
| `Lib.Shimura` | 43 | 1519 | 1156 | 312 | 51 | 72 | 1375 | 1438 | 95% |
| `Lib.DiscreteSeries` | 40 | 1396 | 1151 | 225 | 20 | 37 | 1228 | 1356 | 97% |
| `Lib.ClassField` | 46 | 1274 | 981 | 263 | 30 | 93 | 1134 | 1219 | 96% |
| `New.Determinant` | 33 | 1153 | 811 | 320 | 22 | 7 | 1059 | 1109 | 96% |
| `Lib.Cohomology` | 31 | 1115 | 744 | 343 | 28 | 42 | 989 | 1047 | 94% |
| `Lib.PadicHodge` | 24 | 1113 | 854 | 243 | 16 | 142 | 922 | 1058 | 95% |
| `New.OneLift` | 24 | 826 | 592 | 223 | 11 | 10 | 787 | 806 | 98% |
| `New.Derivatives` | 23 | 811 | 621 | 180 | 10 | 11 | 720 | 788 | 97% |
| `Lib.GaloisRep` | 31 | 801 | 639 | 137 | 25 | 21 | 735 | 778 | 97% |
| `Lib.SiegelWeil` | 27 | 704 | 581 | 115 | 8 | 8 | 643 | 690 | 98% |
| `New.Reduction` | 17 | 620 | 451 | 155 | 14 | 76 | 553 | 588 | 95% |
| `Lib.CM` | 16 | 603 | 536 | 62 | 5 | 6 | 484 | 589 | 98% |
| `Lib.PadicComparison` | 18 | 549 | 321 | 219 | 9 | 48 | 492 | 531 | 97% |
| `Lib.GLn` | 13 | 432 | 330 | 98 | 4 | 5 | 394 | 415 | 96% |
| `Lib.LocalGL` | 13 | 422 | 337 | 83 | 2 | 17 | 384 | 417 | 99% |
| `New.Appendix` | 9 | 327 | 266 | 54 | 7 | 0 | 302 | 323 | 99% |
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
| 6 | 300 |
| 7 | 446 |
| 8 | 709 |
| 9 | 1055 |
| 10 | 1328 |
| 11 | 1854 |
| 12 | 2270 |
| 13 | 2297 |
| 14 | 2174 |
| 15 | 1879 |
| 16 | 1643 |
| 17 | 1351 |
| 18 | 1185 |
| 19 | 1074 |
| 20 | 1109 |
| 21 | 1183 |
| 22 | 1104 |
| 23 | 920 |
| 24 | 779 |
| 25 | 500 |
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
| `New.Spanning.Unfolding.ReducedGroups` | 14 | 28 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 12 | 3 |
| `Lib.Adelic.Unitary.Defs` | 12 | 97 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Weil.DualPair.WeilAction` | 10 | 51 |
| `Lib.Adelic.Adeles.Basic` | 10 | 164 |
| `Lib.PadicHodge.Crystalline.Basic` | 10 | 57 |
| `Lib.Shimura.HeckeTower.HeckeData` | 10 | 59 |
| `New.UpperBound.ElementaryDivisors.Edges` | 10 | 35 |
| `New.Spanning.RemainingTerms.LinkVectors` | 10 | 19 |
| `New.Spanning.RemainingTerms.Denominators` | 10 | 0 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 33 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 8 | 81 |
| `New.Reduction.Data.Sizes` | 8 | 12 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 21 |
| `Lib.Adelic.QuotientMeasure.Basic` | 7 | 80 |
| `New.Spanning.Unfolding.Climbing` | 7 | 75 |
| `New.Determinant.AuxiliaryForms.GridPaths` | 7 | 48 |
| `Lib.Weil.Periods.StringPowers` | 7 | 15 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `New.Spanning.Unfolding.TermStructure` | 7 | 72 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 89 |
| `Lib.Shimura.AbelianScheme.Basic` | 7 | 49 |
| `New.Spanning.Frames.RealPlaceGauge` | 7 | 71 |
| `New.Determinant.Exchange.OneSquare` | 6 | 41 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.PadicHodge.RadiusLemma` | 6 | 21 |


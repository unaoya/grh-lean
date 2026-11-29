# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：803
- 宣言（自動で作られたものを含む）：65782
- 宣言（親に寄せた後）：26939（定理 20715、定義 5735、帰納型・構造体 489、opaque 0、axiom 0）
- うち instance 1046、private 573、docstring あり 23989
- New.grh の閉包に入る宣言（親に寄せた後）：26052（96.7%）。届かない：887
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3199 | 2549 | 609 | 41 | 39 | 2996 | 3085 | 96% |
| `New.UpperBound` | 55 | 2155 | 1521 | 602 | 32 | 34 | 1978 | 2098 | 97% |
| `Lib.Weil` | 59 | 2075 | 1634 | 410 | 31 | 52 | 1777 | 1981 | 95% |
| `Lib.General` | 68 | 1998 | 1632 | 325 | 41 | 117 | 1632 | 1956 | 98% |
| `Lib.Adelic` | 54 | 1963 | 1555 | 381 | 27 | 178 | 1585 | 1895 | 97% |
| `New.Congruences` | 53 | 1784 | 1381 | 361 | 42 | 9 | 1672 | 1731 | 97% |
| `Lib.Shimura` | 43 | 1496 | 1117 | 325 | 54 | 88 | 1337 | 1424 | 95% |
| `Lib.DiscreteSeries` | 40 | 1416 | 1160 | 233 | 23 | 37 | 1258 | 1381 | 98% |
| `Lib.ClassField` | 42 | 1222 | 952 | 244 | 26 | 87 | 1091 | 1172 | 96% |
| `New.Determinant` | 33 | 1134 | 810 | 302 | 22 | 7 | 1058 | 1106 | 98% |
| `Lib.Cohomology` | 30 | 1073 | 714 | 330 | 29 | 38 | 972 | 1022 | 95% |
| `Lib.PadicHodge` | 24 | 1056 | 798 | 242 | 16 | 148 | 870 | 1002 | 95% |
| `New.OneLift` | 24 | 821 | 589 | 221 | 11 | 10 | 784 | 803 | 98% |
| `New.Derivatives` | 23 | 808 | 621 | 177 | 10 | 11 | 720 | 788 | 98% |
| `Lib.GaloisRep` | 31 | 751 | 572 | 152 | 27 | 22 | 696 | 727 | 97% |
| `Lib.SiegelWeil` | 27 | 712 | 584 | 120 | 8 | 8 | 650 | 699 | 98% |
| `New.Reduction` | 17 | 620 | 451 | 155 | 14 | 76 | 553 | 588 | 95% |
| `Lib.CM` | 16 | 609 | 538 | 66 | 5 | 6 | 489 | 595 | 98% |
| `Lib.PadicComparison` | 18 | 560 | 327 | 221 | 12 | 55 | 502 | 544 | 97% |
| `Lib.GLn` | 13 | 437 | 331 | 102 | 4 | 5 | 403 | 424 | 97% |
| `Lib.LocalGL` | 13 | 414 | 329 | 82 | 3 | 19 | 375 | 409 | 99% |
| `New.Appendix` | 9 | 327 | 266 | 54 | 7 | 0 | 302 | 323 | 99% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 144 | 135 | 6 | 3 | 0 | 136 | 143 | 99% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 0 | 0% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `New.Main` | 1 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0% |
| `Lib.Speed` | 1 | 2 | 1 | 1 | 0 | 0 | 2 | 2 | 100% |
| `Lib.Base` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |

## 根からの距離の分布（閉包の中）

| 距離 | 宣言 |
|---:|---:|
| 0 | 1 |
| 1 | 6 |
| 2 | 20 |
| 3 | 31 |
| 4 | 53 |
| 5 | 163 |
| 6 | 300 |
| 7 | 446 |
| 8 | 708 |
| 9 | 1056 |
| 10 | 1315 |
| 11 | 1837 |
| 12 | 2255 |
| 13 | 2280 |
| 14 | 2145 |
| 15 | 1858 |
| 16 | 1608 |
| 17 | 1333 |
| 18 | 1162 |
| 19 | 1064 |
| 20 | 1106 |
| 21 | 1173 |
| 22 | 1090 |
| 23 | 904 |
| 24 | 759 |
| 25 | 489 |
| 26 | 358 |
| 27 | 220 |
| 28 | 101 |
| 29 | 85 |
| 30 | 44 |
| 31 | 46 |
| 32 | 27 |
| 33 | 8 |
| 34 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `New.Spanning.Unfolding.ReducedGroups` | 14 | 28 |
| `Lib.Adelic.Unitary.Defs` | 12 | 91 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 12 | 3 |
| `Lib.Adelic.Adeles.Basic` | 11 | 169 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Shimura.HeckeTower.HeckeData` | 11 | 65 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 30 |
| `Lib.PadicHodge.Crystalline.Basic` | 10 | 60 |
| `New.UpperBound.ElementaryDivisors.Edges` | 10 | 35 |
| `New.Spanning.RemainingTerms.Denominators` | 10 | 0 |
| `New.Spanning.RemainingTerms.LinkVectors` | 10 | 19 |
| `Lib.Weil.DualPair.WeilAction` | 10 | 51 |
| `Lib.Shimura.AbelianScheme.Basic` | 8 | 57 |
| `New.Reduction.Data.Sizes` | 8 | 12 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 19 |
| `New.Spanning.Frames.RealPlaceGauge` | 7 | 71 |
| `Lib.Adelic.QuotientMeasure.Basic` | 7 | 82 |
| `Lib.Weil.Periods.StringPowers` | 7 | 15 |
| `Lib.Cohomology.Etale.Basic` | 7 | 149 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 86 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 7 | 79 |
| `New.Spanning.Unfolding.TermStructure` | 7 | 72 |
| `Lib.DiscreteSeries.Theta.FockDualPair` | 7 | 67 |
| `Lib.Shimura.ThetaModuli.PELThetaTori` | 6 | 105 |
| `New.Spanning.Bessel.Basic` | 6 | 102 |
| `Lib.CM.Sigma.Basic` | 6 | 90 |
| `Lib.Weil.DualPair.Defs` | 6 | 66 |
| `Lib.Shimura.ComplexTheta.AppellHumbertData` | 6 | 78 |
| `Lib.Adelic.Adeles.LocalFactors` | 6 | 47 |
| `New.Spanning.Unfolding.Climbing` | 6 | 75 |


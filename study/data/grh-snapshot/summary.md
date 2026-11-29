# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：803
- 宣言（自動で作られたものを含む）：65423
- 宣言（親に寄せた後）：26810（定理 20679、定義 5642、帰納型・構造体 489、opaque 0、axiom 0）
- うち instance 1046、private 572、docstring あり 23873
- New.grh の閉包に入る宣言（親に寄せた後）：25929（96.7%）。届かない：881
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3190 | 2545 | 604 | 41 | 39 | 2987 | 3076 | 96% |
| `New.UpperBound` | 55 | 2105 | 1508 | 565 | 32 | 34 | 1936 | 2049 | 97% |
| `Lib.Weil` | 59 | 2075 | 1634 | 410 | 31 | 52 | 1777 | 1981 | 95% |
| `Lib.General` | 68 | 1998 | 1632 | 325 | 41 | 117 | 1632 | 1956 | 98% |
| `Lib.Adelic` | 54 | 1963 | 1555 | 381 | 27 | 178 | 1585 | 1895 | 97% |
| `New.Congruences` | 53 | 1774 | 1381 | 351 | 42 | 9 | 1662 | 1722 | 97% |
| `Lib.Shimura` | 43 | 1496 | 1117 | 325 | 54 | 88 | 1337 | 1424 | 95% |
| `Lib.DiscreteSeries` | 40 | 1416 | 1160 | 233 | 23 | 37 | 1258 | 1381 | 98% |
| `Lib.ClassField` | 42 | 1222 | 952 | 244 | 26 | 87 | 1091 | 1172 | 96% |
| `New.Determinant` | 33 | 1117 | 806 | 289 | 22 | 7 | 1042 | 1089 | 97% |
| `Lib.Cohomology` | 30 | 1073 | 714 | 330 | 29 | 38 | 972 | 1022 | 95% |
| `Lib.PadicHodge` | 24 | 1056 | 798 | 242 | 16 | 148 | 870 | 1002 | 95% |
| `New.OneLift` | 24 | 803 | 579 | 213 | 11 | 10 | 766 | 787 | 98% |
| `New.Derivatives` | 23 | 791 | 617 | 164 | 10 | 11 | 707 | 771 | 97% |
| `Lib.GaloisRep` | 31 | 751 | 572 | 152 | 27 | 22 | 696 | 727 | 97% |
| `Lib.SiegelWeil` | 27 | 712 | 584 | 120 | 8 | 8 | 650 | 699 | 98% |
| `New.Reduction` | 17 | 616 | 450 | 152 | 14 | 76 | 549 | 585 | 95% |
| `Lib.CM` | 16 | 609 | 538 | 66 | 5 | 6 | 489 | 595 | 98% |
| `Lib.PadicComparison` | 18 | 560 | 327 | 221 | 12 | 55 | 502 | 544 | 97% |
| `Lib.GLn` | 13 | 437 | 331 | 102 | 4 | 5 | 403 | 424 | 97% |
| `Lib.LocalGL` | 13 | 414 | 329 | 82 | 3 | 19 | 375 | 409 | 99% |
| `New.Appendix` | 9 | 323 | 266 | 50 | 7 | 0 | 298 | 320 | 99% |
| `Lib.Analytic` | 10 | 151 | 140 | 10 | 1 | 0 | 143 | 151 | 100% |
| `Lib.Cyclotomic` | 5 | 144 | 135 | 6 | 3 | 0 | 136 | 143 | 99% |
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
| 5 | 163 |
| 6 | 299 |
| 7 | 442 |
| 8 | 694 |
| 9 | 1029 |
| 10 | 1303 |
| 11 | 1800 |
| 12 | 2228 |
| 13 | 2293 |
| 14 | 2165 |
| 15 | 1845 |
| 16 | 1600 |
| 17 | 1331 |
| 18 | 1168 |
| 19 | 1077 |
| 20 | 1097 |
| 21 | 1168 |
| 22 | 1083 |
| 23 | 903 |
| 24 | 756 |
| 25 | 487 |
| 26 | 358 |
| 27 | 219 |
| 28 | 99 |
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
| `New.UpperBound.ElementaryDivisors.Edges` | 10 | 35 |
| `Lib.PadicHodge.Crystalline.Basic` | 10 | 60 |
| `New.Spanning.RemainingTerms.LinkVectors` | 10 | 19 |
| `New.Spanning.RemainingTerms.Denominators` | 10 | 0 |
| `Lib.Weil.DualPair.WeilAction` | 10 | 51 |
| `New.Reduction.Data.Sizes` | 8 | 12 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 19 |
| `Lib.Shimura.AbelianScheme.Basic` | 8 | 57 |
| `New.Spanning.Unfolding.TermStructure` | 7 | 72 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 7 | 79 |
| `Lib.Weil.Periods.StringPowers` | 7 | 15 |
| `Lib.Cohomology.Etale.Basic` | 7 | 149 |
| `Lib.DiscreteSeries.Theta.FockDualPair` | 7 | 67 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 86 |
| `New.Spanning.Frames.RealPlaceGauge` | 7 | 71 |
| `Lib.Adelic.QuotientMeasure.Basic` | 7 | 82 |
| `Lib.Adelic.Adeles.LocalFactors` | 6 | 47 |
| `New.Spanning.Bessel.Basic` | 6 | 102 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 74 |
| `Lib.Shimura.ComplexTheta.AppellHumbertData` | 6 | 78 |
| `Lib.CM.Sigma.Basic` | 6 | 90 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `Lib.Weil.DualPair.Defs` | 6 | 66 |


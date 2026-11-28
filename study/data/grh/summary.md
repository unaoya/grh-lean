# 宣言の集計：`study/data/grh/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：803
- 宣言（自動で作られたものを含む）：63977
- 宣言（親に寄せた後）：26626（定理 20815、定義 5322、帰納型・構造体 489、opaque 0、axiom 0）
- うち instance 1043、private 860、docstring あり 23599
- New.grh の閉包に入る宣言（親に寄せた後）：25654（96.3%）。届かない：972
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3087 | 2543 | 503 | 41 | 38 | 2886 | 2969 | 96% |
| `Lib.Weil` | 59 | 2104 | 1660 | 413 | 31 | 52 | 1805 | 2007 | 95% |
| `New.UpperBound` | 55 | 2044 | 1506 | 506 | 32 | 34 | 1866 | 1980 | 97% |
| `Lib.General` | 68 | 2000 | 1632 | 327 | 41 | 117 | 1632 | 1957 | 98% |
| `Lib.Adelic` | 54 | 1963 | 1555 | 381 | 27 | 178 | 1585 | 1895 | 97% |
| `New.Congruences` | 53 | 1697 | 1369 | 286 | 42 | 8 | 1583 | 1644 | 97% |
| `Lib.Shimura` | 43 | 1532 | 1149 | 329 | 54 | 88 | 1368 | 1459 | 95% |
| `Lib.DiscreteSeries` | 40 | 1429 | 1163 | 243 | 23 | 37 | 1258 | 1385 | 97% |
| `Lib.ClassField` | 42 | 1259 | 975 | 258 | 26 | 87 | 1113 | 1197 | 95% |
| `Lib.Cohomology` | 30 | 1115 | 742 | 344 | 29 | 38 | 992 | 1047 | 94% |
| `Lib.PadicHodge` | 24 | 1087 | 823 | 247 | 17 | 148 | 895 | 1032 | 95% |
| `New.Determinant` | 33 | 1060 | 801 | 237 | 22 | 7 | 971 | 1015 | 96% |
| `New.OneLift` | 24 | 771 | 584 | 176 | 11 | 10 | 732 | 751 | 97% |
| `Lib.GaloisRep` | 31 | 771 | 591 | 153 | 27 | 22 | 715 | 746 | 97% |
| `New.Derivatives` | 23 | 751 | 614 | 127 | 10 | 10 | 662 | 727 | 97% |
| `Lib.SiegelWeil` | 27 | 713 | 584 | 121 | 8 | 8 | 650 | 699 | 98% |
| `Lib.CM` | 16 | 609 | 538 | 66 | 5 | 6 | 489 | 595 | 98% |
| `New.Reduction` | 17 | 585 | 431 | 141 | 13 | 76 | 530 | 553 | 95% |
| `Lib.PadicComparison` | 18 | 573 | 336 | 225 | 12 | 55 | 513 | 555 | 97% |
| `Lib.GLn` | 13 | 441 | 331 | 106 | 4 | 5 | 403 | 424 | 96% |
| `Lib.LocalGL` | 13 | 427 | 340 | 84 | 3 | 19 | 388 | 422 | 99% |
| `New.Appendix` | 9 | 299 | 264 | 28 | 7 | 0 | 274 | 296 | 99% |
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
| 5 | 162 |
| 6 | 294 |
| 7 | 480 |
| 8 | 779 |
| 9 | 1104 |
| 10 | 1358 |
| 11 | 1738 |
| 12 | 2158 |
| 13 | 2229 |
| 14 | 2027 |
| 15 | 1790 |
| 16 | 1494 |
| 17 | 1241 |
| 18 | 1108 |
| 19 | 1073 |
| 20 | 1107 |
| 21 | 1181 |
| 22 | 1076 |
| 23 | 925 |
| 24 | 776 |
| 25 | 506 |
| 26 | 378 |
| 27 | 231 |
| 28 | 106 |
| 29 | 93 |
| 30 | 44 |
| 31 | 48 |
| 32 | 28 |
| 33 | 8 |
| 34 | 1 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `New.Spanning.Unfolding.ReducedGroups` | 17 | 23 |
| `Lib.ClassField.GaloisCohomology.ContinuousCocycles` | 13 | 82 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 12 | 3 |
| `Lib.Adelic.Unitary.Defs` | 12 | 91 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Shimura.HeckeTower.HeckeData` | 11 | 65 |
| `Lib.Weil.DualPair.WeilAction` | 11 | 50 |
| `Lib.Adelic.Adeles.Basic` | 11 | 169 |
| `New.Spanning.RemainingTerms.LinkVectors` | 10 | 18 |
| `Lib.PadicHodge.Crystalline.Basic` | 10 | 60 |
| `New.Determinant.AuxiliaryForms.GridPaths` | 10 | 35 |
| `New.UpperBound.ElementaryDivisors.Edges` | 10 | 34 |
| `New.Spanning.RemainingTerms.Denominators` | 10 | 0 |
| `New.Reduction.Data.Sizes` | 8 | 12 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 19 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 8 | 81 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 32 |
| `Lib.Shimura.AbelianScheme.Basic` | 8 | 57 |
| `New.Spanning.Frames.RealPlaceGauge` | 7 | 68 |
| `Lib.Cohomology.Etale.Basic` | 7 | 149 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 86 |
| `Lib.Adelic.QuotientMeasure.Basic` | 7 | 82 |
| `Lib.DiscreteSeries.Theta.FockDualPair` | 7 | 67 |
| `Lib.Weil.Periods.StringPowers` | 7 | 15 |
| `New.Spanning.Unfolding.TermStructure` | 7 | 72 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `New.Determinant.Exchange.OneSquare` | 6 | 39 |
| `Lib.Weil.DualPair.Defs` | 6 | 66 |
| `Lib.PadicHodge.RadiusLemma` | 6 | 21 |


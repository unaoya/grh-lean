# 宣言の集計：`study/data/grh-snapshot/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：860
- 宣言（自動で作られたものを含む）：67187
- 宣言（親に寄せた後）：27947（定理 21096、定義 6357、帰納型・構造体 494、opaque 0、axiom 0）
- うち instance 1047、private 1040、docstring あり 24857
- New.grh の閉包に入る宣言（親に寄せた後）：27113（97.0%）。届かない：834
- 根からの最短距離の最大：34
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `New.Spanning` | 91 | 3192 | 2516 | 635 | 41 | 39 | 2984 | 3138 | 98% |
| `Lib.General` | 86 | 2345 | 1782 | 507 | 56 | 153 | 1926 | 2263 | 97% |
| `Lib.Weil` | 64 | 2188 | 1657 | 498 | 33 | 51 | 1887 | 2113 | 97% |
| `Lib.Adelic` | 66 | 2107 | 1617 | 465 | 25 | 173 | 1731 | 2024 | 96% |
| `New.Congruences` | 54 | 1816 | 1382 | 391 | 43 | 9 | 1696 | 1766 | 97% |
| `New.UpperBound` | 58 | 1751 | 1234 | 492 | 25 | 17 | 1596 | 1718 | 98% |
| `Lib.Shimura` | 43 | 1487 | 1133 | 305 | 49 | 65 | 1349 | 1423 | 96% |
| `Lib.DiscreteSeries` | 40 | 1420 | 1154 | 246 | 20 | 37 | 1257 | 1384 | 97% |
| `Lib.ClassField` | 47 | 1297 | 984 | 283 | 30 | 93 | 1156 | 1251 | 96% |
| `New.Determinant` | 34 | 1180 | 814 | 344 | 22 | 7 | 1088 | 1142 | 97% |
| `Lib.Cohomology` | 31 | 1113 | 742 | 343 | 28 | 43 | 988 | 1048 | 94% |
| `Lib.PadicHodge` | 24 | 1108 | 846 | 246 | 16 | 140 | 922 | 1061 | 96% |
| `New.OneLift` | 24 | 833 | 589 | 233 | 11 | 10 | 794 | 814 | 98% |
| `Lib.GaloisRep` | 31 | 831 | 652 | 154 | 25 | 21 | 765 | 806 | 97% |
| `Lib.SiegelWeil` | 27 | 710 | 581 | 121 | 8 | 9 | 650 | 698 | 98% |
| `New.Derivatives` | 23 | 647 | 479 | 159 | 9 | 5 | 590 | 637 | 98% |
| `Lib.CM` | 16 | 644 | 554 | 85 | 5 | 6 | 514 | 633 | 98% |
| `New.Reduction` | 17 | 609 | 434 | 161 | 14 | 76 | 543 | 591 | 97% |
| `New.Foundation` | 11 | 597 | 403 | 186 | 8 | 23 | 529 | 587 | 98% |
| `Lib.PadicComparison` | 18 | 549 | 321 | 219 | 9 | 48 | 492 | 531 | 97% |
| `Lib.GLn` | 13 | 464 | 334 | 126 | 4 | 5 | 424 | 444 | 96% |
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
| 6 | 303 |
| 7 | 453 |
| 8 | 725 |
| 9 | 1072 |
| 10 | 1326 |
| 11 | 1894 |
| 12 | 2314 |
| 13 | 2371 |
| 14 | 2261 |
| 15 | 1961 |
| 16 | 1723 |
| 17 | 1418 |
| 18 | 1212 |
| 19 | 1120 |
| 20 | 1143 |
| 21 | 1217 |
| 22 | 1130 |
| 23 | 926 |
| 24 | 767 |
| 25 | 504 |
| 26 | 391 |
| 27 | 263 |
| 28 | 120 |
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
| `Lib.Cohomology.PointClass.NoetherNormalization` | 11 | 33 |
| `Lib.Cohomology.PointClass.LinearIndependence` | 11 | 19 |
| `Lib.Adelic.Adeles.Basic` | 10 | 165 |
| `Lib.Weil.DualPair.WeilAction` | 10 | 55 |
| `New.Congruences.LocalLoss.CrystallineDefect` | 8 | 21 |
| `New.Derivatives.Divisibility.NullFrames` | 8 | 38 |
| `Lib.ClassField.HeckeCharacter.SplittingCharacters` | 8 | 3 |
| `New.Determinant.AuxiliaryForms.GridPaths` | 7 | 48 |
| `Lib.DiscreteSeries.Bruhat.FloorMeasures` | 7 | 89 |
| `Lib.Weil.Construction.HeisenbergModel` | 7 | 90 |
| `Lib.Cohomology.ProjectiveLine.PerfectLine` | 7 | 38 |
| `Lib.GLn.SchurModule.GramMatrix` | 6 | 32 |
| `Lib.PadicHodge.Crystalline.Basic` | 6 | 57 |
| `Lib.Adelic.QuotientMeasure.Basic` | 6 | 83 |
| `Lib.Shimura.AbelianScheme.Basic` | 6 | 40 |
| `New.Spanning.Bessel.Basic` | 6 | 108 |
| `Lib.PadicHodge.RadiusLemma` | 6 | 21 |
| `Lib.General.Topology` | 6 | 21 |
| `Lib.CM.Sigma.Basic` | 6 | 86 |
| `Lib.Shimura.ThetaModuli.FlatClosure` | 6 | 39 |
| `New.Determinant.Exchange.OneSquare` | 6 | 43 |
| `Lib.Adelic.Adeles.LocalFactors` | 6 | 48 |
| `Lib.Cohomology.Hodge.Site` | 6 | 36 |
| `New.Congruences.Selmer.SelmerData` | 6 | 76 |
| `Lib.General.LinearAlgebra.SmithAlgorithm` | 6 | 40 |
| `Lib.General.Algebra.AdicCompletion` | 6 | 83 |
| `Lib.PadicComparison.HodgeTate.Map` | 6 | 49 |
| `Lib.General.LinearAlgebra.NormalFormExamples` | 5 | 0 |


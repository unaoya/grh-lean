# フォルダの輪を解くための材料：grh-snapshot、Lib

生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。

- フォルダ 18、宣言 16,454。並び（土台 → 上）：`Lib.Speed` < `Lib.Base` < `Lib.General` < `Lib.Adelic` < `Lib.ClassField` < `Lib.Cohomology` < `Lib.Weil` < `Lib.PadicHodge` < `Lib.GLn` < `Lib.LocalGL` < `Lib.Shimura` < `Lib.GaloisRep` < `Lib.DiscreteSeries` < `Lib.Analytic` < `Lib.CM` < `Lib.Cyclotomic` < `Lib.PadicComparison` < `Lib.SiegelWeil`
- 逆向きの辺（下のフォルダが上のフォルダを使う）：4,525 本。逆向きに使われている宣言（的）：950 個。
- 的を全部下ろすのに動かす宣言（合併）：7,289 個。

## 一緒に動かす数ごとの、的の数

| 一緒に動かす数 | 的 |
|---|---:|
| 1（そのまま下ろせる） | 130 |
| 2〜5 | 306 |
| 6〜20 | 233 |
| 21〜100 | 147 |
| 101 以上 | 134 |

## そのまま下ろせる的（一緒に動かす数が 1）：130 個

- 動かす宣言 130 個。動かした後に残る逆向きの辺 3,771 本（83%）。
- フォルダごと：Lib.DiscreteSeries 23、Lib.Adelic 13、Lib.GaloisRep 13、Lib.PadicComparison 13、Lib.Cohomology 12、Lib.Weil 12、Lib.GLn 9、Lib.Shimura 9、Lib.PadicHodge 8、Lib.ClassField 6、Lib.LocalGL 6、Lib.SiegelWeil 5、Lib.CM 1
- ファイルごと（上位 15）：`Lib.Cohomology.Etale.Basic` 10、`Lib.DiscreteSeries.FlenstedJensen.Defs` 10、`Lib.GLn.SchurModule.Basic` 8、`Lib.DiscreteSeries.Theta.FockDualPair` 5、`Lib.Adelic.Adeles.Basic` 4、`Lib.Adelic.Hecke.Basic` 4、`Lib.ClassField.Places.Ideles` 4、`Lib.GaloisRep.Main.Defs` 4、`Lib.PadicComparison.Completion` 4、`Lib.PadicComparison.Descent.TestCategory` 4、`Lib.PadicHodge.PeriodRings.AxTheorem` 4、`Lib.Shimura.AbelianScheme.Basic` 4、`Lib.DiscreteSeries.Haar.TotalMass` 3、`Lib.GaloisRep.BaseChange.Defs` 3、`Lib.LocalGL.Green.HallAlgebra` 3

## 一緒に動かす数が 5 以下の的：436 個

- 動かす宣言 529 個。動かした後に残る逆向きの辺 2,126 本（47%）。
- フォルダごと：Lib.DiscreteSeries 60、Lib.Weil 55、Lib.Adelic 51、Lib.Cohomology 47、Lib.Shimura 46、Lib.PadicComparison 41、Lib.GaloisRep 37、Lib.PadicHodge 26、Lib.GLn 24、Lib.ClassField 23、Lib.LocalGL 14、Lib.SiegelWeil 10、Lib.CM 2
- ファイルごと（上位 15）：`Lib.Cohomology.Etale.Basic` 38、`Lib.Adelic.Adeles.Basic` 28、`Lib.DiscreteSeries.FlenstedJensen.Defs` 20、`Lib.GLn.SchurModule.Basic` 20、`Lib.Shimura.ComplexTheta.AppellHumbertData` 18、`Lib.Weil.MixedModel.IsotropicSplitting` 18、`Lib.PadicComparison.Descent.TestCategory` 15、`Lib.LocalGL.Green.HallAlgebra` 10、`Lib.Shimura.AbelianScheme.Basic` 10、`Lib.PadicComparison.Completion` 9、`Lib.PadicHodge.PeriodRings.AxTheorem` 9、`Lib.Shimura.Uniformisation.HolomorphicFamilies` 9、`Lib.Adelic.QuotientMeasure.Basic` 8、`Lib.DiscreteSeries.Theta.FockDualPair` 8、`Lib.Weil.DualPair.Defs` 8

## 逆向きの依存の多いフォルダの組

| 使う側 | 使われる側 | 的 | うち、そのまま下ろせる | うち、5 以下 |
|---|---:|---:|---:|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 137 | 13 | 40 |
| `Lib.General` | `Lib.Adelic` | 108 | 13 | 51 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 93 | 17 | 47 |
| `Lib.ClassField` | `Lib.PadicHodge` | 75 | 7 | 18 |
| `Lib.Adelic` | `Lib.Weil` | 63 | 9 | 38 |
| `Lib.General` | `Lib.Weil` | 59 | 0 | 5 |
| `Lib.ClassField` | `Lib.Weil` | 58 | 4 | 21 |
| `Lib.General` | `Lib.Cohomology` | 58 | 12 | 47 |
| `Lib.Weil` | `Lib.GLn` | 47 | 8 | 21 |
| `Lib.ClassField` | `Lib.GaloisRep` | 43 | 8 | 23 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 42 | 9 | 24 |
| `Lib.Adelic` | `Lib.GLn` | 39 | 1 | 4 |
| `Lib.Weil` | `Lib.Shimura` | 39 | 2 | 23 |
| `Lib.General` | `Lib.Shimura` | 36 | 6 | 23 |
| `Lib.General` | `Lib.ClassField` | 35 | 1 | 10 |
| `Lib.Adelic` | `Lib.ClassField` | 23 | 5 | 13 |
| `Lib.Adelic` | `Lib.LocalGL` | 23 | 5 | 12 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 17 | 3 | 11 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 14 | 1 | 7 |
| `Lib.Shimura` | `Lib.PadicComparison` | 14 | 2 | 4 |
| `Lib.General` | `Lib.GLn` | 12 | 1 | 3 |
| `Lib.General` | `Lib.PadicComparison` | 12 | 1 | 6 |
| `Lib.Shimura` | `Lib.GaloisRep` | 11 | 2 | 6 |
| `Lib.Adelic` | `Lib.GaloisRep` | 11 | 4 | 9 |
| `Lib.Weil` | `Lib.SiegelWeil` | 9 | 3 | 5 |


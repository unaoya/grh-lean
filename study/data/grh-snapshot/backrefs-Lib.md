# フォルダの輪を解くための材料：grh-snapshot、Lib

生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。

- フォルダ 18、宣言 16,080。並び（土台 → 上）：`Lib.Speed` < `Lib.Base` < `Lib.General` < `Lib.Adelic` < `Lib.ClassField` < `Lib.Cohomology` < `Lib.Weil` < `Lib.PadicHodge` < `Lib.GLn` < `Lib.LocalGL` < `Lib.Shimura` < `Lib.GaloisRep` < `Lib.DiscreteSeries` < `Lib.Analytic` < `Lib.PadicComparison` < `Lib.CM` < `Lib.Cyclotomic` < `Lib.SiegelWeil`
- 逆向きの辺（下のフォルダが上のフォルダを使う）：6,259 本。逆向きに使われている宣言（的）：1,219 個。
- 的を全部下ろすのに動かす宣言（合併）：7,612 個。

## 一緒に動かす数ごとの、的の数

| 一緒に動かす数 | 的 |
|---|---:|
| 1（そのまま下ろせる） | 218 |
| 2〜5 | 337 |
| 6〜20 | 245 |
| 21〜100 | 144 |
| 101 以上 | 275 |

## そのまま下ろせる的（一緒に動かす数が 1）：218 個

- 動かす宣言 218 個。動かした後に残る逆向きの辺 4,686 本（75%）。
- フォルダごと：Lib.DiscreteSeries 30、Lib.Adelic 23、Lib.PadicComparison 23、Lib.Shimura 23、Lib.GaloisRep 21、Lib.Weil 18、Lib.Cohomology 15、Lib.PadicHodge 14、Lib.ClassField 13、Lib.SiegelWeil 11、Lib.GLn 10、Lib.LocalGL 9、Lib.CM 7、Lib.Cyclotomic 1
- ファイルごと（上位 15）：`Lib.DiscreteSeries.FlenstedJensen.Defs` 14、`Lib.Cohomology.Etale.Basic` 13、`Lib.PadicComparison.Descent.TestCategory` 9、`Lib.Adelic.Adeles.Basic` 7、`Lib.ClassField.Places.Ideles` 6、`Lib.GLn.SchurModule.Basic` 6、`Lib.Shimura.AbelianScheme.Basic` 6、`Lib.Adelic.QuotientMeasure.Basic` 5、`Lib.GaloisRep.BaseChange.Defs` 5、`Lib.PadicHodge.PeriodRings.AxTheorem` 5、`Lib.Shimura.HeckeTower.HeckeData` 5、`Lib.Adelic.Hecke.Basic` 4、`Lib.CM.Sigma.Basic` 4、`Lib.GaloisRep.Main.SelmerModules` 4、`Lib.PadicComparison.HodgeTate.ExtCocycles` 4

## 一緒に動かす数が 5 以下の的：555 個

- 動かす宣言 624 個。動かした後に残る逆向きの辺 2,723 本（44%）。
- フォルダごと：Lib.DiscreteSeries 75、Lib.Adelic 64、Lib.Cohomology 59、Lib.Shimura 54、Lib.Weil 53、Lib.PadicComparison 52、Lib.GaloisRep 49、Lib.PadicHodge 42、Lib.ClassField 33、Lib.GLn 32、Lib.SiegelWeil 17、Lib.LocalGL 16、Lib.CM 8、Lib.Cyclotomic 1
- ファイルごと（上位 15）：`Lib.Cohomology.Etale.Basic` 50、`Lib.Adelic.Adeles.Basic` 30、`Lib.DiscreteSeries.FlenstedJensen.Defs` 28、`Lib.GLn.SchurModule.Basic` 24、`Lib.PadicComparison.Descent.TestCategory` 21、`Lib.Shimura.AbelianScheme.Basic` 18、`Lib.GaloisRep.Main.Defs` 15、`Lib.PadicHodge.PeriodRings.AxTheorem` 14、`Lib.ClassField.Places.Ideles` 13、`Lib.Adelic.QuotientMeasure.Basic` 11、`Lib.DiscreteSeries.Theta.FockDualPair` 11、`Lib.Shimura.ComplexTheta.AppellHumbertData` 11、`Lib.PadicComparison.HodgeTate.ExtCocycles` 10、`Lib.Shimura.HeckeTower.HeckeData` 10、`Lib.PadicHodge.Crystalline.Basic` 9

## 逆向きの依存の多いフォルダの組

| 使う側 | 使われる側 | 的 | うち、そのまま下ろせる | うち、5 以下 |
|---|---:|---:|---:|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 160 | 20 | 46 |
| `Lib.General` | `Lib.Adelic` | 129 | 23 | 64 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 109 | 14 | 52 |
| `Lib.Adelic` | `Lib.Weil` | 104 | 11 | 33 |
| `Lib.ClassField` | `Lib.PadicHodge` | 87 | 8 | 28 |
| `Lib.General` | `Lib.Cohomology` | 86 | 15 | 59 |
| `Lib.ClassField` | `Lib.Weil` | 67 | 9 | 26 |
| `Lib.General` | `Lib.Weil` | 63 | 4 | 8 |
| `Lib.ClassField` | `Lib.GaloisRep` | 58 | 10 | 29 |
| `Lib.General` | `Lib.Shimura` | 56 | 14 | 38 |
| `Lib.Weil` | `Lib.GLn` | 54 | 7 | 26 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 50 | 15 | 29 |
| `Lib.Weil` | `Lib.Shimura` | 49 | 5 | 13 |
| `Lib.Adelic` | `Lib.GLn` | 47 | 8 | 12 |
| `Lib.General` | `Lib.PadicComparison` | 39 | 7 | 18 |
| `Lib.General` | `Lib.ClassField` | 37 | 2 | 11 |
| `Lib.Adelic` | `Lib.ClassField` | 33 | 11 | 22 |
| `Lib.Adelic` | `Lib.LocalGL` | 25 | 6 | 12 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 23 | 3 | 12 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 19 | 5 | 12 |
| `Lib.Shimura` | `Lib.PadicComparison` | 18 | 3 | 7 |
| `Lib.Weil` | `Lib.SiegelWeil` | 17 | 9 | 11 |
| `Lib.General` | `Lib.GLn` | 16 | 4 | 7 |
| `Lib.Adelic` | `Lib.GaloisRep` | 16 | 7 | 14 |
| `Lib.Shimura` | `Lib.GaloisRep` | 15 | 5 | 7 |


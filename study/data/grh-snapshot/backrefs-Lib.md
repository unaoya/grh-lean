# フォルダの輪を解くための材料：grh-snapshot、Lib

生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。

- フォルダ 18、宣言 16,992。並び（土台 → 上）：`Lib.Speed` < `Lib.Base` < `Lib.General` < `Lib.Adelic` < `Lib.ClassField` < `Lib.Cohomology` < `Lib.Weil` < `Lib.PadicHodge` < `Lib.GLn` < `Lib.LocalGL` < `Lib.Shimura` < `Lib.GaloisRep` < `Lib.DiscreteSeries` < `Lib.Analytic` < `Lib.CM` < `Lib.Cyclotomic` < `Lib.PadicComparison` < `Lib.SiegelWeil`
- 逆向きの辺（下のフォルダが上のフォルダを使う）：4,404 本。逆向きに使われている宣言（的）：905 個。
- 的を全部下ろすのに動かす宣言（合併）：7,324 個。

## 一緒に動かす数ごとの、的の数

| 一緒に動かす数 | 的 |
|---|---:|
| 1（そのまま下ろせる） | 104 |
| 2〜5 | 292 |
| 6〜20 | 226 |
| 21〜100 | 148 |
| 101 以上 | 135 |

## そのまま下ろせる的（一緒に動かす数が 1）：104 個

- 動かす宣言 104 個。動かした後に残る逆向きの辺 3,756 本（85%）。
- フォルダごと：Lib.DiscreteSeries 22、Lib.GaloisRep 13、Lib.PadicComparison 13、Lib.Cohomology 12、Lib.GLn 9、Lib.Shimura 8、Lib.Adelic 6、Lib.LocalGL 6、Lib.PadicHodge 5、Lib.ClassField 4、Lib.Weil 3、Lib.SiegelWeil 2、Lib.CM 1
- ファイルごと（上位 15）：`Lib.Cohomology.Etale.Basic` 10、`Lib.DiscreteSeries.FlenstedJensen.Defs` 9、`Lib.GLn.SchurModule.Basic` 8、`Lib.DiscreteSeries.Theta.FockDualPair` 5、`Lib.GaloisRep.Main.Defs` 4、`Lib.PadicComparison.Completion` 4、`Lib.PadicComparison.Descent.TestCategory` 4、`Lib.Adelic.Hecke.Basic` 3、`Lib.DiscreteSeries.Haar.TotalMass` 3、`Lib.GaloisRep.BaseChange.Defs` 3、`Lib.LocalGL.Green.HallAlgebra` 3、`Lib.PadicComparison.Duality.GoodPairs` 3、`Lib.Shimura.Uniformisation.HolomorphicFamilies` 3、`Lib.Shimura.ComplexTheta.AppellHumbertData` 3、`Lib.Adelic.QuotientMeasure.Basic` 2

## 一緒に動かす数が 5 以下の的：396 個

- 動かす宣言 496 個。動かした後に残る逆向きの辺 2,153 本（49%）。
- フォルダごと：Lib.DiscreteSeries 59、Lib.Adelic 49、Lib.Cohomology 47、Lib.PadicComparison 42、Lib.Weil 40、Lib.GaloisRep 38、Lib.Shimura 32、Lib.GLn 24、Lib.PadicHodge 23、Lib.ClassField 19、Lib.LocalGL 14、Lib.SiegelWeil 7、Lib.CM 2
- ファイルごと（上位 15）：`Lib.Cohomology.Etale.Basic` 38、`Lib.Adelic.Adeles.Basic` 26、`Lib.DiscreteSeries.FlenstedJensen.Defs` 19、`Lib.GLn.SchurModule.Basic` 19、`Lib.PadicComparison.Descent.TestCategory` 16、`Lib.Shimura.ComplexTheta.AppellHumbertData` 14、`Lib.Weil.MixedModel.IsotropicSplitting` 14、`Lib.LocalGL.Green.HallAlgebra` 10、`Lib.PadicComparison.Completion` 9、`Lib.Adelic.QuotientMeasure.Basic` 8、`Lib.DiscreteSeries.Theta.FockDualPair` 8、`Lib.GaloisRep.Main.Defs` 8、`Lib.Shimura.Uniformisation.HolomorphicFamilies` 8、`Lib.Weil.DualPair.Defs` 8、`Lib.GaloisRep.Main.LocalConditions` 7

## 逆向きの依存の多いフォルダの組

| 使う側 | 使われる側 | 的 | うち、そのまま下ろせる | うち、5 以下 |
|---|---:|---:|---:|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 137 | 13 | 41 |
| `Lib.General` | `Lib.Adelic` | 105 | 6 | 49 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 93 | 16 | 46 |
| `Lib.ClassField` | `Lib.PadicHodge` | 70 | 5 | 16 |
| `Lib.General` | `Lib.Weil` | 60 | 0 | 6 |
| `Lib.General` | `Lib.Cohomology` | 58 | 12 | 47 |
| `Lib.ClassField` | `Lib.Weil` | 54 | 1 | 18 |
| `Lib.Adelic` | `Lib.Weil` | 51 | 3 | 25 |
| `Lib.Weil` | `Lib.GLn` | 46 | 8 | 21 |
| `Lib.ClassField` | `Lib.GaloisRep` | 43 | 8 | 24 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 42 | 9 | 24 |
| `Lib.Adelic` | `Lib.GLn` | 40 | 1 | 5 |
| `Lib.General` | `Lib.ClassField` | 35 | 1 | 10 |
| `Lib.Weil` | `Lib.Shimura` | 35 | 3 | 19 |
| `Lib.General` | `Lib.Shimura` | 26 | 5 | 14 |
| `Lib.Adelic` | `Lib.LocalGL` | 23 | 5 | 12 |
| `Lib.Adelic` | `Lib.ClassField` | 19 | 3 | 9 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 17 | 3 | 11 |
| `Lib.Shimura` | `Lib.PadicComparison` | 14 | 2 | 4 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 13 | 0 | 6 |
| `Lib.General` | `Lib.GLn` | 12 | 1 | 3 |
| `Lib.General` | `Lib.PadicComparison` | 12 | 1 | 6 |
| `Lib.Shimura` | `Lib.GaloisRep` | 11 | 2 | 6 |
| `Lib.Adelic` | `Lib.GaloisRep` | 11 | 4 | 9 |
| `Lib.General` | `Lib.PadicHodge` | 7 | 0 | 5 |


# フォルダの輪を解くための材料：grh-snapshot、Lib

生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。

- フォルダ 18、宣言 17,231。並び（土台 → 上）：`Lib.Speed` < `Lib.Base` < `Lib.General` < `Lib.Adelic` < `Lib.ClassField` < `Lib.Weil` < `Lib.PadicHodge` < `Lib.Cohomology` < `Lib.LocalGL` < `Lib.DiscreteSeries` < `Lib.Shimura` < `Lib.GaloisRep` < `Lib.Analytic` < `Lib.CM` < `Lib.Cyclotomic` < `Lib.GLn` < `Lib.PadicComparison` < `Lib.SiegelWeil`
- 逆向きの辺（下のフォルダが上のフォルダを使う）：1,796 本。逆向きに使われている宣言（的）：370 個。
- 的を全部下ろすのに動かす宣言（合併）：2,381 個。

## 一緒に動かす数ごとの、的の数

| 一緒に動かす数 | 的 |
|---|---:|
| 1（そのまま下ろせる） | 61 |
| 2〜5 | 119 |
| 6〜20 | 96 |
| 21〜100 | 70 |
| 101 以上 | 24 |

## そのまま下ろせる的（一緒に動かす数が 1）：61 個

- 動かす宣言 61 個。動かした後に残る逆向きの辺 1,359 本（76%）。
- フォルダごと：Lib.DiscreteSeries 19、Lib.PadicComparison 19、Lib.ClassField 4、Lib.GaloisRep 4、Lib.LocalGL 3、Lib.Shimura 3、Lib.SiegelWeil 3、Lib.Cohomology 2、Lib.Weil 2、Lib.Adelic 1、Lib.GLn 1
- ファイルごと（上位 15）：`Lib.DiscreteSeries.UnitaryLieActions.SchurOrthogonality` 6、`Lib.PadicComparison.Descent.TestCategory` 6、`Lib.DiscreteSeries.HarishChandra.Parameters` 5、`Lib.LocalGL.HeckeGL` 3、`Lib.PadicComparison.Descent.PerfectAlgebras` 3、`Lib.PadicComparison.Descent.CohomologyBaseChange` 3、`Lib.PadicComparison.Duality.GoodPairs` 3、`Lib.Shimura.ComplexTheta.AppellHumbertData` 3、`Lib.ClassField.Places.Ideles` 2、`Lib.Cohomology.Etale.PadicTestAlgebras` 2、`Lib.DiscreteSeries.Haar.TotalMass` 2、`Lib.DiscreteSeries.UnitaryLieActions.RepresentationsAndCasimirs` 2、`Lib.GaloisRep.Main.LocalConditions` 2、`Lib.PadicComparison.Completion` 2、`Lib.SiegelWeil.LineParabolics.LineTerms` 2

## 一緒に動かす数が 5 以下の的：180 個

- 動かす宣言 225 個。動かした後に残る逆向きの辺 895 本（50%）。
- フォルダごと：Lib.DiscreteSeries 58、Lib.PadicComparison 52、Lib.Shimura 16、Lib.ClassField 14、Lib.GaloisRep 11、Lib.SiegelWeil 11、Lib.LocalGL 6、Lib.GLn 5、Lib.Weil 4、Lib.Cohomology 2、Lib.Adelic 1
- ファイルごと（上位 15）：`Lib.PadicComparison.Descent.TestCategory` 18、`Lib.DiscreteSeries.UnitaryLieActions.SchurOrthogonality` 14、`Lib.Shimura.ComplexTheta.AppellHumbertData` 14、`Lib.DiscreteSeries.HarishChandra.Parameters` 13、`Lib.GaloisRep.Main.LocalConditions` 8、`Lib.PadicComparison.Descent.CohomologyBaseChange` 8、`Lib.DiscreteSeries.HighestWeightCoefficients.MaximalCompactMinors` 7、`Lib.LocalGL.HeckeGL` 6、`Lib.PadicComparison.Completion` 6、`Lib.PadicComparison.Duality.GoodPairs` 5、`Lib.SiegelWeil.LineParabolics.LineTerms` 5、`Lib.SiegelWeil.RallisInner.Doubling` 5、`Lib.ClassField.HeckeCharacter.Basic` 4、`Lib.DiscreteSeries.OscillatorActions.FockDualPair` 4、`Lib.DiscreteSeries.UnitaryLieActions.RepresentationsAndCasimirs` 4

## 逆向きの依存の多いフォルダの組

| 使う側 | 使われる側 | 的 | うち、そのまま下ろせる | うち、5 以下 |
|---|---:|---:|---:|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 136 | 19 | 52 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 89 | 13 | 44 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 55 | 13 | 35 |
| `Lib.Adelic` | `Lib.ClassField` | 24 | 4 | 14 |
| `Lib.Weil` | `Lib.Shimura` | 22 | 3 | 16 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 16 | 3 | 9 |
| `Lib.Adelic` | `Lib.Weil` | 15 | 2 | 4 |
| `Lib.Shimura` | `Lib.PadicComparison` | 12 | 1 | 2 |
| `Lib.Weil` | `Lib.LocalGL` | 11 | 3 | 3 |
| `Lib.Shimura` | `Lib.GaloisRep` | 10 | 2 | 6 |
| `Lib.GaloisRep` | `Lib.SiegelWeil` | 7 | 1 | 6 |
| `Lib.Weil` | `Lib.SiegelWeil` | 7 | 2 | 5 |
| `Lib.Adelic` | `Lib.GLn` | 6 | 1 | 4 |
| `Lib.GaloisRep` | `Lib.GLn` | 4 | 0 | 3 |
| `Lib.Adelic` | `Lib.LocalGL` | 4 | 1 | 4 |
| `Lib.Shimura` | `Lib.GLn` | 2 | 0 | 2 |
| `Lib.PadicHodge` | `Lib.Cohomology` | 2 | 2 | 2 |
| `Lib.Weil` | `Lib.GLn` | 1 | 0 | 1 |
| `Lib.Weil` | `Lib.GaloisRep` | 1 | 1 | 1 |
| `Lib.General` | `Lib.Adelic` | 1 | 1 | 1 |


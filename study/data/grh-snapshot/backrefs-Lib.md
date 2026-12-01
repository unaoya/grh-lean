# フォルダの輪を解くための材料：grh-snapshot、Lib

生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。

- フォルダ 18、宣言 17,231。並び（土台 → 上）：`Lib.Speed` < `Lib.Base` < `Lib.General` < `Lib.Adelic` < `Lib.ClassField` < `Lib.Weil` < `Lib.Cohomology` < `Lib.PadicHodge` < `Lib.GLn` < `Lib.LocalGL` < `Lib.Shimura` < `Lib.GaloisRep` < `Lib.DiscreteSeries` < `Lib.Analytic` < `Lib.CM` < `Lib.Cyclotomic` < `Lib.PadicComparison` < `Lib.SiegelWeil`
- 逆向きの辺（下のフォルダが上のフォルダを使う）：2,752 本。逆向きに使われている宣言（的）：614 個。
- 的を全部下ろすのに動かす宣言（合併）：6,950 個。

## 一緒に動かす数ごとの、的の数

| 一緒に動かす数 | 的 |
|---|---:|
| 1（そのまま下ろせる） | 68 |
| 2〜5 | 183 |
| 6〜20 | 141 |
| 21〜100 | 108 |
| 101 以上 | 114 |

## そのまま下ろせる的（一緒に動かす数が 1）：68 個

- 動かす宣言 68 個。動かした後に残る逆向きの辺 2,390 本（87%）。
- フォルダごと：Lib.DiscreteSeries 14、Lib.PadicComparison 13、Lib.GaloisRep 8、Lib.GLn 6、Lib.PadicHodge 6、Lib.LocalGL 5、Lib.Weil 5、Lib.ClassField 4、Lib.Shimura 4、Lib.SiegelWeil 2、Lib.Adelic 1
- ファイルごと（上位 15）：`Lib.DiscreteSeries.HarishChandra.Parameters` 5、`Lib.GLn.SchurModule.Basic` 4、`Lib.LocalGL.Green.HallAlgebra` 3、`Lib.PadicComparison.Descent.TestCategory` 3、`Lib.PadicComparison.Descent.CohomologyBaseChange` 3、`Lib.PadicComparison.Duality.GoodPairs` 3、`Lib.PadicHodge.Crystalline.Basic` 3、`Lib.Shimura.ComplexTheta.AppellHumbertData` 3、`Lib.ClassField.Places.Ideles` 2、`Lib.DiscreteSeries.Haar.TotalMass` 2、`Lib.DiscreteSeries.UnitaryLieActions.RepresentationsAndCasimirs` 2、`Lib.DiscreteSeries.Character.WeylCharacterFormula` 2、`Lib.GaloisRep.Main.LocalConditions` 2、`Lib.GaloisRep.Main.Defs` 2、`Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations` 2

## 一緒に動かす数が 5 以下の的：251 個

- 動かす宣言 322 個。動かした後に残る逆向きの辺 1,621 本（59%）。
- フォルダごと：Lib.DiscreteSeries 46、Lib.Weil 46、Lib.PadicComparison 44、Lib.Shimura 26、Lib.GaloisRep 21、Lib.PadicHodge 17、Lib.GLn 16、Lib.ClassField 14、Lib.LocalGL 13、Lib.SiegelWeil 7、Lib.Adelic 1
- ファイルごと（上位 15）：`Lib.Weil.DualPair.Defs` 16、`Lib.PadicComparison.Descent.TestCategory` 14、`Lib.Shimura.ComplexTheta.AppellHumbertData` 14、`Lib.Weil.MixedModel.IsotropicSplitting` 14、`Lib.DiscreteSeries.HarishChandra.Parameters` 13、`Lib.GLn.SchurModule.Basic` 12、`Lib.LocalGL.Green.HallAlgebra` 10、`Lib.GaloisRep.Main.LocalConditions` 9、`Lib.PadicComparison.Descent.CohomologyBaseChange` 8、`Lib.Shimura.Uniformisation.AdelicFrames` 8、`Lib.DiscreteSeries.HighestWeightCoefficients.MaximalCompactMinors` 7、`Lib.PadicComparison.Completion` 6、`Lib.PadicComparison.Duality.GoodPairs` 5、`Lib.Weil.Construction.WeilData` 5、`Lib.ClassField.HeckeCharacter.Basic` 4

## 逆向きの依存の多いフォルダの組

| 使う側 | 使われる側 | 的 | うち、そのまま下ろせる | うち、5 以下 |
|---|---:|---:|---:|---:|
| `Lib.Cohomology` | `Lib.PadicComparison` | 136 | 13 | 44 |
| `Lib.Weil` | `Lib.DiscreteSeries` | 80 | 8 | 35 |
| `Lib.ClassField` | `Lib.PadicHodge` | 63 | 5 | 11 |
| `Lib.Adelic` | `Lib.Weil` | 55 | 5 | 27 |
| `Lib.ClassField` | `Lib.Weil` | 49 | 2 | 24 |
| `Lib.Adelic` | `Lib.GLn` | 41 | 2 | 5 |
| `Lib.Adelic` | `Lib.DiscreteSeries` | 40 | 7 | 21 |
| `Lib.Weil` | `Lib.GLn` | 38 | 5 | 15 |
| `Lib.Weil` | `Lib.Shimura` | 33 | 4 | 22 |
| `Lib.ClassField` | `Lib.GaloisRep` | 30 | 6 | 12 |
| `Lib.Adelic` | `Lib.ClassField` | 24 | 4 | 14 |
| `Lib.Adelic` | `Lib.LocalGL` | 22 | 4 | 11 |
| `Lib.Adelic` | `Lib.Shimura` | 16 | 1 | 10 |
| `Lib.PadicHodge` | `Lib.GaloisRep` | 16 | 3 | 9 |
| `Lib.Cohomology` | `Lib.PadicHodge` | 13 | 1 | 6 |
| `Lib.Shimura` | `Lib.PadicComparison` | 12 | 1 | 2 |
| `Lib.Shimura` | `Lib.GaloisRep` | 10 | 2 | 6 |
| `Lib.GaloisRep` | `Lib.SiegelWeil` | 7 | 1 | 4 |
| `Lib.Weil` | `Lib.SiegelWeil` | 7 | 1 | 3 |
| `Lib.Adelic` | `Lib.GaloisRep` | 6 | 1 | 4 |
| `Lib.ClassField` | `Lib.GLn` | 5 | 0 | 1 |
| `Lib.LocalGL` | `Lib.GaloisRep` | 4 | 1 | 3 |
| `Lib.GLn` | `Lib.DiscreteSeries` | 3 | 0 | 0 |
| `Lib.Shimura` | `Lib.DiscreteSeries` | 2 | 1 | 2 |
| `Lib.Weil` | `Lib.LocalGL` | 2 | 1 | 2 |


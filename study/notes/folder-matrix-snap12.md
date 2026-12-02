# フォルダの間の依存（grh-snapshot）

## 1. フォルダごと

| フォルダ | 宣言 | モジュール | 外から使われる宣言 | 使い手（辺の数） |
|---|---:|---:|---:|---|
| Lib.Base | 1 | 1 | 1 | New.PoincareMap 10、Lib.Weil 7、Lib.GLn 3、Lib.SiegelWeil 3、Lib.Shimura 2、Lib.General 2、New.Exchange 1、Lib.DiscreteSeries 1 ほか 1 |
| Lib.Speed | 2 | 1 | 1 | New.GoodTwists 1、Lib.LocalGL 1 |
| Statements | 4 | 1 | 4 | Main 4、New.Main 4、New.OneSidedBound 1 |
| Lib.General | 2510 | 94 | 1638 | New.PoincareMap 36836、Lib.Weil 9141、Lib.Shimura 8657、Lib.DiscreteSeries 8176、New.GoodTwists 7519、Lib.Adelic 6075、New.LowerBound 4476、Lib.Cohomology 4357 ほか 27 |
| Lib.Analytic | 160 | 10 | 18 | New.NumberTheory 14、New.Criterion 5、Lib.CM 3、Lib.Cyclotomic 1、Lib.SiegelWeil 1、New.YoungDiagram 1、New.Main 1 |
| New.LinearAlgebra | 90 | 6 | 38 | New.PoincareMap 34、New.LowerBound 27、New.ElementaryDivisors 13、New.MainInequality 7、New.BesselPoincare 1 |
| New.ProductFormula | 113 | 9 | 46 | New.LowerBound 139、New.UpperBound 42、New.ThetaLift 14、New.MainInequality 13、New.AutomorphicForm 11、New.ElementaryDivisors 9 |
| Lib.Adelic | 2467 | 85 | 1241 | Lib.Weil 12195、New.LowerBound 7968、New.PoincareMap 7029、New.ThetaLift 6972、Lib.SiegelWeil 6815、New.Exchange 3359、Lib.GaloisRep 3107、Lib.ClassField 2590 ほか 18 |
| Lib.ClassField | 1665 | 56 | 696 | New.GoodTwists 9422、Lib.GaloisRep 2595、Lib.PadicHodge 1691、New.LowerBound 1243、Lib.Cyclotomic 955、New.Exchange 931、Lib.SiegelWeil 791、Lib.Weil 702 ほか 13 |
| Lib.Cohomology | 1250 | 36 | 394 | Lib.PadicComparison 2820、Lib.PadicHodge 293、Lib.Shimura 143、New.GoodTwists 91、Lib.GaloisRep 4 |
| Lib.DiscreteSeries | 1534 | 40 | 533 | New.PoincareMap 4901、New.LowerBound 378、New.DiscreteSeries 255、Lib.Weil 236、Lib.Adelic 222、New.BesselPoincare 100、New.YoungDiagram 93、Lib.SiegelWeil 69 ほか 7 |
| Lib.GLn | 501 | 14 | 183 | New.LowerBound 849、New.ThetaLift 756、Lib.Adelic 449、New.AutomorphicForm 246、Lib.GaloisRep 232、New.ElementaryDivisors 208、Lib.Weil 167、New.PoincareMap 138 ほか 11 |
| Lib.GaloisRep | 785 | 33 | 179 | New.GoodTwists 2224、New.LowerBound 185、Lib.Cyclotomic 135、Lib.PadicHodge 95、Lib.ClassField 52、Lib.Shimura 20、Lib.DiscreteSeries 12、Lib.PadicComparison 12 ほか 6 |
| Lib.LocalGL | 369 | 13 | 128 | Lib.GaloisRep 278、New.GoodTwists 104、New.LowerBound 56、New.YoungDiagram 43、Lib.Adelic 33、Lib.Shimura 27、New.ThetaLift 6、New.AutomorphicForm 5 ほか 3 |
| Lib.PadicComparison | 620 | 20 | 134 | Lib.Cohomology 486、Lib.Shimura 16 |
| Lib.PadicHodge | 1096 | 24 | 551 | New.GoodTwists 11607、Lib.PadicComparison 788、Lib.GaloisRep 321、Lib.ClassField 177、Lib.Cohomology 103、Lib.Shimura 96、New.LowerBound 24 |
| Lib.Shimura | 1629 | 44 | 102 | Lib.CM 221、Lib.Weil 64、Lib.GaloisRep 63、Lib.Adelic 42、New.PoincareMap 28、New.ThetaFunction 24、New.JetEstimates 2、New.Exchange 1 ほか 2 |
| Lib.SiegelWeil | 794 | 27 | 181 | New.PoincareMap 900、New.Exchange 285、New.LowerBound 51、New.ThetaLift 47、Lib.Weil 12、New.BesselPoincare 8、Lib.GaloisRep 6、New.AutomorphicForm 1 ほか 2 |
| Lib.Weil | 2488 | 67 | 1207 | Lib.SiegelWeil 4455、New.ThetaLift 4188、New.LowerBound 3600、New.Exchange 3599、New.ThetaFunction 1067、Lib.DiscreteSeries 788、New.UpperBound 762、New.PoincareMap 589 ほか 14 |
| New.Main | 2 | 1 | 2 | Main 2 |
| Lib.CM | 692 | 17 | 166 | New.ThetaFunction 855、New.JetEstimates 90、New.NumberTheory 77、New.UpperBound 28、New.Setting 12、New.ThetaLift 3 |
| Lib.Cyclotomic | 128 | 5 | 3 | New.LowerBound 3、New.GoodTwists 2 |
| New.Setting | 288 | 11 | 234 | New.LowerBound 9849、New.NumberTheory 5609、New.ThetaLift 3522、New.UpperBound 2563、New.AutomorphicForm 2461、New.ThetaFunction 1643、New.YoungDiagram 1387、New.BesselPoincare 1307 ほか 4 |
| New.NumberTheory | 1018 | 66 | 444 | New.LowerBound 3376、New.ThetaLift 1448、New.ElementaryDivisors 884、New.UpperBound 644、New.AutomorphicForm 603、New.ThetaFunction 265、New.PoincareMap 189、New.YoungDiagram 104 ほか 7 |
| New.Criterion | 1 | 1 | 1 | New.OneSidedBound 1 |
| New.ElementaryDivisors | 609 | 35 | 44 | New.AutomorphicForm 61、New.UpperBound 5 |
| New.ThetaFunction | 564 | 34 | 90 | New.JetEstimates 168、New.ThetaLift 108、New.LowerBound 23、New.UpperBound 22 |
| New.YoungDiagram | 321 | 25 | 160 | New.LowerBound 2968、New.ThetaLift 1110、New.UpperBound 1076、New.AutomorphicForm 686、New.BesselPoincare 314、New.MainInequality 57、New.JetEstimates 44、New.DiscreteSeries 37 ほか 3 |
| New.AutomorphicForm | 378 | 44 | 154 | New.LowerBound 741、New.UpperBound 574、New.ThetaLift 426、New.BesselPoincare 110、New.MainInequality 47、New.PoincareMap 9 |
| New.DiscreteSeries | 363 | 9 | 23 | New.PoincareMap 44、New.BesselPoincare 2、New.LowerBound 2 |
| New.Exchange | 517 | 26 | 43 | New.LowerBound 144 |
| New.JetEstimates | 197 | 16 | 20 | New.UpperBound 18、New.ThetaLift 14、New.LowerBound 8 |
| New.PoincareMap | 3356 | 114 | 137 | New.BesselPoincare 472、New.MainInequality 56 |
| New.ThetaLift | 1109 | 64 | 342 | New.LowerBound 2596、New.GoodTwists 832、New.UpperBound 507、New.MainInequality 5 |
| New.BesselPoincare | 103 | 7 | 18 | New.MainInequality 29 |
| New.GoodTwists | 2136 | 66 | 196 | New.LowerBound 585 |
| New.UpperBound | 230 | 26 | 17 | New.MainInequality 18 |
| New.LowerBound | 1679 | 82 | 6 | New.MainInequality 6 |
| New.MainInequality | 11 | 3 | 1 | New.OneSidedBound 1 |
| New.OneSidedBound | 9 | 1 | 1 | Main 3 |
| Main | 5 | 1 | 0 |  |

## 2. 層（下から。同じ行は、輪になっている組）

- 層 0：Lib.Base；Lib.Speed；Statements
- 層 1：Lib.General
- 層 2：Lib.Analytic；New.LinearAlgebra；New.ProductFormula
- 層 3：｛Lib.Adelic、Lib.ClassField、Lib.Cohomology、Lib.DiscreteSeries、Lib.GLn、Lib.GaloisRep、Lib.LocalGL、Lib.PadicComparison、Lib.PadicHodge、Lib.Shimura、Lib.SiegelWeil、Lib.Weil｝；New.Main
- 層 4：Lib.CM；Lib.Cyclotomic
- 層 5：New.Setting
- 層 6：New.NumberTheory
- 層 7：New.Criterion；New.YoungDiagram；New.ElementaryDivisors；New.ThetaFunction
- 層 8：New.DiscreteSeries；New.AutomorphicForm；New.JetEstimates；New.Exchange
- 層 9：New.PoincareMap；New.ThetaLift
- 層 10：New.BesselPoincare；New.GoodTwists；New.UpperBound
- 層 11：New.LowerBound
- 層 12：New.MainInequality
- 層 13：New.OneSidedBound
- 層 14：Main

## 3. 輪の中の辺（使う側 → 使われる側：辺の数）

- Lib.Adelic → Lib.ClassField：51
- Lib.Adelic → Lib.DiscreteSeries：222
- Lib.Adelic → Lib.GLn：449
- Lib.Adelic → Lib.GaloisRep：8
- Lib.Adelic → Lib.LocalGL：33
- Lib.Adelic → Lib.Shimura：42
- Lib.Adelic → Lib.Weil：118
- Lib.ClassField → Lib.Adelic：2590
- Lib.ClassField → Lib.GLn：6
- Lib.ClassField → Lib.GaloisRep：52
- Lib.ClassField → Lib.PadicHodge：177
- Lib.ClassField → Lib.Shimura：1
- Lib.ClassField → Lib.Weil：199
- Lib.Cohomology → Lib.ClassField：13
- Lib.Cohomology → Lib.PadicComparison：486
- Lib.Cohomology → Lib.PadicHodge：103
- Lib.DiscreteSeries → Lib.Adelic：414
- Lib.DiscreteSeries → Lib.GLn：41
- Lib.DiscreteSeries → Lib.GaloisRep：12
- Lib.DiscreteSeries → Lib.Weil：788
- Lib.GLn → Lib.Adelic：544
- Lib.GLn → Lib.DiscreteSeries：11
- Lib.GaloisRep → Lib.Adelic：3107
- Lib.GaloisRep → Lib.ClassField：2595
- Lib.GaloisRep → Lib.Cohomology：4
- Lib.GaloisRep → Lib.GLn：232
- Lib.GaloisRep → Lib.LocalGL：278
- Lib.GaloisRep → Lib.PadicHodge：321
- Lib.GaloisRep → Lib.Shimura：63
- Lib.GaloisRep → Lib.SiegelWeil：6
- Lib.GaloisRep → Lib.Weil：142
- Lib.LocalGL → Lib.Adelic：332
- Lib.LocalGL → Lib.GaloisRep：4
- Lib.LocalGL → Lib.Weil：21
- Lib.PadicComparison → Lib.ClassField：58
- Lib.PadicComparison → Lib.Cohomology：2820
- Lib.PadicComparison → Lib.GaloisRep：12
- Lib.PadicComparison → Lib.PadicHodge：788
- Lib.PadicHodge → Lib.Adelic：33
- Lib.PadicHodge → Lib.ClassField：1691
- Lib.PadicHodge → Lib.Cohomology：293
- Lib.PadicHodge → Lib.GaloisRep：95
- Lib.Shimura → Lib.Adelic：1570
- Lib.Shimura → Lib.ClassField：273
- Lib.Shimura → Lib.Cohomology：143
- Lib.Shimura → Lib.DiscreteSeries：3
- Lib.Shimura → Lib.GLn：58
- Lib.Shimura → Lib.GaloisRep：20
- Lib.Shimura → Lib.LocalGL：27
- Lib.Shimura → Lib.PadicComparison：16
- Lib.Shimura → Lib.PadicHodge：96
- Lib.Shimura → Lib.Weil：117
- Lib.SiegelWeil → Lib.Adelic：6815
- Lib.SiegelWeil → Lib.ClassField：791
- Lib.SiegelWeil → Lib.DiscreteSeries：69
- Lib.SiegelWeil → Lib.GLn：12
- Lib.SiegelWeil → Lib.GaloisRep：2
- Lib.SiegelWeil → Lib.Weil：4455
- Lib.Weil → Lib.Adelic：12195
- Lib.Weil → Lib.ClassField：702
- Lib.Weil → Lib.DiscreteSeries：236
- Lib.Weil → Lib.GLn：167
- Lib.Weil → Lib.GaloisRep：2
- Lib.Weil → Lib.LocalGL：4
- Lib.Weil → Lib.Shimura：64
- Lib.Weil → Lib.SiegelWeil：12

## 4. フォルダの対ごとの辺（多い順、上位 80）

- New.PoincareMap → Lib.General：36836
- Lib.Weil → Lib.Adelic：12195
- New.GoodTwists → Lib.PadicHodge：11607
- New.LowerBound → New.Setting：9849
- New.GoodTwists → Lib.ClassField：9422
- Lib.Weil → Lib.General：9141
- Lib.Shimura → Lib.General：8657
- Lib.DiscreteSeries → Lib.General：8176
- New.LowerBound → Lib.Adelic：7968
- New.GoodTwists → Lib.General：7519
- New.PoincareMap → Lib.Adelic：7029
- New.ThetaLift → Lib.Adelic：6972
- Lib.SiegelWeil → Lib.Adelic：6815
- Lib.Adelic → Lib.General：6075
- New.NumberTheory → New.Setting：5609
- New.PoincareMap → Lib.DiscreteSeries：4901
- New.LowerBound → Lib.General：4476
- Lib.SiegelWeil → Lib.Weil：4455
- Lib.Cohomology → Lib.General：4357
- Lib.SiegelWeil → Lib.General：4319
- New.ThetaLift → Lib.Weil：4188
- New.ThetaLift → Lib.General：3935
- New.LowerBound → Lib.Weil：3600
- New.Exchange → Lib.Weil：3599
- New.ThetaLift → New.Setting：3522
- Lib.PadicHodge → Lib.General：3379
- New.LowerBound → New.NumberTheory：3376
- New.Exchange → Lib.Adelic：3359
- Lib.GaloisRep → Lib.Adelic：3107
- Lib.GaloisRep → Lib.General：3072
- New.LowerBound → New.YoungDiagram：2968
- Lib.PadicComparison → Lib.Cohomology：2820
- New.Exchange → Lib.General：2745
- New.LowerBound → New.ThetaLift：2596
- Lib.GaloisRep → Lib.ClassField：2595
- Lib.ClassField → Lib.Adelic：2590
- New.UpperBound → New.Setting：2563
- New.AutomorphicForm → New.Setting：2461
- Lib.ClassField → Lib.General：2420
- New.GoodTwists → Lib.Adelic：2280
- New.GoodTwists → Lib.GaloisRep：2224
- New.AutomorphicForm → Lib.Adelic：2219
- Lib.PadicComparison → Lib.General：2165
- New.ThetaFunction → Lib.General：1764
- Lib.PadicHodge → Lib.ClassField：1691
- New.ThetaFunction → New.Setting：1643
- Lib.CM → Lib.General：1604
- Lib.Shimura → Lib.Adelic：1570
- New.ThetaLift → New.NumberTheory：1448
- New.NumberTheory → Lib.General：1437
- New.YoungDiagram → New.Setting：1387
- New.BesselPoincare → New.Setting：1307
- New.LowerBound → Lib.ClassField：1243
- New.ThetaLift → New.YoungDiagram：1110
- New.UpperBound → New.YoungDiagram：1076
- New.ThetaFunction → Lib.Weil：1067
- New.UpperBound → Lib.Adelic：1043
- New.AutomorphicForm → Lib.General：1008
- Lib.Cyclotomic → Lib.ClassField：955
- New.Exchange → Lib.ClassField：931
- New.PoincareMap → Lib.SiegelWeil：900
- New.ElementaryDivisors → New.NumberTheory：884
- New.NumberTheory → Lib.Adelic：883
- New.ThetaFunction → Lib.CM：855
- New.LowerBound → Lib.GLn：849
- New.GoodTwists → New.ThetaLift：832
- Lib.SiegelWeil → Lib.ClassField：791
- Lib.DiscreteSeries → Lib.Weil：788
- Lib.PadicComparison → Lib.PadicHodge：788
- New.UpperBound → Lib.Weil：762
- New.ThetaLift → Lib.GLn：756
- New.JetEstimates → New.Setting：747
- New.LowerBound → New.AutomorphicForm：741
- Lib.Weil → Lib.ClassField：702
- New.AutomorphicForm → New.YoungDiagram：686
- New.ThetaFunction → Lib.Adelic：658
- New.UpperBound → New.NumberTheory：644
- New.DiscreteSeries → Lib.General：603
- New.AutomorphicForm → New.NumberTheory：603
- New.UpperBound → Lib.General：600

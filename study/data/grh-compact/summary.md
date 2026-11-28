# 宣言の集計：`study/data/grh-compact/decls`

生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。

## 全体

- モジュール：794
- 宣言（自動で作られたものを含む）：50818
- 宣言（親に寄せた後）：12741（定理 8715、定義 3775、帰納型・構造体 251、opaque 0、axiom 0）
- うち instance 998、private 152、docstring あり 6188
- New.grh の閉包に入る宣言（親に寄せた後）：12309（96.6%）。届かない：432
- 根からの最短距離の最大：18
- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：0

## フォルダごと（親に寄せた宣言）

| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Lib.General` | 82 | 1538 | 1034 | 461 | 43 | 136 | 583 | 1442 | 94% |
| `Lib.Weil` | 67 | 1264 | 914 | 332 | 18 | 45 | 582 | 1221 | 97% |
| `Lib.Adelic` | 56 | 1148 | 859 | 273 | 16 | 162 | 436 | 1107 | 96% |
| `Lib.Shimura` | 52 | 946 | 643 | 267 | 36 | 92 | 398 | 915 | 97% |
| `Lib.PadicHodge` | 37 | 832 | 569 | 252 | 11 | 157 | 370 | 807 | 97% |
| `Lib.Cohomology` | 45 | 815 | 482 | 317 | 16 | 47 | 468 | 790 | 97% |
| `Lib.ClassField` | 55 | 798 | 563 | 221 | 14 | 80 | 397 | 773 | 97% |
| `Lib.DiscreteSeries` | 50 | 764 | 526 | 225 | 13 | 33 | 329 | 723 | 95% |
| `New.Filling` | 31 | 602 | 405 | 187 | 10 | 18 | 295 | 593 | 99% |
| `New.Seesaw` | 21 | 366 | 204 | 153 | 9 | 18 | 212 | 356 | 97% |
| `Lib.PadicComparison` | 24 | 355 | 190 | 155 | 10 | 48 | 213 | 340 | 96% |
| `New.Exchange` | 31 | 345 | 214 | 124 | 7 | 14 | 235 | 337 | 98% |
| `New.RealPlace` | 18 | 306 | 229 | 69 | 8 | 6 | 144 | 300 | 98% |
| `New.Data` | 7 | 288 | 202 | 83 | 3 | 71 | 119 | 281 | 98% |
| `Lib.LocalGL` | 23 | 281 | 209 | 70 | 2 | 16 | 140 | 276 | 98% |
| `New.Selmer` | 32 | 275 | 189 | 72 | 14 | 3 | 158 | 266 | 97% |
| `Lib.GaloisRep` | 32 | 251 | 190 | 58 | 3 | 14 | 144 | 248 | 99% |
| `New.Rows` | 19 | 248 | 122 | 122 | 4 | 5 | 174 | 244 | 98% |
| `Lib.CM` | 11 | 205 | 161 | 43 | 1 | 4 | 101 | 198 | 97% |
| `Lib.GLn` | 16 | 200 | 162 | 37 | 1 | 2 | 100 | 197 | 98% |
| `Lib.SiegelWeil` | 13 | 160 | 116 | 43 | 1 | 7 | 88 | 160 | 100% |
| `New.Lift` | 8 | 159 | 106 | 51 | 2 | 2 | 90 | 157 | 99% |
| `New.Columns` | 7 | 108 | 82 | 25 | 1 | 2 | 74 | 108 | 100% |
| `New.TwistedHecke` | 8 | 97 | 63 | 32 | 2 | 4 | 56 | 96 | 99% |
| `New.Curve` | 12 | 89 | 56 | 33 | 0 | 0 | 75 | 89 | 100% |
| `New.DiscreteSeries` | 5 | 63 | 48 | 10 | 5 | 5 | 24 | 57 | 90% |
| `New.Trace` | 4 | 46 | 27 | 19 | 0 | 6 | 37 | 46 | 100% |
| `Lib.Analytic` | 5 | 43 | 37 | 6 | 0 | 0 | 33 | 42 | 98% |
| `Lib.Cyclotomic` | 5 | 36 | 29 | 7 | 0 | 0 | 25 | 36 | 100% |
| `New.Endgame` | 4 | 29 | 18 | 11 | 0 | 0 | 27 | 29 | 100% |
| `New.Forms` | 1 | 20 | 14 | 5 | 1 | 1 | 15 | 20 | 100% |
| `New.Heights` | 2 | 18 | 14 | 4 | 0 | 0 | 16 | 18 | 100% |
| `New.Core` | 2 | 11 | 9 | 2 | 0 | 0 | 10 | 11 | 100% |
| `New.Patching` | 2 | 10 | 8 | 2 | 0 | 0 | 9 | 10 | 100% |
| `New.SiegelWeil` | 2 | 8 | 8 | 0 | 0 | 0 | 4 | 8 | 100% |
| `Main` | 1 | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0% |
| `New.Main` | 1 | 5 | 5 | 0 | 0 | 0 | 5 | 3 | 60% |
| `Statements` | 1 | 4 | 0 | 4 | 0 | 0 | 0 | 2 | 50% |
| `New.GaloisRep` | 1 | 2 | 2 | 0 | 0 | 0 | 1 | 2 | 100% |
| `New.Weil` | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 100% |

## 根からの距離の分布（閉包の中）

| 距離 | 宣言 |
|---:|---:|
| 0 | 1 |
| 1 | 14 |
| 2 | 74 |
| 3 | 141 |
| 4 | 411 |
| 5 | 812 |
| 6 | 1491 |
| 7 | 2111 |
| 8 | 2114 |
| 9 | 1350 |
| 10 | 792 |
| 11 | 743 |
| 12 | 927 |
| 13 | 675 |
| 14 | 362 |
| 15 | 170 |
| 16 | 90 |
| 17 | 27 |
| 18 | 4 |

## 閉包に入らない宣言が多いモジュール（上位 30）

| モジュール | 届かない | 届く |
|---|---:|---:|
| `Lib.General.Groups.ValuationPair` | 61 | 110 |
| `Lib.DiscreteSeries.Haar.CompactDualMeasure` | 25 | 29 |
| `Lib.Adelic.Unitary.SpaceDefs` | 13 | 85 |
| `Lib.ClassField.GaloisCohomology.ContinuousCocycles` | 11 | 14 |
| `Lib.Weil.Construction.ConjugateJetDefs` | 9 | 6 |
| `Lib.PadicHodge.WachGamma.KisinModuleDefs` | 8 | 67 |
| `Lib.Shimura.Uniformisation.LieExponential` | 7 | 65 |
| `Lib.Adelic.Adeles.AdeleIdempotent` | 7 | 20 |
| `Lib.PadicComparison.HodgeTate.HodgeTatePairs` | 6 | 22 |
| `Lib.Weil.DualPair.PairSplitting` | 6 | 49 |
| `New.Filling.BesselSystem` | 6 | 36 |
| `Lib.General.Topology.LocalDefs` | 6 | 33 |
| `New.DiscreteSeries.BesselExistence` | 6 | 24 |
| `Lib.ClassField.GaloisCohomology.DiscreteUnits` | 5 | 39 |
| `Lib.DiscreteSeries.Bruhat.ComplexPlace` | 5 | 18 |
| `Lib.Shimura.Transfer.PELDataExistence` | 5 | 8 |
| `Lib.CM.Sigma.CurveTheta` | 5 | 71 |
| `Main` | 5 | 0 |
| `Lib.Cohomology.Etale.Defs` | 5 | 51 |
| `Lib.Adelic.Adeles.CoprimeValuation` | 5 | 75 |
| `New.Selmer.Corepresentable` | 5 | 51 |
| `Lib.LocalGL.Green.MackeyFormula` | 5 | 53 |
| `New.Seesaw.IndexTypes` | 4 | 92 |
| `Lib.Weil.Construction.Model` | 4 | 40 |
| `Lib.Cohomology.Hodge.GrothendieckSymbol` | 4 | 13 |
| `Lib.Cohomology.Etale.TestEnvelope` | 4 | 7 |
| `Lib.Adelic.Adeles.AdeleTopology` | 3 | 39 |
| `Lib.PadicHodge.Crystalline.Defs` | 3 | 27 |
| `Lib.Cohomology.Duality.Contraction` | 3 | 81 |
| `Lib.PadicComparison.Duality.IntegrationOverLine` | 3 | 33 |


# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6597 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 7645 |
| `MatrixAlgebra.exists_few_translates_finrank_map_ge` | 上界 | 39 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21652 |

上界の合併 7948、下界の合併 21652、上界だけ 826、下界だけ 14530、共通 7122。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| AutomorphicTheory.AutomorphicForm | 327 | 445 | 0 | 1252 | 106 | 878 | 374 |
| AutomorphicTheory.ThetaFunction | 805 | 1236 | 0 | 1488 | 73 | 222 | 1266 |
| AutomorphicTheory.ThetaLift | 116 | 170 | 0 | 766 | 56 | 651 | 115 |
| AutomorphicTheory.Weil | 967 | 992 | 0 | 1425 | 3 | 425 | 1000 |
| Foundations.Analysis | 204 | 208 | 0 | 254 | 1 | 45 | 209 |
| Foundations.LinearAlgebra | 406 | 422 | 31 | 681 | 41 | 264 | 417 |
| Foundations.PowerSeries | 46 | 112 | 0 | 156 | 0 | 42 | 114 |
| GaloisRepresentations.Existence | 10 | 10 | 8 | 3345 | 0 | 3335 | 10 |
| GaloisRepresentations.PadicHodge | 0 | 0 | 0 | 1624 | 0 | 1624 | 0 |
| GaloisRepresentations.Selmer | 0 | 2 | 0 | 1126 | 0 | 1124 | 2 |
| KeyTheorems.Exchange | 1 | 1 | 0 | 932 | 0 | 931 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1320 | 0 | 1320 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.AutomorphicForm | 79 | 82 | 0 | 118 | 61 | 85 | 33 |
| New.JetEstimates | 0 | 0 | 0 | 30 | 0 | 30 | 0 |
| New.LowerBound | 0 | 0 | 0 | 1548 | 0 | 1548 | 0 |
| New.NumberTheory | 109 | 176 | 0 | 201 | 98 | 107 | 94 |
| New.Setting | 178 | 169 | 0 | 200 | 1 | 18 | 182 |
| New.ThetaLift | 105 | 186 | 0 | 282 | 144 | 233 | 49 |
| New.UpperBound | 29 | 98 | 0 | 0 | 116 | 0 | 0 |
| New.YoungDiagram | 147 | 135 | 0 | 176 | 39 | 59 | 117 |
| NumberTheory.ClassField | 403 | 403 | 0 | 638 | 1 | 231 | 407 |
| NumberTheory.CyclotomicTower | 203 | 210 | 0 | 242 | 11 | 35 | 207 |
| NumberTheory.NumberFields | 878 | 926 | 0 | 1399 | 1 | 469 | 930 |
| NumberTheory.ProductFormula | 5 | 45 | 0 | 65 | 14 | 34 | 31 |
| Representations.DiscreteSeries | 497 | 496 | 0 | 1034 | 0 | 537 | 497 |
| Representations.FiniteGL | 206 | 206 | 0 | 261 | 0 | 55 | 206 |
| Representations.SchurModule | 290 | 293 | 0 | 326 | 9 | 37 | 289 |
| Representations.UnitaryGroups | 586 | 622 | 0 | 756 | 51 | 184 | 572 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|


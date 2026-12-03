# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6166 |
| `Data.targetIndexNorm_projectedPoincare_le` | 上界 | 6384 |
| `MatrixAlgebra.exists_few_translates_finrank_map_ge` | 上界 | 36 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 下界 | 21400 |

上界の合併 7511、下界の合併 21400、上界だけ 761、下界だけ 14650、共通 6750。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `targetIndexNorm_projectedPoincare_le` | `exists_few_translates_finrank_map_ge` | `integral_forms_long_of_targetIndexNorm_le` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| AutomorphicTheory.AutomorphicForm | 283 | 385 | 0 | 1234 | 105 | 920 | 314 |
| AutomorphicTheory.ThetaFunction | 801 | 1170 | 0 | 1479 | 72 | 222 | 1257 |
| AutomorphicTheory.ThetaLift | 85 | 138 | 0 | 756 | 30 | 645 | 111 |
| AutomorphicTheory.Weil | 908 | 851 | 0 | 1394 | 3 | 449 | 945 |
| Foundations.Analysis | 199 | 199 | 0 | 254 | 0 | 49 | 205 |
| Foundations.LinearAlgebra | 393 | 399 | 31 | 676 | 41 | 271 | 405 |
| Foundations.PowerSeries | 46 | 112 | 0 | 154 | 0 | 40 | 114 |
| GaloisRepresentations.Existence | 7 | 7 | 5 | 3302 | 0 | 3295 | 7 |
| GaloisRepresentations.PadicHodge | 0 | 0 | 0 | 1616 | 0 | 1616 | 0 |
| GaloisRepresentations.Selmer | 0 | 2 | 0 | 1120 | 0 | 1118 | 2 |
| KeyTheorems.Exchange | 1 | 1 | 0 | 920 | 0 | 919 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1303 | 0 | 1303 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.AutomorphicForm | 74 | 77 | 0 | 118 | 58 | 87 | 31 |
| New.JetEstimates | 0 | 0 | 0 | 30 | 0 | 30 | 0 |
| New.LowerBound | 0 | 0 | 0 | 1533 | 0 | 1533 | 0 |
| New.NumberTheory | 100 | 168 | 0 | 200 | 98 | 114 | 86 |
| New.Setting | 177 | 167 | 0 | 200 | 1 | 19 | 181 |
| New.ThetaLift | 100 | 177 | 0 | 277 | 144 | 235 | 42 |
| New.UpperBound | 29 | 98 | 0 | 0 | 116 | 0 | 0 |
| New.YoungDiagram | 146 | 134 | 0 | 175 | 39 | 59 | 116 |
| NumberTheory.ClassField | 339 | 80 | 0 | 632 | 1 | 289 | 343 |
| NumberTheory.CyclotomicTower | 152 | 160 | 0 | 220 | 16 | 59 | 161 |
| NumberTheory.NumberFields | 834 | 648 | 0 | 1389 | 1 | 503 | 886 |
| NumberTheory.ProductFormula | 5 | 45 | 0 | 65 | 14 | 34 | 31 |
| Representations.DiscreteSeries | 479 | 478 | 0 | 1022 | 0 | 543 | 479 |
| Representations.FiniteGL | 202 | 202 | 0 | 258 | 0 | 56 | 202 |
| Representations.SchurModule | 282 | 285 | 0 | 322 | 9 | 40 | 282 |
| Representations.UnitaryGroups | 524 | 401 | 0 | 744 | 13 | 195 | 549 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|


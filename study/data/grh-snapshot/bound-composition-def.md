# 上界と下界の依存閉包の比べ（grh-snapshot、見方：定義の中の定理を除く）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6133 |
| `ProductFormula.coordinateMinorNorm_le_of_colengthNorm` | 上界 | 55 |
| `MatrixAlgebra.exists_few_translates_finrank_map_ge` | 上界 | 36 |
| `Data.mul_totalRemainder_le_of_short_target_family` | 下界 | 21439 |

上界の合併 6204、下界の合併 21439、上界だけ 282、下界だけ 15517、共通 5922。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `coordinateMinorNorm_le_of_colengthNorm` | `exists_few_translates_finrank_map_ge` | `mul_totalRemainder_le_of_short_target_family` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| AutomorphicTheory.AutomorphicForm | 296 | 0 | 0 | 1329 | 36 | 1069 | 260 |
| AutomorphicTheory.ThetaFunction | 801 | 0 | 0 | 1494 | 1 | 694 | 800 |
| AutomorphicTheory.ThetaLift | 120 | 0 | 0 | 1179 | 50 | 1109 | 70 |
| AutomorphicTheory.Weil | 905 | 0 | 0 | 1397 | 0 | 492 | 905 |
| Foundations.Analysis | 199 | 0 | 0 | 254 | 0 | 55 | 199 |
| Foundations.LinearAlgebra | 392 | 3 | 31 | 696 | 33 | 306 | 390 |
| Foundations.PowerSeries | 46 | 0 | 0 | 153 | 0 | 107 | 46 |
| GaloisRepresentations.Existence | 6 | 0 | 5 | 3302 | 0 | 3295 | 7 |
| GaloisRepresentations.PadicHodge | 0 | 0 | 0 | 1617 | 0 | 1617 | 0 |
| GaloisRepresentations.Selmer | 0 | 0 | 0 | 1120 | 0 | 1120 | 0 |
| KeyTheorems.Exchange | 1 | 0 | 0 | 957 | 0 | 956 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1357 | 0 | 1357 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 6 | 0 | 6 | 0 |
| New.AutomorphicForm | 62 | 0 | 0 | 109 | 34 | 81 | 28 |
| New.JetEstimates | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.LowerBound | 0 | 0 | 0 | 952 | 0 | 952 | 0 |
| New.MainInequality | 0 | 0 | 0 | 3 | 0 | 3 | 0 |
| New.NumberTheory | 95 | 0 | 0 | 212 | 11 | 128 | 84 |
| New.Setting | 177 | 0 | 0 | 199 | 0 | 22 | 177 |
| New.ThetaLift | 68 | 0 | 0 | 240 | 50 | 222 | 18 |
| New.UpperBound | 10 | 0 | 0 | 0 | 10 | 0 | 0 |
| New.YoungDiagram | 141 | 0 | 0 | 175 | 25 | 59 | 116 |
| NumberTheory.ClassField | 339 | 0 | 0 | 634 | 0 | 295 | 339 |
| NumberTheory.CyclotomicTower | 152 | 0 | 0 | 221 | 0 | 69 | 152 |
| NumberTheory.NumberFields | 834 | 8 | 0 | 1387 | 0 | 553 | 834 |
| NumberTheory.ProductFormula | 5 | 44 | 0 | 67 | 19 | 42 | 25 |
| Representations.DiscreteSeries | 478 | 0 | 0 | 1027 | 0 | 549 | 478 |
| Representations.FiniteGL | 202 | 0 | 0 | 254 | 0 | 52 | 202 |
| Representations.SchurModule | 282 | 0 | 0 | 336 | 1 | 55 | 281 |
| Representations.UnitaryGroups | 522 | 0 | 0 | 755 | 12 | 245 | 510 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|


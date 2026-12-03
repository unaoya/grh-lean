# 上界と下界の依存閉包の比べ（grh-snapshot、見方：全部）

生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。閉包に入ることは、証明の本質に効くことを意味しない。

## 1. 閉包の大きさ

| 頂点 | 側 | 閉包 |
|---|---|---:|
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 上界 | 6570 |
| `ProductFormula.coordinateMinorNorm_le_of_colengthNorm` | 上界 | 55 |
| `MatrixAlgebra.exists_few_translates_finrank_map_ge` | 上界 | 39 |
| `Data.mul_totalRemainder_le_of_short_target_family` | 下界 | 21707 |

上界の合併 6641、下界の合併 21707、上界だけ 342、下界だけ 15408、共通 6299。

## 2. フォルダごと

| フォルダ | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | `coordinateMinorNorm_le_of_colengthNorm` | `exists_few_translates_finrank_map_ge` | `mul_totalRemainder_le_of_short_target_family` | 上界だけ | 下界だけ | 共通 |
|---|---:|---:|---:|---:|---:|---:|---:|
| AutomorphicTheory.AutomorphicForm | 347 | 0 | 0 | 1354 | 35 | 1042 | 312 |
| AutomorphicTheory.ThetaFunction | 805 | 0 | 0 | 1503 | 1 | 699 | 804 |
| AutomorphicTheory.ThetaLift | 152 | 0 | 0 | 1195 | 73 | 1116 | 79 |
| AutomorphicTheory.Weil | 964 | 0 | 0 | 1428 | 0 | 464 | 964 |
| Foundations.Analysis | 204 | 0 | 0 | 254 | 1 | 51 | 203 |
| Foundations.LinearAlgebra | 406 | 3 | 31 | 702 | 33 | 298 | 404 |
| Foundations.PowerSeries | 46 | 0 | 0 | 153 | 0 | 107 | 46 |
| GaloisRepresentations.Existence | 9 | 0 | 8 | 3345 | 0 | 3335 | 10 |
| GaloisRepresentations.PadicHodge | 0 | 0 | 0 | 1625 | 0 | 1625 | 0 |
| GaloisRepresentations.Selmer | 0 | 0 | 0 | 1126 | 0 | 1126 | 0 |
| KeyTheorems.Exchange | 1 | 0 | 0 | 969 | 0 | 968 | 1 |
| KeyTheorems.GoodTwists | 0 | 0 | 0 | 1375 | 0 | 1375 | 0 |
| KeyTheorems.PoincareMap | 0 | 0 | 0 | 6 | 0 | 6 | 0 |
| New.AutomorphicForm | 66 | 0 | 0 | 109 | 36 | 79 | 30 |
| New.JetEstimates | 0 | 0 | 0 | 7 | 0 | 7 | 0 |
| New.LowerBound | 0 | 0 | 0 | 964 | 0 | 964 | 0 |
| New.MainInequality | 0 | 0 | 0 | 3 | 0 | 3 | 0 |
| New.NumberTheory | 104 | 0 | 0 | 213 | 11 | 120 | 93 |
| New.Setting | 178 | 0 | 0 | 199 | 0 | 21 | 178 |
| New.ThetaLift | 69 | 0 | 0 | 249 | 44 | 224 | 25 |
| New.UpperBound | 10 | 0 | 0 | 0 | 10 | 0 | 0 |
| New.YoungDiagram | 142 | 0 | 0 | 175 | 25 | 58 | 117 |
| NumberTheory.ClassField | 403 | 0 | 0 | 640 | 0 | 237 | 403 |
| NumberTheory.CyclotomicTower | 203 | 0 | 0 | 243 | 3 | 43 | 200 |
| NumberTheory.NumberFields | 878 | 8 | 0 | 1399 | 0 | 521 | 878 |
| NumberTheory.ProductFormula | 5 | 44 | 0 | 67 | 19 | 42 | 25 |
| Representations.DiscreteSeries | 497 | 0 | 0 | 1040 | 0 | 543 | 497 |
| Representations.FiniteGL | 206 | 0 | 0 | 257 | 0 | 51 | 206 |
| Representations.SchurModule | 290 | 0 | 0 | 340 | 1 | 51 | 289 |
| Representations.UnitaryGroups | 585 | 0 | 0 | 767 | 50 | 232 | 535 |

## 3. 上界の閉包に入る数論のフォルダの宣言

入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。

| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |
|---|---:|---|---:|---|


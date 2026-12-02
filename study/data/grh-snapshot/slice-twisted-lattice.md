# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 30（定義 16、定理 14）
- ファイル：`New.ProductFormula.TwistedLattice.Basic` 15、`New.ProductFormula.TwistedLattice.Covolume` 8、`New.ProductFormula.ProductFormula` 7
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IsAllowed`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 31 | `·conjCoord_apply` |  |  |  |
| 40 | `·norm_inner_le_one` | ★ |  |  |
| 49 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 50 | `·posDef_gramMatrix` | ★ |  |  |
| 52 | `·inner_eq` | ★ |  |  |
| 57 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` | `Data.integral_forms_long_of_targetIndexNorm_le` |
| 62 | `·volume_ne_zero` |  |  |  |
| 69 | `·norm_det_mul_det_gram_le_one` |  | `·norm_inner_le_one` |  |
| 80 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 83 | `·nnnorm_padic_det_gram_le_minorNorm_mul` | ★ | `·norm_inner_le_one` |  |
| 91 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` | `Data.integral_forms_long_of_targetIndexNorm_le` |
| 98 | `·nnnorm_padic_scaled_det_gram_le_minorNorm_mul` | ★ | `·nnnorm_padic_det_gram_le_minorNorm_mul` |  |
| 153 | `·norm_pow_mul_det_gram_le_of_complex_matrix` |  | `·norm_det_mul_det_gram_le_one` |  |
| 205 | `·norm_padic_mul_det_gram_one_le_of_volume_mul_eq` | ★ | `·nnnorm_padic_scaled_det_gram_le_minorNorm_mul` | `Data.integral_forms_long_of_targetIndexNorm_le` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.Data.targetIndexNorm`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.volume_targetLattice` | thm | New.LowerBound.ChainDeterminants.TargetLatticeVolume | `·volume` |  |
| `Data.integral_forms_long_of_targetIndexNorm_le` | thm | New.LowerBound.TheoremC | `·CovolumeLe`、`Data.targetIndexNorm` | ★ |
| `Data.exists_targetMinorCoordinates_projectedPoincare` | thm | New.UpperBound.ProjectedPoincareLocalBounds | `Data.targetIndexNorm` | ★ |
| `Data.targetIndexNorm_projectedPoincare_le` | thm | New.UpperBound.ProjectedPoincareMinors | `Data.targetIndexNorm` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27970 | 11472 |
| `Data.integral_forms_long_of_targetIndexNorm_le` | 21462 | 6318 |
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 6552 | 1086 |


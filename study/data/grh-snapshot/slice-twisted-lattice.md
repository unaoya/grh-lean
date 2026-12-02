# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 38（定義 19、定理 19）
- ファイル：`New.Lattice.TwistedLattice` 38
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexLe`、`·IsAllowed`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·eliminationMatrix`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 126 | `·norm_inner_le_one` | ★ |  |  |
| 136 | `·posDef_gramMatrix` | ★ |  |  |
| 138 | `·inner_eq` | ★ |  |  |
| 154 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice` |
| 172 | `·IndexLe.mono` | ★ |  | `star_inequality` |
| 176 | `·IndexLe.of_comp_equiv` | ★ |  |  |
| 186 | `·indexLe_of_colengthDvd` | ★ |  | `Data.indexLe_of_mem_image_normalizedPoincare` |
| 209 | `·IndexLe.sumElim` | ★ |  |  |
| 221 | `·indexLe_card_mul` | ★ | `·IndexLe.of_comp_equiv`、`·IndexLe.sumElim` | `Data.indexLe_normalizedPoincare` |
| 276 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 284 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 307 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 318 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 353 | `·volume_ne_zero` | ★ |  |  |
| 360 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 382 | `·eliminationMatrix_spec` | ★ | `·mem_integralVectors` |  |
| 403 | `·norm_pow_mul_det_gram_le` | ★ | `·eliminationMatrix_spec`、`·norm_det_mul_det_gram_le_one` |  |
| 443 | `·heightLe_pow_mul_det_gram` | ★ | `·norm_pow_mul_det_gram_le` |  |
| 466 | `·covolume_add_index_nonneg` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·heightLe_pow_mul_det_gram`、`·volume_ne_zero` | `Data.integral_forms_long` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.IndexLe`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.integral_forms_long` | thm | New.LowerBound.Twist.LongForms | `·CovolumeLe`、`·IndexLe` | ★ |
| `Data.volume_targetLattice` | thm | New.LowerBound.Twist.TargetLatticeVolume | `·volume` |  |
| `Data.indexLe_normalizedPoincare` | thm | New.UpperBound.NormalizedPoincare | `·IndexLe` | ★ |
| `Data.indexLe_of_mem_image_normalizedPoincare` | thm | New.UpperBound.NormalizedPoincare | `·IndexLe` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27505 | 11005 |
| `Data.integral_forms_long` | 24970 | 8790 |
| `Data.span_short_integralRamified_eq_top` | 9613 | 2783 |


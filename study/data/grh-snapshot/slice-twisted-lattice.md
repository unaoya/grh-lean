# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 50（定義 21、定理 29）
- ファイル：`New.Lattice.TwistedLattice` 50
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexAtLe`、`·IndexLe`、`·IsAllowed`、`·SignedIndexAtLe`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·eliminationMatrix`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 127 | `·norm_inner_le_one` | ★ |  |  |
| 137 | `·posDef_gramMatrix` | ★ |  |  |
| 139 | `·inner_eq` | ★ |  |  |
| 155 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice` |
| 183 | `·IndexAtLe.mono` |  |  | `Data.indexAtLe_normalizedPoincare_le_allowedLoss` |
| 191 | `·SignedIndexAtLe.mono` | ★ |  | `star_inequality` |
| 198 | `·IndexAtLe.signedIndexAtLe_of_zpow_smul` | ★ |  | `Data.integral_forms_long`、`Data.signedIndexAtLe_projectedPoincare` |
| 230 | `·IndexAtLe.of_comp_equiv` | ★ |  |  |
| 237 | `·IndexAtLe.sumElim` | ★ |  |  |
| 245 | `·indexAtLe_of_colengthDvd` | ★ |  | `Data.indexAtLe_of_mem_image_normalizedPoincare`、`Data.signedIndexAtLe_projectedPoincare` |
| 259 | `·indexAtLe_card_mul` | ★ | `·IndexAtLe.of_comp_equiv`、`·IndexAtLe.sumElim` | `Data.indexAtLe_normalizedPoincare`、`Data.signedIndexAtLe_projectedPoincare` |
| 285 | `·indexLe_of_indexAtLe` |  |  | `Data.indexLe_normalizedPoincare` |
| 294 | `·IndexLe.mono` |  |  |  |
| 298 | `·IndexLe.of_comp_equiv` |  | `·IndexAtLe.of_comp_equiv` |  |
| 305 | `·indexLe_of_colengthDvd` |  | `·indexAtLe_of_colengthDvd` |  |
| 322 | `·IndexLe.sumElim` |  | `·IndexAtLe.sumElim` |  |
| 333 | `·indexLe_card_mul` |  | `·IndexLe.of_comp_equiv`、`·IndexLe.sumElim` |  |
| 389 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 397 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 420 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 431 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 466 | `·volume_ne_zero` | ★ |  |  |
| 473 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 495 | `·eliminationMatrix_spec` |  | `·mem_integralVectors` |  |
| 516 | `·norm_pow_mul_det_gram_le_of_complex_matrix` | ★ | `·norm_det_mul_det_gram_le_one` |  |
| 566 | `·norm_pow_mul_det_gram_le` |  | `·eliminationMatrix_spec`、`·norm_det_mul_det_gram_le_one` |  |
| 606 | `·heightLe_pow_mul_det_gram` |  | `·norm_pow_mul_det_gram_le` |  |
| 629 | `·covolume_add_index_nonneg` |  | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·heightLe_pow_mul_det_gram`、`·volume_ne_zero` |  |
| 672 | `·covolume_add_index_nonneg_of_signedIndexAtLe` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·mem_integralVectors`、`·norm_pow_mul_det_gram_le_of_complex_matrix`、`·volume_ne_zero` | `Data.integral_forms_long_of_signedIndexAtLe` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.IndexLe`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.integral_forms_long` | thm | New.LowerBound.Twist.LongForms | `·CovolumeLe`、`·IndexLe` |  |
| `Data.integral_forms_long_of_signedIndexAtLe` | thm | New.LowerBound.Twist.LongForms | `·CovolumeLe` | ★ |
| `Data.volume_targetLattice` | thm | New.LowerBound.Twist.TargetLatticeVolume | `·volume` |  |
| `Data.indexLe_normalizedPoincare` | thm | New.UpperBound.TheoremAIndex | `·IndexLe` |  |
| `Data.indexLe_of_mem_image_normalizedPoincare` | thm | New.UpperBound.TheoremAIndex | `·IndexLe` |  |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27491 | 10991 |
| `Data.integral_forms_long` | 24956 | 8776 |
| `Data.span_short_integralRamified_eq_top` | 9606 | 2777 |


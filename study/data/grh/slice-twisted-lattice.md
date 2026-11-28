# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 40（定義 18、定理 22）
- ファイル：`New.Reduction.Lattices.TwistedLattice` 40
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexLe`、`·IsAllowed`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 122 | `·norm_inner_le_one` | ★ |  |  |
| 132 | `·posDef_gramMatrix` | ★ |  |  |
| 134 | `·inner_eq` | ★ |  |  |
| 150 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice` |
| 168 | `·IndexLe.mono` | ★ |  | `star_inequality` |
| 172 | `·IndexLe.of_comp_equiv` | ★ |  |  |
| 182 | `·indexLe_of_colengthDvd` | ★ |  | `Data.indexLe_of_mem_image_normalizedPoincare` |
| 205 | `·IndexLe.sumElim` | ★ |  |  |
| 217 | `·indexLe_card_mul` | ★ | `·IndexLe.of_comp_equiv`、`·IndexLe.sumElim` | `Data.indexLe_normalizedPoincare` |
| 249 | `·toBlocks₁₁_formGram_sumElim` |  |  |  |
| 253 | `·toBlocks₂₂_formGram_sumElim` |  |  |  |
| 280 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 288 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 311 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 322 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 357 | `·volume_eq_det_adjoint_comp` |  |  |  |
| 363 | `·volume_ne_zero` | ★ |  |  |
| 370 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 384 | `·exists_matrix_elim_mem_lattice` | ★ | `·mem_integralVectors` |  |
| 406 | `·norm_pow_mul_det_gram_le` | ★ | `·exists_matrix_elim_mem_lattice`、`·norm_det_mul_det_gram_le_one` |  |
| 444 | `·heightLe_pow_mul_det_gram` | ★ | `·norm_pow_mul_det_gram_le` |  |
| 467 | `·covolume_add_index_nonneg` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·heightLe_pow_mul_det_gram`、`·volume_ne_zero` | `Data.integral_forms_long` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.IndexLe`、`New.TwistedLattice.volume`、`New.TwistedLattice.integralVectors`、`New.TwistedLattice.normSqAt`、`New.TwistedLattice`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.integral_forms_long` | thm | New.Determinant.Twist.LongForms | `·CovolumeLe`、`·IndexLe` | ★ |
| `Data.mem_integralVectors_targetLattice` | thm | New.Reduction.IntegralTargetForms | `·integralVectors` | ★ |
| `Data.normSqAt_targetLattice` | thm | New.Reduction.IntegralTargetForms | `·normSqAt` | ★ |
| `Data.targetLattice` | def | New.Reduction.IntegralTargetForms | `TwistedLattice` | ★ |
| `Data.volume_targetLattice` | thm | New.Reduction.IntegralTargetForms | `·volume` |  |
| `Data.indexLe_normalizedPoincare` | thm | New.Reduction.ShortAndEnough | `·IndexLe` | ★ |
| `Data.indexLe_of_mem_image_normalizedPoincare` | thm | New.Reduction.ShortAndEnough | `·IndexLe` | ★ |
| `Data.normalizedPoincare_mem_integralVectors` | thm | New.Reduction.ShortAndEnough | `·integralVectors` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 25412 | 9829 |
| `Data.integral_forms_long` | 23161 | 7864 |
| `Data.span_short_integralRamified_eq_top` | 11079 | 4054 |
| `Data.indexLe_normalizedPoincare` | 10965 | 3964 |
| `Data.targetLattice` | 5153 | 647 |
| `·covolume_add_index_nonneg` | 88 | 53 |
| `·covolumeLe_of_normSqAt_le` | 31 | 20 |
| `·indexLe_card_mul` | 26 | 22 |
| `Data.heightLe_chainDeterminant_one_div` | 8274 | 1321 |
| `Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 22035 | 6954 |
| `Data.exists_span_isAuxiliaryForm_eq_top` | 8892 | 2163 |


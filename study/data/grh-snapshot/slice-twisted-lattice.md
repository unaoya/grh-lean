# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 38（定義 19、定理 19）
- ファイル：`New.Lattice.TwistedLattice` 38
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexAtLe`、`·IsAllowed`、`·SignedIndexAtLe`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 127 | `·norm_inner_le_one` | ★ |  |  |
| 137 | `·posDef_gramMatrix` | ★ |  |  |
| 139 | `·inner_eq` | ★ |  |  |
| 155 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice` |
| 174 | `·IndexAtLe.mono` |  |  |  |
| 182 | `·SignedIndexAtLe.mono` | ★ |  | `star_inequality` |
| 189 | `·IndexAtLe.signedIndexAtLe_of_zpow_smul` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 221 | `·IndexAtLe.of_comp_equiv` | ★ |  |  |
| 228 | `·IndexAtLe.sumElim` | ★ |  |  |
| 236 | `·indexAtLe_of_colengthDvd` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 250 | `·indexAtLe_card_mul` | ★ | `·IndexAtLe.of_comp_equiv`、`·IndexAtLe.sumElim` | `Data.signedIndexAtLe_projectedPoincare` |
| 305 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 313 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 336 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 347 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 382 | `·volume_ne_zero` | ★ |  |  |
| 389 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 403 | `·norm_pow_mul_det_gram_le_of_complex_matrix` | ★ | `·norm_det_mul_det_gram_le_one` |  |
| 455 | `·covolume_add_index_nonneg_of_signedIndexAtLe` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·mem_integralVectors`、`·norm_pow_mul_det_gram_le_of_complex_matrix`、`·volume_ne_zero` | `Data.integral_forms_long_of_signedIndexAtLe` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.SignedIndexAtLe`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.integral_forms_long_of_signedIndexAtLe` | thm | New.LowerBound.Twist.LongForms | `·CovolumeLe`、`·SignedIndexAtLe` | ★ |
| `Data.volume_targetLattice` | thm | New.LowerBound.Twist.TargetLatticeVolume | `·volume` |  |
| `Data.signedIndexAtLe_projectedPoincare` | thm | New.UpperBound.ProjectedPoincareIndex | `·SignedIndexAtLe` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27522 | 11022 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 24980 | 8800 |
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 9593 | 2764 |


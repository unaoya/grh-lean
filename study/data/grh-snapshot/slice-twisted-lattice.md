# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 39（定義 19、定理 20）
- ファイル：`New.Lattice.TwistedLatticeIndex` 26、`New.Lattice.TwistedLattice` 13
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexAtLe`、`·IsAllowed`、`·SignedIndexAtLe`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 61 | `·conjCoord_apply` |  |  |  |
| 79 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 87 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 99 | `·norm_inner_le_one` | ★ |  |  |
| 109 | `·posDef_gramMatrix` | ★ |  |  |
| 110 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 111 | `·inner_eq` | ★ |  |  |
| 121 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 127 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice` |
| 146 | `·IndexAtLe.mono` |  |  |  |
| 154 | `·SignedIndexAtLe.mono` | ★ |  | `star_inequality` |
| 156 | `·volume_ne_zero` | ★ |  |  |
| 161 | `·IndexAtLe.signedIndexAtLe_of_zpow_smul` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 163 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 177 | `·norm_pow_mul_det_gram_le_of_complex_matrix` | ★ | `·norm_det_mul_det_gram_le_one` |  |
| 193 | `·IndexAtLe.of_comp_equiv` | ★ |  |  |
| 200 | `·IndexAtLe.sumElim` | ★ |  |  |
| 208 | `·indexAtLe_of_colengthDvd` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 222 | `·indexAtLe_card_mul` | ★ | `·IndexAtLe.of_comp_equiv`、`·IndexAtLe.sumElim` | `Data.signedIndexAtLe_projectedPoincare` |
| 229 | `·covolume_add_index_nonneg_of_signedIndexAtLe` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·mem_integralVectors`、`·norm_pow_mul_det_gram_le_of_complex_matrix`、`·volume_ne_zero` | `Data.integral_forms_long_of_signedIndexAtLe` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.SignedIndexAtLe`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.volume_targetLattice` | thm | New.LowerBound.ChainDeterminants.TargetLatticeVolume | `·volume` |  |
| `Data.integral_forms_long_of_signedIndexAtLe` | thm | New.LowerBound.TheoremC | `·CovolumeLe`、`·SignedIndexAtLe` | ★ |
| `Data.signedIndexAtLe_projectedPoincare` | thm | New.UpperBound.ProjectedPoincareIndex | `·SignedIndexAtLe` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27729 | 11230 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 21296 | 6151 |
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 6540 | 1074 |


# `New.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 40（定義 19、定理 21）
- ファイル：`New.ProductFormula.TwistedLattice.Basic` 17、`New.ProductFormula.TwistedLattice.Index` 9、`New.ProductFormula.TwistedLattice.Covolume` 8、`New.ProductFormula.ProductFormula` 6
- 定義：`TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IndexAtLe`、`·IsAllowed`、`·SignedIndexAtLe`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·integralVectors`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 31 | `·conjCoord_apply` |  |  |  |
| 41 | `·norm_inner_le_one` | ★ |  |  |
| 49 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 51 | `·posDef_gramMatrix` | ★ |  |  |
| 53 | `·inner_eq` | ★ |  |  |
| 57 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 66 | `·volume_ne_zero` | ★ |  |  |
| 69 | `·mem_integralVectors` | ★ |  | `Data.mem_integralVectors_targetLattice`、`_private.ProductFormula.ProductFormula.0.·norm_padic_scaled_gram_le_of_signedIndexAtLe` |
| 73 | `·norm_det_mul_det_gram_le_one` | ★ | `·norm_inner_le_one` |  |
| 79 | `·IndexAtLe.mono` |  |  |  |
| 80 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` | `star_inequality` |
| 87 | `·norm_pow_mul_det_gram_le_of_complex_matrix` | ★ | `·norm_det_mul_det_gram_le_one` | `_private.ProductFormula.ProductFormula.0.·norm_padic_scaled_gram_le_of_signedIndexAtLe` |
| 87 | `·SignedIndexAtLe.mono` | ★ |  | `star_inequality` |
| 91 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 94 | `·IndexAtLe.signedIndexAtLe_of_zpow_smul` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 126 | `·IndexAtLe.of_comp_equiv` | ★ |  |  |
| 133 | `·IndexAtLe.sumElim` | ★ |  |  |
| 141 | `·indexAtLe_of_colengthDvd` | ★ |  | `Data.signedIndexAtLe_projectedPoincare` |
| 155 | `·indexAtLe_card_mul` | ★ | `·IndexAtLe.of_comp_equiv`、`·IndexAtLe.sumElim` | `Data.signedIndexAtLe_projectedPoincare` |
| 159 | `·norm_padic_mul_det_gram_one_le_of_volume_mul_eq` |  |  |  |
| 199 | `·covolume_add_index_nonneg_of_signedIndexAtLe` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·volume_ne_zero` | `Data.integral_forms_long_of_signedIndexAtLe` |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`New.TwistedLattice.CovolumeLe`、`New.TwistedLattice.SignedIndexAtLe`、`New.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.volume_targetLattice` | thm | New.LowerBound.ChainDeterminants.TargetLatticeVolume | `·volume` |  |
| `Data.integral_forms_long_of_signedIndexAtLe` | thm | New.LowerBound.TheoremC | `·CovolumeLe`、`·SignedIndexAtLe` | ★ |
| `_private.ProductFormula.ProductFormula.0.·norm_padic_scaled_gram_le_of_signedIndexAtLe` | thm | New.ProductFormula.ProductFormula | `·SignedIndexAtLe` | ★ |
| `Data.signedIndexAtLe_projectedPoincare` | thm | New.UpperBound.ProjectedPoincareIndex | `·SignedIndexAtLe` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 27808 | 11310 |
| `Data.integral_forms_long_of_signedIndexAtLe` | 21357 | 6213 |
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 6543 | 1077 |


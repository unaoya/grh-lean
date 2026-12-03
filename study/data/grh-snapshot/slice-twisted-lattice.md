# `ProductFormula.TwistedLattice` に関わる宣言の分布と依存

生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。

## 1. 名前空間の宣言

- 宣言 31（定義 16、定理 15）
- ファイル：`NumberTheory.ProductFormula.TwistedLattice.Basic` 15、`NumberTheory.ProductFormula.TwistedLattice.Covolume` 8、`NumberTheory.ProductFormula.ProductFormula` 5、`NumberTheory.ProductFormula.TwistedLattice.ShortFamilyBound` 1、`NumberTheory.ProductFormula.TwistedLattice.NormalizedGramProductFormula` 1、`NumberTheory.ProductFormula.TwistedLattice.LocalMinorBounds` 1
- 定義：`ProductFormula.TwistedLattice`、`·Coord`、`·CovolumeLe`、`·IsAllowed`、`·Space`、`·conjCoord`、`·coord`、`·ctorIdx`、`·fintypeCoord`、`·gramMatrix`、`·innerProductSpace`、`·lattice`、`·lift`、`·normSqAt`、`·normedAddCommGroup`、`·volume`

## 2. 名前空間の定理（行の順）

★ は `New.star_inequality` の閉包に入るもの。

| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |
|---:|---|---|---|---|
| 20 | `·exists_primeSourceColength_and_coordinateMinor_le` | ★ |  | `Data.exists_targetMinorCoordinates_projectedPoincare` |
| 23 | `·mul_remainder_le_of_short_family` | ★ | `·covolumeLe_of_normSqAt_le`、`·neg_le_covolume_add_index_of_product_formula` | `Data.mul_totalRemainder_le_of_short_target_family` |
| 27 | `·neg_le_covolume_add_index_of_product_formula` | ★ | `·CovolumeLe.norm_map_det_gram_le`、`·CovolumeLe.sumElim`、`·norm_padic_mul_det_gram_one_le_of_volume_mul_eq` |  |
| 38 | `·conjCoord_apply` |  |  |  |
| 47 | `·norm_inner_le_one` | ★ |  |  |
| 56 | `·map_inner_lift_one` | ★ | `·inner_eq` |  |
| 57 | `·posDef_gramMatrix` | ★ |  |  |
| 59 | `·inner_eq` | ★ |  |  |
| 64 | `·CovolumeLe.norm_map_det_gram_le` | ★ | `·map_inner_lift_one`、`·posDef_gramMatrix` |  |
| 72 | `·norm_det_mul_det_gram_le_one` |  | `·norm_inner_le_one` |  |
| 86 | `·nnnorm_padic_det_gram_le_minorNorm_mul` | ★ | `·norm_inner_le_one` |  |
| 87 | `·covolumeLe_of_normSqAt_le` | ★ | `·posDef_gramMatrix` |  |
| 98 | `·CovolumeLe.sumElim` | ★ | `·covolumeLe_of_normSqAt_le`、`·posDef_gramMatrix` |  |
| 101 | `·nnnorm_padic_scaled_det_gram_le_minorNorm_mul` | ★ | `·nnnorm_padic_det_gram_le_minorNorm_mul` |  |
| 158 | `·norm_padic_mul_det_gram_one_le_of_volume_mul_eq` | ★ | `·nnnorm_padic_scaled_det_gram_le_minorNorm_mul` |  |

## 3. 名前空間の外で、主張に指定の定義が現れる宣言

指定の定義：`ProductFormula.TwistedLattice.CovolumeLe`、`New.Data.targetIndexNorm`、`ProductFormula.TwistedLattice.volume`

| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |
|---|---|---|---|---|
| `Data.chainVolumeReciprocalAtVacuumPoint_mul_volume` | thm | New.LowerBound.ChainVolumeBounds | `·volume` | ★ |
| `Data.exists_normalizedChainVolume_at_goodTwists` | thm | New.LowerBound.TheoremC | `·volume` | ★ |
| `Data.mul_totalRemainder_le_of_short_target_family` | thm | New.MainInequality.Application.VolumeProductFormula | `Data.targetIndexNorm` | ★ |
| `Data.exists_targetMinorCoordinates_projectedPoincare` | thm | New.UpperBound.ProjectedPoincareLocalBounds | `Data.targetIndexNorm` | ★ |

## 4. 入口の宣言ごとの閉包

| 宣言 | 閉包 | うち New |
|---|---:|---:|
| `star_inequality` | 28303 | 2545 |
| `Data.mul_totalRemainder_le_of_short_target_family` | 21707 | 1919 |
| `Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | 6570 | 569 |


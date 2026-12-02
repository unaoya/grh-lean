## grh-snapshot：heightLe_chainDeterminant_one_div の直接の入力

根 `heightLe_chainDeterminant_one_div`（LowerBound.ChainDeterminantHeight:46）。根の閉包（New の中の辺）：New の宣言 1463。直接使う New の宣言 29、Lib・Mathlib の宣言 1。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_chainDeterminant_one_div_eq` | LowerBound.ChainDeterminantHeight:22 | thm | 1406 | 684 |  |  |  |  | The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`: for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient `D.chainDeterminant 1 / D.chainDeterminant ϑ` is the product of the same q |
| `chainDeterminant` | LowerBound.ChainDeterminants.RallisProductDeterminant:61 | def・主張 | 573 | 105 |  |  |  |  | The volume `chainDeterminant ϑ` = det(u*u) of u = ι_ϑ (`New.Data.lowerChainAtLevel`), the map from forms of principal level on Y₀ to forms on Y_m, restricted to the target forms (the good forms on Y₀). |

閉包が 500 未満の入力（27）：`Data`（45）、`HasCoprimeModuliAndInverseRatioBounds`（90）、`HasCoprimeModuliAndInverseRatioBounds.heightLe_inv_rpow_mul_prod_quotientRatio_choose_two`（370）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`TameChar.normQ`（56）、`Twist.toTameChar`（58）、`chainDeterminantRatioScalarLogBound`（51）、`directionAmount`（62）、`instOneMFoldTwist`（63）、`k`（48）、`liftDeterminant`（491）、`liftDeterminantRatioLogError`（65）、`m`（46）、`mainAmount`（66）、`quotientRatio`（210）、`regularRatioLogBound`（50）、`targetDim`（284）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.pow`（9）、`HeightLe.prod`（8）、`Parameters`（1）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 |
|---|---:|---:|
| 1 `exists_chainDeterminant_one_div_eq` | — | 573 |
| 2 `chainDeterminant` | 573 | — |


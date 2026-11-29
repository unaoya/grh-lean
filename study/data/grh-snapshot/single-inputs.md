## grh-snapshot：exists_hasSmallRatios_heightLe_liftDeterminant_div の直接の入力

根 `exists_hasSmallRatios_heightLe_liftDeterminant_div`（Determinant.Twist.LongForms:139）。根の閉包（New の中の辺）：New の宣言 7288。直接使う New の宣言 29、Lib・Mathlib の宣言 0。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | exists_rpow_neg_localPrimeSu | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `heightLe_liftDeterminant_ratio` | OneLift.LiftVolumeHeight:746 | thm | 5493 | 3991 | ○ | ○ | ○ |  | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `exists_isRegularFamily` | Congruences.FitTwistsExist:532 | thm | 3244 | 1794 |  |  |  | ○ | **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.FitTwists:233 | thm | 540 | 1 |  |  |  |  |  |
| `IsRegularFamily` | Determinant.Twist.FitTwists:230 | inductive | 539 | 47 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |

閉包が 500 未満の入力（25）：`Data`（318）、`E`（318）、`HasLogBound.pos`（318）、`HasSmallRatios`（339）、`LiftIndex`（318）、`MFoldTwist`（319）、`a`（318）、`denominatorBudget`（321）、`directionAmount`（324）、`errorUnit`（320）、`f`（319）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（318）、`instNumberFieldE`（318）、`instOneMFoldTwist`（321）、`k`（318）、`liftDeterminant`（477）、`logB`（318）、`logX`（318）、`m`（318）、`targetDim`（393）、`towerExp`（318）、`HeightLe`（4）、`Parameters`（1）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`、`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 1 `heightLe_liftDeterminant_ratio` | — | 1450 | 540 | 539 |
| 2 `exists_isRegularFamily` | 1450 | — | 539 | 539 |
| 3 `toHasSmallRatios` | 540 | 539 | — | 539 |
| 4 `IsRegularFamily` | 539 | 539 | 539 | — |


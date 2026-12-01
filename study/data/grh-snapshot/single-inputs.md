## grh-snapshot：exists_hasSmallRatios_heightLe_liftDeterminant_div の直接の入力

根 `exists_hasSmallRatios_heightLe_liftDeterminant_div`（Determinant.Twist.LongForms:140）。根の閉包（New の中の辺）：New の宣言 7749。直接使う New の宣言 29、Lib・Mathlib の宣言 0。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `heightLe_liftDeterminant_ratio` | OneLift.ComparisonHeights.LiftVolumeHeight:766 | thm | 5850 | 4259 | ○ | ○ | ○ |  | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `exists_isRegularFamily` | Congruences.FitTwistsExist:532 | thm | 3432 | 1898 |  |  |  | ○ | **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.FitTwists:209 | thm | 557 | 1 |  |  |  |  |  |
| `IsRegularFamily` | Determinant.Twist.FitTwists:206 | inductive | 556 | 59 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |

閉包が 500 未満の入力（25）：`Data`（45）、`E`（47）、`HasLogBound.pos`（50）、`HasSmallRatios`（92）、`LiftIndex`（47）、`MFoldTwist`（61）、`a`（48）、`denominatorBudget`（58）、`directionAmount`（62）、`errorUnit`（54）、`f`（49）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（91）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`k`（48）、`liftDeterminant`（481）、`logB`（46）、`logX`（46）、`m`（46）、`targetDim`（305）、`towerExp`（46）、`HeightLe`（4）、`Parameters`（1）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 1 `heightLe_liftDeterminant_ratio` | — | 1534 | 557 | 556 |
| 2 `exists_isRegularFamily` | 1534 | — | 556 | 556 |
| 3 `toHasSmallRatios` | 557 | 556 | — | 556 |
| 4 `IsRegularFamily` | 556 | 556 | 556 | — |


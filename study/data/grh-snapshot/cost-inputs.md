## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（OneLift.LiftVolumeHeight:746）。根の閉包（New の中の辺）：New の宣言 5493。直接使う New の宣言 100、Lib・Mathlib の宣言 13。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | exists_rpow_neg_localPrimeSu | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | OneLift.LiftVolumeHeight:556 | thm | 4814 | 3467 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 1702 | 557 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `comparisonOp` | OneLift.LiftVolumeHeight:207 | def | 933 | 175 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.norm_map_det_liftCompression_le` | OneLift.LiftVolumeHeight:713 | thm | 617 | 46 |  |  |  |  | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. |
| `IsComparisonOperator.norm_padic_det_liftCompression_le` | OneLift.LiftVolumeHeight:668 | thm | 557 | 3 |  |  |  |  | Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and `ι` an isomorphism of `ℂ` with `ℚ̄_l` for a prime `l` that does not divide `ϑ.normQ`. |
| `IsComparisonOperator.comparisonDet_spec` | OneLift.LiftVolumeHeight:638 | thm | 551 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily.exists_denominator_bound` | Determinant.Twist.FitTwists:235 | thm | 540 | 1 |  |  |  |  |  |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.FitTwists:233 | thm | 540 | 1 |  |  |  |  |  |
| `IsRegularFamily` | Determinant.Twist.FitTwists:230 | inductive・主張 | 539 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | Determinant.Twist.FitTwists:198 | inductive | 534 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | Determinant.Twist.FitTwists:187 | thm | 523 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | Determinant.Twist.FitTwists:177 | inductive | 522 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `IsComparisonOperator.ratio_ne_zero` | OneLift.LiftVolumeHeight:185 | thm | 509 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | OneLift.LiftVolumeHeight:178 | inductive | 508 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（86）：`Data`（318）、`E`（318）、`HasSmallRatios.coprime`（340）、`LiftIndex`（318）、`MFoldTwist`（319）、`MFoldTwist.powTwist`（327）、`MFoldTwist.toTwist`（320）、`RowIndex`（318）、`TameChar`（318）、`TameChar.one`（320）、`TameChar.pow`（323）、`Twist`（318）、`Twist.toTameChar`（318）、`a`（318）、`b`（318）、`comparisonDet`（476）、`denominatorBudget`（321）、`descentPair`（348）、`directionAmount`（324）、`errorUnit`（320）、`f`（319）、`goodForms`（339）、`goodLift`（469）、`hasGap_paramW`（323）、`hasLogBound_add`（318）、`hasLogBound_f`（330）、`hasLogBound_mul`（318）、`heckeValueProd`（340）、`instDecidableEqRowIndex`（319）、`instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms`（326）、`instFintypeRowIndex`（318）、`instHasLogBoundCastRealAHAddLogBLogX`（318）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（318）、`instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue`（318）、`instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue`（318）、`instHasLogBoundExp`（318）、`instHasLogBoundHDivRealHAddOfInv`（318）、`instHasLogBoundHPowRealNatHMulCast`（318）、`instHasLogBoundLogBLog`（319）、`instHasLogBoundOfNatRealIteEqBoolTrue`（318）、`instHasLogLowerInvRealNegOfHasLogUpper`（318）、`instHasLogUpperInvRealNegOfHasLogLower`（318）、`instOneMFoldTwist`（321）、`instOneTwist`（319）、`k`（318）、`le_constantBound`（16）、`le_of_hasLogBound`（318）、`liftCompression`（474）、`liftDeterminant`（477）、`logB`（318）、`logX`（318）、`logX₁`（318）、`m`（318）、`mFoldTwist_one_pow`（329）、`paramW`（319）、`principalForms`（323）、`r`（318）、`scale_inequalities`（318）、`signsW`（319）、`spaceW`（321）、`t`（318）、`targetDim`（393）、`targetDim_eq_finrank_goodForms_spaceW`（428）、`towerExp`（318）、`x₁`（318）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.of_mul_le`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`、`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1085 | 933 | 567 | 546 | 546 | 493 | 493 | 493 | 493 | 490 | 490 | 508 | 508 |
| 2 `heightLe_inv_heckeValueProd_div` | 1085 | — | 758 | 540 | 543 | 539 | 540 | 540 | 539 | 534 | 522 | 522 | 506 | 506 |
| 3 `comparisonOp` | 933 | 758 | — | 387 | 386 | 386 | 367 | 367 | 367 | 367 | 364 | 364 | 368 | 368 |
| 4 `norm_map_det_liftCompression_le` | 567 | 540 | 387 | — | 550 | 547 | 489 | 489 | 489 | 489 | 488 | 488 | 508 | 508 |
| 5 `norm_padic_det_liftCompression_le` | 546 | 543 | 386 | 550 | — | 547 | 493 | 493 | 493 | 493 | 489 | 489 | 508 | 508 |
| 6 `comparisonDet_spec` | 546 | 539 | 386 | 547 | 547 | — | 489 | 489 | 489 | 489 | 488 | 488 | 508 | 508 |
| 7 `exists_denominator_bound` | 493 | 540 | 367 | 489 | 493 | 489 | — | 539 | 539 | 534 | 522 | 522 | 489 | 489 |
| 8 `toHasSmallRatios` | 493 | 540 | 367 | 489 | 493 | 489 | 539 | — | 539 | 534 | 522 | 522 | 489 | 489 |
| 9 `IsRegularFamily` | 493 | 539 | 367 | 489 | 493 | 489 | 539 | 539 | — | 534 | 522 | 522 | 489 | 489 |
| 10 `IsDenominatorBound` | 493 | 534 | 367 | 489 | 493 | 489 | 534 | 534 | 534 | — | 522 | 522 | 489 | 489 |
| 11 `clearsProjection` | 490 | 522 | 364 | 488 | 489 | 488 | 522 | 522 | 522 | 522 | — | 522 | 488 | 488 |
| 12 `HasDenominatorsLe` | 490 | 522 | 364 | 488 | 489 | 488 | 522 | 522 | 522 | 522 | 522 | — | 488 | 488 |
| 13 `ratio_ne_zero` | 508 | 506 | 368 | 508 | 508 | 508 | 489 | 489 | 489 | 489 | 488 | 488 | — | 508 |
| 14 `IsComparisonOperator` | 508 | 506 | 368 | 508 | 508 | 508 | 489 | 489 | 489 | 489 | 488 | 488 | 508 | — |

